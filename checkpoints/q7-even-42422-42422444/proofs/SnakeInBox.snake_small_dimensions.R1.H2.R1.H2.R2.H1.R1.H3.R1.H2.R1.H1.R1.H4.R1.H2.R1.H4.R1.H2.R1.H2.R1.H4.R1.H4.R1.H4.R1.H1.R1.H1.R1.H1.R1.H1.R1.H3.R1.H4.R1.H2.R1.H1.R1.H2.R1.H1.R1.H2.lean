import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s36552 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100062672109575) (lf 891803991053746214) (lf 57349)) (node (lf 7046832137) (lf 126458870415412) (lf 7046832137) (lf 7046832137)) (node (lf 1071978770998051014) (lf 134699569905676) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986798679) (lf 7453160220494521352200) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155211) (lf 1035947770123173978) (lf 8560181070686570725444) (lf 1155211)) (node (lf 3691421747) (lf 105558888153146) (lf 3691421747) (lf 3691421747)) (node (lf 1117015867454554312) (lf 1103500666028621846) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277079) (lf 909801896888844296) (lf 3277079) (lf 3277079))) (node (node (lf 7748434236364146507923) (lf 8486403079600620503068) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1597507) (lf 8486484164185122619456) (lf 1597507) (lf 1597507)) (node (lf 13134604257418583777378) (lf 134705073913950) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3260747) (lf 828753600833699860) (lf 3260747) (lf 3260747))) (node (node (lf 103914386137229) (lf 123156845740076) (lf 103914386137229) (lf 103914386137229)) (node (lf 48933166964745) (lf 1035951074228093018) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076801099) (lf 1103492972668338246) (lf 61030076801099) (lf 61030076801099)) (node (lf 3473789) (lf 891797393983979546) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597573) (lf 126452897726522) (lf 8560181056392919564330) (lf 1597573)) (node (lf 26941055131661) (lf 1035927976698921014) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 137998105182220) (lf 14698569875) (lf 14698569875)) (node (lf 9187586568371679461560) (lf 882780298318970888) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 647185) (lf 1117018061242564708) (lf 1071975465952673872) (lf 647185)) (node (lf 7986405399) (lf 981901273039798330) (lf 7986405399) (lf 7986405399)) (node (lf 9224371956933029675210) (lf 138001058578458) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408169) (lf 5682272791614206427148) (lf 3408169) (lf 3408169))) (node (node (lf 10256777044239291965446) (lf 8486529180390187106332) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1613893) (lf 8486457146985404858440) (lf 1613893) (lf 1613893)) (node (lf 61029808136231) (lf 1103500667102363686) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473751) (lf 8560181044298291658772) (lf 3473751) (lf 3473751))) (node (node (lf 253975) (lf 100061329932340) (lf 253975) (lf 253975)) (node (lf 128107668906183) (lf 137998776573974) (lf 128107668906183) (lf 128107668906183)) (node (lf 13503516619794991923246) (lf 134704670638160) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 981870489734168604) (lf 108857020432416) (lf 981870489734168604) (lf 981870489734168604)))) (node (node (node (lf 4630618117) (lf 123158188318784) (lf 972874282441506864) (lf 4630618117)) (node (lf 792728653582860428) (lf 8412616117599299239990) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406084) (lf 1130496974890811412) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3187075) (lf 7231871349203642138632) (lf 3187075) (lf 3187075))) (node (node (lf 1695903) (lf 123155771719708) (lf 1695903) (lf 1695903)) (node (lf 16711622839) (lf 125359358771258) (lf 16711622839) (lf 16711622839)) (node (lf 1810645) (lf 16443179040) (lf 1810645) (lf 1810645)) (node (lf 3424565) (lf 828753600296828940) (lf 3424565) (lf 3424565))) (node (node (lf 101165137297544) (lf 1008906383632285740) (lf 101165137297544) (lf 101165137297544)) (node (lf 125908377215173) (lf 1117015866312949832) (lf 125908377215173) (lf 125908377215173)) (node (lf 9076870068535266394310) (lf 1130531061228175402) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359079) (lf 7305676347593705472022) (lf 3359079) (lf 3359079))) (node (node (lf 15235063971) (lf 900825483422728244) (lf 15235063971) (lf 15235063971)) (node (lf 12175328513094792527882) (lf 1130488177992351752) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13651122103079349665842) (lf 5682227753418909384712) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 94567328825388) (lf 1044931881579905072) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 581639) (lf 1035937872303685643) (lf 1071965575314260038) (lf 581639)) (node (lf 11879702695) (lf 1008926175512969270) (lf 11879702695) (lf 11879702695)) (node (lf 48934106603593) (lf 1130488178931875862) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244301) (lf 101164197216264) (lf 3244301) (lf 3244301))) (node (node (lf 11879456905) (lf 123155771768860) (lf 11879456905) (lf 11879456905)) (node (lf 532535) (lf 9150485886046581620800) (lf 532535) (lf 532535)) (node (lf 123709958095064) (lf 134701315817510) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522881) (lf 6125012668180596998164) (lf 3522881) (lf 3522881))) (node (node (lf 8043492070650799079562) (lf 1008911881190506540) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 127007083520195) (lf 1117015867118256212) (lf 127007083520195) (lf 127007083520195)) (node (lf 8121032777) (lf 138001998348358) (lf 8121032777) (lf 8121032777)) (node (lf 3473779) (lf 891797393312579610) (lf 3473779) (lf 3473779))) (node (node (lf 3691307043) (lf 116554004594740) (lf 3691307043) (lf 3691307043)) (node (lf 5436465227) (lf 1130514566271811592) (lf 5436465227) (lf 5436465227)) (node (lf 9224480056518695862450) (lf 6493920521460625080328) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 126450682724363) (lf 828755801064947750) (lf 126450682724363) (lf 126450682724363))))) (node (node (node (node (lf 548869) (lf 105562444922938) (lf 972868784883367974) (lf 548869)) (node (lf 1400875) (lf 125351439925300) (lf 1400875) (lf 1400875)) (node (lf 184723389923344) (lf 1103473177566429196) (lf 184723389923344) (lf 184723389923344)) (node (lf 16712130743) (lf 8559964864919107715080) (lf 16712130743) (lf 16712130743))) (node (node (lf 1155085) (lf 125359359058020) (lf 8560262135479863541828) (lf 1155085)) (node (lf 3959873587) (lf 1035933474257109050) (lf 3959873587) (lf 3959873587)) (node (lf 51133398212635) (lf 1103509462121775126) (lf 51133398212635) (lf 51133398212635)) (node (lf 3277083) (lf 1044909887320621064) (lf 3277083) (lf 3277083))) (node (node (lf 10182981046450943836164) (lf 9150539909450900865052) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 6644342851) (lf 1035951072483262528) (lf 6644342851) (lf 6644342851)) (node (lf 13134604257418583777348) (lf 134706147655790) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3211601) (lf 7305703368091958116372) (lf 3211601) (lf 3211601))) (node (node (lf 990895282651873428) (lf 981879283881033772) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535120437257) (lf 9150612001129799385178) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355938164705535475786) (lf 1103500669249847366) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3383707) (lf 12349374496) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 9060565050) (lf 8781623050071129653290) (lf 1597575)) (node (lf 1351139265060642858) (lf 7822284278442500816950) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 46734814781461) (lf 1103509461450686476) (lf 46734814781461) (lf 46734814781461)) (node (lf 208914994790492) (lf 999873890375434248) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1187979) (lf 136348770959466) (lf 1187979) (lf 1187979)) (node (lf 101717107859607) (lf 1117009263874179130) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956382669815962) (lf 1130514567479771162) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3244331) (lf 6272586616372495335436) (lf 3244331) (lf 3244331))) (node (node (lf 12282224791) (lf 1116978477548781596) (lf 12282224791) (lf 12282224791)) (node (lf 46734143692805) (lf 123158724788296) (lf 46734143692805) (lf 46734143692805)) (node (lf 108203214782563847118569510) (lf 1130531060959739942) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3359067) (lf 1071938082557263892) (lf 3359067) (lf 3359067))) (node (node (lf 14966579355) (lf 1035927976698888244) (lf 14966579355) (lf 14966579355)) (node (lf 119310502109321) (lf 138000118751274) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927409) (lf 134705744511056) (lf 16040927409) (lf 16040927409)) (node (lf 123155772432412) (lf 999917870841004064) (lf 123155772432412) (lf 123155772432412)))) (node (node (node (lf 11074084997) (lf 1035933476740448320) (lf 891820490707484740) (lf 11074084997)) (node (lf 1433647) (lf 954863182332723254) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834291348) (lf 1103489670777962516) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3285391) (lf 8781397851398063046664) (lf 3285391) (lf 3285391))) (node (node (lf 1140957193) (lf 1116978477548339228) (lf 1140957193) (lf 1140957193)) (node (lf 3959840795) (lf 1035953265466703930) (lf 3959840795) (lf 3959840795)) (node (lf 6376087639) (lf 134703462531104) (lf 6376087639) (lf 6376087639)) (node (lf 3359031) (lf 891813890684928012) (lf 3359031) (lf 3359031))) (node (node (lf 118759605043336) (lf 9150404810258172526636) (lf 118759605043336) (lf 118759605043336)) (node (lf 14295801989) (lf 9150620998433449492552) (lf 14295801989) (lf 14295801989)) (node (lf 9076870068535266164902) (lf 1130512369932877872) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359083) (lf 972878684648833046) (lf 3359083) (lf 3359083))) (node (node (lf 12013887651) (lf 123158187737140) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 137999716253704) (lf 14698504387) (lf 14698504387)) (node (lf 2007251) (lf 6272523563778688778248) (lf 2007251) (lf 2007251)) (node (lf 1026915282369413164) (lf 118759605174360) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 1630343) (lf 116557292945492) (lf 1071967774337515594) (lf 1630343)) (node (lf 16040452263) (lf 9150566945342316298294) (lf 16040452263) (lf 16040452263)) (node (lf 1549287205854937160) (lf 137999716368406) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3162383) (lf 1071957875511640072) (lf 3162383) (lf 3162383))) (node (node (lf 1812127763) (lf 7379562406379015110684) (lf 1812127763) (lf 1812127763)) (node (lf 450607) (lf 8412670166292385923136) (lf 450607) (lf 450607)) (node (lf 1859683) (lf 134701986906160) (lf 1859683) (lf 1859683)) (node (lf 3227973) (lf 693635711844433940) (lf 3227973) (lf 3227973))) (node (node (lf 1286173) (lf 9150449846254446313516) (lf 1286173) (lf 1286173)) (node (lf 1035937878814244998) (lf 1117009263874359380) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16712016103) (lf 134704671424600) (lf 16712016103) (lf 16712016103)) (node (lf 3408249) (lf 6272640667264605274138) (lf 3408249) (lf 3408249))) (node (node (lf 30239724199971) (lf 116555346772020) (lf 30239724199971) (lf 30239724199971)) (node (lf 5302214727) (lf 1130522262853320712) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 7453151213295266594824) (lf 958517) (lf 958517)) (node (lf 9329000500) (lf 828759099599880230) (lf 9329000500) (lf 9329000500))))) (node (node (node (node (lf 286739) (lf 119855827861562) (lf 7969786166841337839658) (lf 286739)) (node (lf 90068884478223274941366282) (lf 136347495776308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839167571) (lf 1130500272888872972) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988264583272) (lf 6272586614173472079880) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 9887652990688889487364) (lf 15033253899) (lf 999907975236288582) (lf 9887652990688889487364)) (node (lf 169332575739954) (lf 109956934729786) (lf 169332575739954) (lf 169332575739954)) (node (lf 12765570287955625001034) (lf 137999044313114) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3211553) (lf 8781623031379431981064) (lf 3211553) (lf 3211553))) (node (node (lf 10537312389) (lf 1116978477548617756) (lf 10537312389) (lf 10537312389)) (node (lf 14161584323) (lf 1026926275271098432) (lf 14161584323) (lf 14161584323)) (node (lf 1099005867797004484) (lf 101166210785318) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3375445) (lf 101165002522644) (lf 3375445) (lf 3375445))) (node (node (lf 1302559) (lf 1117015864433901612) (lf 1302559) (lf 1302559)) (node (lf 57730333810761) (lf 125359358820452) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742821) (lf 1130531063107223622) (lf 7315742821) (lf 7315742821)) (node (lf 85770966892555) (lf 891803990382395424) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 1335443) (lf 136348770959418) (lf 972878686393663536) (lf 1335443)) (node (lf 103915728511147) (lf 8412580088802280210486) (lf 103915728511147) (lf 103915728511147)) (node (lf 102762974708232082422267924) (lf 1130485979774369812) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007229) (lf 792723703497883656) (lf 2007229) (lf 2007229))) (node (node (lf 1695889) (lf 7379472334386467536924) (lf 1695889) (lf 1695889)) (node (lf 828762948696850582) (lf 126450683002938) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6241820701) (lf 1130525562596212762) (lf 6241820701) (lf 6241820701)) (node (lf 3391789) (lf 747674506507845644) (lf 3391789) (lf 3391789))) (node (node (lf 14563860629) (lf 123156845461548) (lf 14563860629) (lf 14563860629)) (node (lf 117111478853827) (lf 1117002666804428872) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407277777063) (lf 1130511270018580522) (lf 131407277777063) (lf 131407277777063)) (node (lf 3318163) (lf 8191048005539336503318) (lf 3318163) (lf 3318163))) (node (node (lf 1297054836638056464) (lf 109955995090996) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 972888033719779464) (lf 16845283408) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15973810352) (lf 1130525566756962392) (lf 15973810352) (lf 15973810352)) (node (lf 1116978478823964700) (lf 891803996690890790) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 13221601413) (lf 1116998270033264704) (lf 999906881764573252) (lf 13221601413)) (node (lf 7449485359) (lf 954863183674900534) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 1130514567077117972) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 8191120055436793167880) (lf 3547567) (lf 3547567))) (node (node (lf 2214731785) (lf 819740899860201500) (lf 2214731785) (lf 2214731785)) (node (lf 12953559213) (lf 1117019159478976570) (lf 12953559213) (lf 12953559213)) (node (lf 123160269373646) (lf 16844980256) (lf 123160269373646) (lf 123160269373646)) (node (lf 3440955) (lf 882782498147827724) (lf 3440955) (lf 3440955))) (node (node (lf 85231410240267290920763402) (lf 981879282807029804) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1630279) (lf 1035944469373567060) (lf 1630279) (lf 1630279)) (node (lf 57731273498697) (lf 1103500667773452336) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211631) (lf 891795194960723990) (lf 3211631) (lf 3211631))) (node (node (lf 125905692565637) (lf 1116998268757737524) (lf 125905692565637) (lf 125905692565637)) (node (lf 14832722061) (lf 1103478674856214536) (lf 14832722061) (lf 14832722061)) (node (lf 2023635) (lf 630578719991365640) (lf 2023635) (lf 2023635)) (node (lf 9328607284) (lf 108862657658950) (lf 9328607284) (lf 9328607284)))) (node (node (node (lf 13490004101) (lf 15033491542) (lf 130854232637520) (lf 13490004101)) (node (lf 11215908654132681342992) (lf 1117015865104990262) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101272277) (lf 134702523662358) (lf 15101272277) (lf 15101272277)) (node (lf 3293455) (lf 7969876220142187741192) (lf 3293455) (lf 3293455))) (node (node (lf 10403094675) (lf 1008911880116764700) (lf 10403094675) (lf 10403094675)) (node (lf 4362477601) (lf 981890277923536960) (lf 4362477601) (lf 4362477601)) (node (lf 6913024035) (lf 134703329083460) (lf 6913024035) (lf 6913024035)) (node (lf 3211591) (lf 101165002129428) (lf 3211591) (lf 3211591))) (node (node (lf 51129237069845) (lf 8412616112101741101100) (lf 51129237069845) (lf 51129237069845)) (node (lf 44535120453701) (lf 15033253974) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638241481) (lf 1103490773510832196) (lf 15638241481) (lf 15638241481)) (node (lf 3506553) (lf 8191102050933888303130) (lf 3506553) (lf 3506553))) (node (node (lf 819750800901554310) (lf 126450683002932) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 1130531058946473992) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 8559955857719852957704) (lf 2023543) (lf 2023543)) (node (lf 100064886734902) (lf 101166210482214) (lf 100064886734902) (lf 100064886734902))))) (node (node (node (node (lf 1106053) (lf 15032860683) (lf 1071957877793341482) (lf 1106053)) (node (lf 95669055742090) (lf 100061329965110) (lf 95669055742090) (lf 95669055742090)) (node (lf 14698586323) (lf 1103490769752735756) (lf 14698586323) (lf 14698586323)) (node (lf 136904835801273) (lf 693629114774667272) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10537246853) (lf 136354475212811) (lf 8781623065464292442182) (lf 10537246853)) (node (lf 3691405351) (lf 1035937872303685690) (lf 3691405351) (lf 3691405351)) (node (lf 122610379350171) (lf 765696606900404250) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326241) (lf 6272559594774731063308) (lf 3326241) (lf 3326241))) (node (node (lf 954848892909928580) (lf 1026943870812586012) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 15235342531) (lf 1116998268758081600) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 1103490771497566246) (lf 1892455) (lf 1892455)) (node (lf 3539285) (lf 882786896194338836) (lf 3539285) (lf 3539285))) (node (node (lf 6375612447) (lf 1116987273641803820) (lf 6375612447) (lf 6375612447)) (node (lf 99135754527527676485877828) (lf 136354475212906) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449960551) (lf 1130525565817438282) (lf 7449960551) (lf 7449960551)) (node (lf 819740903416971292) (lf 12348686368) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 872488965) (lf 954868679756480519) (lf 882802289357127728) (lf 872488965)) (node (lf 97318390243469) (lf 7822320307239519846454) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 137998641659924) (lf 117112149942421) (lf 117112149942421)) (node (lf 974943) (lf 1044925282631090184) (lf 974943) (lf 974943))) (node (node (lf 1302663) (lf 9150359765465805717532) (lf 1302663) (lf 1302663)) (node (lf 1107986675685179542) (lf 1026940568519524410) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14832853149) (lf 16845668384) (lf 14832853149) (lf 14832853149)) (node (lf 3178801) (lf 765702106002046988) (lf 3178801) (lf 3178801))) (node (node (lf 12416360585) (lf 819749694074175532) (lf 12416360585) (lf 12416360585)) (node (lf 125908377182403) (lf 9150566955237920948296) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407143526567) (lf 1103500667370799146) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424613) (lf 90170020462614) (lf 3424613) (lf 3424613))) (node (node (lf 2886000675) (lf 15032860724) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1130484879457419272) (lf 1663051) (lf 1663051)) (node (lf 974899) (lf 1130534363252768862) (lf 974899) (lf 974899)) (node (lf 900814488306286599) (lf 101166479605802) (lf 900814488306286599) (lf 900814488306286599)))) (node (node (node (lf 1105927) (lf 123158725189704) (lf 108863999836230) (lf 1105927)) (node (lf 385063) (lf 1026920777310191670) (lf 385063) (lf 385063)) (node (lf 103367511432038939215151174) (lf 1130525562193559572) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260681) (lf 792708306576998408) (lf 3260681) (lf 3260681))) (node (node (lf 5436088337) (lf 819740901202378780) (lf 5436088337) (lf 5436088337)) (node (lf 4362559543) (lf 8043681241621995257920) (lf 4362559543) (lf 4362559543)) (node (lf 123160269275294) (lf 138003608223776) (lf 123160269275294) (lf 123160269275294)) (node (lf 3244351) (lf 738672812193136660) (lf 3244351) (lf 3244351))) (node (node (lf 87421711769747) (lf 94565114003500) (lf 87421711769747) (lf 87421711769747)) (node (lf 98530627489893313900199942) (lf 9150566961834990714964) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274569) (lf 1130531061630828592) (lf 7047274569) (lf 7047274569)) (node (lf 3482023) (lf 90170288504858) (lf 3482023) (lf 3482023))) (node (node (lf 125355399856260) (lf 1026930672914726964) (lf 125355399856260) (lf 125355399856260)) (node (lf 14765605004) (lf 1103489669972656136) (lf 14765605004) (lf 14765605004)) (node (lf 2056371) (lf 5534689829625983565832) (lf 2056371) (lf 2056371)) (node (lf 15033491508) (lf 127554355527760) (lf 15033491508) (lf 15033491508)))) (node (node (node (lf 106507) (lf 126450683002891) (lf 1044957171689521246) (lf 106507)) (node (lf 11879686289) (lf 9150620988537844842550) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930377) (lf 1130512368188047382) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277077) (lf 891787498379329544) (lf 3277077) (lf 3277077))) (node (node (lf 12013723795) (lf 9150449837458353291292) (lf 12013723795) (lf 12013723795)) (node (lf 12953551032) (lf 105560230510656) (lf 12953551032) (lf 12953551032)) (node (lf 15504007363) (lf 138002266619978) (lf 15504007363) (lf 15504007363)) (node (lf 3408201) (lf 792723704303190036) (lf 3408201) (lf 3408201))) (node (node (lf 10478164980977407000588) (lf 8412670155297269645356) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 48933703852103) (lf 1117018059967332438) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030211084363) (lf 1103500669115629636) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375485) (lf 891813891624452122) (lf 3375485) (lf 3375485))) (node (node (lf 8486322024707295297670) (lf 1026940568519524404) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040714443) (lf 1103464381473275916) (lf 16040714443) (lf 16040714443)) (node (lf 8121147447) (lf 6272568599774962565128) (lf 8121147447) (lf 8121147447)) (node (lf 981884783653765174) (lf 1071957877524906022) (lf 981884783653765174) (lf 981884783653765174)))))) (node (node (node (node (node (lf 90117) (lf 100064618692662) (lf 7969885243834116915238) (lf 90117)) (node (lf 162734700625958) (lf 15033253940) (lf 162734700625958) (lf 162734700625958)) (node (lf 184723389923400) (lf 137998104789004) (lf 184723389923400) (lf 184723389923400)) (node (lf 7986798647) (lf 675614716265152520) (lf 7986798647) (lf 7986798647))) (node (node (lf 1269899) (lf 119856096428122) (lf 972885277557784644) (lf 1269899)) (node (lf 3959857203) (lf 981890277923356730) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 1130522263792844822) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 8191264170624869285896) (lf 3326231) (lf 3326231))) (node (node (lf 1220629) (lf 900805694495195164) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 981890278997311552) (lf 4765294659) (lf 4765294659)) (node (lf 13134568226422340206660) (lf 138003608797278) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3293515) (lf 7305658332095684329492) (lf 3293515) (lf 3293515))) (node (node (lf 121506572181645) (lf 1026915279752052780) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259986953) (lf 123159932911706) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030076801067) (lf 1130514570432561222) (lf 61030076801067) (lf 61030076801067)) (node (lf 3506557) (lf 972862187813601306) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1138823) (lf 126450682773515) (lf 972870983906623530) (lf 1138823)) (node (lf 59926672416811) (lf 100062672142390) (lf 59926672416811) (lf 59926672416811)) (node (lf 981901281160872082) (lf 1103500665357533196) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1121530463204868280) (lf 891787497707929608) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 647199) (lf 126453166194790) (lf 8560289168072744091736) (lf 647199)) (node (lf 11437512780695877238806) (lf 123159530078266) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956933029675162) (lf 1130511268944838682) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3457321) (lf 7305586270103599759372) (lf 3457321) (lf 3457321))) (node (node (lf 84023517546408279781031942) (lf 1026906484061798428) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 46734143692867) (lf 954873079279550536) (lf 46734143692867) (lf 46734143692867)) (node (lf 108203214782563847118798918) (lf 1130522264866586662) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490135) (lf 8781541973183208931348) (lf 3490135) (lf 3490135))) (node (node (lf 6375596055) (lf 981884780365135924) (lf 6375596055) (lf 6375596055)) (node (lf 119310502125705) (lf 137999045009434) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911055) (lf 138003205521488) (lf 16040911055) (lf 16040911055)) (node (lf 123155771523079) (lf 972886377069330464) (lf 123155771523079) (lf 123155771523079)))) (node (node (node (lf 4630683653) (lf 1026926277217255488) (lf 1044931877553176624) (lf 4630683653)) (node (lf 846773498580123788) (lf 8486403093894271664182) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 9003002018649834406036) (lf 1130500273425743892) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195139) (lf 7305658325498614562824) (lf 3195139) (lf 3195139))) (node (node (lf 1695919) (lf 1026906483658752028) (lf 1695919) (lf 1695919)) (node (lf 16711688377) (lf 126458870415418) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 16845832224) (lf 14832803997) (lf 14832803997)) (node (lf 3473717) (lf 7305658327697637818380) (lf 3473717) (lf 3473717))) (node (node (lf 118757323341960) (lf 8412535047308448284716) (lf 118757323341960) (lf 118757323341960)) (node (lf 117111478853765) (lf 8486529204579442917448) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076870068535266394278) (lf 1130534359763107882) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408231) (lf 7305703369191469744150) (lf 3408231) (lf 3408231))) (node (node (lf 11476983971) (lf 954868679756480564) (lf 11476983971) (lf 11476983971)) (node (lf 12175328519692063694858) (lf 134699301470216) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2023669) (lf 630578716770140168) (lf 2023669) (lf 2023669)) (node (lf 981879286095626284) (lf 107764488896580) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 1122439) (lf 109960223342664) (lf 111063023091786) (lf 1122439)) (node (lf 16040468655) (lf 8412697182392592056374) (lf 16040468655) (lf 16040468655)) (node (lf 66526426882133) (lf 134700240994326) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 972878683709308936) (lf 3260685) (lf 3260685))) (node (node (lf 1204243) (lf 1026906483658801180) (lf 1204243) (lf 1204243)) (node (lf 532511) (lf 954868679890862144) (lf 532511) (lf 532511)) (node (lf 15101313244) (lf 137999850700838) (lf 15101313244) (lf 15101313244)) (node (lf 3547567) (lf 6272586620770541846548) (lf 3547567) (lf 3547567))) (node (node (lf 981871590655615114) (lf 8412580083304722071596) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 127007486189767) (lf 8486529211176512684116) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638257893) (lf 138002266783818) (lf 15638257893) (lf 15638257893)) (node (lf 3506547) (lf 972862187813208090) (lf 3506547) (lf 3506547))) (node (node (lf 6912532515) (lf 123159530078260) (lf 6912532515) (lf 6912532515)) (node (lf 5436465223) (lf 134699301863432) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 828743704423596040) (lf 991349) (lf 991349)) (node (lf 7113965575) (lf 7453250308979743342630) (lf 7113965575) (lf 7113965575))))) (node (node (node (node (lf 155655) (lf 109960223064122) (lf 1044926379995037734) (lf 155655)) (node (lf 58827026571307) (lf 1117018059967332404) (lf 58827026571307) (lf 58827026571307)) (node (lf 1513254010252492816) (lf 1130494775330652172) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16577781943) (lf 693629111553441800) (lf 16577781943) (lf 16577781943))) (node (node (lf 24740957921293) (lf 125359358771211) (lf 8781623064364780814404) (lf 24740957921293)) (node (lf 3691405347) (lf 105560230330426) (lf 3691405347) (lf 3691405347)) (node (lf 52232909905995) (lf 1130531059885998102) (lf 52232909905995) (lf 52232909905995)) (node (lf 3293467) (lf 1071931485487497224) (lf 3293467) (lf 3293467))) (node (node (lf 10537312403) (lf 123155771998236) (lf 10537312403) (lf 10537312403)) (node (lf 5033746499) (lf 123158188081216) (lf 5033746499) (lf 5033746499)) (node (lf 128108474425541) (lf 138004682539118) (lf 128108474425541) (lf 128108474425541)) (node (lf 3244369) (lf 792714903646765076) (lf 3244369) (lf 3244369))) (node (node (lf 990895282651873420) (lf 9150566939844758159404) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57730333745221) (lf 1035947768177016922) (lf 57730333745221) (lf 57730333745221)) (node (lf 13355938164705535475754) (lf 1103503967784779846) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3408255) (lf 108862657576992) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1204363) (lf 7114014731) (lf 891813893100847152) (lf 1204363)) (node (lf 1351139264859291660) (lf 864791189785149494) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 48933972254741) (lf 1103512759985618956) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056413) (lf 1044909887320227848) (lf 2056413) (lf 2056413))) (node (node (lf 1187975) (lf 6715389547731715719196) (lf 1187975) (lf 1187975)) (node (lf 135802102669479) (lf 119852807929914) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 137999044706330) (lf 1810525) (lf 1810525)) (node (lf 3260715) (lf 828747003226963980) (lf 3260715) (lf 3260715))) (node (node (lf 819742003734659206) (lf 819749693805723692) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55531042021381) (lf 1026930672914841672) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108608643271) (lf 1130534359494672422) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391835) (lf 693636808134836246) (lf 3391835) (lf 3391835))) (node (node (lf 14966579351) (lf 100062672109620) (lf 14966579351) (lf 14966579351)) (node (lf 128106595131529) (lf 138000521404464) (lf 128106595131529) (lf 128106595131529)) (node (lf 1949928) (lf 138004279394384) (lf 1949928) (lf 1949928)) (node (lf 1035913685262712860) (lf 765703207124287526) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 13221568645) (lf 105560230330375) (lf 909834889216999492) (lf 13221568645)) (node (lf 3288719403) (lf 1008922876978036790) (lf 3288719403) (lf 3288719403)) (node (lf 48934106587159) (lf 1130511268542185492) (lf 48934106587159) (lf 48934106587159)) (node (lf 3318163) (lf 828755799051681800) (lf 3318163) (lf 3318163))) (node (node (lf 2214731789) (lf 819740897981153308) (lf 2214731789) (lf 2214731789)) (node (lf 3959775259) (lf 125351439925306) (lf 3959775259) (lf 3959775259)) (node (lf 12913148743045081579550) (lf 138001997414432) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3522871) (lf 101164465651724) (lf 3522871) (lf 3522871))) (node (node (lf 1269787) (lf 864785690750566444) (lf 1269787) (lf 1269787)) (node (lf 15369543813) (lf 1117002666804592712) (lf 15369543813) (lf 15369543813)) (node (lf 9076870067985174806694) (lf 1130514568956166192) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391851) (lf 999900282413105174) (lf 3391851) (lf 3391851))) (node (node (lf 15235113123) (lf 1026926274868150324) (lf 15235113123) (lf 15235113123)) (node (lf 981897982089117834) (lf 1103473177297993736) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007219) (lf 6493884492663606050824) (lf 2007219) (lf 2007219)) (node (lf 1035922481624170540) (lf 127555698196584) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 1122313) (lf 123159530496084) (lf 118759604551760) (lf 1122313)) (node (lf 1450033) (lf 1026943872557416502) (lf 1450033) (lf 1450033)) (node (lf 1549304248486510664) (lf 1130494776001740822) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3211535) (lf 7305793433487435923464) (lf 3211535) (lf 3211535))) (node (node (lf 3422773267) (lf 7822284264148849655836) (lf 3422773267) (lf 3422773267)) (node (lf 450591) (lf 8486457142587358347328) (lf 450591) (lf 450591)) (node (lf 6913040483) (lf 138000521789488) (lf 6913040483) (lf 6913040483)) (node (lf 3260741) (lf 90169885851668) (lf 3260741) (lf 3260741))) (node (node (lf 18143888236565) (lf 7822320301741961707564) (lf 18143888236565) (lf 18143888236565)) (node (lf 1035941177416278150) (lf 123159932780630) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15638257865) (lf 134705074077790) (lf 15638257865) (lf 15638257865)) (node (lf 3424633) (lf 828753601236353050) (lf 3424633) (lf 3424633))) (node (node (lf 88859811120685952352403462) (lf 1117009263874179124) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 1103503963624030216) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 666607517010395144) (lf 2040053) (lf 2040053)) (node (lf 136347495333899) (lf 882806693175001126) (lf 136347495333899) (lf 136347495333899))))) (node (node (node (node (lf 548883) (lf 119856096297018) (lf 891813892698193962) (lf 548883)) (node (lf 90068884532267570048622602) (lf 864791188308705334) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107603027) (lf 134702523580428) (lf 6107603027) (lf 6107603027)) (node (lf 1693419988264583256) (lf 828747002958528520) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 9731940485) (lf 15033524330) (lf 1044943972181082182) (lf 9731940485)) (node (lf 1387172460461703188) (lf 981894675969933370) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 12765570287955625000986) (lf 134701181517850) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244321) (lf 8560289124092278980616) (lf 3244321) (lf 3244321))) (node (node (lf 14295474325) (lf 1008926173768138780) (lf 14295474325) (lf 14295474325)) (node (lf 15235326147) (lf 9150611986836148224064) (lf 15235326147) (lf 15235326147)) (node (lf 1099005867797004452) (lf 134702523793446) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3391829) (lf 972878684514615316) (lf 3391829) (lf 3391829))) (node (node (lf 2214846491) (lf 9150611975841031946284) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852041) (lf 1117018066946818148) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742765) (lf 1130534361642156102) (lf 7315742765) (lf 7315742765)) (node (lf 9328607239) (lf 91264834125856) (lf 9328607239) (lf 9328607239)))) (node (node (node (lf 1597587) (lf 900825487650652224) (lf 1044936280431722544) (lf 1597587)) (node (lf 97318390292621) (lf 8486367065097252634678) (lf 97318390292621) (lf 97318390292621)) (node (lf 102762974726246480931749908) (lf 1103466581033435156) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1810621) (lf 101166076723208) (lf 1810621) (lf 1810621))) (node (node (lf 1302667) (lf 1008900885000323100) (lf 1302667) (lf 1302667)) (node (lf 1107986675685277862) (lf 7114244154) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 15101305051) (lf 1130531060154433562) (lf 15101305051) (lf 15101305051)) (node (lf 3440941) (lf 765688905285763084) (lf 3440941) (lf 3440941))) (node (node (lf 12416376969) (lf 1026915279751774252) (lf 12416376969) (lf 12416376969)) (node (lf 125907571876035) (lf 1008926176720928840) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805324288199) (lf 1130512369530224682) (lf 135805324288199) (lf 135805324288199)) (node (lf 3514795) (lf 891795194289324054) (lf 3514795) (lf 3514795))) (node (node (lf 1297071879269629980) (lf 116553870164020) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 1044945627757707400) (lf 138004682154094) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1900720) (lf 1103509466550960216) (lf 1900720) (lf 1900720)) (node (lf 94567328546860) (lf 91270471614502) (lf 94567328546860) (lf 94567328546860)))) (node (node (node (lf 11074183301) (lf 954873081225707592) (lf 1044942878038360132) (lf 11074183301)) (node (lf 3154468903) (lf 9150539923744552026166) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 134700107169812) (lf 47834326425623) (lf 47834326425623)) (node (lf 3178761) (lf 828759097586614280) (lf 3178761) (lf 3178761))) (node (node (lf 3288473609) (lf 1008906382558543900) (lf 3288473609) (lf 3288473609)) (node (lf 12953559197) (lf 136347495776314) (lf 12953559197) (lf 12953559197)) (node (lf 1008928926708908190) (lf 134704670638112) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473723) (lf 1044912086343876620) (lf 3473723) (lf 3473723))) (node (node (lf 85232590831888008332066826) (lf 123156845510700) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 47833655337027) (lf 1117009263874195540) (lf 47833655337027) (lf 47833655337027)) (node (lf 7047274597) (lf 1130522265537675312) (lf 7047274597) (lf 7047274597)) (node (lf 3285391) (lf 8191246163922941165590) (lf 3285391) (lf 3285391))) (node (node (lf 94569074278532) (lf 109956934729780) (lf 94569074278532) (lf 94569074278532)) (node (lf 14832672909) (lf 1130500272620437512) (lf 14832672909) (lf 14832672909)) (node (lf 2023603) (lf 8190984947447971807240) (lf 2023603) (lf 2023603)) (node (lf 105557411659787) (lf 972886382169751622) (lf 105557411659787) (lf 105557411659787)))) (node (node (node (lf 13490069641) (lf 15033090059) (lf 999917876880851032) (lf 13490069641)) (node (lf 11879702701) (lf 8486529194683838267446) (lf 11879702701) (lf 11879702701)) (node (lf 136903762026697) (lf 138001058545686) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326223) (lf 8191237149027105013768) (lf 3326223) (lf 3326223))) (node (node (lf 12013707411) (lf 8412580074508629049372) (lf 12013707411) (lf 12013707411)) (node (lf 175926222913568) (lf 123158187917376) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504023779) (lf 134703463301190) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 891794094777696276) (lf 3227975) (lf 3227975))) (node (node (lf 51129237069837) (lf 8486403088396713525292) (lf 51129237069837) (lf 51129237069837)) (node (lf 48933166964805) (lf 136354475212886) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835899593) (lf 1130512371275055172) (lf 136904835899593) (lf 136904835899593)) (node (lf 3539321) (lf 7305703371390492999706) (lf 3539321) (lf 3539321))) (node (node (lf 1035923583015338118) (lf 7114244148) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 1130534357481406472) (lf 7449862223) (lf 7449862223)) (node (lf 991351) (lf 8781316786604770230280) (lf 991351) (lf 991351)) (node (lf 864791193073483830) (lf 972878685722574886) (lf 864791193073483830) (lf 864791193073483830))))) (node (node (node (node (lf 1138821) (lf 15033524282) (lf 7969876238833885413418) (lf 1138821)) (node (lf 94569476931722) (lf 981884780365168694) (lf 94569476931722) (lf 94569476931722)) (node (lf 14295916739) (lf 1130512367516958732) (lf 14295916739) (lf 14295916739)) (node (lf 1121531563521933528) (lf 90169080545288) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11610988677) (lf 136354475368568) (lf 8560289158177139441734) (lf 11610988677)) (node (lf 3691405335) (lf 109958276907066) (lf 3691405335) (lf 3691405335)) (node (lf 122610245066955) (lf 1130496975293464602) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 828743704692031500) (lf 3227943) (lf 3227943))) (node (node (lf 1237015) (lf 1035951070067343388) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 954873077937373256) (lf 14161633475) (lf 14161633475)) (node (lf 61029942616135) (lf 1130512369261789222) (lf 61029942616135) (lf 61029942616135)) (node (lf 3359063) (lf 7453376399873705295892) (lf 3359063) (lf 3359063))) (node (node (lf 2080595991) (lf 100059450884148) (lf 2080595991) (lf 2080595991)) (node (lf 119310502125765) (lf 9150621013826612281444) (lf 119310502125765) (lf 119310502125765)) (node (lf 61030076833871) (lf 1103509465611436106) (lf 61030076833871) (lf 61030076833871)) (node (lf 85771235573788) (lf 118759604551712) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1409359877) (lf 105562176667712) (lf 891809488611885104) (lf 1409359877)) (node (lf 103915728511117) (lf 900819986804178998) (lf 103915728511117) (lf 103915728511117)) (node (lf 121510599237829) (lf 134701181468692) (lf 121510599237829) (lf 121510599237829)) (node (lf 909407) (lf 6272640657369000624136) (lf 909407) (lf 909407))) (node (node (lf 1433735) (lf 819740897712701468) (lf 1433735) (lf 1433735)) (node (lf 1107986125593821334) (lf 1035947767908483130) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305045) (lf 137999849668640) (lf 15101305045) (lf 15101305045)) (node (lf 3309873) (lf 101166076755980) (lf 3309873) (lf 3309873))) (node (node (lf 14563844233) (lf 7379517379178834346028) (lf 14563844233) (lf 14563844233)) (node (lf 14295834821) (lf 1026943873765376072) (lf 14295834821) (lf 14295834821)) (node (lf 135805726941383) (lf 1130522265135022122) (lf 135805726941383) (lf 135805726941383)) (node (lf 3457381) (lf 828753600967917590) (lf 3457381) (lf 3457381))) (node (node (lf 11208532131) (lf 125351036928052) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 1103464381204840456) (lf 58829979639883) (lf 58829979639883)) (node (lf 811091) (lf 1130534363923857512) (lf 811091) (lf 811091)) (node (lf 900814492534374444) (lf 101166882258992) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 73735) (lf 1026930675263766600) (lf 972886383511928902) (lf 73735)) (node (lf 7449468967) (lf 1035927976699150390) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 1103509461987557396) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 882806691161735176) (lf 3326217) (lf 3326217))) (node (node (lf 5436219409) (lf 9150404801462079504412) (lf 5436219409) (lf 5436219409)) (node (lf 4362559535) (lf 1008916280579260480) (lf 4362559535) (lf 4362559535)) (node (lf 122610177917086) (lf 134705744511008) (lf 122610177917086) (lf 122610177917086)) (node (lf 3277119) (lf 7305586274501646270484) (lf 3277119) (lf 3277119))) (node (node (lf 120407194837147) (lf 1116987273641410604) (lf 120407194837147) (lf 120407194837147)) (node (lf 98531217785703672605851654) (lf 1026943874570682452) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500738633) (lf 1130534360165761072) (lf 66527500738633) (lf 66527500738633)) (node (lf 3359091) (lf 747682203089240090) (lf 3359091) (lf 3359091))) (node (node (lf 1026915284114751620) (lf 1035937872303685684) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120959836651660) (lf 1130511267736879112) (lf 120959836651660) (lf 120959836651660)) (node (lf 1859795) (lf 666607513789169672) (lf 1859795) (lf 1859795)) (node (lf 15033524276) (lf 999917875538673752) (lf 15033524276) (lf 15033524276)))) (node (node (node (lf 221195) (lf 123159933149274) (lf 1071978769453793374) (lf 221195)) (node (lf 12953460881) (lf 1116992771199942710) (lf 12953460881) (lf 12953460881)) (node (lf 15101272265) (lf 1130514567211335702) (lf 15101272265) (lf 15101272265)) (node (lf 3162391) (lf 7969885227341442498568) (lf 3162391) (lf 3162391))) (node (node (lf 14161207443) (lf 900805693153017884) (lf 14161207443) (lf 14161207443)) (node (lf 12953551024) (lf 1116998268757917760) (lf 12953551024) (lf 12953551024)) (node (lf 15504007331) (lf 16443015248) (lf 15504007331) (lf 15504007331)) (node (lf 3457353) (lf 101166076821524) (lf 3457353) (lf 3457353))) (node (node (lf 86322065875085) (lf 8486457131592242069548) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874311) (lf 1117019159478976598) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030211084331) (lf 1130525565414785092) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391869) (lf 101165405175834) (lf 3391869) (lf 3391869))) (node (node (lf 3288653833) (lf 119853881704500) (lf 3288653833) (lf 3288653833)) (node (lf 14966972615) (lf 1130485979237498892) (lf 14966972615) (lf 14966972615)) (node (lf 974951) (lf 828744803935240200) (lf 974951) (lf 974951)) (node (lf 123157517230134) (lf 7305793449980110340134) (lf 123157517230134) (lf 123157517230134)))))) (node (node (node (node (node (lf 155653) (lf 100064887128118) (lf 8560181054193896308774) (lf 155653)) (node (lf 162734700544008) (lf 136354475212852) (lf 162734700544008) (lf 162734700544008)) (node (lf 1513254010252492816) (lf 134701181403148) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 7986667575) (lf 7969669054559328321544) (lf 7986667575) (lf 7986667575))) (node (node (lf 1400971) (lf 1117012562409111559) (lf 1044942872669454404) (lf 1400971)) (node (lf 3557187619) (lf 123158187737146) (lf 3557187619) (lf 3557187619)) (node (lf 52233044189259) (lf 1103503964563554326) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195163) (lf 972852292208951304) (lf 3195163) (lf 3195163))) (node (node (lf 46732801187861) (lf 9150485866255372320796) (lf 46732801187861) (lf 46732801187861)) (node (lf 5033730115) (lf 9150566950839874437184) (lf 5033730115) (lf 5033730115)) (node (lf 13134604255219359170628) (lf 134705745002600) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3342667) (lf 747678907372978196) (lf 3342667) (lf 3342667))) (node (node (lf 846763051944411276) (lf 1008926174841880620) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933703852101) (lf 1117015867520909402) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 134703462613062) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539325) (lf 8781623041275036631066) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1204359) (lf 126453166161978) (lf 8191327239711350259754) (lf 1204359)) (node (lf 59926403964941) (lf 1116992771199549494) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 1103503963892465676) (lf 1744981) (lf 1744981)) (node (lf 2056411) (lf 74772159660040) (lf 2056411) (lf 2056411))) (node (node (lf 647215) (lf 1117019159478976523) (lf 647215) (lf 647215)) (node (lf 101717107957927) (lf 1026937269984591930) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029609626) (lf 1103490770692259866) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162411) (lf 738675010679554060) (lf 3162411) (lf 3162411))) (node (node (lf 10671546515) (lf 9150611967044938924060) (lf 10671546515) (lf 10671546515)) (node (lf 55531042021443) (lf 9150539933640156676168) (lf 55531042021443) (lf 55531042021443)) (node (lf 108203214782563847118798886) (lf 1103503965637296166) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178841) (lf 972858889278717972) (lf 3178841) (lf 3178841))) (node (node (lf 778271) (lf 123157516566580) (lf 778271) (lf 778271)) (node (lf 128106595147913) (lf 16845283360) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911023) (lf 134705073340496) (lf 16040911023) (lf 16040911023)) (node (lf 123155772399644) (lf 1044943972181000224) (lf 123155772399644) (lf 123155772399644)))) (node (node (node (lf 9463472261) (lf 1026926277485690944) (lf 8191327243009885143088) (lf 9463472261)) (node (lf 846771849111306380) (lf 900819988146356278) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 9002984002601856041108) (lf 134702523645972) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227907) (lf 7453232278088559411208) (lf 3227907) (lf 3227907))) (node (node (lf 7600842271574581133446) (lf 1035913683047710748) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136352328261814) (lf 15033253946) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810589) (lf 134703328296992) (lf 1810589) (lf 1810589)) (node (lf 3506485) (lf 828759097855049740) (lf 3506485) (lf 3506485))) (node (node (lf 118759605059732) (lf 8486322023603420708908) (lf 118759605059732) (lf 118759605059732)) (node (lf 125907571875973) (lf 9150611991234194735176) (lf 125907571875973) (lf 125907571875973)) (node (lf 8781695141208057757862) (lf 134702523875376) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457383) (lf 891813891356016662) (lf 3457383) (lf 3457383))) (node (node (lf 12013854883) (lf 105558888153140) (lf 12013854883) (lf 12013854883)) (node (lf 99740291233317385788735498) (lf 137997836353544) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056437) (lf 738667313829609480) (lf 2056437) (lf 2056437)) (node (lf 123156846141484) (lf 108864000524358) (lf 123156846141484) (lf 123156846141484)))) (node (node (node (lf 1237127) (lf 1117002667811340360) (lf 972888582535184458) (lf 1237127)) (node (lf 11745452199) (lf 8486484158687564480566) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 137998775877654) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293453) (lf 999900281473581064) (lf 3293453) (lf 3293453))) (node (node (lf 1543675923) (lf 85769020981276) (lf 1543675923) (lf 1543675923)) (node (lf 483383) (lf 8043735284817523802176) (lf 483383) (lf 483383)) (node (lf 15101313240) (lf 134701584252970) (lf 15101313240) (lf 15101313240)) (node (lf 3178821) (lf 828747003763834900) (lf 3178821) (lf 3178821))) (node (node (lf 981870491076804746) (lf 8486367059599694495788) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 927851487757353094) (lf 1026937270387376212) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136904835916005) (lf 16443179088) (lf 136904835916005) (lf 136904835916005)) (node (lf 3252619) (lf 765702106941571098) (lf 3252619) (lf 3252619))) (node (node (lf 3691372583) (lf 1026937269984591924) (lf 3691372583) (lf 3691372583)) (node (lf 6376005711) (lf 137997836746760) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 7231790284410349322248) (lf 958565) (lf 958565)) (node (lf 9060565044) (lf 7969759143044550311974) (lf 9060565044) (lf 9060565044))))) (node (node (node (node (lf 155659) (lf 109960491499578) (lf 8191327237512327004198) (lf 155659)) (node (lf 58827831877675) (lf 126450951569460) (lf 58827831877675) (lf 58827831877675)) (node (lf 184723389874192) (lf 1103475376589717516) (lf 184723389874192) (lf 184723389874192)) (node (lf 2039929) (lf 738675010411118600) (lf 2039929) (lf 2039929))) (node (node (lf 80999653353768227677749252) (lf 126458870685798) (lf 8781560015069509140550) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 1116998268757737530) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 1130534358420930582) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490077) (lf 8191327221019652587528) (lf 3490077) (lf 3490077))) (node (node (lf 14295408787) (lf 1026906483659030556) (lf 14295408787) (lf 14295408787)) (node (lf 13356277955) (lf 1117015865776078912) (lf 13356277955) (lf 13356277955)) (node (lf 125909316706469) (lf 1130496976098770982) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260753) (lf 7969786154746709934100) (lf 3260753) (lf 3260753))) (node (node (lf 8117414155484147122316) (lf 1026943871886327852) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933166948361) (lf 1117012562409242714) (lf 48933166948361) (lf 48933166948361)) (node (lf 13355929156955920744490) (lf 1130525565549002822) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3441023) (lf 11006509088) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335435) (lf 9329000506) (lf 909828291610361904) (lf 1335435)) (node (lf 1351139265060642828) (lf 8043645207327418089526) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 102762974726248130400632900) (lf 1130534357749841932) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056381) (lf 747687707224096776) (lf 2056381) (lf 2056381))) (node (node (lf 1302673) (lf 774704901707366428) (lf 1302673) (lf 1302673)) (node (lf 135802102669463) (lf 15033090106) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241869909) (lf 1103500666297057306) (lf 6241869909) (lf 6241869909)) (node (lf 3309867) (lf 7305604284502109274124) (lf 3309867) (lf 3309867))) (node (node (lf 10134659209) (lf 864785690750517292) (lf 10134659209) (lf 10134659209)) (node (lf 11953868501719538221060) (lf 1035937872303800392) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108608643239) (lf 1130500274902138922) (lf 128108608643239) (lf 128108608643239)) (node (lf 3539291) (lf 6125012669280108625942) (lf 3539291) (lf 3539291))) (node (node (lf 122056462254230) (lf 1116992771199516724) (lf 122056462254230) (lf 122056462254230)) (node (lf 128107668906121) (lf 138001863581764) (lf 128107668906121) (lf 128107668906121)) (node (lf 15973810352) (lf 138004682096720) (lf 15973810352) (lf 15973810352)) (node (lf 85771235967004) (lf 792724804888559654) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 10000375941) (lf 105560230330379) (lf 107764488208452) (lf 10000375941)) (node (lf 3288719399) (lf 8412670160794827784246) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 1103490770289606676) (lf 52232775721031) (lf 52232775721031)) (node (lf 3350935) (lf 7305676339897124077576) (lf 3350935) (lf 3350935))) (node (node (lf 3288473613) (lf 7084369465202851627036) (lf 3288473613) (lf 3288473613)) (node (lf 32439015923739) (lf 1117018059967332410) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195727) (lf 138002265882656) (lf 123710025195727) (lf 123710025195727)) (node (lf 3359035) (lf 972878683977744396) (lf 3359035) (lf 3359035))) (node (node (lf 50029725442067) (lf 900814488306401324) (lf 50029725442067) (lf 50029725442067)) (node (lf 125908377182341) (lf 123159530094676) (lf 125908377182341) (lf 125908377182341)) (node (lf 1908841) (lf 134701986218032) (lf 1908841) (lf 1908841)) (node (lf 3441003) (lf 7305793441184017317910) (lf 3441003) (lf 3441003))) (node (node (lf 8338730055520019054755) (lf 1035933474257109044) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14832722117) (lf 1130494775062216712) (lf 14832722117) (lf 14832722117)) (node (lf 2056439) (lf 828739306377019400) (lf 2056439) (lf 2056439)) (node (lf 1116987274916986924) (lf 130854233079918) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 4899086345) (lf 1035944471588290644) (lf 122058139484240) (lf 4899086345)) (node (lf 4362477615) (lf 1035951071812173878) (lf 4362477615) (lf 4362477615)) (node (lf 123709622493385) (lf 1130496975025029142) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244303) (lf 7453367386077380771848) (lf 3244303) (lf 3244303))) (node (node (lf 5570256915) (lf 864776896133988380) (lf 5570256915) (lf 5570256915)) (node (lf 11732417493144888000542) (lf 954868681233039424) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 7181475939) (lf 16443179172) (lf 7181475939) (lf 7181475939)) (node (lf 3342661) (lf 747678904554356756) (lf 3342661) (lf 3342661))) (node (node (lf 18143888236557) (lf 900814489246040108) (lf 18143888236557) (lf 18143888236557)) (node (lf 1035941177349128326) (lf 125359358771286) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835915977) (lf 138003608961118) (lf 136904835915977) (lf 136904835915977)) (node (lf 3449251) (lf 7305658335394219212826) (lf 3449251) (lf 3449251))) (node (node (lf 127005875298467) (lf 15033090100) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731147) (lf 1130525561388253192) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 7969660047360073564168) (lf 2007269) (lf 2007269)) (node (lf 136348770959412) (lf 891813892429758502) (lf 136348770959412) (lf 136348770959412))))) (node (node (node (node (lf 548899) (lf 15032860679) (lf 972878685991010346) (lf 548899)) (node (lf 90068884532267569981440010) (lf 900819985864540214) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5704933395) (lf 1103489670241091596) (lf 5704933395) (lf 5704933395)) (node (lf 1693419988130267224) (lf 7305604282303086018568) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10537279629) (lf 136354475212807) (lf 8191327255104513048646) (lf 10537279629)) (node (lf 169332575739924) (lf 123158724673594) (lf 169332575739924) (lf 169332575739924)) (node (lf 12765570287955624935450) (lf 137999716401178) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3277089) (lf 738671712144621580) (lf 3277089) (lf 3277089))) (node (node (lf 14295408773) (lf 8412697168098940895260) (lf 14295408773) (lf 14295408773)) (node (lf 13624729795) (lf 1035933474525855808) (lf 13624729795) (lf 13624729795)) (node (lf 1099004218327990436) (lf 138001058676774) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473749) (lf 999900282278887444) (lf 3473749) (lf 3473749))) (node (node (lf 2214846487) (lf 1035922479409578028) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874249) (lf 126458870448230) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693613) (lf 138002265931850) (lf 7315693613) (lf 7315693613)) (node (lf 15033491467) (lf 891809487940616224) (lf 15033491467) (lf 15033491467)))) (node (node (node (lf 1597603) (lf 900825483422728203) (lf 1071957878195994672) (lf 1597603)) (node (lf 95119232770189) (lf 864791191127326774) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762974726248130400518164) (lf 1130488178797658132) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 137455329837244) (lf 891802895300214792) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 1433739) (lf 8412490002516081475612) (lf 1433739) (lf 1433739)) (node (lf 1107986675685277846) (lf 136347495612474) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14832853205) (lf 1130534358689366042) (lf 14832853205) (lf 14832853205)) (node (lf 3457325) (lf 101164465258508) (lf 3457325) (lf 3457325))) (node (node (lf 14563860617) (lf 1035922479140732972) (lf 14563860617) (lf 14563860617)) (node (lf 14295802051) (lf 8412697192288196706376) (lf 14295802051) (lf 14295802051)) (node (lf 128108608413863) (lf 1130514568553513002) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375461) (lf 765702106673135638) (lf 3375461) (lf 3375461))) (node (node (lf 1297071879269629968) (lf 5771837492) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1044953874296258696) (lf 1103458883646619656) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 974947) (lf 1103512765085892696) (lf 974947) (lf 974947)) (node (lf 819749699509993516) (lf 1044926384021766182) (lf 819749699509993516) (lf 819749699509993516)))) (node (node (node (lf 13221666949) (lf 109960223178824) (lf 1071964475802632260) (lf 13221666949)) (node (lf 385067) (lf 981884780365398070) (lf 385067) (lf 385067)) (node (lf 52232641372183) (lf 137998642053140) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211529) (lf 7231916385199915925512) (lf 3211529) (lf 3211529))) (node (node (lf 5435957257) (lf 8412535038512355262492) (lf 5435957257) (lf 5435957257)) (node (lf 12684992669) (lf 7822320312737077985344) (lf 12684992669) (lf 12684992669)) (node (lf 123160269373598) (lf 138003205521440) (lf 123160269373598) (lf 123160269373598)) (node (lf 3506491) (lf 8560262104693537964044) (lf 3506491) (lf 3506491))) (node (node (lf 85232590957989897477251082) (lf 1026915279751823404) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 47834058006599) (lf 1008926177526235220) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755017) (lf 1103503966308384816) (lf 66527500755017) (lf 66527500755017)) (node (lf 3309935) (lf 1044917583902015510) (lf 3309935) (lf 3309935))) (node (node (lf 125355869642914) (lf 981894675969933364) (lf 125355869642914) (lf 125355869642914)) (node (lf 14765605060) (lf 134702523547656) (lf 14765605060) (lf 14765605060)) (node (lf 2056419) (lf 8559919828922833928200) (lf 2056419) (lf 2056419)) (node (lf 109960223064116) (lf 1044943976207810630) (lf 109960223064116) (lf 109960223064116)))) (node (node (node (lf 900799099506311300) (lf 15033524310) (lf 1044953873154637912) (lf 900799099506311300)) (node (lf 12953460911) (lf 1026920777712959542) (lf 12953460911) (lf 12953460911)) (node (lf 14564368585) (lf 1103489670912180246) (lf 14564368585) (lf 14564368585)) (node (lf 3195157) (lf 8560172030501967134728) (lf 3195157) (lf 3195157))) (node (node (lf 14161191059) (lf 8486367050803601473564) (lf 14161191059) (lf 14161191059)) (node (lf 106115557171377) (lf 1026926274868330560) (lf 106115557171377) (lf 106115557171377)) (node (lf 15369789635) (lf 138001998184518) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 81369229426708) (lf 3260743) (lf 3260743))) (node (node (lf 18143888187405) (lf 9150485875051465343020) (lf 18143888187405) (lf 18143888187405)) (node (lf 57729259987013) (lf 1035953265466703958) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016073) (lf 1130514570298343492) (lf 16712016073) (lf 16712016073)) (node (lf 3187075) (lf 7969786158045244817434) (lf 3187075) (lf 3187075))) (node (node (lf 1035927981061849222) (lf 136347495612468) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 1103463281961631756) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 5682272789415183171592) (lf 8121147495) (lf 8121147495)) (node (lf 900819990092513334) (lf 999900283486847014) (lf 900819990092513334) (lf 900819990092513334))))) (node (node (node (node (lf 1204357) (lf 125351036928011) (lf 891806190077001770) (lf 1204357)) (node (lf 95668988559498) (lf 123157516599350) (lf 95668988559498) (lf 95668988559498)) (node (lf 14295916691) (lf 1130514566540247052) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521933496) (lf 747672307484590088) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 11611119757) (lf 1035953265466703883) (lf 999917870841004112) (lf 11611119757)) (node (lf 30239992635415) (lf 1117002666804314170) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 1130500273828397082) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260711) (lf 7305577262904345001996) (lf 3260711) (lf 3260711))) (node (node (lf 10256632915856606773254) (lf 123155772162076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235375299) (lf 1008922878185996360) (lf 15235375299) (lf 15235375299)) (node (lf 61029942616103) (lf 1130514568285077542) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408215) (lf 891794095449096212) (lf 3408215) (lf 3408215))) (node (node (lf 253979) (lf 900819985864507444) (lf 253979) (lf 253979)) (node (lf 128106595147973) (lf 1117018059967381604) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449960527) (lf 1130531063375659082) (lf 7449960527) (lf 7449960527)) (node (lf 954848891969896476) (lf 891820483057057824) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 4630585349) (lf 981890281211904064) (lf 7969885249331675054128) (lf 4630585349)) (node (lf 103915460010125) (lf 8043681236124437119030) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307415701) (lf 137999716352020) (lf 119311307415701) (lf 119311307415701)) (node (lf 210014640652382) (lf 6494001586253917896712) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1695879) (lf 864776894657495068) (lf 1695879) (lf 1695879)) (node (lf 12953526455) (lf 119853881704506) (lf 12953526455) (lf 12953526455)) (node (lf 1843421) (lf 138000118136864) (lf 1843421) (lf 1843421)) (node (lf 3375413) (lf 891802895568650252) (lf 3375413) (lf 3375413))) (node (node (lf 14564139157) (lf 7822239236948668891180) (lf 14564139157) (lf 14564139157)) (node (lf 15369576645) (lf 1035951073020133448) (lf 15369576645) (lf 15369576645)) (node (lf 135805726941351) (lf 1130525563669954602) (lf 135805726941351) (lf 135805726941351)) (node (lf 3506533) (lf 7305658333195195957270) (lf 3506533) (lf 3506533))) (node (node (lf 11476967587) (lf 7114014772) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 1130485978969063432) (lf 58829979607107) (lf 58829979607107)) (node (lf 811059) (lf 5460866824533992112136) (lf 811059) (lf 811059)) (node (lf 900814488306286603) (lf 891809494249029680) (lf 900814488306286603) (lf 900814488306286603)))) (node (node (node (lf 188423) (lf 1026930675532202056) (lf 999907981276201030) (lf 188423)) (node (lf 909359) (lf 100062672371766) (lf 909359) (lf 909359)) (node (lf 103367511405016791359471638) (lf 1130531059751780372) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178765) (lf 891813890416492552) (lf 3178765) (lf 3178765))) (node (node (lf 9731940489) (lf 864776894657544220) (lf 9731940489) (lf 9731940489)) (node (lf 532539) (lf 8412616123096857378880) (lf 532539) (lf 532539)) (node (lf 123710025212121) (lf 138004279394336) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309887) (lf 675621313334919188) (lf 3309887) (lf 3309887))) (node (node (lf 120407060603027) (lf 7379562415175108132908) (lf 120407060603027) (lf 120407060603027)) (node (lf 98531217821735768226848774) (lf 1035951073825439828) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121032805) (lf 134703329247300) (lf 8121032805) (lf 8121032805)) (node (lf 3391859) (lf 765696601867157530) (lf 3391859) (lf 3391859))) (node (node (lf 125355869642884) (lf 109958276907060) (lf 125355869642884) (lf 125355869642884)) (node (lf 14765555852) (lf 1103490769484300296) (lf 14765555852) (lf 14765555852)) (node (lf 1859763) (lf 738671711876186120) (lf 1859763) (lf 1859763)) (node (lf 125351036878859) (lf 1044953871812460632) (lf 125351036878859) (lf 125351036878859)))) (node (node (node (lf 352267) (lf 123159932780555) (lf 891820483728162884) (lf 352267)) (node (lf 864788446912544912) (lf 900825483422728250) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16711950553) (lf 134700241387542) (lf 16711950553) (lf 16711950553)) (node (lf 3211543) (lf 8191246156226359771144) (lf 3211543) (lf 3211543))) (node (node (lf 12013756563) (lf 1008916278163341340) (lf 12013756563) (lf 12013756563)) (node (lf 12953518256) (lf 1008926176184057920) (lf 12953518256) (lf 12953518256)) (node (lf 1876069) (lf 16845668432) (lf 1876069) (lf 1876069)) (node (lf 3162443) (lf 891802896105521172) (lf 3162443) (lf 3162443))) (node (node (lf 121506572230805) (lf 954857686116761644) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535120453641) (lf 136347495776342) (lf 44535120453641) (lf 44535120453641)) (node (lf 59930565173323) (lf 1103509465208782916) (lf 59930565173323) (lf 59930565173323)) (node (lf 3416479) (lf 972878684917268506) (lf 3416479) (lf 3416479))) (node (node (lf 7046832167) (lf 1117012562409111604) (lf 7046832167) (lf 7046832167)) (node (lf 16040714439) (lf 1103466580496564236) (lf 16040714439) (lf 16040714439)) (node (lf 974935) (lf 7231799291609604079624) (lf 974935) (lf 974935)) (node (lf 123157517262902) (lf 882796791798988838) (lf 123157517262902) (lf 123157517262902)))))) (node (node (node (node (node (lf 286725) (lf 1116992772475125814) (lf 8781559997477323096102) (lf 286725)) (node (lf 162734700625928) (lf 1035953265466703924) (lf 162734700625928) (lf 162734700625928)) (node (lf 1513254010252492816) (lf 137999716286476) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16712130791) (lf 8191029983444245594120) (lf 16712130791) (lf 16712130791))) (node (node (lf 1663115) (lf 1117012563684425818) (lf 8191327254005001420868) (lf 1663115)) (node (lf 3557187603) (lf 1026926274868150330) (lf 3557187603) (lf 3557187603)) (node (lf 52233044189211) (lf 1130525562327777302) (lf 52233044189211) (lf 52233044189211)) (node (lf 3244315) (lf 999873890375827464) (lf 3244315) (lf 3244315))) (node (node (lf 46732801122309) (lf 1008922875233206300) (lf 46732801122309) (lf 46732801122309)) (node (lf 5570601027) (lf 1026943873228505152) (lf 5570601027) (lf 5570601027)) (node (lf 13134604257418382426180) (lf 138004279885928) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3178833) (lf 7969741118750436147220) (lf 3178833) (lf 3178833))) (node (node (lf 990878240020267148) (lf 8412697176895033917484) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729796874309) (lf 1026940568922259546) (lf 57729796874309) (lf 57729796874309)) (node (lf 58830516477995) (lf 138001997496390) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359103) (lf 93469494558752) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335431) (lf 7114014727) (lf 8560262121186212380714) (lf 1335431)) (node (lf 1351106279510458380) (lf 7379562420672666271798) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 51132995624981) (lf 1130525561656688652) (lf 51132995624981) (lf 51132995624981)) (node (lf 893021) (lf 972852292208558088) (lf 893021) (lf 893021))) (node (node (lf 81605370723245044590002182) (lf 1117019160754192486) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101717107957911) (lf 116555346772026) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224362949183415074970) (lf 1130512368456482842) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195179) (lf 6125012663782550487052) (lf 3195179) (lf 3195179))) (node (node (lf 12282159251) (lf 9150620974244193681436) (lf 12282159251) (lf 12282159251)) (node (lf 55531042054213) (lf 981894675970048072) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214755541699262988326) (lf 1130525563401519142) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3277145) (lf 1044916484390387732) (lf 3277145) (lf 3277145))) (node (node (lf 10671579287) (lf 1026920777309929524) (lf 10671579287) (lf 10671579287)) (node (lf 128107668906181) (lf 16845668469) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407076245678) (lf 138003608223824) (lf 131407076245678) (lf 131407076245678)) (node (lf 123155771523083) (lf 127550328799264) (lf 123155771523083) (lf 123155771523083)))) (node (node (node (lf 10000343173) (lf 1035933476472012864) (lf 8560262124484747264048) (lf 10000343173)) (node (lf 846773498580074636) (lf 9150485880549023481910) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 9003002017000365523092) (lf 138001058529300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3252619) (lf 747672310303211528) (lf 3252619) (lf 3252619))) (node (node (lf 1187857) (lf 85769020932124) (lf 1187857) (lf 1187857)) (node (lf 3959840811) (lf 136354475212858) (lf 3959840811) (lf 3959840811)) (node (lf 1826911) (lf 138001863180320) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 7305703363693911605260) (lf 3522869) (lf 3522869))) (node (node (lf 118759605059720) (lf 819749697295401004) (lf 118759605059720) (lf 118759605059720)) (node (lf 15369674949) (lf 1035937872572366920) (lf 15369674949) (lf 15369674949)) (node (lf 9076843046387410583718) (lf 1103490772168654896) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3539303) (lf 101165136740374) (lf 3539303) (lf 3539303))) (node (node (lf 15235080355) (lf 981890277923356724) (lf 15235080355) (lf 15235080355)) (node (lf 14698537163) (lf 134701181370376) (lf 14698537163) (lf 14698537163)) (node (lf 2007267) (lf 6124949611188743929864) (lf 2007267) (lf 2007267)) (node (lf 123156846174252) (lf 12349374544) (lf 123156846174252) (lf 123156846174252)))) (node (node (node (lf 1368199) (lf 1117002668079775816) (lf 999910180299456586) (lf 1368199)) (node (lf 16040452267) (lf 981884781439172662) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 134701181485078) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 1044936277747367944) (lf 3326221) (lf 3326221))) (node (node (lf 1812111379) (lf 1116978477548388380) (lf 1812111379) (lf 1812111379)) (node (lf 483375) (lf 1008922877649125440) (lf 483375) (lf 483375)) (node (lf 15101296856) (lf 138000119136298) (lf 15101296856) (lf 15101296856)) (node (lf 3195205) (lf 7305604288900155785236) (lf 3195205) (lf 3195205))) (node (node (lf 981871590588432522) (lf 864785693569187884) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8486430125394151096454) (lf 9150611997831264501844) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659657) (lf 16845832272) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375481) (lf 792723704705843226) (lf 3375481) (lf 3375481))) (node (node (lf 6912663591) (lf 1035944469373550644) (lf 6912663591) (lf 6912663591)) (node (lf 7449747535) (lf 1103500665089097736) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 7305577260705321746440) (lf 958549) (lf 958549)) (node (lf 7113965579) (lf 8191120071929467584550) (lf 7113965579) (lf 7113965579))))) (node (node (node (node (lf 548875) (lf 116557561364538) (lf 828759099868315690) (lf 548875)) (node (lf 90067113590792198824411146) (lf 1117019159478976564) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 1130496974353940492) (lf 1728595) (lf 1728595)) (node (lf 13872496543863466164312) (lf 6125012661583527231496) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 9887580933094851559428) (lf 126458870415371) (lf 972886377069412422) (lf 9887580933094851559428)) (node (lf 12282388627) (lf 954873077803057210) (lf 12282388627) (lf 12282388627)) (node (lf 50033349713947) (lf 134700509429786) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178785) (lf 8560262102494514708488) (lf 3178785) (lf 3178785))) (node (node (lf 117108525670547) (lf 1035913683047989276) (lf 117108525670547) (lf 117108525670547)) (node (lf 13624713411) (lf 8486529200181396406336) (lf 13624713411) (lf 13624713411)) (node (lf 128108474179749) (lf 1130500274633703462) (lf 128108474179749) (lf 128108474179749)) (node (lf 3342673) (lf 891813891221798932) (lf 3342673) (lf 3342673))) (node (node (lf 990895282651824268) (lf 123156845903916) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 57729259970569) (lf 1035953273654001764) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355938164155175485482) (lf 1103509465343000646) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3473791) (lf 101166210138144) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597579) (lf 136347495383051) (lf 101166881570864) (lf 1597579)) (node (lf 97318390292645) (lf 1008911881861595190) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632852) (lf 1103464382010146836) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007261) (lf 765702105733611528) (lf 2007261) (lf 2007261))) (node (node (lf 1433745) (lf 7084324429206577840156) (lf 1433745) (lf 1433745)) (node (lf 135801968320663) (lf 125351037157434) (lf 135801968320663) (lf 135801968320663)) (node (lf 6241869853) (lf 1130522264061280282) (lf 6241869853) (lf 6241869853)) (node (lf 3375405) (lf 90169348980748) (lf 3375405) (lf 3375405))) (node (node (lf 12416376981) (lf 900814488306352172) (lf 12416376981) (lf 12416376981)) (node (lf 13490495683) (lf 109958277021768) (lf 13490495683) (lf 13490495683)) (node (lf 131407277777095) (lf 134702523826218) (lf 131407277777095) (lf 131407277777095)) (node (lf 3277151) (lf 828747003898052630) (lf 3277151) (lf 3277151))) (node (node (lf 10625612834976808796176) (lf 105557411708980) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1044953874296258756) (lf 138002266234954) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1949872) (lf 1103503968992739416) (lf 1949872) (lf 1949872)) (node (lf 1116978478555529244) (lf 101166211170342) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 11074117765) (lf 1116998269764829248) (lf 972885284000301124) (lf 11074117765)) (node (lf 401455) (lf 8486457137089800208438) (lf 401455) (lf 401455)) (node (lf 52232775720983) (lf 1130512368053829652) (lf 52232775720983) (lf 52232775720983)) (node (lf 3514795) (lf 7969759126551875895304) (lf 3514795) (lf 3514795))) (node (node (lf 5435957261) (lf 7379517370382741323804) (lf 5435957261) (lf 5435957261)) (node (lf 1414162721943142426) (lf 126450951569466) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195679) (lf 16442327072) (lf 123710025195679) (lf 123710025195679)) (node (lf 3391803) (lf 1071957875780075532) (lf 3391803) (lf 3391803))) (node (node (lf 50031738724379) (lf 954857684640153644) (lf 50031738724379) (lf 50031738724379)) (node (lf 8412670170696942895236) (lf 1026937269984608340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755045) (lf 138000521101360) (lf 66527500755045) (lf 66527500755045)) (node (lf 3457387) (lf 882787995705966614) (lf 3457387) (lf 3457387))) (node (node (lf 125905692565667) (lf 105560230330420) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624713357) (lf 1130496974085505032) (lf 13624713357) (lf 13624713357)) (node (lf 2023651) (lf 7231754255613330292744) (lf 2023651) (lf 2023651)) (node (lf 3892740107) (lf 107763146031172) (lf 3892740107) (lf 3892740107)))) (node (node (node (lf 9740205138888510980100) (lf 1035944469373550603) (lf 127555697705040) (lf 9740205138888510980100)) (node (lf 4362477613) (lf 123157516992566) (lf 4362477613) (lf 4362477613)) (node (lf 136904298930389) (lf 1130500273559961622) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260687) (lf 882780299124572168) (lf 3260687) (lf 3260687))) (node (node (lf 10134659219) (lf 8043645193033766928412) (lf 10134659219) (lf 10134659219)) (node (lf 1581121) (lf 9150539929242110165056) (lf 1581121) (lf 1581121)) (node (lf 7181492323) (lf 16845832356) (lf 7181492323) (lf 7181492323)) (node (lf 3162439) (lf 765693303332274196) (lf 3162439) (lf 3162439))) (node (node (lf 15944730714125) (lf 1008916279237083180) (lf 15944730714125) (lf 15944730714125)) (node (lf 1646665) (lf 126458870415446) (lf 1646665) (lf 1646665)) (node (lf 16712016101) (lf 134705745166440) (lf 16712016101) (lf 16712016101)) (node (lf 3473785) (lf 7453232287984164061210) (lf 3473785) (lf 3473785))) (node (node (lf 127005875364007) (lf 125351037157428) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989319) (lf 1103509461182251016) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 8191020976244990836744) (lf 2007253) (lf 2007253)) (node (lf 100059450884107) (lf 909828290939273254) (lf 100059450884107) (lf 100059450884107))))) (node (node (node (node (lf 77978150488493595035746308) (lf 15033491514) (lf 999900283755282474) (lf 77978150488493595035746308)) (node (lf 783720904639398026) (lf 954863182198292534) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107619411) (lf 1130511268005314572) (lf 6107619411) (lf 6107619411)) (node (lf 136905775325369) (lf 7453178234893030866952) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11611021453) (lf 136354475335800) (lf 8560262136579375169606) (lf 11611021453)) (node (lf 1499191) (lf 1026930672914726970) (lf 1499191) (lf 1499191)) (node (lf 12765561280206010400794) (lf 1130494776270176282) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293473) (lf 6124985642184786214924) (lf 3293473) (lf 3293473))) (node (node (lf 117108525670533) (lf 9150566931048665137180) (lf 117108525670533) (lf 117108525670533)) (node (lf 14161600707) (lf 9150620994035402981440) (lf 14161600707) (lf 14161600707)) (node (lf 1099005867796758692) (lf 1130511269750145062) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3490133) (lf 7305793440084505690132) (lf 3490133) (lf 3490133))) (node (node (lf 270367) (lf 9150620983040286703660) (lf 270367) (lf 270367)) (node (lf 57730333745161) (lf 1117019166458445926) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 1130522267282505802) (lf 1957999) (lf 1957999)) (node (lf 774704907143184412) (lf 108863999754272) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 7158066364012550996100) (lf 900825487919087680) (lf 7305793455477668479024) (lf 7158066364012550996100)) (node (lf 103915728511141) (lf 9150449851752004452406) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311307530437) (lf 134700106776596) (lf 119311307530437) (lf 119311307530437)) (node (lf 974959) (lf 90169080938504) (lf 974959) (lf 974959))) (node (node (lf 1695883) (lf 774704904928591900) (lf 1695883) (lf 1695883)) (node (lf 9076626847213796245654) (lf 123159932780602) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810651) (lf 16443015200) (lf 1810651) (lf 1810651)) (node (lf 3522861) (lf 891789696731185164) (lf 3522861) (lf 3522861))) (node (node (lf 14564139159) (lf 1116987273641361452) (lf 14564139159) (lf 14564139159)) (node (lf 15369543875) (lf 981894677043822664) (lf 15369543875) (lf 15369543875)) (node (lf 131407143526599) (lf 138000118448170) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391845) (lf 101166076837910) (lf 3391845) (lf 3391845))) (node (node (lf 1335331) (lf 119852807700532) (lf 1335331) (lf 1335331)) (node (lf 1044953874296242312) (lf 1103463281693196296) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 974931) (lf 1130531064717836382) (lf 974931) (lf 974931)) (node (lf 94567328596012) (lf 792727003911815210) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 13221798021) (lf 109960491614280) (lf 909835988728627270) (lf 13221798021)) (node (lf 7449468971) (lf 123157516828726) (lf 7449468971) (lf 7449468971)) (node (lf 65426780905495) (lf 1103500665894404116) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227913) (lf 7305703361494888349704) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 8486322014807327686684) (lf 3288604689) (lf 3288604689)) (node (lf 105565801250972) (lf 900825484362317888) (lf 105565801250972) (lf 105565801250972)) (node (lf 1008928926708908190) (lf 134705073340448) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522875) (lf 5682272796012252938260) (lf 3522875) (lf 3522875))) (node (node (lf 85232590957989897410068490) (lf 1035922479140782124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 56630687899719) (lf 8412697198885266473044) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121032807) (lf 1130525564072607792) (lf 8121032807) (lf 8121032807)) (node (lf 3342703) (lf 8560289131788860375062) (lf 3342703) (lf 3342703))) (node (node (lf 1026915284114751620) (lf 123158724673588) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13557596300) (lf 138001058430984) (lf 13557596300) (lf 13557596300)) (node (lf 2056403) (lf 8781280757807751200776) (lf 2056403) (lf 2056403)) (node (lf 9060401204) (lf 118758262374480) (lf 9060401204) (lf 9060401204)))) (node (node (node (lf 1138699) (lf 126452897726550) (lf 1071975470918910040) (lf 1138699)) (node (lf 12953460909) (lf 1035927976967716918) (lf 12953460909) (lf 12953460909)) (node (lf 16711885013) (lf 1103490770423824406) (lf 16711885013) (lf 16711885013)) (node (lf 3227925) (lf 8781532959386884407304) (lf 3227925) (lf 3227925))) (node (node (lf 10403111059) (lf 864776897476165660) (lf 10403111059) (lf 10403111059)) (node (lf 106115490054320) (lf 1035933474257289280) (lf 106115490054320) (lf 106115490054320)) (node (lf 15369789603) (lf 134703731736650) (lf 15369789603) (lf 15369789603)) (node (lf 3342663) (lf 747687708029403156) (lf 3342663) (lf 3342663))) (node (node (lf 51129237020685) (lf 1008922876306948140) (lf 51129237020685) (lf 51129237020685)) (node (lf 40136939708425) (lf 125351439925334) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117020816129425608) (lf 134703328395332) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3219847) (lf 882806692369694746) (lf 3219847) (lf 3219847))) (node (node (lf 1035927981531652230) (lf 123159932780596) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972619) (lf 1130484879725854732) (lf 14966972619) (lf 14966972619)) (node (lf 8121147479) (lf 738672811387830280) (lf 8121147479) (lf 8121147479)) (node (lf 100064618528822) (lf 1044936279760633894) (lf 100064618528822) (lf 100064618528822))))) (node (node (node (node (lf 1335429) (lf 125353654517818) (lf 7969885246033140170794) (lf 1335429)) (node (lf 1417261) (lf 1026920777309962294) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 134699570298892) (lf 14698569923) (lf 14698569923)) (node (lf 1121531563521802424) (lf 101164196823048) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6346382602072256233604) (lf 125353654567012) (lf 1044953867785797712) (lf 6346382602072256233604)) (node (lf 3691307031) (lf 116554004594746) (lf 3691307031) (lf 3691307031)) (node (lf 120410684874907) (lf 134702523695130) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309863) (lf 666609716033650700) (lf 3309863) (lf 3309863))) (node (node (lf 10256777031044682629126) (lf 1117015863360159772) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 8338874188302428700867) (lf 8412670170690432434248) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731273252903) (lf 137999850012710) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424599) (lf 7969885233938512265236) (lf 3424599) (lf 3424599))) (node (node (lf 6375596059) (lf 954863182198259764) (lf 6375596059) (lf 6375596059)) (node (lf 110514274869385) (lf 1117019159479009382) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449927759) (lf 1130534361910591562) (lf 7449927759) (lf 7449927759)) (node (lf 85770967367708) (lf 107757508788256) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1409392645) (lf 123158187737095) (lf 8560181059691454447664) (lf 1409392645)) (node (lf 846773498580123812) (lf 1008916279908171830) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 121510330671253) (lf 1130494775867523092) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162371) (lf 828753600028393480) (lf 3162371) (lf 3162371))) (node (node (lf 1433759) (lf 900805692213329948) (lf 1433759) (lf 1433759)) (node (lf 136902151184567) (lf 1117012562409111610) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101304989) (lf 138000520839200) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 90169349373964) (lf 3391797) (lf 3391797))) (node (node (lf 14564139145) (lf 819749695953223724) (lf 14564139145) (lf 14564139145)) (node (lf 13490495621) (lf 123158724952136) (lf 13490495621) (lf 13490495621)) (node (lf 131407143297191) (lf 1103509463463952426) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539301) (lf 8191102048734865047574) (lf 3539301) (lf 3539301))) (node (node (lf 12013838499) (lf 136347495383092) (lf 12013838499) (lf 12013838499)) (node (lf 12175256455500754599946) (lf 1103466580228128776) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 5534653800828964536328) (lf 679987) (lf 679987)) (node (lf 954857688331354156) (lf 96768029753392) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 319495) (lf 1035937874518523976) (lf 1044943977549987910) (lf 319495)) (node (lf 11879702699) (lf 1116992771199778870) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 1130534358286712852) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 909828288926007304) (lf 3195149) (lf 3195149))) (node (node (lf 11879456909) (lf 981870486714007580) (lf 11879456909) (lf 11879456909)) (node (lf 4362526767) (lf 900825485704495168) (lf 4362526767) (lf 4362526767)) (node (lf 123709958095064) (lf 138004682096672) (lf 123709958095064) (lf 123709958095064)) (node (lf 3350935) (lf 738675011216424980) (lf 3350935) (lf 3350935))) (node (node (lf 711654513434574986) (lf 7822284272944942678060) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 98531217821735768159698950) (lf 123159530258516) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7047258185) (lf 134703463465030) (lf 7047258185) (lf 7047258185)) (node (lf 3424627) (lf 101165404782618) (lf 3424627) (lf 3424627))) (node (node (lf 1368103) (lf 1117002666804314164) (lf 1368103) (lf 1368103)) (node (lf 1695823) (lf 1130512367248523272) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 6124985639985762959368) (lf 1728691) (lf 1728691)) (node (lf 126452897726516) (lf 1071975469576732760) (lf 126452897726516) (lf 126452897726516)))) (node (node (node (lf 614411) (lf 123159933182042) (lf 7969885260326791331908) (lf 614411)) (node (lf 1466419) (lf 954868679756480570) (lf 1466419) (lf 1466419)) (node (lf 16711885001) (lf 137998776270870) (lf 16711885001) (lf 16711885001)) (node (lf 3227927) (lf 8560181037701221892104) (lf 3227927) (lf 3227927))) (node (node (lf 14161240211) (lf 8412616103305648078876) (lf 14161240211) (lf 14161240211)) (node (lf 106115490054320) (lf 8412697187890150195264) (lf 106115490054320) (lf 106115490054320)) (node (lf 107598678076773038304280644) (lf 134704671260760) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3195211) (lf 90169886244884) (lf 3195211) (lf 3195211))) (node (node (lf 103914386186381) (lf 9150539918246993887276) (lf 103914386186381) (lf 103914386186381)) (node (lf 57730333745223) (lf 1026943874973335642) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930564976683) (lf 1130534361507938372) (lf 59930564976683) (lf 59930564976683)) (node (lf 3441021) (lf 7305793443383040573466) (lf 3441021) (lf 3441021))) (node (node (lf 7046750217) (lf 125359358771252) (lf 7046750217) (lf 7046750217)) (node (lf 16040845519) (lf 1130488178260787212) (lf 16040845519) (lf 16040845519)) (node (lf 974903) (lf 7305586267904576503816) (lf 974903) (lf 974903)) (node (lf 1035927979182309430) (lf 7453376409769309945894) (lf 1035927979182309430) (lf 1035927979182309430)))))))
set_option maxRecDepth 524288 in
private def p36552 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cac51185ff2406482431586c90532483c4de82c315a62e8422f922897432e84416c6130ed220a63be91bc8d932a9c0ee89bd0e562e8451185ff2406482414082a3241e1b24161878915a61d9c91786128e57288c2ff8625157a480c9048829105a0b0c4de8ad30bd2489c5538413095a48bc30987690efa1cac9128492a44f18ac2e285d7244d20b631682f89053480c904862d10522b4c16182f89053288c14f829b0bfe20a44169203241218b4312922d245e2a9c089810d02ca325c17d922b192948be2318ab2a45b178c30987690efa1afc08182931379193e3278716a45709848a4522989ce2b12913c44308e22b1290cc62d0c5602fc056921904f948962648ab2a4471af4910c5e90521487e2f98610a43b020c312816702c618b43158031003a03c490c81d2a437113c26384e116e1486611c818ea42f1df439546a9a3121aa290ac26b0a9a165c2d65213857a0ad23b5c76d0ed5484633880a6a41f31cc0ee8ca0a41b1df438952058bd20a0c149520385de4814901520b92b20b744b35209a40a2a2a903cc970bb2173463082bb053e288c902c2e505ba28d2901c2e1144548061418290a3ff020c10d8219006202fc8a051fd8a9e42e20eec1a703b947ee041862501e205ec0b251f99936161465444d589aa2f028fbc3ff09ad47361f783eb239947d606e91a8a3e702b4059914ea3e347c48f98bf702d62ffa8f9c17502da30d28f8cc39192205bc60151ef999a065463d51eda37e31840c98c64a3d7064465e8193032a326c0ee8c6c8c9319248f351e9823a03a40728c34a3cf017c337869d014e167c0f551e581ae33428f1c6251a6a43ec69951e1837214840f551df8eca1a6a8eec11d18d9476e0fd8bc8a3b31a4c8ebc7650cad47563128be121f62f7a8e9c0d7197547462c28d1c8c8f191c8c651cf8c4a0fb41f891cd9a3a43ec68d51cb80ba029c8c38122a393189422a84db1a4d1b363c486cca38f0c3c1ee51c58c4a43ec6c351c381ae034c5e251c18bd20a448988610a37f06540cd8c90a37b1afc14851bb9a3a14846c151b98eee197a8dbc625192e32a429090fb194d42f62e08629217a1d6a8dacd87235e369a8d9c50122b717048ad8734a363013c04f51af87f6465a8d6c0a7011e46ae33487750cb946a60408045013d469e0968188a34b0fb41f88d82a3471bdc326c0a70c9a19ca8d0c66d014d467e053835b0cda46763b286f2a337017c0308d1aa3330c2c22a835ea32f189426d5195806208728c9c62507da0fc48c8cd4b21f635220eec08303b9463e87d8d8ca31b19fc08e518ba30e029a8c2d185014d46263b2867ea30f19fc3b2866ca30b192433746bb814e19c4138864b8c961aea8c1c58518f5460603d807d193545fe3ba867aa2fb029c8aad1550ca51a263a98688a2f70bbc0d75153a2a6337a8bcc69d0c931924340811ca2ef066c08e5175857a0bfa320c6410cf545ce3bb8684a2e306f410e516f87ee136a377c7750ddd45b61f18061033e45ae053912d0cd145a63bb866aa2cf06bc0539165a2aa1a3a8b1c62522a3020c0b14c2da2a205b40408c2ca2c302b413e515f814e19a4320c6410d1e06c28aec67b0eea194a33ac6910eee19d28adc7890eb5437604390dca2af1e2c3a5c77d0e950776312915683ab075400f81dca2b3020c8abc0f702cd45563ba8668a2a703646d6515182d205ac0b68c5f185a453e026809ea29b18941f783eb2297364c87d8d9ea29306ec0f85147a166183a8a2c069061a0da28a1c021006a074a3bcc7790c514506312913f8106059a89ec3fb09b544ee2a685aa8d9717bc19d84c10881194632886caa227444c36641c7838a071c2f0513988ee17ac161861ea26f17ac239856d0c35193e3278770a26b0b4c2f78634a26702541ee51318ed244be3be86bea25b1904895c707080d44a6300835708b1449e30491258bd60b0430f51238c1217ac15f861ea21b17ac8865121838200da88fc7890d91447606184d8a23711fc88551198aea16aa88bc4b90c6944560898188a2271e2435e50e185261b0631490e10d8144462f18612a21f12dc31a475f8ebe1702394c7890e5144362b4861aa21717ac2ba861a8e371e2438d51098eda1b02883c27b04ea0312882c5a90c3543062ea85c72181440e1698634a20313041a383d4a1ff17b428850fd8bce1184208842ca1f7021c1fa8315079543e687c8e8506f639ea87cd0f11d120dfc73c50f7815a02c426950f587f606ac26950f385a218d2878c39106f239fa877c06906c943b6004800500020f8c1bc845106b243ae08f90e98dea439e3a986808a5714ac29985e0a1cb02dc05e8036a1c718a439c90e18eda1dfa0e0c1bf0382178286fc06907ea0d9286ec3f70795436e2d585b304c60ffc06250d9897a0f6286bc3e10811435625e83dc8c4711e431150d38bd6188a868c06301c201d2867c063219b0eac03a50cb880a432637787750e0d13565f0848d17d9134626a80c109a1431e26290c585aa18d2861c5d70b92430616990bf898a18d285ec7890ef142ee1338218a173178c3088501216f1da439bc77d0e6d42d625e8634a1671d9c3c3c7890f0d42c62ed85d10a8e150413481f0a15f178c2fc8612a15b106c20e8036a157070c13281f88923105c24850a995e6119456d50a794ae119451f50a583ce080a307c5e30c1d) (ReplayFast.packedGroup 6 0x87c13e4c3183ba31940788c3102ea023a8bdc1dd0352321c92e825918ca03440c8805b017e497c05386690eea1a3c8fd8c6922f6200292fc07d00f231b49258bfaa4bb18941f583ef18f643ec63c525b82d2059292cc3eb014d486614f8c6ea2f705a40ee819118d231948bd9218a4af064405680bf0c5a091465c917b04f9495612981b900fa19bc34e80a703d614642cd85a7229a36e28b8c0e9033601f4165829f02a21aa48c48686a2d3005c05391690c851ab639886ac99d733ac696808522e1494e13185a6a49f493c65a520b837a482a928c63b0b52342a927c2cb1a851b760ce807b0db91ba63b286e8a49b07540ec81bd04851bde36f86f6a49702041198218a493473c2d48d2a8dbb0bb40a886dd0e621a2a8d5d1ab014d491e0278235037a074a922c777248719ac053524184c616aa91fc0d1197548f607380e5192e077463551e98c4a47a408e808301c6059291dc2cb1a5948d604286c8a467037c13e520b810a08bc10d51b184d216b261ac169035d2fde13b824295bf0b2c0a8482980b6032441449bd807200ec61e8bf71002310a414c08d00de1c4e8eb86608d5303a408e46a38596083a309c06724550a4603e820e82c717642e681b30cae077415d81b30cae482c91991b100d630d415e81630d46299c0ec85c50baa14442f985e303ba020c0ef80670d521584148861308be050c078803706661afe54d82dd15bd0a463b4877d0d7e1c4c91a83210c4a0b7455e89bd15360a4414a83410b7e040c5538143095a117c21646a9a43e080c8aa876e8d47178c100921f19ba1da43be82f10d7e48d20b1c6572416299c0d9923303b207742ec85cd0a9a058c05c80bf0576158c0f941638cae06cc0ee85d90b9a0aec414920b0366195c31680830c4a058c315914101e2063c11a80e3186a0af48d885e3243e1da43be86bf246a1dbc3ac86a3043e077414b805b03be080c13682f118ca32f403e81a105ba04743548212a46b2a2c90089cea43f178c90f520b974e195c0ee8c691052020c0d9829700b601ac31685d90b9a46c465c85f301a2065415d81df0d92091411f91fb04d6050c61e845f00760394309811d0ede19ec3ac87750d46194c101856100dd20a632b81b3246a46c461a82bd23fe339c5d381dd0bb2173415d920b247233ac100826f243e2a2c4e78769058e20a291cc0830c5a18ac312826104fa02b406f8163246f4504078818ea46b195c0d98a6703a648ce0ee85d90b9a06ec15d521b84de0bca533c0830c5a18ac312801d00a6013c5335213937a0b744e7520984be08728d8c1b30cae30d416082bd163232be16e8ad2986b07742ec85cd05691b3e3be86ce8d73016c0688195035e04748c486928caf06cc35c8c350cae324464e8ca1057a04f40978c6123620bc457c46578d7230d432b813b025a32bc63091bd1962481e315862515d946f6315921a8caf195c5e04a5d8de60d6a32bc657036617642e692130cae1ae48de8c34905b1c3c36f86668caf195c35c8c35027a328232bccaf105a195a352c30d06c9195e3528cb30d7230d40d985d90b9a195c159812f240d199635687310cc9195e02d82612412297403786570eca1c2c2d48cab196a48c61f3840aa41300e45ff91ed992a46fe06f823904f946c6657862b0c4a113c6588aed89ce1342352c05b0d7230d40d9829703fe328464a8c9700a606ec15481d318c2087c11c822f237e32445ff8c9b2302034401c825500de194c3ba867b0d4a0474008821094bb0354655482d872632aa35cc6b9193a18b43158103031232840d982bd105a47c44008c94935704cc5e0482d91ee200e16e88e48d7318b43158103031232440d98ca1057a1ae417888f68d73324431581030366328415e85c50bae1ae422182f11006273a35cc10323e2324406b81b319420a5c09b813f18c247b45e0805d23d207ec33d8c95192e1dd402781bb0d72074c12782f1043e09c2401c10515d9200604080df047246c2326c64d0e1d1b260e1826504390a6664b81fb193906ce14c82e50c5a18ac40181b3031230d45d1920324120be42e285d711b226ac0828a51088604dc09f882d178106ce36481a92282038c041862502c605a414c8a5d24620b944009203032e047433d87750d1e06ca364c29905ca1b22918c2e5246248cc0d486c8a46718b49019209243a0bea918c1dd18d148be643922d8c763232914c26103e1489e30892258c521da43be877aa41f1b0c8aac7590d45297614c82e514b936c60538ba5a2aa01ba52ed203241218b417c8c91174a07744168a5d17892e8600e804514cf063c0b24a5d8c5604fc2738a6e905b18b4901920905f20a64401806b0586050c4d58a7b08be0a0c2f9882c90070a643128803010603c40b2914103522972364c6c914dd2976316920324120be408982c3027a0b943128a6714a229ec52e84c908c636c2401d203241218b417d920324121cac5e081030532200c65082c31741200e172880297432e8c14c8ba1135629ec14182930d8e1b8c3b9921f03fe32549158c9697430b9414c472b8c5a04e417c4299a4064824395829918c22e848dec62d025e0be25d0c2990c4a30d45d08cb109a218ac2e285d7237a2a9c2388442a37b18b4315818911ca04144de4ba18c4a489455e46c98c56138a14cc62b053203c48a081a909c62b1214cd22703ba)) (q (ReplayFast.packedGroup 6 0x166c64b807b0d5219ec34087750ea61974337869d014e338c1058c9700f60bbc06880ad017e09b4687880104fa302c10f803923191a7606080bf0c4a17642ea85cd239e34ac2d382bb24e60bc490183bb1a1e347492490fb0a8d166e10580c1016618ac312859b03f61a7464e8163192a482c0ff8cb30b5232d48bd91f88d3b06440fd80d100b601ec35486810ea619bc34e8c3100b6064435486810ea619ec3ba865d0b3633ac8a451938a32169a8a4c0d1015a02fc02d81ff04fa087c8c9914904b6345c2d48d412416341a8c9c07b017e02cc0db8007043a303c8c6c16d0119452603d81910d3a030405f81eb0a32169c8f38d179a86482c6854ceb80b6064435486810ea61aac03d80ad017e06e4129827d0cbf087c351459b81a2064405680bf00b6197c03d86a90d021d4c337869d0d5607ec0ff8c31249609f48df821f19ce341c0dc82530b52084405381eb0b36342a618c191018202fc67581b904a6029c0f591930a32169c6ad42db85de082c316862b03160b6c32f807b0c5a18ac105818b00b6064432f86a903f619fc3b2868701d205a405f8151186233ac104923a986302fc92591bf22e2339a32fc20b017e07ec32f4a678ea61a540d8465fa3da327216dc62d0c56082c0c5816901a2046c0c8805b0c4a325c03d80e90d5219ec340867f0eea1d4c3b286530cde1a1c0a8815305b6347487d83cf1a36347c68b837d007a01ba16dc07b032217642e682bb24060b6c1dd80a68417064406080bf016618940d48c3124a24524105923f1a4e32ec93f927d1a1a47fc10e821f006200d40b283cb02d2347403f865f05e2343c935924b0ea6302c331808c8cbf49fc91f81af0d721a5491e8753187e198c8fd808d1815082e92881a9018202fc91a92890cbe49ec105465f8c5601f403f91e308aa138c439420ba51248d48a492510352064402d820b197a034453380a70cda197c3b280052319299e91a80c1017e18ac12e8d430b4e14fc2718d3308aa0b9c556465fa4a248d465e80d12292064405680bf0166016c31286690cda1dd43b2865d0d1e19fc08e91c701c60bbc17881651a5a05a413e8a67043e0232105d265229249440c8805b0416001432f420ba4ca452492881910166016c312820b02ca038c32fc11d0d021d4c337928a841701ac105926f041609540b4819100b6029c3348a670eea197c3478221036232fa105c1690322016c10592652516299e8a492510322016c334866d0eea1d94347867f023a03940d88c0323f630e2105c169246a052c0b1819100b60224064865f043e082c05386690eea1a3c92b81bb14ce074a32fc0c90322016c046865f0eee19ac945c255014d4a2691a914924a206a40c880ad017e02cc02d862519b234f4068807d04aa4a2405386690cda1dd43b2865d0d1e19fc8e3811d05de0bc4071800501ca355c0b28c5904fa05a48fd821f011a309a944c1a90c4a4a1c6cc90fb1b1a0f8c6d35287818202fc1f483ed1b1a36e493ac53f0b4d452693a81a9052e30c469391491a054a162c28d98a4eb30c405f80b324ea49f4941cd0d250308740de8ce2a4fb30c493f91cd24a248fc0a581630322030405f805b00fa095405386690cda1dd43b286530de649f468e85851a56169c28c91991a3614bc694806f072a347a93fc0390076302c8fd8c3ea4fb30c48e69251018202cc02d862521f60f2c68d8301061e11541ac83771a2d473631291cca4eb030405f927524f70fcc1f283ef229a49e62d3853f1b0d49de12e8d42a4eb49d437987650cda0a5c0c8805b229249dc65c807d04aa03440535277a46a49da93ad275246a0a5c0c880c1017e02e4059805b0c4a07c4018803502ca0f2c0b48ccd1a6a034403e8255014e19a43ba868f05c206ba93ad235052e052c0b192750b0a49de6739149817e02e48a45275852e494405f80b900b607c40fb81bb0a324664685925f8a7e33d292ec37706b5495628c81f2a4a307740d48c8724ba30c4635923518da095463280d10322016c03e80a70cd21dd438380bf017231a40dd81f30c763234298853f191631e463f8383081548b606080bf0a62169a618c1a903ba064406080bf00b630c49288c65190e034412c925d24aa497c053866d0eca1a6c634920b18da06e40f585190b4e48b292ac1dd24a207ec637525180d6494492a926f81a2470c65f5255a4a230c40a581630352064406080bf00b607ec65f8ceb24aa1d4c935525b87e64532928c0bf24b607fc9328c310296058c0d481910182016c92892550ea649d4937863b237e340a93ad26b19b948662d48db699bb486466e52738c4a49c616e8a1aa4df07fc0a58163018206a492880b30c5618942c2863b22f63662936cccd21f6332a935c6950d020644059805b0c4a0474071816502d206c2928d26b1a064944683525b83fe4994177925b24da339c13b91fea4db06a4935d20b1a7a35042d492698c76350a933ccbd241632e2932c0d101aa334292dcc310296058c0d48191018202fc02d92550ea61a0434a91c719b2337431d92198b52337a8e3c1910166016c312811d035e038c92d4c31853e30c28b2c0a722ca06d28bdd1c7079530c60ee8c3103f64862618c1dd22f62fec01c81a9190e497412c8c6501a2064402d80bf24be029c33487750d1e197405680b30c4a30c40b28169035e0234931c2ef24c3) (q (ReplayFast.packedGroup 6 0x305e16d9235253249dc94f864d041646040c880ad017e02e402a804d181e498c60b465f85b648d494c9277253e193410591810322030405680bf017202cc3128cdf197a3364931865f198e0c3c1e552b782d20b6c1a8820b017e02e42ea85cd037620040f991f10a82014c95ac56303b14ace10582db246a460494f819100b64a6493b80a70cde1d4c36d866d0eca1bcc32680ad017e02e41ad92b18a324abe0fb827d052e0bbc176526380b6029c33787530db619b43b286f30cd61ddc353837706060d6c28c81f303ee06dc14b820f24c60bb2956c2db246a082c955c163255347e465a43c58b0a0f12952c20b05b648d464d819100b64a92953c2db246a32f41058c9b0322016c607816d0c7634f4952c1ab18da1aa461882d9035d49de12a9276a54719b43b286f3060200d402d837724aa0d6a950c29703e14a7e94c83f107c636b294cc64d05b648d41058191018202cc315862525320fbc1f483e31b4e34dc6558d9503560f2c6688c7f061e0b2c1ee8c3102d2200467e5299818202fc2d3851905b648b4105923523020644059805b253236ac1be929da52e101a94dc40b1b4d4a6694c805b016603040c882db246a082c8c080bf0b4e14641c192970816334294cc05b016603040c882db246a082c8c080bf0b4e14641c1929708164a64326820b05b648d40c88da71a6e32ac0d582cb18fe30c467e816902da2004610529980b602cc060819105b648d41059181017e169c28c8383252e193405c84c7035a102c67e8d67055248aa94bc6250e161c3c3b286df0de619cc1ad80a706020c2c12a9295879634d2949d181193632ac948c25522d5432e865835ca51f432c1ad528da3ae1c2a944c58507814a0e12a82cb002600540ab83bd04290a86150829b217949f631d8d3ca39b43ec6cc51a588aa472a326c64d0b5d35fe8d28d9307d2367a326c64d05b5338e33480a692970bc4165894a8c9b48b42d942db8416064405f80b300b618b431582db19c6193464b8cbb1a4e473403d80d11afe0bec68782f10d76087c10c8d0d09c60b2c5424d7f8c9a32ec068820b192e01ec671819100b60b6c69391cd014e19a43ba87071afe16a46948d1f24330e54205464d8c9a35fc16d81fb03fe48646ab527b87d63652939c5a91b5535666ac852f1a9119366bf859705b6082c0fd81ff24fa4a0c93980d10c9a0f946a7464d841635fc941807b19c6064402d864d24f54a0e64e927f8b5232ca93eccdd197d49ee06080bf1afe169c16d92731ab214bc6a492671a9d49ce06080bf0b4e18ac31285d50b9a16a42a38d0709c643ec9058d9d1a8249be246926d85962ada671c25904aa093c6868d0f2416338a6bfcd7f24bb097412c8d2a9aff499416d80bf016649746958cdf1b7235fc8a6cd43043a06f46854d7f841632d403d819100b64534053866b0eee1a9c34280c1015a02cc31282cb0372083c10f8c2d02aa12346cf90fb0796364c1878d7f06ee45b46d6525da4ca0b6c10586250c76349c658926d1a7a0b2c92e83ed07e2463e8c78d98a4bb49b469e81b9041632c403d8191018202cc02d8625014e19ac33687770eca1a9c37982150b0a366487d83cb1b1a0c04187852124ba35ea936c0bf016649ae10e81bd1a0532569058c94a4cf0df4202465f8c4a197a8f3c5851579197e66682cb0b0a123455e42db85b6082c2ec85cd03560aec6308c6b03f607fc6378c691916482c63682cb0b52323432f81e70b32288a32fc2db035631ac0fd8c6f03fe322c2d4820b18c231a49058c6d0596197c03d825918ca03440c8805b23ce492664686250baa173410a8acf0d4e152c3bb90fb0cd631ec1f680a6a3cf06ac16d8c6b03f631bc0ff8c8b0b5232341058c6118d2482c636807b04b231940688191018202cc02d86250b0a167463d80a721f60f2c3368c7f18f20c043b2837d14b9197e05f80b3036e06e410e8c6c85b70b6c924865f23cd495e31283ed07e249b28f3c20b192207ec14f82590322030405f805b00f632fc932926703720b2c17686d90db61d943a9869b23ce07ac8c98cdea4a31df4355c75d0b81197e177924905b6082c648807b053e09640c880ad017e016c35486810ea61aac0fd8cbf24ce09f40dc865ea4930b6c65d523f85c2286291ec2e124e546de312917b945a0b94541514989922a0261fc67b0eea1a3c0da459b843e47ca16dc191229230fc0fd82db01a202fc059805b0c5a09640ff917b043246dc07486a90d7219fc0b4816d0eca166c36c82fb05da0b2c8f6cc0f239f200467351b7841602fc05982192302064402d8163193a32cc64d81b90b5232ac65a83e70b0a029c8db866d23be07aa8bdcc3f229218b42cd8ceb84ee0bea61fd14904160b6c0c8805b192e03a43548ceb0d7219fc605816902d61d9461f86d923e645ec6868255238f0b2c17651498236082c2ec85cd05760b6c068829f192e33ac605914902d205ac61f91f322f6471c4008ce2a38f082c64b8d0d04aa087c68a807b0322016c3168d0f05f608041628d29231a34ac8e786baa31b030405f85690b4d45ee11a8ce2a293082c64b80d1032202fc0598c3105964a0a675c20b192e01ec16d80d1032202fc059816d035e30c434a82cb0ea634343318219043e00e40464c3181d201ec0a8869d8d0a1ddc34881b085b70b8417780d10236082c0c8805b05b6) (ReplayFast.packedGroup 6 0x83c8e78151245f001403751f180b606dc00a81b906b6495468e51cf82d218ac10f916d013e01441ea516d8c560f628a7c169016202dc0b5816d18a2453c60e4bb3891a1a748a58bb323c51a7669a80850d39331e8b6848d0c4a0b2c6638027004600a405d80bd043a4a528b6c2cb1a7a0214133926a998f12341658cc7182e0214133821d037a33e48a5c08504ce087401a862507f20f2a663c2cb17671234105862b0c4a2ebc04383f9079600d418783dd176630c469b8267043930c603d80d506fa45b25d9c249049e031410e80df1a592ebe69a808504ce1a7610e81bd19f119366dc84551919166e6d682db8c76369a150d2031b3d082e93282db0416030405f86250b360a8465390fb24ea4ab22c1cc79250a34ca150c2a10b36082c16d92352302064406080bf00b6189466381ab238a452c326869d21f6160c5d786850eee19ac0538adf05962af4618859d19bd2ebe16581548b0702fc06082db0b36471410592352302064402d85831766029a326d14b0542166c3128169239e19341658abd0b3a2eba326c169239e452c05f80c105b6166c66391c503560a84326820b246a46040c880ad00b61894053866b0eee1a1435386ff245e486487d91f1250b03a41658156a4bf002403751f198f64a0c1e251cfa29602fc06082db0b36471491a8583239d452e05f80c105b6331c93a914b0d39331e16d8cc7017e03042cd91c4998f331c16d864d0b3647c4150820b246a46040c8805b014e19ac3bb86a70d0a46040c8925f02aa054c00982cb0cd61ddc37f9263877e478a92fc191015a312c91786250596486455e90fb24af18ec942522f99be30b4165821f245b055c008820e998f0b6c2cd91f1041648d48c08191018202fc02d8cc70e1e1b7c8e286738ce6029a901c63b1b31460e643848d18f531666dc848d1b452fee6c9863b1b190a862cd82db0322030405f862518b206ac15091c52306480c34e90fb24ea0b2c56f8c3117f52b7e64683ed18f51a760d5859b04160b6c91a91810322332c34e8adea40748d469992750b05471612a92351a6649d493b5183854231640d5859b04160b6c91a91810322030405f805b0c4a029c33587770d0a1a9c56f90fb24ea2ecc8e28151002203a410a91831919471662c82a105962ece33687650cfe19a43ba868f05b648d49528cbc95bf31e469980e915bd0a86150914b17662fee92b8cde9767166c0b4864d02da2ebc1f383ed238a30744008cf8975f368c354c3e11b59160e8f183ed1a850a8616d9235229649dc62c914b02d2166c326820b05b648d48c0819100b6189405386690cd619b43ba87770eca1a3c34286a70dfe19fc8e7921921f60a8466f8ccd0af74a0c94442a1829a12bc0b481ab0b3619340c8805b02da2fec95c86a9082e0a5c0da8bb3240615ec2c18585175e0a825d9c2971766368c90185870afe0a825fdcbfb100231a290cc169199605b460d880119e9473e10582db246a46040c8805b014e19b43b2867f0cd21dd4347864d1a86473c953514b82d2166c32682db018202fc2d39275199605b460d880124bd316616d859b23e248d460b820b2302064402d8625059609540538c590cd219ac3ba87770e0e1a143538cc702a2004410a914b1b1a36e487d9284a297166c8a551f1818202fc31291ed24b6363494391cca3db49d46c683e51b0d31660b482db246a166c60b82550596082c8c0819100b6189405386690cd61dd43bb87070d4e331c8a58d8d1b72336487d816b02da366462c8c270b0a47cc10f8212a297123431d8da38c4a452a663c59b05b6030405f922d24ea364490c8d86982f478c2468d3c8b374a7c94c820b05b648d48c0819100b649dc053859b182d328e8c08ca302ae03a49174ca3a49e0b2c93e4c4ba4fa350a60bd29f25320b6c10580c1017e02e40598625255a0f2c951830f1945166e60b859b04160b6c91a9181253e064402d929924ee029c33587770d4e1a14165815100260044074820f043e4acc1c0837d1b4631fc09880e718a9305e10582db246a460494f819100b64a6493b80a70cd21dd4383865fa4ce34da2cdc20b05b648d48c0929f0322016c94c9277014e19ac3bb86a70d0a193405680bf017202cc0b4859b0cbe47c45d882cb24c6055c00880e7041e312c10f8051013d2ec665e816b1881197e2cd816904160b6c91a9181253e064402d929924ee029c33587770d4e1a1432680ad0166197c16592b702ae331c0098011182e083c10f809f25660df4610465f82d20b6c91a864d197a05b48f6459b82d2082c16d923523024a7c0c8805b253249dc053866b0eee1a9c326826b029e4adc663865f000e26f46738c070b36083a32fc62b0cbe138c0d582db246a082c8c0929924ee4a7c0c8805b014e19343368765256e12bc0a6867f0cd21dd43838c692576114c5d8926719a12ec610582db246a460494f819100b64a6493b80a70cda1d9433f86690eea1a3c32986a900de06d414b837d240636b469b8bb10af6160c150465f8c4a134432f52bb832231a495cc05b023d331e0b68cb88cbf4a6494f820b05b648d48c0819100b649dc053814f029a05a433587770d4e190c06080b9016618ac2e286250bae06b432f816b02da331c0778c1702624ae42208335079600dc1ec81b723e6005c10f830b041e34d295cc0ef0231331e62f863b18b1)))) (q (q (ReplayFast.packedGroup 6 0x6740a6807b00260c2c0ab82cb175d4b9e0539187023d35662a6852f1ab24b960fd8d1aa5c701bc0048358a5c30c0418592df1b29432e1f185a70a32432a96fc62525bb021c1e552db81120f6296cc29f25af161451152d5898e46d2969c3fb1b0d4b46033826101894aee6ca8dad0b0a4aea965cc21249634da94ac5d50b9a4a520a6d265029915ee34286a70dfe15ea95dc3510baa173495d8d1ea2df09a4965469d87ee082c410912c829b189434e820b22de0532967c38908094a06043862507960c3c0148261018a037c86a414d8d3a082c312814d07be136a93ac26924e949a61788a8a904317542e682630b4e46bc934414d829a09540ce869d00f6082c02d8625014e19ac3bb86850d4e1bfc41092cf0af64a02967c8210d3a082c31292cd9ae6136a964c2690b4e4b24958c26124f249d42d4840b072a364292fc1fb03fe35628f8c5a903fe36aa6b9c3fb07fe364a410c69d0416189426d814d04aa01ec0ce805b014e19ac3bb86850d4e1bfc6b9857b1042019c2cb866d0eca1bcc16580c31b2a0df48f8820f043e16bc1be80b10186019c03d819d00b6029c33787530db619b43b286f30cd21dd4329914f25624a128a7c05b24bd20866b9859706a2053412a807b033a016c053866d0eca1a6c379866b0eee1bfc35386850596082c2ea85cd0a9615ec68e91bb037207ac4108825041e07ec170821f1a962a248838d95199a4a148a7801302a115ee0ce807b0af54b2e2d392c98a6216ca94ac2630b4e49a62d485469ae7053412a807b033a016c05386690eea1c1c34e92670416189426d86c987fe36b20a6c69d0d920532474c2f111d11b26312820b22dd053634e820b256649a4364825d033a1a7403d820b00b6189405386690eea1c1c0a692352592197e91a865e980f082c8cb414d8d9209740ce869d258e05346038d72a50344f46c14d738d3a35cc1058625227a346a6b9c20b0c4a44f494a4c0784ba06745d9807b041618946038d730186136a6b9c0852501301e02d80a70cda1d94379852124aa35ca0a6c08500f6016c053869d0416097c905924b0432087410f81b7029a46bc33487750cba01ec8a68c1a829b01ec02d80a70cd61ddc32186690eea197403d805b19f2301c1858039029a0232963c25d00f6067402d80a70cda1d94379820b0c4a34d468692c7259344f469952c78a42495469b46c98d3a4acc3645269a35e35fa364cd43010a1b246958d1724d14b0e9618d83258b0f846c352c387d20f8c6ca52c1849e096468752bf84ce169c29785b2a56718941058c30a55b1894618c3ff09b51a7634e8c31255a4acc94dd2bf00f6067431290fb258236e46c683f104ae016c05386690eea1c1c94d52b398624ab469e80870d92349c96192b2a583189487d92c11b194b0e043825f24d54b061be8da6a55b30c495692bf81aa369a95ecd271b7217542e68d8d2577152c95bc521159d492e12f924aa55b30c46cc869d186236e41f6807b00b6067412e80a70cd61ddc34286a70dfe4ab491a857b1a794ab634e8c311b720fb403d819d00b60974053866b0eee1a9c69392ad1a7a161416581b904294ab66188d270d3a36e41f6807b033a016c12e80a7255a4ace0fd8d56a55b021433487750cba30c403d825f24960864613821f229905360a68016a54f016c952c0a7219319a43ba870724cd331e31d8dac98631a746638c31033e01ec31d90c8a53f0c3c06f83dca19343248e7c0d51b59432612a925b00b6029c33487750e0e189487d8d9324b6499c6d64c31a19209248e79235182e30c469b51cfa192473c12f869d0c7634ac934c1fb1ab5473e34e9268a1931a74663863b2191453601c8090a193021c8a64cc78d3a12346634d7b84c216ba663c63b1b3d1a76312869d198e021c87d83f907963634180830f1af60ddc6d391cf07c603542d38519080e43249424cc78d3a331c8e7c26304d24a8a663c69d1b4e331c8e78d3d253e064c66c52a39aae07ec693529f8d3a4a246cc525587c2016c1859254a513169c28c83e101aa01ec02d8255014e19ac33687770eca1a1435386f325064a146c692750a5e349c0ff8db6a50b016c92ac37d06b5473e34e808524d5331e34e8d991b4e1a741fe8d8d06fa02dc1f080d500f6016c0ce926b252234f234ec69d04d2098c12480c3016a12343128bb321f60f2c1878cc7225b347c6b9c1fb1a9d331e0cf807b00b603541f28c31014e35cc334838922592ece6a581fb1a391a76105862b0c4a1a7412a8bb3010e43ec1fc83cb0b4e00d40148021061e4a240624bb38d3a095492a848d033e331c03d805b2306365407480d507ca029c334866b0cda1dd43bb87650e0e1a1435386f30d3605445d985a70a324a146c192751a3a0a7c0dc81ea976736541f280b7017a02c41fe8d8306fa47c48e7820e8d3b1234312869d1766021c1fc80290795307660e8243129708844a5525580ca331c105862b0c4a2ecc12a9255010e43ec1fc83cb018a169c01a8021061e4a261ee809701be16cc298856303ae4a2494ccd1b252b07ec6a45289986233f292ac48d033e01ec02d8d9501aa0f9405386690eea1c1c92a85a7250a360c93a852f1a3a07fc6ce528587ca0354933525580f612346ca80d5033e016c1f280a70cda1d94379866b0eee1a9c34286690eea194c03280b701620ff46c1837d23e2) (ReplayFast.packedGroup 6 0xf160ce83c5176200541309235029a197c93c8cc723e1197e969865f0dfe18ec8f346ff9b5a197e1fe8d86878b2ec400a8261246a01ec02d83c50cbe49dc053927300f6005491a826117620f14663865f80b6169c2d48d370a324b846d582550706467a1e2cbb1002a48d403d805b17f6473493b80a70cd61ddc37f8bb1239a005491a814d00f6197c93683f70d920f146ca51cd87fe369a5fdcbb1002a48d40a6805b17f62ec466351c5a46a34da5fdc07b07f2365469b830b04aa029c56ccad90cd52ec60ce8bfb002a098403d805b239a471405386690eea1c1c5d892c923e348d40a6820b0c4a136c8f3c6251b1a34f46dc90fb0596479c6cc4bb180f6016c5fd801504c247348e280a70cd21dd43838bb117f64ac400a51cd97f6005491a807b00b647c48e69277014e49ce33587770dfe005491a820b0c4a136c936c14d00f636e469e929b078a36628e6c37d06a2005413092350b52301c0a6806b0c4a34f494482cb239a36625d8c4c70c762ec28f8c37d029a01ec02d91f0a4c7020404383d8a3e3131c5c5916aa39b204c54983cb065e0eca1e2c30b0789453e3128ab6a193115408f4ca38c56138c3128c6d08aa2daa5fdc19d002a48d45fd927700f6016c0538ca3029a1894936863b1a2e0b2c55e85850b322aec2d585351b1a0fdc6c14d179a7a0fec6994ca3833a005491a8bfb24ee01ec02d80a70cde1d4c36d866d0eca1bcc33587770d4e1a14058826100ce053432f82cb02ae004c0089285041e146410f92ae8cbf19a43ba87070cbd2fee00a9235029a01ec02d83f907fa06745fd8d331b06095460dc0a70cd61ddc34286a70dfe328a5c5c62b09c62e2a5fdc01504c248d4033807b00b6432405385a303e606ec12a8ce6971718941738ab685b719b43b286f30cd61ddc34292e92509005600a820b0c4a0b6c1ef84db0c4a2e2c92d8db907e20fb48e68bfa97170f7c312929521f649ec6d342db85b60054603814d0c4a17542e680b701860fec1ff83f70d924b4c68f8d950a9614845c58abb0b0a0b749638b01110309dc10c42db802a453c97780151836453c92e888106a20b6c0ce807b00b6029c33587770dfe1a9c342814d1a2e328c6d14881802a053410586250baa17342a58bfb1b5a14844408abb059618ec9458d3ca29f47c468f4c1b802a306c2cd4ca3a5060efa60dc19d002a01ec02d83f907fa365468f8d8706160964053866d0eca1bcc5d2835b070649ca5d2c51f24e526f637883658eee1bfa00ac01504160d941ef83e307ce0f844108da286cb0054105862506ca136a1e1c08504be03121b2c19d002a01ec02d83fb07fe497405386690eea1c1c1b292671a350d9603d819d00b6029c33587770dfe19a43ba865d07ee0fec06180b7029a0d941be8d731b060f0c1df85850012306a1b2c07b033a016c053866b0eee1bfc353868507fe0fec1fb814d06ca360c65183be86cb01ec0ce805b014e19ac3bb86850cd21dd4329814d25ea01ec0ce805b014e19b43b286f31a2e4b1c290920b24aa33e200ac9bd002a0c0631283e507c2463a00ac015137a2e9492e8bfb0c4a43ec03d819d00b6029c33587770dfe05348a7830106ca4bc45d843658cd61ddc37f814d00f64a92180c36f00d20c041b2514f8cd61ddc34286690eea194c0ce814d00f6016c8a7926325eb0b2c917d22f02ad498e034866b0eee1bfc0a6807b04164a2c931514f8cd21dd4329914ea517097c9794ba5833a01ec105805b0c4a4a54131806921f616a49798ba5251634a4686839525214a2e0ce814d00f6016c12c80a70cd61ddc37f8d07072a0efc6ce4d0780b645aa5d2c19d00f6016c0048d071a520e546868ba525154bce042821924d709e40624ba580b62e92683c19d00f6016c12c80a70cd607fc3bb8d9d1a0e1a1435392832416350200ac3df137a053403d805b0c4a0674935925d014e19ac3bb86ff17f643ec9368015254a4bc61e29202a54b18ac1df92ed23c500564de805b029a49ac1ef807b033a49740538bfb0cd61ddc34292ef254a0dbc33687650d3602f41808013002a055c1b4851905ca07aa936c66b0eee1a9c342819d00f6368c68b928324d94bbe693863b1a554a9633487750e0e0f7c203526d8cd61ddc37f83df029a01ec1df8da2a4d706741ef80c3016e01ec1fc83fd1b06346c12c80a70cd219ac3ba87770cba1a1435386ff077e00249418c1b9a66492c10c8c1b043e0242651c19d00f64a0c699920b19e926f61a889bd252a49741f1807b00b606749524c0b9a1a492c6054bb18c56138c0a6862524da345a56cc7770dfe0efa4dec37d07c609ac03d805b033a2b6492e80a70cd219ac3ba87770ca61a149778ca3017a05340a5820b00b618b431585d90b9a2ec409582b3025e01bc0c489bc994701ec0ce805b014e19ac3bb8685018602dc0a6814b194649ac905845518d14bbe33687650de619a43ba865306fa0f8c971c05b25c52b661fc819d07c601ec02d862b15b2029c12a82591a1a4bb692583d895b30fe405e837d07c60d440a6820b00b601ac31285d90b9a19ac33687770eca1a1437992e906b24a142d48c8b17624bac09583b505660af454982dd15b1322e645851f1a4e11546354c8b9b6e115464552eb817a17642e68bb1025604dc1594bb1833a030c05b807b0062038c077821d02ae054c1658bb0a5d3)) (q (ReplayFast.packedGroup 6 0x58c60391f907ee0b9a603c01519292ebe00a83bd996a0b9e31d8cb0829b098c00a820b0c5a18ac31282e718360b9c55583bd029a0054105806724ea4b448838ca704f248e20a6c2e70b52053400a820b0bb2173494a8069220e2b6415d81dd192e07fc65943bd86a20f8c1be9295180e0ef2555c62b24c50ef600a8811246a019c932820b00b64b44883827924724a4a173c14d24ca00541058625016e0f7c1fc83ff102231041de8cab239a36540ee816700fe31fc071845515560b9c5d74c41802a0ffc40883fd07be02f405b926504c6082c02d86251576329c03e825503ba059c0538c7901c619b43b2867f023a313c14f8d1a877b00541ff881107f20f7c05b814d24ca098c1058625077a2e9c6548d9900fa09540ee816718f6038c22a8aab175f0b948e543bd877a48d400a83ff10220f7c05e80b724ca098c105805b0c4a2ebc0ee81670062038c0f9851924aa0b6c37a82550ea634f4636868121912ebe1de9235002a0ffc40883df24ca326c12a86fe877b00541ff881107f20f7c05b926504c6082c31283bd1a3a2e9c6548d9904b201f45d743bd802a0ffc40883df016e098c1058625077a07740b38031043a3104663c25504b23432620c30b00fe0df4932805b05b6029c33687650b521bcc6458358877b00541ff881107be499464b825905b6147c93f414da4ca098c00a820b0c5a18ac31283bd029a306e6558ba58106458c0b3802501e2306c062414da4ca0ef400a820b0c5a18ac3128ba5029a49d4653808322c6059c96880f11835208604083d8829b189493283bd252a43ec5d285a9029a095403e80150416016c41088110602029c33487750e0e31046ce83951a0d310693290d6974b49941de814d04aa01f400a805b07c60df4603881122d50ef600a83ff10220ff41fc83df017a02dc0a6825500fa082c02d8625014e19b43b2867f077a313c6208cab239a07740b38ba518fd313e00a820b00b6189465381dd02ce31e401880e3023a0a5c9144c41802a082c02d86250dfe32a46cc81dd02ce31ec5d2c0e321910ef60a6807d04aa00541ff881107be016c053866b0eee190c1fe83f9016e0ef46208d1f174a36521dec07d002a058c105805b0c4a329c68d8d8302ce06e41de80e301e2005c01d8c4e988300541ff881107f20f7c05b820b0c4a1bfc6548d991a3a2ebe0ee816718f6038c5d5c29f234905361318015041618b43158625029a2eac91a8d371936197c041916302ce03c45d792d11837037c0c74baf802a326c0ee8c6d0c4a020c105816701e2310401d816300b60fe41ff83fd174e34f455d83bd06fa11540378359175b1bbc3294bab829a098c00a820b17564a542d3806906a214bc97991e31a6e34346a0807f07c209641ca91af1022341a5d5c14d04c6005405b83f907fe0ff45d58abb174e204412c8ba580fe0f7c00a805b014e19b43b286f30dfe32ac8e68ba503ba466463f4abb802a082c3128ca7157634ca5d5c0150416189464b8abb1a192e9e00a820b0c4a32a469a8abba32a059a408c1a1034a321c0ee8cb08dff01fc953469d9a6a482c67c42db80b601fc8d19254829b032406a92ca802b082c0a6801501a6032406a82db0c4a17542e68d4f1b5a4b2c165863b157a369c2c285991b2a2aec87d83f70dfe152a281d1730de10b6e00a80d50192034c063814d041618946a78c212596098c1658081102203141ff8015029a18ac312806d1526453c23d84de802b005428140eb85e22a0a00ac2db01d6082c31280151b0e43ec6ca83eb2369005600a82db07be45bc07583e907de365434e8da695b348f48db475d8c4a463a16dc2db0a050f1631284db18950b6e075819d00f6016c16d83c5049e029c33587770d4e1a148e280eb002a053403d86250596204c0ab81550022039c0b4820f043e088462a8c2119fa45bc02980b1013d1aae8e88d2a8a0700542d743c585b603ac0fd8d1e85b703ac00a8d4e81d703ac1f183e707c20c049598da284470b2c14f8a1a81db18948c840eb802a16bc16d8015029a01ec02d86ab01d648d48b7824f07f20ff40ce8d83183634ca075c19d05b61aac2cb8015029a01ec02d8625049e029c334866b0eea1ddc32986850d4e16cc2a683c505962af45d781570712004407680eb041e088c6ac8abb09de17ec29187410e861e243be87350eba140c2e08ab9174e143c5d643c5802a0b6c3558ad9078a4afc94c4ad987fa4b92355c597002a053403d805b0c4a35245d5819d21f60ff495f8d4b24ea34b491d8d0f25822af492f80a70b0e2aec33585b30bf61ddc2a685230d0a1d0c0ab877d01da03ac35542db802a16bc00a8ad922de06741be807b00b60b6c12a80a70cd219ac3ba87770ca61a141658baf829a01ec02d922e85b700549608baf15b201ec02d80a7078a452c133919305b52ebe00a8d2d22962eba56cc0150b5e067456c4bfb9aae11546374ad986fa01ec02d929107f22fec91a8015029a01ec02d8d2d1a6a093c56c4bfb802a16bc00a83ff17f6067c9514bfb87f22fec5d7c015029a01ec02d92c1175e2b66053830b15b12fee1be807b00b64a425d8cd2d078b07ec68640158416005491a8261078a0f7c32f8bb124f2496c0a6820b25aa479a5d8c65f07be0fa41f786ff8c4a369c6ca928109ad197e1ef862507c60f9c1f083011b46135c93a92811b05) (q (ReplayFast.packedGroup 6 0x1bfe1e283cb0dfe2ecc60dc1331ac52ece1e59181078a1bfc5d891af098e331c1658bb3257646d25d9c2cb0b9a17542a5919b07be2ecc2c2857b159e1ddc33580a701b232ec2908cca97670f7c0588d2b19be06e406c80a70cd61ddc34286a7041e087c616815101ce04b462f4bb1854218ac27183df198e26ac6938db919b2369c02f8baf81b249142bd49ab891a26aa37fc0150c4a17542e68bcd17c22fcc1658585157a13548d7854b256e2f7a1e5c26300ca331c00a86ff178232ac64880e101b20f2c5d2caab01891bfe1e286ff174a4a525d3c01517da04cc6b64ba58c5646bc271826300ca00545d284d501c20b2c40d80c4974b18ac8d78abb89c626ae165914e8dff0f1466383ff07961cbc37f8cd901b24732397cd9501b2333237fc2cb0c56138c2cdc48d229d132e00a8bc501b22f921e2c4cb23020f1465e8d351a860fb4686805f198e166c053867981b234da2cdcd4307da343402f8015179e19b43b286f30c76345c1858c071a6e0d6c1bc81351a75132e69b8263002a2f3c0708c9b1a6a0194663862b0c4a32f406c83cb255a03142718d3d091a21fa1e5c3fd23360ffc1ef9181014e19a43ba87070796132c2cd84091955166e1ef83fd2336029c33587770d4e1a141ff80b104c609f410f82cb0b3519261bd840a8b37083c00881b902ae34742468d26899718ac1ff84e3002a18b417c89ab002a0b2c099848589aa453a1e5c66f0ea61cbc33587770d0a0f7c69a8c9b1a6634f424684cb089a4bac69d42998ea619e2105c3ff2529058e1f08caa829b0ffc8b74015829a058c00a85af01db0fe48b74015829a18940b190fb0772005497280ec802b05340b180150c4a021c105848502ce00cc1e5864907ee166a00ac01504160fe496f803322820a62364c4db1b311aa61f686a88d570bc40d7448b8d563232173cd4b1a5a16146ad416382c605342d74163829a058c8b7814d02c60b9c2428083041618940b380250066122c6878d1b06da14bc1008d28891705340b182e7090a020c105862502ce009401981fb029a352492f836c890b005414c43bd8916121485e42e782c605348b7816305ce2aec0a686ff077a099c3648bb295770054105862509b6204237fc0d101a632fa364c30b07d201fc96086250106082c0b380e303ba016c053866b0cda1ddc3b286430cfe2ec43648c6b2392047a364c6250106082c0b380f101c6016c0dc8017007607ec62143bd8c4a020c1058167004a169c0628519018e136c960801510222ecc1f482db22590b9e0b180151952053400a8c9d0416189426d801507d201fc12780d300b6204405386690eea1c1c9338caa82c7053400a820b00b6189405b80bd01860f7c1ff83fd24ca20440b181dd02ce00c4071821d0c8e0b9c6a48d8318f201fc053866d0eca19fc0fd811d2542346a173c14d018602dc312820b02c6059c018821d0c8e03c400a83ff102202f417381f30a3214c41de464784aa093c69643bd9a0e36ac1008d4e85cf05348968bb307be0534960801507fe204493286fe82c700541ff881124ca0ff41ef8c9d195232ac653824f0dfd05360a6820b0c5618941738163246a09843648647010e0f2c94f92d082c70b9c00a820b0c4a0ef40b1808721f60f2c653803302cd058e1de814d24ba0b9c105862515761b2426d825f002a20445d281630ebb18ec3ae41638c4a020c105816701c6077400a816300b601fc1f685851a1a31b414f811d0d021d4c33780a701a232f25d2c01510221894041820b02ce038c0ee805b1a8636e4627807d24b61a043a9866f239e029a55dc0150416329c323806925150ef6173820b0c4a136c1de464d8b0a34da1dec14d05ce005410586250c9a021c1e5803322820ef2326c14d06a24974173801502c6082c6bf8baf0d92097c625807d24ae1894041820b02ce038c0ee8015102232343268d2b053e473c8e546c98c5a18ac3128ba48c8f005495542e785ce191c06180b7002a058c10586250d920fdc6558d9502ce1614018821d1a6d191e0a6859b05cf0f7c06180bd016e053400a820b00b6189406a82e7157620445d3923524ee306c0ee81670062038c0f98d59077243ec8f18c7900fa029c914866d052e191a6acc4010a6a16aa5d3c01505ce2aec408814d24ba2e9a55dc0c3016e00540b1820b1ae646bc1fb8abb0b0a360a5d3c0d507be030c05b820b00b6189460d81dd02ce00c4071821d174e0ee487d91e31a3631e403e8c41853e46125d3c3df002a058c02d8ba700fa029c33687650cfe313c2c28d1d188231ea627c05b191a31046954ba787be030c05b805b174e3434636807f053e029c8c391dc983700540b18625194e32d487d8c9523f10b9e06180bd016e053400a81630416189417381dd02ce00c4078821d24ee19240f9851918360fdc6278d0786fa03541ef80c3016e016c16d8ba718a201f401d8db09837053460d82e68c93030c05b86250416059c018821d01c6077400a816318360fdc3248c4f8342323463d86ab8b0a31b2324d27701aa0f7c00a816300b61924603807d014e19b43b2867f0d56016c2908c8d18830a7c08e464981aa0f7c06180b700b60b6c6cf8d1d174e192463d4c1b818602dc312820b02ce00c410e927706fa03541ef801500b62044625807d22d5192603e81b9053e1922603cd430a423432173c015196a) (ReplayFast.packedGroup 6 0x173416382bb0d910b1e681848d02660b1a4a5c01523b62f32440c62b0c4a355c24684e30d4b2bf416e8ab6841f088c10786a51a3a352c00a8be1018202fc2d380ad017218b417d8ccd0b3629540fe8d9c8d4b083c06080bf0b4e02b405c82230c5a17642e682fb129606ac15d916d11020b2c3528015179a2f4c5e28bbd05e20a7c5094a55808a19c24a5c62d04460bec07582c90d4b011434fc5b30ce315ac03a420f8446083c338469d81b60f9405346719a6a0b2c6a5862d0c4a0bec66682f1186216763128a83229236622cdcd351a9618b460e44d58cde029a1e5c13305750b26316862b0486062c16482cb079613542468cd91296309a26ac62515062544178822118050f2e3128cbf1822355c0b6848d11bd0b263128d2d181e32f469e816d05e2123447740eb802a18945e78bd3178a135416580ea841f083c68682cb0446343c316862505f632ec1788a83091a30c469342c78c5a17642e682b305ee2b62107c223058e4b04316862505f645b461880dd00be067403d82c9059606e42cd866b0eee1a14353820f043e46a41e5816902aa054407491828b3716046a78cd11b4e035c92c458187c2029c06d80d9197d0f2e06e862d0c56469c8d442c98c56138c3128d2d197a34f4178848d15f90b1e00a8bcf0596189461884848447088c16382c9192a2eca164cc95195232ac1f080bf0182169c28c929500fe325c00a8bc103220f2c06782c917fd0f2e64d81b904b2017c00a8bc1014e19b465087650d3604cc0f5829f18c10c060e680368593011405680b90c560b22163c2230bb21734180925d058e34741e582bb18f60a7c34e8d1d00be367c03d8191059606e4511859d0b3207ac34f87310e5e48421e5c2c7002a306c5f042c7844602fc05983cb043a482c180859b058d0f2e11185d90b9a160415d830107960b1a31cc05f22e10f2e1e580ad017245b402285870b55166e31c83c486030b1c03d82230322030405f85a90b4e14642cd8d1d1b3a017c12c830118f603a414f869d037245e40f543019b2a0d440c880c1017206ac3978301014e19a43ba870708160dbc1c386a51ae9166e31592ed0bb217342c082bb04460b1c03d80ad017200543158cc70b3645b444082cb0ce22f3402282c88ce3005431586250ce20a7c5de8c73027e2bb2338c1b900be02fc06085a70a32064431586251446286c0f583d507761a7c02887310ce2029c265839f21a1220605680b9002a18ac3128bcf008a134403a882188f6139a2cdc581035a088a2c0c223017e02cc2ec85cd03561604905821904ee0f1409982b30d91160611181ab0c56138c16383510b022084165859b03562e9a410c62b09c6189460b8a610dff0b9455b44858c56138c00a84848b0304a4111457f82720622163c5cd0446030494a85d50a9602fc05985d9058e34746cf91bb0afe0aec63d829f14420b2c16e8d35110228ca2bfc1ab24050b1e11180c1252a49742e685d50a9635fc8cd807b0322176437f82bb22da02249258821058e15fc2c08c0a8aff0a7c2bf82cb18d90b1e16382cb25ad0f2e00a8bcf05960f2a410c5cd0baa152c6bf807b002a18ac5f98d2b191a36b46c98cdf249e0a7c07480d91442472c28f83571b7628543aec3ab07a91bfe11180c1252a18b42ec85cd035612246168c4b241604cc15982f90d932b642468d028c7316ac31bc0e1004e007c2c3c3a500e9122600a8bf30c762fb2111c223249645b21e2c01517910ef68d580908447088c1de819d17650ef60ce8811235e082a111d181078a088c5d983bd091218942c38d9f0c7644f46cc458785960d442ec85cd057618942c386390c6e2af42458585053e34aa31bc3510b0e189426d86368c730fec5d84637891a460c14f8d268b0f0b2c3128a1b144612342c292cd1b7112262e682230baa152c1de8bb30bb20f1415d82cb0912347463d8d9f23760a7c5104489877a088c5d985d90b9a0f1415d8cc7230230b424491968aff0a7c63c8c8d09164ada244c2cb079635fc8cd84890afe34ac2c0cd1f175e32ea2bfd19b03720a7c63c8c6518fe3234245852101b24922244c0b1017a17342ea854b0c56288c51085851a56364c28f83d907aa36ec02290cc879700545e68bbd25b22fca1dec223176617642e683c50576189469a8d0d18da350c14f82c7227a49f2164c3d5073e01d2163cd43175218942ea85cd1a66152c6038a2114ca29dc164848f091218dc2c085792179088e2ec85cd078a0aec00a8263044632a45e08c9b00c6038416383fd17490b1e64b8c61053e195c2c3857f174618941058ca71962115450c8a550c720b1c1de4223878a0f2c37f806907fa46bc131862b0446038436446ff998e4604105929505960f7c8cd862b09c6453c8c186ff01d234746c18d990e5e2eaa37fc3df091a460c6938cd9239a03a414f80d92309088e2ec85cd057600543128bcd177a135411143cb84c617642e682bb002a18ac5e78d351a1a31b403180e1053e0f2c1fe86c9904203121e5cc6d0c4a082c6998d3d08aa123452a43c5878a0f2c5d986ff0d92331c8d783511766460455d875d059646bc1a8862507da16144138abd091a15ec66c87770cd6029c06c91b4957746bc1a88c590c562aea364c625189e367c31d86c8989f189426d8c2d859630b42c2863b257930b63158db9091a2aea5d9d2a90cad))))) (q (q (q (ReplayFast.packedGroup 6 0x44141624163829a04e40ee851105de058c68e91ef199a1cbc63d8c51053e082e0728c3f0239058e177814d0baa17640e680e104c6058c03e806303ba14440a581b30c5617148b6804500ea0dbc13b85a907aa144c1cf832f252a082c37990e51022038c63482c905da0a7c65d80d91a3d0bb62ea85cd0a8e144408e867f0eca1b64176820d128a24fc4a18c8b0aa63642163c00703ba17642e682bb029a03841318cc702c601f40a581b30c5a0124868836f058e0be413e91bf043e358c2bdc94b15b214441dd8c730342029c1648669000a1dd41de8707080e3082163c14d009243442e6813f058e442c162451180ba017c63542c9814e19a433687750eca1c1c33f8407023a0a7c68f42c7809243442e285d5243a03042d49295073e09dc28881d482c7077469a8d0d197a47ac6368d3700fe017c14f83e101b2029c33687650cfe1a6c08e805f01c600448a081eb0182464a0a6c14b036607740418015179a2f845e28bbd04b2065c14f814d17e616145e7920b1791053603f805f002a098c5f284cb07c2029c33687650d3605340f581b7037208745e7414d84c6005428c85a70b520ff45f8851f17bd001e0b19235000e32a45d98a13194e0fa40a69235230232440cb8a13194e018464d8255193a088e06b80a70cd21dd4347821385e206d20a6c0071952058c91a8bb31426329c1f48c9b04aa46042d48cab19660dec6488061032e028606c916a800f18b400382fb02c648d4033801501422f846a58ccd1a6a166c17882cb008a0374545859d029a367c2cc8a890ce216b2107c1bb03b1028600380a10b5d03ae05680b109b502860b180070c5a0bec075923500ce18ac8b780b107fe0b2402280a10b6503ae91a801517a603ac0a682c681431d7403a4007841e02842bd801517c203840b180071b3e48d469a819d24ee09848c08d950e5e16ac1f380a70426088a2bdc05d00c231ec32b8d8284470384130866b0cde1ddc3a986a70db61a8c31b9260842700545f08067036e07cc67c80490ce10286003820f02c648d48c08223042615fc05080e1246a49dc13080670c5618942d591530b0a15ec3bb87510b4214640f9801f00ea0eb4576457fa46a19e465e421382c648d48c0820f000e088c070819d24ee019c2bf82cb0b56084c32483fb0b0e0e9429a802106cd19266bf80a700c2209c2c28d9284270b2c070826100ce19ac33787770ea61a9c36d863704fa087c10986a3036e07cc33880490b0a342a31bc2cb01c20674130806705de09dc8e392af052e19c400f92288aff48d493b826100ce350c69b83ed0afe34cc2d586370a6a07ca2bfc0e100c2029c33487750e0e102c91a806706de0dc403a804b1a61088e0ce923524ee00545f98bcf07da161416588270af61ddc33584cb014d001e0b185a9142648d48c0819d000e34d46ca872f1b06367412a806107c60dec8b54007833a058c130820f07fe169c28c85a9142648d48c0848501c2088c13e848905961924003857f19a2033c60191bf197115fe06c80cb0d09001e12a821f0de60674053866b0eee1a9c3518007077a15fc342ccfd04723082324ca1307fe0174030879318f206ac968457f84aa1bcc0ce80a70cd21dd438390d689131bcc91a8cbd091234da111c16314261bcc91a918104c2083c1ff85a90b4e14640ce84850b2e18b417782f904ee088c2c186850c9215fc4a5c94b19a2033c601494b81b2032c610457f81c218b4315857e8de70fa4962464984aa067405386490cda33446658cdd0eca0c2c1bd8a5c8d0b018467a464984aa03840ce8067014e19a4335866d0cde1dd43bb87650ea61a3c34286a70de61b6c94191c7052e48a400f807506de06bc1ad92188b07284c91a8cbd1a6e4b0c244cd411a6603641bd806106164a3a242c015179e132c5f28bdf17e209541f0806106160dec8cf420f82c648d41078d3505963664315862509c62adc2648aac841f058c130820f0912038491a8067090a16ac02481bb0ce207ca242c62b09c61212107c19d02c6098491a9181041e03845098a5515762e2c4a5827d043e16a42c18d670c9203646614649814e19ac3bb86a70d0a19a43ba87071ada12345d18d330c9235022c1c26101c209f410f92351716295431584e3033a26ac05386690cd61dd43bb87070d0a1a9c2c18da71a6e12345d1c2cb2459160e2c18db70c9236322c1c19d246a123456c82a90b06453c1658ca29717095469e848d17152aee13083df07d247b24d5c62b09c648d455d8da7135634da55dd23501b232f44d58cd894ab18ac27180611a660b2c40a4a1387fa49d24a5c62d05f2088c31584e3246a12163128ce724de340a111c067057a48aa107c015179e0b2c2424163841e32a411192c1193a18b417d8c9102c616ba32bc1ab235d058e64b816300fe035c0cb805f014e19bc3a986db05e21aec10f86571936220604290ba8caf07f465980151782018c32b820d04420bb45ff81e701ba2954544457f8afe46a2364c2670b4d1a7e031804900e9083e111820f0b5d0b1e00a8bf3179e2f142c282cb24d1083e1078267010a08740de8cf90446083c0428267043a06f4013801f058e02b406085a70d921a7c4a546c9804e007c00a869f17a50b1e316808504ce086410e81bd048e009c00a82c707fe031406e894b17a50b1e31682fb1102252c31682fb0bb2) (ReplayFast.packedGroup 6 0x2fc2173c21f03a5054603d80e702d60542164c22b04e31b0c0c3c7590d6906160c386330309088e178827084171a741f286690eea059e3838408829b01a41b640a78dbe1c12003c0a70542001c2bd8063014e0774315814d015a01d48b691fb059205120a6c0070af6018c05381dd010618b4315862522c6059c078818f028a037417640a78c5a053417d800703ba005431580a717c2352c6668c7b0272035c178813f1b2e082c0d48d9909c2113c579420b9b2e077463d8c5101ca017466691ef22c605a40d786930eca19fc08f844f240e3662053c14d041648d4323862d05f6001c0538139027e088c02e81a105ce02fc0d483bb063e30e466a8cd901ca113c201431f8c5613840d0832f01ae0bc418f43bb87d64a1a18fc05d00fe020c312831f02ca05a48b3432f9aa6355c2278af305ba2ab218fc05d00ce00c407181f1052e0eec08e42e7800e053431692350c8e029c11181a100ba020c315862522c6059c0c780e301ba0c7c173832f0807047c1ddc6810ea619bc201432f99aa113c9038cd8863f019c1ef80c504d21aa2173c00722c605a40a692350c8e029c11181a100ba01fc17380d705e2459a173c0070c5a18ac8b1818f01ba1894041816701c600c403f814d246a191c0ee8d53063e0b9c8de92071aad0c7e0338269142603140f88d4907fe0a5c5fd8d4f01b2472a111c07f029a48d4323862d05f6001c0ee8c6518de0bc418f822307d22b7c5098c78863f48d4030884b18f2284c24540a780fe077400a8bd323862ef45e2805d03420bc405381a917da0fac8b240a7802a07745de805d00fe18948b18169035e1a543a9866f014e0f7c1f584db17d9082e00381dd0a22053400a831f17c234746a591ef199a31ec09c829f01ae0bc41058c50863f001c0ee85d90b9a0aec316814d05f62b64960814b0366144403f83bb0446068418f80ad018e1224053431f800e05340ee85d90b9a0aec31682fb15b2052c0d983bb063e04e409f857b00c601d41b781dd0a224b0403f82230342100c334866d0eea1d94383867f091206a42bf8169065e03946218c55080a035c61c457f8342077428880830c4a05948f480e3053e047c691844f1a4d12260ee8511010618948b1816702d2038c197440380fe160405391e51a9d0cbe0d086690cda1dd43b2868f0cfe047414f8d0f1976474c355422383ba3194637819704450c7e56c814b03660eec03f92c103ba144404180150c4a2f345e991c3177a2f1414f81a105e2029c334866d0eea1d94347867f058e2ee40788c3502c90b1e072811c829b0534130923500ce001c0ee814b0c5a17642e6831f05f20ad491c81b3245648a40fb8245058e007c018851923f6037c03a9141028a0dbc06081910746358c0a581b315b2020c03f83bb065e01746618d6708063582197c1dd010631fc6328c7901b2102c0309296863f001c0a68067063e48a40189141035207740a581b3058e007c056813f0272064406080830c4a059413081f70a3218ac271832f18f6365c6cc844f090b295c1728aac865f05a491a81dd065e49dc245805d0afd0cbe03f862d0c56063c0ee806700ea0dbc0b48261246a020c50985a91576121402e8489013a09541978cd91b1a369c201c0d925390cbe02e807f0c56138c197840319aa113c556820d1301100e06c915e865f017493c8c550b3a115407290ea858f053491a8007002a2f845e782c70b0a2fca18fc14d246a001c0ee8297063e04e419791ef1a6a31ec628825500ba039408e86810ea619bc0ee8c7b00ba48d469a807d23de1cbc6ca80a707ca197c0d48d98865f053418f80e1000e15ec03380750c56100c197457f8b5615342bf8cbd0b0a33722bfc6a900fe457c8a980d90c99100e18f80070af6053403380e1027e18ac27382bd027201d41b782970296189426888110806189400381dd063e053409f84d10b520b0491a825518da350469d8d3d0b06113c2ab8b728807189431584e703ba284c26886f300fe098491c857f0b360304242809d00ba284c37991e90cf61a043ba87530e0e1bd4201859d80ba169c28c8a130de649e48cc8da6890b31fc63280d90909166e04e91628aff0774316862b031e252c8b180c1090a01748c591e8890b189431584e709a231fc6418c8718f2018422690ca863f0534003801517c20b1c5f980150c762fb40d4921d17910b1e00a8bc5032e01fc130923500ce020c3128a130b52121428c85a703e603040188166854300545eb416387c210120a6c00703ba17642e682bb029a15ec0b1925d01c2018c0a581b3010618b4315862500ea0dbc15091ff2496097c10e821f006205940c7872b02720b1c6b142a1800e07742ec85cd057605340b1925d054215fc2ea85d9039a16ac03180e10af601d40ee80830baa175c2c383ad0756051418f80f1006d15ee023857a8aff0534070862b009216ac86783d48af7020c316862b0c4a2e82150c14d02720a840708063008a01d4315832f8eba16aa150c62d0c56063c8b181a90322052c0d981dd010618b431586251296063c0b280e30542144403f848b0d52029c33687650cfe047414f8d0d0b0a34aa0b1c62b25da058a163c07f0af5058e131800703ba17642e682bb029a0384031862d0c56331c163816305f209f412291fb008a0514176c07505930ea41ea4163829a17142e6813f02c6)) (q (ReplayFast.packedGroup 6 0x34c06a8fbe99a30ff41b54ccda16e1842665c4ed0a0d2eb65d68358998f00e4047477580861dd2661c05d25cd32fe28781d8997b015c01b4cbb8c16178265cc0c3016207cc00f80749963069c07b812a990f0fd46434cab832a462c0904ca3898a02740c74ca18f0e18f264ec4bb09cd32562758500992311342174c2189d646ca452c6090ade1872368c6d11841223e2ed90fe8da31b44452847d111d323620c86ca991710642204c87862a0d9a641c70f0e9931fe1498c7b8b7a141a63cc5eb21893086610888e98e7175431a4c6f85021b1c9104c219842139a340c6fb0d01308625e888e913b12d420c84428da330843b4921f0da2157444e4c0f8b22303a60ec5e30cfd1b4660e86d098db10642234c6b8ae243fa43cc09d07b921be20c8861868e111a368c88f0da212f462a845f10f22184233886f068e112243ccc5508be12f4368833d089221e2357c6db0d5d31a63b48c54983b30843b4487990de118c43c4823868e14523f0c0f102bd1b4608187e1104630743689109240931962318c59085d30863678c20983b01ec03e8c1c98c30d0487f4c5f89ee00da62cc6fb0ee31dc48884c558be64442628c7692221313e08b8446989713dc27a8036988710642504c2180f601f46104c3f84e649aa61cc113088505e60828178986b1bcc33d4c2d827a0622613c2770b5d30864118c1d8fc2306e14182ce982f11cc8854c11837a085a607c07f00fa301a605d2252221301e276858c980700740e94bff896e129a5fdc30d073643ba5f9c5250dda19ba5f8d2dd061e43525f6c05303b12fa60d0819d034a3cc25f2c03f00ba032c5f082c722fe19725f0c17501192f7e2f681d897b700f41bb835b175b2eb40374bd7834e03dc0af4bd388f613925e7c0e1179b012c8674bc983420a7c08e421184a606e410840ff82be454407f84a0978b120c2694bc1806603cc07a814d063314dc29d85e0862f0c6418b85e0977b12f41ea4bb9847606048fa4bb387ce0f8c83490570a5e0e741b34bb187ca1bf25d7c17512952eae17a8634975300e41c48ade974f01bc5d2c65b17471aa42054ba1807205b40474b8b84c609f2576c3e722d52b7e15c806e95b308ec85a4abb847618d252ec30306b12956077812a935700cc877494b8362023c8dc8690928b0fec0a6484b87f60daa414c6770cc1209e186881187f643ba3c9c661011d1036354840c8f1313042214785806a07623c1c52f02991e0611e86348ef31b343bc477f861a43ba3bec29705891dee946840c8eef17ac31a4775885604223b6c30d02991d9601381d28ec7130431a4761861a0d9a3afc30306b51d76186839d069d1d6e87185068eb30cf486090fe8eaf143c1a7475588b21d4e38285c08ea30e4c206474f861a0d3a332c08d14ce198a108c08d0cca0842189c3130622178215cc6552372023a158c2b10ba60ae2105c0db04150ef603c83bc85b70fa416d46a380fa1a8a3a4c0d5259d1d161f2840a8e8301848f0473b87d6466239cc07910511cce2a690f8858f0654163467180c619c22c3c0690b0d1cc60ca92b88e5f0f8c942472b80f24532393c05303a51c8e1c990f08c4717ac311406f80b601ba282c5e50a09141e2f28506812301e4048421180fa08420a9c07b02a5055e03d815686b701841ad408d80f202321e0c07f07810d66030835886bf01841af435d80c20d720aac07b02a907ae02f81ea82470174091411f80ba047a090c05d0241047602e811c877f01fc1df408f80f2023a149c5e905250a562f482948863179c21844358bce10d2219c5e7086510be2f3842e842b01f410a46118bc6184230ac5e30c2910b62f3842c8a13179428444ff8bca13fa280c5e50a011c7e3b6875e8e2f1db438f470f8eda1ce233fc77d0cfd1ac63be86b0802f1d9400b46778eca19da37ec77519c518fe3ba863e8dc71dd437e46e18dc61b8236bc6e30dad1b1e37186c68d6f1b8c35b47058e661c8a37dc7330e2d1a36399868c8de71d643a746ed8eb21d12373c7590df51b7e3ac873a8c8b1e2432246db8f121d2236cc7890e811ad636f87568d531b7c38746a78dbe1bb234ec7310ea91a6e3a987268d2b1d4c34a46438eee190a342c7770dcd18a63c286288d031e0c314467f8ef618a233dc7810c5119e63bf86288b831d8c2e0466f8ec21702322c75b0b81005e32280168c87190c00b463f8c7e005a336c0e900ba45da0a8c19302a119ae03392288cd317a4900465f8c0e44da289c5ed0a2507c603381f083f3019c0fc41f580ce07d20f9c06703e507de03381f6843b021410e4217810a085a10cc0850431086e042821a8c3717ac30d44438bde110a251c6250945129631284a4894f189425344a18c4a12821b3c06906cd04ae032812a813f020404f45178bda145a28ac5ed0a2911262f78448888b17bc22244418bde1102223c5ef088d01d603180748c3b17ac30e46218bd6188230fc5eb0c3d0586041816082bf020c0af416581060592254c62509510da6034836886d701a41b546578772001a326c0852411192600a91d48c8f181c8864637862a437a2e2c04921a1167603390aa8b3700545f94583802a2fa22c0c01517c915fe00a8be08af700545ef4511802a2f6a245c01517a5122600a8bce880700545e643bb802a2f121b6c01517790cbe00a8bb8863f00545e042ed802a) (q (ReplayFast.packedGroup 6 0x26f41df4ed986160efa759c0b9004a44fa73ecdab0ed11ede3db86149b6f36dc6e1816f1c1536de0ba816b1b8120a6047882902113646031807900fe37341e78e5e8fef1fdc6c88e7d0c3236dc23b836f00d2018c01480191d663b6472e4eb386de018c014801906fa0dc47594f319d363972797c06900c637c41bd8de69c1301a403280631c120dec6ff4f2b80d2018c715837b1c453bc613e85b29cfb1fdc6db8e371cf936de6db8d909ddf16542844ee5882244a2771c2d104ee0bfa76cc37d071215bc1a790489d673acc72d4ed780d23b5c1be83891e2d3b5e03480631bcb379c1b88de49d370df41c490489d27182415f861c9cfb01a40318e9321360e5473e4e9386fa0dec7494d919c6e36426cec411085936466ce806700c600640138e8d201a07fc7ed8d9121453676893806900c63aa474d87f700d2018c6ce8379072638dc73e4eb38ade0d3a5edc30317b53a6e03480631d363aa62ba83b49d4301a40338fb09d371fdc42c8e9580d2019c03183790726390a6dcc0671f6536b642c846110e11fde71b87f690ef203c910483b85a636e23fbcdad213a36b43fb883b10ee01a403380651d2a3cfc7a9838105823a6c6cec7f50c8e367274dc06500ce3cfc41d857503fe3d5a74cc7fb03ce223274ac0690fee1144848483b80d201940318e8d1c0e114473e47f790ee0b0c160883b05c21fda43bc0631c6e39946d68e3700ca01a4033907320ba3d2c7fa838108a2215488586070c1221dc0f387f69c6f02f46ddc0b909b136e6312910e9b5b36b405c80bd09b218648364dad9b5a0b0c16087fb05c221026d6c0b9017a13646d6861d0c0e21c46db8357111936de23f88589b6322341ab88709b5b01a482e4daba25e48826d3c2d5013a091a651c2d51945368e69992049b3f019c0318fd91f6607fc71b4d9d83ce217a6ccc06900ce365e27985469b2b01a47e24d938032009c0ec47538c021d4c8944d918ade076268fc6311a3d363632c86f506fa4b8a6c3c5db0bbe07326c1c30306e60d626bfc3fd06cd35d605880af0b4d35ce0e381f09adb0f042d0869d0e05055e24681568247066c07481229acf0c742f04253815602a41878055006d07ae12981ea81f703ec0954d6381ba01d26b0c6db0d79356e3b4873709fd356623986ca8e330c9c38c84310b7616fc2838c7f901e0a4a38cc7150e321b7c3638c7e9aaf16f41494d53864e353e27684fe8b6f16dc2dc8d369a9712fc271456789e6159a6a4c2d5013a090a199c333068a00da6a1c4711139350682a8e6906ee4182555c5e9155534f67f08fef0b0a3fe2695c1e71fed31a63e8818c903702040418184831b06343bc881a8acf159c87f4893896e129243fc087010612e425247fd8c0e18723e3c02d03e11f0e05b80b3010e020c2e884d909511ea623e861e831b06343fe8779897a498a0c6d263031a34ac25e84ab0f5212dc43f814f11260a242c987788b83170437d842c8f83130c89a47bf898a0f623d9c67f18d11e5e19e90fe8e5719fc3b48614831b1cac0c687bf0f8e1e5c040802b0036020c3d98119020a1ed67788ee502da3a6a0c6c72b016a020401680831a5a1f0c0f884c1031a1ed46918083029e3cbc14f8f6a8f6f1da48979204831b1e5c169818c8e570b0c403872b0f6e1f443da87c724c60a242fc87c109821efa3e0c7971a7a118c3e04d3d8f660414693c2931a2f1b1c3b991108f8f1eb43e34d0f88da11025fbc501101f1b7c36147b78e561edc3e8c2d117ed1e6e14082928e57348c05a802d0e561fc40f8879b0f5a206a0c6c11303191eb616980810106350a3cdc81b0f361eb468787d1101d201625986348fa3087c00d802d03a61f440828ed9053e3bda3d6c4bb24c51e66775816d1d291cae6918d2b0e5600b410f801b03a602d401681f1010a020c3cc8f648e571cac6918d2b016a00b40f8820d100a1eb468b8d270982343a693c0810106349a68bc4b71a2d2aae3608668910717b431a472b9a4634ac555872a8f3334f444187989a631da468ed12f0cd11cae39582f51a3a087c00d802d03a634c416588829a3b087c00d802d03a602d40f880851a821e623bcc20d0ef1323e27685009867021468e8c3302da05bc7774c339a3a02040428e9902d63aca441c081010a3ae40b68f868e57021c00d8085005a020c31a85c90e562f7c2538d491866323c4414d49803600b45ef80850f5a323e1068ce498670204041814f17fa30cc0ba8c8e9a2f345c3d64d43897e062a6a0cd31059634f679a829f1f5534ee209842e9a5b021c04184b51a59201e40388309a5713146954d37885e34d61498d338d8e1c62698c081010a020c7528f6504423d9a696c419094d34ae16980810106062a694c01b005a074a403c2e5100d349e64c829f1dae3cac0ba8ea09a4702cc015812a993302040418f5b1dc205d47534779810a020c1678c990ef1347e5ef82449a3b020404280831d523d740ba8ee29a37091400d802d03b130d661a858a97ef02040428bf69a2f053c44142658d8e0992687c02b00360462686c28321c11cae015801b0bde0462389c03900de1c4c3954d0b8d0210b2683c63305fd340e257862884cb1dcc30841c384ca070c0f94cfda2ba047267cc26119b933d62da85bb08b1338e0e481cb0bc1337e03e824b242133760dd81f299b301fc1f586fc99ab) (ReplayFast.packedGroup 6 0x380a66cc37b21792aee0318ed71bd510fe2628446877b2aec1c483bd087e01a482c813d1e392aee034832f077a412421f813d1e2d1f6627990fe877b0df419780691f6610fc197837706fa04f478c432f8fb210fc09e832e8733019c0318e4701b23872197ccd900c60cbc1cc8dbb07de1f641b78d9100ce01946de83831e4e3b7478281a3077a3a7c1e986e703f63c2a373c0bb01562eac55d827c877b018c197836f1b2200e40648dd91e161b9c5d580671e0a02ec055805904fa16a410f8f2904b60ef2373c0671e0a019476e80b900b2009426284b702c23bd43738ee89bb3019c0fd8f049b7b018c6f54cd99b760df41bd839907de018c6f88ddf00ca37640d180591bb60364204870719b21bf46f48079079e36f26ddc39900d236ec78e806900c6379c1ca8f211bf6019476d81a307ca035402c8de102cd381635484089bf7019c0348f03049a096c78485a91e453786034807900fe3a741e78f1a9b771f646d8c13d087d193e32786148dcf0344373487b8d8e0a523ecc43f00d2018c3ec843d1bc63c3c1be8f108fb3018c1b787d910f636c4730487b87321f6443d84c706fa138c0318065212637ea3ecc06920b2018c03487d91cb921ee1cc8069097a12dc1e68eb31bc236ec82b887b1ef1378603184b71d660f3425e8e5f1c2621ee246887a9b77006421f843b098a00941be81191e2136b62fb91108dcf03a46f0443f9b760e642638069004e38dc27286e7212237cc21f908f07123bfc83f443f86de01a40328dad071a0e4c83e8f51087e113c43446e7898e13941b780630dce36b41c08379089a0dcc434843f1cdd1b9e83480271c0a0ddc1be86e7210536ee1cc84c71b763a547928f1f09be381278fcf25098e113478f4f2580d2018c26380651cf637fc2278f1f89be21c274ac0691e3e3a5479283931faf07ec81d4f2580d23a540fd903c9e3f019c1c0837d201207ec8204efd8c223a8689882929b7736ec71bc0691c6e3a8478f83931e393a861c0837d1e4938de03480631c6e379a6ddc399098e009c6dd84df1d423bf48488e05089a21c277ecefd07020df47eb4efd80d23bf2866c37d20d5426e1c99058a0d301a403190030e6641a41bc8e88a103426c83f83972101426e1c6838f212d36ee1b78069213636448668dbaa19f0ddc1c1838121114336865837d06ee0e0484150cb9b0a0e246b8509b9e7e18d2801c3812005381603280631c0a424e22a8870a12301a403280631cf637fc2278870a0d301a403187331d1d400e1be8383213d3e7e40785089d4308dc3934d1783f63a821cccd170732385625e84e69bdf057c70a4dbb80d2018c5f38bdd06e62f626cac1950369364601480190bde17b41a74d179bde345c6ca806700c636ec09e8e3f1c3e09641b880631cb6364406c80651bf63e1e0ca83e300b2059e37e81669e7f02f4031802925be15fe32b857e9b7737bc68b80632135365668b8d951bdd34ee2568d3a9a2f37bc68b8389064236ea68bc3991bde0dbc034813d08e2345c3ec90591b630e0c83787571f8d1f661b7806906fa1f6268bce9b20991fde68b92048df33e741be8f9e87330e646d886f90fee37bc1b78f871bde0e6437c8f3f00c6400c829ce5b06e23982801c6f9027a37ba79fc7f706de01a479f813d1f0e414a79fc36f0052006479f843d1fa7158c1a74f3f86fa36ee034813d1f651be61cc8def1fa60df41c183811e7e1be46dd4fd3817a02e40318fd309b23a3279fc37709a70df484143998fee225c03480630732134c43584671e7e3d8673d907f0712423a269cf611bde134c1cc8069027a3a6c7d94f619bde134c6cac06900c604f472e44d3873202f405c80691fa6425426084d308810e663fb88971bde01a403180270732365421e83471112156c7e990971dfe39ea6cac7f7112e01a4031802710d6119c7b0836f00d2018c09e8e5d0fb30e5482f87571b290e663fb889706de0e644358467090241a237cc0270dcf42447eb43998fee225c19083471112156c7e983990df21b9c897876f0c1e1f642dc82929fa71fdc44b846510e13d8673d8df31dff424477e4e9580d2019c8018e9520013bf67e983931fa137ce6f98393072a425a6f9d08f072e424a6f7cdef00d2018c6f38f1d072a3c8478783931e3e186477f889707123b5c77e834710e237cc4444efd80d2018c6f383951e423b5c1b78efc9dff37bc03480631bce3c741ca8f2107263c7c76b836f08e23bf63ab8efc9be717dc30787690ece1cdc38d8cf50a0937be6f7837d07063c9c6f7837706fa3c647b38efe9bc305b47b04ddf80c6019c6ef825b049a37cc2d48de09e5f19143b34e379bda0de46f54def80c601941b781431bde11c46f58ed71e5e1d5c6ee4def80c638dc6f750c98dea467487391a1001a047a862c6c322aa081285ec3751cdd42ee27685910a0142ae2798512a13704f473050918a1e2fb26ddc3811b7541a605e80b900d2136484a4dbb817a36ec8514549a25e0a522a2c5490b9e1512829d053071e0ddc82f5053a0920e0c8294fb3a0b23eae1bb904c8eaf00a400c87569f0f10f42404f678a1e364a7b0c0790072023c330865d23121bf40f2811c905305d44144ead9d5a3d840b78eb69d5b05d40b58eac9ebb0f4c55d4f57898221827a9c5f30c793d2e11d827c89a710642694f3f86de3cd63fb8480937b)))) (q (q (ReplayFast.packedGroup 6 0x65406b8cc28877074c28a42f58bd61202173c67d05ea490a0f0c639002a078403182e71bb2377c19780e505e2035c0ca81b50d2646245e4429185221ab466f43558d261a3c8c486fd05eb0d5408f42e7802a1e7476b8639065e377c6d8861905ce3cfc03186310c660bd471b8e210efa373a173c63900c600541978db10b5210ec1f881e11bbe065479f80e505ce39bc5ec80d90c6a1be425e87948df3096c02c8c4085cf18e40318015065e3b5c3ce8db10b5210ec1f881e10a42186466c8f3f04d603941b8830317c618d417384550f2243a41af42e78c720dc400a879d00c63a1c26e801505ce225a21dce8b06e239da173d21f0ede455410341e180ce018c6ed8e40802b18e41c1837d06ee0cbc3ce8ed700ce10ec37c81e1002a402c7fe8f671b7100561b7837706fa32940fd82e7002a1b9c7df42e783f60dbc1bb837d194a0e0c00a82e7208608e471042e786de0ddc1be8ca5002a3d9c37381fb207107861bb837d07061e7c0f08ed11ece3b4a0f0c38306fa0ddc03381e120163d9c7fe41e182ea01e4068803b00b2006401381e10cfa46e4173808c83c30654068803b01ca0b1c39881e503c20d4c1aa91688f3f0e0c1be87ab0f3e3f623d5c37d1d7d1e7e1be8db90c320dbc1bb837d194a00540fd8fbf0c6a0bd4710877d843e1df237cc37706fa0e0c03486f91f4e3d9c7c6443b865e18e476b879d0f3e0e0c1be837706de01a43d586f91f4e10ec3ab8f8c8f5718e41c1837d0f3a0cbc072836f0f5610ec1e987af0f223cd23d7c03b0cfa46e46f88ed30eae3afa3d5c63907060df41bb879d1dae0dbc8428619098212023cfc4bd08e20dbc1bb837d194a0e0c00a87af1bce345c3d590850f3e364c7e747ab86de0ddc1be8ca50706005405d802900320d3c3cf8fa70f5605d476991bf1b3d1eae0ca80d1007602ec0d88d9f0d2246fc8dc8df11da51e7e05d80ab0c6a158c13e82d50fae1f7c082879f06ae1eaa3efc86906ae21b23ebc7d706ae1f7a6f3cca5002a2eac68bd04320721d5c7df4ca59b2235da3d7c47107060df41bb836f00ce07ec8058db90eae3ff23d0c76b243d1e76197810300ca018c0a141e98b0618d200bc03f00f203940ca8df10196198432e9189002e1bf40f4811c8f2741ec8338585202d1e460d18455023d1dc60d1811c8c7337bc19780690c723e5c3b88f950f2201a466480630af61b9c1e9879c8f2301a401d8eb701921e443c9879100d2019479980e500ce3e4401d836f0cee04240ff8f8b084a3e943ab879d9f3a0e247d0479180d202e4012816902be3ab23b8cdef0c72019c03481fb1f2118e66f7806900ce019465286390ee2065479e81fb1e851dc66f7806900ce1dc47eb90008ee337bc19780d100760dbc034806700ca0e241ca81b10d2619dc68b879103f63cf47fd877120091e460348065206e40fc7a187718eae039421281088ecb12fc31a4639865e37bc65287650c721e743b887908f3b01a4031857b00ce346485f479180d2018c2bd806518ee42fa3b8c0e50ee20bbc14f86b88ee3040c05d80ab194609f231ccca50eca0cbc081806900ca018c0a18ebd0ee23e0403280691ea2019c8008fd1241618e480e477188be1e446f7832f01a201641c483950f4a11c423e87710f3a1e7c3d7819907ca10442fb81b10c1e1a4c34787690ece462437e920d0e3610b422e84ad058e1e840f28de69d7b009405c815e994b0cbc05c8069004a05a40b58ca502be3e026f3c06900ce018c2bd84b71a3218d2652c32f017205a40128def071232940b081750eca01a4031857b1bce30648874e95896e0f626f3c7651bde379c05c802502c212dc03480630af60f3c86586349bcf02e40128161096e01a4031857b06de0f546c88634994b05ac03480630af6019c6528ead1eda3de47bf83d30dce07ec7b947659bde0cbc03480630af602ac00c86310c66379c271876502d205ac74a8ead013e08f47bc86e71a2d1d966f78de70c66139c27184c70ee20b4c16a80bb01561d9274aceb31d3e127486c477188be11c423e879d0f3e1ebc20887058bee116438287709bcf3b5c74a832f020601a46f381851d5a1e926f3c6330c6237bc03480630af6379c68b8bab1c6d3a566f7806900ce3a7c74a8ec31d7a07ec7634ebd80d218cc31880630af602ec0558bab04fa08dc75e4ed7865e040c751c06500c6050274ac32f02ea3a7c74a8def0076065406880bb015619943d2821f05a61d9613e87651a2d3a56197806900ca3d1474a8ea29d3f02e4012817f02bd3a5605d806900ca009c0ba87a505aa085c3e28f4104423a523bec77d17c93a56319863100d2018c2bd87651c423ef23a9c4110ea538de05d80ab1e95345e68b80691f791d9600c87649c4302ec0558bab04f937c60ba8df09bf700fc6f8c0cb011d37be197806300d239e471180d900ca37fc0ca8df123121a4c6f781b09be3018c03480651bfe03940338bc91c8537be05c806900c600940b4816b1bdd37a62d385ae9bcf0064013878103a520a601f80cb1051378687f8abb8bb6111a1dec3470fb10cbe1de832f00d2018c55d90531cb92aee19783bd1575377e03480631c4238941b88e229b6301a40318db11cd639e41c38e7e9b63336473a83711d112aee6d88aba9bb70dc47234dcf9ba20dc46e74dd99caa0dc472c4dbd80ca018c6fe8dbb86e2) (ReplayFast.packedGroup 6 0xc7601a802106393e3606180b11f013e2e27785990b1131be63786289f0f0fe40624f8184fa38827bfce370a950c7618e830f08753dce0828ebe9ecf00543fa4f558b2218a27a2c73d0e7e1b1c37d8dc286ab0d545794ebf8b6e3afa7a1c46313d93d062cc89cc9e7b12047f94f3989e6158c2894dc39b8610ca605c5e918151a0634084349e6b0ebc02583b49e670fe42d34f2f8b2219fa795c01510b13ca627685911e4f438c2804f25850239f2791c73322213c8608780369e3f44c430a4f1d846a0f72627c4c10692313a78dc2d10eed3c662f185e514153c5e2328b7090cb00544324833802a20ca785c01510c53c2608182929e0b0cf443c4f0388c62db2603c591180d3bfe0818ca29deb0c8443c40bd89de17d405e4d0d8bd23432774c4bd09c53b7637d873c9db744c490f41cb839606f42894ed785a23b4e13b91748f431e843c64ed1867a159a763c32121fd3b0e0d380f702c13afe8888dc58ed244bc9068dc49d7b34cc2174eb79cfa1852759c46313e53a863b486109b2317cc6c8874c9d0315942798e809d3f13245b84e8b820a0a523ecc5650fb13a1e34084329c3f186470f4e818c0e1502399c5490ed11c8e399872298cb10446324e778b222c1a71ec02103b138de2e186349c430fe42d7486d90da051a60dcc1b1c3b444c3344e1b86ae148a705c56f0a25163e27785990b1d382616e8acc9c0b0c9c87e4e038aea16ca632c1050bee31926fdc33f07b937de36382929be7118c14081051d4242ba6f8c1d10a2937be2b8833d0765379e2f185e713d5377e1a583dc9bb719fc6ecc769243d32ae02e8caa8fab00543ea4dd7828a0ea40a04dd5820a10d469982949ba301d40a04dcf890205126e5c0f10231372616281449b8f16645614dc5885e370e2df82929b7b099c2d74db1858a35a26b6c3ed1ad9199606586649b1b06ac095479d81aa1e720f2c54f03c9354e06a8d8c9a57155c6954d0f81a206c25e0c3fd17810b6e06a82da8faf17dc3eb419fa19e42020abc19f02ad332e2c88d52996b033c0474be1807e2f825d4c0cf17511a8e12a86a28e8b03643a2474184ae1d0239dc0610e751ce601c8738995312ec687463987c218e21ccc1a90731329e0d487ae8463037c1184c9b807e37c243cc4c510f1325e2c88cca858f0174163458781c2161a296c07b0c4a01fc65490fb194e01f464d9235192e452c65a85d50b9a36c20b2c62502ca00cc8a880c125ba001a197c52d065d358e0228d629b7301ec03e8c1a9b6f0ffc13380c49b6314842a586d09b3f0fec5fd4d9382060a526c8c76b0c2135ee0dd81f09ab717dc3074d178aa6165464a4cdf84c207da66cc7370d413296018801d03b131060fb82691af52f260dd81f4975f17742a34a55a2ba01ba436ca55029107ae0dc81ea8fbf014c08c47d788c6104422e47ab8976110a3d2c60b09e61502399c7a50e651c8e3d28e890e463a3a3d2d0031be51e761c984048f2b017c0308f6c8efb1064251475783521f8237cc5e106261b9e27d80368c8317cc8a3863c8c730c141df44d78a5e35fa1e6c6410cd90e661fb849d09ad0d56573846316190cbe2e785c70baa176c0e382e784c207ca118c2330427014404f41e58bea13ac6ad861083c321ac2318870817b3cbc30840b9898a063a00ac0150c7202e419083771b7902e60328063002a18e405c8dfd1c06018c00a80651c123d9c6fb40b980ca0df41c180b91eaa3d9c79c40b980ca36f41bb837d1e9d01662608446805312b4209842c802f18f48599110802b0cbc0318015002e022401484bd096e3acc2628db70f4900a601492db002f18e41978ed7002a0784014800706de36440338063002e0e647228dc700fe0f4c02c86e71c79016603180671c3a093c0ca80e500b20d541094017865e18e476b879d002a0784014801706de018c05c8471017a3cac3ab8e1a817b0dbc0f080b9065e18e476b80150052005c25e83d9000e364403180bd03ca01fc03d8e171d3e18d20f2c0d91f0d02f631c832f1dae00540f08029002e016405e868303ca0b1a05ec63901b20f8c70240b985ce005431c8063017a02e4438845504610b9e31c832f1dae00540f08029002e1e5406c819507c6016412c8166849b06c4702869884631364714401780ce018c02c82311c8e389401f807901ca065406580171be108c6003836f1b22018c7128dd107a608c43738e58846306540318e8107d201fc0338e4701ca016406b824d188100a61b781e1005202f496f8d91002a3b5c19780e50c72019c0318059079a0f3c37c82310f561df47238e25032a05d40658dfb002f19848dc918905ce047c0528353002d1df6197803f06de07846c880150f3a3b5c067877d1e5606545d7477d807e2eac05d80b90156018c01286190c6a09f410f82d501220b140af8661052e46245f2877c8f57005431c806700c601646e88dc31b8e0f8c1bd80d9032a37542d4816704b6375a118cbab017602ac031807d00f2372431a823104f91be60f083cf06de1e7400a863900c61be403c8dd106f637543ca84710eae371237cc1e1002a018c37c8e251e56018c7b38e1a8df307841e78015065e039431c80b900ce018c02c8025032a1eac6e88dc71b960f8c06c824d0df20d5422a81b11ba605a46db87af893a05823d5c195065e1e7e01f80cb175d1df63368e0a8df3)) (q (ReplayFast.packedGroup 6 0x48760bf86348f771eec00b506584d207327a4c28d20c936f6033921c92af001c31a42af855e16ba3ddc7bb05ba255a4b2c1ab028d255e4ab859912b11eee4b28966855f02743dd8dbd0a1e142c0288d63010217b42628823066e0abc003863502fe138c1ff85a7017e09a4789c6b9006e073414682c51f751ae692284da855f13146b1816924b6030c1ff80070c6a05fc0c084a524c200c42408fd90846498c0fb81c7052e0abc1558f491e2649247318f9b01ca1ae2931c481039a0a341628148a4c31eec0288d63010200dc92fc4810292497691e82c4a4b7014426287bb1ac602042d38269000e18d40c084810286052416282a7060248f60938142a2f748f48bd895e9b7b02746de8218a4b318ec7ef40bd8bc602f2832c28f006d3df613481f2802f17cc00b4a37951a0b9451b42dba0d641947f9905b1cc641dc7be825b0a42067416d52578c8228d41728f40946b28d42cc8a329e832a2c2cc8a88939f3d044e75255a43e1d9c16e82e10f0e288c8488a209b8f371c562525395a6166456850718c7641c2927c15b031140ce733903303f63fda925c09d0f7d2a4e54984c9152148fe16e923ea47b48f430a517b8c2a1da4906802922f5492681882f11f35491621084a6a4830b8416e8a24a47b0b843b482dd241a285c0148a1aa47712fc3bb523981e603d42f050a588fe186a729d0a51fd207fc729522f85060a0450e522d8aae2232915c557108d48a626c84a295b72b6c57e8b0915e613241ab905ca44b2a1476dcedb0cd1487603282b0a41f108425150a583fa080471f4f53a41e42923d0c7a11ea5486625f84e6a4170fec1da51fda3fa43627cfcad508ca2b8a7a7c327217d3d367cf92209bfb3d3c6fe837d1e991eee00a87baa41313b42c44fbb9c663ebc0fd8fbaa40f104c2088af0a40720b42044fa78c123e9a900c47b076d472e8e5822c8bff17f42ff8a5ea3fb0fdc5f8456d8c0e11e42b6861aa3f71d0c29151f988f2139a8f8cb6d08ca46f459d51ef972647b67818b5a8dbb039c36e5165a2ca1402373c4f90dcd47ae19d83d4a3d313244c051e7866a111a8f2c6a90d31478e276859123c51c3e43b8c968a0f1c3c88482952442040c2de8507088d323e2c88c8ea3c7157485c49998b2a16444cc50b7905a1012148c0db080d06e60dc824b052131462fc8c5092fb16542c8897c991f183c85b8c8ea3c31c6c3b351dd8e960ee460351db8c0e15a430e4d339a6610ca394c7290d79475604c80b8a3a715d48c14fbd8c0e3ef2239c4730c35474626287768a0f0c8428351cf822611dc22149658b3225928e6c4ed0b15472e35b873ea3933e544078c8ea38f21dc64751c599b2081a8e1c1e70a4946f619d91809acf0fe46b392dc9e5317947944d7384d235ca8ddd0ff00ae074a8dbc3b906420f52394c7290925460e23f918286670ccc87f4621858218828c8d191094d46d605884d8a3671e2c31e51af8ede1bb429251ab8642443265dc5ed09e632ea8d4c5570ac22c828d3c4f703a5377e26280991bbd193e3278430a34b12b45c2519f940a275c23389e2a333292c2338a3ea32f12b457e50999ac605025cbcb4117322dcc5cb83570b3242628c9c3c707a93f668cb8fd92325465e5a68b6108ca2c728cad0ef0a89464e5a0846116e510ee01a802109ea10ea8c8c3f709b11cae2f1872aa31f17dc2fc8a56a317042433a81b0a30f11dc8c1c2c321a54606261811308ea11228bcc113031d3c2620785bf1e11302e2fb8465181545de2648f52a2e3151c2a1916f87fa43ba784cf09088d45b62fc8c0aa2cf487c85c87690b7a36aa8b2c5b910ed458e026809ea2bf040c22f915d8e6618528abc80f1929454e4918595116d453e2a69009a01216aa892c60908ee44928a6ca6905c22c128a5c60b09f617828a4c04d01be027a8a3c4c916e544f65c284af123d44de46084af13ed44d61408d26a2671304898c113088d44b68fa83dca11f423c5bf51278642437a889d0b70c1d36462aa8d911f15443e081879a8f67178c3d9510d89e6158c87f51058112435287cc6370a8943c62328b6ca03b407464b50eb8b22164c45a49638b22258a872c3f90b611be630586f898df17a46374b5596b6345c4bb490796aa12bc48350e38b264342870c5972275437e2c88ccd1a9d43467c591572121433e2ca867ea16712c485950cb898a44ca85fd0e31a9d42f62568b82a16712b4489509380ae0d3a848c5990bf618f2628c28124a23142847c4c916d9420625689f6a0ff15d486949638b26258a799d00b1e6541ee96e906987f216aa833c4bd09bd414e2ba847f21a534d669a8434a08704142588f45192d1c7e1ab855508ca1c7a75ec46108223af2213c5e7084d1c7e888876f0dda148a213c5890e9a1bcc884871f0cf6109c149504189d617d48fe503f8502180c32249338b22164c4994e1b89de166470d4c5f8a2e144c1a58c5ea07b15342d9501d901e0a5280bc55d16b5402e92085b2a013494c2d9500388223af43cd48a5858222927ecc46308ce2ca2685c5e71a153f5e3048fb29fa317cc1408e7d22213f3e2ca8fbf820a0a5425886c18bce1b02665c55b19953ef62b48fb3858218727d3c47922153e962318a589f43165c2d74f9d8ad616aa7cac2812441359e18d8d6690f721ec3144f918ade16aa309c5631e7215142d887a50c25) (q (ReplayFast.packedGroup 6 0x3437e420b81ca047a0c1c277048d00a601485ed05a6060c2618635222a175c261817b10c1060e0148183098a082a10ac6b9126d082e1698d630bda0f1431a418380520b4c6b185ed030612fc3b282a1041604f4273418380520b4c6b185ed042a060c31a82a1027a3f642c1421580521314105c04f05a617b431a820b013a074a105c2d30312026601a80310c4a44fc0608095a5be001a014c0950226026404a84c3005211c4224417fa44219a41408a2481330254014817f041602642ef91328417130c2f68c730a29026604e804f012a00a40e980310376082c10a84c31ac605ec89f84470892069c2e880990281085604a817f09864452105c4c3083244c20bfc095098600a488685ed0c5a060416a8447089217442ed85df0832106c20e851521fe15346b3817f009e074c0dd924709a2358c04c8141056604ac06092dd229a49048a38793163105fe22f804f03a606ec1b48d6301320acc2689255042a2b6a04cc2a70589025604a84bf0132117c2734099812a12fc04e8029221a17b410585150a2e175427a84f70eca05fc0c0809909c643741ea420b813a013c0e9803504150b8e2f48de6842b18ec16e8d41152502662ed84bf0946131c04c84e70a9a17742ed808101120b8c43280370202049c2ff821485c715342e785dd24aa1e842cb85af065e0b6e15982a7826e0aea105c095097e0274014910d1ac617b402781d3006213dc0df90ff0a9a082c16d804f03a600c421182a685b712fc3b282a10b063bc416242a7809e074c044862d0382138c2f884c70429082e027854d03a612fc04484e3098e0a9c312820b03810a9e2f88215842a273c57089d116322a3458b8aef15f617a414184ef0ea5085610a925b054e363431e42a78f1a1c5c16e8ab515a23b9454e4215a43e1eec00b87690ece0b742cb86b10e3616bc13582a7045a164c5598acf1dca2a9a105c49b07a9042e0bd8148812b3f647c084b90c4a0274014910d0bda042c02781d3248e13dc87f854d012a10ec1e3820b04d616a413e8635017e09240bf9229190e126c24082db204a085484e9095210e273c1b88ae0842b120431d821505963e1216dc4811ac60b8c16e902500fa085484e90951d1a421c7d4806107c60dc4068916a842b12046b180890c76254c8508e9121160e2416d420b990e0ee42a6804f03a606ec0df81b7248e12e43128483172e371c2e8849f090208546b1900d0b5e358c0b485a70c6a09240c08613058a0a5c10590111c9e07ec7f2420b834a01f434586dd0f2a3dd41058f828dbb0b2c36e468b9e0e37b40fd8f0c842b1204795854d010205a492482c5057604a4062824905c60b747b1895302aa1a2c3568a95158e487c3b4874b1e82085456185931f153d8e7ba82f11ec53d0680f901b06e2408a6e3c4b90c4a49125cbcc870772131c26c80bf0b4e2e5c4e78f4112d12e5e24082dd172e371c00b443b89720f52085c0291e563e0421d80810bda14542ed84f7013241141e380370bb612e40ae84a30bba13640d5810b0201411625c8625243a129a814ca890aaa29f2812d0290c7640920acc15903113e0621d809d00523e0281dcb0d244a27227c0c095098a0f5496e80c31f0140e606f90709acf359c1ea443b813a00a421d458989de164c2c4500d9d1a41140fd900c9e832c648718b169cb3396481c8377207539ee1ba8e7a9e2741cc31d90769de31734616813722820aec05f8cdc9b1b0b749294a3782b6128a4e7c615002e1da44e7912f0cd23d02309ce63206207ec7f94029813a00a42b18f3900a2074c04a8ef1006a030c2d290ef0c25255e2e891708603182c7a485e0855f490451b4029855e087c01485b3201648ca16dc2a718aa2d02153c7690d6208b42c986be844f0b7450a4209807601ba014c2af043e01446b180810bda142c287802901be16a413e84c5079e0d1c19b80bb017e030c12f82610afe18d40bf81810412138c92f82c50282136c6c6842117fd08261b380511ac602042408fd905b60b140a182a7024e0c02014c3cf22f616bc2cb84bf0a1e142c2a680511ac602042f6895702fe138c27384c707fe117c32080290b4e02ec05f8269066e3c4a014c4bf055e087c273845f09c60ffc26380070b2e0c8404080890bda082410d8267004e00c401a8347012a0314267842319c617c431e878b241a089c014517b879e0d1c8bd82c50a1e3f642408fc8a4ab495492b517b868e45ea113c78b0d6209bc113517b800e0144157917b066e02040338f4903be143c28583210bda12047ec8fc905560aa42f0840f24ca499e56382dd161949962a68d63243e1da43b7912f22aa498c32781030285498e93089c30cd229fa930c26f0405496e57782dd155149664f18669154500a65778029160945ee02882af09020cdc287850b1ac602048bd8f2b1e92073401b810b247945ee7ec821f0432030c05f826709b249647ed50719aea16ba35cc9bf041a2842157c09d055e037c13e82630d7216aa6c3d07120d91ae66b1809d00a20abc06f83cf04fa09842bf825f018602fc05d8337068e131419080810bda1534285850f0c6a05fc0c0925b09c6139c92f845f0d7200dc6c384a722f625a41708948a4bf3d240e686b9006d496e1e784c509b2129402883211ac6020492f8037039a0a34162814908be45ec4c842af8b660f3c15752458946) (ReplayFast.packedGroup 6 0xf723c7c6ed0f1d363615e82fc9acf12bc33f4d6189da1b7c2804ceb85a233aa61cc4790c3529562318d6718a9225e2468f6a8c9f00ec073816b01a2054c327806e8417068c227820a911b0fbc6c1488987d20c2c1ac48718332343a42cc42b06591df625a877c8a53079c29447f78bee1fda163c0d1058e00ec52a4841802a215240bc4c318711fee25b84a28f8b04143cd42f781a206bc8ec806e83c3078444b801510b215d47eb87fa83c3078442082dd102d07863e28d61111a005442c81e10ae2222427585f5245a09dc16888710b2e18443b786ed05ee149415e8e9890e3309c3e2cd61111a005442c81e10ae2222427585f5245a1f142ca90b883c3358444685f5245a0784750486b84ee16ca0f2c2770b59078600a885903c2363444441e190e2005442c8d61111a183443581e506760782435c01510b201a403183b283cb483400a8859064207943138d9d067621aa6c6c06900c637ba6b3c769241a36726b0c01510b215ac6b087fb8ff60b9440b4d6180d2019c0328d538c16127c2ee82ba95772aec28a45678682159a0f0c1e1112d353e25e91f89a8316449044cbb8986473a65ac591239932be26091ea920f42cc4834c8b8b22353a5f0c0cb17c1057625c815c98e712d46454c038bd23c623d4c60905821ea25f8c05d23092ece1f08bb2975b01748644b97871200f403747319aa60df48738731002600145d64b8b8092448256dc5e5219d1a062f38680959f041490249cf88e21eaa1edc081010e0f6a4dac083010e129a0cfc19f1ce239ec7474795a14642541c18e8c8ecb16942d846f989ea0ce487f468b8bba173c15a464fa2e6195229ec53d0bc1127e3058546813346645384029805202642618588887710ec121441d8832107489f422989ee073c28941e98396087204cc09905aa00a41148f390ac6073c0f482430b6210ee2d2821c886312040a3442785aa220a114c029098a0f7404c802905aa07a412182290a1e492c2d890e50d9107a6262802907ba02640148229098a0b542f681e9093e1d920f4c5c5098a0b542408fd903d108a626282d50bda08a424f863484530914123851504e613dc10e40ab848a091c139821c813302ac04c845f24310696106822882ff3e7c231846715ad02ae26280290b123f6404cc4c5013200a42f681a5084e443479c856309e60c8402b8779068e0cdc86c85ab0b663e342cb80ab17e24b7c271861303a61a2c263849b093a06ec8b886f9030a17c4081801724b646cc897920d02fe10c420889f4884f069426280990052435486c8321068e0ee47c68bf109c6131c24e864f0876109c3ca8593195d1e5616e8ad321a22b42213c42715dd193e2f99111002e1da42cb912f0b5615344e782dd030a040c3ca864f0b7e104469389b48ea71d4c2d94a93841a19a4512cd610b15255e363866890ff0ce420d84468c770d1c88641a5834a13140148589868e0f7221dc95b05ba25a20d2c1a50132499a213cb1913a22c5c5468593050617ec2778599084d0c76828863b20a908966ba85b0839b021c21d41a5839a089404c84c50052162479c86b907b23ce4886834b03a606ec01680270d16184c19b84f30bda0c7487c862512ae165c5128cbb0bc2005c162853b0902069480a8ff320b640c4766906b00fa095402f83e306f603348b545898b12026462a8769225e21fc4e48669205121fe16e8ac30aaa2a522c4c099039a089401484810b121c5e4b082dd12a51b760cc879e8b13411c76a82211fba1ae4813431d863a439496e41cd844a07342638fa1002d0736262802907b2131401483dd0e2e0f1c2b1831d077213140ae887f0dba0264795854d044a0d2c285850f006e07342c48f4909023f6c31d8fdf0d9241942d345898c2a1da43a5925505c20b7431d8a230b1228820e6c5af0d92169c1348a931e920732549c2e105ba24e238bc4c500520f6411287168dbb02642a6903a8177131444140ab815602ec13e4225813213140148225221a3ce41a581d3004e2a4a112c4c500520f6411280990ea616aa112c0990e4e0c7496f92dd010e0ee43a986dd04be1e3426280290bda15341ee8ddf06422f3c285850f0c2a1dbc8aa8769241a3cac17082dd044a3d2426c815d09023c4c01b81cd03be0aa415581430bc2040c207843124c2253a112d255058a24e45108a15144618ec7679019044a364236ec099098a00a441986dd15270f6479c910d0696074c0dd802d0ac61a2c2e28613066e13cc39385ed25be255c37c8a25058a12047f981ff1cc5289637c82c5090241d236ec0990dba18943a985ab0dba026426280290bda15342d483d907ba377c18e83210a16143c5e786150ede45543b4920d225e021c419825f0e4e1e344308f49090213640ae8037039a077c78982ab055217840a1840f020610c4931895e82bb0574907425f84be0862430ca8505ca28ba36ec0990e4e131401486dd07b11eee31a923703151c9e06187268f2b0a544d947938aae2cf23c6c0bf22c11d4e6ba8b8a8e4f02c413e47179c421b7618e92dc8bff010465a409985a600a42f685ff098a18d467580988d7306f410d409985a6062c0c780990e4d1a2e2ee81bf2375184e0188c028bff0b4c01485ed098a18d42ea8515093f3cfc0c5818f010602640788055000e10ee1878036865f2a542338aa2854f079c5ae400d823e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3da47f1848d102620f416c87f880ef188401180b3016e02a405a87c703fe1a24691808317d2016c043808100ee055c7b78f6d1d4e3cb41f583830192115412a91a31111055e31081568d1302140418fe702ae3dc2310c54d1d2631a20ebc1ff04023eb2091c8311152004410081d70fa21f342c981a50d6644240914493882e124a091c6690fd90046310854d1fae20c40088689016a1a8c453802d03e6020c09182cb1ef1048e05b80b50a36147c2d38ff880231a2400880b5114e1564433802d03e637bc0408083027206143d881230a3e326474b816b0d5b05bc75846a38d12229c01680b503e6020404280830d461ab409c8c33030a1ec2356cfe10a3e404a344c0110c42182c2a68f391a521f447d981d710611886008854d0d1231a405b80b50166008c05487c71b2e181c31046a39c9a147c71d4689816e453a281d12f1f29048e7568e9c802300440918503100d188692088508adb174c5d745038152006c2a6807508fe43442d54375810e020c2e887c30966129a091c0110a9a048c30480a9003601d423f862082471534091435f841a3ee2091c8a91062048c0ebc2dd10a1048e04180851062006c4508081005a1f440eb87cd0b2a1fb414185b304d608340d28f651d721acc8848293020605bc40d87b08023048c008854d06be229c4128e9305ba21221afc1230a9a154c450881f1d260b744224123802238d41af851f0246228a1afc0b5005a07e404280831c76383c63481578596202417087f08247348c05a802d03f202dc04285a70246055c28f87ff05ca20920abce3b0b0a3922091c0b5005a07e40438e011c8a3ad414f87fe814f05b40d8408b887a0d3a008ce3500c2021c0408077010a020c70690e51a4615b45f481231bea36fc6fc8e071c0212341f7830b077e095424682cb0e061c0405386ad0d1219cc0ab81550116004435141238a9a439469181a10a320184043808100ee02140918e831ba639441f4825506be46748d080cb1c510d7e0438e8306160fa4017801b0a9a0d7c1ad845106de0dd43ca8e7308ee0d3a091c6070a32021c017801b07de1154091850306be0d74181836f1cda0d3c77088748a07020c0438e1701d21bd487387908247146404080830e761bc48b98123137a370416580e902ad048e39d86f521ce115404280831c2203a409182e50a0526f628c873b233a0fbc0d0806100ee020c12a89bd2342033c70c456d810e0204303802f0036153487c856d1dc20d3c1eb50f9816e02cc26c49bd86160fa424689bd0e7543963038e2f8a9a3eca706c01b010a00b4041883103b238341658e2e8a0702140418e111bf2394439d850302ad438e05b80b309b5226e3bc889a9c6b006c01681d91c69434605b80b50c8e169a862d0c50525433e319833d0ae20f7428b88010b6543262ae90bf8e66487a859c4c1068e2aea6fbc591239116e664590df0e7e16e46fb50a38ab617dc84a50a191c212c4551509d8066107c786cbff1e1a128284ad1131915332e2ad8ccaa11b189c845c55d1c9d37c61e384cd09410d361a68df0a10f13dc0e78822a0ef24742578b82a08f17b4823507386fa33ca6d5c37d1b1116f639b8dab0b7a1412832c62f07b9353606a80d31a9941562f585ef1fb140961f18406a02b17e44f0c2651f2926064c0845f0c5e139c4f6478580ae1e141a7498193c204143178981204a119c47d88211699260608190150c5e117c27385ed0bd62db45b98e4f0b2a328c4c050478472075254fc5bd2441278680a89e10bd617bc5a98edb153d27862f789e0a08b0bec16242438bda01240ec81bd03aa18c46b185c50485360e1f184691b061bbc392503ba2b613fa818d1b91935275658e810511f922fe4d888bf029e2752814c0d5172d40962f59024a04f164485f502593ea17ac2f78b53020a2442811c04b0e9d407e2f685ef0e9d406e06090daa03317b448c501588be17ac808900d16e5404622f862f0bda15742738b6ca01b18bc2734b4d8bde242c4f681051699362e228844f1b15401e30582ba859f0a0c10682ce9fff180c8e14fe59cf6337c2d646d98db21af218dc31b09364b727efd239006d1d5e5ff875709413f062608347088138e671c8fb503f63f027eec05b00ba01846ff4bed83762fb27edc5f30b2a459a7d4c5ef0c4a12d431a4f9f81ca06548c54f85812a0c3c0034ccb9996119c8894f5f80aa1102755cf851ebe3aaa7c6c6310c5e06227c2c1751d553e0e0ba816b1d4d28ce54482e514653e060cb80d90ce50876133821c9de713042244eed8bce12c433f4ee188de186a75aceb51ffe146c8034eb58a3e14748464e9d9dc23a7274bceb51d2d3b9e01080749dc33bcc0b68ee69d6b3b840b68eec9d573ad40b58eaa9ebf05bc7af47c78f8e0312155c1f703e60aac0e34f7581d2047a671cce3042d39f623285f70ac239f43074ba397461a6217bc19505ed3d8e0b2831e9e83096437e4f2b88a211a278cc03900dd03ee25d8471029213840a18443057a06ac07d4f1389763c1a786c1a902bd3c1e23884e69de345cc34846a78d4e199a76ac04921fe0762767c0d903613b36652812a9d43234c0f3891a9d3313cc2b285129d230fd418a814c9d1b0de42024e7b84d207da727d1670b6a45926f6c10509623afa628c5e918a1076e02b81da9bcf07b40e94dc795820b945354d918982) (ReplayFast.packedGroup 6 0x3de032827701461f2409480f707be17ac2f7821f17ce40347ec836f17c603642058bd50e1204bc8dc8bb717c207ae5da8239178d0566080812d026631140808277025a04d48068133014609cc317863104d6087c67691bf045e063c6098d2f019605d45f0803f0422406433091df03d6154c8e290ba8203087c1ae87510202056409f8c7117ca04ec09f8c4482b304fc60941018ea205641ae802504ee087c15b86f70e76040460c8c7717ca3132080c0d90e721c2c3849189237204040ca845102411bde2f78139008e04640b48c1318e2357c6b2819521da199215bc5c30b961bdc3a08139056d1d460ac835d0146170c2e58277043e1f245dd8bdd176a0adc0ca80cb17ca2edc09e8be708a2048434186a917c61ce61f18e8c82b30d742e185cb0bd609dc0ac87388e83308c6408be518ad1cee60f8c5317ca31f239cc0a30c5e170c2e5827904ee087c15b87c9182631c45f28c45008e01d41cf83dc86bb172c11c85c30bd609dc1ae4713847233b22c3cdab1b4104960268118814709cc13b80a301a2032465b91bf1801028e09280a306de161c11c8cf119f61e54839458786de18bc2c38cfb06fa0f6431b8cf28b0f0dbc317873b07b9028e1398277043e028c67d91bf0e26307a051c125004a17bc10f85870ea2028c6628c150e7205a40ba87df1891028e317821f07b2028c3898c00814717b402b81d90376009c2f7822f0f32009410f87410fbe1c4c5fa803b00de196c3548745080e1dec61280a317fa4374241864e8e8317b42f7862f0c6217ac13b821f02d2062c39c8c0d18121dec38591df03fe30a460985a90eba0b146158c19052e1d023bdc745080e30941ef81a901ed1d462f78cb719e2301439c816902ea30ec2e4c0550231161e092823919e20f3c092823919e2014401285ef19ee0f0c037803b1876027408c43c387c22e92092c03d024a08e467d838900de196c11c840d19f504961909064820330bc5f08bf881ef17b43188279187e0f0c0408d1a804b17b42f58277194a03dc01280ef01e20404162813d052e33fc6338c93196e19b434186a919f603443a841018bda3294676402581ee17b46528c3b007600942e585c9024a040413b85eb01ee01ac0a082c5052e06a40c8858701c618bc2f787cb09c612041b7877b00de33f463e477b81ee0dbc3bd40258bda329407b8025005630fc3e583df0066007467d8c3b00761fe41ef85ed0bde0d3c6788389174a2e5a3fcc36f174d1f361bb8d848f9703540688cce8b0f161c2f68ca519fd1bde2f58db08b0f03dc13b806b08be17b465285eb24ba33b207bc5ed194a0074012802b006209e413982770f9a01d407b85a90b0e15ac1d681f30dee30fc1ef8ced0bda329407185eb058a04e409982970f6236846c48c811b6a3484669852104b603640ca86d117e11ec63d88c6708a233ca3d8c98118751bde2f68ca50b86172c2f5812506bb33b40acc2bb058903de13c87cd04ee17b46528025005617ac13985ab01ee168c062812502b21ffc1628cec82b3007403a85ab024a0d74018862f0b86172c318853f0cd61bdc80682b502721f2c0ac87f90f62320462b8daf08aa2d323d8c7b108a2113464247b18bd640445b946f7824a170c2e5813f05690d760c8851906de038c6d487b119120a5c08e86830dee1ffc29f8d8f07c60d741ad8451060636cc1d48d7c8fff172c80340f784ee09cc01885c30b9607cc07b87b1024e0aea07bc273006207cc2d585ed194a00cc07b8ce10a3e1fc467947f998ee36246268d8b130103de2d5803301ee1fc61fe814c81ef1f342f68ca501ee1fb609f8cec81ef17b46528cf304e600c40f987cd0bd6403467f8b8f01ee319c22887ec81ef04b4093813301ee328c64f8cc11a2631140b58ea08fdb15745bd47d188c62caa3e6c5ed194a2f1a3e4c5eb058a2f523bdc5ed194a1f2406a877b00dd1f2e012802b0b96172486d81ab035204023e4c03b18751f1e1f192908f87070c67c82448f6317ac1628d6e8f3300d40108d1e8f2b014480f473b8c5e17b42f7805707b20c3c1a7470399862eb4380c01306b11ace7e58faf03fe38ca351ce53206518860d4849922a107f616e82e11439057e07e815e83af38e40eb81fd1c72075c718422785c2089a0fec1fd1c59150616082b089bb03841afc04b00e9076e23e84d0816b0d3c01a81da805f007c01a834e803711f430d40118022188435185610a8200442b0801b0d46188416e84dc805b1834017802880371f44310818d057a1a8c00d8085005a074c79c80b511460d7c41246a38aae0042310c0110aba1882344c4bf1041188600d8085005a076444f86210fa21f2440f818d041a0af47dc4621908a0b7440f4541901a3b4441244dd90923b4441b43db8822118c217437588da139a0abc341111e32a2091c4c1068e0f6a05ac0110aba155c3e48f390f9500be0438081067a0f5a008c89b002202dc017814d002202dc04380810c8e2fec1eb40238ba617742a040118022008c09140b38f323b7a03bceaf1eb205bc77540238046182471740238c4202cc01180b7010e00b4041854d00ee438c05a81572162191c25384dd09b1055e3ff82e1109102d62a685190aa615648718375016e02d405984d90b4e30e47c8885c80ef021c04188930c42008c05980b7015202d43e381ff0d12021c042808300ee)) (q (ReplayFast.packedGroup 6 0x2082626c4b9249d30e625b919298670a348a54c2b812637ea614c63707b12f160299120814f032c0534a1183363dd20f9d19506cd05f60d480f102fa07ca506c49d21b928261338c1089a72824269838106f20dcc7374a099ec228241c683851cf1282683e83931cd5280e798905893f7173c2ee85d5176927ce76e8d9c840f081c50149e99ab2174460b49dd8ae60cf487f85cf2149231e1a386f921fe176c27b843f189e3c82294c5590a511fa62b78e928fcf158c2d547e58ad20b0c3fe41bd837a08723f1c277249a060a390c6071d02365c85582691af51c7623a8c8c8d6b0edc3b683b48ce70b4c7d4444585a62f121a1c11506861112294c60506ae14a2237c63707a9116e2f18dda87e313ac7ff42079dd211bc508820707e23acc4f443f1840e117c64e42078e4211bc508871d0b56153461487670e361dbc8aa85af04d6131c33987e5099e27ec4f984170be6116422d83f1040d19ce390846f14221c742d5854d18521d9c38d876f22aa16bc13584c707be13344f989fb0bee105c22c845b040f15341038a0d0a42080a103c1a104ba15343f187e70a3215ac2d089dd0d6a19cc03682068fcb1c742d787e50fd2441c909472188de284438e85ab0a9a131c320471d88de28442638597097a139c22f80168e230ee45de446f898e27cc70a846f08f227a44ee871d0ad216ac2cb8721118e1c4470290fd23562822463c5fd19411c8670a846f13d212b425889fb118e189491d82d324251c764f98e1508de27a4208847913ba117c2638a0d0c020d5c894871d0e421cdc90686ed18563e442d58a090a9a13ac1938e050c4e13fa615ca0d08f227742cb8c3318562822619c4eb0aa2148a617c55903ce4012615c56f1f220ffc8044c299ab627ca612c5651d2525c61a7805121b1259e2c8859512cd24ee19e8c6a8f7b1304220408b80aa022a3dcc6130fbd180e4978c2512760a0408187b90f7a30a436186bd22aa1bb488f8c2b0a9a15bc2b4897112e613ac0f38603218a080c7ff85270546093c06983f103420b8435d4c2b985e0b0c61590d2985f309449d82e112b930ae23e896e985324bc612910f127530963d4896e984717e460fc5e3244d3066172895a982b1a841024c0985124942353c041065a1a9c047467b8bd219ec31486df0d8e3022606c5950e6e44bc604ca9f0a0130066988c5497fb441c412473187c61cc25fcc19503610cce2ee828f051a0cca5fac2831e992fc62c88f4e97db14c473d4be9867a145a2a7c54f0bea47024dec3f713790c5e18b90ee97cb12c46ea4bcb87ba12dc96e83d6839715bc0e54bc5857a0be23bac87123b21f8233acecf0cea1dd25dfc0f102c12ed618b8368976348fc5154159899e05625d7c035043528de51b8294975b472c2804b978e6e44bc6ab850096f70a0c8e04b4d89821dda52ec34900b128de40785049467336485d4a2187ba0f644dec30f25b9229e043806704d23e1a451c63305f122862e885df0569227e16982f88627019c189489b883217cc44e844708be0c8484a4893896204146d1843490eb0cec779485d868211142ed8c6a8cef19dc08448519da200a2422c91f09622d8241ed1a516c120de881827c906320042629103237d209616982fa903f03645d8481b80a2073240bc0af03e10c4e0dd831289330dbc31b41f3893205820e3c1c703e520361f1819506f21144406800f0e0520361bc880c8a6b0e9429a8cb906d520360ca84510f951d7e1f183710ebd135e18684d69013127426d4807890603aa3ffc0b121dd1fe63fd92dc8a7b14e429e479983321e623f6c3e704ba46823f0c0d100dd1f2e5d683588f930e8c31b47c38cb61aa43a247b580de00241ad47b186e229723ccc3e522d500363858707231200323bdc06301c203123a8c197049e1bf23a0c07d04aa4682189c31319791cee38387448e272f1431c431b87ee0c6a37bc39f06bd135e1ce84d68ccb110c40b87e089a719942698e708ccb0dc41bb8e84879b3aac3da435d84f228c41728a8684f30b84122c2dd143d08e651982e105ba28820d7c0d1035d08be57788f9020a27420acc4b9146d040626283d4814709541278fb6804b028c0128bc3004a17ac13b8101058a3302080c0250b86172c080813f0266334c0ac82ba8203009466040f78f6233fa012c0a3004a17ac2f7827904ee03dc14b82c50f920404023812d00ea0464638836f02d206546b280d91d9e07ae2068698820309dc2f580f7052e0b14622821f0202304c5f086630d2a05d42f68d6503d631c46768ecf03223b320f5c175007e0654332410184ee17ac07b8297058a1c4a07bc0a3043e08e407b8bbb02022edc5f281ea820308e413b80a301ee1f245dd8be302020094318822f0f8607b4122805317bd09160808631246a0912117c19501b217bc092817b02d20f345df40f7820208bc3f680f6856f012c1ee427389c61202117c049045d08e607b80a3026a084207bc62f09ce08e407b81011ad24154038822f19d903de07b81468473040405185ed0bd609dc16282a90472050c5f68bc6847304e42f5827702020b14154821f02b21d0411c8cfe82b304e413b85eb058a0aa431785eb0bde139c7ec8071045e1ec45098158845f17b410741018146170c2e585eb04ee04045e58d1307960b120acc3a50b550406051810102b203dc108c13717a9) (q (ReplayFast.packedGroup 6 0x1f562758281207e488a381c80f1a2d11e623e84e683c3117c70a41d7813e008486e40fba1761c0c39f4069896a21ba032c3350f79005603480150586005403281e080cf0ddc7fe406386060cb2013c2830a9d006616982fe802b11e4432801908f220b400a88551b5a1da489780271d46040c3ea92051015009e6d68769225e005403482bd0faa3e543fa401988f2210423c85f703c212ec03485ef1e7e019c031885301f60af408180150faa00643fa82811dfa15345d581d68033006401381d300d20b4479f8019004e2f7c31a406588fa0192429c47100c9213e16990b480cb01940318146908f131c2484843896a31b2311c3e306b101a60348479989e0782034c62300d21f541608865002a210c23c80150c16366442d8f0b0aba423479448438c4601a43ea82c110ca00542a688430ac6216c8468f2910c5210e3ea801510ca11e642f8cf70ed244bc334880a80d3005403487f505c211e2419c2811a3d1fde2758a3680d3188c0348063058a11fc754462383c2018c032862308f6051a311cea30206188c432801500ca018c3ea814708be21543fb880a905b20b4233846510d120b642a846310a5188e6de86228a4314847e2462388f20b843118f668fe7181c30f46238aea188c23c801505c21fd223cc8330fe6211c2b5847900d2018c00c80271bde076223cc47900ce018c35947f388f201a403387f3105a3f147d785218a423f32416c019004e20cc4168b9a8fe7213c032847900ce0ac43f985970bea1464419899b173615c442181e719ee13ac8d74b9b80ca11e403382b10fe634ac427499ba456213e419884f08f215d4311c62303c111e65cd81e1058a20cc031857508f2266a5cdcb9b1ae61da21bac4bb06e935ce39b883303c211ec419806900c6266c1d885710ad60c844218d31108d2e6e419806303c23e9c427921f18aa153422f899a969335cc5cd855f169135ce2ac85531689008e2ee85d30bb2177c2a38d73004537ee2a6886a9bc30d1c2608de08d831b0414985bf1d0d11ce2b984728a0b13ac2af85049bf3130c2244c618b9e318242ec47510b937d627b81bb0a25320e6418d409be313141ee40b3808e01d203bc0770165374e48984c9121536de2c2902c80ef01dc0ba816b1d49205e6e989f68fff18bc26f47cb8f963b2c06d8ec48f970334067902e8f4b18c417f47038d6e069229ad0ab069d10ee186839f0ffd083e02481bb041e01d405780b119ba10ec29a877f1bb510ee02481bb041e01d40578cdd0e0617140ec81d31ac6356421d47038092083c03a80af19ba06ec40b87a50092083c03a80af19ba06ec95a400f8e06003c3e5482d8ae20762048c3e1080a20b404842e7a15a111a107c20f1b6e06ec6ed81bb05cd083e2b8820e95cb105c57244218c4a178420fc421083e00da6edc04903b213cc76a42e785ce3df42d847a583761e940ec4dd5861e28326dbc1bb00920cf40ec420f8092083a3efc7df0b921452282c6df0a0902160428db69ba713244f647638bde1d8a40bc81700e9370603180471fbd36fe1ff85ae9b6b43a45084db180fa092c8d04dab897a16cc1ec80df04252eb62ca826f1759368e2e985dd0a85084e1ec821307a926664cc89930b262e726c4c6691afb154c8ab4d5b85aa0b4447c82dd11cd356679c8563046e16ca6abc633104134c627585530a0934be23a88749a4717948134a218c66288268fc5f91df9346e47e84af166533f62ab856113b533de2fa85570c2133d631984e6999f00cc0108118998b15742b08adc8e53053c3949204933701a41da88329197266c4658105142d323e02b850f0eb9300e4788b7385ba428259bc283192523c657384b111e12cd619388928d9339dc58542418d92090252ec0e510511bfe12c82551fc113fe44988f8890b17742e9835108be11c423a863721de0da41fd8c4314ba071414691710a9a13fc8c784850dfe298422c91e10c291bfe22f847108ea18dc87783fb1886297414685dd0ba60da40e291710a9a13fc242918f06a218543b3871b08b21bfa27fc4750c6e0da487783fb14ba0a342ee85d3038a45c462181bf0a9a11dc2388b8517322dcc5028a71082e17a430284ff1e722e4a27fc27f0bbe1644276866f0dbe13fc1908cc500b1297659a847108ea11dc03490ef016e336459b90ef016245bc31b8c270bb2177c2f784c114ba0f6431a82d3013d2cde31b90ef016e09fc2ef835100d2440402c8a5d06423d24933845f166e17cc88887670e362dc422cc4170992116259bc45f166e2db48c78ccf16512cde601845f0bee105c6d687690ece494438d84c919e92cd623a90ef0c6e0fec621916f08ee117c67b8b27167217dc59b9101166a16ac2a68c8e99ef01a423a90ef016e336431b83fb18860da48b7847708e2117c5b58b851886177c5c187e716fe428c190805899b3043408a8036999f156c84a4cc5898210f41ea40a78326029a327c1930c9d203606c880c8e73036439c4cc3879242720d2c593034932f62ae8eda835f06540d74179896205e24fdc3e91db10d0e23a83428b8f171c4fd47b187c61ec2652c4c123cd32862598df0993f032478c4c9988f64032446c44d1119310e25a8c42834f069c8ac4b8b80c62e2a2e0c5e70b81324e2c891c68e3f17dc38f4bb387be2eca642c593238d31a62ca822a83070b440c14c4f897a) (ReplayFast.packedGroup 6 0x16ca0cfc1ed002e153487f85c709ea173c2ee860d051e3f6424085f3002207fc4348127056a067c0a1807501ba02c45e5419f820604e40cf8f2313ad07fe0f680170a9a43fc2e385db0a2e18341478fd9090200a40298049033e31543b4920d028604a40ff84d1187213620ffc60d1fb207fc25b8bd709450a3e008854d0df20d1c6f090ff04f713dc47e41ff85ce2c720f6c60b0c1a005c88683471fb2120479c854d09e60cdc8b8820f0b0617b402b801103da00dc91c923c83af16ac7998daa802f005c0498c4f002e06b62ae81ac838f0b4c8bc41c59142071a0d6c557171d024e2ae856117f9005e2a6801710d60af400885b3088a09ec04982f90c6616ac27183ff10a6133c0d68a208127182c00b82bd0a9a024c2d9827b04ea1114306801103ae0f2c062812905f21a2c15a82b10c5a18c40e281ff199e370421841ff825218346e741d7802e024c1e582bd002215342d98855227604a4158853f0c160ad4146828f05f218c4316868b088a075c66785c91b820eca0ebc54d002e0f2c15e80110b66215409482f90c6621ac2228dd7225a0502049c54d002e21ac15e81ff017e02b4094821905f244ec15888a10d1618b4319853f05660454049807503ad024e23a8092856705040a2844708ea0d7a0ffc01103fe005a13fc01103ff15342d585b30b4621520ebc54d0b56168c2d9827b03ae06444358011098207fc1ee83d523e605ec33987c121f61604288857b091214b4265838700c21f1a0ffc4c10bde182c02a8439066a3e144318bab0a7a0aca0f7c419096a1d5a0ebc0110a9a21543b280c4835b075c6d5415d815a46d2038c2d10fc5005e13f801708ea00442a6913b0b4606b4094815d1e6a0ebc6a983311f0a07b429c8070835b09fc00b913b0b46169423a80110a9a0314039833b076d05761b08a13200e177c1a1886281573a7c5c1409b86760eba049c5ef002215341d78f3506620c02038c5ef10820c0200bc07103da024c263827f2276165c2d18a130136005c2a68d5708f6139c1d783b507a6083c2d980ab0f1901c62a6827f0a8a024c26380110b56165c04d81ab200e0a3c2b6836110c601c40ae8017893e005a0aec47b0d1248042e481428137136426d847b1a75024e1a4827f17a6026c0f681ef03fe00440ae80931806108a049c1ad012505761e383628127057425b80c5012630ac1e48036835b04a40d643cb8b4644ea1a4c27f03fe2f4c89d859706920f2c00b43638b460d8c20044239b5a1ecc16e86c8835b056c0d643cb902e13246008ab683ff2f4c24f409b84fe182c008854d013601c40ff833f87960aca04dc27f0c16153404d856d05b60ed204dc09b0c4a09fc2a6854500220d8481e84230b96368c43185a5096e0cfc31a8c2b1e962f2a211d03d0136189413f85f30a9a15145e9849f22221d9c38d860b00220aec16d812702520edc42d81d5084614dc1a4845d19fe1782211c54d0022150c19f86e6813709fc2a68545002244ec2d2809b00e601c40628129200e07fe2b6836110c5026e13f854d0a8a2f4c24f913b002240f40ff856d06c2026c43180df067e2f2a0ffc60b0a9a0b6c2118d2103fe2f9a211c60b05b60ed42c183610c160aec18c81270845026e2a690fb04fe0d842a2913b0b4a00440628129200e218c2d9827d067e026c1eb449fa02e1574781434986920b742ae8aae8693157457a427f8fa236f489d85970b4613e42ef828f051a09fc26384d109b2005c25a81a908be35cc22081cd094d09fe27c828d051e09fc2ef913b0be6165c6de87d1198a127c22f80171c0e0b7462184b51ac2349c08184470692073224fc4f90bbe44ec3e8849f0f7a3836186916e89f344ec2d185971b7a1f442f7860b1c1a127c22f80171c0e189420c853d05b5127e3e880110a9a13e424f81ed09f7130427d844308820cd447e44fb8982106c27d884089f3004426084f889f723f41a4844889f313ec27c4e0d8bde18dc003831689f3176c27c88fd088536f678987d18fa236f2049c4b7094a056c04980c49c0f158461f4093896e3a542508093083d1f4689d85970fa2380653e80168fa315842ae87d09b7b331416e8dad8aba2b026ccc4ad156d24ce49982069ae73d7c2214d619362156c4dd45458b460d8c2a248c189622302394c4af0e5134ee25984e698cb12c4632445d8c16103c2ed85df093e0aec1a8811b08b934de25884ad122934ce2368c8c9a5710440828d369a3f12c448c4cd9895a104c699920498db289c523ca4705ca2a7262fc2e51529202e4058b1c8fa31f4458f4c4b8b223582513c227144e0b9454b8ceb129a15747ed89b0944f29045138a14987f2ccc2648b2894fb131c7744a27997a2672113c227144e089c1728a7c980f09ec2d74bfd8aae2d0a39ac20d19691b6e39a86db19692f7e1068c06978b0a0c6424b9b86423c2462849d589863c1a4cdc80f1a610b9e4eb8b3313aa34ea00ac01505cd021600a808488430054210441f802a107a4abc015178923f600a8cd8918f00544634333802a0cca373c0150dcd21be00a8bfc9037005440d4301802a0c02434c0151895219600a901a839b00540e64863802a3d2242fc01518bd216e00a8c3e90ab00548834853802a436a062c015018900de00a803690830054856482d89d614044ab873e901712c447e40ff81fe12923fac2d323a1)))) (q (q (ReplayFast.packedGroup 6 0xacc29b88f1053b17e430787670e361dbc3768769241a0d844e289c113860a7487e43618bf20d8229bc2b3033e17e4854860f0ede1bb429b89c513820d1c88687bd139914de0cf85f921520d86792860e8567067c2fc90a90c1e1da43dc89c9033e42a42608681160d06b60bf85f9033e178c29b8571035a0acc307876911e2140c4e289c305120d820ffc7c511d906b62b8834110ba159c0d681ff17923fdc0f38b088a6f05fc2fc819f0a6e0acc30787690f7323c458385e31e5d14de0cf84750d960d0c207856b051202f4584417f8a6e1b240bf4361a41a10446ce836124a10a76190829d221a2732364c6890d9105fe0cf85370d121ee44ea817e8f7317e430787690e6e44bc3dc45378a6e214c364c60d005114de429819f0bf214dc159860f0ece2b9c57984111da22c2427786c91391214e29b819f0bf20acc30787690bc62b9c5798b07082213b46048a848a6f14dc8de90a8903f242c2578b6a90171e6c4e541578ae2055a3f1c59109da42e2144c28105111f0630887690bc613b486f925106421f023e8c36f22d51f1e78280288f83103c65447bd89de079c1ab8526822f15c45f4410f822e043c43447b9a1763e544e54289851226ba14ec4110bf20a723d9c0d91f3d0a7627780bd06ae149c14e87d68127024c5a4479381b648c222cc5fd08b11cc60688730835b15c40d6478d897e11e23bdc57318c11d9625b8cc2816f02c405b43d389ea0f4a3abc41b19491d462ae8b7a801b017400647218aca1c82373c0d70ea119960cc881e883b107433246c98bd240fa356c123118d02de05b88648d17067c53a8fdb128d1a0630a8769225e1cdc2768b9b191518ce47984af15fd16fe20085bf217a08346cc45bf96be0834551458395ca2b8a2b6cb5d0962246a2a2c10507b514fe7d28a4c89b705240778146835b0d0428b419f833e06b42a6886b002e155c11c419f833e3b4426d8dfb0359008e2e5802287f33a5c7c186ad1eb506b60d683f9033e15345f4828f9bbe469c49d41ad87f2067c344828f03590fe62a6828f03ae0fe229cca4f1dda235a1fcc28f033e15342d990090b560fe429c81ac844b013c112453997d20cf440083d68a6f3f444e4452d8bda440a223c1d519fd0a3e223819f0d120a3a286c0ad016221ba223c19f1da2111a22ec45d149513e627c89430b22251a27cc5930b2a29d2274c96712c62c4226dc0170aba0d7224fd0eb22a5111e00b855d1b8d10c64be89790b262d92147c19f1da20a3c0cf855d0862111c22f90af0ed244bc7ca88c30962279423689fe888f15341a18e150873347c5ad4431802e235425884af086229ac6998a62851f067c21c8933051e111c2fc855d116a127c22f91351ee6040c6978978893f38544c6428f8b2616541478fd108be38545c84447802e15744a14439833e178c2a6867922121ecc22f8e15068610e42ae8f9513fd10e621c843086870cec6578c8d068510e600b855d134e3efc46a4431802e1574526428f802e157453a419f833e0a3c218419f8872067c24f84472351127e0cf8cfc888f155c2b08447033e24040f08dec888f15840cf8792887318340148430886b07bc44e419f8a9a10c41de819e84ff37d40e9419f802e09fc0cf856115aa0b8451c419f84fe005c0cf846708c605fc1708a3a833f10c42a68435221a0c8430680290662158440585f318aa067c3b485bf225e48844eb443584fe1834008843100523ce400b854d0f72184c16285ab0b4616942d9878d0ef604ac0a0427f802e15846fd827f14720b94547427f8ac2005c13f845f1c2a0cce62f8a3e84ff1534218910d0b56168c2cb8561064218340148439097a09fc19984348873005c40584391fa229544e944398bc610e4223445d8962234a223ca23040e224c46c4439888e164c21c444788ba24e221cc439088e117649588931155111e1068d0b0b7630d221cc8cb0d0110d619b92dd1b5510c600b8561144d108e09e82f8883f0d1c28b440192ee12b44c243d3866e43fa1e5c04f00a6063a1e4c4f31b2e0c348b843b59182278a1b1c34721fd0d862748ec68693107c2504343a1f60eba19fc4b306650cd647e89ce8667133c27143318bda16ac2d983311e6643640038ad8866316ac2f6910d0b46356419b80952169005e00b854d0b5638542cb845f1c010c064dc82e785ba27220ffc13d02720eda0cfcc590859005e0cf81ff002d0ace579846315cd089604f8801044907fe49d85cf0a9a0cf45f48011066607fc1db820f067d07fe49d84f50a9a2fa4768801103fe1a2c09f8def055b1fc42d541ff927613dc27a8ed1067a049c09a803703db37bc0278e9107ad073e1a3888f1f8107065e5906907ad067e2a6833103fe183400b8029051e067c1a582b306623f6462a8769241a0cdc19084810bda00442c181ed024e0ab401b81c1039e103c2b0880b085a0b9c59141ed8c1a005c01481ed051e067c15983010902050a198c2b30022005c0cf833706961834147848103da00a42a6885f024e0c040a1807501c20892180c60d1fb231543b4920d228a0c84240854d020604e4391880b086a155c59042e78f66164c4b542b38022005c0cf83370696218c306828f090200a42a682b30a1a0b9c09387df03fe1834240814885cf004443182b30a9a07fc0a342b380221534289885f0b9e049c15a41ff8b8a) (ReplayFast.packedGroup 6 0x45430a87690e6e44bc60690bb0cd2256208ac8b71c2a117c2f9860f0ed21cdc77487ad098a0b4c103889f022a322c6168597064206a42d788ed1779250e01a8e3c927f1654251493da45e4882496c1051ba522de45b80989213165c48448b78aba33ac45b491d8dc644aa45bc8b7123a24b41728940925b3f6c495c2e5134924764a98fdb137122de90f87690e6e24242cb8901116e487c3b485e509fa24744958d6705ca13e2495ccbd05ca268a48ed21f0ed217cc48e84af15b6116c2c88958923b478c55e48b7a176081c7ed88b6921329f43d04901867e1de425e8c070b5e084c1e3885491fb261425788b291db0fdc42a477b8b2e0fc220dcab710862a8a1f8c55307e1019620d806488e71dec23948d98bca40ea469d1ff19c5226e25a889a8f3303643cc48c7896234aa3eac5e90fa920c682388309183119c2db402792b2009c4ca45b58b6a307a2f0c80f1ddd130e2848c951402487c3b48fdb172e10ac4bd44a5a3ca1d12043c083010e12921a4c1cd06910246067809084f717b42f0827b088510fe78b8b3e821f176c087843e872f106425a8396838f130c0e347dfa4721f7a20ecdbf09b10e5e20e83968b6f04142db8dc50c1d136e1d583a70292136c2e448bd9e3e1f12402c805044e0d5c11c48b593da11944eb4823931e16444c646db97263ca45cc40698db642ea00ac06900291c7e72c88230e3d22be5b484b1125122ae00f809e8d6b482c35a475b8bca1d6a429c8531739223e81c809e8b6b16d425145378a6e0f52430caa308c62ab20fec1fd10c121fe19d8d9083f3030c0fc486599a216aa42fc461121121764b2886c90a72b3410689929093189488b4847984629aa420c539044d20165d882e5247e2a0229fc53f16b212bc48447e78c4a2012251c5e51e4d0e5e8c884a2872318ac7c283dc83ff07fc69e436d9e8e0a7c7f841dd8326065418f81dd06d90e3e3f3838f072e0e2c1c88e6e90470e241be90368ffb37946f547e7871e1f9c1c683851d111f9e73a839321091f8e019834e871f1f8c1c7838707123a3a1c7ce85071e427a340c6810ff915ee3f38e3e8a3b37f42bd8dbb1bfd146e28d851d0a3e418228dcfed0a363fe2405c6370a711ff682d90cd1cc51f9e7f6837d1fe11f8e8449083072a39c23e3c055069d1f0631b857e816b143c05a41ff8f8207ec0ff47c1a01e36dc81a47b9871a0e04824406780ce1ee2299c533062d1ee63dc8e468f7b320c85d47b99c820dc4721406780ce0e241be8ffa80cf019c800471f9caa0dc472b46c981a206d22bdc38906ee3d42288c5810a220dc42bd468b96f213245c44539940614e47d58e608d031a0473083791cb91a061c0909a8afb15943fe453f896212b448b45399d360dc472d41cf8bca2fc2091ce2b1c3e389a00ad0b302460d1c260887f07ba013c00a9087013e02c496e9100831713bc2cc9091089a148a08ac7370e96322c8db8d40817b246c2578b80813302f404c81150316236410381e11bda3c4c528418b8c1a04541238115097e02f404c82070d160b5404e8ee921aa062c6ea924a822b02f453780998a7e073c04c8115017a15f4313819f0be618443b487670f0e3ba426387a12122165c3f385388afb17cc0cf80bd022a14fc22d85930afa22ac49e892b18ca24fa2bec0bd022a14fc0cf86110ed2483489781cf0132183416283310ae2158c2be8681134223445678a188d0315c425e85ed08c6367419090d51ac60a8431a8781047616bc5f68fba8afb29245278a3909de166438f453f81321b240e7c1ad017a269c08a853f1802287a0d6c19f0be61f8a08acf1301331a040e780bd0c1a04542be845d035a02622bec45f068e15f463987ab91a612bc5304115817a067c30a8769225e1eaa086c1232166208c086811510d11eae4d2866914391a060e78627017a29ac84589a48afb46f485341cf839e1a0405e860d1496269452b8c6503a6234a0e7c0bd0d0215f422f90a70ae2073a2bec0bd0d02048c1a384c1033e1cac2c989a51282421c2be810322b915f62be8aba8d0302f40cf8a6b0b22463c60f458596be12c448e40bd817a16122ddcf95040d161610385838bf2067c4f044338b7610ca2bec1d100290d3634482b3813a43546518e1524960c3c045429d9ac638fa144c4ef0b323ffa123c689005107fe72f8e690b0a392a0e9c029035b24ec08b84f71bbe1f1c0e9417f9ac62f3c12341579e86278a05ec2e1056606b40bf85f9033e18443b4912f017a07fc144859302ae3bb47ca88bc851324b445787c512bd07fe78981ac817b17e43088769225e183416280bd02ae0a240ff89c4851317e430880bd02ae1da42318289053a12c445e8d1d11b90a2623d857120e9055e3b4912f1f2a270a05ec5f90c221da48978157051202f42328f9513890a268978f95138102f6144847120ea158c2be840f0bb602f41a68849210e21022bec4711f8114de74883b086c3481c2c142b3856605fc0cf85f90c221da48978361139623cc3e28ae886c317e43f142b3835a05fc0cf82b30bf218443b49217097611c41b081031a861eac224840f0642437c57a89cb15ba2bfc319846522da31442be884720cd0d862fc86110ed244bc2f1880b0f36164486f88bd0cfe0c842578c73138d0ace0cf8d2f0bf218443b4912f0206202c14487c0835b06b40bf819f2152)) (q (ReplayFast.packedGroup 6 0x42841418627105a10e486788a505962112201c73f0d8e0e4614a86e12436065c3cf41dd96e623c416881dd21420e4421c8c25108a0eee00b8eda8723428414184c303a22114749854d190a1612165cfd91d6d077616983b483731184772417f96a62ad444989f481db03b41e9862520f6001a076c62b01da05fc2878f1c82ff18b42ea8515067a05fc1e240ed8baa18b40768515047e2f3c1e240ed8c56143c1ee85d501da0e440ee40ed84ce200410f86250c56143c1ea90fb077210dc076919b059606e424542cb8baa0e420dccf6309121604265864908060b2c1f181b881db03b4107859a83bb07741dd443790023e821c8c93b1ac5099e2f682d5013a431c2d180c1072107a60f481d38ade074a0f4c1e904ee35220f4c1e904ce07920c1cad103060b7458b44338bce1b02213c4bf084e0d320c1cad103060b9453c43cb8052043e2b8810e85ff1bec21942c984961e620c1cad10306283c15e82d305fe09ac13b899704e22e7a0c1c927141e2e7c0c18ed7132d060e5688593041a2aac60d866902e60b22038c4bf05a6060c1e58070863f0abc0aa835c85db14c41348cdc859b236c0828a52856f04142a14255889a0dcc44686f50d3611aa113c437069d0876348917301d2054c0f8c48309a1077e26689368367008429e81b3000e18940108033006a43ec0e68510836708742a680210a7a00d40f884030366077c45f41b3804214f401a821d0a9a07c420186250baa173412a864d0afe195c24490fb0c92089c16585470a3e09dc0d9820d12e5095681e821c83e319ac8d881f083bf15342ea85cd03be1f042a3421d8c16008429e8625006600d415b8c6d05da15a40fa8403117e23ec5208a45148616442cc85fb0b36463410e914109120c7c16682550f7a123c51e48fb804214f401a81f50806079c5a18b471bee276a45fca1503ce2a6229ecd6300ea02c41c842b78c4a22fc59c8029120a0adc29e48bf8b9a15bc30d82ed027e1872305c62500421834513819f005214f445f819f0c15215e0cf8eda8a7b05942ea8f63196614f403a85631ae9182e90f8edb0ed2140c50a4513a286108627985650c0e45c46bd80c304d243bc74043bd8fb2367c3904229a25e3a2a02bc05713a506b62c98a9280af08a456b81ad1656015c5968a910cd21b1c3b982e514761fa467b8b30866f164c1068a25240908a616e8a90835b2a4402b8b2d0cd21b0c36f855321762cba02bc0571656260c0d68b3083a3005c7ed40578ac6274c4c7860b09e617b442b805712da144c11490ff03a20c841de8337163610845938a9119b2040c0828ca311f5015e4c7821f00ad263e51d82e5152106b60d68b2e9307181c2b4801b165109c60d282710cd125f657082dd15391dc6072877092f730644a44911840207ec80244ff85ba496c27f89d080ef01dc46d8911120a249c1ab81e71f6114f62b8853d0a2a2f3c2d7453d8b8a16ba155c0d90815008e13482ab0a7a14c4152802292f3018403f83e92341259e354879092c717cc893494b802e05524a3ce5f1cca123470945b5802e16d2251c4eb0aa6128a476c19f08b516ae6bf85aa8d5f08340d286af196922ce4cd866890df18dc8a283d490d316a435948638bd221ea411c52f19a1202e1f087488f230dc48124701a2fe1bbc22a83ef0e021e42402c03d00de40a40688f928fc711fc84c47d1800e0ee440286488f77337c5f685ae803b00743f147538ea63e423c7c6090c3d1d761b4905a84cb099414a410f8682043c87f46019dd2075c447802106962ef430090dc8a8b12c42a246718c2621a2300c9010b520bf2080ce91228a04020f6c5710bda3b4419e811712760f4c30985db0baa173c4348b8b03d9171e4c1859316ed0f262778c3480af182c88685631e720f2402b8de6867317f4848878f1c3509ee20c8c731ae60ce4431827a8b83171c8a290fe8b4713143dd4337866e0d2c431454b839a0f620ddd0d5229216ca0c6c1bb0319150e7a285088a1b47d429b44cd92fe041445c44c392ee12c445942b19c0a141438a41c58c1217ac0e282b088473be46ee81fb1ded03fe26683c701fd0fd620886010b810be623b9122856f053c54e42558bca30820e3d19715cd06be6b182b700e906466b183dc831b3df467c85ae82b712f44da8ca10189055601380988287032c4a5411590160402088c13d1945016684089e2804f067c01388b705a61d8c86180070226071c1e78058804f33ac45b90c1116e0b4c262815b022a050c05f821903220304013811109fa07544128155031a16a40d785470cd600d404a92dd0c6a040466d8da91a7e366c6c7853501b201f412a83e100c21f420d7c1d5098a43ec0038d050c69063645b84c502b613f47ce818d0cd600d496e834f07a906362a184c30a95056e2e68e3682ab22dc16982f903220bbc0b48483107631340ad8861025e04e42118cad1902334c5f38d390596055477881ae828722dc08a802709fa063428682d30222430c262860d05f2209443785a30b563e743388a270286130c1fa866b006200d489f834f185a134a1fac3f51efd130e87d875d02010fd62e6800707ea152a0a1c3c71d2a2ffc658848102f6050a013c115004e13f426185951045009e2f9860f0ed21cdc85d82071fb6009a261c5f3199a130a088c11123a921860ab8cbd10c1045670a845f19d6) (q (ReplayFast.packedGroup 6 0x52401d8d9f00de3fb432983e308ba037c40d8fe91fde01fc3734221800202b407c812b051a3e3c7f8813104a63fcc7f7807f07c208840b485c9086a03aa110c1971fe23b3c0f486931fd2130c06f8ec0812f120c04b40898002174c2ef80af1a26087c1108088812f18e47f7408991a63f82001ce3f0802327c1478ec080033fc40008fed07c610dc76080891fe6025c71f8f8f01be3fa420083b70fc2000c0f4c05b0dce07a21dbcff100023fb41f180891fe6025c71f865b0d521e72000c0011fd6025c21b8ec101be02c418690ef073a1a8a000c089012e38fc21b8ec11fe2037c7f4800108020c8404888050cb61aa43c9880b1ff23fbc18a8637128a14bc1db44379f1e025c71f8039000210043f086550cb646e435484011fe2031c0568c9b011e101478083e1086d10361da8f00812f00042008ff1018e02b406e8ec11f1e025c7f5840d02d205d40b68f011ed60ed45df843b9fde120c1f0891d0c71103606e8ec11fe2025c7f58401018e17fc2068666812f025c21d8fec812f3fc41f18f8f01ba3b040448ff30002100439c870b0e1246741b291b919363c0404b800906b2100e2288201825a3cea04bc0dd1d82025c7c740b5977e3daa04bc8070169022610080971d8202242018fec8403025c760808904023fb222ecec1040338fc7f883e3091102d606380ad1936023c4fd845c812f022420080c701ba037c71f8fe901223fac028848b1f7601bc100803b1fee3c041d3843d012e02d2245cff101123fb41f18401018e2e9218cc2f10dce0bf441a409181ba38fc7f68401018e00f4037865b0d523fc41f18401012106f64b3865a811300040588d131a2a06f40448ec101ba0a3e06f86a2811300046cf84011fe2031c1478fe901c238fc24592311ff20224748831782c63fba044c0890002344c68a8319062e0f5a245c4c30e150c5e24d90d521ed0a3e0008d151a2602c40de826b051e0e8c351428f90960c5c29d85b0837b0e84299884a80033fd40008fed051e3b047c7807900c23fc42008799091e122c71f80e11fd2092c7f081bd1f5d130e20084c2891f3fe42478fe901c2122c71f44c3a3ae327a247c07900c23fc420082510f323e3a147cff51fe20f9420080c708163e3c06e8e3f1fe21004063829101ba037c7f4825104963fe47f0809714123eea000cff5051e0002245cff107ca122620080c7174a100464f428f9fe20f94200846b0e16475c1278fe901be03841478ec088d710047f88091818e1012000cff11fea0f940008ec101ba037c7f480911c7e3e3c7f88401018e0a4602d870b0e0e475c332800300dd024620082911fe100067c780791fe23fd41f28401015e11ac332805b000238fc0708fe909123fbc048821f04423ebc6088fe08913016c71f80730c6d11ae2008ff1018e44aa200cff101620dbc2008ff3070a0de47f5877f1fd911767808437876a3fba200cff1016210dc2008ff7070e1172200c43706de208c21b80b11ff2100422ecbfb1fd510067f883e7018e0e2471f80dd1d823e3c9018400886f15ec21b8fec887304d479d443781ba3b04201cff11f1e100433386a907c6031c2044401993604ec78043b582d205b47b580f10f5d0e466538f6a851f327c71f41e98e0e1e720eec3e301aa1014385919d23ae1ed20d9cc5d18b618d202cc1b300b210e20d9c1b3143a0b740d98059145d06ce0d981e91fad06ce0d9821f03ba0e44014828f022d07a60ee81e904be0e461c88059158a0b74585439180b20e442f991e3160e0b74560439180b2499a12fc571005107a62a685690ade06cc02c81e9150a26e45618ac109d6345c2018bac83d301640d982dd13922c1c33482830d86321436f8d171729025613786270ed21dcc358912f072208b202cc05903ba0b4c0d9821f012a07a442481d501770af46764095812a009c0ee80590c4a0b4c05d8dc683d3077402c8625095614b204ac09503d2281204ac4ab03ba0164312852d012a2e4c0f4c1dd00b2071e31287f4812b12ac0ee82d300b218943bb81b3158e02542a68bc51731025625581dd05a601643128777109206cc10f8ac7173208340e385ad04be02520e3c1b3043e2b1c5cc820d110202560ea8ce480b3016404a883d03d2067c41e40958366087c04a81d503ba0b4c2558777038e1ae42df8ddf0a7a122204ac1b303ba0b4c10f84ab076a20f43bb85bf19ce2ebc10c80c301290ed602c819f03d33b6c21b41c78ae61d620d9c1dd036611140e341b38366071c0f4802714e20b9456341e9838e07741da81e903662e4c535819f0366071c0ee83b503d22e4c6518103106627fa1dac4010c4a07740d98991038e12ac498908d0a5a26320d9c1b3038e17ac0ee82d3076906ce0e384ab1e36001c13b8ee31c06388415f81b325bd071e0e39267038e1c5c235845d0916487c3b4873721762c2a245c1c70e2e11ac31382dd211626e2235c1dd04ce11745c98ac113fe077413391ed1dfe1eda22ec19f24cd10e617282e115090b2e6d381bd1a91071e2f581dd09560b2c1da8c790c4a071c21bcd991545071e0ee84ab18f2189416e81c6876b0774424840085970b2c0ee82d505ba2582165c1dd05aa254a0eed0a103ba0b9422e41dd920e0b2c21c8625095607743bb8845211a0ed2165c9070c4a12ac44181dd876a07742a680171fae21120eec1dd0ada) (ReplayFast.packedGroup 6 0x30e7c78321014a018c0618f3b035604b41d883fb09b1030e7f880d900c60dbc06180df1ed603c40d48ca70876058206fc0c301be3fc40538ec101b2365417880e99fd220047d740df9fe2018c06c836f03d5030e0ca8ff102d23b3c34891b90bfe3b040bd821d1ed502967f8806306de117c09d81311f1e38fc79d80c31fda0e6c1d08feb1fee40a432986e301d23fd406f80a51ed503a6814865b0d520f943a440df87f60e640d487131fdd029681486550ca645fc008803d1fda065402d80d91a26344468a807b01d228443368605014a199437e83e707c23fe47f78bc1062a0a6c06f8643036e00dc0298fae81bf0c1c1848754814b40a432d86a9014a0aaa061cf8f02623cec0ca813b1c7e016c7f880d900c60dbc1f1873108aa3fd406183a701be3dac03d80eb0cc246841278fe901e62e8476040f3827638fc02d8f8f02623cec0ca8ff101b2018c39884551fea030c1d380df1ed601ec1f1836f01d646841248d15012d03ae7fb83511c7e34548ce91d7193e01bc76080090d461acc397851b04c620c206fcff71c7e018c1b7839903523fbc06f91d7193e3b0435186b302f6200206fc01100021c2c4bc8249018a0ffc9188ff8818704c479d8f8f1fe204ec71f873108aa3fd41f1835101b2018c6888feb076600f4814830317b61534329865523ae45fc0618f6b02fa0e641ea40c38e62114c22b819500b6036403d80e90cda190c14584f10fda2fca059cdb50f61026e06c87010d1e2fe204bc8310d65024601c8ade80c73e3c031813b1c7e02447f58ff1012e3fac7f890290cb61aa406890251fda18dc18b40639fe6018c7ec80911fd6000404d8ff1016613442418e3f2052194c37186391fde0fdc4b284d881373fd43068ff301223fac00082550c8e3fb41b4836b0c3e0084060860900ea21b2048c00100aa026c7f680c31fe6037c7fa844d0121037e06180631fe63f6404d8fed1fe20de402b84030f1e2172061c0631f1e04c479d813b1c7e0344240809b1fda3fc42bd83e30e6211547fa80c30f8e0c3c0ed8fef090624744fd40c3890202a62b78f9107fe15f4804409180ae0e04048409b80aa018c6898d150e9e026c2e4914509e648e43038fd91e7901ce07a80f3061a344c68a80728137018c02a874f098a099c7d7830d0002344c68a8c8f06be1a8c41b80c304c607ca031c0630152026c0a340dd889e20447fa409b8136000405940b580020e141c98feb1c7e015403a40a980c63fcc7f880a9072604b471f40a980c6026c0548fed01ba044c31b80b481bb209c63990f4816b3fbc7fa8c4316663b0c44b40a980c63fcc7f883790136015c22684511fea3cec0d5839709a1026e0318ff31fe2026c19d8feb016a3fb41d88403015102d61d28e3f2052196c354880b1fde3a442978ff907ce1d22054c06306763fac04d836f1fe63fc421280b51fda0e9471f90290152196205ac33b1fd60dbc0318ff31fe210946c140a98d3611a204dc0630136018c19d8c73098243ec1ea406388ea3fc421e8feb012e109409d8e3f007a40a432a868500c60cb47f683050c6e3fba04bc389027638fa048c0751c7d000e0018654811b0f8c044c0cf011901ce295836880071a14031400180e63b0406e8e3f01be3fa40018ff51f1e3fc420080891fc2000411a8fba8113016c03e82c880030004057808880e7000c7fa8f8f03323fc41f28401018e10143868695036202447808f8f00e602b40b4816d016902467f880031fea3e3c1f28401018e00fc0ba808da16e023a044c1c9042d01ce00180010bbe1fec0398169000202b40af40739f1e000c7fa8199018e06c40018ff51fe2100425240038802031c7c7819700063fac0398e3f100a196434a81b101d602347608f8f012e3dac0b58f01000203cc0018feb00e602442008e3f100a194c37180891fe2120c31c8fef062a04942428c72812f000c7f5840100e638fc40286530dc602240008ff1015a03f40b08ca7012d02360018feb080201cc71f88050ca61b8c0448f8f00023fc4056816d04a63dac7f780fd02c2120c31c40738112000c7c78001015a0374760807302da05d47b58f0101fa05840238119027631ca039c0e10112100403981be8113432c001cf8f08023fc406380031c7e038406e804b1fd23b040548ff31b3e0ea47f6806107c603e4110813b1e02061401f8089011a0c6432e42219f1e000c71f804b01ba3b040548ff301f20ea40708401037f3fa47c782fd11d103e60b4816d02ea3dac780843d1b9502a60018e3f01ba3b040008f8f015a02a40b4816d02be3daa054c0031c7e3e3c0cb8ff11d9e1a6435480f901520c340a4c7391fd903e67f88f8f032e3b3c34891b9000638fc06e8ec1018e023a054c0dd1d8200042e985df0152344c68a803f1f5e3c040798b8a80073e3c7f880b1015a01ac07c8f3b032a05247f981bf1fda0c34877839d0006196432d86950d52343c1108fef04a60f3c760425382ea1032110cff107c211aa0dfc4510e6105267c780f91e760654035805b00023fc40638d9f1fda0f8c22e80df00a23fa40df91d71b623f840e4814900fe01ec7f78f6b01fa206a0dfc06b00023eec00181bf197d05260358f8f1b3e3fb422e80df1fd23fc41f180f91e76065402d82f10dce1a3c36440f980d6016c7c7800108023fc406380ad01f204ac14682211e02))))) (q (q (q (ReplayFast.packedGroup 6 0x3b0201fcfaf00c63b0401f83d102a500fe0318ec1079e3fac000806b013e05a401f8f8e80d7013c7d7403f80063c047f9803f1ed6039c0c986751fe100fe01f8ff5093a06a4035816922a101ae7f88ff300c63b041e78feb00063c04215804300d63cec3d98f8e80d700fc7fa849d034d00fe7f88ff300d63e3c0cc80d903621a64354803f0e8901ae0318ec11fe23fcc1f280031e0205a41e78feb070a01ac202870b2312082c5eb8f3a80d73fc406c8f8e80c7000c780805580263e3a026c0031e02004e0ba8012808f0fec18a92dc807f0de424c8fec80273fc406780031e0200fc0238ff3009a3fac1c2842b0bfe1a9c33080130ced01367f880cf00063c0401f8055009a126400080f900063c0401f8062809b011c7f98ff100063c0401f8fed06f20232023c0471fe2033c0018f01007e01347f683a30c6e01567f783e12406023a026cff100063c0401f83e3009a3fac1b88088809b011c00083a906bd011e0018f01007e38fc0318ff11c7e2ea47f580cf0af60e5424c830d1fee2ecc9018cc68083035c3554039889a115421c8ff28023000401c86f700720c347f880031e0238fc01d80d5002243bc1ef80411fee0e545d340419fe200e418680110c6e3fbc8a28e3f01aa435c38491b900823b040288fd28083000c7808c9b1f1d00467f88e3f01aa000c780803b00020dbc1ce839b00de3fdc32c865b00221a54354804108160f7c1f3876d018a16947fc404189ca00f60018f01035606a479d8f8f1ed605ac5fc40399c2a3fac7f880391c7e00240398fee80730e8c31b8bbc801340a4946880a800b0fec4044003800a010402680031e7603bc7f88c9d025a38fc02a803880073fc40238e3f007a000c7f680091fd6344c68a80df07ce2f047fc4047807a00140268009006600c40018fed09ca011c1d289451bb63eba023c0031fda001402684e507f626aa01ec11b0082001401e8e3f008e3c4c08c403d809a01ac0a34039824a3b02006c03d0fc1000e0048feb009a3fcc020800506e6003421284bb088203d40018f3b08a23cac39286ef22fe1c044448a111fea0e447f74003801a002402684251fd63fcc1b98f8f025a38fc01e80d1000601ba006c04100723b0404d800d1e75026e0208005097a01347f980091fd60dcc22880571fe20f540598f6b01e2329c5e94039800a4414004cff100123fb40268ff307c60de4053870b0e0e475c01c8fef079e3b0464f8e3f025a3cec7c78451032a026a053c0091fda01347f987391f1d00e60268ff306f201048ce91d71112100c71f8c9f1f1e03a47604009809a3fcc18680091c7e0e7c0968f3b01ba3fc405a805680133fc40048ec1007201560268ff30726327c32d86a90cb21a540648041080a0f941f08ff51fde329c0538f6a801301347f980410002458c1e78ff11fde0f8402a8e3f01aa0e4c090870b0e12475c1b2806f1f5e0024400823507821a8c26b81fe80ab0154000839f00e900e6186804d1fe6000407180ef01e23cec7b5805d00f6066c01c8ec11fe2025c06e811f0d061aa4090835f1c7d04867f8804d1fe603541c98090812f0f3c7f783e11a2a0dbc1cf839d1c7e3fdc06a80910e0e1bf412480971ca500e60788f6b061a04841cf839d1c7e3fdc7f8803902da3e3a090c0ef1e7603c47b5819b01c601347f980dd023e462434980a6809b00140a4804d024212f4614404d800a12f40a4804d08da10f4237404d800a12f40a4804d07aa01ce23d8636809b055c020804d02920c341cd85c9228a01cc29a4157800a000402084bd22c6054e6898d150f0105260008005008204ec71f8d151fda04847f8857b07c6035406f8feb03ba101428c870b23ae03ac64f8ec11f5e458c25e850f047a1ddc2bb412188f60012020c0411d8200140c08d131a2a42d207cc6f71c7d02461e78316808300140b480411fd603e471f8f8f1fe2024425f84e71a96367c2bd403980720e5403140f99f1e3fc400280411fd603e409d8ff302d2139407e8fed06f20f8c100819517f2114404d868e81fb0e7c4134041808203e60658f8e814f029c7c740419f1e01040b4808f0cc61a540cb81b081e7055c50240a595ee154c57a4063993e032415c400d81de0492002c00d1fd602947f98ff100c60dbc7c78005073e04b47f68f3b08a20f8c0ca809b0e0e1ce204dc6ef22fe0d64009811e800b3fc47c780d901363fd40068feb014a3fcc031836f1c7e00140748ec1193e02440a3865b03561aa41da831681d30f3c7f7807f07c23ebc40081e91fd1001671f8ff11f1e0294031836f02d202447608005028d024606c8090800b05a471f809b1fea02947f98ff100c60dbc0bd8f6b03263b3c34986910d32475c8b986a90fc200140a9848321ea052204dcff100c603a40b4809b1e7604b471f8f8f06de1294438409b81d205a47f880a51fe6018c1b781a3089e026c71f80f322fe047c7c780050ee9026e07481691fe200347f5806306de0e7c7f6809b1f1d03a60748f8e81e70dbc06a83e5225503a67f880a5001a3fac03180e91e760dbc0a3839f1fda1c0439d40e99fe2018c1b7812d1c7e1d14061c19901b21c2c386829123ae1a5464f86c91d8209b4074400d814a3fcc7f8806306de030c7fa83e51f1e003479d812d1c7e037e814865b0d521d22006c19901b20f9422784050e1600348c482e90241) (ReplayFast.packedGroup 6 0x47f41fb850f067e16cc039808990aa0b5a027c085097a08f402740859dd212f42f687e70c6a47f4076804f9002013c2d94081953a2d2c4ba89df09de06b2039c23701da220a037c5ed18620b5c3f3404f8a1e158c1ee804f111d01ae2b487ba80c711f470a405587b240e4109404d896216da023c19f21bd01160f38000807b13cc87f8bfb0e4100e6304911a8023132457f400d820a2462004c00916b600344528010801300e40068009002100e658e855f00b23ca45af4005801a00440028977057e3b8a009cfe51f6900465258039054e00144bb801305a2003400882c30002167466f823e80770f4c2104039800a25dc00680130ad221aa009cae705c2292a008ca4b054e2f24008800c8017158c4354005800a2b9c02c800b16b616540098b610b6a009a009c00b000a2b9c10f89e30026292c749856915462d74334880f16a9004e0058b5b00262c742af89e31bee2d7a009c9e300162d6c2ca800515ce01642ba8e9318de292a005c00d000a2b9c10f800b000a2b9c00687e9149615bc1538fe500230b0c000400b8fd2181c79c800b0a2500365b0800d002e487c3b4912f24b100365b08a4b0b06278a005d10b0ae63ce488684f3068a0e6c13f8546801315d47498ae7000b0b745514003873a4512000cf8f009a3b04008800100b60a72000c0011fe203640028fef07d6066403f8167009a3b040048feb002200047f880d9000a3fbc1f5819900263cec01c80031c1a3fe412882571fd23f8411881690499000e7f88fed000615ec1bc800a800700147f7830b23ae46747f880d900063c04311800d041238fa01ccff101b200147f7870b21ad004e0018f0101ca00047f880d9000a3fbc1f5819908121c2c38691890d2a047416f81b4801300440268ec11fe200147f78009053900460008ff101b200147f783eb00063c041b780111fda004c7f58043060a00242028e3f0e160e8c37488591fe5004e0088fed009a3b040008ff1033200147f7807f073e38fc02d809680230dbc0268ec100023fc406c80051fde0c2c01c8feb00263fcc2268623233a004201cc0051fde0c2c0008ff101b20fac00484051c7e1c2c006919d0c45004e1b7804d1d823fc406c83a9074e03ac008c70b0121003601c8000801704d47f94001800a3fbc00083e11fe100060088ff5002600347fc81971fea00147f7807f00063c04000800b1c7e00ec06887e1008e196437f8695007a0212005c00d1ff200447fa80030002015400580450dfe02140d58144801700447f98ff500063c0402e800b00c23cec7f680fd1fd610ac03540459fea00347fc83ff032e00147f7807f00063c0400092110c9601347608081008a018c0b4816b013e3dac10f81a9018a098c1118fe880c7065c0028fef00fe1bf43478ecf1fe10036006804d1d81011e02d8046801b00447fa800d0027004c7f8400d84ba065c0028fef00fe000c780800d1c7e016c01d80d1008f45f43f0400d801a3fac12e8ff501fa3fb40308ff1000a3fbc03f80d91f021aa4048400d84ba065c0088ff3000a3fbc03f80031e0210ac0068e3f008e01740058f3b10523b04031806b800a3fbc18280031e02010c19686e50dd61b8c14c83bf0212120c0b4816b1d863daa023c0051fde01fc0088ff3032e09740068e3f00063c0402380631d82032c818924280c70dbc6b1404780223fcc023805581b23fc2023c0051fde01fc0cb825d060a000c780842b00864684374832c801b016c1c680d122fa0032009cff306de0e141bc8feb104e3fb2008cff50022004c023804d0af6358c76040479fea3fc40088fed00063c040238e3f00760344037865b0d5200147f783e9080d011e023801300020d7a023c0051fde00447f683e90616015402387091fe203640b1404786ca00147f781f1077d004e0238013008e01560028bbc808f0dbc0028fef00223fb418583e900c2000c780800107520e9c7f88e3f1fee036401d806f01d6194c34386ef22fe0d6c28d81970e823f8404281a903563dac79d80e702d6054417b82d90239004e7f580111fda3fc406c8013075a38fc01fc1bd2051004e7f580051fde3fc406c8fed1fee004c7b581a90f221c2c384919d06ca1d7c31c851b090647da009cff101b2000c780879102d6064c06c8a670e1900460028fef1b3e3fac7f880d900220dbc1d18e3f078640a2008c3fb21de000c6cf800507ae1d5c008848107aa12dc87a87e2800b000c7808f8f000a004c76040059f1e00147fa81991fe2001403581691fe23e3c0028ff507ca01547f680d9007e018c31b84050746030c71f400580aa3fb47c7803f00063c0431b800506de0e8c7b58e3f0c9e120c023406b9f1e036403981b0800b06a400240559f1e3fc402a8feb00d63dac03d81930112023400082490dfe093c7f482331156085a046cf8f00d63dac0c9807b1fe201547f588790112097437f88811ff102261b883e300c20282035c08900d606a4404406b9fe201547f5837107c63e3c06c8ff500e606640d8840502d21c2c061919d00d638fa044cff100aa3fac1b883e31f1e03640018f0107ee0f1c7fa8073033206c4202816902d61c1c7b587011d863cea039c0551fd600fc34991d7205238fc03987c91fd901ce02a8feb0d26475c8148e3f233a3fd4035c0390f61018e02a8feb06de0dc431b8fec80ab000c78083cf00aa)) (q (ReplayFast.packedGroup 6 0x72075c4eb127d03a62758f950aa62fda073c4b101c7041406fc295146e0bfc36240dd8b2223b206bc9dd114a00ea05cc4c5031202e46b1810b19621f8a020c197008103461888226819f17dc66540cd8bf6062a043c087069103260118018818b00640118a3e80332a5c4ec80c50192033452082dd15ba0b4c15f801903aa33bc8e8401984ee0062066c2e115ba032406280cb8586227a064c0c50196032452040cb8f522cea064c0c905c22b72064c0c505060324891845f05f223fc58f88c700ad03261728a40818b2d141dd8c6c80e3027403840c385ba01ba05acceb03f902ce53881e7030502a62338008813f016446080088113029c005ca0500d20c04044809f004e002c4ff409f80d23b5c1804089814e2814034830104ee027c2d985710111027e0538a0500d2027c0768089811227fa04fc9d71402029c502806906020b443b18009233e027c4ff8883096e27dc20989ed06ae205c382409f813e2802053c30100d20b4405389d701522804435856f13fe027c89c85cd169902a63f28300814f01a418082771c0500ee2b4803b1e71027e004832700b20ac44f6409785ca01ba047c595094501a60348a0100de025c0478a050ad2181c30e82bf05cd025e495806e80d314640478a05040e24c404b89d70ab201a42b7806f041a027c37c85ab13da0d5c81081cb0435027e10384ef1262164c02c80090bce166461a4069840e27fc034806e812f081c0478a05012e27fc2a98f2913d2016204bc7db03d901a6498820d0aa61664034408f811e183404f809713fe028612f87590051025e04b8088813f24c4306809f012e28043ed8099002e116c02c83cb208227fa04fc593040d025e04b89ff013717cc8f18206812f025c886408f833e24c4103806f041a023c2f98059226e026c4ff889b0c2207bc8ee8768813724c40478059226e10640cf82070b26025c00a8fc103de117c1dc86150ed21d2c7c5910d1401025e498860d040e067c2c9833d068e01648cf872a811f00f41034089940241042c88206810313b42c98283041a19a460d870f0d86010c0c386f318d206942c5858d019a05bc12e83ed033a46b2039cc7322be210a037c067011201cc563806f158202042b38008810302240398ac700de2b048868321084a016404b406f80de28744dc855d202901ce044808f00de01cc0408ac08113023c561806f13720224033918303f9023e03789b900ce15d42b5808915850236082800880df019c0378039158d01be4dc801700de2b047ed8091011e254a037c06f011a0164004910d0642025e52a8aac80df005c0468059012e254c037845a812f005c56185f50c22023e3b489b9011a0164004808f04522382047d20d225e328c43c81030642370a046c9b900ce0234563808f0e66024600b921e811f019c081847510ea019a046c609182d01be2c98ac480cf01bc5638067065e2a540468ac30aaa17d430787670e361dbc37691550ed2483402c8009102a206455683db06ae06e487e87d706460ca407281a3011e039440a88190ee219f432189b9050a3ada047c35703ce14a410282030a4e09441f9806d09e245a2046c06700de2b1c1978009011a4434014832111c22f944dc406f811a15bc0378ac3114a01ca037ca950ab21464046856f00ce002454a8fd7155a21942308357212e417c09f8e7f1fca244416089b9143a3d4c7ca40679372019c5638a950ac2023c0378ac30bea183c3b4912f01220a540818015011902460338029011901be31d808c80cf02342b786f9114a01bc033408f811a023c56388a5011e2b1c046807700cd023e0488a94811b2a540468ac7011e02462328aac811f2b040468ac7152a156c30a8769011e15244dc408f952a2b040468ac70ab626e404788e1020a040c55680910642106c2578c0b0b222b12048ca9515820234563855b155a17dc30787690e6e322c562408fa2ba040c6518fdb12a5023656080811f7a2a545608ac3011a4494040408d8aa2002402c81cf158902265638557202a2872033c08915822b0c03389b881132b0c50e856f08e62a542e08aad06ae3f9461740819372055456380810a9a154c2af8ac3152a181c8524081943a37dc56240778aca01ce323910d0e420e6c186806f884242aa033d22f0a9e2b1c50e81fd00ce0b0c77140679372254c3818f9480ab0c9c282404f820a10ca01ec59311d9008e70a8ee90ef212f42f680230ade353c7c880a90b660f4c80583ff0c2e43bc2d38d971d321f6401e82a500e6184c7c283128047091c77484bd0bda013c79c80230fce18d42ea80ed0a2a26f402a40239dd2013c79c84bd00ee015418d806f20720fdc04f802125ba0cfc0ad811722c642cc70a834b03ae15348fa862d1096117c26385ed05ae180413a8901057a04dc01185970c82060c040871f00ce14740fd829f0ffa021616689ac80ef013c79c806f0c5a045c70a8ee91096117c26384bd0bda43cc11d8d63066216bc2a6859707fe169c134807706420d1c32081831ab605fc27f8ad306722a7203bc5150bba173c16d82c5108101be0278f391dd21de425e83d923fa0fdc19f806f10b609042d7406f809e045c86a8e151dd247f479c84bd07b20fdc804854d067e0c3c506884b098e1de404485af20e2165c453806f05fa363409e87a100ed013e7748779097a021402783d921aa) (q (ReplayFast.packedGroup 6 0x1dc80441bd8ade16ca05ac023114a02d205bc0b7201106e60778088834f079c4d6416d99d60264157412582da069c0c180910ed244bc09289f0834f05b43d48b6e82db296c03682e115ed01b65b7806313e2060c0368b75004e02443b4912f024b19a4558406d80462dba035c2810012231c48d404580120114577802315d206e44e1404580462ba40d38aeb0aa61ea423e8a2903ce01140358ad50aea16cc8fc868920ce1ad47f2801302722004475862107f101ae0118ae9034e06f43d48aeb1452079c4e18553043e13ac41c81250a0601b4350874304063ffc12882eb0b3e05b2022c1a70f522bac514847d008a01ac86941bd80462ba44af89c3037a2bbc0d38aeb1a2e1cfc3638f950f5228a20decae912be16540d3904115d5069e0d389c315de00240118ae9037332f453f41a78012069623e864682df154c7944041832e093c020869502dd06762e284dd0a2d05860b084d28337024460e8768819f253406789588287189c179822d032e050a0c9c5ed0fbd00ee01d8aec81eb00ec07a418b80761b9a0bfc03b0fd9059e01d816682fb00ec655417b807645aa0bcc03b0c8505ce01d863e82df00ec26a416d80761aea0b5d04d0a1e3f1a0b1c0230aed058609e853882b7476c2f5856f0c3a21ac41d85d10b9e382c30984b71e1a0f1c804415788ee01520a9c5950cf505463e281051d79052614a86271af9051e3b98cf6828b05cc115412583ce15642818c1481af41e428f905c810300ec040407f8aa6325203ec2770596309a03dc2dd15c100ee01d807b00fa1da43a586cf01ae303c03f40d78fba36e440e407d80fa008c3b486cf1b72022203fc2071b7220aa03dc19f243d01e616b8762807700ec03c882b05ba213203cc03b00f21f3c16e87d280f301e403d8db900fe2074607874d221201bc3d48f950fdd01fe03c8db900fb008c037407980f601fc03e86d30de6303c2c786d1024a01e406b881c824b1f74090c023011100ee01d806300f71fac41780799c3a36e201dc03b00f601fc44c887d00aa21cc20b80a708ee016424b872d0dae36e4037403b9132071c03d807f00f201f4053806f11221e9c6dc86d30daa1bcc346858f181e05e4368888b000a197c612803a823f0f2c02c411d86a635b208cc94b1fb6022205ec0bd0111044e1638c88821740ac1788f9682133114623863480ab0b0c02a40fd8bc23e5207ac05f1e8102363919145071d015608590d30ade015404681132246042453540558c3e174408f808d0232434c2ba811300aa15343f991231dc603d468b894101fa25ba07ac73d0e7e1bec363879b147e03d452b8e05001103f614081e701fa0004862811d0f71047e869811f0aea15bc09280190fe60482092c11309d60c8402a90d30a9a28da090d1450d01047e5e782fc823b0da41b5803503f1044e869856f02250466255844100b1044e04687f3224629b4046810b00aa434c2a687f302261e6c36186df21762e52089c08d0fe62e3a085c0a7011b228c23c405580aa1fcc085808d13ce044c869854d0aea15bc4ed8a07064e032c46284b121fa1c5436f8eef1dc624d2046c10b00aa1fcc0658063011a246a089c05502061fcc089811916a1044e3f9805513e20414065890e8217187c081811280ab187c08185d10f12015408541098fe6448c0f3800119be0bf202ac063014e041402a80cb121503f60f3800117923f2202ac0a7020a015420890d30ade032c3ea891880ab040c3f990d3224615d42b780fd134226a44ce89a70232267c084841108c20c9c258842d00aa1c5207ec1030c3e17443c480fc8233187c089c5d10f1103f607e810b9c2a002207ed0d30ade15d430f85f10b9a1fcc89181050bd21fd446b88d101fa233c20884eb00aa19bc14188ca8213187c2e691230fea22ea07ec9a7020a2352066c02303a9011e0f08047019a47b43068fd908be0cf4768893b0ae20ebc27a82ac819b2184023c0fd008e117c06640fd808e040c0cf90bf1169033636585d7191a0cec03284c1195e1d8c1a1887f25ba15ac29b8bb91c41011e22f8047033e03f4697843f019a348c1908ef281fb03f4023845f033e21d47798015087e0c8469180cc81fb117c1a38df881f3189c727404783c2011c02c845f033e03e440f85f708ca022468d887502063bf4141806e81f30164255845f033e1894696889d18e6040c19080f9087e022441990a70b72033413d85f104c903e66468058808f016422f804702262272066d0f10031011e02391bd00b102f6902806e808f02f402c84ab08be10fc08984490be60c840238059068e47c205ec0cd08be207c2328d1b033e1e8483b80590b3202f2066c05908be067c07c9077103e17cc2328611187e1dbc3b386ed0f0e033405ec3430ad602f207cc0f900b212ac0cf8267013a04248f883dd12c62dc207cc19f1bb203e407e806f00b21b3c0848b6b16e2121c1678088821311948de8c3e81fb0164255845f103e119461f833b01570d0c43f856b0a19025e0cf80ab00b223f430a8769225e025c40b81d1211e364c00a4097812e1eaa055c19f01f21cac2c980aa81f347a44c240f581f20c8407a40f993d228fc26085ef08ee112422085d10bae177c323861f176a04e426940f588ee191c53688b300dd03c6314875b0d8e2a7a077c66900dd03b6103819f217500ae018802b09f6) (ReplayFast.packedGroup 6 0x142d7805d00f2284c680845519e5017600285af0b660174298807880bb00142d985eb0bda15dc02e800f0b5e01e40e18a1319fe0e9c5e38cfb1a0233a46728cf319e235340d183e51b6246743d8400f800a16bc2d9862f0bd617bc22f84df013a3f641b7856b0166340467480790346113c0e18a13014633ec1f280db001e33ca059c45f013a17bc31784df0bd600142d98fd90ad603cc2f691ef0a9a16bc4a187f10762362c190812513021fda04ec005016602746a680db17a102ce317845f09be00142d785b30bda17ac2f78c7d1b4a02cc6298981089a3f646c2856b07fa05344a18cfa816704bc6b2409d8c5e117c26f80050b6602745f580b3177602ec3868695017a031c0628bb6818f17ac2f78981085611345ec8fd9073a2f72062c005025e1e9204ec0c5000a16cc1c98019018e02ec385870d23ae1a548148c9f041202740678c37025e318a067c1990d9102762f685ef1aba33b460984db013a0752063c0050b660e4c00c856b0c5e117c26f80c71ad600146aa82bd188203260fd8d24818f17ac2f78354818b00140628d5505e2335a062c2ef0c5e117c26f80050b66153418080bb0e161c348eb8695017a0e4c00c856b072617bc00480590bda17ac8148209052a037c3638b93028e2e3a05ec5ef00120c045dd8bd5025e2f0c5db8199020a3b3a05dc3e5081102ce2f787ff001101fe231898080f301e45e381fb19c101e60028ce8804b41cc67d4005800a009403c85ed03aa2f1c002807f00cf18dc3178067185101fe2f6807f004a0754679407f800a00642f6837d004a075467d407981c201fa033c79507a900ee89780bc800b001403c82bd004a019a002c005007603142b581f680af28cc101403b8bda00940ea8ced018e001403c80c90c5e17b44108057074200940ea85a906de04dc7ee8cfb178e338465b8d0901aa00ea02bc5ed004a07542f585ef0176015c8f78ce1004e02ca064c02500ce17b4002802503aa0eb41d28133027203da063c56b0009031613a8079800a0314130836f0bda00942d481d500f209f491980c701c232dc6768bc719f6301468482a900b6327c63391d7032a05fa062c0050a9a18bc2f685c30b9617ac2f7802503aa01e416d882100b233fc02386da800b00141b7862f0c62032414b80171ade031409f813d026e2fbc66d81130365032664c85ef0be617b40aa91ed22221da489780891f2a29aa002c62f0192208406780eb0bda17ac01281d50c5e17bc044800517262e64082904318760c848a483dc81d717ac48f40cf8bda17ac01281d50c5e208413a821919ca214c10a8067057a033c61d8f8d1962319c5cc805d12f6020456340cf820617bc02c85eb0bda266443140c9993217ac93340c5808e067c6d9408f8bda17ac18f407f8c5e06ba03cc5eb058a019e2f681d519d900ee12d81970075015e2f684468033015c031805706660b0400c8b3d23b6015a00cc06700f201fc0b7801880cf015c033808f018a015c02a80c90e863b8c15f8619148a1dec0f240c9840e44bc0ce40c580f2015c03580190aa6015c03580191e521afa047c05700d601e400c80c5011e0b744a640c580fe0064062892f00f2023a062c0c500ae055c02b806b00ae015403c801903aa154c075896b0c06032430c8cef1df604143fa88b08193015c1618fca818b01e44ae807f011e006203fc06b00ad01e603c807f133a015c3d489d680ff0b944d880798c4e015c03c806b01d2006203cc05700f228543d48a9480f3015c03580190506189c43b807e80cf01ac00c405780f2019c06280c9019e067c2f184fd02aa02443b48c0d0cfe164402b890304523c4c59140cf840e037406440c580f2031400c815501221da439b80ed00f203148468018818b008c033c07902b2033c00c806700f2067c06285f90c221da4897802900b2275c887801480cf01e403380cf0bc606e404887690cfe2cfc2c9896e837301e40cf80c50bf2307c3088769225e06e42c985ba83733e54497406782da019c044419d8cd22a6a067c0790bc60554048876b019e19e42c88b3e819f033c03c415b9e260112067d08d13ad015e00c89d50566015c4b580cf05ba11144ae406780f202443b4912f0cd2019a0acc09100f71da489781b8809f12c40274079948e25f403c8ed712e901e654e815b13be01e459c80190b2a2aac25684af164a2d044ea890480f3277c03d8975033a00642ca8079153a2aac0ac80590ce625f20acc19d18da01e44be82d310ce430c0ac8ca110aa45d20cec02900f3056c482807b12ea189400c819d1f9e01e4592419d920a01ec4ba80190b2a3f3c5928419096a141c3a68a9d168224042cb8735169501ee54e819d04ee01ea0cec15b153a277c1418b4b003216cc2a68c9282b7008c5a0409f8112027c48c407782aa01da06bc1d51f9502de233804c816b067c49984f9093e22f4218407780b2211a036c8e50b2622b2035c8a500d615bc0368607016d01b6036856f00d602d430d83bd0ea501b6161806b0046056c268406b837e01540ce87e90ade32c48c380b523060b0c30e85cf1c16184c87f85cd07a61fd42e481bd04ea20c40ad807706d23f9422f802300020f346e980d700da231403588d6833b06fc2b79187016a460c161861d0b9e382c30990ff0b9a1fd42e481bd033a05020dfc56f1fae06f405a87270ade)))) (q (q (ReplayFast.packedGroup 6 0x43c4288b8d13162d6402c81830b2608342cc85e70791010655f804105ca29a2020c04100ce3b5c4c54067971a2afc44289fd00b713b40408bc504e2485419b4041957e0b74582400f80b6008c007806717121ea404e804080cf016c020800f00ce27f43d482e11345028e00280a280cf029c0338e1500b5019e007891700ce016c22f847108f62d6400c81050e31029e020805b0f5211f432380a700b61ea403380e91b12286a020c067001e016c02089c7160a1ea423e8a2d0046191c57f80e9160102761708a6280cf01040338a830082016c0078b050f520b945164067813a003c02d8067001e16445c640a785c22992051ccf52169027602d87a905ba0b8450d405d864e0062007c09d001e028c053805d05ba02443b482291541017602e80a30be624543a888de814f02443b4920d0146027402088ef008a1514578400f80b6008c00740a38082271c16e89b6813b3c4c02d406780462e2202ec02300b70104352400f8082003c45b8a6280830174020806700b6024404e8769225e03ba03cc0231571017604e805d00ce016c020802300f202443b4912f03a219a455c409f931207445c3409d840e019c02d80890be6008c8f189f880f3261c65e895080cf019c044806702ae474c00c805508be01e2047c06b157101e6489800900de01ac59a8b7e80cf1ea4020405b80b6017676b804080b7262c48b89fd157e016c0118b890b2a19a436186bd030e1b345c6820d059e0514555405b93fa44f455f8b8d0b262aaa020c05d00b60104033807917122e14020891716b204145348281010e0a4c3618c4b1719021e627807f8abe006203cc06700ba016c45b891516ae34dc0828ebf08be38545bf406780ba019c45b8f1316fd019e02e805b008229a45c48067171209dc5c6903d1bed019e0208a6900ce3e5436186df00f20dd400c40798abe42ec5c640678082262c534913d0b2a31ba02ec05d0082008c5c2405d80b6008c0cf901514c1016e02089fd116e04844fc404180aa11f40ab805923a60064053891314c200240a88b6a807f15c408b8ed1067a0f4c11281c0801f0a5c45b82e1160e0a5c17088b711e62bd44e58df302b5001602d800f007e001409c8133041e170c2e582bb00b90016020800f000a019c1d685b280cf0104007806700f20e94682407980f2040c01f800f026603da033c54d00cd01e601f800f027230ea020c0410486003a020c00f1ac6003c01f8139027e0064020862f0c6217ac2f7818f187632dc6028cff02ea217c4c040418082165c26380790f410176007803f026604fc00286310bd6017203cc03f000a18c42f580172089017617d8dc8808300fc007805d008204fc04340418082003c31786310206063c6b1803f001e04fc1b78041020605a402e800500fe023c6a88cd31b5e368406d819907ca2e8c0d84041807e003c09f803f013a01e402e85ef000a01fc043808f1aa2334c6d78da101b60f940048089020a1e8c020408f8bde10ac0044087813a17bc2f685eb18ae022486491ee80ff17bc0478009010e01fc624409d8272003a043c00f000a021a047c00f000a35e4043c3ab0b6501e602e85ef007e003c31785ed003202a40478daf00f235e40048089009600741a785c9006a315c043892c811f04fc00740798bde02a42f68da1070e0024193809e80bb00fc007862f027e138201fc005007e01742d9800f075635741d68d69074a357c6b280051a8a18bc31885ef19821e94004842b021204b4638880d08a209b4579405d80ba35bc03c88231abd01e66b2801900f20dc46ae4079801e18bc2f685ef00960d3c1878d6307b1017601f85eb003217bc02e8d5f06fe01e202ec03f0bd600642f7805d1aba0e2c03cc4811ad1017600785ed0bde408a01fc00f000a18bc2d9900d075a00fc6af852f1096138a01fc0051a8a359406d806107c6330402e8408804b0e1400c400f804a003c002803f0b86172c318841d05f606ac15d808e804b3264012405b800a16ba01fc03f004a0dbc00285b30b5e15ac1768c4103862f1c67d8ce919e633546728ced00b60f8c12582a918ce06840bd4067800a16ca01fc0050bda16cc2d780a31426250c03c402580ce009400c803f07020e4c6c2403f804a006400285b30b5e2f8c1bc838517ba135c5ec4025804a019c5ee8019007e2f641b88be2807f17b42f780250f0a2f1a012c0670032009401f83890f9900fe04e8018804b00fc2f785ed003202cc6c0830f21260092059ccc91b0a00146a380d300b60f8486b805d83161c1a01fc5ed0bde00641be803f00ba25c467d85ed128501762f685ef061e424c67d403f8bde00641be82f51b41003e02e800f000a16cc05980bb1a9a02f463e8c8107420e9c63b803f18e902f605d80050b6602cc1b780bd074e04dc6ae8d6b1aca33043e19028817b001405d8d4d01660dbc0078da11ad236bc1f2812f18ae102c9468208817701740078bbb04222f9a059c00f000a16bc2d9862f0bd617bc41180b304e62f9a059c0190c5e17ac2f782730b0d02766b88d7706fa2f6202ec00f000a16bc2d9854d00ba0bb404e80b30bd617b45bc89f516fa2cdc55a40b38bda02cc4f78c01155d02ce08d85c30b960aec0aa409d800a16cc2d785ed00ba250c05182ed013a2fac0648d54813b115404e40a387fa1e0a04ec0051a8e2f740fd8d1880bb) (q (ReplayFast.packedGroup 6 0x81c0148ad30cd21b1c4cc803b125217a4681403b80221114063402d80222e62014c01100462e62013c5510031005e4868105169d00460088027005a00a400b8011002a040c01d4037868231ac0298670805300a4016c02d002233ac01e80db218224ea014c037002200b467580910ed244bc00b8059008e00fc00c86690bc600a433f40478c1a028201bc017011100b600b8301002e01bc1dd80988053067c03680b7129e164c553402783a61834014802d004e045c3cb83d30c2613dc6ef8036804f099c0084017804600460cf80770022005c4718edb11850046026801100ee01ec00c802703aa020c023800f00fa1df4263862501221da4897819f0192165c0398069011e240416b407389821064253829500e605dc0b883cf1d4901f6008807b004e02443b4912f033e005c22d89330cd20372023c091095e011c0cf801708b6171c3b387870ed2485c03e80d2810701ec01380910ed201dc008804d0296020c789800f095e485c02380170bc6025c6b38493092a2ddc2bc80c8810701dc3b2804d083201ec01380770022183404a816501060cd4053857703ad025603d8159004d01ee032804d802201dc0cf8047012a01ec24f8431009a24ca03dc0910ed244bc0238017033e01ec04d804d0cd2238a04dc0170ed244bc3348aa4812b011c0088077013601640cf80b508b501ee4618eed13c9004600b80111722005c008807b16ca01dc491819f243e1da48978acb159e081a03dc077002202cc00b8923033e081c05b8f1316c9004603d819f243e1d9c3c3876f0dda005c0088027013221ac16880ab184e15ac007859701d20b948bb8a58802301ec008819f012a24242d740958ef208ec86c8ee907ee47f4267885a80233b4c03d80ab001e067c90f87670f0e1da490b8077002e025416e88f30c66053c05280110925025600b92170bc6238c2578d67155e01f626484910af245da03dc19f00f6487a03bc07d00ee03b4077834d012a024203ec07d01df1114076407d80fa03b204ac769002e178c06e80950cfd03b603b8689004d01f60488769225e005c33482dd139501de03b815900fa0262074ca1f05122b2203bc0e902b2067c03b8933202a13e2074c15900ca009a06ecacb0b26255204ac01712aa26ec3b4912f002e02543348a8681b700fc01e409b989e009a00bc09b211a026c06e801702aa02443b4912f0cd22aca00bc0e90032026c00b85911815005e04d815501221da42a4815501221da490680e900323814076809b225e005c0818669154e036c42140ed813605540488769225e19a40aa801701221da404d8047001e03a400c8737217603e40698ab281d70b5404040e982aa313c0ac40db864216f206ac4a1001d034e3b3871b0f0e1da490b91770992097420b84592252047424840cf88c20062038cb93019e382403840cf924a282c06a8b67020a12c406780d301ab3c4c5c940d3941624945668b67020a034c00784130d161ca2069cb931c122c4c05582d1133101c658980711626264c5668b9d141609c41358824819f343456640c9833e1e8204ec4bd0139031e53d82e515a502f6828904b091a3dda05dc4d30762006205cc1790de1029605c80bd0176029457a8f2915f102ee05d80c71f7a28aa063c9c5017a02e457a8f950d8e17947aa8af8817b02e457a80bb018a00642af80bc818b12ac8fc806500b102f64e280b915ea2a041418c9315f102ee57d80b915ea252c4e2921f0ed244bc3348a808173008c57940b380ca0062002c0051eb902ae00287e68153001486340a7800a30ca04fc0051755027600290f2811f001485a4081800a18d2032c081067613041ea887f0e3a11d4220806525ba175c3b1823b1c4100ee048803b0ed1020619d918108ea13040554079868e0064880863702c1010625b800e807b00640138023007a02a40cf85f30c1e1da4897860d02da24f4034403d804e00f430680290082130400a91630b11010604c80270082158c6ba8c068083001401386f90c1a00f4014841f1a52184c02085db0baa173c4ab801480830d8c013403d8c1a05b2013c027013100e6002884e804f00e400c803d05ca0a040208027155d010673e8018807b009c52c8a1f050639f201cc027134e0b944dd400f807a00e4020800f0f1a2bf2033c539003100e601c803d00d6015400782d300ce0b0c77181d501721fd409d83c480cf003c01e8067057e227a033c041007a1ea457e403980ce00f48e9803900f201044e38041145a00f4007847f2236191c2e88b0119760d843ea4039807200f203cc041007a474c57f404185c200f402092710f523f5c892854d00b23ca45c1406780d600f2020c03d05ba023a01ec08100820264020809d007a07444db8041013a00f408c80a701221da439b801719160c843a5871117bd00f6053809d0082003c01e80670046074c356805880cf019c053809d0b260104007819b00f2204c08f8ab8813b003c04e80b3013e099c55c409f801e027402080910ed244bc04f80b3013a003c13389f88167029c02080910ed21cdc00b90ba813b01044c28023013a261a053c08116060b7455e409f9dfe4812040c0410102009c04887690e6e005c85d8207197a2af204ec0910ed21cdc00b84fd2176027c07640818102028400740819572019e4fc88570083221c0078abf00822e24011802904ce) (ReplayFast.packedGroup 6 0xac5e68609015e02b40588f991c2a07dc26c812b20da3d1c1b6824f07de113c0be405582264514826403ba0fe002a00bc47700150026004803b002e267c00b82e5136501360d2800a802f005c00382e10089005e005803b00d606945268a4f0aa6005c005806b149a189c6c48a168077002c3d48008802f3ca4528400780160b0c005806b001601948e9803d009a011c02a845f0076016c0038321228a00747e285c91df6005c069892117ca2d8a003c00b00b6474c026805500c604ec0038efa80c7018c7e1406580b6002c8e98065007a00ec7e19145003a00bc7e28fc7023638cc26e804b1ac6341c2a540658016474c02a805d00b6018c09d8d63026a3e2477d8ebb14ba3cda031ce33022e3f1a02dcceb03a9003602e80de800f001c023803b001a002200bc0470076005a029c50b0325013e02e8d34809b032c00540478016018c044403f9bc6046c787403da3b6002a01dc157001500c60fb81f5017e00c4095403983ce03f201bc569001500a6005856906d500561708a6c8027191c005401180d6002e008800b01850046008800b9e26002a008c09900163c4c009800b024618ec0088029011202d402d806e802733ac009800b068e00e46948015006e13040c88079001500e6009810d0015005600580130072074c00a4039802637840054013802203a42a98039002633ac0088595008e0b9402940138072002c675806501d2004427585010e7e1b1c0ea857701d221940098fd501e6034c7ca80b28073002c67582bd00ca15dc04980d6804702fc88e400b8046002c01d40238112002e6278023001633ac01c81d5000e12f401e8c3d013e16cc2d78e150aee14c409f8422807b04f470a4039807200fc01e82e3014d00e601c800b19d602840ea403f8072002c67580cd00b100f60058ceb007204840ea4039807a00e4044403d807200ee02c807300f900e601480230016001c77d8cef007233ac01d8011011e03ec13582fc8073008c0058ceb0022001c14a86c30dbe00a480e90bb0642153401c81ba805b179c20885fd0c89002e0058089001601bc039800b00b22aaa005c0c7007e00b40118011001600f436186df192e00a201ec669007e008c008800b00e600f40278053009a488439f8c7a809f008c00884270052025427684ad0eb5013635b86e1004605a4008829501e2041c1378142807b002c039804f007900fe048809b0506002c01f802300221c3c014403f85c601cc02c86290d8e026c33480908017002c0488073013600fc064807a807f002c01f8ef500d900fe005809106420b8c039809b0cd21b0c36386f30c5201645de8023077200445ef80288017002c16e804c8017002c01f801100ba1a240398059011900fe01180ee8017002c01f800b00460044627805c807f022404b80731f7d002e01f800900ee020c00580230022021c0a9403f85c600fc00580a780e62aac0058073014e21ea07dc0fb21c21aba039c073002216440144073804603bc014859319d6008c039412399d601ca05ec0bd022e251a08ac1231c4a047c7114085810a251c08d905d1ef2123482b40fd8992049207ac0f5022a04b473040f58266399a076c0db1cb903668268e61023a4162053c03d020a0132042c13720c501ee0058d0c800f313c003405782e61972003c0630046004403f8e1500c633ac011801103aa0bbc00380d71f120bf40b1826b0b523f1c28c8fcd01b2065c1f3825d036a1a5c347869d01ea015c2d0400788be001c0318f1319d603b4011801100160af404280a700ba01ea053c59501fa142404189f3014d001e0818d4b104a12fc169818903521eb442a83f7000e00e209bd06d091a3dea078c5e501e10426084807f14e504ce08d906e825f0dbc1ac401986e20062096c37b0031047e1bc8018823b0ddc00c411b86fa006208cc3810031045e1c48018822b0e0c00c4113871a0062087c37f003104262ac801881bb0dcc00c40db87260062069c357003102de241913e801f12a400740ab8972003a04ec4b5001d0256312800e80d3045400c403f99d60244016c2dd011d002e0168f13001500b600580690052036c00584ed005a12c4063804d0c4a0bbc04e8901016e165c0d68082805b02ac01e80d3012a0b7401f89010b2e06b401640b780ee0274022400b821202dc02c802908323d5c08186270c7603740f780e907723e2c3a69109240a002a084c01100b2037400580650032157c59b802881ff1b6414a407b80f60b9402640f9939a2c3c5448b37162903de7cb86191f450236044807d955601ba038c08d003101a60118010805301a401482dd00f90046008807081e700440d3408580220212077c01124cd03b600881de81d300440c140dd80222b1a06dc0110a7d034e0088d5a8193004411740c78022496a05bc011227902d600888948167004452f40a7802227d204dc011151902660088b0c812f004448f4095802222e2048c01113a1023e00889be810700444f5407d80222c6203dc01114a501de008897e80e700444c8406d802225a2034c01115a5014e008895a809b004455440478022252201fc01111f100f600888e68077004449b402d80222322014cceb005a3c4c0088ad3040e00a44cc8071007600b401e800f096619a436186df125222a45b488af067e03fc42a85b30a9a0adc64a8327030615ac00c403d8022))) (q (ReplayFast.packedGroup 6 0x10bc2088b6c8017117c0098e15171d001e00080070032005c02c80030012011c002800d05c200ea003c013010e005c0048001008e005c02e805900fe038c79488028003005c02380450016001c00080cb00ba01fc0738065166e0152000c00700f6025400b800b000e011c022805d00fe00040598bf500d637dc007c005001d0006003807b006e000404140078016006c001800b003a01fc003401d8d1201da00dc0170006011403984b10036313c03b401b802e011402e8003008e01cc03f80e28017000c03180370006018c03d801b00d9000e008801d0016000c0028244803b0044001800b000a017a005c00b0007005c0048005002e011c00f8105003a000c03c82dd1195000e023801d09d6000c16e82830cd2010c01686bc8007154c50c8003012a03142e68153015224e2001c0030bf6154c275805d01a616f48fd401f808e05242a9854909d61fdc0068295064a0cac35e86c50df61e2c3a185fb000618f42918021003e104464840218bd20a1c20a8644803f1e2c3a180030c7a148c29283ef00c2078c05c812e803b011c00185530faa0fc400e842901fd00762de874307e100660438e14801b01fc0064017800a3c4c024400f809a004c00b807b012a016403f8f2914dd000e2cc8003000a146404b82dd1445000e0018599040d000e170800b0faa0064001800b0502103c00780450982110c2208103064231fc698401983ce0b8400582810bf6006400e80450086017401384eb019e10441fa862711b100760058019004e13ac14085e90bf6146402180d30a4e1d0c3a392510ca2103c20b82a3013a112c0538017212d00662cb8092801f1044021400b80220a5c050400182220002002c08f0001000e02d80018032021c01e80010032023400f80c700420014001801c800b006401080010252023400f82a100ce003c00581f107ee010420e83d9000a0262005c019004204c4046802b0002007c01f8067024e04a4005400f8002008409484d9003204c4046802b003e00fc03381270017004400583cf00a20344007400b8002006404680c70056002c011811b1cca1b746e64023a0ba1b74764400f801e2f5c05b84c501a9008600c808d003e005c010806700d20da466781408043000400c808d003e031c150801700fa050402984c5010206040008019011a007c063807d002e0a840a080530f7e0c3c008808a803f000400c8135011a358c03e809b056a228465c85d9016a02bc05f802306be01d401083d71be2057c3fc401d8056212c31b886f020201045eb80bc80030064046803d003a00640188135018604c40438017003e00440008029009602ac07581d5004a3eea014c03f0055000601e801d003200c40008cb1026204d40438017003e00440f88029030a012c78a803900ad00a603383cf0109003e042800e803f0da41b58033018204aa00ec03d0032023400f84c5003a0a8400880eb03aa31047dd8099019200964348034803b006400b801f011a00446b1801c803f006400b8011004a016401e802f003e015c004801908be0224140804f0051015e02c801908be00240848089001a00a200fc02f007a0094081801f009700040048089020a3a8201dc9a9020a235a00fc1f703ea02bc00f8dd0805f023400c402994d6400c5b64025810e0066009803b005600bc025802900321374012404b80ae173405140358002148404f40298096358c00c80130122015c01587cb00fa047c0128bcd000602bc0ae905d006a042c0fb83e50332000412c806f02cd009608f80250122412405d80288097004c0668090805f02c403840198026004401d809101ae16bc411802b20b602c400c904f179a012c01781d91f91035e048803b005602c407084dd00ea413c01080190eb90336058802a8193321c3b083d481630324058800301da416a064c0c9004a036c72d40c9a09e045c73140bb823e41241fe83fb063902c608f811b1cc5029e31b884b01a900be00980b1005e03840578de8806b3e6c08f8f96805f004c058803506ce029c008802e814f029c064402f805e02ea064ce150091002e2a680c901b6046c0054053999e014c3e340cb80f60252005c0f70015032608a800a818f3f5c0054007800e03e2062c0c50015030e00387d0816b071400540b3800e13a2056c78d0015029e892800a814b3e9c00540a1800e0d7204fc0070471006e00d800a813715040054099800e1c9a04bc0071469025688d800a812744640054091a1a6002a047c2c10015023623f800a810f11f400540838c36002a03ec609001501ee303800a80f3001c4664077800e2c22039c00711e901be003883e808b001c022406d800e2c1a035c0071515019600388f680c7001c587405f800e28c202dc6190015015e30f800a80ab001c46e4049800e07f2021c007014900ae0059053008600ac82c83fb07fa361a015c00b1f8e010c058869f1cc200ac23b835101ea047406c816b0f09010e005806b00160154000805f1f8e00ac23b87851286075482690ef043e41640338303026a04ec6b180491e8e3c447658f9903b203940218be1036e015a02ac00b1f8e476c0c6401d9be2012c00e802f039a1efa015c00b0c8e41ac015805b00aa398202dc00b0056434c014836901623b9a015d06b20b204647308d63001641ac087906f0232398406e904d179e40bc3e5806b0c3e) (q (ReplayFast.packedGroup 2 0x1c0658003000e0014052809e800b001400a400180220002003c011000e00140504007800e0004170800e800f00140008279000a001c000807f05c2002c05680088017000c7948a768013005c02c40078002001c004800505c22352004c005002e001c0048047020a12c4001800b003229ac3e286c50df6) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36552 : (runProg 6 (evenMask 217) (s36552,get4 s36552 0) p36552).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h18 h20 h28 h30 h31 h48 h63 h64 h76 h80 h84 h90 h93 h102 h104 h107 h117 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u95 := (R u31 Z1553 31)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36552 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4353 u117 117),(R Z7613 u104 104),(R u1 Z3 1)⟩,⟨(R u20 Z989 20),(R (R Z5398 u48 48) u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2024 u104 104),(R Z6042 u80 80),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3032 57),Z6758,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4630,Z7801,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5512 u93 93) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2289 u107 107),Z6218,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3427,(R Z6869 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z436,Z4997,Z436,Z436⟩,⟨Z1659,Z5627,Z1659,Z1659⟩,⟨(R Z2582 u18 18),(R Z6390 u18 18),(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3666,(R Z7097 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z695,(R (R Z5278 u48 48) u107 107),Z695,Z695⟩,⟨Z1827,(R Z5818 u48 48),Z1827,Z1827⟩,⟨Z2731,Z6630,Z2731,Z2731⟩,⟨Z3877,(R Z7378 u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4402 u93 93),Z7671,(R u65 Z23 65)⟩,⟨Z1079,(R Z5426 u93 93),Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R Z6084 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3121,(R Z6785 u80 80),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z306 7),Z4688,(R Z7845 u104 104),(R u7 Z306 7)⟩,⟨(R u31 Z1360 31),(R Z5543 u93 93),(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨Z2342,(R Z6256 u28 28),Z2342,Z2342⟩,⟨Z3509,Z6901,Z3509,Z3509⟩⟩,⟨⟨(R Z518 u12 12),Z5042,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1712,Z5667,Z1712,Z1712⟩,⟨Z2632,Z6434,Z2632,Z2632⟩,⟨Z3721,Z7156,Z3721,Z3721⟩⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R (R Z5318 u90 90) u107 107),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1852,Z5886,Z1852,Z1852⟩,⟨(R Z2848 u56 56),(R Z6674 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z4090,(R (R Z7469 u80 80) u104 104),Z4090,Z4090⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4442 u48 48),(R Z7723 u104 104),(R u1 Z42 1)⟩,⟨(R Z1125 u118 118),Z5448,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2183,Z6124,Z2183,Z2183⟩,⟨Z3318,Z6810,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4945 u48 48) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u76 Z1430 76),(R (R Z5566 u48 48) u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 (R u102 Z2391 102) 126),(R (R Z6310 u28 28) u80 80),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3566,(R Z6961 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R Z5215 u48 48),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1752,(R Z5691 u48 48),Z1752,Z1752⟩,⟨Z2660,Z6488,Z2660,Z2660⟩,⟨Z3784,Z7231,Z3784,Z3784⟩⟩,⟨⟨(R u65 Z847 65),(R Z5340 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1894 u38 38),Z5968,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6715,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4220 u107 107),(R Z7520 u18 18),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4495,(R Z7753 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1161 71),(R Z5481 u48 48),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2244,Z6172,Z2244,Z2244⟩,⟨Z3375,(R (R Z6843 u28 28) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4972 u48 48) u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5596,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6350 u18 18),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3619,Z7055,Z3619,Z3619⟩⟩,⟨⟨Z647,(R Z5240 u48 48),Z647,Z647⟩,⟨Z1794,(R Z5772 u48 48),Z1794,Z1794⟩,⟨(R u20 Z2686 20),(R Z6544 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3839,(R Z7300 u80 80),Z3839,Z3839⟩⟩,⟨⟨(R u20 Z919 20),(R (R Z5373 u90 90) u107 107),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1981 7),Z6008,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2964 121),Z6737,(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R Z4295 u90 90),(R Z7568 u28 28),(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4372 u93 93),(R Z7623 u104 104),(R u1 Z7 1)⟩,⟨Z1023,(R (R Z5404 u90 90) u117 117),Z1023,Z1023⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z6050,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R u121 Z3048 121),Z6762,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z247,(R Z4650 u48 48),Z7813,Z247⟩,⟨(R u57 Z1248 57),(R Z5516 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2304,Z6226,Z2304,Z2304⟩,⟨Z3446,(R Z6876 u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z462 u12 12),Z5019,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u1 Z1669 1),(R Z5633 u48 48),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2586 u18 18),(R Z6398 u18 18),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3690,Z7121,Z3690,Z3690⟩⟩,⟨⟨(R Z701 u80 80),(R Z5288 u117 117),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1831,Z5826,Z1831,Z1831⟩,⟨(R Z2740 u61 61),Z6638,(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3881,(R (R (R Z7401 u18 18) u28 28) u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4406 u93 93) u117 117),Z7684,(R u65 Z27 65)⟩,⟨(R (R Z1098 u18 18) u30 30),Z5433,(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z2145,Z6094,Z2145,Z2145⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6790 u80 80),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4716 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1375,(R Z5549 u93 93),Z1375,Z1375⟩,⟨Z2347,Z6272,Z2347,Z2347⟩,⟨Z3521,Z6920,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z525 76),(R Z5052 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1727,(R (R Z5673 u48 48) u107 107),Z1727,Z1727⟩,⟨Z2638,Z6444,Z2638,Z2638⟩,⟨Z3733,(R Z7166 u104 104),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z746 71),(R Z5322 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1859,Z5906,Z1859,Z1859⟩,⟨(R u120 Z2911 120),(R Z6682 u104 104),(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨(R Z4096 u48 48),(R Z7483 u80 80),(R Z4096 u48 48),(R Z4096 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4452,(R Z7741 u28 28),(R u65 Z64 65)⟩,⟨Z1129,(R Z5464 u107 107),Z1129,Z1129⟩,⟨Z2188,Z6138,Z2188,Z2188⟩,⟨Z3324,Z6817,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z335 7),(R Z4950 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u31 Z1459 31),(R Z5572 u93 93),(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u63 Z2413 63),(R Z6322 u80 80),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3572,(R Z6994 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5220,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u102 Z1756 102),Z5700,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2664,Z6508,Z2664,Z2664⟩,⟨Z3801,(R Z7253 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5345 u48 48) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1902 102),(R Z5976 u18 18),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2952 121),Z6719,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4232,(R (R Z7527 u18 18) u28 28),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4554 u107 107),(R Z7758 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1174 71),Z5486,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2264 u12 12) u48 48),(R Z6180 u18 18),(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3382,(R Z6847 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z398 1),Z4979,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u63 (R u31 Z1571 31) 63),Z5611,(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2507,(R Z6358 u18 18),Z2507,Z2507⟩,⟨Z3635,(R Z7063 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z652,Z5245,Z652,Z652⟩,⟨(R Z1815 u107 107),(R Z5784 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2697 120),(R Z6554 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3859,Z7320,Z3859,Z3859⟩⟩,⟨⟨Z928,(R (R Z5378 u90 90) u117 117),Z928,Z928⟩,⟨(R u7 Z1990 7),Z6016,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6742,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4300 u90 90) u117 117),(R Z7578 u28 28),(R (R Z4300 u90 90) u117 117),(R (R Z4300 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4390 u93 93),Z7639,(R u1 Z15 1)⟩,⟨Z1046,(R (R Z5413 u90 90) u117 117),Z1046,Z1046⟩,⟨(R u57 Z2086 57),Z6060,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6767,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4659 u48 48) u117 117),(R Z7824 u104 104),(R Z270 u38 38)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R Z5523 u93 93) u107 107),(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨(R Z2316 u61 61),(R Z6236 u80 80),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3470,Z6880,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z477 76),(R Z5027 u107 107),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u65 Z1694 65),(R Z5639 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u118 118),(R Z6409 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3707,(R (R Z7132 u28 28) u104 104),Z3707,Z3707⟩⟩,⟨⟨Z705,(R Z5296 u48 48),Z705,Z705⟩,⟨Z1835,(R (R Z5839 u48 48) u117 117),Z1835,Z1835⟩,⟨(R u62 Z2777 62),Z6648,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3899,(R Z7416 u80 80),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4416 u93 93),(R Z7693 u28 28),(R u65 Z31 65)⟩,⟨Z1104,Z5437,Z1104,Z1104⟩,⟨Z2160,Z6104,Z2160,Z2160⟩,⟨(R u126 Z3206 126),(R Z6795 u18 18),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4925,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1388 u95 95),(R (R Z5554 u93 93) u107 107),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u62 Z2367 62),Z6284,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3528,(R Z6933 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z576 76),(R (R Z5201 u48 48) u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1740,(R Z5678 u107 107),Z1740,Z1740⟩,⟨Z2646,Z6464,Z2646,Z2646⟩,⟨Z3756,Z7185,Z3756,Z3756⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R (R Z5328 u90 90) u93 93),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R Z1866 u104 104),(R Z5934 u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6692,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨Z4116,(R Z7494 u18 18),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4464,(R Z7745 u28 28),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),(R Z5469 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,Z6148,Z2198,Z2198⟩,⟨Z3339,Z6826,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z339 7),(R Z4957 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u126 Z1541 126),(R Z5579 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R Z6332 u80 80) u104 104),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3593,(R Z7011 u104 104),Z3593,Z3593⟩⟩,⟨⟨Z620,(R Z5227 u93 93),Z620,Z620⟩,⟨Z1765,(R Z5756 u107 107),Z1765,Z1765⟩,⟨Z2669,Z6518,Z2669,Z2669⟩,⟨Z3820,(R Z7273 u104 104),Z3820,Z3820⟩⟩,⟨⟨Z909,(R Z5350 u90 90),Z909,Z909⟩,⟨(R u102 Z1959 102),Z5986,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2956 121),(R Z6726 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4260 u90 90) u93 93),(R (R Z7547 u18 18) u104 104),(R (R Z4260 u90 90) u93 93),(R (R Z4260 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4594 u48 48) u107 107),(R (R Z7762 u28 28) u104 104),(R u76 Z182 76)⟩,⟨(R Z1206 u56 56),(R Z5492 u48 48),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u76 Z2281 76),(R Z6194 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3388,Z6859,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z418 65),(R Z4984 u48 48),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u31 Z1614 31),(R Z5617 u107 107),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R u57 Z2522 57),(R Z6370 u18 18),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3644,(R (R Z7072 u28 28) u80 80),Z3644,Z3644⟩⟩,⟨⟨Z659,Z5252,Z659,Z659⟩,⟨Z1819,(R (R (R Z5798 u48 48) u107 107) u117 117),Z1819,Z1819⟩,⟨(R u120 Z2704 120),Z6602,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3863,Z7329,Z3863,Z3863⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5385 u90 90) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),Z6024,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z6746,Z3018,Z3018⟩,⟨(R Z4316 u93 93),(R (R Z7592 u28 28) u104 104),(R Z4316 u93 93),(R Z4316 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4395 u48 48) u93 93),(R Z7651 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5422 u93 93) u107 107),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2115 121),Z6074,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3117,(R Z6774 u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u102 Z291 102),(R Z4667 u48 48),Z7829,(R u102 Z291 102)⟩,⟨(R u31 Z1352 31),(R Z5527 u93 93),(R u31 Z1352 31),(R u31 Z1352 31)⟩,⟨Z2325,Z6245,Z2325,Z2325⟩,⟨Z3475,Z6889,Z3475,Z3475⟩⟩,⟨⟨(R Z491 u90 90),(R Z5036 u48 48),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u65 Z1701 65),(R Z5648 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6422,Z2613,Z2613⟩,⟨Z3715,(R Z7147 u104 104),Z3715,Z3715⟩⟩,⟨⟨(R u7 Z714 7),(R Z5308 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1839,(R (R Z5848 u48 48) u117 117),Z1839,Z1839⟩,⟨(R u63 Z2836 63),Z6664,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z4064,(R (R (R Z7448 u28 28) u80 80) u104 104),Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4429,(R Z7707 u104 104),(R u1 Z36 1)⟩,⟨Z1114,Z5444,Z1114,Z1114⟩,⟨Z2171,(R Z6112 u80 80),Z2171,Z2171⟩,⟨(R u63 (R u31 Z3230 31) 63),(R Z6804 u18 18),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨(R u71 Z327 71),Z4935,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1392 u95 95),(R Z5560 u93 93),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u126 Z2384 126),(R (R Z6296 u18 18) u80 80),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3545,(R Z6947 u18 18),Z3545,Z3545⟩⟩,⟨⟨(R u76 Z586 76),(R Z5208 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1746,Z5685,Z1746,Z1746⟩,⟨Z2652,Z6478,Z2652,Z2652⟩,⟨Z3778,(R (R Z7210 u18 18) u104 104),Z3778,Z3778⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5333 u48 48) u90 90) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z5960,Z1871,Z1871⟩,⟨(R u57 Z2941 57),Z6708,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4205,(R (R Z7502 u18 18) u28 28),Z4205,Z4205⟩⟩⟩,⟨⟨⟨Z88,(R Z4486 u48 48),(R (R Z7749 u28 28) u104 104),Z88⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5475 u107 107),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2210,Z6160,Z2210,Z2210⟩,⟨Z3355,(R Z6834 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z343 7),(R Z4962 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u31 Z1554 31),Z5590,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6340 u80 80),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3609,(R Z7039 u18 18),Z3609,Z3609⟩⟩,⟨⟨Z626,(R (R Z5231 u93 93) u117 117),Z626,Z626⟩,⟨Z1787,Z5766,Z1787,Z1787⟩,⟨(R u20 Z2676 20),Z6528,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3830,(R (R Z7293 u18 18) u80 80),Z3830,Z3830⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5357 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5998,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z2960 121),Z6731,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R Z4286 u48 48) u90 90),(R (R Z7559 u18 18) u104 104),(R (R Z4286 u48 48) u90 90),(R (R Z4286 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4603 u107 107),(R Z7766 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1224 120),Z5501,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2285,Z6208,Z2285,Z2285⟩,⟨Z3417,(R Z6864 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z427 65),Z4989,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R Z5621 u107 107) u117 117),(R (R (R Z1655 u80 80) u95 95) u128 128),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩,⟨(R u121 Z2547 121),(R Z6380 u18 18),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3653,(R Z7084 u18 18),Z3653,Z3653⟩⟩,⟨⟨(R Z677 u30 30),Z5271,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1823,(R Z5805 u107 107),Z1823,Z1823⟩,⟨Z2722,Z6614,Z2722,Z2722⟩,⟨Z3873,(R Z7355 u28 28),Z3873,Z3873⟩⟩,⟨⟨Z969,(R Z5391 u90 90),Z969,Z969⟩,⟨(R u71 Z2019 71),Z6034,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3022 57),Z6752,(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨Z4340,(R Z7596 u28 28),Z4340,Z4340⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4354 u117 117),Z7614,(R u1 Z4 1)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R (R Z5399 u48 48) u90 90) u117 117),(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨(R (R (R Z2051 u38 38) u48 48) u56 56),(R Z6044 u80 80),(R (R (R Z2051 u38 38) u48 48) u56 56),(R (R (R Z2051 u38 38) u48 48) u56 56)⟩,⟨(R u57 Z3033 57),(R Z6759 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4636 u117 117),(R Z7808 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5513 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z6220,Z2295,Z2295⟩,⟨Z3430,Z6871,Z3430,Z3430⟩⟩,⟨⟨Z440,(R Z4998 u117 117),Z440,Z440⟩,⟨(R u1 Z1663 1),(R Z5628 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2583 u18 18),(R Z6392 u18 18),(R Z2583 u18 18),(R Z2583 u18 18)⟩,⟨Z3668,Z7100,Z3668,Z3668⟩⟩,⟨⟨Z696,(R Z5279 u107 107),Z696,Z696⟩,⟨Z1828,(R (R Z5819 u48 48) u117 117),Z1828,Z1828⟩,⟨Z2732,Z6632,Z2732,Z2732⟩,⟨Z3878,(R Z7388 u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4403 u93 93),(R Z7678 u104 104),(R u65 Z24 65)⟩,⟨Z1080,(R (R Z5427 u93 93) u117 117),Z1080,Z1080⟩,⟨(R Z2131 u107 107),Z6086,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3123 u128 128),(R Z6786 u80 80),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4696 u117 117),Z7849,(R u7 Z315 7)⟩,⟨(R Z1365 u28 28),(R (R Z5544 u48 48) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2344,Z6264,Z2344,Z2344⟩,⟨Z3512,Z6910,Z3512,Z3512⟩⟩,⟨⟨Z519,(R Z5043 u117 117),Z519,Z519⟩,⟨Z1714,(R Z5668 u117 117),Z1714,Z1714⟩,⟨Z2634,Z6436,Z2634,Z2634⟩,⟨Z3722,Z7157,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z723 7),(R Z5319 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1853,Z5890,Z1853,Z1853⟩,⟨(R u120 Z2857 120),(R Z6676 u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z4093 u48 48),(R Z7470 u80 80),(R Z4093 u48 48),(R Z4093 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4446,(R Z7725 u104 104),(R u1 Z44 1)⟩,⟨(R Z1126 u118 118),Z5449,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2185,Z6128,Z2185,Z2185⟩,⟨Z3319,Z6811,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z332 71),(R Z4946 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u76 Z1439 76),(R (R Z5567 u48 48) u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2393 126),(R (R Z6312 u28 28) u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3568,Z6964,Z3568,Z3568⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z5216,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1753,Z5693,Z1753,Z1753⟩,⟨Z2661,Z6492,Z2661,Z2661⟩,⟨Z3786,Z7241,Z3786,Z3786⟩⟩,⟨⟨(R u65 Z849 65),(R Z5342 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1895 u38 38),(R Z5970 u80 80),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2949 121),(R Z6716 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4224,(R (R Z7523 u18 18) u28 28),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4498 u117 117),(R (R Z7754 u28 28) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),Z5482,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2245,(R Z6174 u80 80),Z2245,Z2245⟩,⟨Z3376,(R Z6844 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z387,(R Z4973 u93 93),Z387,Z387⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5608 u107 107),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6352 u18 18),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3620,Z7056,Z3620,Z3620⟩⟩,⟨⟨(R Z649 u93 93),Z5241,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1797,Z5774,Z1797,Z1797⟩,⟨(R u120 Z2693 120),(R Z6548 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3840,(R Z7303 u80 80),Z3840,Z3840⟩⟩,⟨⟨(R u20 Z921 20),(R (R Z5375 u48 48) u90 90),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u7 Z1984 7),(R Z6010 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6738 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4297 u90 90) u117 117),Z7572,(R (R Z4297 u90 90) u117 117),(R (R Z4297 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4374 u93 93),(R Z7625 u104 104),(R u1 Z9 1)⟩,⟨Z1027,(R Z5406 u90 90),Z1027,Z1027⟩,⟨(R (R Z2055 u48 48) u56 56),Z6052,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u121 Z3059 121),(R Z6764 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z261,(R Z4651 u48 48),Z7814,Z261⟩,⟨(R u57 Z1250 57),(R (R Z5517 u93 93) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2306,Z6228,Z2306,Z2306⟩,⟨Z3447,(R Z6877 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5022 u48 48) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u1 Z1672 1),(R (R Z5634 u48 48) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2589,(R Z6400 u18 18),Z2589,Z2589⟩,⟨Z3691,(R Z7123 u104 104),Z3691,Z3691⟩⟩,⟨⟨(R Z702 u80 80),Z5290,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1832,(R Z5828 u117 117),Z1832,Z1832⟩,⟨(R Z2741 u61 61),Z6642,(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3882,(R (R Z7404 u18 18) u80 80),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4407 u93 93) u117 117),(R Z7690 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z5434 u107 107),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨Z2151,Z6098,Z2151,Z2151⟩,⟨(R u126 Z3198 126),(R Z6791 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4922,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1376,(R (R Z5551 u93 93) u107 107),Z1376,Z1376⟩,⟨Z2348,(R Z6276 u104 104),Z2348,Z2348⟩,⟨Z3522,(R Z6922 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R Z545 u107 107),(R Z5193 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1732,(R Z5674 u107 107),Z1732,Z1732⟩,⟨Z2642,Z6448,Z2642,Z2642⟩,⟨Z3735,(R Z7173 u80 80),Z3735,Z3735⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5323 u90 90) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1860,Z5910,Z1860,Z1860⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z6684 u104 104),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨Z4102,(R Z7489 u18 18),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4453 u117 117),(R Z7742 u28 28),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),(R Z5466 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2193,Z6140,Z2193,Z2193⟩,⟨Z3326,(R Z6819 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z336 7),(R Z4952 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u31 Z1461 31),(R (R Z5573 u93 93) u117 117),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R Z2423 u48 48),(R Z6324 u80 80),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3579,(R (R Z6996 u28 28) u104 104),Z3579,Z3579⟩⟩,⟨⟨Z599,(R Z5222 u93 93),Z599,Z599⟩,⟨(R u102 Z1757 102),(R Z5703 u117 117),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2665,Z6512,Z2665,Z2665⟩,⟨Z3803,(R Z7254 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u65 Z856 65),(R Z5346 u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1923 u117 117),Z5978,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2953 121),Z6720,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4236,(R (R Z7529 u18 18) u28 28),Z4236,Z4236⟩⟩⟩,⟨⟨⟨Z141,(R Z4562 u48 48),(R (R Z7759 u28 28) u104 104),Z141⟩,⟨Z1182,(R Z5488 u48 48),Z1182,Z1182⟩,⟨(R (R Z2267 u12 12) u48 48),Z6184,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3384,Z6856,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z404 1),Z4981,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u63 (R u31 Z1572 31) 63),Z5612,(R u63 (R u31 Z1572 31) 63),(R u63 (R u31 Z1572 31) 63)⟩,⟨(R u57 Z2509 57),(R Z6360 u18 18),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3637,(R (R Z7068 u18 18) u80 80),Z3637,Z3637⟩⟩,⟨⟨Z653,Z5248,Z653,Z653⟩,⟨(R Z1816 u107 107),(R (R Z5789 u48 48) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2698 120),(R Z6558 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3860,(R Z7322 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z943,(R Z5380 u90 90),Z943,Z943⟩,⟨(R u7 Z1992 7),Z6018,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6743 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4307 u90 90),(R Z7589 u28 28),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4392 u93 93),(R Z7645 u28 28),(R u1 Z16 1)⟩,⟨Z1047,(R Z5418 u93 93),Z1047,Z1047⟩,⟨(R u57 Z2089 57),(R Z6062 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6769 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z4660 u48 48) u117 117),(R Z7825 u104 104),(R u102 Z286 102)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5524 u93 93),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2318 u61 61),(R Z6238 u18 18),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3471,Z6881,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z479 76),(R Z5029 u48 48),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u65 Z1695 65),Z5641,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2608 u118 118),(R Z6410 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3708,(R Z7133 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u7 Z707 7),Z5301,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1836,(R Z5841 u48 48),Z1836,Z1836⟩,⟨(R u62 Z2781 62),Z6652,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨(R Z3918 u93 93),(R (R Z7418 u80 80) u104 104),(R Z3918 u93 93),(R Z3918 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4422,(R Z7695 u28 28),(R u65 Z32 65)⟩,⟨Z1105,Z5438,Z1105,Z1105⟩,⟨Z2161,Z6106,Z2161,Z2161⟩,⟨(R u126 Z3209 126),(R (R Z6796 u18 18) u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4930 u48 48),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1389 u95 95),(R (R (R Z5555 u93 93) u107 107) u117 117),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u126 Z2377 126),Z6288,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3530,(R Z6934 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u76 Z580 76),(R Z5202 u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1741,(R Z5680 u48 48),Z1741,Z1741⟩,⟨Z2647,Z6468,Z2647,Z2647⟩,⟨Z3763,(R Z7195 u80 80),Z3763,Z3763⟩⟩,⟨⟨(R (R Z781 u12 12) u48 48),(R (R Z5330 u90 90) u93 93),(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,⟨(R Z1867 u104 104),Z5950,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6694,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨(R Z4192 u90 90),(R (R Z7496 u18 18) u104 104),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4474,(R Z7746 u28 28),(R u65 Z69 65)⟩,⟨(R u7 Z1141 7),Z5471,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,(R Z6150 u104 104),Z2204,Z2204⟩,⟨Z3351,(R Z6829 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z340 7),(R Z4959 u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u126 Z1542 126),(R (R Z5582 u93 93) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2449 u107 107),(R Z6334 u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3594,(R Z7029 u104 104),Z3594,Z3594⟩⟩,⟨⟨Z621,(R (R Z5228 u48 48) u93 93),Z621,Z621⟩,⟨Z1767,(R Z5759 u107 107),Z1767,Z1767⟩,⟨(R u20 Z2670 20),Z6520,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3823,Z7275,Z3823,Z3823⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5354 u90 90) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u102 Z1968 102),Z5988,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2957 121),Z6728,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4263 u90 90),(R Z7548 u18 18),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4595 u48 48) u107 107),(R Z7763 u28 28),(R u76 Z185 76)⟩,⟨(R u120 Z1212 120),Z5494,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2282,(R Z6196 u28 28),Z2282,Z2282⟩,⟨Z3390,Z6860,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z421 65),Z4985,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5618 u48 48) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6374 u18 18),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,(R Z7075 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z661,Z5253,Z661,Z661⟩,⟨Z1820,(R (R Z5800 u48 48) u107 107),Z1820,Z1820⟩,⟨Z2706,Z6604,Z2706,Z2706⟩,⟨Z3864,Z7346,Z3864,Z3864⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5386 u90 90) u107 107) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z6028,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6747,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨Z4318,(R Z7593 u28 28),Z4318,Z4318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4396 u48 48) u93 93),Z7663,(R u65 Z20 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5423 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2117 121),Z6076,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3118 u128 128),(R (R Z6779 u18 18) u80 80),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4668 u48 48),Z7830,(R u102 Z292 102)⟩,⟨(R u31 Z1353 31),(R (R Z5528 u93 93) u117 117),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2332,Z6248,Z2332,Z2332⟩,⟨Z3501,(R Z6891 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z493,(R Z5037 u48 48),Z493,Z493⟩,⟨(R u65 Z1703 65),(R Z5663 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2619,Z6424,Z2619,Z2619⟩,⟨Z3716,Z7152,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5313 u90 90) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1846,Z5855,Z1846,Z1846⟩,⟨Z2837,Z6666,Z2837,Z2837⟩,⟨(R Z4068 u93 93),(R (R Z7449 u28 28) u80 80),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4434 u107 107),(R Z7713 u104 104),(R u1 Z37 1)⟩,⟨Z1116,(R Z5445 u107 107),Z1116,Z1116⟩,⟨Z2173,(R Z6114 u18 18),Z2173,Z2173⟩,⟨(R u63 (R u31 Z3231 31) 63),Z6806,(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4937 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1393 u95 95),(R Z5561 u93 93),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u126 Z2386 126),(R Z6300 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3550,(R (R Z6949 u18 18) u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u76 Z587 76),Z5210,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u102 Z1749 102),(R Z5687 u48 48),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2656,Z6480,Z2656,Z2656⟩,⟨Z3780,(R Z7217 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5334 u90 90) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,Z5962,Z1885,Z1885⟩,⟨(R u57 Z2945 57),Z6712,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4206,(R (R Z7512 u18 18) u28 28),Z4206,Z4206⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4490,(R Z7750 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5476 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z6162,Z2212,Z2212⟩,⟨Z3359,(R Z6840 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z344 7),Z4964,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u31 Z1555 31),(R Z5591 u48 48),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6342 u80 80),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3610,Z7046,Z3610,Z3610⟩⟩,⟨⟨Z629,(R Z5233 u93 93),Z629,Z629⟩,⟨Z1788,(R Z5768 u48 48),Z1788,Z1788⟩,⟨Z2680,Z6532,Z2680,Z2680⟩,⟨Z3833,(R Z7294 u80 80),Z3833,Z3833⟩⟩,⟨⟨(R Z915 u90 90),(R Z5358 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6000,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2961 121),(R Z6733 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4288 u48 48) u90 90),(R Z7561 u18 18),(R (R Z4288 u48 48) u90 90),(R (R Z4288 u48 48) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4622 u48 48),(R Z7767 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1228 120),(R Z5504 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u76 Z2286 76),Z6212,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3422,Z6865,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z428 65),(R Z4993 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z5623 u107 107),(R (R (R Z1656 u80 80) u95 95) u128 128),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩,⟨(R u121 Z2548 121),(R (R Z6382 u18 18) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3656,(R (R Z7085 u18 18) u28 28),Z3656,Z3656⟩⟩,⟨⟨Z683,Z5272,Z683,Z683⟩,⟨Z1824,(R Z5809 u107 107),Z1824,Z1824⟩,⟨Z2723,Z6620,Z2723,Z2723⟩,⟨Z3874,(R (R Z7357 u28 28) u104 104),Z3874,Z3874⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z5393 u90 90) u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2021 71),Z6036,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6754 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R Z4342 u48 48),Z7605,(R Z4342 u48 48),(R Z4342 u48 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4356 u117 117),Z7616,(R u1 Z5 1)⟩,⟨(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R Z5401 u48 48) u90 90),(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z6046 u18 18),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z3034 57),Z6760,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4641,(R Z7810 u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1244 57),(R (R Z5514 u48 48) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2297,Z6222,Z2297,Z2297⟩,⟨Z3443,(R Z6874 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z459,Z5000,Z459,Z459⟩,⟨(R u1 Z1666 1),Z5630,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2584 u18 18),(R Z6394 u18 18),(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3670,(R Z7102 u104 104),Z3670,Z3670⟩⟩,⟨⟨(R Z699 u80 80),(R Z5285 u48 48),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1829,(R Z5821 u48 48),Z1829,Z1829⟩,⟨Z2735,(R Z6634 u104 104),Z2735,Z2735⟩,⟨Z3879,Z7394,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4404 u93 93),Z7682,(R u65 Z25 65)⟩,⟨Z1086,(R Z5429 u93 93),Z1086,Z1086⟩,⟨Z2136,Z6090,Z2136,Z2136⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6788 u80 80) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4703,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1369,(R Z5545 u93 93),Z1369,Z1369⟩,⟨Z2345,Z6266,Z2345,Z2345⟩,⟨Z3517,(R Z6918 u18 18),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z520 76),Z5045,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1720,Z5670,Z1720,Z1720⟩,⟨Z2635,Z6438,Z2635,Z2635⟩,⟨Z3725,(R Z7163 u104 104),Z3725,Z3725⟩⟩,⟨⟨(R u31 (R u7 Z725 7) 31),(R (R Z5320 u48 48) u90 90),(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1854,(R Z5894 u80 80),Z1854,Z1854⟩,⟨(R u120 Z2858 120),(R Z6678 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z4094 u48 48),(R Z7472 u80 80),(R Z4094 u48 48),(R Z4094 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4448,Z7727,(R u65 Z62 65)⟩,⟨(R Z1127 u118 118),(R Z5450 u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2186,(R Z6130 u28 28),Z2186,Z2186⟩,⟨Z3321,Z6812,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z333 71),(R Z4947 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5568 u48 48) u93 93) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6318 u80 80),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3569,(R Z6982 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5217,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1754,Z5696,Z1754,Z1754⟩,⟨Z2662,(R Z6494 u28 28),Z2662,Z2662⟩,⟨Z3789,(R Z7250 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5343 u90 90) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1897,(R Z5972 u80 80),Z1897,Z1897⟩,⟨(R u121 Z2950 121),(R Z6717 u18 18),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4226 u48 48),(R (R Z7524 u18 18) u28 28),(R Z4226 u48 48),(R Z4226 u48 48)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4506,(R Z7755 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),Z5483,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,(R Z6176 u80 80),Z2250,Z2250⟩,⟨Z3378,(R Z6845 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4975 u93 93) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u63 (R u31 Z1566 31) 63),Z5609,(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6354 u18 18),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3632,(R Z7058 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R Z650 u93 93),Z5242,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R Z1813 u107 107),(R Z5775 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2694,(R (R Z6550 u28 28) u104 104),Z2694,Z2694⟩,⟨Z3854,(R Z7308 u18 18),Z3854,Z3854⟩⟩,⟨⟨(R u20 Z922 20),(R Z5376 u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1986 7),(R Z6012 u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6740,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4298 u90 90) u117 117),Z7574,(R (R Z4298 u90 90) u117 117),(R (R Z4298 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4376 u93 93),Z7627,(R u1 Z12 1)⟩,⟨Z1032,(R (R Z5408 u90 90) u117 117),Z1032,Z1032⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),Z6054,(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨Z3071,(R Z6765 u18 18),Z3071,Z3071⟩⟩,⟨⟨Z268,(R Z4654 u48 48),Z7822,Z268⟩,⟨(R u121 Z1276 121),(R Z5519 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,Z6232,Z2310,Z2310⟩,⟨Z3456,Z6878,Z3456,Z3456⟩⟩,⟨⟨(R u76 Z470 76),(R Z5023 u107 107),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1689 65),(R Z5636 u48 48),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2596,Z6404,Z2596,Z2596⟩,⟨Z3692,Z7124,Z3692,Z3692⟩⟩,⟨⟨Z703,(R Z5292 u48 48),Z703,Z703⟩,⟨Z1833,(R Z5833 u117 117),Z1833,Z1833⟩,⟨(R Z2744 u61 61),Z6644,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3883,(R (R (R Z7406 u18 18) u80 80) u104 104),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4408 u93 93) u117 117),(R Z7691 u28 28),(R u65 Z29 65)⟩,⟨(R (R Z1102 u18 18) u30 30),Z5435,(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨Z2157,Z6100,Z2157,Z2157⟩,⟨(R u126 Z3199 126),(R Z6793 u18 18),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4923 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1377,(R (R (R Z5552 u48 48) u93 93) u107 107),Z1377,Z1377⟩,⟨(R u62 Z2354 62),Z6278,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3524,Z6925,Z3524,Z3524⟩⟩,⟨⟨(R u76 Z574 76),(R Z5195 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1734 u38 38),(R Z5675 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2643,Z6452,Z2643,Z2643⟩,⟨Z3741,Z7175,Z3741,Z3741⟩⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R Z5325 u90 90),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,⟨Z1864,Z5922,Z1864,Z1864⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z6688 u104 104),(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨(R Z4108 u117 117),(R Z7490 u18 18),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4455 u117 117),(R (R Z7743 u28 28) u104 104),(R u65 Z66 65)⟩,⟨(R u7 Z1135 7),Z5467,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,Z6142,Z2194,Z2194⟩,⟨Z3328,Z6822,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z337 7),Z4953,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1464,(R Z5575 u93 93),Z1464,Z1464⟩,⟨Z2429,(R Z6328 u80 80),Z2429,Z2429⟩,⟨Z3589,(R Z6997 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z606,(R Z5223 u93 93),Z606,Z606⟩,⟨Z1758,(R (R Z5754 u48 48) u107 107),Z1758,Z1758⟩,⟨Z2666,(R Z6514 u104 104),Z2666,Z2666⟩,⟨Z3805,Z7265,Z3805,Z3805⟩⟩,⟨⟨Z859,(R Z5347 u90 90),Z859,Z859⟩,⟨(R u102 Z1955 102),Z5980,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2954 121),(R Z6721 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z4248,(R (R Z7530 u18 18) u28 28),Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4570,(R (R Z7760 u28 28) u104 104),(R u20 Z160 20)⟩,⟨(R u20 Z1187 20),(R Z5489 u48 48),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2279,Z6188,Z2279,Z2279⟩,⟨Z3385,Z6857,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z405 1),(R Z4982 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u31 Z1574 31),(R Z5613 u117 117),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R u57 Z2512 57),(R (R Z6362 u18 18) u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3641,(R Z7069 u80 80),Z3641,Z3641⟩⟩,⟨⟨Z654,(R Z5249 u107 107),Z654,Z654⟩,⟨(R Z1817 u107 107),(R (R Z5796 u48 48) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2700,(R Z6560 u28 28),Z2700,Z2700⟩,⟨Z3861,Z7325,Z3861,Z3861⟩⟩,⟨⟨Z958,(R (R (R Z5383 u48 48) u90 90) u107 107),Z958,Z958⟩,⟨(R u7 Z1993 7),Z6020,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6744,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4308 u90 90),(R Z7590 u28 28),(R Z4308 u90 90),(R Z4308 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4393 u48 48) u93 93),(R Z7648 u28 28),(R u1 Z17 1)⟩,⟨Z1049,(R Z5419 u93 93),Z1049,Z1049⟩,⟨(R u57 Z2093 57),Z6070,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6772,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4665 u48 48),Z7827,(R u102 Z288 102)⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R Z5525 u48 48) u93 93),(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z1314 u18 18) u28 28) u30 30)⟩,⟨(R Z2319 u61 61),(R Z6240 u18 18),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3472,(R Z6887 u18 18),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z481 76),Z5030,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u65 Z1698 65),(R Z5643 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2611 u118 118),(R Z6412 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3712,(R Z7134 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u7 Z710 7),(R Z5303 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1837,(R (R Z5843 u48 48) u117 117),Z1837,Z1837⟩,⟨(R u62 Z2790 62),(R Z6656 u104 104),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨(R Z3947 u48 48),(R Z7437 u80 80),(R Z3947 u48 48),(R Z3947 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4423,(R Z7696 u28 28),(R u65 Z33 65)⟩,⟨Z1108,(R Z5439 u117 117),Z1108,Z1108⟩,⟨Z2162,Z6108,Z2162,Z2162⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6799 u18 18),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),Z4931,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1390 u95 95),(R (R Z5557 u93 93) u107 107),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u126 Z2380 126),Z6292,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3531,(R (R Z6936 u28 28) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z581 76),(R Z5203 u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u102 Z1743 102),Z5681,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2649,Z6472,Z2649,Z2649⟩,⟨Z3775,(R Z7203 u18 18),Z3775,Z3775⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R (R Z5331 u90 90) u93 93) u107 107),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R Z1869 u104 104),Z5954,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u57 Z2939 57),Z6698,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4196,(R Z7499 u18 18),Z4196,Z4196⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4478 u107 107),(R Z7747 u28 28),(R u65 Z70 65)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R Z5473 u107 107),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2207,(R Z6152 u104 104),Z2207,Z2207⟩,⟨Z3352,Z6831,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z341 7),Z4960,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1546 126),Z5588,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6336 u80 80),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3595,Z7032,Z3595,Z3595⟩⟩,⟨⟨Z623,(R Z5229 u93 93),Z623,Z623⟩,⟨Z1770,(R Z5761 u48 48),Z1770,Z1770⟩,⟨Z2674,Z6522,Z2674,Z2674⟩,⟨Z3824,(R Z7285 u104 104),Z3824,Z3824⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5355 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5990 u28 28),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2958 121),Z6729,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4266 u90 90),(R Z7550 u18 18),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4596 u48 48) u107 107),(R Z7764 u28 28),(R Z190 u84 84)⟩,⟨(R u120 Z1217 120),(R Z5495 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u76 Z2283 76),Z6202,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3413,Z6861,Z3413,Z3413⟩⟩,⟨⟨(R u65 Z422 65),Z4986,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1643,(R Z5619 u107 107),Z1643,Z1643⟩,⟨(R u121 Z2541 121),(R Z6376 u18 18),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,(R (R Z7077 u80 80) u104 104),Z3647,Z3647⟩⟩,⟨⟨Z663,Z5256,Z663,Z663⟩,⟨Z1821,(R Z5802 u107 107),Z1821,Z1821⟩,⟨(R u120 Z2709 120),Z6608,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3866,Z7349,Z3866,Z3866⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5388 u90 90) u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),Z6030,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z6748,(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4322,(R Z7594 u28 28),Z4322,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4399 u93 93),(R Z7668 u104 104),(R u65 Z21 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5424 u48 48) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u121 Z2119 121),Z6080,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3119 u128 128),(R Z6780 u80 80),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u102 Z293 102),Z4675,(R Z7843 u104 104),(R u102 Z293 102)⟩,⟨Z1355,(R Z5530 u93 93),Z1355,Z1355⟩,⟨Z2336,Z6252,Z2336,Z2336⟩,⟨Z3503,Z6894,Z3503,Z3503⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5038 u48 48) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5665 u48 48),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2620,Z6428,Z2620,Z2620⟩,⟨Z3718,(R Z7153 u104 104),Z3718,Z3718⟩⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5315 u90 90),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1847,(R Z5858 u117 117),Z1847,Z1847⟩,⟨(R u63 Z2839 63),Z6668,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4082,(R Z7461 u80 80),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4440,Z7714,(R u1 Z39 1)⟩,⟨Z1119,Z5446,Z1119,Z1119⟩,⟨Z2177,(R Z6116 u18 18),Z2177,Z2177⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6807,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4939 u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u76 Z1426 76),(R (R Z5562 u93 93) u117 117),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R Z6304 u80 80),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3563,(R Z6952 u18 18),Z3563,Z3563⟩⟩,⟨⟨(R u76 Z588 76),Z5212,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u102 Z1750 102),(R Z5688 u48 48),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2657,Z6484,Z2657,Z2657⟩,⟨Z3782,Z7220,Z3782,Z3782⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,Z5964,Z1888,Z1888⟩,⟨(R u57 Z2946 57),Z6713,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4207,(R Z7515 u18 18),Z4207,Z4207⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4492,(R Z7751 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R (R Z5477 u107 107) u117 117),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2213,Z6164,Z2213,Z2213⟩,⟨Z3372,(R Z6841 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z361 71),(R Z4966 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5592,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨Z2481,(R Z6344 u80 80),Z2481,Z2481⟩,⟨Z3611,(R Z7048 u104 104),Z3611,Z3611⟩⟩,⟨⟨Z632,Z5235,Z632,Z632⟩,⟨Z1790,(R Z5769 u48 48),Z1790,Z1790⟩,⟨(R u20 Z2681 20),(R Z6538 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3835,(R Z7295 u80 80),Z3835,Z3835⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5359 u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6002,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z2962 121),(R Z6734 u18 18),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4291 u90 90),(R Z7562 u18 18),(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4623 u48 48),(R Z7798 u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1229 u84 84),(R Z5509 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2287 76),(R Z6214 u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3424,Z6866,Z3424,Z3424⟩⟩,⟨⟨(R u65 Z430 65),(R Z4995 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z5625 u48 48),(R (R (R Z1657 u80 80) u95 95) u128 128),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩,⟨Z2560,(R (R Z6384 u18 18) u104 104),Z2560,Z2560⟩,⟨Z3661,(R Z7088 u18 18),Z3661,Z3661⟩⟩,⟨⟨Z685,(R Z5273 u117 117),Z685,Z685⟩,⟨Z1825,(R (R Z5812 u107 107) u117 117),Z1825,Z1825⟩,⟨Z2725,Z6622,Z2725,Z2725⟩,⟨Z3875,(R Z7358 u28 28),Z3875,Z3875⟩⟩,⟨⟨(R u20 Z977 20),(R Z5395 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2022 71),Z6038,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6756,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R Z4344 u48 48),(R Z7607 u104 104),(R Z4344 u48 48),(R Z4344 u48 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4364,Z7622,(R u1 Z6 1)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),(R Z5403 u90 90),(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨(R (R Z2053 u38 38) u56 56),(R Z6048 u18 18),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u121 Z3046 121),Z6761,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4644,Z7812,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1245 57),(R Z5515 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2299,Z6224,Z2299,Z2299⟩,⟨Z3445,(R Z6875 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z460,(R Z5014 u48 48),Z460,Z460⟩,⟨(R u1 Z1668 1),(R Z5632 u48 48),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2585 u18 18),(R Z6396 u18 18),(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3689,Z7103,Z3689,Z3689⟩⟩,⟨⟨(R Z700 u80 80),Z5286,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1830,(R Z5824 u117 117),Z1830,Z1830⟩,⟨Z2738,(R Z6636 u104 104),Z2738,Z2738⟩,⟨Z3880,(R (R Z7399 u18 18) u80 80),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4405 u93 93) u117 117),Z7683,(R u65 Z26 65)⟩,⟨(R (R Z1097 u18 18) u30 30),Z5431,(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨Z2143,Z6092,Z2143,Z2143⟩,⟨(R u62 Z3191 62),(R Z6789 u80 80),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4704,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1370,(R (R Z5547 u93 93) u117 117),Z1370,Z1370⟩,⟨Z2346,Z6268,Z2346,Z2346⟩,⟨Z3519,Z6919,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z522 76),Z5049,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1726,(R Z5672 u107 107),Z1726,Z1726⟩,⟨Z2637,Z6440,Z2637,Z2637⟩,⟨Z3729,(R Z7165 u104 104),Z3729,Z3729⟩⟩,⟨⟨(R u71 Z742 71),(R Z5321 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1858,(R Z5898 u18 18),Z1858,Z1858⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6680 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4095 u48 48),(R (R Z7481 u80 80) u104 104),(R Z4095 u48 48),(R Z4095 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4450,Z7728,(R u65 Z63 65)⟩,⟨(R Z1128 u118 118),Z5452,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2187,(R Z6132 u28 28),Z2187,Z2187⟩,⟨Z3322,(R Z6813 u104 104),Z3322,Z3322⟩⟩,⟨⟨Z334,(R (R Z4948 u90 90) u117 117),Z334,Z334⟩,⟨(R u31 Z1458 31),(R (R Z5570 u48 48) u93 93),(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨Z2401,(R Z6320 u80 80),Z2401,Z2401⟩,⟨Z3570,Z6985,Z3570,Z3570⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5218 u117 117),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u102 Z1755 102),(R Z5698 u117 117),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2663,Z6506,Z2663,Z2663⟩,⟨Z3792,(R (R Z7252 u28 28) u104 104),Z3792,Z3792⟩⟩,⟨⟨(R u65 Z853 65),(R Z5344 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1899 102),(R Z5974 u18 18),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u121 Z2951 121),Z6718,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4228 u48 48),(R (R (R Z7526 u18 18) u28 28) u104 104),(R Z4228 u48 48),(R Z4228 u48 48)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4508,(R Z7756 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5484 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2256,(R Z6178 u18 18),Z2256,Z2256⟩,⟨Z3380,(R Z6846 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z392 1),(R Z4977 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u63 (R u31 Z1568 31) 63),(R Z5610 u48 48),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z6356 u18 18),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3633,Z7061,Z3633,Z3633⟩⟩,⟨⟨(R Z651 u93 93),(R Z5243 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1814,Z5777,Z1814,Z1814⟩,⟨Z2695,(R (R Z6552 u28 28) u104 104),Z2695,Z2695⟩,⟨Z3858,(R Z7309 u18 18),Z3858,Z3858⟩⟩,⟨⟨(R u20 Z926 20),(R Z5377 u90 90),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1987 7),Z6014,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6741,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4299 u90 90) u117 117),Z7575,(R (R Z4299 u90 90) u117 117),(R (R Z4299 u90 90) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4384 u93 93),(R Z7633 u28 28),(R u1 Z14 1)⟩,⟨Z1044,(R Z5410 u90 90),Z1044,Z1044⟩,⟨Z2083,Z6056,Z2083,Z2083⟩,⟨(R Z3092 u64 64),Z6766,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4655 u48 48),(R Z7823 u104 104),(R Z269 u38 38)⟩,⟨(R u121 Z1277 121),(R Z5522 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2313,(R Z6234 u80 80),Z2313,Z2313⟩,⟨Z3469,Z6879,Z3469,Z3469⟩⟩,⟨⟨Z473,(R Z5024 u107 107),Z473,Z473⟩,⟨(R u65 Z1692 65),Z5638,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2602,Z6408,Z2602,Z2602⟩,⟨Z3696,(R Z7130 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5294 u48 48) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1834,(R Z5838 u48 48),Z1834,Z1834⟩,⟨(R Z2745 u61 61),Z6646,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3884,(R (R Z7413 u28 28) u80 80),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4415 u93 93),(R (R Z7692 u28 28) u104 104),(R u65 Z30 65)⟩,⟨Z1103,(R Z5436 u48 48),Z1103,Z1103⟩,⟨Z2159,Z6102,Z2159,Z2159⟩,⟨(R u126 Z3205 126),(R Z6794 u18 18),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4924,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1387,(R (R Z5553 u93 93) u107 107),Z1387,Z1387⟩,⟨(R u62 Z2358 62),Z6280,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3527,(R (R Z6932 u18 18) u80 80),Z3527,Z3527⟩⟩,⟨⟨(R u76 Z575 76),(R Z5196 u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u102 Z1739 102),(R (R Z5676 u107 107) u117 117),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2645,(R Z6454 u28 28),Z2645,Z2645⟩,⟨Z3754,(R Z7178 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z5327 u90 90) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1865 u104 104),Z5930,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6690,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨Z4114,(R (R Z7491 u18 18) u28 28),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4462,(R Z7744 u28 28),(R u65 Z67 65)⟩,⟨(R u31 (R u7 Z1137 7) 31),Z5468,(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨Z2196,Z6144,Z2196,Z2196⟩,⟨Z3337,Z6825,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z338 7),Z4954,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5577 u93 93) u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2431,(R (R Z6330 u80 80) u104 104),Z2431,Z2431⟩,⟨Z3591,(R Z7000 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z609,(R Z5225 u93 93),Z609,Z609⟩,⟨Z1762,(R Z5755 u107 107),Z1762,Z1762⟩,⟨Z2668,(R Z6516 u104 104),Z2668,Z2668⟩,⟨Z3806,(R Z7267 u104 104),Z3806,Z3806⟩⟩,⟨⟨Z897,(R (R Z5348 u90 90) u117 117),Z897,Z897⟩,⟨(R u102 Z1957 102),Z5984,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2955 121),Z6723,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4259 u90 90) u93 93),(R (R Z7541 u18 18) u104 104),(R (R Z4259 u90 90) u93 93),(R (R Z4259 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4571,(R (R Z7761 u28 28) u104 104),(R Z163 u12 12)⟩,⟨(R u20 Z1193 20),(R (R Z5490 u48 48) u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2280,Z6192,Z2280,Z2280⟩,⟨Z3386,(R Z6858 u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z415 65),Z4983,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1606,Z5615,Z1606,Z1606⟩,⟨(R u57 Z2518 57),(R (R Z6364 u18 18) u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3642,(R Z7070 u80 80),Z3642,Z3642⟩⟩,⟨⟨Z657,(R Z5251 u48 48),Z657,Z657⟩,⟨Z1818,(R (R Z5797 u48 48) u107 107),Z1818,Z1818⟩,⟨(R u120 Z2703 120),(R Z6562 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3862,Z7326,Z3862,Z3862⟩⟩,⟨⟨Z961,(R (R Z5384 u90 90) u107 107),Z961,Z961⟩,⟨(R u7 Z1995 7),Z6022,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6745,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4315 u93 93),(R Z7591 u28 28),(R Z4315 u93 93),(R Z4315 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4394 u48 48) u93 93),(R Z7649 u28 28),(R u1 Z18 1)⟩,⟨(R Z1072 u117 117),(R Z5421 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2095 57),Z6072,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3107,Z6773,Z3107,Z3107⟩⟩,⟨⟨(R u102 Z289 102),(R Z4666 u48 48),Z7828,(R u102 Z289 102)⟩,⟨Z1341,(R Z5526 u93 93),Z1341,Z1341⟩,⟨(R Z2320 u61 61),Z6244,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3473,Z6888,Z3473,Z3473⟩⟩,⟨⟨Z484,Z5034,Z484,Z484⟩,⟨(R u65 Z1700 65),Z5645,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2612 u118 118),Z6420,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3713,Z7145,Z3713,Z3713⟩⟩,⟨⟨(R u31 (R u7 Z713 7) 31),Z5305,(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1838,(R Z5845 u48 48),Z1838,Z1838⟩,⟨Z2825,Z6660,Z2825,Z2825⟩,⟨Z4056,(R (R Z7446 u28 28) u80 80),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4424,Z7705,(R u65 Z34 65)⟩,⟨Z1113,Z5441,Z1113,Z1113⟩,⟨Z2164,(R Z6110 u80 80),Z2164,Z2164⟩,⟨(R u63 (R u31 Z3229 31) 63),(R (R Z6801 u18 18) u104 104),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4933 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1391,(R (R Z5559 u48 48) u93 93),Z1391,Z1391⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R Z6294 u18 18) u80 80),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3534,(R Z6939 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u76 Z582 76),(R Z5206 u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u102 Z1744 102),(R Z5683 u117 117),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2651,(R Z6476 u104 104),Z2651,Z2651⟩,⟨Z3776,(R (R Z7205 u18 18) u28 28),Z3776,Z3776⟩⟩,⟨⟨Z811,(R (R Z5332 u90 90) u93 93),Z811,Z811⟩,⟨(R Z1870 u104 104),Z5958,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u57 Z2940 57),Z6704,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4200 u93 93),(R Z7501 u18 18),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4480 u107 107),(R Z7748 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1145 7),(R (R Z5474 u48 48) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2209,Z6154,Z2209,Z2209⟩,⟨Z3353,Z6832,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z342 7),Z4961,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z5589 u107 107),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2451 u127 127),(R Z6338 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3596,Z7037,Z3596,Z3596⟩⟩,⟨⟨Z625,(R Z5230 u93 93),Z625,Z625⟩,⟨Z1773,Z5762,Z1773,Z1773⟩,⟨(R u20 Z2675 20),Z6524,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3825,Z7290,Z3825,Z3825⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5356 u48 48) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5992 u28 28),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2959 121),Z6730,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R (R Z4278 u90 90) u107 107),(R (R Z7557 u18 18) u104 104),(R (R Z4278 u90 90) u107 107),(R (R Z4278 u90 90) u107 107)⟩⟩⟩,⟨⟨⟨Z194,(R Z4602 u107 107),(R Z7765 u28 28),Z194⟩,⟨(R u120 Z1223 120),(R Z5499 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u76 Z2284 76),Z6206,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3415,Z6862,Z3415,Z3415⟩⟩,⟨⟨(R u65 Z424 65),(R Z4987 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z5620 u107 107),(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,⟨(R u121 Z2542 121),(R Z6378 u18 18),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3651,(R Z7082 u18 18),Z3651,Z3651⟩⟩,⟨⟨Z670,(R Z5270 u48 48),Z670,Z670⟩,⟨Z1822,(R (R Z5803 u107 107) u117 117),Z1822,Z1822⟩,⟨(R Z2716 u84 84),(R Z6610 u104 104),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3868,(R Z7354 u28 28),Z3868,Z3868⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5390 u48 48) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2018 71),Z6032,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3021 57),(R Z6750 u18 18),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4334 u107 107),(R Z7595 u28 28),(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4400 u93 93),Z7669,(R u65 Z22 65)⟩,⟨Z1076,(R Z5425 u93 93),Z1076,Z1076⟩,⟨(R u121 Z2126 121),(R Z6082 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3120 u128 128),(R (R Z6783 u28 28) u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z294,(R Z4680 u117 117),(R Z7844 u104 104),Z294⟩,⟨(R u31 Z1358 31),(R (R Z5542 u93 93) u107 107),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2339,(R Z6254 u28 28),Z2339,Z2339⟩,⟨Z3505,(R Z6896 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z515 u12 12),(R Z5040 u48 48),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1706,Z5666,Z1706,Z1706⟩,⟨Z2623,(R Z6432 u104 104),Z2623,Z2623⟩,⟨Z3719,Z7154,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z720 7),(R Z5317 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1848,(R Z5864 u117 117),Z1848,Z1848⟩,⟨(R u63 Z2842 63),Z6672,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4086 u107 107),(R (R Z7463 u80 80) u104 104),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4441 u48 48),Z7716,(R u1 Z40 1)⟩,⟨(R Z1124 u118 118),(R Z5447 u48 48),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2180,Z6120,Z2180,Z2180⟩,⟨Z3317,(R Z6808 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z330 71),(R Z4940 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1427,(R Z5564 u93 93),Z1427,Z1427⟩,⟨(R u126 Z2390 126),(R Z6308 u80 80),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3564,(R (R Z6954 u18 18) u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u76 Z592 76),(R Z5213 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u102 Z1751 102),(R (R Z5689 u48 48) u117 117),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2658,Z6486,Z2658,Z2658⟩,⟨Z3783,Z7224,Z3783,Z3783⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5338 u90 90) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1893 u38 38),Z5966,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2947 57),Z6714,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4216,(R (R Z7517 u18 18) u104 104),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4494,(R Z7752 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5479 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,Z6168,Z2242,Z2242⟩,⟨Z3373,(R Z6842 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z363 71),(R Z4971 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u31 Z1558 31),(R Z5594 u117 117),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6348 u80 80),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3613,(R Z7054 u18 18),Z3613,Z3613⟩⟩,⟨⟨(R Z646 u93 93),Z5237,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1791,(R (R Z5770 u48 48) u117 117),Z1791,Z1791⟩,⟨(R u20 Z2682 20),(R Z6542 u28 28),(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3837,(R (R Z7297 u28 28) u80 80),Z3837,Z3837⟩⟩,⟨⟨Z917,(R Z5361 u90 90),Z917,Z917⟩,⟨Z1977,Z6004,Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z6735,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4294 u90 90),(R Z7563 u18 18),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4624 u48 48),Z7799,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,(R Z5511 u93 93),Z1235,Z1235⟩,⟨(R u76 Z2288 76),(R Z6216 u104 104),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3425,Z6867,Z3425,Z3425⟩⟩,⟨⟨(R u65 Z431 65),Z4996,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1658 u80 80) u128 128),Z5626,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2581,(R Z6386 u18 18),Z2581,Z2581⟩,⟨Z3663,(R (R Z7090 u18 18) u104 104),Z3663,Z3663⟩⟩,⟨⟨Z686,Z5275,Z686,Z686⟩,⟨Z1826,(R Z5817 u48 48),Z1826,Z1826⟩,⟨Z2729,Z6628,Z2729,Z2729⟩,⟨Z3876,Z7370,Z3876,Z3876⟩⟩,⟨⟨(R u20 Z980 20),(R (R Z5397 u48 48) u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u71 Z2023 71),Z6040,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6757,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,⟨Z4352,Z7612,Z4352,Z4352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36552 ok36552)
