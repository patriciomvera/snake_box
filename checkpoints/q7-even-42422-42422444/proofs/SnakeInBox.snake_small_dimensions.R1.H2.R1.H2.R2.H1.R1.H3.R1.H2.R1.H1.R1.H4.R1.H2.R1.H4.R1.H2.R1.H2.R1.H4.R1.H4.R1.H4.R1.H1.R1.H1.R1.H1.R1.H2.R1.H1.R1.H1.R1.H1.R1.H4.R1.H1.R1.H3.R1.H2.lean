import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s28949 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053947873035026472) (lf 90117) (lf 90117)) (node (lf 94569074278532) (lf 1130496975293464602) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912724082885) (lf 882795696850763796) (lf 114912724082885) (lf 114912724082885)) (lf 2023655)) (node (node (lf 1663115) (lf 8633995063081749282874) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 138001461477438) (lf 4228243495) (lf 4228243495)) (node (lf 396363501956268052) (lf 7674755344256643710998) (lf 396363501956268052) (lf 396363501956268052)) (lf 3244303)) (node (node (lf 14161191059) (lf 9150539935839179931724) (lf 14161191059) (lf 14161191059)) (node (lf 12953559227) (lf 7674521149379438624776) (lf 12953559227) (lf 12953559227)) (node (lf 17248821457) (lf 111061680980042) (lf 17248821457) (lf 17248821457)) (lf 3309935)) (node (node (lf 15944663597068) (lf 1130485978969063432) (lf 15944663597068) (lf 15944663597068)) (node (lf 117111747322053) (lf 5534689831825006821388) (lf 117111747322053) (lf 117111747322053)) (node (lf 9224444023324234498218) (lf 909823887658270768) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 7084324427007554584600))) (node (node (node (lf 1335435) (lf 8456454184) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 16443179172) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 8560081965106489327636) (lf 6376005711) (lf 6376005711)) (lf 2056427)) (node (node (lf 6346382602072256233604) (lf 9150639005135377612858) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605737) (lf 138001460691006) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287332377) (lf 7231889373497756303386) (lf 53332287332377) (lf 53332287332377)) (lf 3277083)) (node (node (lf 117108525670533) (lf 14227816532) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691405487) (lf 1044925282631090184) (lf 106115691405487) (lf 106115691405487)) (node (lf 59380406698052) (lf 882806693175001126) (lf 59380406698052) (lf 59380406698052)) (lf 837764092583575559)) (node (node (lf 6375596059) (lf 137997836812296) (lf 6375596059) (lf 6375596059)) (node (lf 1892559) (lf 6272568601973985820684) (lf 1892559) (lf 1892559)) (node (lf 69826438324327) (lf 936859785516154954) (lf 69826438324327) (lf 69826438324327)) (lf 954846690597830680))) (node (node (node (lf 13221568645) (lf 8633913990591875072044) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695816810634) (lf 1130507971215212582) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535523156041) (lf 6272586621870053474326) (lf 44535523156041) (lf 44535523156041)) (lf 69826975227967)) (node (node (lf 1302667) (lf 105561572802624) (lf 1302667) (lf 1302667)) (node (lf 12550824083) (lf 138003608223832) (lf 12550824083) (lf 12550824083)) (node (lf 4501428942933745877066) (lf 909811793030365210) (lf 4501428942933745877066) (lf 4501428942933745877066)) (lf 3244337)) (node (node (lf 48929945346069) (lf 123153758814298) (lf 48929945346069) (lf 48929945346069)) (node (lf 12953575601) (lf 7453277314084833198088) (lf 12953575601) (lf 12953575601)) (node (lf 16040911015) (lf 909818390100131878) (lf 16040911015) (lf 16040911015)) (lf 105562445430848)) (node (node (lf 12953313433) (lf 1130517865075179532) (lf 12953313433) (lf 12953313433)) (node (lf 15638077641) (lf 747674509863337996) (lf 15638077641) (lf 15638077641)) (node (lf 1007735) (lf 7674755369545411149892) (lf 1007735) (lf 1007735)) (lf 7084324429206577840156))) (node (node (node (lf 79791760605864921497911300) (lf 9150638997438796218412) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460010125) (lf 138000118513706) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322158224) (lf 7231889371298733047830) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3318163)) (node (node (lf 11879456909) (lf 109959619231816) (lf 11879456909) (lf 11879456909)) (node (lf 34638576050203) (lf 6272559592575707807752) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451407) (lf 909823892758544432) (lf 69825364451407) (lf 69825364451407)) (lf 3244369)) (node (node (lf 50029725442067) (lf 136354475212896) (lf 50029725442067) (lf 50029725442067)) (node (lf 13624713411) (lf 8560145008904202862600) (lf 13624713411) (lf 13624713411)) (node (lf 16644907238) (lf 7674755355251759988778) (lf 16644907238) (lf 16644907238)) (lf 15436177510)) (node (node (lf 1335331) (lf 1130534358286712852) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385855918090) (lf 6124994653782087483412) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 2056403) (lf 954848889621086236)))) (node (node (node (node (lf 155655) (lf 1053952271081603112) (lf 155655) (lf 155655)) (node (lf 11678310562) (lf 1130507970409906202) (lf 11678310562) (lf 11678310562)) (node (lf 130305886871693) (lf 1071946881200668692) (lf 130305886871693) (lf 130305886871693)) (lf 8121139288)) (node (node (lf 42334217805837) (lf 954865384040333370) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 138002266783818) (lf 11879702695) (lf 11879702695)) (node (lf 134154714497220) (lf 747687708432056346) (lf 134154714497220) (lf 134154714497220)) (lf 3178773)) (node (node (lf 12013756563) (lf 1008918473428697164) (lf 12013756563) (lf 12013756563)) (node (lf 12953559197) (lf 6272586614173472079880) (lf 12953559197) (lf 12953559197)) (node (lf 7181492323) (lf 828755801064947750) (lf 7181492323) (lf 7181492323)) (lf 3219847)) (node (node (lf 50579481198604) (lf 1103473177297993736) (lf 50579481198604) (lf 50579481198604)) (node (lf 954875284611965122) (lf 6272559594774731063308) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1941613) (lf 936845485422542896) (lf 1941613) (lf 1941613)) (lf 7084387477402337886232))) (node (node (node (lf 1597603) (lf 15033172008) (lf 1597603) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 111061681266762) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7449862223) (lf 936849887495585812) (lf 7449862223) (lf 7449862223)) (lf 8188166236)) (node (node (lf 7527046286980775231620) (lf 1116994970625966138) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 91880723694654925561987088) (lf 1130534361105285182) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287234073) (lf 7453277323980437848090) (lf 53332287234073) (lf 53332287234073)) (lf 3227943)) (node (node (lf 954846693886673028) (lf 1008922873220038740) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565935583390) (lf 7010510420318724866056) (lf 105565935583390) (lf 105565935583390)) (node (lf 61029808365607) (lf 999900283486847014) (lf 61029808365607) (lf 61029808365607)) (lf 918836587893719098)) (node (node (lf 1302683) (lf 1130534357481406472) (lf 1302683) (lf 1302683)) (node (lf 57729796874309) (lf 738675010679554060) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503516619794991923246) (lf 114361558040656) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1053925882802683928))) (node (node (node (lf 11074183301) (lf 109962706092076) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131661) (lf 137999850078246) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396576851988690042896) (lf 8781343815899115896854) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 572024230805094462)) (node (node (lf 1695903) (lf 136352327729216) (lf 1695903) (lf 1695903)) (node (lf 7986274327) (lf 1130534363923857512) (lf 7986274327) (lf 7986274327)) (node (lf 6510321755) (lf 765703207124287526) (lf 6510321755) (lf 6510321755)) (lf 3350935)) (node (node (lf 10268893333) (lf 15435874394) (lf 10268893333) (lf 10268893333)) (node (lf 12953559225) (lf 8781442887394336833544) (lf 12953559225) (lf 12953559225)) (node (lf 66527500755045) (lf 1044926379995103270) (lf 66527500755045) (lf 66527500755045)) (lf 1008922874092453972)) (node (node (lf 15100780697) (lf 1130488178797658132) (lf 15100780697) (lf 15100780697)) (node (lf 114912455598217) (lf 792710506137124876) (lf 114912455598217) (lf 114912455598217)) (node (lf 1007699) (lf 8560226106682844512324) (lf 1007699) (lf 1007699)) (lf 94568469331996))) (node (node (node (lf 83572548509828) (lf 7527136375461634375738) (lf 83572548509828) (lf 83572548509828)) (node (lf 8707655931444491223180) (lf 134702523875376) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5704933443) (lf 8781415873493153955862) (lf 5704933443) (lf 5704933443)) (lf 3227913)) (node (node (lf 14026940553) (lf 1035937872303915080) (lf 14026940553) (lf 14026940553)) (node (lf 105016045559987) (lf 7453151213295266594824) (lf 105016045559987) (lf 105016045559987)) (node (lf 12913288357932668928030) (lf 1044931881579905072) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3227993)) (node (node (lf 85232590831888008332066826) (lf 1117021358502264932) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1728707) (lf 8191237149027105013768) (lf 1728707) (lf 1728707)) (node (lf 61030076801099) (lf 936849889374634032) (lf 61030076801099) (lf 61030076801099)) (lf 16644137080)) (node (node (lf 11476967587) (lf 1130496975025029142) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 7453160227091591118868) (lf 927853687049044106) (lf 927853687049044106)) (lf 1728691) (lf 9150593952646429409308)))) (node (node (node (node (lf 548883) (lf 116554273030184) (lf 548883) (lf 548883)) (node (lf 126455515504802) (lf 1130517866014703642) (lf 126455515504802) (lf 126455515504802)) (node (lf 130305886822541) (lf 7674593213570546450452) (lf 130305886822541) (lf 130305886822541)) (lf 1153058410315284664)) (node (node (lf 81000834017453136196747268) (lf 8634085135074296856634) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819226795) (lf 134705074077790) (lf 12819226795) (lf 12819226795)) (node (lf 1827027) (lf 909817295017689114) (lf 1827027) (lf 1827027)) (lf 3162391)) (node (node (lf 1946361877) (lf 1117004865827799116) (lf 1946361877) (lf 1946361877)) (node (lf 4362592315) (lf 7674539163777948139528) (lf 4362592315) (lf 4362592315)) (node (lf 15504007331) (lf 828759099599880230) (lf 15504007331) (lf 15504007331)) (lf 954848892238331932)) (node (node (lf 86322065875085) (lf 1130500272620437512) (lf 86322065875085) (lf 86322065875085)) (node (lf 954875284410613892) (lf 7231790286609372577804) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7315693645) (lf 909831590682116158) (lf 7315693645) (lf 7315693645)) (lf 105563317338136))) (node (node (node (lf 1409359877) (lf 15704342568) (lf 1409359877) (lf 1409359877)) (node (lf 102815948431523) (lf 138003608797278) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040730831) (lf 7453367392674450538516) (lf 16040730831) (lf 16040730831)) (lf 2105589)) (node (node (lf 253963) (lf 116561118134336) (lf 253963) (lf 253963)) (node (lf 106114751783085) (lf 1130534361507938372) (lf 106114751783085) (lf 106114751783085)) (node (lf 12691792317210304249880) (lf 882806692369694746) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3162411)) (node (node (lf 2080579607) (lf 126458065109076) (lf 2080579607) (lf 2080579607)) (node (lf 1581121) (lf 747672310840082440) (lf 1581121) (lf 1581121)) (node (lf 15638257891) (lf 855775194571587622) (lf 15638257891) (lf 15638257891)) (lf 1053944576715079738)) (node (node (lf 10671579287) (lf 1130485979237498892) (lf 10671579287) (lf 10671579287)) (node (lf 57729259970569) (lf 7453178237092054122508) (lf 57729259970569) (lf 57729259970569)) (node (lf 131407411994831) (lf 130854232637528) (lf 131407411994831) (lf 131407411994831)) (lf 8634085116382599184408))) (node (node (node (lf 73735) (lf 954857685714108460) (lf 73735) (lf 73735)) (node (lf 97318390292645) (lf 1130534359494672422) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 101166076837910) (lf 123709085573325) (lf 123709085573325)) (lf 17249018049)) (node (node (lf 1140957193) (lf 112163608428616) (lf 1140957193) (lf 1140957193)) (node (lf 136902151184537) (lf 6493884492663606050824) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510321749) (lf 91270471680038) (lf 6510321749) (lf 6510321749)) (lf 3342661)) (node (node (lf 12416393367) (lf 16643981402) (lf 12416393367) (lf 12416393367)) (node (lf 17248559289) (lf 936849886690279432) (lf 17248559289) (lf 17248559289)) (node (lf 66527500754985) (lf 7453277332776530870314) (lf 66527500754985) (lf 66527500754985)) (lf 737291)) (node (node (lf 12953264273) (lf 138001058529300) (lf 12953264273) (lf 12953264273)) (node (lf 1663051) (lf 101164465717260) (lf 1663051) (lf 1663051)) (node (lf 2056437) (lf 1044949469739286608) (lf 2056437) (lf 2056437)) (lf 837755301054070812))) (node (node (node (lf 109961364504713) (lf 8633941019886220738618) (lf 109961364504713) (lf 109961364504713)) (node (lf 1433647) (lf 909823890007081008) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 855785094336987158) (lf 1728707) (lf 1728707)) (lf 3178765)) (node (node (lf 1204243) (lf 128656283091016) (lf 1204243) (lf 1204243)) (node (lf 105015911276699) (lf 8781316786604770230280) (lf 105015911276699) (lf 105015911276699)) (node (lf 123160269275294) (lf 111063023779914) (lf 123160269275294) (lf 123160269275294)) (lf 3277151)) (node (node (lf 102814874558611) (lf 128658296356966) (lf 102814874558611) (lf 102814874558611)) (node (lf 46734412161093) (lf 909801897425715208) (lf 46734412161093) (lf 46734412161093)) (node (lf 4501501009324950700106) (lf 7453340386469849055280) (lf 4501501009324950700106) (lf 4501501009324950700106)) (lf 136348771008632)) (node (node (lf 12013854883) (lf 1130514567211335702) (lf 12013854883) (lf 12013854883)) (node (lf 1053955576127045770) (lf 6125012668180596998164) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 8523817079) (lf 136349911810076)))) (node (node (node (node (lf 1204357) (lf 123151745499176) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 137999850700838) (lf 57727649128457) (lf 57727649128457)) (node (lf 1062962225558880396) (lf 765693306419363860) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1040507)) (node (node (lf 95118293049477) (lf 1116994970223149114) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040583343) (lf 138004682702958) (lf 16040583343) (lf 16040583343)) (node (lf 2023575) (lf 828753601236353050) (lf 2023575) (lf 2023575)) (lf 3326231)) (node (node (lf 117108257235091) (lf 13691240524) (lf 117108257235091) (lf 117108257235091)) (node (lf 69823350956063) (lf 101166076723208) (lf 69823350956063) (lf 69823350956063)) (node (lf 59930162520133) (lf 7674638259462424887334) (lf 59930162520133) (lf 59930162520133)) (lf 1116978478823964700)) (node (node (lf 846763051944411276) (lf 1130511267736879112) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1695945) (lf 8191020978444014092300) (lf 1695945) (lf 1695945)) (node (lf 15906726061) (lf 909834889216999492) (lf 15906726061) (lf 15906726061)) (lf 900803495069286424))) (node (node (node (lf 4630683653) (lf 1032232) (lf 4630683653) (lf 4630683653)) (node (lf 129205167055019) (lf 1103478676869480486) (lf 129205167055019) (lf 129205167055019)) (node (lf 1827023) (lf 8191264177221939052564) (lf 1827023) (lf 1827023)) (lf 2007229)) (node (node (lf 1187979) (lf 105561572720704) (lf 1187979) (lf 1187979)) (node (lf 97318457409680) (lf 1130534361910591562) (lf 97318457409680) (lf 97318457409680)) (node (lf 52233044189267) (lf 7453340374375221149722) (lf 52233044189267) (lf 52233044189267)) (lf 3309867)) (node (node (lf 10671562903) (lf 14228111444) (lf 10671562903) (lf 10671562903)) (node (lf 106115691421873) (lf 7674611221371986198536) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638257831) (lf 882796792335859750) (lf 15638257831) (lf 15638257831)) (lf 105562445135936)) (node (node (lf 14966841503) (lf 1130500272888872972) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745161) (lf 999889286625738764) (lf 57730333745161) (lf 57730333745161)) (node (lf 1076488969238724782) (lf 7674755366246876266558) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 128653061865496))) (node (node (node (lf 40134926016521) (lf 8634085127377715462188) (lf 40134926016521) (lf 40134926016521)) (node (lf 103915728511141) (lf 1130511270018580522) (lf 103915728511141) (lf 103915728511141)) (node (lf 1008921229322191048) (lf 7453232285785140805654) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3187075)) (node (node (lf 5435957257) (lf 116561655005256) (lf 5435957257) (lf 5435957257)) (node (lf 16644513944) (lf 5534689829625983565832) (lf 16644513944) (lf 16644513944)) (node (lf 6241755165) (lf 909820594223661098) (lf 6241755165) (lf 6241755165)) (lf 3293515)) (node (node (lf 101715094446217) (lf 126458870415456) (lf 101715094446217) (lf 101715094446217)) (node (lf 5033730115) (lf 7231979435594699227144) (lf 5033730115) (lf 5033730115)) (node (lf 66527500509225) (lf 7453340383171314171946) (lf 66527500509225) (lf 66527500509225)) (lf 15033171979)) (node (node (lf 1008911880251736216) (lf 1130517865612050452) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 58829979639883) (lf 909804096448970764) (lf 58829979639883) (lf 58829979639883)) (lf 2056439) (lf 900805694092541980))) (node (node (node (lf 614411) (lf 8633977048683239768122) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 1103509463866605616) (lf 7449485359) (lf 7449485359)) (node (lf 51133264076869) (lf 7453340372176197894166) (lf 51133264076869) (lf 51133264076869)) (lf 3293453)) (node (node (lf 5570256915) (lf 1117002667207360584) (lf 5570256915) (lf 5570256915)) (node (lf 9224227824150620029082) (lf 6272568599774962565128) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332622934104) (lf 909831589339938878) (lf 53332622934104) (lf 53332622934104)) (lf 3162479)) (node (node (lf 837755303000948874) (lf 15704506474) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 97926090784102505085681668) (lf 8191291192222633558024) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407411962059) (lf 7674728336952530599984) (lf 131407411962059) (lf 131407411962059)) (lf 85772107743256)) (node (node (lf 94569074278532) (lf 1103509462121775126) (lf 94569074278532) (lf 94569074278532)) (node (lf 42336231399437) (lf 7453178241490100633620) (lf 42336231399437) (lf 42336231399437)) (lf 1040503) (lf 102260621656104))))) (node (node (node (node (node (lf 155653) (lf 12885426216) (lf 155653) (lf 155653)) (node (lf 11544076420) (lf 1130500273828397082) (lf 11544076420) (lf 11544076420)) (node (lf 130306155323595) (lf 909817294615035924) (lf 130306155323595) (lf 130306155323595)) (lf 2039929)) (node (node (lf 1155085) (lf 112162668904506) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 134703329247300) (lf 7449468967) (lf 7449468967)) (node (lf 414377900465750036) (lf 909809594007109654) (lf 414377900465750036) (lf 414377900465750036)) (lf 3260687)) (node (node (lf 10403111059) (lf 1035940071327088716) (lf 10403111059) (lf 10403111059)) (node (lf 12685107373) (lf 8781325793804024987656) (lf 12685107373) (lf 12685107373)) (node (lf 140752589668560) (lf 1044949473765949520) (lf 140752589668560) (lf 140752589668560)) (lf 3342703)) (node (node (lf 50579481247764) (lf 1130488177992351752) (lf 50579481247764) (lf 50579481247764)) (node (lf 112713432342661) (lf 5682263784414951669772) (lf 112713432342661) (lf 112713432342661)) (node (lf 9224444023324234301610) (lf 8191264192615101841456) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 774702704831594520))) (node (node (node (lf 1597579) (lf 123152013983784) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 16845832356) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 855785094202769428) (lf 7449747535) (lf 7449747535)) (lf 2056379)) (node (node (lf 7526974222789667537028) (lf 1053944575842664506) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055115281) (lf 1130525565012131902) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526426865737) (lf 7453250302382673575962) (lf 66526426865737) (lf 66526426865737)) (lf 3293467)) (node (node (lf 702645114753925252) (lf 1008922871475208276) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 106115691405471) (lf 1071946880395362312) (lf 106115691405471) (lf 106115691405471)) (node (lf 59380608049220) (lf 909828290939273254) (lf 59380608049220) (lf 59380608049220)) (lf 11543085067)) (node (node (lf 4228112407) (lf 1130525561388253192) (lf 4228112407) (lf 4228112407)) (node (lf 126457663258818) (lf 6493929530858903093260) (lf 126457663258818) (lf 126457663258818)) (node (lf 69826438324303) (lf 111063023157322) (lf 69826438324303) (lf 69826438324303)) (lf 8486457120597125791768))) (node (node (node (lf 10000375941) (lf 102266124582956) (lf 10000375941) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 1103492970520854566) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 53331750412365) (lf 6493947550754970746902) (lf 53331750412365) (lf 53331750412365)) (lf 69826975096895)) (node (node (lf 1433739) (lf 126456722931776) (lf 1433739) (lf 1433739)) (node (lf 102266595197074) (lf 134705744511064) (lf 102266595197074) (lf 102266595197074)) (node (lf 4501428942933745877018) (lf 8191264180520473935898) (lf 4501428942933745877018) (lf 4501428942933745877018)) (lf 3309873)) (node (node (lf 48929945346057) (lf 128649974808666) (lf 48929945346057) (lf 48929945346057)) (node (lf 141300197744817) (lf 7674638242969750470664) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577781927) (lf 8560199068592405823526) (lf 16577781927) (lf 16577781927)) (lf 918844284475113544)) (node (node (lf 15100797081) (lf 1130525561656688652) (lf 15100797081) (lf 15100797081)) (node (lf 14027399305) (lf 7453250294686092181516) (lf 14027399305) (lf 14027399305)) (node (lf 974947) (lf 909834882774548548) (lf 974947) (lf 974947)) (lf 7527046286976412385308))) (node (node (node (lf 79791760605869319544422404) (lf 1053936879261270060) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 1130525563669954602) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229187940496) (lf 7453250300183650320406) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3350935)) (node (node (lf 14026940557) (lf 1008916274405441608) (lf 14026940557) (lf 14026940557)) (node (lf 67074370527274) (lf 6493920521460625080328) (lf 67074370527274) (lf 67074370527274)) (node (lf 69825364451359) (lf 936845490522816560) (lf 69825364451359) (lf 69825364451359)) (lf 3293521)) (node (node (lf 50031738724379) (lf 15033417824) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161584323) (lf 7453367386077380771848) (lf 14161584323) (lf 14161584323)) (node (lf 15638249672) (lf 909820589123387434) (lf 15638249672) (lf 15638249672)) (lf 15704342539)) (node (node (lf 2886000675) (lf 1130488178931875862) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 6272568606372032331796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2056371) (lf 8634031075386093895708)))) (node (node (node (node (lf 548871) (lf 13422362664) (lf 548871) (lf 548871)) (node (lf 126455515504802) (lf 1130511268944838682) (lf 126455515504802) (lf 126455515504802)) (node (lf 130306155323589) (lf 6494001592850987663380) (lf 130306155323589) (lf 130306155323589)) (lf 141303956185273)) (node (node (lf 80999653353768227677749252) (lf 1053944574500356154) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 134704134553680) (lf 12819243183) (lf 12819243183)) (node (lf 134154714497172) (lf 765702106941571098) (lf 134154714497172) (lf 134154714497172)) (lf 3195157)) (node (node (lf 14161240211) (lf 8634085144969901506636) (lf 14161240211) (lf 14161240211)) (node (lf 12684992669) (lf 6493947543058389352456) (lf 12684992669) (lf 12684992669)) (node (lf 6913024067) (lf 7453250308979743342630) (lf 6913024067) (lf 6913024067)) (lf 837753102903230488)) (node (node (lf 10537361557) (lf 1130494775062216712) (lf 10537361557) (lf 10537361557)) (node (lf 7822338331541218279556) (lf 6493920523659648335884) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742821) (lf 8560226095687728234544) (lf 7315742821) (lf 7315742821)) (lf 8633913979596758794264))) (node (node (node (lf 873787397950750852) (lf 126450683117608) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 90068884532267569981440010) (lf 138002266619978) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448523) (lf 101165002588180) (lf 14027448523) (lf 14027448523)) (lf 2105595)) (node (node (lf 253969) (lf 109964048269376) (lf 253969) (lf 253969)) (node (lf 11215841098488869093392) (lf 1130514570298343492) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 66526963769369) (lf 7674638252865355120666) (lf 66526963769369) (lf 66526963769369)) (lf 3260711)) (node (node (lf 954848892909928580) (lf 1053958868151599188) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864796144299262110) (lf 7231871349203642138632) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 65428391780391) (lf 1044936279760633894) (lf 65428391780391) (lf 65428391780391)) (lf 954865381221548043)) (node (node (lf 1302679) (lf 1103463281961631756) (lf 1302679) (lf 1302679)) (node (lf 44535120437257) (lf 6125012663782550487052) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538449985582) (lf 1044949475108126800) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 10201284632))) (node (node (node (lf 13221666949) (lf 918828888023990316) (lf 13221666949) (lf 13221666949)) (node (lf 26391299309580) (lf 1130525563401519142) (lf 26391299309580) (lf 26391299309580)) (node (lf 12396644407632502292496) (lf 747687708163620886) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 572024230804963390)) (node (node (lf 1695919) (lf 12885934144) (lf 1695919) (lf 1695919)) (node (lf 7919353894) (lf 5460866824533992112136) (lf 7919353894) (lf 7919353894)) (node (lf 6241869909) (lf 792724804888559654) (lf 6241869909) (lf 6241869909)) (lf 3178821)) (node (node (lf 84122774184073) (lf 15704342618) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559217) (lf 855785093397463048) (lf 12953559217) (lf 12953559217)) (node (lf 57731273498697) (lf 1071947978161979430) (lf 57731273498697) (lf 57731273498697)) (lf 116557561708628)) (node (node (lf 12953297041) (lf 1130494775867523092) (lf 12953297041) (lf 12953297041)) (node (lf 128106595131529) (lf 855785093665898508) (lf 128106595131529) (lf 128106595131529)) (node (lf 811091) (lf 8781587035567761784900) (lf 811091) (lf 811091)) (lf 7084387479601361141788))) (node (node (node (lf 900803498022609028) (lf 7822284280641524072506) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8707709976289488486540) (lf 138001058758704) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1745107) (lf 7453277321781414592534) (lf 1745107) (lf 1745107)) (lf 3260681)) (node (node (lf 1450129) (lf 13422592072) (lf 1450129) (lf 1450129)) (node (lf 105016045559979) (lf 7674512142180183867400) (lf 105016045559979) (lf 105016045559979)) (node (lf 12913288357382577569822) (lf 1071953479344177200) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3277145)) (node (node (lf 85232590957989897477251082) (lf 16643981412) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1859779) (lf 8560172030501967134728) (lf 1859779) (lf 1859779)) (node (lf 61030076801067) (lf 101166881636400) (lf 61030076801067) (lf 61030076801067)) (lf 1032199)) (node (node (lf 12013838499) (lf 1130500273559961622) (lf 12013838499) (lf 12013838499)) (node (lf 8634004080183119200394) (lf 7674521155976508391444) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9224480056518695862450) (lf 126454307012636)))) (node (node (node (node (lf 548899) (lf 1008922871206674472) (lf 548899) (lf 548899)) (node (lf 26940786663433) (lf 137999044771866) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062963875027697860) (lf 747678907909849108) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1121531563521933496)) (node (node (lf 112709673787525) (lf 123157785346106) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040452267) (lf 138003608961118) (lf 16040452267) (lf 16040452267)) (node (lf 1728663) (lf 936838892781961242) (lf 1728663) (lf 1728663)) (lf 3211543)) (node (node (lf 5704458261) (lf 126457528238156) (lf 5704458261) (lf 5704458261)) (node (lf 69823350956091) (lf 8781343808202534502408) (lf 69823350956091) (lf 69823350956091)) (node (lf 15772442819) (lf 7010555472807673069606) (lf 15772442819) (lf 15772442819)) (lf 85771235835932)) (node (node (lf 10537312397) (lf 134702523547656) (lf 10537312397) (lf 10537312397)) (node (lf 954875284611965060) (lf 7453151215494289850380) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 7315693613) (lf 936853188446388286) (lf 7315693613) (lf 7315693613)) (lf 864774699795087384))) (node (node (node (lf 4630585349) (lf 1117021358502264872) (lf 4630585349) (lf 4630585349)) (node (lf 129204227498147) (lf 134705745002600) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695947) (lf 7674728321559367811092) (lf 1695947) (lf 1695947)) (lf 2105581)) (node (node (lf 647199) (lf 9150539929242110165056) (lf 647199) (lf 647199)) (node (lf 106114751766673) (lf 1130517869235929162) (lf 106114751766673) (lf 106114751766673)) (node (lf 12691900403601361141784) (lf 909828290133966874) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3195179)) (node (node (lf 2080563219) (lf 128657088397396) (lf 2080563219) (lf 2080563219)) (node (lf 4362584112) (lf 6494019600652427411464) (lf 4362584112) (lf 4362584112)) (node (lf 16040927463) (lf 8560145025396877279270) (lf 16040927463) (lf 16040927463)) (lf 12482723847)) (node (node (lf 12819095707) (lf 137999716286476) (lf 12819095707) (lf 12819095707)) (node (lf 57730333810761) (lf 8781343810401557757964) (lf 57730333810761) (lf 57730333810761)) (node (lf 131407411994799) (lf 1071984267011932264) (lf 131407411994799) (lf 131407411994799)) (lf 123155503644696))) (node (node (node (lf 188423) (lf 8634031084182186917932) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 1130500274902138922) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556937) (lf 909817294749253654) (lf 123709085556937) (lf 123709085556937)) (lf 17248821441)) (node (node (lf 3288473613) (lf 9150503904843137646664) (lf 3288473613) (lf 3288473613)) (node (lf 12886417560) (lf 7453115184498247565320) (lf 12886417560) (lf 12886417560)) (node (lf 6510321741) (lf 1044926384021766182) (lf 6510321741) (lf 6510321741)) (lf 3162443)) (node (node (lf 101715094462601) (lf 1032282) (lf 101715094462601) (lf 101715094462601)) (node (lf 17248559281) (lf 101164197281800) (lf 17248559281) (lf 17248559281)) (node (lf 66527500738633) (lf 909828291207708714) (lf 66527500738633) (lf 66527500738633)) (lf 136348770959450)) (node (node (lf 15101075609) (lf 1130507970007253012) (lf 15101075609) (lf 15101075609)) (node (lf 50033081294923) (lf 7453340366678639755276) (lf 50033081294923) (lf 50033081294923)) (lf 2007267) (lf 105563585773596))) (node (node (node (lf 106507) (lf 105565599039546) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 1130514568956166192) (lf 3288719403) (lf 3288719403)) (node (lf 1728659) (lf 909828289865531414) (lf 1728659) (lf 1728659)) (lf 3195149)) (node (node (lf 1543675923) (lf 1053952272424058952) (lf 1543675923) (lf 1543675923)) (node (lf 105015911211163) (lf 5682272789415183171592) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 114361558663248) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 6862900449933387776138) (lf 136354877866086) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55530505183301) (lf 8191264170624869285896) (lf 55530505183301) (lf 55530505183301)) (node (lf 4501501009324950700074) (lf 855780692129726512) (lf 4501501009324950700074) (lf 4501501009324950700074)) (lf 702645111464624152)) (node (node (lf 15235080355) (lf 1130517865746268182) (lf 15235080355) (lf 15235080355)) (node (lf 1679437) (lf 6272586620770541846548) (lf 1679437) (lf 1679437)) (lf 8121147495) (lf 10470015004)))) (node (node (node (node (lf 1335429) (lf 128649974726696) (lf 1335429) (lf 1335429)) (node (lf 57177826205734) (lf 138000119136298) (lf 57177826205734) (lf 57177826205734)) (node (lf 1062963875027648652) (lf 7453277320681902964756) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1007723)) (node (node (lf 112710479093893) (lf 102263037919290) (lf 112710479093893) (lf 112710479093893)) (node (lf 8781505959783715651750) (lf 1130511271360757822) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135254830104726) (lf 7453232287984164061210) (lf 135254830104726) (lf 135254830104726)) (lf 3162395)) (node (node (lf 117108525670547) (lf 1117004866230616140) (lf 117108525670547) (lf 117108525670547)) (node (lf 8523341883) (lf 882795696045457416) (lf 8523341883) (lf 8523341883)) (node (lf 486445941139456068) (lf 792724799788285990) (lf 486445941139456068) (lf 486445941139456068)) (lf 1138728)) (node (node (lf 1302559) (lf 1103492968507588616) (lf 1302559) (lf 1302559)) (node (lf 15503843529) (lf 8559955859918876213260) (lf 15503843529) (lf 15503843529)) (node (lf 15906480301) (lf 936856486981271620) (lf 15906480301) (lf 15906480301)) (lf 8633977029991542095896))) (node (node (node (lf 9463472261) (lf 7379535393577343860780) (lf 9463472261) (lf 9463472261)) (node (lf 129205167022243) (lf 1130500274633703462) (lf 129205167022243) (lf 129205167022243)) (node (lf 1958095) (lf 8781559987581718446100) (lf 1958095) (lf 1958095)) (lf 1941693)) (node (node (lf 1302673) (lf 123158187999296) (lf 1302673) (lf 1302673)) (node (lf 105564995960976) (lf 1130525566220091472) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232909905947) (lf 855768597501820954) (lf 52232909905947) (lf 52232909905947)) (lf 3326251)) (node (node (lf 86871620378770) (lf 1117009264277127252) (lf 86871620378770) (lf 86871620378770)) (node (lf 12953575613) (lf 828759097586614280) (lf 12953575613) (lf 12953575613)) (node (lf 16040911075) (lf 8191237165519779430438) (lf 16040911075) (lf 16040911075)) (lf 12885426183)) (node (node (lf 10671595673) (lf 134702523580428) (lf 10671595673) (lf 10671595673)) (node (lf 14027399365) (lf 828753600296828940) (lf 14027399365) (lf 14027399365)) (node (lf 131407344681134) (lf 909831584239665214) (lf 131407344681134) (lf 131407344681134)) (lf 1053925884144992280))) (node (node (node (lf 40134926082057) (lf 123156845821996) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390243469) (lf 1103492970789290026) (lf 97318390243469) (lf 97318390243469)) (node (lf 8265082710607389065360) (lf 7674593214670058078230) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3195139)) (node (node (lf 5436219409) (lf 9150539933640156676168) (lf 5436219409) (lf 5436219409)) (node (lf 136352328261784) (lf 5682263782215928414216) (lf 136352328261784) (lf 136352328261784)) (node (lf 1826911) (lf 101166882258992) (lf 1826911) (lf 1826911)) (lf 3342667)) (node (node (lf 12416393353) (lf 128657893703776) (lf 12416393353) (lf 12416393353)) (node (lf 5570650179) (lf 7453340364479616499720) (lf 5570650179) (lf 5570650179)) (node (lf 13282196222757367775272) (lf 7453367404769078444074) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 819211)) (node (node (lf 1008911880251736208) (lf 1130525562193559572) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 58829979607107) (lf 8560199054298754662412) (lf 58829979607107) (lf 58829979607107)) (lf 2023651) (lf 109961632350236))) (node (node (node (lf 1155211) (lf 109963645616186) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 1130531061630828592) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 855766398478565398) (lf 48933972254741) (lf 48933972254741)) (lf 3326221)) (node (node (lf 10134659219) (lf 8265096220299510841420) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 7010438362724686807048) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345490641) (lf 999903581887512638) (lf 141302345490641) (lf 141302345490641)) (lf 3244399)) (node (node (lf 837756402512576650) (lf 16644030584) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 97926681115941660810297348) (lf 8560226073697495678984) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 131407411962027) (lf 882802289893998640) (lf 131407411962027) (lf 131407411962027)) (lf 702645113209454616)) (node (node (lf 11544076450) (lf 1130534358420930582) (lf 11544076450) (lf 11544076450)) (node (lf 51132727140421) (lf 747687708029403156) (lf 51132727140421) (lf 51132727140421)) (lf 974951) (lf 1053944574500093992))))) (node (node (node (node (node (lf 286725) (lf 105561572507688) (lf 286725) (lf 286725)) (node (lf 6912548903) (lf 134702523695130) (lf 6912548903) (lf 6912548903)) (node (lf 114912724082829) (lf 936838892379308052) (lf 114912724082829) (lf 114912724082829)) (lf 66528373178456)) (node (node (lf 42334217707533) (lf 8634031091878768312378) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449600047) (lf 134703731900490) (lf 7449600047) (lf 7449600047)) (node (lf 414379549934518292) (lf 8191264178321450680342) (lf 414379549934518292) (lf 414379549934518292)) (lf 3293455)) (node (node (lf 12013723795) (lf 1053954470105006156) (lf 12013723795) (lf 12013723795)) (node (lf 12685107357) (lf 738675010411118600) (lf 12685107357) (lf 12685107357)) (node (lf 6913040483) (lf 127554355527768) (lf 6913040483) (lf 6913040483)) (lf 3252619)) (node (node (lf 50579481247756) (lf 134701181370376) (lf 50579481247756) (lf 50579481247756)) (node (lf 117111478853765) (lf 738671712144621580) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224435015574619766954) (lf 8560199074089963962416) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 8633850929201975492632))) (node (node (node (lf 1335443) (lf 1035951066443415592) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 138001461313598) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989323) (lf 882806691967041556) (lf 6375989323) (lf 6375989323)) (lf 1007725)) (node (node (lf 7527046280383705464964) (lf 136351925076026) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416605713) (lf 1103509464806129726) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972287513) (lf 7674611231267590848538) (lf 48933972287513) (lf 48933972287513)) (lf 3162407)) (node (node (lf 7822122132367603810436) (lf 8486511196778003169364) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 864796144299262110) (lf 6494001586253917896712) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1892455) (lf 936849888703545382) (lf 1892455) (lf 1892455)) (lf 11543863340)) (node (node (lf 6375596055) (lf 1103509461182251016) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 7453160222693544607756) (lf 1646665) (lf 1646665)) (node (lf 69826438291535) (lf 1044946176573243466) (lf 69826438291535) (lf 69826438291535)) (lf 8634031073187070640152))) (node (node (node (lf 11074117765) (lf 837764097147093036) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 1130514568285077542) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 53331750395977) (lf 7453178242589612261398) (lf 53331750395977) (lf 53331750395977)) (lf 69826438225983)) (node (node (lf 1695883) (lf 128655746220096) (lf 1695883) (lf 1695883)) (node (lf 4228177943) (lf 138004682096728) (lf 4228177943) (lf 4228177943)) (node (lf 4501428942933745811482) (lf 8781559990880253329434) (lf 4501428942933745811482) (lf 4501428942933745811482)) (lf 3162431)) (node (node (lf 48929945329673) (lf 819290) (lf 48929945329673) (lf 48929945329673)) (node (lf 17248559295) (lf 792708307113869320) (lf 17248559295) (lf 17248559295)) (node (lf 9076870068535266394278) (lf 936839987864404006) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 112159514902604)) (node (node (lf 10537345169) (lf 1130534357749841932) (lf 10537345169) (lf 10537345169)) (node (lf 15638012041) (lf 7453277316283856453644) (lf 15638012041) (lf 15638012041)) (node (lf 974931) (lf 936856480538820676) (lf 974931) (lf 974931)) (lf 7822194192156302082076))) (node (node (node (lf 79791760605869320014209030) (lf 136350985551916) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 6936768500368374268044) (lf 1130531061228175402) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 7674611229068567592982) (lf 1728595) (lf 1728595)) (lf 3178761)) (node (node (lf 1187977) (lf 8634085142770878251080) (lf 1187977) (lf 1187977)) (node (lf 67074370527258) (lf 7010429355525432049672) (lf 67074370527258) (lf 67074370527258)) (node (lf 12913153249393756454942) (lf 96768029818928) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3342673)) (node (node (lf 50031738740763) (lf 15435874404) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235326147) (lf 7674728314962298044424) (lf 15235326147) (lf 15235326147)) (node (lf 16644907208) (lf 855785096081817648) (lf 16644907208) (lf 16644907208)) (lf 15704612970)) (node (node (lf 6644129827) (lf 137999716368406) (lf 6644129827) (lf 6644129827)) (node (lf 129206509478091) (lf 7010438369321756573716) (lf 129206509478091) (lf 129206509478091)) (lf 1859795) (lf 116558702215196)))) (node (node (node (node (lf 286731) (lf 13690830888) (lf 286731) (lf 286731)) (node (lf 15436406946) (lf 1103492969715548186) (lf 15436406946) (lf 15436406946)) (node (lf 114912724033677) (lf 828753600833699860) (lf 114912724033677) (lf 114912724033677)) (lf 1153058410315284712)) (node (node (lf 81000833945388945089052676) (lf 12482986042) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 138002669437008) (lf 16040468655) (lf 16040468655)) (node (lf 1098995421161226388) (lf 792723704705843226) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227925)) (node (node (lf 7748434236364146507923) (lf 9150593979034708475980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864795044787617948) (lf 7231817306008113594376) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15772475619) (lf 7674611237864660615206) (lf 15772475619) (lf 15772475619)) (lf 10201686040)) (node (node (lf 10537361549) (lf 1130496974085505032) (lf 10537361549) (lf 10537361549)) (node (lf 918844288368394372) (lf 828743704692031500) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315742797) (lf 8781587024572645507120) (lf 7315742797) (lf 7315742797)) (lf 837753102030815256))) (node (node (node (lf 1089541) (lf 819240) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 138002669273168) (lf 102816082665643) (lf 102816082665643)) (node (lf 1712335) (lf 7453340371076686266388) (lf 1712335) (lf 1712335)) (lf 2056429)) (node (node (lf 385041) (lf 112163071557696) (lf 385041) (lf 385041)) (node (lf 11215908654132681342992) (lf 1130525565414785092) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 66526426767385) (lf 792718202718519322) (lf 66526426767385) (lf 66526426767385)) (lf 3309863)) (node (node (lf 954848893111279748) (lf 14227898452) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 105565935485086) (lf 7453232278088559411208) (lf 105565935485086) (lf 105565935485086)) (node (lf 4353927054535982596134) (lf 1071957877524906022) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 102260621656075)) (node (node (lf 1564831) (lf 666609718919331852) (lf 1564831) (lf 1564831)) (node (lf 57730333745221) (lf 6272586616372495335436) (lf 57730333745221) (lf 57730333745221)) (node (lf 13503584176538181550126) (lf 1071971072872398928) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 83571340165144))) (node (node (node (lf 13221798021) (lf 8486421102795223040044) (lf 13221798021) (lf 13221798021)) (node (lf 59376648142860) (lf 1103509463195516966) (lf 59376648142860) (lf 59376648142860)) (node (lf 12396644407632502259728) (lf 765702106673135638) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 572024230268092478)) (node (node (lf 927837191354318986) (lf 1116998269160849472) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 7919353878) (lf 5534653800828964536328) (lf 7919353878) (lf 7919353878)) (node (lf 6241869901) (lf 101166211170342) (lf 6241869901) (lf 6241869901)) (lf 3195205)) (node (node (lf 101715094462613) (lf 1117021358502264922) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953526449) (lf 882806691161735176) (lf 12953526449) (lf 12953526449)) (node (lf 57731273498665) (lf 8781695105466144456742) (lf 57731273498665) (lf 57731273498665)) (lf 123154631229530)) (node (node (lf 15100780689) (lf 1130496974890811412) (lf 15100780689) (lf 15100780689)) (node (lf 128107132035209) (lf 909828289194442764) (lf 128107132035209) (lf 128107132035209)) (node (lf 67078128943186) (lf 1044942872669519940) (lf 67078128943186) (lf 67078128943186)) (lf 8486340029205837201436))) (node (node (node (lf 109960827576452) (lf 864793389076840506) (lf 109960827576452) (lf 109960827576452)) (node (lf 8707709974640019669132) (lf 1130507971886301232) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14295916739) (lf 7674638250666331865110) (lf 14295916739) (lf 14295916739)) (lf 3293449)) (node (node (lf 1712273) (lf 1117002666804543560) (lf 1712273) (lf 1712273)) (node (lf 103916399648923) (lf 666607517547266056) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101321423) (lf 104465954013246) (lf 15101321423) (lf 15101321423)) (lf 3342681)) (node (node (lf 85232590957989897410068490) (lf 1032292) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14161633475) (lf 8781532959386884407304) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 1044936280431722544) (lf 61030076604459) (lf 61030076604459)) (lf 1032203)) (node (node (lf 15235063971) (lf 138001058545686) (lf 15235063971) (lf 15235063971)) (node (lf 1053955576194228362) (lf 675621313871790100) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 2040053) (lf 1035913684658733084)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14227767336) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 1130525562596212762) (lf 57727649128487) (lf 57727649128487)) (node (lf 936861435992506508) (lf 8560036929110215540756) (lf 936861435992506508) (lf 936861435992506508)) (lf 1153058410180968632)) (node (node (lf 95118293082253) (lf 1008908579568877626) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 134705745166440) (lf 12819226791) (lf 12819226791)) (node (lf 2023647) (lf 90170288963610) (lf 2023647) (lf 2023647)) (lf 3227927)) (node (node (lf 5704491029) (lf 128656551526476) (lf 5704491029) (lf 5704491029)) (node (lf 4362592287) (lf 747687707224096776) (lf 4362592287) (lf 4362592287)) (node (lf 15772442787) (lf 7231916401692590342182) (lf 15772442787) (lf 15772442787)) (lf 1008892087766876188)) (node (node (lf 12684861589) (lf 138001058430984) (lf 12684861589) (lf 12684861589)) (node (lf 1646787) (lf 7674512144379207122956) (lf 1646787) (lf 1646787)) (node (lf 7315497005) (lf 104465953390654) (lf 7315497005) (lf 7315497005)) (lf 7822320290746845429784))) (node (node (node (lf 1409392645) (lf 128651317035048) (lf 1409392645) (lf 1409392645)) (node (lf 129205167038635) (lf 138004682539118) (lf 129205167038635) (lf 129205167038635)) (node (lf 14966972619) (lf 7674755343157132083220) (lf 14966972619) (lf 14966972619)) (lf 2105533)) (node (node (lf 647215) (lf 954868682575216704) (lf 647215) (lf 647215)) (node (lf 864788446912544912) (lf 138002265997386) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12691900407449987383320) (lf 936849887898239002) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3244331)) (node (node (lf 10256524826167014998022) (lf 1053958869493825620) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 532542) (lf 828755799051681800) (lf 532542) (lf 532542)) (node (lf 131407277777063) (lf 7453367402570055188518) (lf 131407277777063) (lf 131407277777063)) (lf 12483387450)) (node (node (lf 14966579355) (lf 1130494775330652172) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 855774098549620748) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407344877774) (lf 7674728344649111994430) (lf 131407344877774) (lf 131407344877774)) (lf 1053925882802765848))) (node (node (node (lf 319495) (lf 116559775957036) (lf 319495) (lf 319495)) (node (lf 103915460059301) (lf 138001058709546) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724066449) (lf 999889287296827414) (lf 114912724066449) (lf 114912724066449)) (lf 141303889002688)) (node (node (lf 5435957261) (lf 8265096218100487585864) (lf 5435957261) (lf 5435957261)) (node (lf 16644571321) (lf 7674476113383164837896) (lf 16644571321) (lf 16644571321)) (node (lf 6510321693) (lf 1071947981786038310) (lf 6510321693) (lf 6510321693)) (lf 3195211)) (node (node (lf 10268876937) (lf 15033204832) (lf 10268876937) (lf 10268876937)) (node (lf 9445602264933595545776) (lf 1044936277747367944) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 66527500738601) (lf 936849888971980842) (lf 66527500738601) (lf 66527500738601)) (lf 8456454151)) (node (node (lf 864778000343957648) (lf 1103492969312894996) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 50032947060803) (lf 855760900920426508) (lf 50032947060803) (lf 50032947060803)) (lf 2007251) (lf 864776898818342940))) (node (node (node (lf 221195) (lf 9150449853951027707962) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 1130517867491098672) (lf 3288719399) (lf 3288719399)) (node (lf 1744981) (lf 936849887629803542) (lf 1744981) (lf 1744981)) (lf 3244301)) (node (node (lf 1812111379) (lf 136352864600136) (lf 1812111379) (lf 1812111379)) (node (lf 102816351084699) (lf 738672811387830280) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332690018385) (lf 12349374552) (lf 53332690018385) (lf 53332690018385)) (lf 3342687)) (node (node (lf 711654513434574986) (lf 15436071014) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 55531042054213) (lf 8781559980984648679432) (lf 55531042054213) (lf 55531042054213)) (node (lf 4501492001575335968810) (lf 8560145030894435418160) (lf 4501492001575335968810) (lf 4501492001575335968810)) (lf 8486204919017992585240)) (node (node (lf 12013887651) (lf 137998776336406) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921925) (lf 6493947549655459119124) (lf 44535388921925) (lf 44535388921925)) (lf 991351) (lf 11543085096)))) (node (node (node (node (lf 1597573) (lf 737320) (lf 1597573) (lf 1597573)) (node (lf 57177356419080) (lf 134701986906160) (lf 57177356419080) (lf 57177356419080)) (node (lf 1695823) (lf 7674638249566820237332) (lf 1695823) (lf 1695823)) (lf 1007707)) (node (node (lf 112711552835717) (lf 1035930177333149754) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 1130514569895690302) (lf 1450033) (lf 1450033)) (node (lf 53332287332425) (lf 7674593216869081333786) (lf 53332287332425) (lf 53332287332425)) (lf 3195163)) (node (node (lf 117108525703317) (lf 116554944168020) (lf 117108525703317) (lf 117108525703317)) (node (lf 8523341855) (lf 909817293809729544) (lf 8523341855) (lf 8523341855)) (node (lf 59380608049250) (lf 8781442903887011250214) (lf 59380608049250) (lf 59380608049250)) (lf 136348770959400)) (node (node (lf 2080595991) (lf 1130514566271811592) (lf 2080595991) (lf 2080595991)) (node (lf 1892553) (lf 8781316788803793485836) (lf 1892553) (lf 1892553)) (node (lf 130307833036972) (lf 107764488273988) (lf 130307833036972) (lf 130307833036972)) (lf 109961363914776))) (node (node (node (lf 10000343173) (lf 7527109346167288709164) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 134702523793446) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 16040845519) (lf 1071938082557329428) (lf 16040845519) (lf 16040845519)) (lf 1153058959936815292)) (node (node (lf 1433745) (lf 1008911878103760960) (lf 1433745) (lf 1433745)) (node (lf 105564995944592) (lf 1103509466014089296) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909840411) (lf 7674728324857902694426) (lf 52232909840411) (lf 52232909840411)) (lf 3178801)) (node (node (lf 1253401) (lf 1053965465221333082) (lf 1253401) (lf 1253401)) (node (lf 106115691389105) (lf 7010555456314998652936) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007335) (lf 8781532975879558823974) (lf 15504007335) (lf 15504007335)) (lf 12885426187)) (node (node (lf 12953313437) (lf 1130507969470382092) (lf 12953313437) (lf 12953313437)) (node (lf 15638012101) (lf 7453232280287582666764) (lf 15638012101) (lf 15638012101)) (node (lf 131407076245678) (lf 936853182003937342) (lf 131407076245678) (lf 131407076245678)) (lf 136349643374616))) (node (node (node (lf 79790579942186610048679940) (lf 11543543852) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915728511117) (lf 1130514568553513002) (lf 103915728511117) (lf 103915728511117)) (node (lf 941365585509941392) (lf 747680007421476886) (lf 941365585509941392) (lf 941365585509941392)) (lf 3219847)) (node (node (lf 9731940489) (lf 1053952271081750600) (lf 9731940489) (lf 9731940489)) (node (lf 136352328261784) (lf 738671711876186120) (lf 136352328261784) (lf 136352328261784)) (node (lf 69825498701915) (lf 855780697230000176) (lf 69825498701915) (lf 69825498701915)) (lf 3178833)) (node (node (lf 828746454143238280) (lf 9150639026026098540640) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 6644392003) (lf 7674701293364533772296) (lf 6644392003) (lf 6644392003)) (node (lf 136904835915977) (lf 7674728333653995716650) (lf 136904835915977) (lf 136904835915977)) (lf 1138788)) (node (node (lf 1008911880251703440) (lf 1103509461987557396) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 99739700883462732043010058) (lf 8781559983183671934988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023603) (lf 9150485866255372320796))) (node (node (node (lf 1269899) (lf 918836584605384762) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 1130534360165761072) (lf 4228243499) (lf 4228243499)) (node (lf 414379549934633028) (lf 7453367393773962166294) (lf 414379549934633028) (lf 414379549934633028)) (lf 3162383)) (node (node (lf 10403094675) (lf 8486457149184428113996) (lf 10403094675) (lf 10403094675)) (node (lf 9224218816401005428890) (lf 7231799291609604079624) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101321425) (lf 909834887874822212) (lf 15101321425) (lf 15101321425)) (lf 3260783)) (node (node (lf 1286173) (lf 1130480481410842632) (lf 1286173) (lf 1286173)) (node (lf 117111478853827) (lf 8781587002582412951560) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407411765419) (lf 8191237171017337569328) (lf 131407411765419) (lf 131407411765419)) (lf 83569594925080)) (node (node (lf 94569074278532) (lf 137999716401178) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928820162629) (lf 765702106538917908) (lf 59928820162629) (lf 59928820162629)) (lf 16712130791) (lf 12482723880))))) (node (node (node (node (node (lf 548869) (lf 1008916274136809512) (lf 548869) (lf 548869)) (node (lf 88859811084653856798556166) (lf 138001058578458) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 90169886310420) (lf 112713566560397) (lf 112713566560397)) (lf 8121139304)) (node (node (lf 42334217674757) (lf 116560715481146) (lf 42334217674757) (lf 42334217674757)) (node (lf 11879702699) (lf 111063023444042) (lf 11879702699) (lf 11879702699)) (node (lf 117112149942421) (lf 936831191771381782) (lf 117112149942421) (lf 117112149942421)) (lf 3326223)) (node (node (lf 14161207443) (lf 112158642487372) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 6125012661583527231496) (lf 12953559213) (lf 12953559213)) (node (lf 7181475939) (lf 1071984265669754984) (lf 7181475939) (lf 7181475939)) (lf 3187075)) (node (node (lf 414347110381682700) (lf 137999716253704) (lf 414347110381682700) (lf 414347110381682700)) (node (lf 117111747289221) (lf 6124985642184786214924) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224444022773874507946) (lf 8781560002974881234992) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 94568200896536))) (node (node (node (lf 1597587) (lf 1053965465221333032) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 134703731736650) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731147) (lf 909828289731313684) (lf 7449731147) (lf 7449731147)) (lf 893021)) (node (node (lf 7527046286980976582794) (lf 12483280954) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416572945) (lf 1130531062570352702) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526426865689) (lf 765696604954247194) (lf 66526426865689) (lf 66526426865689)) (lf 3211559)) (node (node (lf 954848893111279762) (lf 123159530176596) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 105565935583406) (lf 828753600028393480) (lf 105565935583406) (lf 105565935583406)) (node (lf 61029942616103) (lf 101166210547750) (lf 61029942616103) (lf 61029942616103)) (lf 864793392365174842)) (node (node (lf 6375858207) (lf 1130531058946473992) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852101) (lf 8781325796003048243212) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503584176538450182190) (lf 1071967774337515594) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 116558433779736))) (node (node (node (lf 13221601413) (lf 105564659515436) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 1130517866820010022) (lf 1417261) (lf 1417261)) (node (lf 101553310987325458780586000) (lf 693636811892932630) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 572024230805094494)) (node (node (lf 1433759) (lf 1053947874377547840) (lf 1433759) (lf 1433759)) (node (lf 7986470935) (lf 1130534363252768862) (lf 7986470935) (lf 7986470935)) (node (lf 4501419935184131276826) (lf 8781587012478017601562) (lf 4501419935184131276826) (lf 4501419935184131276826)) (lf 3277119)) (node (node (lf 48380189507592) (lf 136347495727194) (lf 48380189507592) (lf 48380189507592)) (node (lf 106115557171377) (lf 8560081958509419560968) (lf 106115557171377) (lf 106115557171377)) (node (lf 1908841) (lf 8781587019075087368230) (lf 1908841) (lf 1908841)) (lf 116557561413716)) (node (node (lf 12953297049) (lf 1130485979774369812) (lf 12953297049) (lf 12953297049)) (node (lf 128107132035269) (lf 7674638245168773726220) (lf 128107132035269) (lf 128107132035269)) (node (lf 1007715) (lf 8191291225207982391364) (lf 1007715) (lf 1007715)) (lf 774704903854850076))) (node (node (node (lf 110511187370117) (lf 11543756844) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488486564) (lf 1130534359763107882) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107603027) (lf 765694405930991638) (lf 6107603027) (lf 6107603027)) (lf 3211529)) (node (node (lf 11879456905) (lf 123158724870216) (lf 11879456905) (lf 11879456905)) (node (lf 67074169061402) (lf 7231790284410349322248) (lf 67074169061402) (lf 67074169061402)) (node (lf 105785658228184424664121374) (lf 999895885306118192) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178841)) (node (node (lf 85231410240267290920763402) (lf 15704342628) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1663171) (lf 882780299661443080) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 909828291610361904) (lf 1925227) (lf 1925227)) (lf 16643981323)) (node (node (lf 11208532131) (lf 1130494776001740822) (lf 11208532131) (lf 11208532131)) (node (lf 129206375243971) (lf 7231799298206673846292) (lf 129206375243971) (lf 129206375243971)) (lf 1859763) (lf 123155772080156)))) (node (node (node (node (lf 286739) (lf 1117004865827602472) (lf 286739) (lf 286739)) (node (lf 15436464295) (lf 1130514567479771162) (lf 15436464295) (lf 15436464295)) (node (lf 130306155323533) (lf 7453232284685629177876) (lf 130306155323533) (lf 130306155323533)) (lf 9445854497302812360888)) (node (node (lf 81000834017446539126980612) (lf 102263037837370) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 16443179096) (lf 11745452199) (lf 11745452199)) (node (lf 134154714382484) (lf 882795697253416986) (lf 134154714382484) (lf 134154714382484)) (lf 3326229)) (node (node (lf 1220629) (lf 13691027532) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 7453178234893030866952) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 765703202024013862) (lf 15504007363) (lf 15504007363)) (lf 864776899690758172)) (node (node (lf 12684861595) (lf 1103478674856214536) (lf 12684861595) (lf 12684861595)) (node (lf 954873085387358340) (lf 7010429357724455305228) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742765) (lf 1044931877553242160) (lf 7315742765) (lf 7315742765)) (lf 8633941001194523066392))) (node (node (node (lf 872488965) (lf 15435874344) (lf 872488965) (lf 872488965)) (node (lf 129204361732267) (lf 16443015256) (lf 129204361732267) (lf 129204361732267)) (node (lf 14966989007) (lf 855765298966937620) (lf 14966989007) (lf 14966989007)) (lf 2056381)) (node (node (lf 647185) (lf 8634031095177303195712) (lf 647185) (lf 647185)) (node (lf 11215908654132681310224) (lf 1103509465208782916) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12691900407449987481672) (lf 855785094605422618) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3326247)) (node (node (lf 1237015) (lf 1117009263874310228) (lf 1237015) (lf 1237015)) (node (lf 105015844126878) (lf 7674593206973476683784) (lf 105015844126878) (lf 105015844126878)) (node (lf 531481937547378726) (lf 7453340380972290916390) (lf 531481937547378726) (lf 531481937547378726)) (lf 102263910252602)) (node (node (lf 1826975) (lf 1130484879725854732) (lf 1826975) (lf 1826975)) (node (lf 48933166948361) (lf 6493947545257412608012) (lf 48933166948361) (lf 48933166948361)) (node (lf 110621361574202983892762670) (lf 127555697705048) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 8486511163792654336024))) (node (node (node (lf 7231862348606289805445) (lf 954857685043019820) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59376849494028) (lf 1130531060959739942) (lf 59376849494028) (lf 59376849494028)) (node (lf 114912858317001) (lf 792723704437407766) (lf 114912858317001) (lf 114912858317001)) (lf 17249018081)) (node (node (lf 1187857) (lf 7822338331533634011208) (lf 1187857) (lf 1187857)) (node (lf 7919157270) (lf 5682227753418909384712) (lf 7919157270) (lf 7919157270)) (node (lf 6241869853) (lf 909818395200405542) (lf 6241869853) (lf 6241869853)) (lf 3260741)) (node (node (lf 10268893321) (lf 128651317035098) (lf 10268893321) (lf 10268893321)) (node (lf 141300197695665) (lf 909828288926007304) (lf 141300197695665) (lf 141300197695665)) (node (lf 66527500755017) (lf 828759099868315690) (lf 66527500755017) (lf 66527500755017)) (lf 128652189450330)) (node (node (lf 15101075613) (lf 1130500273425743892) (lf 15101075613) (lf 15101075613)) (node (lf 1044949476249731208) (lf 936849886958714892) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2023669) (lf 1071964470836396100) (lf 2023669) (lf 2023669)) (lf 102265050841116))) (node (node (node (lf 109961364447364) (lf 864793389747929146) (lf 109961364447364) (lf 109961364447364)) (node (lf 8707709976289488437388) (lf 1103492971191943216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916691) (lf 792716003695263766) (lf 14295916691) (lf 14295916691)) (lf 3326217)) (node (node (lf 14027202705) (lf 126457259802696) (lf 14027202705) (lf 14027202705)) (node (lf 105015911276715) (lf 8559955857719852957704) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101321375) (lf 107764488896580) (lf 15101321375) (lf 15101321375)) (lf 3211615)) (node (node (lf 102815008792731) (lf 136347898544228) (lf 102815008792731) (lf 102815008792731)) (node (lf 1613893) (lf 7674755336560062316552) (lf 1613893) (lf 1613893)) (node (lf 58830516477995) (lf 1071957878195994672) (lf 58830516477995) (lf 58830516477995)) (lf 1138814)) (node (node (lf 11476983971) (lf 1130507970141470742) (lf 11476983971) (lf 11476983971)) (node (lf 1053954476615417994) (lf 8781325800401094754324) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 2007253) (lf 1053928083168247836)))) (node (node (node (node (lf 1138821) (lf 116556688949288) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 1130534358689366042) (lf 57727112241161) (lf 57727112241161)) (node (lf 1062963875027697804) (lf 7453250299084138692628) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2056315)) (node (node (lf 112711552868493) (lf 12483067962) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 138004280049768) (lf 16040452263) (lf 16040452263)) (node (lf 1826967) (lf 1071946881603321882) (lf 1826967) (lf 1826967)) (lf 3277079)) (node (node (lf 83418980732527781374738436) (lf 136353133035596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 8523358271) (lf 792723703497883656) (lf 8523358271) (lf 8523358271)) (node (lf 1053968771877191842) (lf 7453277330577507614758) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 10469212171)) (node (node (lf 12684861581) (lf 1130507969201946632) (lf 12684861581) (lf 12684861581)) (node (lf 15503794371) (lf 666609716570521612) (lf 15503794371) (lf 15503794371)) (node (lf 15906726093) (lf 999903583229689918) (lf 15906726093) (lf 15906726093)) (lf 8265042148516679974936))) (node (node (node (lf 4630618117) (lf 16643981352) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649251) (lf 1130496976098770982) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040714443) (lf 909808494495481876) (lf 16040714443) (lf 16040714443)) (lf 2007277)) (node (node (lf 81605370723245044590002182) (lf 12885639232) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995961004) (lf 1130525565817438282) (lf 105564995961004) (lf 105564995961004)) (node (lf 103972048137830297449857048) (lf 101165405241370) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (lf 3260715)) (node (node (lf 10268893331) (lf 136353669906516) (lf 10268893331) (lf 10268893331)) (node (lf 532528) (lf 7453250292487068925960) (lf 532528) (lf 532528)) (node (lf 16577798375) (lf 7674728331454972461094) (lf 16577798375) (lf 16577798375)) (lf 102263910547514)) (node (node (lf 12819095703) (lf 1130496974353940492) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874249) (lf 909817294078165004) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407344877742) (lf 882809986475393086) (lf 131407344877742) (lf 131407344877742)) (lf 10201366552))) (node (node (node (lf 1122313) (lf 94566456442924) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 1130507971483648042) (lf 95119232770189) (lf 95119232770189)) (node (lf 123709085556881) (lf 828753600967917590) (lf 123709085556881) (lf 123709085556881)) (lf 3162371)) (node (node (lf 3288473609) (lf 954873078876897352) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261784) (lf 8781280757807751200776) (lf 136352328261784) (lf 136352328261784)) (node (lf 6241820701) (lf 855777398695116842) (lf 6241820701) (lf 6241820701)) (lf 3244363)) (node (node (lf 12416393365) (lf 1117015860944076896) (lf 12416393365) (lf 12416393365)) (node (lf 1597507) (lf 1071957875511640072) (lf 1597507) (lf 1597507)) (node (lf 57731139051561) (lf 101166478983210) (lf 57731139051561) (lf 57731139051561)) (lf 9329164378)) (node (node (lf 1008893188419813520) (lf 1130514567077117972) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 58829979623499) (lf 7674755338759085572108) (lf 58829979623499) (lf 58829979623499)) (lf 2007219) (lf 8265042150715703230492))) (node (node (node (lf 352267) (lf 900822186095870010) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 1130525564072607792) (lf 4228259887) (lf 4228259887)) (node (lf 51132995625029) (lf 999900282413105174) (lf 51132995625029) (lf 51132995625029)) (lf 3260685)) (node (node (lf 1812127763) (lf 13422805064) (lf 1812127763) (lf 1812127763)) (node (lf 9224227824150620029098) (lf 6124994647185017716744) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555800657) (lf 127555698196584) (lf 53332555800657) (lf 53332555800657)) (lf 3342697)) (node (node (lf 837756402579759242) (lf 136355146301546) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 55531042086981) (lf 936823495189987336) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407546245347) (lf 7453367408067613327408) (lf 131407546245347) (lf 131407546245347)) (lf 8633778871607937433624)) (node (node (lf 15235113123) (lf 1130525562327777302) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 828747003763834900) (lf 44535388921869) (lf 44535388921869)) (lf 8523800679) (lf 864793387331960872)))) (node (node (node (node (lf 1204363) (lf 136347495645224) (lf 1204363) (lf 1204363)) (node (lf 57177826205704) (lf 138000521789488) (lf 57177826205704) (lf 57177826205704)) (node (lf 5436465227) (lf 792714904183635988) (lf 5436465227) (lf 5436465227)) (lf 1007675)) (node (node (lf 112711552966797) (lf 128655343566906) (lf 112711552966797) (lf 112711552966797)) (node (lf 26941189365801) (lf 1130517868430622782) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769429) (lf 747682206444732442) (lf 66526963769429) (lf 66526963769429)) (lf 3244315)) (node (node (lf 117108257235077) (lf 1053958868151517268) (lf 117108257235077) (lf 117108257235077)) (node (lf 96114251527134608856825886) (lf 90169081004040) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 57181383442500) (lf 855785095410728998) (lf 57181383442500) (lf 57181383442500)) (lf 8456044555)) (node (node (lf 4228112411) (lf 1130517864806744072) (lf 4228112411) (lf 4228112411)) (node (lf 1892547) (lf 6124994649384040972300) (lf 1892547) (lf 1892547)) (node (lf 1957999) (lf 999906881764573252) (lf 1957999) (lf 1957999)) (lf 112160387203096))) (node (node (node (lf 11074084997) (lf 837764094731173932) (lf 11074084997) (lf 11074084997)) (node (lf 8633859947400709554314) (lf 138001058676774) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 6125012669280108625942) (lf 1712209) (lf 1712209)) (lf 69826975227999)) (node (node (lf 1695889) (lf 12885721152) (lf 1695889) (lf 1695889)) (node (lf 12550824099) (lf 1130534362313244752) (lf 12550824099) (lf 12550824099)) (node (lf 50033349713947) (lf 7674755346455666966554) (lf 50033349713947) (lf 50033349713947)) (lf 3211569)) (node (node (lf 13745439023113) (lf 15033172058) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575609) (lf 7231916385199915925512) (lf 12953575609) (lf 12953575609)) (node (lf 16577847527) (lf 7674755353052736733222) (lf 16577847527) (lf 16577847527)) (lf 12886040640)) (node (node (lf 15100797085) (lf 1130514566540247052) (lf 15100797085) (lf 15100797085)) (node (lf 13490495625) (lf 7674593209172499939340) (lf 13490495625) (lf 13490495625)) (node (lf 1076488969238724782) (lf 8781695118660283990078) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 10469310492))) (node (node (node (lf 79791760533807327459983364) (lf 128654404042796) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 130304007577741) (lf 1130517867088445482) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322190992) (lf 8781397859094644441110) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3252619)) (node (node (lf 1187981) (lf 13422510152) (lf 1187981) (lf 1187981)) (node (lf 1531963) (lf 6124985639985762959368) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 882802294994272304) (lf 69825498701855) (lf 69825498701855)) (lf 3211601)) (node (node (lf 1269787) (lf 1053965466563592288) (lf 1269787) (lf 1269787)) (node (lf 1614019) (lf 855758701897170952) (lf 1614019) (lf 1614019)) (node (lf 136355080093896) (lf 882798991359115306) (lf 136355080093896) (lf 136355080093896)) (lf 15435874315)) (node (node (lf 1008911880117485712) (lf 1130531059751780372) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 99740291179273090748661770) (lf 738672812193136660) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2056419) (lf 8486421093999130017820))) (node (node (node (lf 1400971) (lf 8486421110491804434490) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 134702926594110) (lf 7449468971) (lf 7449468971)) (node (lf 414379549934632980) (lf 8781532967083465801750) (lf 414379549934632980) (lf 414379549934632980)) (lf 3211535)) (node (node (lf 12013707411) (lf 116561923440716) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 7453160220494521352200) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248821471) (lf 936859784173977674) (lf 17248821471) (lf 17248821471)) (lf 3285391)) (node (node (lf 15944730714125) (lf 1130484879457419272) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111747289283) (lf 1044909887320686600) (lf 117111747289283) (lf 117111747289283)) (node (lf 9224444023324234498250) (lf 7674755358550294872112) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 10200875032)) (node (node (lf 11074289796) (lf 1130494776270176282) (lf 11074289796) (lf 11074289796)) (node (lf 44535388872717) (lf 792723704303190036) (lf 44535388872717) (lf 44535388872717)) (lf 2040055) (lf 102263037575208))))))
set_option maxRecDepth 524288 in
private def p28949 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b0c0128019038e072c0fc806904d6265c1228213051e29027b4c3c108b93d9e24589349ecb1a1405b4e0394123a144f748c78662231c18b8e029c6f1ac471b82a89ec318843118f609ec71884311889e9ec3231c4384f5f8c42188c420831b10c5231e31083110636231a7aec22b0d6a1c143548ef31eb714942da4f59953a109c5544f5780fa18843118243048200940638e689eab07841214f5383523b0a742c1b11d09064603e862303213d4603e8623005e00c44de89d3032303f40c881789e9f037c73e468b8d161c243334a97952e1fd27a6ca010ada283a54bcec91d1228fc10982151446265454b80e5007e3d2e1e2806c9e9303940a780689be737cc4c14f4782ca138c50a4f458c4210f42dd4f438862033278ac4251e293d060d9832e9e7f037477d4f3d85323cee31085ba9e73188c16883269cef0a6473b4f37836e04ea79ac0c90b753cce20e85ba9e63056c19f80e503a938e67208e389e5f089c75ac0b71d6a1aca50dc7070d6126ce50d89b29e5b03740344f2b8c423ca67208a5c8cb3015413c80b70cfa196435e8623064e3c9e19882ae9e4b1c143544f2381ae034c4be4f218426261a50dc24914353c7e38286689e3b1884720899c9e1701541098f0a9e37014c09a4f198ada291278bc621084e3c567208a449e27036c05b4f1181920cba787c6211c813c3622981dc9dc71acc77182aa9c5b00f47164f0b80620172784c7090ce53c1e74082aa9e0b036c6f48a469dff125c55d4ef9892e270a74cc0e31ce70114050465f80f239cc02a849714c6188c0d0865f1d3139ce06780db01ae034c52f898d1dfe26da32fc1b7092e298c25e81a100f2015474282470cba02dc06780db01ae034c52f898d136e3bec1e18ef88cbb091c03c80550c4619fc340865d0cbe1a7436a86a9040e003c0098e73065e05a41ee80c302fa0fcc04480a7136d3c0e03b805503c63bcc11386a71e031c243594eff829e00ec74a4efd80aa3bca71cca45133a3bcc06b8e389df701ec01d80a09df33bdc0a7806a9def18bc01d803d03313a462158e908cc702dc33186869deb1a0405b4ef383c6081a748c07b0c423a42778c02504893bbe14882449ddb188c193833f14d53bae31084271dd339045394e8580fa3a12773ce41141d383601f8e0c9dcb036c21182ac8d871b0c211899e9dc71c2435f4ee181023b7e21580cc9dbb1c1434a46c384f23b64156c0b70d0a0ab4330c6610d853b6e03a807714013b6606d80d7133d3b5e500819d13d139f603d81931cf93b5638386909d53014c7544ed3827a01a2768c05d1cff02dc73f86649d9f0a541044ecd8dfe1a82765c62110613b2614a8e769d8f188c19e83269d8b0a441974e999d060cc419346a59d321a92761c18d1d5d3b0632c869102693afe38386a49d7b1c2434e4eb98c5e18b4311862104d609bc03f82911d713aee1378eb983d2091275bc0b70d3a3ad6384867e9d6706b43118eb185160d041954eaf8c463ab603e81769d571964332805c9d5303dc753c0b71d4b1a04751c65f0d2a04d2750c623065d3a7e0d98e689d3b03ec09d4e9b8d223a6638386649d2f1c243454e95878601aa749c3f307b93a2e311862100fe3a2a748c40507d9387e0408e1e9d1f19843564e8d8d5a02dc33086849d0b188c7424e8b85220902101ce89153107ee0fd801b04053a263118e87867e0c9a742c10302f53a0e1548e81816e1af473fc7070cf939f602180a09cf718842128e799c822ae273bc623065e06e40db8e758bc237da739c6231ce302ec05e832e9cdf0a54736c1e704110f2602083c89cd703940344e698c46399e03e817a86530e8c21c849a864f0ca406383269ccb17bc1c084889cc707c40f985ea9cc317b472fc55d0c19397626a84f89cb7058c0c14e598be2394272bce230055395602281fc8c9717e43254e538bde11ac08e848a9ca318643254e4f840a0b2a726c025004e145a231c2910479116622c80bf08c5392e2fc8317059539260f581e91c6909560f482550479391e24b84910219391607380689c8703fc0914df986ce37e2720c08108660d9c1f84e3f829203ec09146158c9e185271ec123004a07fa71dc64f0ac938e615586a51c6f1c1c35e42fd8c460c0c17e4e358c460bf2719c5ff0c251b1638386c49c630c1c31e4e2f8c020e8a716c0e502aa01aa715c6ff0d2d38a62198e27874614de29885370bd53896062802a9c4707ac0f685ea9c43180421983a29c3f10d41f84e1d8bfe183270dce1b0b36165c290850710bd386e2cd885c9c3303940d5814f03a9385e21e80cc9c2b176c2f2849a9c2717f4309444b883e112a708c0e50356053c0eb4e0f81ca077e0ad8068824b052407d812483b3077c05d81d89c1b0f340364e0b89fa382621784609c0f0aec702c0c703b5380e310862311453806073806c9bff0f2c0364dfd81d60d3415d4dfb851a16f26fcc08108660fa26fbc5d9093537d6280863c89f713ec31e4df3933a12f44d14df18ca618f26f7c49b0c0237b26f2c08106c237926f6c42d077637ae1af83a2879303a41e4806c9bd306bc27e842f09e1379e21683c307453796200842b07d1378e2fa84ab0c113786185863c9bbf0c2431e4ddd8b3618f26edc5410421376626484c29baf042c0ba4dd5852e08226e9c5f50c1111be236846f005508460f7828f0421) (q (ReplayFast.packedGroup 6 0x68403a8ab920160b1c54e82950516401480642c7897a14a452e900b04e202f47ae8ab9097639ec0d080751cea014430b86210c460b8432288a30ad640641448a7301ae02dc34186ff0d8e1bc418f833115120b1c7f5815103ba13cc27450199eba12f455c86450a5229741708e750c4629141628feb151205443c6813b01f62ad40a289d68a533d7473d80750342402c1388051097a0a1c53980d7016e19f4383866501861e94522821315720a4454e86450a52405c2928ded155600cc03083af1569405e05b86850de61c042d6500581ae401280ac0ed0199404e1a68a88a01f02fc15d45299eba12f455c84bb1cf6068403a8ab301b2402c2948a5d201e2a7414a828b201b2914539852b84261962294ce7b00ea068455980d900a209c405b86850de61c040618ab90c2e0a443d28a9d148a19142d6852b0a521732805c4bd1eba39d4311900b14ba40341978a9ca0171884311807f2015403e25e900d95720b843228623114d402e12281e914553d763108e411eb93f7e78f86b49ebb403c7ef807500a2188455b900b0862404c138828d052e0a641498a7714962a8c53180d703c6084c0cf900d07b23d72806c43100a218848065013a002402e8078ab700ea01443108abb01b2107c80580cb04e20a3414b8299052629dc5258aa314c6084c0f1819f2019400e31086232005403e80584bd03423f7c03a86211c82403a808c0d701a226e2807c293052e0a3413880cb00a229745398a4501ae084c0f186210c4616d42928e8d09c2229a7facff5016d40367ad8e8ca0171884804c43b0b7540167598a729fff18bc31686210c4601fc1208245019a07a47ff4fdf9fbe402414c90051545402673a8623200a0cbc551500188623cea7efcfdf20020a647f050018c4240047ef84bd1cea188c54e900785320cba802c6210c460b84531807f0526400e1228a3183d228c2800c4370b753ff614c85ba9fbf12f4310862305c23f7c03f8293048a07a47fe8a2a9fff038c1374ffd8c4601fc3108293048a00a421b83f09ff709c42dd4ff98c423fde14985ba9feb1a0478f80609fe7096c72a4ff193f62aa407b82e102d93fbe4f789f11fdb0f6c7eb4fa38c8a3e8a320c687016d12fe17081e58c2e1884311856d097e228c115864103c93fae4fb84bd13e13fa656384bd1cf13f9e4fd842713e13e967bc8fa51fc53f967f2827d04fe3e945544fe59ef2295c7d28f9e9fc73cac2138a669fbb3e7c7ee4e798c4239e27f0c6211546390425e8a9c9fbf3cac25e8a629fbb295c13f8aa889d719142754fdb827e04d27ecc1771e9a285a7ebc56d07c53e7e13e8f9e9d8f3b1c5494fd59e3e1b820f2c1e50b993e963108fa487b709f41708011002605b41ed822a858f0b1c2e64fd38cfa02da7e8cfa704ee295a7e7c621084a3b9a7e6c53314f53f2e31084251f93390454e4fc79f8e0a0c1428a409f8f29441408aa89f8b390455b4fc3848e0aaa7e0c645097a13aa7dfc56d111539d60d581af1ce93a367468206944729547bb8a229f7b031c2dd4fbb8ada295a7dcc3a3074a01827dbc1af14293ed63118311062e223a45cc62311720c6c4364fb38192031c79d4fb19e3e1b0273fce7f00c93ebe028805f1d833b043324fad875e2a827d5c3b515413ea65338f7714693ca6310807700f23ca27d3c27d04e629b27d2c5410b7d3e8e2b68ab6832300bc01889b50322272a7d0c05100660ec402f4f158c423c527cfc28514cd39ee2148e7a9f3b02ec7cdc0c705753e6653682c513d53e5e1a6825b05793e5646388709f271a141128f918de61ae27c7cf8f142d3dde0f48f769f1f0b845334f8d83d209aa7c5c287146d3e2607d8f369f0f01ec310862304a609027c2c28d0b753e0e0c98e3e9f03011412b8f7f83d207e27bec67f016d3dee52982e114d93de603f87a49eef1884311807f04a2090a7bac05101a2022c02f8f739e3e19d27b7c2e104493dae145832a9ecf01dc1124f61828a050c4e34f5f85420cda765c2a1118939ae317862d0c42188c137826d050e09123d2c6210c461e924e8c6ff0d6d273e07582ba9393089c04588a18d721bcc33c489181c2096c15a47e380f6038412d8e728cc7198c37247a583de0a3c12247778eee044408987e28eef1e9408a87768fdf0a241044177912205dc4638f610c5e18b43f789c91d0a06a47348ec3138e00944d782c513a2272c1a68209051e273c4e6826b04923d7a3f7cf6302ee0c6c44885d10c4217847b381771ec6231c7b0889106361fbc08988a08fdf174431085e1038e1fbc2458115126937de2ec85e102a2126a509c43909e122464488e851ee922460bb88c71ec20c3c317862b1122284c0ab8354942722440a489e302ee0b144ff887913f922467b181771122278c4508a13130600f47354a138286284a450c62106361eea448c0fb035604ea43cc2891cd905de7658f731ede380c5048a8102ee0b4c1a68f6a82ef188c3108731025e3dd44e98df702ee17442f08aa10916221423d8a9b10f2072444848798ba2176431586210c46127c24e88a110f20ef43064df7825e17846fb4f758bc203f47348df7836a37da7b5ca6d1ed628927b7ce891ede288a7b9c61705c93dc62f886069edf281c0d68eb31d3e3b0c01280191d7207e27b6c2271d473a8c35a4f6b80fa18bc31686210c460a740d4817b02ee) (ReplayFast.packedGroup 6 0x1884210841f1f89139e73f87fb1f8e18847208075033e014405b867f0e121b540b086230cb20ed451184e705c2223c8238ac489cf1a0c37f86f10cfe1c2436a819f02c201d42738fa8944701d40cf8051016e1a0c37f86f10cfe1c2434e8161002205b417090371f5119663108e410cfe1c2436a869d0cfa1c1c332819f02c201d4028862314464114170888f02d605b40be800300be04f432c90479fae411a32cce750cb22a62822c6211c8219fc38486d502c201d47d4904f2089288e33f87090d3a19f43838665033e058403a8e7500a2001c008805f02da05a409e82e102fa288c32cc0eb0cb1413e3228952a09b014405b867d0e0e199403080051d1939fe0b0807500a2185c31080c50196107473f8aa30342390421d8a9d1f8e14a405b867d0cfe1c1c38486710daa412c003835b06ba413452b856d129e18fe31f85cca09b188431184bf048226f412383f7011d412e7eb83dd14ae0fdc25f89bca09318847208a9d02c201d4028862d06ae001c008835900c205a454d821702fa2a9c51283bd009a1f8c20b838ca08f191455b44e7887e18b4822864509ce11141ee89071e5612fc20b5045956e298c1ee84bf07ee270a73fc05102c210ec20e8075033e3f1c05b90030d061bfc3788e7f076a067c20e903789d62b02801c67f0e121acc34e819f00ea39e47d483db206d39fe73f9002a06f19fc38486d50d3a067c20e80bf018a058403a8e791f520f7417083f307ea0fdc0b58ab1138a05f402380a2a007188472086830dfe1bc433f87090daa058431190031f520b841cc8876a007067c20e80cb018a058403a84eb20062adc7eb8a629cff19fc384869d0cfa1c1c332819f017e058403a8e7500a2001c008805f02da05a409e82e102fa288c32cc34d03a914ae51b84bf136907964de84bf14ad05860b081e50a56035c06c90431d6640c2295c52b1d9239fa295c52b02c2136c81b9045208e37a403a8621148e29d477f82131c82067455984270cb1411e7599045a06e167c0f28621208e3d667208f58a06f40dc0f285291e7a39fa776cf3d0a5139fe0b081e5208614ae81b81e50a5640ac29484231cfe3b245368279208939fe29582891d66079481b852b205614a42118fe5208914ae0b081e50c4639fc2948423208e3acc81984971dda14ac0ce816513ce084c3fe452b884601d402880b70d021c1434a852b1491411e7e3904582c2079403a80511ff7125c4f78aa101ee06740a18ea69cff40dc3108ffb03ca40dc3fd86211e7a39fc720841f153939fe0b081e500ea01445208a6d0426125c4f78aa1033a050c1da8e7ea08737a454f504181c240d281fcde91d662a7a81ec621207702041f850398dba113281bc43902c140ce13c8283147507960b08e7503ca033c06b80d101b240c4819807b087240d46f484db1dfe0b14523503585120332819cde9138140c66f48a74a05f37a4816c9c1097e297a80fca67097e27120f2c6211c8207927b1c62108463d8c73c49e58756111a363c0810c420fc41b083ed0c5a0a242b586c7019907960b081e5083a279424b8f8720562ae4211901e9f0f27c455ac2c5148927964f281e505c2188431183d9113d07964f2827d033e058403a8051016e19fc34087090e0a1acc34a8f8703ca125c4f880f7026a050c55a4f8793ca09f403a819f00a202dc34087050d2a058421c900b1f0e40ae3108f62a017014480580f7026a050c562502985123cea7c3c1610872279413e8075033e014405b86810e0a1a543108a4903c60b148058f87204f3f342da4eff9dfe27ca7e6c0510a4a3a3410982171f993e1e1468f86a017125c4fd4f8788723cec7c341e585c209f403a81e493cb18847208161201627942118427203f37a455949e5a0160a140cf816100ea014405b86810e0a1a544f28f7914c3125c4f480f7026a050c53049e5a016058480c901f02c2067c142807500a202dc34087050d2a2794524c051092e279c07b8135028629224f2c07f050a014405b867d0e0e1af418786210c46125c7cc821313ca3f0e7e1824293cb07a416289e4a04b04f409d502381be0332810c2130555407e03f81611cea0a1c80ec439203703ac0665019946e125c744500b82c23e14805500d9bd22afa805ca6700fe1e945288f87892e0b144fd4f858c4210f47a38f63852e16ea7aec277050228ea7a3c43d092e3fe4763ca371d130b144f44a31887a1fee3108f84858f091c0fe41618c4239047ae82c7158e2adc0b080d701a229dc4e18eb3154612fc531856d05c23d8a25fc2871f0d05867ae82c7158e2adc213816115460f54531856d097e3b2452544bf9eba0b1c563807502be18843118ec714ee084c41a86591e8e1fea1eace750c463b120b0cf5d058e2b1c213807500a2067c14280b70cfe1c2435981611ef212fc53141619eba0b1c563842700ea067c0288285016e19fc38486b314960584531856d05c2078c1154161858e292c7ae8ac7084e01d40cf8051050a02dc0b08a7704260f522b4c5690b990f5603f82850c42188c78382471462090a0b0c07f0cfe1c2432d867d0e0e19c4163807500a2188431182871f0e090412289c3048e078401784bb01160f540b0801495533a2451f456b810215aa451c3610d8f038420d456b885603bc066452984062aa2163c6211c820b1a25dc02f011d0b1e25e8f5d1cf6))) (q (q (ReplayFast.packedGroup 6 0x3fe47958a371eb60e9403a8051016e19fc38486d508760d6c0b086210b7616d405e8fcd1d2711740098e929dd3067c82184e69d3326d474c8a189d070fcc22e47a98cb2190c3108623148e297c54f828100fe0a4c120819f048e3a0a32cc64306b6058473a862114ea19647748a7d1d9228ec446842d1dda294c2b6894f1036085c53d8a6b0782237402d87a91e723dc44a64eed85223ffa774c659061e190c1ad8a750b3e10c4776465986b6058403a805114da067c8198a7d050a02dc33f86830e121bfc34e86b30daa1bc444686591ef23fb4529465994da29f40cf8161147640fc2758a768c871884321841d0846107c32c8e791ec63cf472084971f0e2a72554c2c513e122363108ee88c8705843218ec9111a20744f7c213155122361ad8fe50c86080c73a8623111a3b14529488d8c42390453981611f75190e7f2816100ea014431186431ef23f747df819f016e1a04382869513de413c4468fa305c229824f7cfe50c863de40b08fbf02be27ba321c63f1fca3f1c321816100ea014431086231f4a14a45208fbf1292084c03f85251e0e3a341238f549f4b3f947e3807500a202dc34087050d2a19f438386bd0c8605843118fa5209e254c4468313055e084c5248a4a9f4b3e9403f8fe51f8e01d402880b70cfa1c1c33286431cf2294410980a900c20ed456240a980ea014405b867f0e121b5434e8161005a001c001802f07ba05a474189c507e605f412380a89f4b3f947e3807500a202dc34087050d2a19fc38486d50d661a7431081611c823e94524900b2032125c1628fee9f7f18842948a571c823efa741c07500a205841098fb51d053e967f2816102be3e8c82789ef9f1e3e92321c35b1fca05845368a7d13de01fc3d28a3b207e190c53b503f892e3e62321c19f00ea014414280b70d061bfc37886429fcb39d431190071fca40de21d902a9fcb3f9431fc19f033a18fa7f2d03308760d6c03a86211fca29047fc82752052295a7f2d03304ee3f94819843b0c4216d42dd82931eb614cc1db8a64a0670d6c03a862114da067c21d8ff92056294c51d8f5d2053078c8134fe585c23e927adc0750c4228dc1098f5b20993efe54e8fbb8ada252a7d2c1611d43188c44649ef8c463dec44649498c42254c4a585a112911d3e536900d14f91b1e7e3903304050f6e0658ea086b7058473a862107b63de4144835b083a27bc7d28f3b1f7614a421386c701de03343ab85a30e9d3eee73d81611cea188c7dd8fa28d8f1b1c55949ef883a108c20f902b1cf10d6e1ad89ef033e3acc81f84e693df0f6c1448e750c460cbc1ad83db05123de40b080751cea01447fd8f3b1fca02dc34087050d2a3f9c7df89ef20053f9e54f852901de15ac7f380cc93df188c4f7500394ce295c52f864501de1d5c0664ffb887210ec7fd90030ade3e8c806c62305c219144475003887610b455f4ffb885a297a4f7c2e1111e1cbc32280cd01de2afa1adc35b033e0674759863f89ce125c4f7435b86b60f6c73a82891d410d6e31f83db0512058403a8e7500a218847f280b70d021c1434a835b20563efc2948aa31c8240747f3cf8b15393efe1448f7902c239d43118fa314c23eee170872f203929860288a609f4718843118a63158e39041708fbf156d0d6e03a80510c7e0f6c1448fe5016e19fc38486d51ef2058430b86211f463eec52b85291c820d6c54e4fbb8c7e0f6c1448f7902c2057c73a862301d6033439787570c8a3e3a7d1c63f20520f6a3a2c3f70e8918fe1ed82891cea188c197863f0872139a31fc3db1ef210ec7ee816100ea014430b8621016e19fc38486d50c7e295c2948e4108722a74551835b8ada0d6c825463f87b63de421d8fdd00ea014405b86830dfe1bc40b08623200613ac31f82e1111918fe21c8a6289cf067c0d08aa287b739d43118eb10c420f6c273841d0ff63d62273c4e707b618fc511d043154518fe27383db153e03bc0b080751cea014430b86210342288c3fd8fc70a5202dc33f87090daa390454e8f8b019a0a1c52b856d1fae0d6e4a7835b06ba18fa7c5c62100fe3eec3a74a2389ce0f6c2b7c42d153d0f6e273862107b610742b787fb1c82125c7f3900d058a3c5a2b7c6210ade39ec56384271f8915be20e87fa87b7067c03a805107b610e43fd8fc7016e1a04382869514920f6c27384db058a37a477f43db89ce058473a86230ade1fec1ed8a4b148e294432280ef111e1d5c06682e11f150f6e0cf807500a2139c2b787fb1f8e02dc34186ff0de2058431086231c820f6c51182e111163e8c4474a239cea288c7d4cabb14c603bc7d54a23833e190e0b084ea87b7067c03a8051016e19fc38486d50d661a740b08623157e3ea473c80ef05c2078c1ed83dd0e5e05ac11283f3011205f412380a7138915be27381610c4610ec2168abb157e191444782e114be3ddc51640f9911e05b42b7864301f21732273d0371446139c03a805108721fec7e38ffaa08b1c2436a4a23944640de20e8423083e1fec73c4a23833e139c0b080751cea01443108a230ff63f1c05b867f0d021c24382869d0d661b5434a900b1492390424b82c51fde40640758fab80fe0a1c0664e7f81020fb2511c43909cf10fc0b0807500a2188473f865909ce2a8c52081a11c822a743fd8fc70a5202dc33e867f0e0e1c24332869d0daa412c7d590488cb3) (ReplayFast.packedGroup 6 0x5ac1438a5687b7190c73a862d0c420f6c32f8f79051215bc3a78877087e02041f683f1114640d232fc6211c82190c1ed80a902ee39d432f8e850ade0a1c3d487fb14ba223674280a902ee15b4763465f8152197c43bc0a91fb11d3e05481771cea284450b856b1e990f6e06286431cea188c43b83db0e9d21de32180cb018a39d431086230e9e3a140bd8025048a390405481771d8e1ea43fdc56d1f0d1ea64fd87a5858a29423a7c0a902ee188450b8e411e9a197e7bb89fc8cbb068c4fd89f10cb315b44f446438c420a3480445a3850228da2b7c07d203514ae0548e7501a203644e08ec314210f6e0bd8203804a1fba0f2c4310ff505ae0548e750c42188c5048a5700fa3bc40bd41618346069c4fb8e85142902a673a862102c202a406780d701b205ac0f2901114ea01ec748900507aa080c7648a3b085a3bb4529856d1036016410b83db11b90f5614c8f4283cb3acc0b5c0a901b2035c0b0816b03ca0f54818874f14ed0f560b080a902d60f5406c8e750a560a242b78fe687ab07941708e7502c202a406b80d101b205ac1ea80cf0a56188c397842d206914ae0f281610152035c06880d902d60f54310852b137a14a45208e91153a15b440d81e502d614a40b080a901ae034406c83d5137a3a4454e856d0c42016410b88dd07822a9a295c1e50442058405480d701a203640b583d50a5640346f48fa28a57188c0b081e505c205ac52887f902c202a406b80d101b205ac1ea862300b2085c43b83c1159107960b080a901ae034406c816b07aa0794808903114da29f4529807b14ee1e943228a3b104202a406b816100b2085c1ed88e083cb39d40b080a901ae034406c816b07aa40bc0f2852b1ef20a24531842d200514ae05480d10a560364817816b203e39d40b080d707aa033c2d18fa90c8a1d5c0668287104202a40b08059042e23841e08a648b47058405480d701a203640b5842d07ab18843118a75153e2afc81682e1111615b432e416b8152036406b80cf02c239d431183d508621fec0b5901114da01ec17080cd052e28ec3fc80a901ae05843118059042e21dc1edc3c114f50f5605480d901a2035c0678e7514ea2704146807b06b710ec06640a982c239d41ad80a9083a02d41ea85a304063b2432c865f1e2e3bb47f1821307b5168e1ea80a9083a3cf21eac0a902c2188431183d50c8639ec32f87a905c2222c44785a30d8d1ea605486430c423d62321c0a90c860a5c3108f328c8702a432187a91f96288a3d4c88d1bd227bc311816107aa0b843d48a4b04261fe2524c17d03a927be05487a91e2a084c1ea82e10c4605843fc48b9849220fa446c0a9083a190c3108a9f2056291c7208ab3084a0b1477f47a986b6190c53a80a9111a10946f48a768dab3ed445c43d581520f5473d865f0d8e109c6f486211f891b1e6f48ac68cbf02a43218621157e109c32ece41156519667758a7c87ab02a41ea8a571e5610947c28a6287ab10747fc416b94ea294c1498ffe81530d6c0b08659015205ac1018ec90d8e0f544f783db80a2015c31086230ff2208440d85a1044615b471c43d586b602a40b58ec90d8e080c32c864302c201d40af8e7500a218841ea83db1dda28dc109882110361684795865f1dae02dc32e8f0687b739d41ed80a887ab0f5452f416b9cee02a632c864306b6058403a80510c423ba40548f791fa202dc33f87090d3a1acc36a816b0f52292454f85291c822a747c5856d1fae0f84008801307e605a4113817d048e09244de80e3014d29261708ea08f5305ac3218ee900ea014432c835b01523de47e880b70d061bfc37886810e0a1a5452b8a6702c229842758fa282d7190c774807500a219641ad80a91ef23f4405b867f0e121acc34e8a4902d61ea454f416b852e190c0b080750c460b84397816d02d6003c07a817d044a091c124900113b22704516902b009202fc0504a499ef2297c3d4c431205502a63218ee90cb2058403a80510c421ea47e380b70cfa19fc34087070e121c1433286bd0d3a1b5435480a914922a7c52085291c82084c54e8ef31fae14941ac8ded153529260b08fc70c42188c170888b1e1e292478c8a509493190c774807502c20b840b6800301e2188c4478e7500a2084c779805d156204f409d8ff08153190c774807500a21ea47e380b70cfa1c1c332865906b6058473a862101522a7c2b78a4114ae39047ff8213153a02f45248ded153600cc7d68060949302dc33f87090daa177c2ec85250a8a3a341e08e928153190c774807500a21ea47e380b70d061bfc37886810e0a1a540b080a914a2292474c40a98c863ba403a80510f523f1c05b867d0e0e1af432c816104263d547ad807f1e72149405488211563188431185a111160c4c15740a98cb2084c03a8051016e19f438386651cf202a46f6806115620ebc5624f5b8f52190c1ad81611cea0a6c5338ffb20323e8c322875720293d5652f8abf1e7214944a44f3980fe02dc33e87070d7a18843118e8d03c23ed4121824705513a662758a4a8f53190c774835b00ea188421d87a91f4e3ce474c902914813a6603a8051016e19fc38486b30d3a10ec32c835b02c2188c170872f02da05ac007817d044a091c1248e990c42409a79cc6431dd201d41ad87a91f4e10ec3109029148d1ea621d87a91ff2295a3d4c7a90c863ba421d865904ee)) (q (ReplayFast.packedGroup 6 0xfb417087370c8629d455d8249097a20fa39bc62f0c5a09ac31189b9138612f441f89b30d8e1cc601f8e0e8d8f18bc31583550da9190e31183f7107a21f412484bd14ed0fb631189b714c6297c25e83ec87e33d740cf80750152262c4cf898d1322015406d841f05c2078c05b867f0e121a743598225048e09244be898700f601147a780df12fe028407a817d02cd05862ec85e102c20fc47db84db0bbf06ac24d43f187e202a44cb8a8102b60d3416943f187e229143218aa887e305840d783f0897f15b47ca43f18bb2190c39b8161018e03042ef86210c461b1c7bb84bf048a00a41f886910e6215146f343f18bbe17640f287310a8a0fc2363c6c71d8d1d0e2b68fe88e6f3ecc0b04643835605860b08f770c8607921f8c3f10f4a1ab44a4473181ce006c7a5472f81de1ca621680cc8c87058403f86230c420a1c122801b01ce03341cc806c8c7f03bc273c42f01990fc631684170c463fac4f989b107db0fdc43e831b120d0796054898682c307940b0863f1fb105861f68a09146205821f6ca3109cd079605483ed03ca3f6432183f1132e2a04073834d0e4f056c0ea8ef700d10fc67c382e10c42188c1f88a510ada231c3938a3e87e30b843108623058a0fc44f688c70e4f0d3443846c78d5a3e8c36a900d069a2a62356c4bd1fd60b145254697862e1f2a348c0a913161a0616289808c870fb4321452b877e01b20f2c3ed03ca282429589fe83cb079414683ed0c5a1884321843b0b7e14cc340901d00f60e7420b8691153a410c55389bd15420fdc1d987428d23188431182e10e6e1cbc3988729062e0f5c80987268d030794146862d0cbe039c066807b082e1a0454e8fe1153e1d144de46818c42188c170872f0e621ca47f583d71569197e054898b13020b144cb46439d8e295a1f6c3ed0c863f6430b856f829e15ba32ec56d113d185e05486210c46265c4ce89a905c215b444584971be515be09d80191e9103e6359869d097a02a430b86231316265c0f182e101f208aa1f6c3ed1db602a44c68a5d146e01543218a67084e053c2d180b70ade02a44c6814f01ce18ac7a480711dee0f0c2818e108b471a0c37f86f10b46125c53145a394ba299c21385a3140115be6f4856f14bd19660a580688b473f0452b456f81aa26dc294c03b1e590fb61f6827d04f629021f6c5a314ad064654484bd152505ae14682ba8163089400781e302da291425e8a4a8153188472080b11cea1884311819100fa05ec0128eef0c46064403e8e7502f60064012816b016202a40bb83ed07b63b0c75c8a9703f226ca1f6ce77016106460588e750c463b140588e750c46401c43b416b9d6602c631080b11f9202a40588a090c4601f473a817b004a05dc0b58a411ef2295c2b68dd50a5105ae03c80a90162380c504862300fa39d40bd80fd13a604fc757817d02d60fb47a88a6d1e16199c38486730322069455190431d8626f41fb808c832305ac0588a6d0152380c504862300fa39d40bd80fd13a604fc1f68f0b0cca1c1c34880f100a204d2058c6211c8202a40bb80b103223de443b8e850cba02c40c88f7910ee188c03e8e7502f603f4078816b07da3a147cf80510ade27c44eb8a5d027e01dc32c80b7083a3d8c73d8ab31bd22ada32cc0511d4915be05881911ef221dc311807d1cea05ec07e80f102d60fb47428f9f00a201e42b786ad016d15be05481771ef20fc402886810e0a1a5432c856d0add196634087050d2a014432c4191816205ac0548e750c5a188c7e3865f00fa3a14757817b01fa06440d1816113e210e42788de91d8607244f98417136227d41fb8f610f3d06460b580b11f8e197c7428f8701623f1c0b5865f0d2e0644356c425084e107c3638abe83233d5c12380791cea3abc0be83ed1d0a014405b867d0e0e19c4356874f0322022c4da825714311d3e03c8051016e19f438386bd048e4082356c9eb058a28ea34bce85111a1ea232fc0a9142e21dc5018a0f13fe01e4213865f0346058424b89e28cbf035c0548051016e19f438386650d7a14ac10980d700fe1884311865f004a3f0a32fc07f0152014432f805d13fa00b401981e900560d7c505465f9cea409232ccfdb13c115be7ed89cc87e319644fd43db94e6294c2b68a7c816310ec815843b02d602a473a862307e201f47428eaf02f605f407e8f3b05260f6c05881a3034e05844f589c713d200c47618de913ea26c477f8f6104920ed47ba43db82d610ec1f8807d1d0a39d41f6862302f603f479d829301e23d74028865f0ade28dc4f389cb148a01dc09f81350d221a5c38386ff0cca1a0c1ed80b68adf10ec31085b5087639d432f816b07e201f474283ed0c4605ec07e8f3b05263d7402885250ade084c7448ef300ee078c3568fcd0de619b455483db82d6107c6f483da8cbf05ac21d83f100fa3a1473a83ed0c4605ec07e8f3b05263d74028865f147628dc0c889e71396292c03b874f027e3c5429980b7149e19f410c8eaa8cbf05ac21d83f11d0a0fb479d82931eba3a243a7865f15511d3e31085b48cbf078c03b8fcd084a0b144fb456f82d63e621f8cf5d0152283c4ff83f1092e14ae16289e287e302a47fc8a0103c601e450180d70c42058450a8fcf204d0fb673a8ec320210f6e2958a4713e6276453a813f1e1505ae05481770c42190c1ed852902d615b47e4416b87b6) (ReplayFast.packedGroup 6 0xa2415c43db81d60a241ed82ba87b303ac0588f7901522634270803b07b113860588f7910f203ac144862f0c5a13840588f79069a29522d1d0370161138613682b4889706ac066444180520e421edc0a9069a26521ecc06902b62952120ceb5045502c60588a070152260c39889fc816302c454082258152265c3988a2481f300fc03640b180ea0584054819f1eba03e405881af1bd208944ce8a4514e62ae455980550846036c05b867d0e0e1b74120844101ca07540ee8ef709e6168a120c0a9133a18bc315824106a9089607c8161016237a40d78f5d033e01d41ed864307b2089436384e1118e28fc54683d700aa036c43e867d0e0e1b7422584f314251386311824390e60c6c465422582c203e405881af1bd20f6c112864307b2109c7ae819f00ea02a4311824309c2262c7828a4701ca056c0ea81dd1dee13cc03583a5089a1b94364868710fa1ccc189876a89c3058407c80b107b606bc30b80a9092e1a02121c4e104850f661ec8a6a8c87058407c80b11bd20f6c112864314aa12fe310862305c212fa321cde9035e08941f6861781ca1c9a112cf5d033e01d453e8a51157e015420f80db016e19fc384869d0d66089454c80a909c226a22d1c06b074a1132112c0a9135203940cf807514ce3e3c0f18225048e09244e28efb1e9e05f43a289e087b718ac6f48f5d033e01d4317833106aa197c21383db07b2090c0ad85290e62056c072807f0c5e18b431086230c2d090e03f80a90c42188c4c58ed900aa02dc361867d048e1c1c12186bd03d23c8415743db9eba18ac31783550cbe0f6c1f68731143237a41f6873102b60cc40cf80750a5201544d98ee514590fb605486210c462634170865c87b7188431183db1ef6227a058c0b1015226745158731151102c605880a907da1a144d18a9309c3039403f86210c46056c39884e100d10fb607c80b10b46190c53182e10ada231c1f6464381621a122d1c685158d02c60b080a90c5e18ac1aa80b1133a09063988a2a816318ac0b0862f06aa03e405480b10cbe168c4c58a4b097a19143aa88770481168e32f83d900aa090443b80a91be6268c32288211f023c82120c42707b201fc7ae819f00ea18bc31686210c46090405e85a302b61cc430bc26f0486006c03445a3815237cc4d18f23016e1a0c37f86f109d50f6603f80a90c42188c4c880e502b61cc41ec84e1803600ec735824287b302a40348990816318ac0b0862f06aa03e405484e10cbe0f642d1898b146e292c3d28721016240321ecc62b02c218bc1aa862d017606ac0de83d90d221cc41338efa8b4703e432f84270b46185c43b86908c2f109c2d180df00f603e40b0829b0c42188c06686ad0c2e0b842b686430162222a356c0a9131a10b432145a380aa058427080f91eba067c03a83d90e4226dc06985a3016d197e05489a90e6228d2270c0a9132228ec446864287db1884311886d0e8621c2120c07f0c5e18b431086231d76090207cc3ed0c4203e41498f3487db18b431781610c4203e403f82930c46090412281e904de037c1ad40f98c4203e40648fbc87b3058476387210cbe22341f640f982c23d740cf8075015203e44ce8a4514ba01540f182e107b200ec7078a888883056c54443f181b6108405b43d994ba29cc054899d0c5e18b4311826b137e0924069883f044a211435987090cfe02dc2708ab71bd22acc20b883d08820ffc41d83bf155503e60b083f11bd21fec446872101f200ec3d480b18076223417080ed1bd23d740cf80750c5e18b431184bd1496015405887090cfe0f6405b87370d5a0a945498731062e099c42246ad85c203b46f486210c4621c41eb86ad10d2053c786806a8e6f03b4317862b06aa056c74a43d99bd22b042e886210c4617841ec83d311020f0c2068e2d155a12344ed847b110902c603a869d0d661d3c05840f99bd205847ae819f00ea02a44c5865f1be6268c02a81e30d8e109407c81510e1219fc05b82e1033e01d4311813b01e205b435086ff0d6e089415187f88e430b840b08f5d033e01d4317862d0c42188c13588a30e6e0924069883f0e42210425e83d9149602dc0f18f92914702a43118df3117225f2446cde90152264453b84bd0d8e1cc450f47fb9bd23d740cf80a9131a294c51b8a6300aa109425e86c70ff621de01d8e0e8ff702a44c6815b1bd2298c0768075136e034c05b86830dfe1bc43fd81d709e613923fdcef71c1d1f2e34180b68d0b12f436a43f182c20fc43428a3705c21f2c01d8e0f147d1f2e51d8a37148e18bc316862304d6105c4da83f7049220f23d2c7cb14951a160b083f11eba067c03a80550c8610f427887a500763d1c17081e310ee091c3fd82251c1e1ae43798685151a21f620f8f1290ef00ec03d80e50c5a3bec05281c908260efc03547fb9c1e29aa3d2c43d09e213cc26d8f5d0c5e18b4310862304d6105c7a382e10f4a29d44e08249108220fc1eb883c8f4b1e941628ef913611e9620f82e101ca01540cf80750c4603541fb80b7058a20f433e82490e0e27ac50f86dd029e00fc22383a500d5190e02a8f5d033e0fb432182e103c61f2c55d841f0f491f2e1f6803b097a1ea670786c68f4b039403a8a7701b602dc33f87090d3a1acc112874f848e3bec7a7817d13b61d1607a81668c8700ec53184bd0d8e056c79643ed8c5e18b4311826b082e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d413a813b004a00646dd81451e16199438386b1044e091c1008cf8862b00ec7a440b7826a1ccc34d80b71952345c6a88bc500ea067c14082e103c608ac35c86f30d461cdc6b382c78356054409d40b7816e328c5e187fb166e1a8460b81ab0276009400c8cd9104205fc6858b3701ae01d40188f0b0cce1c2433982c7011502de35081ab04ee01dc05b8bf919362c3c5d8803103c6035c1098249044e1ad435987050e1219a435f87a5055204f418a813b004e1d5205bc0770d4206ac13b819f05c21d140f1822b0d6a1c1405b813b027a05443fc40b784ee01dc17081e304561acc384867f0d6a1c14354866900aa067c01380f10cb220fc06b8213016e3bcc20e8525108200c47dc48418a4a10745c9802f1f7120fe574817f15a51d1603b8bbd181e092407a817f045218bc0b346a18356052474e469b826a1a6c6548d171aa20a040f18d670356054409d801901e203ec3a2469b8e6604d43508ca30d362cda41dc51300551a6e34d87fb82a2354a34dc1ab14b6342c09d801901e203ec3a78c1702fa1fec34d8821828a358a34dc0d7033e01d478586650e0e1a6c18881668ff706ac09d80fb182e358c0a2821301ae09dc78587778cd21c1436082ae8d4301dc13b8733026a1a840f18777027a05440a487f90e0a1ad411582e119651fe63348b4f0f53309c3d2c0d71e151dde0f181ab04ee04ec0128019004e03c407d874517f21ddc0d3849719851dde58780310426035c0f1807704ee1d54113824703fa32423b5c40f1be91d5602a80770d6a1acc38287090cd21aa433f80611de602dc1d28525083a0e8a3a7c0df00f6028c05081d50e86166c18382668e8b037c03d865902fa028c05081d703aa166c32983070c7a17bc2e989d50b0a1dda350c13519361a840a88d228d4306ac09d80f100320094170819f148601dc13b8ccf0e8605f40b386a10dfe1adc16382288e87037c03d80a30142075c0ea859b04c237c239bc07501e203ec0b3817f18351cce2b781348e4f166c133472184922f322b7c1ab0add1b6e11386b30d721c2437986bf0cf20aa4045833114911b561248bb68cb301dc0cf82e10cb2059a30bc653060e377209ac1350c2e1b1e67c803f0d87383c6c846ad848e3d3a30bc6171a2e0b1463546178c2e1b0c356469599b200fc34a46c3858a31cc3988c528d0b1a1401f8c908d5b09dc6858c9b18b22ef403b819f05c203dc12482290d721bcc351816702fe303c34ec0e50d0700f40aa80688c2f1a0c30b46959c1e354a348c03b01ba3b4a343c03b0d0b383c6594683858a21dc639468180a63a8a30bc4e10e62333a09ac617026a34bc6b88cb91ab22d6c63c8681028636ea340c0f7033a078c03a827500aa197c61680df1cfa091c7b6465f81ee067432ec0d700aa3b0478543f180ea197209ac61707e2345c6858b2d1936316403b82e1033e03dc32f816702fa014413b80df0d021ad4382869502691a0603b807b0452091c7398cce8cbf0b8403b82770d421bfc35b822b045207841238e55199d0fc630b8055050213841628c4518d62bfc6318075033e084c17081e304561ad435986b90e0a1c2437986690d5219fc35f86a3040e14941f88c8501ae067c06f81af0cbe0cc433e81d5027a055c7858be88cfb01d40be819302ce03d45f4465f81ae084c14082a9048e3d3c5f48c83028a3c2a1f8c0d707e232046f68c7d006601841d78c828c2f197c30b8d171a162cb464d8c59177a09dc03b82e1033e03dc12482290d6a1c1434a8051026b04d40a18d408c2f0b1430b8c448cbf34bc6b88cb91ab22d6c5e9827500ea078c10980d704923b8c113465d82da1966317822a8c87050c6b1462f93a21a8230bc07505020b146358aff18c62e9410980d705c2078c1248ee30455168e6b38213169d138669184bf858a31ca1edceb30161089636486da832300fc722417b807a19620bbc7070d3502c60c88a890162064454040b1816206440d4815f02ee08947bc862300fa05ec0128209052e0f6a112c0b11d0a08940c8c191016201f40548623035205ec00c8e0f133a265c03c81a91d5e062c0be8ec31d0a02a44c889811e4625f44bf827700a6068c01a84bf011619cc384867f10fa02dc4cf84251bd2268a25fc0a9048e09247ab898c83bf09b407082ba8323077c0588e850bb217843f78025032239a21ecc0270721077e31180b100fa06a40bd801901d602a40ef83d9132d077e311807d035205ec00c8e8503be089611289ec87db02a44ca41df81d6077c34843db94aa15b454c4225858a28fa0c8c1b5093502c60588f79032240dc7ec419183222a040c8822487b301a40ad8a8083230f6c05883ed07b213840c884bf1531064614b86d51e8a0642270c0e50ba21764315815b00e201a477b81d903aa0b740d7860d079a140a1ecc3ed01ca02c41ec862f0c560d540ad807100d2006c2e885d90c560b6472f820c87db02c47bc83ed09c202c21f6c0a9133a0fb44d444e1815237540f3898687b702c47bc83d914aa02a44c680e514ba294c317862d02b61cc40348267007a00ec77b8041139a26dc4d98a59083205fc1fc87c287b302c47bc862f0c5a03ac2d183d907b621e4270826d007601a40ad8a990c2e12fe25f8a888c2f02c47bc83db0c5e21e431684e104da00ec07580690512083c036807b03820e6c81a44e181d6) (ReplayFast.packedGroup 6 0x2d8c57481ad16e2123c23d88af130e160a4f5c0b7120e270c58e80db16de02ac06781e304e6089c35a8edd13ca2d3a4f4c0a30ed6076a4f2c99b0d6206b419f898315d203d44f289e793a625fc6fa81dc93cb054478d8afe93970b7c4e3c0cb0649270e05b81ad01b6033c01d89c3032638b40aa80a310d2075c2298da0938700ec06d80cf016e270c12382a5014a27944e58731007602940d6807b00d625fc6d0844f0f72271c06649e5848e3cfc0cb8a2b1806289c67f840f081a340431e8cfd091e0d1423d88b09387270c48349e1881e02924e3c2990b05270e0f18273044e1ad476e80ab0a52053c0ad8c2718e603d478d4269920e02dc4e181e304e609a45698249044e1ad47c88edd0cf21c843508aff138b067407b8f1a8e432b4c41f89e115d109a634e826913b61cc44e289e50e42078c03b86730662271a4e2c14f179a09240f182731389279639880e5035a078c03b81d506621c8433949e385320d6a4edc1e30daa26624e3c1ad0f0a066431d8305138e160a4e2c2270d6a3b744e2426983c609cc03b8247044e19cc35a83311dba099439889db033209a24f0c0350115276e39881e304e6091c11386b51dba01dc3398331061609a670c89c484cb09a431d82649387241c05b89c303c601dc0d680df1e9e064c1238673066207540aa8157169d27361e180f89387241c05b89c3139a2d3a4cbcb7115d2265c2cb8b63091e11ec49949d986be0ef41c749d3808a037c13081970141273657480f501be06b402a827300ee0c3c19f89cd048e2c7402280a1014a05f40cb89d302a2072457f8b71033a27645b7840f081a2d8c247898708f6160c19a88ae93b33a9c20e842109e22dca4ebc5970c79274e4cd86b101be06b402a827300ee07744bf876b0c7a2dbc27f8b73034210843e58ecd02ce274616f8326939b078c4ccc2731331270e05b89c30a52272e1238f3f038e00ec06f80a5035a272c2cb88309397261c2c1883093930a6406649c785320c924e1c90703c609cc11386b51dba21dc01d8c2701ea3d244e18c72938b309c63980f51387067478d49c184e601dc15486730d82001478f805c937b10344dcc35f071926d61da8d4093670d7c1c749b1844e3f7c02e49a98b3209aa4d3c08b114322841134907816e241c5de824901a6267c596802f1a46268409e815102ae3164607819d01ee05fc045867513473b7478d49a1867e0b4a4cfcccf0e62348a4cec0ed03ad2666771822686cb0d941b185ea932f01141318411014926560d086f892ff011413180a50b2e1ee2483c0df016e06b45228a43120e2cb44bf8219199e348c6a1833f1306265c0cb89951a82303c0228263014a10442cb8d35091e3b2c23d8852932f0cfc02280df0142098c13089958c7a264630582d492ff25fc691498d9a6a103469f498b884611224c3c299065925fe4838b2d01ae02dc0d68a45148625fc607898382ae1d3a4bfc98302a225fc62c4983867e037c0d681d5032e25fc62c89819e6e041471a832692ff00c407a819d027e01744bec66512933b5478d490790ee348a05bc0b1016d238612381fa918f05fc45148b988c21dac22e474f8086064c3a748a381ea1962339c2730ce5227e02a8e8c911b162470d488b9c42126a442c3671c51196613e8658910301dc7b7487d81b22792438c0791fad13ae21484ea90db01cc7ba47098bda38ca383c0491c791c160758e06897701cc25d470384f63c0a325c6190c950186028806080bb014402e406380a2018a02fc05100bd019602880648aeb186c2ba45738c3615ca2b8c61b0ae1131630e84c489831874260416780ea059a047c073011d02460398090844f01dc113416980ea05a20b6c07502d9022e039808a87bf01e41ef420780aa081a1eec07907b90f8603c83e0811b01cc046422b80ee08aa1f1c07907c5191e30c864685c7187c17144c78c3a131a261c61d09851c0630e8dd885cf187c17342e58c3e0b92324c6190c91193630c864c845301dc11446ff8bda3872374c7050dd11a36382868c8df31c1c7e946578e0e195a37bc7070df11b4e38386d28d931b2438146f58d921bda379c6c90de91bb636486ec8dcb1b2437246d18d921b42378c6f30e011bae37f86f08d9b1bfc37540158e12005232dc7090d99005632d80148caf195c00a4869835a3cc2422c5fd1cc1118e03f84628c2b17b430a48418bda384a3fdc0491c85095603f82548ff303b470543e981020fa2052c07b01490fae04083ea87df02041f745818c421602122c07f048908f603f823c847f01fc11f42f98c460be2306c5ed0c19122e2f7848a8b0b18842c240a380f6028a050c07b0141029e03d80a6891f17bc24744898bde1222246c5ef0919160e31085828b0f18842c3457f8c4215fa307c5ed0c1d184e2f686128c2317b430842ff8c460bfa17dc62305f50bde31182f68eab01f46eb417580fa05d20b9c07d02e505e603e817887b70f441ed474581523c7239bc14d1f111cce01f8e008d7f03a470646b981522682359c0a9133d1ac6054899c8d5302a44cc46a38152264234dc0a9131919fe054897e8cd302a44be41358152269a05bc135016e19a469746739c6e089a334cd5903c632e403a8d7104ea1a84616866917a6034c124803502fe2722334c66902a23642334c6a1185a32e418a8b5b1ae2035c0d58d5903c6)) (q (ReplayFast.packedGroup 6 0x241e0bf80f500ea06746c0802f01a2268c33a8ef5011a10741f989071afe03b47b44907876a3eba410c02f01a2269a348c17f01ea00bc06881e300ea09ec02a869100b9190e3988ce084d30ffc04640b784d2098c05b8ca31762078c12480d30c862c3c10989988c871cc464840b784d2098c05b82a71786241c59b89970c86318c39b8821182d265e4838b3704260cfc069899718c605441694997805e01744c5c66513073b544e24907867e056c16942699936241c6854263816e21dc35882691a2e098c5a04981805207fa3c7c04513791b6e71181fe84c732a403a8d5104f6078c53781ad01be0cfc131878f18d6306c0ce80f7027e00c436d8981042e33846c2804513a627a40be862f05be0f044e388b8930301d40ce86db01ee09ec0f1898112fa018a4c0c33f035a29bc1d2898102fa065c31789cb117126064c180471301260e06f80a3081a26066c083af1aed25fe216845a9173037c45c46db81be09ec02a807b1afe03644bf805f0cca1b6c37c497f9afe19761da8d8084d321dc35880b704d2342c52d8b370cba1e3c60b4869876a358a3c7c1ad1305197665180f504c6318c0ce813f0cb9098e19f80df035a05440ea81971301098613182610c7909a606f82688e4300a41c642698e4221dc43482690f1d1d3e1da806484d304f439081e304e621dc05b830f04d22c3c0ab874f17f11e3e39088770f1e21a610982a7161d1e3e39081e304e621dc35880b7061e09a45068b0f035a0cfc0ea8983032e2fe44c08c45027e1d3e3d2866514360b941154721920e326a36dc4210db606e46c146db883a108c06682991b0d1b5614c85bc8d7f11ec08b45a382b201a2285c41d186a10842118c39187606e44e442a7920e02dc13482a7042a084c0f1850b0d3a168c19f868182ae0b4a285c2730a162f34613824901a605fc01a89a68a1709cc34082271f2219e436a80db01a6142c5698bb70d7e2f6a36ac7211c1e1cc4434802d0e9e2eda340c2490daa1cc4569450b96de1cc467f42a7842606b406f850b067e0a9c09e852903aa064c0cb89c315d1142e06f82150b46369401d8f4a854f037c0d6821303c60cfc153850b0326197e0ab81d4854f0cfc06f81ad04e602ac15382a301b6089c35a8edd0cbe056c58e89e516dd197e06f852903aa07743c787810d62266c5b781970b3237d2285c33f01be06b410981e304e6142c0ad81510d62266c58e8ae915fe01144e980f5033a197c5b789e902fa1a04339c6730c5d1a0606f804515d203d413982990d02089c12380a5132e160c7654681833a1a0232fc19d0426197c5ba833f035a261a32fc05504e601dc2118ea68a170cfc06f81ad0a5207540ee86b113362c740cb897f0c7a193c16d42698a1609a448380b70cbe02f407680d703c6262c36d89db17991b6e4f380d703c61cdc4ed86da93cf078c4f38b93028a2f624f3c0d713b709244cc498b81ae078c139898b035a035c139833f1382199402e8065005e2f5c1da8bd89383078c50d89b1845619ce16f83248cbf142c13480d7120e078c13980b70cbe19cc09e815713172f34457c249005e26c236dcba502862f62339c1e3035a1b6c4ed465f8a1609a448388af027a19cc09e8151131609245c9865f1749262e0f182730e06089c29286b51e3e279a457c90703c609a405b81ad0db6142c4ed46db81ae09cc03b8249005e1b6a3a7c17d011519ce0f18273179a309c12487a51fbe089a317c1670c5e08aa285c26901ae241c0f18077016e06b406f850b027a1d3c4578f4f0326091c0ea83310ce522be61381451b451d3e09e80df035a0cfc0ea8193032e26043a7813f028a320a3d4cf1f00c11d3e5f48143186d1d0e21d8dea8a1706b406b81e304e61d0c457804513a61d3c2858f4f0326091c4e0822706621ad478f806501be02a45428da313d20ed46d0450b8e861d3c2858e8f0cda1ea2285c7430e9e22bc02280df04e63bf42fd850a8caf035c1da898a8a17078c02a827300ee2a1c61380f50f4a00c433286670cae286c74b850b044e091c050817d08d311a408b474f915e011406f80d703c609cc0ab815113da1a9c7478f010cda089c3d280650e9e091c61b83b5014a103461a49ed81be078c02a827300ee3bf42fd852513ce19943338a1b1d2e089c11582470c3e02840be89ed01ea00c432b81170a1611a24f6ced5138a2fa24f3c0d70f4a01943a78c37076a37b461a48af99e2055c0a88c030cbe314a3a1c1ad13ce1d0c4f6474f81ae1e9402e803318611d0e02280a903c601541398077150a2a1c3a78743184e05f445749ed99e2279e06f81ad03c609cc19f81d502fa064c4f689e70cca286c4f7c9d10455279e06f81d50326035c05487a500ca27544f38c35076a30da4f6c1e300aa09cc03b8c03145222be07a87a500621a4633286671d7e195c74b8efd0a16045c2fd846988d21732134c907016e09a4348813d115e034c4edc9a1179922be09e81e300ee276c5698249115d276e09e80e513b627ae01f80688d2309a409e80b7035a1a44358899b0e9e2ba45a780df035a04f419f81d5032e270e4e1898115fd270e0a08b70915f19cc19882d3169d09a613480d3115e2b4c4e187311799270e06982650daa2f340ad8786915f09a406d80cf016e270c358899b16de2c7402289d313d6091c1528f4f014a103c206863d068a) (ReplayFast.packedGroup 6 0x6445e98bcd035a0d0439b8157174a07540be824083230b143508ba482ef2e4c07a817717a60d0414589e882ef078c32c817d058a269c4ea89b0815b054c0b080d9016e02b40548f4f0326096c6788a2719fe0d340bb40ad82a602dc0c880ac8a530a2c19e89e8815b09740f18153015602b406780b70a5236446138cf105c203d43f185a382fa18ba294c52901ea22e40f182c50cb205f43f189d518a514a635b8c02897f12fc1a5c353069618f225fc1971bea0aec15e80cb013e117a209c42d074505860a98161161e033c3438bb101aa32fc659815b078601c20b0c153016e06440b0425f88d612220e0c25f13c1064606789c282c312fc05b816104ba054c06781c103221a745a74191819e168c1a6815713362d6c569819105c203544ea81ab16de06540ee82fb1bea27b43c541c1821e020c0c9841303822d3a25fc25d016e054c06784bf0a5209740f180b702a6033c25f86c3069a21dc32f819906160af2361cb5b11462ba232fc0cf02b60d347cd81d4897f05f436181c1097e2f3418a8b4e838327540c8887713b506465ad82c515fd054e05b81c102a6064432f8d528d030a2c07583410569197e145833d19b222444f48bc31ac200bc3408c170cbe07ec123886910d91a0666c833d051622445e189e91ac2328c0bf88211ab6013414580eb035a0ad419282591c9207fa32fc33d02fa03ac0d6865e832307046a981c11ab2097405b8681058a318c0758cd90d6e279a0a9c1c1016e2cdc36380b703822cdc12e8d591aa633640c88153058a318a4f6c5990579070605b89c7038127a607782ba89c30ef41d141c18382138405b825d118e27a465c4681869a1a024f4ccb3069a03ac5d8827b03c60b1462289e913a90d1e1a3863c918f32cc0708f971921138605b80eb09c1208601783ab07fe1c2e02f85019ee60232270c1c104ba09ec0f180b70a02067c2708cf91b220d344ea8f9702fa20845e9467d8cde1b9422645018382097413d81e3016e19f42808d9117a60d34463870a93d305f441048c782fe208641082470579053607d814d0245140612e81e3058a02dc0e0867d118e1404350868118e5231e4d388c71362279e1a689d50332096415e49b193622f324eac1ab13cd231e5db88c71805269e5d288c717d119f633e88b999f21ade12d81fa8cfb09ec0f1807700aa0b8411586b50d6e3c0478f8ecd1efa0b1433e841d00f602a40d580cd051a27a40be8197134e000c07a805f074a064c20e89d51876108c45c8c3493d306ac3f18cf113cf0d340a881d48cfb0b84629867d0fc527962cb85849363231c613470b8d0230b20e0c0b7138e0702363c0e71385168e07385a28d0b06dc145833d0649168e01e85a28ce709ec0f1807700aa3d947c889b0848306b41a0828b04f6078c0ce80f70ce5070605b80eb03821a1458741c184ba02dc0e081e304822d6c46382c515d21a8457f42418d8e078c46382c50482053c0c8869d18051b0e041817d02fe104c5ad883f058a140457f81ab02920752209c413185a00f43614413858a090470c834d0a02309a120c69d17d10706209825d03c602dc0e08b5b15a6196416280f515fe2ba40d58149032614040ea41c1882609740f181c117a6196416280f5174a05ec5c941c18826097401d8e0f04821c2c0e042418076383c209825d04821c2e0c985299b22078c32c80f5184d104e209817d04ba09ec0f1807700aa07045ad8ad305c2067c03d822b1e023df4162841d08962bfa0e0c25d04f6078c03b8055016e07045e982e1033e08ac7808f7d058a10745d281ab029e3864066870b06960bea0e0c27b03c601dc02a8f3f0076091c1138f010382386470784bf897e36420e0c03b00f614a47a481c1019a10747be84e1833e067463c441382fa0974120c0b7051a031c13d81e300ee01544f381db082613f42708b5b16ea2dcc170819f08520902270c0c703b6386427089db97a60b145d244e1807601b422980a28827031c0ea80b7051a01dc27089e508262d6c4ed8b7488273cfc01d825f00da028c1df841289c336e45b78e1902b613824f3c2b1069a2f3479f8b4e93cb01dc5e98bdd13b70b840cf84230481272e1f9808c84bb02dc4e3825c9393141429049c7868226d614589ce933f09fc77a425d933e2cb46858d2f04ba2ef406889c7199e00bc64d800f0cca017c338808d0116091c4e48c0f136a34fc1d283f3016e03ac4e580cb0a020ad24e5c0eb08b92726007868901ea231c08b81e106e207e40268d34938f326c12e8bbd016e05f40bf8c0f01d6348c1a6815703aa031c6fe49bd89fa076a280c34d0d42138212ec501016e03846858c9b04ba064c60789bd1a5e270e1458341057526f607a89bd0cb114060be825d816e1f8c667417781c21c1415e850104ba097c31e400f85c209f40bb8a1b134e003c1154343868618f24dec1e11fe6333a4d3c2e1033e059a4ccc33d132f0a2c15d49078646033231fc28b037218fa153c1b9054d23862de85bb0d2314342c2426388d6399205bc0b704c6359a1eac1b707a9098e05b82631aa5190e13a85270b510a9e14c8e1684c702dc1538cb2816f098c05b8d171aa232a45e2864316821a4460d815703c609ec670870702fa238441046918d2205146c0469184f6078c0bf8821048e01545388691042e33846c2890718d60b1c012801903f9))) (q (q (ReplayFast.packedGroup 6 0x10e43c5828b143e307212ec13d035a10e43c582710f1e3c6c715866b04ba1e94285478f81b2107c501450b93a606b421c878b0516287c671425d806206b421c878b05160a54138813d1e361a6437686931d2e3b7402989870a16200412e878f1a3a109c77a80d9143e34623c7cf1b1c5619ac06b8a0300be109c20f83a51a8e1e3c66a425d9a2a097469e4801806211ec1d78117096205f427981da8a17346c6a5825d81ae109c5014167854617742f48151035a0cfc24d843913fa28241b4841102ae056c17886a5064e179c0d68987087228244da878b05160a54138807b027a03dc0ce8f1b1c5619ac03a82df05d2059c4e98a171bd205f40168ce101ae280c28587a51a82035c3d2825d00bd0a8e0d6833f0bd217740a8849b130e10e44fe8a090bce0da4208819d01ee04f478d8693136a161c0ab815b05e21a947808edd0546274c58e42a593a205b2151c1ad08721e2c145829504e2067403a805314120cfc4c3815b05462c945998b4903c615b44f742a3835a10e43c5829504e2282419f898702b6288c77a80db1bd22cbc59c8b7d03c615b411382a3054a2002511c1ad130e109c4e98b228d7f00e435f4a0b8ada16aa504c07f05220332352c13d01ee067403a86a502fa27440b349b59c8237e435ac5970b011a9678d8e2b0cd606b44c386b7065a09c414a828b0d4a2e2c5e48bc715a200c406c83b500bd1a9678d8e2b0cd61a9456b8ad501b62822352c6a5141600c43d2805f17820ed45df436988220cfc2f485dd02a2126c4fe815702b60c9c15f8ecf064e0bbc0d682f1130e04f435a89b506d11ad617482ef05be06b4178898708721e2c14589d3142e00b40238c8d0d6a2c12503c4ff09e11ad621c878b04e204f406b84f109e6072427e8c8904260174332866b0cde286c36686e50d6a078c7b38247014e324c64b8c9507e6195a35acbf3194e32841d7847b09611a2e1d7847b0d16017a1b4cbad175e2e0c5678bb31756281c1b442f185e20c9a208c1ad067e054420886b502a62e8a345c68b022d287e0d68a1589fa13c2207c40f08bd274e4e98045035a285a35ac1510bba17a40d6849b08721e2c145833f13fa0c9c1748a17008a313a208c15102ae056c09e8a11018609c414a829108222f845f18ad90426035c19f85dd0bae178c2f4830f0b4600b40198bdf17ce388c1af802b05820c9a2d1c5a300b910464fe833f08220c9a33ec2130f4a168e3328ebf1dfa17ec166441182a217a42ee849b14220a4414a8271035a0cfc4c3815b027a0b7c17482f10cfa285405580db01ae2c0457c8af315ee1adc20880f503c6168a33ec2f105d20bbc16f85dd0bd2054424d843902b604f40d68a1104e20a5450a8a17005a1ad46348af909e2319c27984fd18ca0ed4211867d14311ad62f485dd0936285c09e84110d69285e21c85d70bc613c40e484ff0142377405146b58bba17a424d8439005a011450b86b51e3e13c427e8af514331e9402f8c5b076a317250bc22b03c6312a208c5dd0bd2126c21c813d0bae178c2b38e4109e2072427f863d0822028c0168047008a314c03b8a16882301dc208859b014200b40228c53142f15b45818c5f189231fc02887a503c603d41ac80150ccd28565668ba717422e7c3d281e30cca286c11585670ada39045d24a11867e283e0d6832c93fb0cfc33cc1ad017a0cb2114c03504e6092450782290d6a3e4478f867913fa022c0bf8af2941f09242b38e41141e2c0c2b68afe941f00d44fe86671e1212ec04583f702fe3112506cbed17c62fac56c83b504e60924017805f0cca286c7b381e304122f82505cb89173a2e0c5ca807704e6067407b8a098846280a503c5670ada39045d84a0380a63a9a500c65705560fcc1fb82491bf2328a4ffcca704920aac64a82131cde327a4fec7a500be0ed41d5820919a234e44d1c04d03fd1a7e079817f02cf06744d1869f02cd27ee026802a93ef032c05f820b003601b21c9c43307250cae0d982f3065527d61798462857b15cc187822105ed029607080a4856f0af405e82b693e7141428e49f18ca218f2096c0fd02e5049e0968019024d27b6148832c93cf0b44308439386ce0e8a1c4c389003a0e4a27cc4dd099213e24f0c58b10ed276e2cf864693ab194c28149c388d6122a4dec23505f926c61b78488898b137426249a780ea01e4263499b8be21822195c29106552636090848c830b13540c248c7860618f2263c4cb098d22e608e848a915f08d42c045c18c52170430448a3846a0bda448c1e9047d21de03c807710ed061603a8073030921de2838574898f119c263486985220bcc7a0483b80f2109c37c478b80f6408a12ec3b5075e097469f8d3501c61cde02380a28d8f01240ff46c3827a017c1da8c468d6f03b44de46a581b2034406b8bc68d2b00cc06b821907620182343c50d0afd197e01d80a28cb306c408181728c5f166c20c4517808237fa1b4c27b03c61e943328a1b04560b14172434181ae084c13d81e3115d09761da83af1319090607e81a9031605ca0e0c5151075064629d853f0bd5058628b85ea82a70a2c19640b786d60da42f540ad816e054c06780ad02c22cdc06c80d11ac22f0c52e8a5b19b21f8c02281c1097d05de352820682c31a54056c153016e058406880ad118e2ec2056c15302c2034406c80cf04ba02dc0568bd702ee) (ReplayFast.packedGroup 6 0x1a8416687130d4a0cbc060801f138604ec3ab807b0e2a074c3a38c2f02fe2f5238ac07d1976074c3a346a58e6a20fc39c42cd8e7e1cd435282cd0e230c443a042cd825e0b34387c16305c90b362fa870f06220b32352c0c1003e04ec0e986a10e7e1cd400f812f13860b1c388874902c60b9400f82c713860c6c352849f0e951c4638a8711093e272c18788a0939717d4166474980fa1c543a48163022a2fda3a0c31b0e8123be230841689871374261475786361d5a3a6c02f00be3dcc25d473f8e6a007c060873f02751d1e3a3849f0e991cfe0e3873e900301ec03e863b10011cfe41f873e914301fc03e8cb71aae0b846ca483f86220cd2400c6a103311e962ff86108d4b01ec03e86a48f1f17fc32886108d8732bc5e5817f18451a966158cb702fe2f420fbc2890ce107d60fa81f70bd519f603b82731ec919c60f3820a89c30d7c270465d80f2109437c45f7843234aa274c4f509d105ce0d982f302e5168e2fb86488a1703ac234c1ad0199116e1a682b6882303ac1e9c1af01990dae14382b886d310b422e4341850e0d021aecd5f050e35ea1a0c25103d208f2178c0e513d50ba62a988ee8593164c29142b58a9e152447542a588e212541b585ea8547141c290425d9412033403e8e3484530fdc1fa8b9082cf2e5c0a18b8081a7161c2cb83e8815b1bb4337409185a61842043c0ed01be2e52005c33f00160b4a042c4bd07b9002e2f385dd0bd20cfc0d6815b02ae054424d843913fa261c1788a0902ce26d4114800b161e2b6c5848b13006a09fc2b6808514220a541458b071616078c06982491142023a042c43907e60fdc1fc8b1104ba2c32005c13d02b6055c0a885e90bba126c4fe81ad067e261c17881670bce10e450489b50452002c0ce80f71e361a4c7808ebd054a0214002803515c22bc4574827f0ada0a8c0438226810b18740ce80f71e361a4c7848083035a10e4504833f130e021415a8ae9166e20fc34f809105be088c192829501590ad60ce80f71e361a4c74b8f09208a0a8c34f817f05be02340488325015e034c14a828b16662c9411182c907be0d7423442a3833a03dc78d8693208a3c040398ae115e209fc2b6842707be280c00980d304562b8c16f8f6a810b06b421c8a0907e6021457483f707f22bac573825d89fa0eec22d408581ee0674039869f02fe0b7c1928271052a0a2c0428b33166e034c1e98a02810b3c6c3498f091e0201cc042808b140609241e98b40810b02140698b41164a0f5c0f18226801706b421c8a0915fe2b645818af915e600d40bf800b1bd22c02005c4270ada09fc06a83f7011a19c450d86d307be0f8400580131076059411542298bce17742f48151035a0cfc24d8987087227f4504815702ce26d40ad813d005e034415182e904ba08a415a83f70682017c1da899718dd0ad60178c6b17d2320c145817f076a0ad21a0c66f0dca199c78480d1005e02340be817f03b62fb45f784f3076a108c223422981a200bc2f38987136a08a46338c6918c60ed421183f700be3f542244229887e03441878341052a07c41144341849209cc068802f06822f8410985a286830344017817f08222862114c43f05e2261c19282df0452283212ec9fd02ce0a8c0d6833f0bd217740a8849b065a179c0d6833f130e10e450489b502a2055c1878271052a0a2c12e8de918d9097609e83410d6e09745f48c630cfa31621a0cbeb18ca19f462d425d81a200bc09e817d04ba19d478f805d00be084c1d287f918b50976068802f0872023404583f90492318463283bb04b90ba62f385dd0bd205440d6833f0936261c21c8a0905e226d409e8c45189231042b6850b06d20ba41928295051630fc1a08c428a1705440d6833f0bd2177424d82f1188e261c62485e7087228244da8c4501a200bc36183f70cde2844372828b0cae310a151c16701a200bc0d685dd0bd2054424d843913fa282419f82f102ae04f4151850b0cba0fdc20f8a1104e20a5414586a50cce19b43378f090cc21b94046817d03b613cc22383b513fe32b2352c05d00be0ed46568213193d197615180d1005e179c0d6833f130e10e450482f1136a331466083b500be19b433786610dca197419642b5856a091c436465d994609fc06882950516326c65482131401142e09e81570bd217740a8849b13fa059c15185e7035a0cfc4c3843914120bc44da8369039213c2208cf7301150da60d689870d6e32fc6528cc7065a15b414a828b193a0d0465542e985d2020c0ab819885470344017805100e606b421c8a09067e261c2f3819d01ee3c6c3498e2b1e1219ac02f83a5136a09741518369065a09c414587cb1afe109c6c64369854600bc06880f7033a3c6c715866b00be1a4c7848073076a104434f817f05be023419283f705161972151c0d1005e03dc0ce8f1b1c5619ac02f807305460ed41b48411986e306461e827f0f1d0da601780d101ee067478d8e2b0cd6017410986931e121a7c0bf82df01160c9412482951a1d0a8e01780d101ee067478d8e2b0cd6017410986931e120a8c34f817f05be022c1928249052a3432151cc111cde301212ec0d1005e1adc27e845b02fa272a0b3c1ad0bba17a40a8849b087227f4504833f05e2261c0ab815b027a10441b48075033a03dc352878b04e20a8c0b3878f04ba142c06b8a03084e274c604450b835a)) (q (ReplayFast.packedGroup 6 0x214a5a0c0e500e1284e509849a9673111446c4b37808e066239fc1130e7d27b671a89ed05f1283e71a8291141d2cce26489208e03119c3804b2f8c3a186c49e4aff8c362bfa261c46709852cb63508dee91df01ec04080b9018a23ba592cb0905ed2c7603e80c101860cb4589c2f905f601fc5844b0f80fa01fc17d4b0b817203040ee4b09857e0b040154b0780fa01ec0cc494d8c3a186c4a64b0386c20faa580c26308c10af628485a1057a168a56bc22115ad2bfe30c861d129d247e26884c9123d2946311802b057e294257cc36107dd26c64b3855311e1217e4b3859310bd241602180a091cb134c26489048f632be42458e65023a239425687b08a4326c42904af98c1225720a3c05b028d2bde04d838708352bd671a82f9052208fa579cd2504262d4240cca9910312bc62f382f6830f04440c34aeb80960e32574c36f05452b66026804909190cce18b83328b8b162c2e2486395b2253c4318ae38c3a2b862c9862895b3132c268893c91c3188c4704941899613444a04ad782be0bea56ac0df01412b4e0ba832d05f52b462fd85cc902f155440b4acf818e07522b8c5090b4215c2566c045014511fe24f847f0c112b1e18b8334958b16342c589108b9318a42e484828aeb16342ba4ac186ce0fba55fc1a9035a0bea55dc2f7036605d255cc09d04d52ade30085ea918f188c463482b885611822a7c5590a9e20aa55ac0c9065926361c3898c95670c1c4f84ab1850e0912556c025004e0914065903a9543031c0648aa088ab11540664aab8bda193c31e4aa98bf20c5c3244aa783760332551c61f0c512a86122802920752a7e0d8810302e92a7607684608aeb14242ba472588ce1c9254dc02b058211ce23985ea953315543034a93803a07fa4f8c5ed13e12a262298502950f11541c1c38308352a163f88115126d2a060d480cc8fbb127424f87dc94fb0a1c15d4a7b81fa04aa53bc1a903b529d60f481fe94e7036c15744e9884213a2521c59914850d3e07a834e802b015400a473f89961cfa0b6c1a102d9103e071840e85d31524174426981aa09a2538c0ef06d1142e145850a898b1324262482181aa2082440c27d110121c6213887089d7069c275486d805e21b20f8c1f104190f7620f83dc948f06d45234a6f836a05d2536c28d1bf90a8e2c582a294d706e44c346b7835e1ada25dc0d10975299e03a862100f23b9a532c1b514910956148825494c7193c3d247a180761e82530c2d10f1d21de43b859900e6162403b824d0e45297e03a807705cd21de43b876294bb2c741098ce090ef162443b875a94b715342c989f294b30a241074a57804a00640ff4a3581f600640138a3494ab079c10640d381a6160248ac1b909e123a6024812a91af235c4b385911229235e2c6858b121d1f6646b81150fb10ad647682b511d1197e06e865e825b06d40964a53899e396a528c5eb06ca293e288802a87bb0d641fa83dc949714cc4f54a498216399a523c43509e129160818f368b6f165c28983e70afd16d62da80cb0b6d290e11a8266948301041e5806a8be717cc3034a3b831a028a51bc18d02e90bae08789c284ab0bac12a4a3593860e3a4c8c0f31e350d461a889908717270c1c54a31832e18f200ac07703c600521a7c03502fe045a1a3c34f068d000e06b821304ea1be4501866500060172516c1e3113d28ae13d8efc8d633c9410343db87b61ac238cc4cb0e3128a6283858b0a39146e282851a944f166c04f841a944b0e942b24a23833a3aa250fc1130909286632d8378942f0c5c3254a1198422b8c10b8c0a941b084c66d4a0184ea227a4ffc30305f11ea63d486e093fb00ec06e806a93df38941d149eb88760e8a4e9c40713a30d841f449cb9cc60822470c3050c7905b625e816c8fc3037c0c680a08f43037403647738f421dcc08987e08f43044408a87a09143082c01080cc8ee3188c180863c8ecb194c7184761807a01ba240c3750902172c29045c58a0e146a23fc5c508fd1d760d68a088e4b132426e84c08d230c2c2cd809f04d50f6600c83d88c1f020403f8690865f183c0fc87250ca21d7419786108ebb1d843b285090bf61c6c102852d0b421dba392c5610e491d5e6848d230ada34b2392c60f0186008410481f90e361d841028d2a8c1f07e42a387250eae183c38d87610aa21da23abc7250e361d842a885ff0ed11cd632886fe8e4b1cd42fe87248e6b151c0fc860f0e4b1d043b4460f8ca2183a0bbc17700c10cbe06280c3010201fc2ed85fd0b7a161a0fcc1f9065e1c920fcc1f90e691d4e21390168e831c6c2aa875c83f30b3419f834d03f11a96470858283f3091c00b802103f2030c104807b00fe1a943a082e1176a092466e474b899218a2197c017004207fc197474987ae15c23a0ccd7189a0b14664473f89421c66233847e8e230f5c2ba46a580f601fc03e8ba919160924646432f80f601fc1a68264859b030c060873f059a1c443a0832f003e030409d81510f1e1c6435086a48e831c44166873f0e6a007c060813b01860c940a887408e8f0aec13247418e821c6403e875302c632ba3a0c0c101721e9432781da8e231cd438882cd0e6a1d0432887468e83030400f813b0e820b343b4474786361dc23a0c2d10f491ce61358715818602e415d4713802e1b0e01081fe8d4b01ec03e86c2859b030439f87350186) (ReplayFast.packedGroup 6 0x2f044168549105d2f062a8855512c92efe4b5854d12e52ef62ab896a976f08640324bb5804a048a5d9c7ab02451b1e71186c682d303dc0b4423d83ea08f24e8c43513a10aa67d882a8976319ac36684b0975f00bc02f4b0388562c0a5d6c1fb15b92eae00c8baa948709e47408a429757009c1c64ba9858a2e1a3ddc029004e1eea5d3c6d10cf52e96185859915550f3607483cd08c21e8422c842b08312e8e0f7828f04112e86146900f1bf5170e14b820e8883181c2e1851c840301342208200973f107c2244b7d809a08025bac64f0dfd2dce21a83e88ddf17a42ee849a89cb13940b48ebd0ddd2dc6310859713e12d86237848896b701344834b55835201f40768ede9677166c15b4b3380a23fd2597ce6304192c7629c84e095ff06944c844e781d206e42734ae380fe0a3c066470b875e0fe43854ac5820629ba345c0310d150cee1a2833b0c792a9e071842b080a2a66051801d07d12a5e06b806094e719ac02f4a718a1a22ba23fc4d108fd0fae2be83ea91470c0c4514a4f915e08d457848af8b3222ba521c27914e5288e1818a42941b0f04538488f8c32223a469c62311a51d4e03c8752897f038c25f49c184f627024d8c3ab0066017a355c6ab0cd601740028206931b01d451142b385660ac4066495f899a18a24aec03d00d5253e0768f42929b0a34208494b958a25da325c4dd0c9524f6020806e926b01ec0408418925717745094921860a2c72466c101033121660d48e668d472164466469b805605c458946698d461a6c334488f8c3a187c44744738c0211ca48fc07d00fe38d2483c081120d242e143828d0b010b8e11182e28d373a2c54b82490d3509a601b8268836306c4081813a920f0d8401548e585220912113c56d044d234e01480251cce3a7c0648875a07a02c2435cb531ad6084c6934863852a082a2dfc2990b7d218621c83a290b30c44454482786260cd2400c801185d201618b88268fff1ffc188880490af2c645068ccc90a735d45b082131a651fde18b831b0fed000e02a8002904f0c6c43a481996aa35b41098d2a902f11bc015811b0915204e04f84169003200463d478d86221e32400c13f16bd1eee16183648f6b012c09447ad863621aa3d5c0ff020217aa302c0bf01920772301c1c5154d12e625c8d11042e2cea2e0c311114d12b622284ac8973085410c8b26895b0dc424e8dc488fb0c8448343818b3218843b240918a42073c048847d097214841c0885f13623dc447984ad1ca61eea25cc47d0122163c29081c9097224cc25387b889732bfc2e08507094e180c3d584b90f21180e25388e50f591706490850715fe22c425c893888fb163c3da89770a0e25344a8897b0972232216bc4030c790a8e3008544812311f415180910b8217a4245811d0c060b5c15f812110010e061c084531cca123c23686050c66064c20d46058a06064c70f84148123024430282a29003080467a460590be25da048c2a30a42193c2e085e90bba22e404845c1854617042f8c18b138517062908305037e27b22a5c54b12e50af62a9855510150a8e15e858f0c0a0a8c4cd89788547170426582a30be2254a302c9390be218142a4855312620e7446c452d86ee14b215ec2bd10262534430893710022542409c521039e177432787b10c2120462ce8aaa857b204415e447d839e148215ec977126e218418289510996119c23e897b06ea0af447a839d12e512e62fc8629142e12e42e648118a42073c3dac52114c61ec60e482d28c1317f43278e608a5b0dd4469445788ae114406645218a422554290852d0c1225a43d8849f095624ac72987b48f6314b429086091ba625a2304c5210c12163c48f460989922512290c6090a4214b44088b2f127a257442c859308d618a4266890b0bea1ec2408c85f0c111e1630085eb0e97143c52746098a421d2c304895f1ee21554413474b8c1214843a585f10f0a239440c47859532204a3a5c58b0c361d2c314478386fe1232290c8630a4213243c184ab093e204457188530f09204629084c90c3a26323c1cdd310c514864318521129e3dc42aa881a8a43204457f8e5310c6205c2f885211bc61e0a40bcaff10ae17d4290481190c6205c2f88935093e204249ac8631336205a290c5070a41204654c88108a43164c2e684650a41218e43184c90c3a14b4430862890c714b44a848178c12205c431858b1295205e49a881714511826599852d12c21824296886109a2253431448618b26162c4304b338a5a25aa4a5c49f09a217024a1c0db0891209625587a68c1314b449b44798a92155441242a38c1211e4151494183960332494c37706ea2342296c52d12aa14b44ad852d1252217c4934929927e23962c5861b1003132c314474b928224a2296c74b14c2239429687b51002250c39f892a8a5b23943a586510bda252c400852d123d200632885ed0ee220042ce491f8c3618a2472c74b0ca217b457f8b33129618a448f880111c92cce4c6885f123926362c586289297162447048018bda23842ff826308d6097c4c6860d13860dfc2b1811b14a203044008a128e971d2c4b688bf128a137450b474b95fe163c3a5894a95d3163c314494b9296217c48e862890bf2ba412f458f90be163c2c5885c8ae7141c2b9491d89a22cca296c4d10992247222ac2050a59113e227845496930dbc12f48539ca6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bf45c0805303460b145c3828f0a7a2e2433e86f10b5316a42b689b517251bf61cf86fc97d72e74065842717260e7c720850d01a50e2e09d8b80808301041c54be9878a14e44fb83a297cf039c066427d80ee09f477a49fb82a22e321b2c36513f52c0e0f38b8495eb0d345c64ab78c8a13a2516c0d900c127d606d844c8deb0d645c886e3877e28822d3c0771459156e5c484e786562e0a231c4011605066e0558527042a28ac35786c908c615b40cd8b9288c70c3c29382150e8209d432185a7084610a45ca8b990372118c00281e317120a442738acb00c219b43308f270659118e293821504ea081c35786f51cb2156a12ac27500aa227c7b28f0703c2078c3788b85048e2e242d4825513ea118c2b382ef15e905de2938177156d066e0cd80b30dc610fc04389cd8866149c10a827514122e2451586af1d7e1b243328b850b52159c560840117221a544e68aca8dc702cc5ca8367086637e481d83f30ace112432186f10dc52f8e24b8b9882ef0004006817697bf01e420f904c97b70b145c04bc997022ec65258b8c8e632e343988b8494970b1c0a881031706067c4d08b8e8dfb0a1421183a3092e14945cc8b970c8a069c2d684e90dd61bf2460c3bd1495129e25384ab1245226e10c8d0490df2304188889a900b0c5c18d886e8f27124424a8e628f1b1e343c946a3900a1a8a40cc30310312df624c85ea827304e40ae4229845230ca58ccb19186a0fe45ca4b1987fe0fd45c947a981b21ea45774b15803a0e8a3a6c0d10e9904ae021812a960f1b7c82283de95df0fd45cf4ab78506085c8264aa581b20ed42268fd500bd07de10881f704d92a462f682d5152929ae1b0838e941709fc5054a2599ee333410b8b1890330bf40d982f6897312e440c4a11842e2c8a4c9ca1113262bbc1098c149327264c10a8ade900f2f244038a251792201c58b48b581d22572444c889062222d2512c21516292886020806c940b0e3c0148b7c93f3006c014838e91ab11ac55b47418e821da446a80c10172151c37f865103b619442ff8b0b0c1a184c31a8157160d26ee03d807f0c6618d41364993842e0864605492584922ffa46ac54716ea1da2307c5990c1d22ce2cd8de0900f085c10c8cca8fd701fc03e87dd86020bea2f9c029004e0b0a2aac30304a60a2c71a81b30199128e11a8303144611e613680e1014511061d5880685e32e8c5e941d185e211e408781d1094611045ee815c8883155422084a30bbf17b45ed45d5867e29aa220c2f102b611040e8813d08f217b44d289f914f200c406b85de89470bc423c82a902b61dec4d2803108f20bc40e885ed09460aa4220813d13f2175455e80d90bbf017c3328ed517aa2a9419f82d48bab173c2ea849b08722a722aac5ed069a0b52220c1d109460bc423c85cf0baa0e9424d84390552056c3f589a5076a2a7455e437ba06a1512154c5ed0aca2a520e8c2f108f2054454a87eb05e205440a78993006204f40e88a8b01b2017c33586cd055211ec25884f5092e2a42154c2f102a211e45d841d185e20dec0e88151029e264c018813d0aaa177c15482b183f62882154c271066218e4318824705620d54534829501ae28f402f821305510dee2aa82f102a2053c4c98479152a17cc3ee87eb08822a2c06c837b17611106178815108f22a540e284a30bbe032c1e0846086f705f41788151029e264c018813d08f21a2c02f80110cce19ac32d86cd06f20dec259859108811fae2f68a248fbb0bc40a8847908f62ec22f9c2f102a2053c4c9803108f206ac251813d03b6033c06f80ed13762a2c1da805f0cce3a5c2f9847b124a1f722f9c2f102a204f41a78a9f1409128e178813d08f217b427984a302a2053c54a899300622ec423d83af09621b34335805f01b2235454544a388f2128c2f98f710bde24e22f9c2f103a6173c2ea849b09b6128c2f685ef1166285c49d44a385e207242f681150fe20bc40e4811508f2128c2f987db073a1faa5d8ca95124a1dea4c0c04d13020e3a46ac3c10ac91fa65d8805e8fbb17b42f781150fba1fa425188d48ef717b42b242f188f20bc43bd4bdd878a2a52178c0e505e201c23bdc77b028a17b416c899297b70e742b042f185e20f14519477b8ef617b43de477b8bde1e9c251879d093e1ecc08a847917b63dc43bd4bdb88f211ec2f681cf05ba2492403caaf009a201a46ac8d5022a1f5a5ecc40d0e6d2f5e784808c97ab068c4c84925952a0ef454148e381b226c2394c5f50c0d177e2ef8728904701044d948078bde26ca2efc5cf0baa06bc2ef47a3924a12ac3d147af893e129c3d74799893e129c3d945558bae18e448f82cc88f32f542aa87990946127c253880708f21dfa403cbd5022a1efa23cc1c9100e208c1ce84788f3315542f688368aab1e642aa85570fb217b447a479997aa17b43cc84a312d51e662f687990fb223b23cccbd5093e129c3cc87d9873a2f5a3ccc5ef0f32238c0e487d897af17b45df4bd58bde2f5449685ed0bde155449b4bd58bde2052521c0db14852f4e1518bd1873a15925e6c50d0b0111562fd84549797135c314494d84620bf2390c01b0e4110f621e894c97932c84669821319d12f1e43a836101612f164e183fd809612221fdc00701b2018433786e50846250c1fe83fb0c51253e03f8293129d2f0e0688060977f2f045df88369783) (ReplayFast.packedGroup 6 0x38ac06780d70cd603345c580630512085c5c3423f83222e5410181071702007c321823f171618fc0778b8f206a2ea211fc02704060e8c0c88b9507862b2c1e08b9b020e2e0400f8643181e086400081a3171e021c153819b17390646013820307460e940838b810502007c21f8bf30e622b2c0b381910166068c5c7850b171608fc1de8b91136219bc372844907e637e458c42e180662fcc3d4844909c62e4a11fcacb172e2fcc1d289ad17362edc10c866d0cde198437282ab089a11242ca84f70c5106460138203020e1cc4565816717e60e8c1d28b8101e23c6c0008e2b084619ac5ce8191136201945c38b91042e23045cd4001804e080c1d183a5020e2e0414080f1047e3c6c5018e2b000229ca11fc10702cd080e0838b81050203c420e8439086610b45cc8b93172a069403c8bf314061cc40b38aca833f0f041dd816717363e845c84191804a108c0c8416d82da2e2c0cf8203170d06466ea8b9c82db05b45c1810b021226bc4d5819f170e150c0c8419f820e2f6a0b6c10717022ea414081071702068c029822102be05b433e86f1004a37545ce81910a4a14f42d44191804a08320b6c0251baa2e74214842717322e4c4da85e71c8d041e14080f1004e26bc4d58103020a041c5c180750322067c17f8b9d051a0a64149829717162e3c5c48b87181e0b8402a8497173208fc5c9816d084a3ada17fc191020e04144d789ab09d62e2c143828917122e1c2f586a705fe1494515856f1596085c29b8b9a85ff06442758b8b05122e1c02a819f02062e0c03a82810bd62c747be8bf3172a0a2c5c7828717120b8408282ff0196009c1d18e4707822e645cd86450a4e22722f5c103170606442758b8b05162e3c1438b8905c20a245c381e301960a040138f010456159c2b6903b172513ae0838105004a26bc4d584eb170e150c10644eb832202f400c84eb042608545658f4b173513ae6078497173210a4500819f02062e0c03a82810322032c0838105004e26bc4d581fd07e30e9471383e3973608961dc8b9683fb41345998c170a4a00cc5cd84e11721067e081819f170506460818b830322067e0d08be28323007c32181fd019a021c0c88b9d17f22e2c2118225019e067c5c78aa5170e040c5c1807504aa06445ce81fd154a2e1c0818b8300ea041414080270a4a149c1d18b9b1c8e0e9427083c1078a2e5c5cc8b91172a198c565419183fa16f44d589af020a041c0c84225803e190c0fe80cd033e2e3c5528b87020e041401389af135617ac5cd8e27078a2b2c1098b8b171a0cf433c41fd87c62a945c381fd09d62e240f1841d017e067c5c7805502062e0c03a828101e210e4219843b17322e4c5ce81a1097a15b432083f1044a0b7c43886f51596084c5c6868517150f8e5528b8703fa13ac5c4819f171e040c5c18439086610ec5cc8b93173a068425e856d07c6206a0fecbf303f914a62948b8c89d72ec42198103170601d4140841d154a2e1c02a87cb1d9a067c5c780f1004a2e4c1f1824505be05b427543e39726107403a828100aa19041128ef51e3e159c1f184bd09d710e45cc43e3883a009c00c83e307c20d641f98b91071a0e941df83bd15962e6c4d0821700c9067e0cf843b033e041c08289af1356064427545eb8c86085410b8b8b17ce2b2a275c5bd033d08fe5228b7c833f007c321819f019e2fcc06681fd885a2e520cfcb9d02062e0c0cf8aa5170e015403a828103fa2c743e586eb02062e0c0cf8027003e190c24b8b99172e191427584e9097a2e545c98413089e37e20fec601173a040c5c1819f061e2a945c38055020e041400c8025135e26ac2f5850d047e2e240f18b071102091c0fe8b84963b041408184291c8e2e62583c07505023c047be84271c822e4a11fc24513fe08fa2a1c53d0a8617aa140c28104e22a96012820885032e1c1408b8f04ea2e2c00f850b170e0a0c21d8b9c948b10dc2bc903a934304f44d08b8c91e70e9427a84210dca27d246ecfd513e921f60d281a1034e2e045c18b8f10fa04f4522487d80661abe27a84211549198e02884f508422fcc37c86dd10fa308c271c3f31bf107be4d789ab0f262e640f98b9709ea2e740f78b890052006c27183a3163a0e945c889b50b0f108c21f8b931632308c2b68359160d138e5ce8b8904fe01dc5f980bf08660e645c985870ada138c0368aca89c713d42118051076a23cc46e844d09c6198a26fc5270506085c10386af0dca1b2426f456b8846109c5ca856b172530b602a8b8900ee199437c8c2b971a309e5c781a314962e0254bc213152d308e5f9843f17262c6420f844698430a347a1422784fe089a60eca59170d306e1da8b9698330b145c74bf381b22802321cc190c862fcc5d44c19835a2e3a60bc217050605da60ac1f504893046200845c939b0edc4e64c0f81ae2802605c279055d28063988aca93c714e410549cd88422cca321c1ab1701094612882b883371d040668a0904e20a541458b89170e2e2c03b81e313c6081c06b8a010d5e066c36483b70c862e542b689cd1725137e1418217083a10e421684330b5a2e645ca8b93076e03645ef84df089930260758b8a980721e45c24bf981d6112a5fbc41f06b20f7a581cb0304192fce0638bef960608225f6c3a507620e8c1af8b9093c71d0429389e317391bf65ce842301b6149413880cb073a)) (q (ReplayFast.packedGroup 6 0x14432186f9034e28545cc400f84e20a5c5ce828f17120a545c781ef0e622b2c607842708522e4c5cc83c107762e6c5c886950cca19b433082af066213f435b817d001e291c5c141ef8e622b2c60783a500ee014400085670ada2e4c2318b9100660184332866d0cc20aac157824704462e3419882c71702068c37c8429173213f435b85210ff902ce5c2810b03de2e6c3988acb043200040f380b316b62e441d8880a8167079c0858731159605ac13880cb018600045c980b30d2a2e44026835f005507be29c8b0283bb079c4d1416b82d62e54321842d019a008c3a08b9b0a720f04209416d84fe2e320b5c64302d62e6c3a080cd047e1cc45658b9b076e042c10c839b101505ae29c81ef0a72190c21d88a082172e2c0858b9b02d62e1c29c8a5882d707745ca8b8b0c860ae40b58423083e2e745c9828d010203320b5c2b9171a2e2c321816d173a0a340b580cd03f20cf43f5416d971609445c4827b03ba2e545f987311596014417f80770c821bcc15c864302da2e4c04080cd05162e3c1628b81092e2e5c55b8b9882db2e2c0b68251171209ec0ee8b9517e61cc4565805105fe01dc7b28f910c821b240f182590ada0a2c2d7822b06362e3a17fcb8d1716266461342b984a22e240f1827b0e622b2c5c681dd172a2fcc5c580510196107421c843308762e645c98b9d04b209fe52581a51701096603b8f651f220bfa0eecb8b0c86042c5cd842d04fe2e1c0ee83c108c2283459d82b7135e2e1412c8b8d15560b5213fc2890a7222820eec10b173610b41e089ab135e0d1c1038b9d0c863eac5c4827f141a0fcc0b681e305720a2c0ee8b8f0806102c5c98b91084e15b41ac83df0db23e44378822b063616ba1a3c45d0c2e11821a0c3c7182108965d1887904d907764d789ab068e2e320b6c10b173614942b183a502da2e1c0858b9b15ea05ac5ce82830c860f041de8b95172208947d581dd17122e6403b820283bb190c7d58b890e622b2c0198b9517e605b45c3842303ba020406684970516059c616805e83bb2e542118bf30e622b2c3218b931632161c1ac856d09e60f7c36b81dd1e3e04f44d84225887210cc5cc8b9300f2080e1de8b91172e0e943988acb10fa198a0b6c52514b1042e0858525183a042c3a086430a4e0d6c5ce410b8e622b2c085821718062e1a085c449173a1d043988acb0c860d045c382031f5603345c4810b14563afc332816d0e620894565434186821d0432183a120690d0660e8449173a1d0432182031f5603345c4810b14563afc332873115962fb43988acb02db019409e816d02cd080e14187410e622b2c32180cb04061cbc21c8433172a2e645c983b717be137c0d081a703c62e0c5c78b8905e60d045c244498e82190c1adc28d06b50fee015835f06ce2e445c983a915dd0f8e03689f7162909465c58b85050e094217fc2b9048e089a0f7c1ef13c50a464d789ab0f260832140c3af172d04ce1098c0f0002190c78f8065027a04ec0b34057981e113200acb9100660ed421f821300ae1ea45c98015079e0e4a00ac66f0cda19841098275181e190c219839309c22e444798b99092e2e045ed8b8f055e0cc419680330cca199c1da821304ea303c02889ad05220a645c48b9d00ee108c37c83fb0266005212ac3af172210b4270420797362e341038b8b0862190c39880ed159609541098b87052e14d44504255972e303c218828107c62e2433282ff170e0a5c12a43e38e622b2c218800107c601941f8c2c702cd0f8e1d78b910a66138217fc0010c863afc5158525058e2e041628b8f05320cfc2dc856713810a06321894e84ab14d411fc671170908261af88c0840f29b45c642038e82303c5c58bf3172a190c397810b8216067e4fd816d8002190c09d410b9702303c5c58289170e0a2c60c41079cce2e0a059c64315c62e2433686610cca1bdc0288741019a40d414b829517162e745c78c0f0432109c41d8c0b0632282a055c0ef184100360008021002e008c3a08b9b0a660f044f740018e622b2c0008525020e2e041408027003e26bc4d5816d170e0b145c78b8d001a02ac0d2819d02622e645c18439067e0424085832b0a162e245c581e30426081c75f866507e20192006c107170205b45c38b8d058a2e3c3988acb0166000429282810c86067c0068b8b067a0cb2006c10717022e341628b8f067e0004006853b0a7e0a0405985250e622b2c0838b81058a2e3c0cf80270032007c0128643135e26ac101400d8502303c05980010a4a1cc456582130b4e2e240838b81058a2e3c5ce8255001a01d419884e6801b303c12a82af001a1ac4360419f85160a445c58b89181e084c2d3416d804a1fbc5d1820917162e2414a8c0f02da2e3a059ca01020e067c0b380b284072a6c192419f883a00040838b81003e0094321819f017a080c5cd8219042e2e2c81a8b86840714e42998b87173a0b141098423171e2e2c2948b94833f190c1048b87042e084c5cd8b8b0a6615ac5ce40b3833e02bc05980010a4a041c5c0828101e2019478d8e2b0d562e1c29c83e2833f02cc0838b8101e225f20c8cb8f14122e22000c107170203c40138203074606445ca83c31596059c00080b3015e3c6c74d819e8003009c10183a303222e541e18acb07762e44019810702ce0f045cd83a5170203c400f8643047e2e640d28f1b0002) (ReplayFast.packedGroup 6 0x94e0248045033109460d681db017a0c9211fc5991565088e07e8174840f03f40d481748407010c05141fd8b0a09b421b89d2802b00540fe85530a9d07f62a5896a83f3173c2ec8616833f00fc037419b8b3208d4181826c8323341c5088cd482ef009c00e81228223044c08887e482db1ebc3d14167810210d41e941658b361172099c599046a1612098c5970b361482085c5ef0c79041e2cd8812816710840d386f8814f0a6423440878f1a0c5c18d878880af166c20d4015856a0ba447a400f81c2094c1b5400d880a029a002c3e50007165c3434001800a03ac5c5800104e62e2413c8b9d04ea376c5c34001833e001400080870842108c0018b99173a2e1c5ed8b8d0baa2e3a001c42108462e645ce854105210006000800f170d00065c2819f0e622b2c0b38057000a033c0598b8b00020cc43bb8057020d000602b800d002a000c083866f0dca00140cf8b81010e06945cc805701721cc45658001135e26ac248810b02620b845c84131809a0d7c01584951c45042e00280870e62306c5654107800a021c06787311596306c032400381662e2c0cf8b810e62000c56540b381d6001202bc0050e622b2c1098c08802b01dc03a855a801f001405e8bee801b2e3c0cf8b81000a02f45c282c51cda2e1a002c107000a10e40b68b98800b00145ca87311596042c0078b870426303c32180b3171e28245c4800d0a4a28ac75f8665172e26843a7400d81662e3c0838005172a00343988acb0216003c5c38213181e190c02b8b81033a06945c18b9900fa0a9c5cb8167173a0ed40cd80651736138400a4057800a2e54006800f170e042c3988acb092e2e5c5cc83b509ea04cc3708056816702cc083c005172a0034085800f170e09d43988acb0426303c000864302622e240838b9100660eac5998079172610cc5048b8f058a2e341638b80820f04c45c4807f000a2e54006810b001e2e1c13a87311596303c028864306be041c77a8079172610cc50480cd171e0a4c5ce86fd00f22e4c219800f170e13843af85271735041e0988b8900fe00145ca810b0c86041c0b283a3141203345c782930df905963988acb00a2042c607800f170e09d42198b93042610e45cc865d0d7a0abc19880cb0c8605941968b8e82cb042c0078b8704ea303c3988acb00a200342198b9300f219043798439173200145ca843b173a19142748b96826300145ca800d0216003c5c382750e622b2c1098c0f00a2190c03b81e30b4e19f477a85251f221bc478f805d17220d7c083839313d60e8c5c98b9d019615b4521822b0b560cc41898673171d041e3988acb0216003c5c383a50265017601983ab14590016006810b001e2e1c13a87311596084c60780510c8610b400282070e8203341498b8900ee017477a85a71e3e149434a8ded17210176002842d0c86081c3a080cd053230aa002c7311596042c0078b870426303c00281070a4a37b45c8803302ca1b5c78f813100b905960fc842d020e14941d1835702ee2e4c5ce8643000a30ac5048b890ada003474183de820f05dc5c98b9d085a190c0fc8005185628245c4856d001e2e1c0f1800d021609d43988acb0426000451586a71e02411411582df08ba0fcc1f08165020d00160bb8b9300f210b4006810b001e2e1c13a87311596084c607864303fa169c002819083fb042c0078b8704ea303c0bb8b9300f21cc4565800d173a10b410981fd04062e6c2928255172d0016006810b001e2e1c13a87311596084c60780510002190c44f8005058a3b448128b80840705dc5c98b9d085a0034085800f170e09d43988acb0426303c02886430a4e066c5c78c2b0ea620ec18b86bd181507e60bb8b9300f22e74216800d0216003c5c382750e622b2c1098c0f0c860e941e0813303fa2e6c36086fb0a4e066c60585ad06322e3a0bbcb9d001a042c0078b8704ea1cc45658213181e07e45c7820307260e941e08b9b17b605dc24b81a71731080e1ce800f0c863b84085829d173a07e414d8b8f06ce02042168b87000226bc4d58e2f058a2e0424981f5005600b40fc8b8f001a042c607800f170e09d41628b81092e2e6432281a70e622b2c109805104061c7c76842038002190c81241f9885a00343988acb0216003c5c382130c8628240cd8b8917360f041c98525068228ac5c88ebf006619941408a96801b042c0078b870e622b2c1098c0f0c8610740cf8bdb02ce2e3c5048b8903f22e540068203173a37b42138b91172600cc1c9805d078219945cd8ebf0a4e28aa0fcc1f91732003c5c3819f17b62e3c211841f173a2e4c04082a68407190c0068b9d084e2e4c770841d001e2e1c0cf8bdb171e28245f5400d83f22e640078b87033e2f6c5c7800d054d07e60078b87033e2f6c5c78643084210a42128b95173a2e4c14c8ee082630004321813d02620e2a0f7c42b068102ce0d18bc8801f003c059416b8a72158a007c16b052e2e74085800f172a108c1478b8900ee0a545c782710186303c5c281e703f207bc5cd820317320e7414842038e622b2c0288001034e273437c802d0dba0fea0fcc7311596042c0b58271051e2e240078b9500ee08645cd81ef8a72080c1488b98801f05ac0858731159602cc007821907822e6a007c271051e2e2414a8b8f074a032c60787311596000400781ef0cca01941f88b8c83df01dc60787311596))) (q (q (ReplayFast.packedGroup 6 0x37424fbcd270286315a4f7c5810b0602040e049eb9b9a37141db8b669363334458f821319c926766fa899c8f471e8c10989b08f47353c3d18d6e93cf365c63b82c51a51278e20d8e7e93c302f406381d6903f03a4038480f901e0f5c40f4445888a245a4ecc0cb1e212736076845e93330d6c4cc49c1877a097a3f7c7ef10e20a1c60a45298fde1a44513810703d201fc026836116b614a4556473980fe01ec39c49b98b96120a4dac07f00f609b24d8cb4f16ae15b459a4607823a0c0c48f85ab057e08c471a8819044517d62fa82bd0c0d26be1188994935b1fbc4098870935709b4558826e9347084c6b249a1944e241c08346d78dae04443d349998b6a36c2272c0d109c91cbe06d872e88830e942204835890e20d240dc1b3103521be181886e8f0711b43c141fd83fa1602385c0511da10bd63118a9a85db0bb417a455580f61552272c0370e1506860d084e484ab051412a4441876e1102251c599094526565878b2492fb026c02747638c6618d4133475b8ec627843ad40a584b6029230dc6190c350af65e0839d057925e6638814316951a9e0d9898688c717a42ee89cb0d4d0fee24583fb0b550e5e1e78397072110a6214846288fb0c0423e45c9822a0ddc2e4477d8efa099a4afc8d109b21f6a4a7c9c302ee0e32085c59b0215250e071826a925316ac4e1492592e2163448948258ca6377a3ccc799104a249a41ac1010f69127e24f88288c37186c41a43db87b602c2490c0bd01451df6566826a8ab702fc06481da8aa316341eb85708a930df440b44a783ea099a0b6c16d0aa21524253877c87b70f6c2ad48f3978a00aa01ec03d091923b633e826c91c32384245848906fe16aa470c46d08de16ac1c3848e8a1f14442f2850f0b56122a37bc2670dee09aa1c6c53d071a097a127c595049d23561818a4e919b041c513804d14d51e16238878488fb11f459241839386043c0c1488b91160e7c1c948c1918223d2463c4dd1ca123062ac872885730ae447548b58b6216cc06648a9817a38120eac0bf01920752450c16f056521c6185887083bf077c133489f8aca1564561489d838222ba443c58b11e10ae62c9884881230f9415c80909107166c559487d8a0a2b42439c30916e121c62cd809f04d91f2e18187ca90df08d4578813290c7186447b452d91b614b4476462f8b3218f21b1c231013e218c1b1836d0c5d218e182852900560bcc466483b86fe122240dc2f31d59204e0758a7c8e9316343a4480b8b321602402c61d12bd1fbe185809f0b3609ba3eac98b0a951f4611d8e348f9f012c59b47cb846a26f417d85e70372261c457429386b636fa11ec57f0b0a0a4c11e47af90f6111444144858c4e12123d4c03d00d91e8e2b68d668f1b01f45404789952a15663c482bd857a23ac2ac882c8f1323d45de88368eef19f4137475f90ce0a84465475386060bda3a7c2a110c91d2e237848c893f127c40a46438bca190a398c1e70e3d1cbe211844c8e3f00fc0ff470f93d2032c07746fd8d0e0d0237dc133086e22ba37bc04503fd16e645285b91191187e30c861f11511bd62cc851504661602379c303046a26a21f5c43707d50f8e1e28be90a7200a41f180bd041519c603a89948cd319c433487d08d37141434d46f18a2614542d546eb86020bda36cc0150abe36ba36bc111022a1de2360c92500011af61938b0913d91ade1938d928d630adc6b440ef81de11821adc35b12f51aae532812d09151a9e2ee85e70a891a6e2a6851e879b06d475641478952051a1e4c3c907991a5e07280f88d2b10dc1f4467d8d2a19f418586970fe60c4438789528d2f1a5418188a68d2b2b1c33e468b95ca050c5f2468580f6099233ec685060e0c0c18589c3021e21cc33e87d28d0b0c1c34288b08d0f16cc3434685860e22dc1858303060e1f4c439836b82c60daa33eca53116d19ce02689d88ce31a5c334c31106361f52270c53109c1198e2358def0911197626d8a168c8704343a5464192c2128449b4617910e04543e745f792f2162c4b645f38b1623122f5c7b70b161ee22eac317117516e6413897a8b5b201443745ab8232047c0154455857211522d4c5ef11a9169e06b8bb68b0f108c4a14573842617da2b5c3f517ed0fc632883f0847f188411f455b9d7219a22a9c07b2081153e3108ba48a9703445d74543805e2f0a2a0c14115fd005e01180168a7f193c54442078316081a29ec46b178914ee310843b1c823ff4058453581c62f62294c3050d3509362c9824c802f005c49044f78b1615ca261c4cb0985024e0498a8689d70eec4bf44e99ca605d2273c0df1475137e0248e568957056445a43438856304219cc339068511a6149857d1121118e0d38645202d0a5614a820e88ab14842cd88e085eb166c17a8ab91611112608f841d870a12321fdc37d09110fc62fe89e687cb166c46343e18a0a11521e9c9c308d60c6424443c78aba21021c5c86304220bda1b5c11509ae060a1adc9730b4225da1abc43108c10d1e0ad8070849f022412743418b0a15fc14985bc864b01dc7974319965a140a17fc5f3016d0ba626e8e5c85c311ac4e18489009626e215cc59711c10ad630c8628855f00dc1bc8ba701190a46255899a851f333467682c518a10a0649488d906e623fa13fc5350b8509ee05e8ace84b3194c3b8425581ea1a2a042c4250109) (ReplayFast.packedGroup 6 0x1b7433880b31932347c04788dd00c1023e0818b27005e34443b880ed1a4a033c2b987db0a96199c3378f090dca023c39787b08fb704f40d846dd805e1dc40768d25019e199436e8061088e1cbc2b987b187fe34b41048d208df31be436e84470f3b0fcc1fb87428ee303b46928d27076a1d160728b268e8737e4691464b9efe34220b9c74d048e092466684691a11023e047808d049205f40b98d088c2b277c4ee863c84f7151421d8ff6821b075413d878d0896043227cc839102a1dfc41484f9103912163118aa11cd1120623385cc87e310a418189ff145a2c4a176c307114608d446a886f08da0bec21b8dfb05d90ec61838599046a235443784370abe37ec3be409b8b36113c04d89a086ab17e418d88c6868f15845df8db28573044c2428480849f03941a3424d8e860ec20d0c01b1769061e03b899e824312f40d04091824211ba00ec01d01220fb400e80910c46061c74380b0830f0f443a240918c461e8403680bf01d239c44f14089918223dc04888e70112192c46f4091830e22ac04882d107e2158c30a4091812223ac5ba85470ac628a4478824d1416270c29e8e42849b061c45588eb01221f6c5ba8547145223c446f84cf0c9e17b446c8467148e0a042cb836b0ee221ea0c3c089066902460488a6316ea151c3d888eb10e628a44784091900a23aa044c8eb11ee17b418b831b115621ec32883010c46221c04481870a4202444084187811223c447587db030e239c5588a28830f221c15c886309aa18a2044c8f7062e22ac18d887b06022ae45b887db110e212447b831711560c6c43d8301061e23ac468895f0112093c3ce818715ae0932127c8f7062e22ac4438849063621ec1808651061e0b441278354910f2ae43ed88f7062e22ac475831b10f6188c180865110c62b2c4438bcb0c522364085895e959723dc18b823f11552ae647b8317115623ac328831b10f617b4048880591a2164440288de859717e416544f9894213e2167c205059d2a0654088be832b0654186451781ca145a429c8531572086410b8d1295732cf410a8b28956f037c5664ab58a8e1c22558c54716e92a961e5893c953735cc698821316bd2a5e31a8633056e3e747d5826c952701ec040841695131244713441388260ec2543c9bd0bce04ca3c8c32701611e1e2a6852f8a0a14ba24ac4950922388a3c0c7910f020a843c347ff90aa0a84458479185421e423fbc7f70ffd2006065900e8d172004345814502822bea520c2151689283e5d18a5904c9181650789fe871f00641c745bd8c0a2a72035c4310b7900f60358a41007904d62b08bbf02692a0641682a110b9204e409826c94fb1e8420a4a739422042a20cc41908b11e0e2c987f48a9305dc3c1441d883a1522536c1210f9e123220ec1210839287e4b084d3122d23d62528a1e888b258422288f484cf07d41334a6b916a151235ac8b50d692996074841a8c5f18843174a2d8bd22f12342c07f0d0915262a48b60942b11bc1fd438383f633da04dc09b070526ae0b88e3492330f9c01547dd8fba1bca2dbc5b70d6a08ec015490980522a4a450c303046a288c0cd846d00f6027458489950aee155244ac235112920ee11a8a710b662252127c29d049d172633e830c8a2728544d544d989b216442e443e18a9a0f82236c513145910a6236883a847b188411e4285850a10a21b1c07f06c50bb603e82ec8aab03842aa484f8b222462251c4a3109e123a1c0c5ef07011f7611a886f0fba235421b88a091f723ec4844a1580862852527c39f0055292e027802a901b20a4269880c948f04542414813902609ba251c4a3008e066a50ac267040602f41224237846e11f24f7c2171a3507f611981fc8e9f1d3c41b49eb93d620c23a3c07f00f602e40618746927f1d5454f849a8e9f1d3c464492f9222251c1eb896882c3388c0b040a5808a029248ec2051201225e44b882c9203244c2c889648c87179c32148978b222032432c20f100d16562ca88648af715ec4aa41b3846a06ca444c9770b1625aa296c8890a5916562ca8916909f128c021819a8d831b045fe47c78f8e135c267884e9087225c2c988428f8f1f1426587c6917b247449f84cb124d17564238593117d0c462ea8310836738d40d98222912b0bdc19681b385ee06cc71a457f87261d0c2bf482b942a21922bdc59310b5070628a81c0883320ac20c44798bea16d435180148383070423c807f13dd15de0658ab485270a4c4b54311912a0c4445e455f817a02fc2de44798b6a07042bd8577018628ea149c591122d099e23c8266802b157c00a829291132404523892e8f5b222418b87ac948f0dc41ba891092030dcc1ba890092f325e46ca4a4588a6165c20d4a438c9e18424ebc62113ad0dde29189f306ee244a51dc51313de38942de4a2d87ce2792320c6410f7928ae4968719128928562c9896a924709941378599182924264918371121123ee1b9837511f5278e316862101622f1c4f14a118aca28423d1c7a30ead27ee4fd849a9423156409a442f885e1172506c7b706ea1e9a407c80f106528061af8e2e876328041d883b9075a0ecc5b247858c4214342398785005508a658c82291861282e310850d0b5128061d88a01075e0e9c5bd4a0196d60ed46e449fb81923a724f5c58b10590e3e013838e876327ac1d883a907562dfa1d8cb770762)) (q (ReplayFast.packedGroup 6 0x3ee21683c11c4d03760258b27007a03f464c80071a4201744c588e280cb040407f8027000e34846938a3d147e0e941d383ad020500f60038d211a4e014c01e83a5075e0aba01ec2071932349c01e84f300ba014c4e286991c561bb433584b108ea03ec01b805d0a9604ac5dd404b80a61a0a003c007164e0efc7164007807a001c69283bb14c610f2003c00717761e7402e8d27076a152c33786e501a200f427984470846107c6968d23010205cc05c8d10800f349c01b805d00a624141018535080e0fcc6928d23083e012c59380d9076a037437086df1e3e411402f8065199a001c3f1825707be12e410487a28097012c029852a81bb00dc29a8d2500a6080c693803d09e603641da80dc82073494695842d1c4d03de1d78d26806f00dc09440dd87e6101c06e8446806f1a7401b8d2102fa00f40c58c9901ee023205acd25016a2c9a07bc05d033a03dc27e8d29138a1a4c75e8169097a379469140f781ee067402e89491a4a2c9c02e86650a9602d61da8d26806f00dc068869d164d02be2168f68806f00dc046c6a118ad00de01b817d015e19dc04683f307f21d0a057c05d020500f602e8181074a02bc05a8d21024a00f40be816d07e610145dd803702f60f0c5934103831638ac081417b8a960344280416d815e09dc092403d824a02bc029803d080a080a01ec053007a03ee3418b26807b2eec01e80fd193206041d2805d0a96199476a80fb07b900f601e88e9199904966938125177600f40b6817b024a04a20bdc0fb02550496029803d02da05ec05a8b271a42348c02e84e502fa3334024812482db02bc0c083c11a4e05b40248ccc82db02bc0c083c318ae348c05a8d2103020e9401e805d164e00cc0b681930cca3b544e2827283272c9c02e80630a9612e451287e3177505b605a8d2100ba05f4272812983262eea05ac0af07760602057c03d02da3484025812902da34840c080af0e820ef469540af98ae0604692816d1a4209040eb83a500ba02d40578423083e110c05c8d2d1a4634441de83bf1a5612e459385a70cda19840b982ab0d5a2eea120c16d1a4234940c0803d0482315c0eb841f1a460ef41df8081017212e44144241809604a607d8128846f062c53d41d783ae34a40d7816d1a42012c692818100ba014c1af83bd077e10e46958b270e8203640668271131a326407e818b048229dc11b802a83af00f40eb8c5701f605b4690804b0253052409441d79a4a349c0c083ff164e0fac0eb43ff82da34841df818083af0e940eb43eb80ba0ffa0ebc0d9084213d481c416d87d6121c6948d271a4a075c62b84f503020e9401e805d138a1a6471586ed0cd612d44718b2702aa0f14695839d02d9075e0298149035605ec0eb8469164d121e34e849718ae349402e84bb164d11a602e817d032620845dd443d8aca15646954181830210f46908d27164e10461d78088855f1ea4593427394f632620c0c04b007a26ca096c7570f3500f6087805d08ea09cc6928d27055e00f462b841108d22c9c0968797023a1f5c25886e70d9a3b5433589c50a960602096c4eb06be121c1398d2508d22c9c69382af007a315c208805d00a628f451f84f51a5210e40d788611c5e04b464c89c51c5619ac2a58bbb199a01ec0c984951252075a096c04b00fa062c07e8a51025913ae2348b2704e6349401e8c5700ba348425dc8e30cca0ffe76a83fe88d30abc21ec0530f51104602983a7076a3484593804b00d900f61578d2704e634940298411074e0ecc1da8d211a562c9c243814b0079104669382731a4a0abc02e84971a5213d40a4879687ff27141f5c20719310abe4e082ae87bb271462b42af873a1c245df8d2a853f238c1fa83591432199a139c27304bd09de029842b08bd09ce139805309d509ce029842d1601040e4e28c9880d3263462b405d80d20172021c0431f050386146843708950176593805d1a4d033e1db8088817f1e64320406980d200fc6664069827a01a205cc423084234b421e8d2880d3014c03440b387fe0aba047c05300e101764fb81450d423032029c08f01ca2c9c02980b3019e348402e80b9017e014c05e84111a2203945938d270ee203b4692854b0e9a1994337824704921b4c3728ccd1a12195c4488d2d0ace15f42b58d22819f017405c80bf00a602f42088d1101ca2c9c3b880cf0e9a091c1248ccd1a1201347bf40dd883e348a067c05301ca2c9c059c49713ed01761f9805301da34941fb8d2307fe2744690405381da3494694805d00a50186694805d89ea349a029c0ed1a4a34a421080530166348c1b380cf177603740708b271a2209e413980611a5a342437083eb1e3e025c20384691a42215c02e40cf9a5203b46928421019e19ec37280610205033e69480530e8a02cc69180ed1a4a108408183670ee209e413980611a5a342437083eb1e3e0fcc2a1829f097502ce0768d25084202cc37086df1e3e411478480cf020703ac68840cf8ee203b4692827704f209cc68f8d2d1a12037c5dd81031a420824067874482070f7413484bd02fa206c64c40cf8ae6150a059c77101da3494067844707ee2eec07089f51a21014e029808f81be2eea030c77101da27d4692405381da349469484210ee2033c039806118ae014c0d286f880c301cc0768d251a5210843b880cf017e02f405c80e517f22c9c6888051005e) (ReplayFast.packedGroup 6 0x441f9803707ea25fc6924037948617d446d401180ba001c001848f181a3484693847b0f2a00e40ae81370272002469180111a520d64593803106f21b2c36886d30cde02142a58c99146e2eea008c0031a4200e45938007181a017424b849102ba349c246847b075e1e52001c03b00722c9c01b8d2501b200246918011041234b4213835f000e3034018805d00a60fcc69383b500be19bc3728587088e344427a8d29035e125c21c886102ba3eac001812c8077001c4e18388806f014c216845d147e28f40298061177610b40048d23002208246968427000e30341f9840b006e315c24b8d2908c213cc6fa803b1932063c54f403b81ea05fc090403780a601845dd842d0012348c00882091a5a109c0708039164e03440038c0d006201740d2803d13223264349817f17ad004601c8b2700a634ac0088d251bda012c62b8061177600dc0038c0d01e634ac3a08039164e002402e80530a96199476a8f1b138a2f540d28c991a3e34a4153863f085e00ec25c8003101101862068368809737b42168d2b0e82001c6068039164e00c40048d2300f2017402981ab092e00dc2258d290e1209c4212804b1a3e069c03080ab1a2212e406b870a80c3347c6948d2d0c8a17d447c404b885a34ac3a080390012014c1ea875d0a160a8c3ab84b90a1a2022008cd2b000e303401c8b2700620024691805d083e03641db805f0cde1b940088c57092e0184226401180ba00e45938d2b076e001c606803101b2017c3328ed51e3e10fc3a08053025e26444e281a5193234a421c878d02ba004201cc08d1a4e012c69280091a46001c606805d1a4200e41ac83a707ea11ec1bc86cf0d9a01941e28d2b057a12ca032c007181a34840048d23009634941fa8d2708f60e9c0328a7d119d0196003848e80970f0c02980f91999010617988e48077014c03e82a7001221a43ab40378772349a009c0f5193100460638d25164e036402880530026347c0d1801101723eac13e8d0880230174008401380ba142c008c4b90efd00260048bbb002234842038df8802300ec0be8011002632640208d29000e303407a80091776349c02e86bf006e1a2201dc0091776004401d80411a52349c0038c0d00ba014c0518405080e349469083a709ea11ec2588007181a1b9c01bced50a82012a008c0411a5200245dd83d1002200da025c31518ad010666680091776010421a8a3d147e09840d78a06808307ec666403780ca3492013c019058226f4050401380122eec0408053008234a421a81b5019a004c0be8a6f1d5a009400c80270212028c0508e1f11461024116830305161bda009c0371a4a349c0048bbb008234a421a89d31a420e9c0038c0d08f600e40da80530102033402e804b18ae03cc35f86890d1e286c3688df91c820fcc1bc8013011e06341e6408f8ace09c416f823904563422025c0411a5200245dd818d158901060048bbb031a01040048bbb07a200dc69280111a4e001c606865f080e3484247847b0fc901060048bbb07a200dc69280111a4e13d42108007181a01740be865f07e6101c690847b074e010422386e10dd217d425b4041806e34940048bbb02fa036c68887e31999004659380d9002100de0048bbb031a2a9a004c3d1006e02d469481af00a6059c21a8b271a4e02040038367008232647208de9001205f43aa81751d5a2b1400c81090472057423e810c808303440038c0d02fe095402580411a4100de6938007181a01740298a3d06ce0234690847b01aa0f0c6f380b3011e315c06e8c99006e0d3a06ece410a1a02040d48b5501e21ad411c885881ab02342198083000e303451e8d25001205f40bf8c990352037462b80fb01aa34a46fc8e41148a13c206ac0d5084200f207dc17501e30e4c0408025003204243c28e4081c31fe469440dd958a38644ea8e10811f053c04740b5964e034400840b388661172032c4051bf100466938d23000e3034593803100ba00443578d24806b2c9c6938d25000e303402e80310d5d00466938b2700a610ac008845f0856001c606803100ba014c51e8a3f07e610142008403177634841d7805f02f619940be817f0d8a3b5464c85410f1a29dc62b827106620d2c19d86591a22347c16f8173034e0c7c3228d2c80232c9c029801107760d0a008c4f31a4e001c606803100ba34841d7847b0fd100260048d1101662c9c0088ccd009a017405a886d048e0372004c0b3016a02cc07d8247164e0044666804d000e303403280f5193201f40798c57001203c469280d5006a0174029817b0a960fcc1fb8f1f1a460d844838b7303d234a4684842101c21a046968d1f034e061a07dcb2700ba02d44364065800e303401a805d0022019402080b3164e152c3338e97022e11d4436824702f60fcc1008ccc81bb092432540b3811a0042032c01100ba001c60680351a4a349c69183f700ca2c9c046c0530dc501961da817a802334946908011074e349a008cd251a4201740038c0d1a4e09a433a868d01aa11ec35f80110165012e0038c0d006a0174271817a80830e941b08053009601041a18d24808310fc1d28007008202d2025c3a500a6100451080b4807b01cc0038c0d00ba014c07981a5140609c43c6403793061a22003c08d000e348401b805d147a28fc01e802701fe040407e8c9900ca012c593803301ba349407d898b0325)))) (q (q (q (ReplayFast.packedGroup 6 0xd24064867f0bda0982064c1390422083410780e30e4e006c49040b3858e15bc00840198f1e0d3416881270ca21bfc2ff8019018e03240d7820f0936178423883c5077a0f0409c81fb02e605a200cc78f05a2194437f8127069a0cfc1e283bd07820e541cc801914aa07ec05981ff008a05a63c782d1024e0cfc4478169047e40ec02b8229124a2f2c47e41698eea1fb43e6831b0d1502ce32885ed03d2018c2da903b05361e2c02b82290fbe23f443f836b1205006633f8399072a17b409c85c3042208341078793003607cc05e89e1014214fc0698e4101c608a4360884c8023009452b820d0271003e3c780f105a2049c05181670ca21bfc2ff85ed0602003c00883bd07820e541cc833f0fd602cc00c82c702d205d401d878b00ae2b04114891282d306bc0d486ef05f100463c7865103f60b440938168801f1e3c0bd830101e20b4409380a30ca2059c37f85ff0bda05f40b687eb016600441e283bd072a0e6409c80190566003c17d8753036206d4377400f8462003c525401181660c0431186510dfe151c2ff85ed077a0f040c085e90922004417c41819c4607fc022805711ae2b0411489f3121d05f63c7865103f605a60bd86ff078a05a20bdc21103e20a5437540a381e21e3c168810f13861b5a050c0a1014619f4393417782ee049c1d1886108d627ea0b9c04515aa220c55b4169869a04e209fc3b5011103c6078813e82c70b1c082847281e3073c32885ff0c1a21142a3878f05a217b40b4887301e2097c1b7816302e61eda0b1c5ed0bfe18342a380f10112016c0b184a912aa217c4ad40f1811205ec02d80f102c505ee3db8a0d02e717ac29141698ca22114044878f05a20b8422c838902e605a43cf84ad0f4d05a6422845905c20224254817b125a23fc59c816882f702242548389095a243c14082b882e71ecc4aa892711f603c415c413f827e19442ff860d0ac605cc32885ff0c1a151c4e08965126224041bb41738ca217fc306854710e62594514897082c72d040b188b303f62c7a0b4c84507e60dcc17084590712371209fc13f0a4a059e32885ff0ac6183209fc1670e6a151c4e0813f02d2217209fc78f0a8e0b442fd8205059e296c10e87b7027e050c51541678e6a151c0b38169840a17ec297416782da059c0b4416d867e1e3a0b4c96d047e243c46b89670ae20f5c4a241678ca217b445988731c8202c200cc0250032393417a416396821ae20a7cc01180e0e9c602401f803e2eaa00ec01d10e904e65ff8add04262fea09bcbf115b6084c5fa412f900e02e2096caa50ec2123a095c8d712e6146c488894712d215444b7401f804a007c470838e825314142a6851c824326e428f411d89ba1932078c4a9094a249a06ac8570173037406a87bf017220a426a88390c3203c431440d59072186406a88970172203431440d5817220a406a87fd023a1dfc6f18837107e200c1848121102a04a418d883882531dfc41f880316e220c4328812905c61fd412f86ff02162a9435c4121823a1dfc05c88290e7e207208ec0b91052048408780d5023a205423f88370ffa298441f8802825302e441484a1095204ac40a40d5817220a4094880301aa20e2095c263011104a605c8131060a188c4f88837107204a424f899a825302e40988623060a27c441b812110520474148877e824b18cc4094121938602e40908837093e374a090c0dd14c202e427c40dd81ba20e208bc61d09010196327806480730c2c01c41118b262722071ca55141d0036071800c800b16c4002410d86ce10cc81e8884802b16d400a41098a1a28ea081c59903f9040626b8a4681f714340e040f7809a281205cc8390172037656388028173073c05c81d30efd02e63df80e101ba04f409381770bda1c6c2ff8b750a7a097c05c812309da20742708025099e0bd40c181630ff903d61b8808881e320b44f586210b1217d43c18ab3106d03862fa883681bb270c40a8111107218642fc881d08ce1c642e684a50112182441785051059035650b84dd103902e623589c30a7a073c71f849a816b14243a440b385da0ec2055c303112902962c68710811f11ac20e408d8ebe20e2042c7810efd01f63db84a5125901c64fe8071127a2992034c927117a0dd447a40658ca20c42031c3070c5d01863dd8aea80bb268c5a540538c7a175c17b404b885223ca023c8e10a9100f645a8a7080770c04116832105f500e604c826a806f011c4d94035806e1ca401a4037857a00d615b874f03f60b5466d4031960a32241098c8c802733ac6838219164500460d4893e80132cc45208b7e800f02f4146837a8007000c0038d28800700446908003077600e401a4007800e0fcc0088d2100060eec69280091a460fdc5dd804700ba00e459380d909ce32641de8d2b0e82107c02981af0872033424b827100d1001e02e8039164e000c1d28007181a00c40088d210776349406c805f0cde1b940048b9f1a4500466938003074a001c6068039164e00c40048d2300ba28f451f847b053e349421683c1199a0044333854b00c6064c5dd84b9032e12fc052876b081d00460038c0d1a4e11ec02e8039164e00246918359000600c41d28ccd00a6196c74b837907e60fe45dd8acd02fa063400986be800700e459380031a4203dc0018d21007200246918007181a01740298d27091e11ec3ca815d0932) (ReplayFast.packedGroup 6 0x166c2fa86a3002a01a428782db12ba36545a583b51b2501a630089c3002217bc3d581091c76001a021c0a904be10a4030859b138600442358043093601a43778e150c0207542bb86070afe11e2025c0b70152166c33e85ef082e13ec2fa804a816f188c3c8404b8152166c20b80610a7a270c12f80110cfa11ac3318319146a2a7c31580ff009601fc06080c315a60b32025c0a90852166c008846b0bde012c06983270d4600543008e23016d03fe2cd80ff01f60b342c28233009503fe09985e7036501a6500849a80c311ac2458107021e03fc235848900c2046c034410780c200442f8867d08d629b42448599023603ec2bf40698cfa11ac2f786011416038c1614061821e00447298e2d00d2018416d85f50f7a0c9c35186a112f10186235848906be043c091846b091203fc08d80110bde041c26f87ef00c1041e008810703f20e32083c6a108d619f42f88a6d0236043c091802b091200440958def1116041a095c46b0cfa17c4536811b021e048c01581cb0912004470f8e09020f041c390412388d603040e782cd065e1804509410f88d6122408d867d0be229b4729810f02462c4c0698f890646073c495891e824711ac1af8488821f005c1af80d2821319f423585ef0c0216a416181eb094d040e04f8419144d03fe729846b0bb218843118e4101623e2419389d90936073c48a4069802211ac2f7800100d2188c31585e3064e1bfc08680b080d3097c72989c308d617fc1af811b000219f42f88a6d002217bc059864f161601a406984df03ea21c403040e39c46145408140b38cfa042c054c01105c101c610289588043050c6d44011873a097c1c2801104c6038c03885f50042270c09180ff01fa04241c089bd0526187c054402188d6122c08d825f070a0df413181090166008440b410981c617d4008835b0b6a0b641a340f18bea25aa047cf8d04dd01c607880e300220b6c12f826308ea043c08489c304be0e141be826302360084038808e821f13cc1d285f513320d6c2da84af0dd21b8457c8da707760efc6d68b5701b2107c22641099386004412f8385024603f42fa80ff137a16e2078c5f501e2038c4b9826304be0a4c1b789c881e3038c008826301e20a4c488895709a618a430e894681e325546f187b681c7097c0088001019317fc1de82d30c250046008825e816700a4038c5990a2a02ca008c9c3023200441be846b0892098c01086f1019224a2010c599004201fc061810900e10326008859906fa098c059c23300e1004605981d304c600442fa80b30002252c1b785f500020e744b98bbf0a36038a008c0b3000217d4008837d08d6112433e8b0f132a2c241108231073a0e2c4b9896b0b6a0d6c5df856109ee35341028832816700441be846b089219f409689af1386394c13180f10bea00441b780c90cfa11ac2f7839d021e02cc1de86330dfe2efc095410f84c62be42fa836f0bfe043c4b9412d81e20df43a3892881e300441be846b089219f40788a75132903c6064846b089217bc36d86010bfe098c57c801106de17d44a5897301e2043e35182d51b22203c34d892e81e318042ff897306de074c4e480e392ae251c4b783551131034e0158b09129900460d68011077e0ef42358449019219f42f786c301a600940f58e2303ce07a42ff84e91c6a3ac44e1815709720382069c46b07f500461df83bd073a17d400880d30042030c34289bb04160cb437f833d144a1c72069c2631ca60e6400880d308d6112450a846b08920df45848025046213a417e40d39ce23ac439b8a0904c900462fa8399073a16fc1df83bd08d606e40db849b0bfe0d6c00888368193188c310826304be2be4058832700020e741df8134816702cc28940b783ea23b2059c01b04cd02a650f86288147158c384407d81022462038c5810d2a1612034cb0b0055016e2098088803306bc70b401396d234ec1098d7c8023064452c8012800302e400086510bfa18342ae80f10f1e0b4400880890032016c49e8761033e207c0a7405b8ca217f4306878f05a217b4298805b08d6270c38383fd024607943d5405b803219442fe860d0aba02243c782d1024e01a402d807d15d901a63c782d10f6d00663c782d1021e270c3b94011800203c4008878f05a217f4328860d0aba17b400c812d0a8e087410f846b13861c1c5e285311e422eca00cc78f05a2049c36b801905020e24573819f180100663c782d10dae049c03480190c5a01c433f40698f1e0b442a380890dae049c32885ed06ea28a44998b4100c62eb200cc78f05a2151c04486d70032049c2a3878f05920b442f68147111a01a45a087651759006600c8778802319442fe860d0aba151c3c782d10bda02a4044805b0ef21c3451487b900221b5c00cc7a7141a135c09040118a1a0e7c23589c314162f140d0800f8f562c24161400182ce194437f89c102ce194437f83c501e2059c051800f0f1e19441688127069a02cc00c83490dfe151c2ff85ed0cfe00040fd81390b8608440f8820d041e398c05b801b03e6031c06589e108ca2b5406986c10b1e40ec3e3801108a610541b7851b09062142008cad5024e0e442ce899d04521f0c41e8a5310950006078800f0f1e059c05182d1024e0d340088179016600641a483a50192295409b80e3000208146098be115be050c3ea40e38f1e19441688127069a)) (q (ReplayFast.packedGroup 6 0xc140cc803b03960d4c0e383450a52023c17c844f08320b040d187b4807300e444e4177846a1664311809f02f21a4432a8177030109261eb8574848b168c0eb4241866a0802031c653048215845df8245026e018c10685b5159109165df821f01e208544f9424181e2085c05c8129043d08fe17581cf000208720fcc4c9099a07e202fc3a500bd080e1d2820281130eac044405980b2022211ec3b3011108ee2ab8088832b0ee40444123893a022206ec1230329001e06380068053166406e4023804600a201ec60f0079011e1828046800f030c0034239860620ea0c0c7eb0fb905ee2f1818081d3180423585970a1a03a40bd422b81ca133c0fa42298b8a06da0d8caa3112505861268088822f17ec08b40fd9212295c0b0811b0585009e56684a2804b0c0c0128081013a101c01581b101fa009a023c2c1135500a60148046844717d43de421f8bea25ca10ec5f51509086e2fa8444843317d42ca42178bea0a4a10ac5f5105508362fa835a841717d435142098bea2222103c5f50ed1080e2fa84b2840317d446441fd8bea245a0fcc5f5121907d62fa87f083e717d44b041f18bea25ea0ebc5f5123507562fa893a83a317d445241c18bea24da0dbc5f512ed01d63d0873300e906d626e80e480ff143403f80bd018e08e435a41b38b321434117890b0b660a6a0d1c37f034506c649a874a834f1c4c3a341a58bea14b2099c619098215a4323406982e208d403481330b0600e42868ba083470e1c40b41378b3604da0d0c67d0211067e6cf8d99097a32c20cec11510a9058e58684bd16c5035e10980b8812f17e42a6820507c2393c10e821b04f2169418e80d7012d006600c8162832f006417f40638032018a086c0190219065600c8a888327006416b4191803218ba0b0c01902c1062e00c8922830f006429b41858032275a0c1c0190f09060600c846282fb0064412417b803208f20bcc01908a905de00c833882e7006412c416d80320d920b4c0190d8d059e00c88b2829f0064518414780322cba0a1c01914a104de00c8764826b0064731412d8032272a095c01903e9048e00c82a482370064711410f803237d2084c0190c79041e2168a9c81d30e0400740e581d2000407240e981d222da07fc4a9011103a6563895281cb17d44a840e186ea0222065c01907c90096012823b057e2aec065401b8a2a009400d86f50b6e0c32029cbcd0a1a0bc200cc053003203fc31c86310bda18dc34e80e5073a0382072c0ff078a014a070cbbf021d014e2f6877b0ab2042407f80530956006431c86310c6e043a029c089003217b4029877b0ab22abc1d38abc803317b444f80ff078a17b45618bbf003203fc2e985cf0a8a1cc45174019803203fc0ad8122803300642ef87d91529006600c80ff01c22a540728a8b020e2a3a072c0e906ad0386044805315060eb4547405381fe17bc411401981fe17bc08d8a8b0032022402983a910462a0a029c2a9003303fc5ee805314d2046c3a080ff0c6217b428180e500320a5c001821501c1046e07f83c3021317b42b285ed0f11041e07f8209078a2a0c082c3a7011103fe2f680e1020a03fc2f68107023626240848bd11349048e2f682d8823717b410c821317a22932083c05301fe04142f68a3902122f4453c410581fe014c2f68561177e269453c8a4d0426038207fc5ed020a15845df82111466014c31c863703ce03fa082c1050a72041c519410580a618e431b810500a6287409182190235048e02986390c6e04144c2411b8bda0382087c1d10c2904260298217042a263a083c0530c7218dc082c1e7174603fe37b81fa81c7086405c405381c6014c2f685650ab203fa071c39d01c5014e0298107100218dc31c87391f3a038c1458be713d20e740824053900218dc07185d300a6242c4e740538bda0b5453f85d30c72174431886370bea1a8c0298ba31fee2f4a083c5ed05aa0ac2082c5ed011215942ac8abd134a110451940e38bda15842f68bbf01c603fe1a68a9481c717b45df8a9081bb08bc48589a8819b0adc66d407f80fe02044f240cb857e1f42062c205017102c60d280b081830c0c454855b0f1a181203cc60b16fd002603c80088083010414240b18082280a04bc041055901ee3d7889280d7157c2da806b08620d0c37e407980f2084c10c8d4880f327bc6c74077820a0b1a03ac08f0e3d01ce2528088808317d4020404b824e17bc5d9404180961cf403980410e4501ce039804b01b901ce150807300ee092a020c0410eb21d6c33e87670c9e17b43174041830a1c5c3b3804100ea01e43ac876d098a1d42034c0fb0265010604b830b0a9e01a403c807300ee188c5338041136e01ec4df404194ce234c311809f1e52010412280b1019639fa04bc07300ee025c5338f571ea626da04bc04b00d20c1404b8a5f134e1cb204bc30500ea01dc04b82e70e55025e1828195138501ee556848480d321dc555404b80021d9a021c2350b3221bc54386a70b05005603f808101860314352400f802a390400a8081015210a429e89c304be19f423585ef0c42010c300850d1416038c0074043802a00441c940158152166c4e180610022012c03d8097008613b427780cd002a1bf434385db0de205da00ac01100c202a44e1804b008613bc111867d0a7a10a403d86bd07e223042768097019a097c20680b70216) (ReplayFast.packedGroup 6 0x6da00bc01103a222f400b40118022073c11580110046074400bc0271545004601280170456009c5518010804b005c11580271546009200bc01704160902013c1f10382009c23380e4804f03c42fc81c10b1606dc31386250b1221f42e6821f0a32014c241859f043a044c5548223038e0802008c01103a1009600f81d0802b1bdc0f387628023004411a8599002a009c2bb8029004a17ec10f82390a1a0b0415f8585149e0d9c04e83e8804b00a401386790072004401282350b3200540788303006a288c3be804508da2c2411c80e5043e141408b81c0806b00a40138577061e00e40088025046a03c42aa87e30bce2284405859f03ea19240ea84d903ad00a601386790022265c37940278072004443788d50af2009c37980eb0de60c0c01482ba804f08d43a982bf058223544378437004e2a6404e807c804f08d43a982c1060600f417d4025846a166418180350bce0b042c2802705f600ec012803d817605d201dc2bf0bd2066c56c81fe804f08d401a85e710161bec2cc85850cf21b5401e80251f3a1bca012c599004a009a01ac2350b320c0c05588a3103202f40a982990efa1bcc2c1802587ce0092008c209007208ac008402383a6188c00f8039001e049c031823f026e0b641ce8389034a309200fc01704560854008c03b0c51003e01180110ab2008c01a82d90046003c05f8011006a088c030801f01e2097c1b789c303e617143fd80ff036e282c36c403588d6122c00f801112121c4c01180bf0aca03c42d581ed03d607a40f3803502aa016c1b78aeb0b8a166c0db858100d6058201ac2a30a7616a2007c0bf00c2007c008802308d6270c00780630c021c1c0aa8a1102d1007e0238011004602fc030867d003e270c0e9865301421a74539401f804602fc0308011003e088c0fa81f303e203fc17480e4803f008c008801f043610fc05f859b152619f4078825f006a270a023c02301e22d242e281b70c4202cc01180a90cfa003c32a810a806b23841b780b4803f01a401180f1002211ac0488047006a097c5e2836f003e100420585c5016e030c0db8451002a03ec4708585068218040954035808e01a400880230b7a003c01a4047812201a4023825f0802102c12f836f004603c4061806302e603a411440c384be0dbc4e1802301e2004447788e1017e19f405ac0b5045102fe011825f06de02ce10a80b2808f008c00882d9008d0246011825f06de00441c6809101e20e7c28d821e816b166c4da82330de209b420385848167148c07840698022008c03440a18022253a048c023042d01fe0a28da880df2f3c65a817f185100461ce80230022098c10c821f01e22efc28280230a3a03c2011c023138501b6671804b827e2c5a011c5ff004601fc000846b178a0b4c03783ed0e1205a42b185310a72012c03082b701a9008e03f800100da008c32782e107a6032c05984ed064e0072011c00100da008c0d38119023e11ac45c85ff073e052424d80910d56050c12f409188d617fc0a4849b000201b401181a7073e16ac1d08119023e22e4069832710ea05a409584f10cfa031c05d8f9d0142062a011c11f08d622e403f85ff0122008c194814d014502965b784bd16f1024603f82e080db02e4048806c812b06d450b409180020ada036c1fb023e01fc00080910296056403687090cf20f8c147409183f602440ab88568123079423585ff028e04b409a80c3073e16aa03fc07f13821bfa03fc25f0c5600442ff81fb00020adc235807f078e1c240a383cb01a901fe31580110bfe01fc0fd8001056e11ac3058159073a051c097407f8002032412f40698aca340a023c5590aca33da01dc61903e1005e01d81c70072005c5df856105b20e0a00bc0690072024409880170a4201fc002804681230b6401c8091073e02541ce838c812b00e403481fb017e33d2048cbbf0ac20e0a034c1cf0075005e311801702fa00542904047837a250201dc035007300ec0e7804702de05c4034832b012206dc2cc801702a6261c01c4091808e00ec0e78069065605bc0a9869101e2162c07281f103fa133415a40698076073c00780e500d2119c0e040698076011c072815f039e03c404881b70b3201a446a83d10b3e131c0ea8aa9116102462c585070c3a18a426585cd0bf20752023c03b0c4603c418280e5008e0bec17c8221046a08c416081b70a0e02942cd809f021e06640e4841b13422bdc3da40478076024402384ff0195011e01d8091012a03c40e787cb036e141c07280b5008e088405240958372073c182809904a602544f640b58076073c04887cb061e039400b80d3073e06dc10f820d016a091204ac2ef02a60992048c03b039e072404a8091060a27b42ee82c10276126a052c0a503f902560df803a812300ec0df847101ca17a44de803b039e005c08e8177060a06dc17e8231045a0884187809101320254069846f04ba0f640e48181043e08341248244830306041cd81a48123073c0cc81cd03921d740488835073206940c0c2dd033d05de1b683ee823b17a417e822d060a166c04f836308ae1f3c20d403b81ca07c418281a3007608d44de82fb0bce0c3c45781f30b3e047201dc1b7007607e40f881f309ba060201dc1a302f205dc32a82070075068e0f981f102be018426e8701038106060fe83d70982119c03081c08077027c0de81790b36))) (q (q (ReplayFast.packedGroup 6 0x229c2fb8aa2802b1d4c05280ad015618d431982e5073a0054081807b0181007e0cc80990c85005e05280ad00220004001802b02ae004405280ad0c6a18cc085815100ba063404c8643013e06ec0e2815b015600e42a2843b014e13c44e6800f014a02b431586350c66042c321827b05f6065c56080a5015a039405588d7072e0e4400f801680bb00ac0dd80a5015a18d40e280110c66042c1358ba3007209ec287839d0006029405686350c660044137808f005607fc026826b1746042c0e281bb0072056c05581030832235c1d08603045a007c0604039814a14345354011801e0042019c0a300662152008c39d014a02b40558107014a000c05680ab00d6093c02e80670172047403281230172004406780388023000c056801103f6226a033c06b00ba02340228065024637440718b7680cb216c05c8f5f00c1017602e80651b1606545a14065827e08f45a3405d968a36240678d8e80b72bb460f8213182500f60708100807307ec023823b164100ce15080b8805701a4001401581de250c23040018c6a18cc5d18015051221e40004023919a07ea010ca1700f9000e05f86330c6a000c0108ba30046005409085530449008e001802b02d602fc3158003015204ec0a380390046003c45e86190c662e8c015827f0bca16045744021818e000c0158539041d000e05c80030042046405d80bf0c6a003c0d781ad035606a437782f9006604c409b806501f20172019c021004603940d781ab035a02e40018039027601c426e89e6804300ac01083c50046003c45e8039056a008401e80b910ae000c01980bf0c6618d4085813b0c5602a448e805b14ae027c348808f03fe026c129822f045a292407e405b827602fc31a8633004603a4075807f0f16023c0ff8093123900ce01e81328043016c03380330042008c083406780b600f405f86330f42019c34b877680cf07ec01180bf0c6600ac1e4802119ea0414677405b8056145c007803d1302035201ec0bf0046003c01e81170042016c0198981071201ac07f80230169016e09080e6807b00f40a080b8807b04ec14e8039066601ba01cc0b9007200f409d8119024201ac05f867d0c66016c001820512e9016e2a981f6807b050c007893912da038467a803d1b3900e601c80bd00da029403380ab001e18d431980b912da022449c805b01c2049c6ce403992ea02e40a08211017e18d431980150071050e0078023011105061028002807307ec01c413b80da02f2093c86b03ba33d202dc05b19e9039e07387330f42049a098c86b01f233d2044c963024624e2019c033020a04fc5a640339b3a02245a9401f917a04c200bc017003e1044019413799ea019467641358af606c2099c1fb01a9032642980b880cb019409180c882632a8c03d412f824603c64d880b88183021c0608dc51b6a032409180f08183021c0608dbd08222d72060c0c901c2033200bc0171b8d000600081de8037000400d407980020302008c079002104b600082428257000438a40438002010a05bc001016d04960008124811b0004046406580ca0042042c0010109049e0008a9682430004400411f8002273a08ec0010ffd046e00087f6823300047ce411780021c3a089c0010b91043e00085f28217000439c40ff800226b207dc0010ba903c6000831081d700042ad40e9800222a2069c0010cd103460008250819b00042d640c980021eb2061caab002102fe3d28010817b210400840b580021c12059c001061902b630680108157193c00840a98bfe0042052c5fd0021028e00088b08143000439d409d800222b2048c0010f81022e00087d2810f0004193407f8002076a03ec001117d01d600088c480df0004461406d8aba0042035c001056d01a600082d280cf184400840638002211a030c0011175017e00088ca80a7000415b81fb19c5012637f8010808f0004540404580022b1c458403f80521f9201dc63b083500ce6de8d45058a321a017cb75002100b6008864f0cba140a010c02119e500ae38480108043004400780470bfe00b46d5802b151a0ef41e28d9b16a200bc0ff811b092608dc6d480211852057423d87a6805f00cc0238da9004201140248bcf1852034423d805f015a080a016cab5002100ae008870919e61c4c4848a5703f600b4069802b03c207a40f38d55007600bc05c403b878a011a017c001048e011c65a802116a22bcc6b48f9d04b63dac5e78d9301a200bc4408fdf00bd00b6023802d1b5232d4033804d008a01245a88d9b179e01bc61480d104a900b6023802100a600ec123830319e639240ff803f005a01140248b51179e01bc068808b1ee6017a029c0010042021c35b40478022011c02985fd0c2218cc31a8cf300b701d40fd4053801e004402388411b522d442088d9b0ce633ca023c0a3002100f60078980807700ec010c03d00422d4201ec69d0ade30a463a81411b5100860108c750d4201fc614403b800202143584039800202340664035800207ec04682b700da00040fd808d056e3392014c029099e0392014c92d0052249c072861d15c200445ba85470c9e28a442a89330cfa0642014c93900020254458402780020762012c0e10241008e531801080030004008401f814a2c4200bcdc1097a32f2008c00f03e2070400888bd03e6005c00f85f901ca1374233872509860f440af8a870266) (ReplayFast.packedGroup 5 0x1acc08286a8800b000c006800700da093c00780050bc2178c35c86b3020a0434354803707b500160018007001e00140048015001a01b4127801b007e01b42a38017008e004a00dc59b0226030a00bc0e10a3e148c2e58627090600f430b808b104e1fca00ac003000a0024007800700da093c01380b502ae034401f806d002a048c29c80b91536016c08a80d2802b224c3f3836b01c90026001800f000e0d4400480cb000e22f40368547002a005c3e4819d004a217200bc0290f8900560018007001a01b4127806d0a8e00fc0098015008d0026001800700da003c006824f06a2151c28180cb006a136c00b8008802707ec035801300a5005e01f8021002b0384164400980060d4428184db0a8e002401484d7033a00940104009805a0242002c003000e0d440028179039201a2002c00300d2000c00383510012003c036838f13f2059c07b800d049e072416188bd00da00d40438135056a01b42c780fb10860394002831309ba037467d401380963392004c00300d2000c003806d049e00341a88167001e055c011897d00121f840c78415030a3902004c00302ae0034004803b03310026001800706a200340e48179001e059c0368023049e053c2c488bd0a7201ac03681b1025e0022006c00f00190046140890f01ea24b2006c00701da02bc00180ed000e01b41a8842d001a05940658087003a0682006c003000e116c036824f001a00440fd8ce508222c5a008c003000e00340fd806d08b603b42168a9d0ff2339c66f81ef071e00ac67080e50386072425e81751919003601981fb0006001c0368351008e03843fc853308b603b42168a9d0a72093c0528011010a05440ab81c3039203941cf849b0dde1d540098df7010207bc00681932076013c00d8182802702dc05c813900261034205810901660b7c00a8031097a2ee434f8c54802b29746674013991e004c0b184bd042634d2008c07301e100260518033066d001e05280ad0c6a02ac0088007016a03ac074801500121bcc11a8abf0f15002600180a5015a02ac01580110002003c00a800701d203ac05a86350c66042c0ad862b0b7605ec2a280790a22037c076826f14ae05b41e7805711ae00fc00489630c322f2c3f34009802e048c0044017917a186c314401580060054003802b010e029405680ab016a056c00880010191005600180a5015a02ac003802b016a055c0ad80110236034c0008993022a270c01440078006004405280ad0c6a18cc015810b02ae05440ad80ab038a06ec00b829d0242271c08f9035050e001c0d985e70a1e14443a988bd003e057c0c6812503fe013400a80cd00720ad4199810e8073)) (q (ReplayFast.packedGroup 4 0x27c41f88a70086002c3798437051a180a008c00f117a0cdc08a833503120a7400880830de5004609683170b81003604e859100f9002e37a8599060608d446a89c70ded00260628ac7001216842cf82cb061e01d403188d50259002600386190b2621f408889f308ca0dbc2938e4b0c5211dc24480a2800f2b1c03e400382b6000a002c00f00060014006800700da093c29283890a6614e429880090022004c00a800b002e01ac6fe812b0242142c143824704e206cc560801b16b20b1400c8afc8037015409f8dcb1b6a35746e081e3044e15b421386bb0e061b2402c85af063a0c9200bcb3f027e35e200acd37027e2caa005c0030022001c036824f001a00141c4827501ae2d9406d8b1b002a2d641d0800a802b000c003806d049e00141c4800d002214cc5b68055001214940208b690922061c03b82c515f9002e001800700da093c0028389001a00445b2853316da108c0048a5700d20b1c09e815715fa002c57380f3016203745b4401380060044003806d049e00141c4853916ce34e400980b9042635ea009c003000e01b41278005071214cc0088dcf001a14e469c82831b8a2d9c06c80510846149414e806b1bfa04ac090850b06ba091c0d98db703c62b046e182270ada1aec19286c9063a16ba008c00700da001400840098d72) (ReplayFast.packedGroup 3 0x2000c0028ac7001100160038974800300140004009800e00140374007801201f4003896d001302e410285fb0f0d001e0048aa88003158c000400380da0006007800b008a00040058ac7005e0182000c003000e012400084d10016091c05c86190bf22b1c0508629012e043c037850d036a276c151400383f6000a003c0070015000e0178011000602540054003801e000c45e800b0c3218a407d80ff001900460058ac700c1000e05c802b000a02d4074800310c9002e00586250b8e02e44b6812912ea14741ce823a8017003c49c800f005e22f4015805f12da1dbc570862910ce17dc42780110fe6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28949 : (runProg 6 (evenMask 217) (s28949,get4 s28949 0) p28949).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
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
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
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
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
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
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h18 h26 h27 h28 h30 h56 h64 h80 h84 h90 h91 h99 h107 h108 h109 h110 h114 h120 h127
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u35 := (R u99 Z1765 99)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u154 := (R (R (R (R u26 (R (R Z1310 u18 18) u25 25) 26) u28 28) u30 30) u58 58)
  have u206 := (R u154 Z3563 154)
  have u207 := (R u154 Z3564 154)
  have u209 := (R u154 Z3566 154)
  have u215 := (R u154 Z3570 154)
  have u216 := (R u215 Z3620 215)
  have u170 := (R Z3715 u216 216)
  have u173 := (R Z3741 u216 216)
  have u176 := (R Z3764 u216 216)
  have u178 := (R Z3783 u216 216)
  have u179 := (R Z3792 u216 216)
  have u181 := (R Z3809 u216 216)
  have u185 := (R Z3841 u216 216)
  have u210 := (R u209 Z3861 209)
  have u188 := (R Z3864 u216 216)
  have u208 := (R u207 Z3875 207)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3454 u210 210)
  have u148 := (R Z3509 u208 208)
  have u150 := (R Z3530 u210 210)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have good : Claims4 f s28949 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5123 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z915 u90 90) u114 114),Z6248,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1951,(R Z7087 u18 18),Z1951,Z1951⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5538,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z6536 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2160 u58 58) u170 170),Z7278,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3385⟩,⟨⟨(R u65 Z422 65),Z5715,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1530 126),Z6759,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u80 Z2500 80),(R (R Z7553 u18 18) u108 108),(R u80 Z2500 80),(R u80 Z2500 80)⟩,Z3824⟩,⟨⟨(R (R (R Z673 u16 16) u30 30) u142 142),Z5964,(R (R (R Z673 u16 16) u30 30) u142 142),(R (R (R Z673 u16 16) u30 30) u142 142)⟩,⟨Z1749,Z6884,Z1749,Z1749⟩,⟨Z2767,(R Z7719 u108 108),Z2767,Z2767⟩,Z4771⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R (R Z6362 u18 18) u28 28),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z7126,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z294,Z5582,Z294,Z294⟩,⟨Z1193,(R Z6588 u108 108),Z1193,Z1193⟩,⟨Z2255,Z7335,Z2255,Z2255⟩,Z3446⟩,⟨⟨Z484,(R (R (R Z5765 u56 56) u109 109) u120 120),Z484,Z484⟩,⟨Z1581,(R Z6804 u18 18),Z1581,Z1581⟩,⟨(R (R (R Z2585 u18 18) u58 58) u178 178),(R Z7589 u28 28),(R (R (R Z2585 u18 18) u58 58) u178 178),(R (R (R Z2585 u18 18) u58 58) u178 178)⟩,Z4197⟩,⟨⟨(R u7 Z720 7),(R Z6016 u108 108),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z6905,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨Z2836,(R Z7754 u28 28),Z2836,Z2836⟩,(R Z4862 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5231,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1073,Z6416,Z1073,Z1073⟩,⟨Z2031,Z7176,Z2031,Z2031⟩,Z3229⟩,⟨⟨(R u71 Z324 71),(R (R Z5642 u114 114) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1280 121),(R Z6692 u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2316 u173 173),(R Z7384 u108 108),(R Z2316 u173 173),(R Z2316 u173 173)⟩,Z3547⟩,⟨⟨Z550,(R (R Z5822 u109 109) u127 127),Z550,Z550⟩,⟨(R u80 Z1640 80),Z6833,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u99 Z2658 99),(R Z7619 u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩,(R Z4468 u127 127)⟩,⟨⟨(R u80 Z790 80),Z6084,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u99 Z1850 99),(R Z6967 u108 108),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u57 Z2938 57),Z7803,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4924⟩⟩,⟨⟨⟨Z164,Z5308,Z164,Z164⟩,⟨Z1119,(R Z6480 u108 108),Z1119,Z1119⟩,⟨(R Z2081 u120 120),Z7230,(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3326⟩,⟨⟨(R u71 Z363 71),(R (R Z5686 u109 109) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1461,Z6736,Z1461,Z1461⟩,⟨Z2415,(R Z7516 u18 18),Z2415,Z2415⟩,Z3691⟩,⟨⟨Z606,(R (R Z5850 u56 56) u120 120),Z606,Z606⟩,⟨(R u65 Z1692 65),Z6854,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z7673,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩,(R (R Z4700 u56 56) u120 120)⟩,⟨⟨Z811,Z6168,Z811,Z811⟩,⟨Z1895,Z7040,Z1895,Z1895⟩,(R u121 Z2959 121),(R Z5015 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5134 u84 84),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z6260,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1960,(R Z7094 u18 18),Z1960,Z1960⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z267,(R Z5550 u127 127),Z267,Z267⟩,⟨(R u71 Z1161 71),(R Z6548 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z7307 u18 18),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3412⟩,⟨⟨(R u65 Z430 65),(R Z5732 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1542 126),Z6767,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2518 57),(R Z7568 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3868⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u142 142),Z5978,(R (R (R Z678 u16 16) u30 30) u142 142),(R (R (R Z678 u16 16) u30 30) u142 142)⟩,⟨(R Z1759 u114 114),Z6889,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2772,(R Z7723 u108 108),Z2772,Z2772⟩,Z4813⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1047,(R Z6379 u18 18),Z1047,Z1047⟩,⟨(R u7 Z1997 7),(R Z7132 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z298,(R Z5586 u127 127),Z298,Z298⟩,⟨Z1203,Z6600,Z1203,Z1203⟩,⟨Z2260,Z7347,Z2260,Z2260⟩,Z3501⟩,⟨⟨(R Z490 u90 90),(R Z5773 u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1602 u91 91) u127 127),Z6809,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2626,(R Z7594 u28 28),Z2626,Z2626⟩,Z4380⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z6028,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1830,(R Z6918 u18 18),Z1830,Z1830⟩,⟨(R Z2848 u56 56),(R (R Z7759 u28 28) u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4879 u109 109)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5255 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1079,(R Z6436 u108 108),Z1079,Z1079⟩,⟨(R Z2053 u56 56),Z7187,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R Z3233 u64 64) u191 191)⟩,⟨⟨(R u71 Z331 71),(R (R Z5650 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u27 Z1361 27),Z6712,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u62 Z2351 62),(R Z7489 u18 18),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3613⟩,⟨⟨(R u80 Z573 80),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u80 Z1644 80),Z6838,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2668,(R Z7628 u108 108),Z2668,Z2668⟩,Z4564⟩,⟨⟨(R u80 Z797 80),Z6108,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1857,(R Z6988 u108 108),Z1857,Z1857⟩,⟨(R u57 Z2943 57),Z7810,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4934 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z5510,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1125,(R Z6494 u28 28),Z1125,Z1125⟩,⟨(R u57 Z2091 57),Z7237,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3353⟩,⟨⟨(R u71 Z367 71),(R Z5693 u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1474,Z6742,Z1474,Z1474⟩,⟨(R Z2426 u43 43),(R Z7520 u18 18),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3727⟩,⟨⟨Z621,(R Z5858 u114 114),Z621,Z621⟩,⟨(R u99 (R u65 Z1700 65) 99),Z6860,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2731,(R Z7692 u28 28),Z2731,Z2731⟩,(R (R Z4724 u56 56) u120 120)⟩,⟨⟨(R u65 Z843 65),Z6188,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u109 109),Z7047,(R Z1919 u109 109),(R Z1919 u109 109)⟩,(R u121 Z2963 121),Z5040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5149 u84 84) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z969 u67 67) u91 91),Z6276,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1969,Z7102,Z1969,Z1969⟩,(R Z3120 u108 108)⟩,⟨⟨Z272,Z5568,Z272,Z272⟩,⟨(R u71 Z1169 71),(R Z6558 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z7314 u18 18),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,Z3422⟩,⟨⟨(R u26 Z452 26),(R Z5741 u114 114),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R u27 Z1554 27),Z6774,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2548 121),(R Z7578 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4084⟩,⟨⟨Z683,Z5988,Z683,Z683⟩,⟨(R Z1763 u114 114),Z6893,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u62 Z2789 62),(R Z7735 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4835 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1054,(R Z6392 u18 18),Z1054,Z1054⟩,⟨(R u71 Z2013 71),Z7146,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z308 7),(R (R Z5614 u56 56) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1210,Z6628,Z1210,Z1210⟩,⟨(R Z2264 u43 43),(R Z7354 u28 28),(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3517⟩,⟨⟨(R u27 Z499 27),(R (R Z5780 u56 56) u120 120),(R u27 Z499 27),(R u27 Z499 27)⟩,⟨Z1606,(R Z6814 u108 108),Z1606,Z1606⟩,⟨(R u99 Z2642 99),(R Z7601 u108 108),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z4408⟩,⟨⟨(R u71 Z742 71),Z6036,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1834,Z6926,Z1834,Z1834⟩,⟨Z2863,(R (R Z7765 u28 28) u108 108),Z2863,Z2863⟩,Z4885⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5271 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,Z6448,Z1103,Z1103⟩,⟨Z2058,(R (R Z7205 u18 18) u28 28),Z2058,Z2058⟩,(R u126 Z3303 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z5660 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1439,Z6720,Z1439,Z1439⟩,⟨(R u62 Z2360 62),(R (R Z7497 u18 18) u108 108),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3641⟩,⟨⟨(R u80 Z578 80),(R (R (R Z5835 u56 56) u109 109) u120 120),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R u80 Z1651 80),(R Z6843 u28 28),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2675,Z7637,Z2675,Z2675⟩,(R (R (R Z4639 u56 56) u109 109) u120 120)⟩,⟨⟨(R u80 Z801 80),(R Z6132 u28 28),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1871,(R (R Z6997 u28 28) u108 108),Z1871,Z1871⟩,⟨(R u121 Z2950 121),(R Z7844 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4978 u127 127)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u84 84),Z5517,(R (R Z192 u67 67) u84 84),(R (R Z192 u67 67) u84 84)⟩,⟨Z1129,Z6511,Z1129,Z1129⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7248 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3372⟩,⟨⟨Z387,(R (R Z5702 u56 56) u120 120),Z387,Z387⟩,⟨Z1485,Z6747,Z1485,Z1485⟩,⟨(R (R Z2451 u109 109) u127 127),(R (R Z7525 u18 18) u28 28),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3754⟩,⟨⟨Z631,(R (R Z5863 u56 56) u120 120),Z631,Z631⟩,⟨Z1723,(R Z6870 u108 108),Z1723,Z1723⟩,⟨(R Z2740 u181 181),Z7699,(R Z2740 u181 181),(R Z2740 u181 181)⟩,(R Z4732 u127 127)⟩,⟨⟨(R u65 Z851 65),Z6212,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1923 u109 109),Z7055,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R u57 Z3019 57),(R (R Z5054 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5165 u84 84) u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z989,(R Z6352 u18 18),Z989,Z989⟩,⟨(R Z1975 u110 110),(R Z7114 u108 108),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z290,(R Z5575 u114 114),Z290,Z290⟩,⟨(R u71 Z1175 71),(R Z6568 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R u99 Z2235 99) 107),(R Z7322 u28 28),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,Z3430⟩,⟨⟨Z470,(R (R (R Z5751 u56 56) u120 120) u127 127),Z470,Z470⟩,⟨Z1563,(R (R Z6796 u18 18) u28 28),Z1563,Z1563⟩,⟨Z2566,Z7583,Z2566,Z2566⟩,Z4116⟩,⟨⟨(R Z703 u110 110),Z6000,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u107 (R u99 Z1796 99) 107),Z6898,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u126 Z2807 126),(R Z7742 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4843 u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1064,Z6406,Z1064,Z1064⟩,⟨(R u99 (R u71 Z2021 71) 99),Z7160,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z318 71),(R (R Z5631 u109 109) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6672,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2296,Z7364,Z2296,Z2296⟩,Z3524⟩,⟨⟨(R u107 Z526 107),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1634,Z6824,Z1634,Z1634⟩,⟨(R u99 Z2649 99),(R Z7608 u108 108),(R u99 Z2649 99),(R u99 Z2649 99)⟩,(R Z4440 u109 109)⟩,⟨⟨(R u71 Z751 71),Z6060,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1838,(R Z6956 u18 18),Z1838,Z1838⟩,⟨(R Z2874 u120 120),Z7782,(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R (R Z4898 u56 56) u120 120)⟩⟩,⟨⟨⟨Z160,Z5294,Z160,Z160⟩,⟨Z1113,Z6464,Z1113,Z1113⟩,⟨(R Z2077 u120 120),Z7221,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3318⟩,⟨⟨(R u7 Z341 7),(R (R Z5669 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),Z6731,(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2368 62),(R Z7506 u18 18),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3668⟩,⟨⟨Z586,(R (R Z5844 u56 56) u120 120),Z586,Z586⟩,⟨(R u1 Z1666 1),Z6848,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2686,Z7654,Z2686,Z2686⟩,(R (R Z4663 u56 56) u120 120)⟩,⟨⟨(R u80 Z807 80),Z6152,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1885,(R Z7023 u108 108),Z1885,Z1885⟩,(R u121 Z2954 121),(R Z4996 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5528,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),Z6526,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2147,Z7259,Z2147,Z2147⟩,Z3378⟩,⟨⟨(R u1 Z405 1),(R Z5707 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1496,Z6752,Z1496,Z1496⟩,⟨(R (R (R Z2477 u16 16) u64 64) u176 176),(R Z7533 u18 18),(R (R (R Z2477 u16 16) u64 64) u176 176),(R (R (R Z2477 u16 16) u64 64) u176 176)⟩,Z3818⟩,⟨⟨(R Z650 u109 109),(R (R (R Z5870 u56 56) u120 120) u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1734,Z6875,Z1734,Z1734⟩,⟨Z2757,Z7707,Z2757,Z2757⟩,(R (R Z4748 u56 56) u120 120)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6226,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1931,Z7062,Z1931,Z1931⟩,(R u57 (R u27 Z3031 27) 57),(R (R Z5107 u84 84) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6252,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1953,(R Z7089 u18 18),Z1953,Z1953⟩,Z3071⟩,⟨⟨Z247,(R (R Z5539 u56 56) u120 120),Z247,Z247⟩,⟨(R u7 Z1148 7),(R Z6538 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2161 u58 58) u170 170),(R Z7279 u108 108),(R (R Z2161 u58 58) u170 170),(R (R Z2161 u58 58) u170 170)⟩,Z3386⟩,⟨⟨(R u65 Z424 65),(R Z5727 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1535 126),Z6763,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7559 u18 18),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3825⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u142 142),Z5968,(R (R (R Z675 u16 16) u30 30) u142 142),(R (R (R Z675 u16 16) u30 30) u142 142)⟩,⟨Z1751,Z6885,Z1751,Z1751⟩,⟨Z2769,Z7720,Z2769,Z2769⟩,(R Z4776 u109 109)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5172 u84 84) u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R (R Z6364 u18 18) u28 28),Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R Z7128 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z295,(R Z5583 u127 127),Z295,Z295⟩,⟨Z1194,Z6592,Z1194,Z1194⟩,⟨Z2256,Z7337,Z2256,Z2256⟩,Z3447⟩,⟨⟨(R Z487 u90 90),(R Z5768 u114 114),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1582,(R Z6805 u18 18),Z1582,Z1582⟩,⟨(R (R (R Z2586 u18 18) u58 58) u178 178),(R Z7591 u28 28),(R (R (R Z2586 u18 18) u58 58) u178 178),(R (R (R Z2586 u18 18) u58 58) u178 178)⟩,(R (R Z4243 u56 56) u120 120)⟩,⟨⟨(R u7 Z722 7),Z6020,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6906,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2839,(R (R Z7755 u28 28) u108 108),Z2839,Z2839⟩,Z4863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5232 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1074,Z6426,Z1074,Z1074⟩,⟨Z2032,Z7177,Z2032,Z2032⟩,Z3230⟩,⟨⟨(R u71 Z325 71),(R (R Z5644 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z6694 u108 108),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R Z2318 u173 173),Z7385,(R Z2318 u173 173),(R Z2318 u173 173)⟩,Z3550⟩,⟨⟨Z555,(R (R Z5824 u109 109) u114 114),Z555,Z555⟩,⟨Z1641,Z6834,Z1641,Z1641⟩,⟨(R u99 Z2659 99),Z7621,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z4472⟩,⟨⟨(R u80 Z791 80),Z6092,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u99 Z1851 99),Z6976,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u57 Z2939 57),(R Z7804 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4926⟩⟩,⟨⟨⟨Z165,(R Z5309 u127 127),Z165,Z165⟩,⟨Z1121,Z6484,Z1121,Z1121⟩,⟨(R Z2082 u120 120),Z7232,(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3328⟩,⟨⟨(R u71 Z364 71),(R Z5687 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u157 157),Z6737,(R (R (R Z1469 u25 25) u30 30) u157 157),(R (R (R Z1469 u25 25) u30 30) u157 157)⟩,⟨Z2417,(R Z7517 u18 18),Z2417,Z2417⟩,Z3694⟩,⟨⟨Z609,(R (R (R Z5851 u56 56) u120 120) u127 127),Z609,Z609⟩,⟨(R u65 Z1694 65),Z6857,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z7674 u108 108),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩,(R (R Z4711 u56 56) u120 120)⟩,⟨⟨(R u1 Z823 1),Z6172,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,Z7041,Z1897,Z1897⟩,(R u121 Z2960 121),Z5017⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z966 u67 67) u84 84),Z6264,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1962,Z7096,Z1962,Z1962⟩,Z3115⟩,⟨⟨Z268,(R Z5562 u109 109),Z268,Z268⟩,⟨(R u71 Z1163 71),(R Z6550 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2185 u108 108) u110 110),(R Z7308 u18 18),(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,Z3413⟩,⟨⟨(R u65 Z431 65),Z5734,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1546 126),Z6768,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2521 57),Z7572,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3996⟩,⟨⟨(R u80 Z679 80),Z5980,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1760,Z6890,Z1760,Z1760⟩,⟨(R u62 Z2777 62),Z7725,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4822⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z5178 u84 84) u114 114),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1049,(R Z6380 u18 18),Z1049,Z1049⟩,⟨(R u71 Z2007 71),(R (R Z7133 u28 28) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z304 7),(R (R Z5595 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u56 56),Z6608,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2261,Z7348,Z2261,Z2261⟩,Z3503⟩,⟨⟨(R Z491 u90 90),(R Z5775 u114 114),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1603 u127 127),Z6810,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2631,(R Z7595 u28 28),Z2631,Z2631⟩,Z4383⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6030,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1831,Z6919,Z1831,Z1831⟩,⟨(R Z2849 u56 56),(R Z7761 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R (R (R Z4880 u56 56) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5260 u109 109),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1097 u18 18) u30 30) u150 150),Z6440,(R (R (R Z1097 u18 18) u30 30) u150 150),(R (R (R Z1097 u18 18) u30 30) u150 150)⟩,⟨(R Z2054 u56 56),(R Z7202 u18 18),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5651 u56 56) u120 120) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u155 155),Z6713,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u155 155),(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u155 155)⟩,⟨(R u62 Z2354 62),(R Z7490 u18 18),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3632⟩,⟨⟨Z574,(R (R (R Z5832 u56 56) u109 109) u120 120),Z574,Z574⟩,⟨(R u80 Z1646 80),(R Z6839 u28 28),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2669,(R Z7629 u108 108),Z2669,Z2669⟩,(R Z4588 u127 127)⟩,⟨⟨(R u80 Z798 80),Z6120,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1860,(R Z6992 u28 28),Z1860,Z1860⟩,⟨(R u57 Z2945 57),Z7811,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4966⟩⟩,⟨⟨⟨(R Z189 u67 67),Z5511,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1126,(R Z6496 u28 28),Z1126,Z1126⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7242,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3355⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z5695 u56 56) u114 114) u120 120),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1475,Z6743,Z1475,Z1475⟩,⟨(R Z2427 u43 43),(R Z7521 u18 18),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3729⟩,⟨⟨Z623,(R (R (R Z5860 u56 56) u114 114) u120 120),Z623,Z623⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6861,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2732,(R (R Z7693 u28 28) u108 108),Z2732,Z2732⟩,(R (R (R Z4725 u56 56) u120 120) u127 127)⟩,⟨⟨(R u65 Z845 65),Z6192,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1920,Z7048,Z1920,Z1920⟩,(R u121 Z2964 121),(R (R Z5048 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5150 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z976,(R Z6280 u108 108),Z976,Z976⟩,⟨(R Z1971 u110 110),(R Z7103 u108 108),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R Z3121 u108 108)⟩,⟨⟨Z286,(R (R Z5569 u56 56) u120 120),Z286,Z286⟩,⟨(R u71 Z1171 71),(R Z6560 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 (R u99 Z2230 99) 107),(R Z7315 u18 18),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,Z3424⟩,⟨⟨(R u26 Z456 26),(R (R Z5744 u56 56) u120 120),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1557,Z6778,Z1557,Z1557⟩,⟨(R u121 Z2550 121),Z7579,(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z4092 u109 109)⟩,⟨⟨(R u80 Z689 80),(R Z5990 u28 28),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R Z1764 u114 114),Z6895,(R Z1764 u114 114),(R Z1764 u114 114)⟩,⟨(R u62 Z2790 62),(R Z7736 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4837 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5188 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1056,(R Z6394 u18 18),Z1056,Z1056⟩,⟨(R u99 (R u71 Z2016 71) 99),Z7147,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z315 7),Z5615,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1222,Z6656,Z1222,Z1222⟩,⟨(R Z2266 u43 43),(R Z7356 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3519⟩,⟨⟨(R u27 Z505 27),(R (R Z5783 u56 56) u120 120),(R u27 Z505 27),(R u27 Z505 27)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6818,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u99 Z2645 99),Z7603,(R u99 Z2645 99),(R u99 Z2645 99)⟩,(R (R Z4409 u56 56) u120 120)⟩,⟨⟨(R u71 Z745 71),(R Z6048 u18 18),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1835,Z6931,Z1835,Z1835⟩,⟨Z2864,(R Z7768 u28 28),Z2864,Z2864⟩,(R (R Z4886 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5273,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1105,Z6452,Z1105,Z1105⟩,⟨Z2067,(R Z7209 u18 18),Z2067,Z2067⟩,(R u126 Z3306 126)⟩,⟨⟨(R u7 Z337 7),Z5661,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),Z6725,(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2362 62),(R Z7499 u18 18),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3661⟩,⟨⟨Z580,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z580,Z580⟩,⟨(R u80 Z1652 80),(R (R Z6844 u28 28) u108 108),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2680,(R Z7646 u28 28),Z2680,Z2680⟩,(R Z4644 u109 109)⟩,⟨⟨(R u80 Z803 80),Z6136,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1873,Z7003,Z1873,Z1873⟩,(R u121 Z2951 121),(R (R Z4988 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5518 u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),Z6512,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7251 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3373⟩,⟨⟨(R u1 Z389 1),(R Z5704 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1487,Z6748,Z1487,Z1487⟩,⟨Z2454,(R (R Z7526 u18 18) u28 28),Z2454,Z2454⟩,Z3756⟩,⟨⟨Z646,(R (R Z5866 u56 56) u120 120),Z646,Z646⟩,⟨Z1724,Z6871,Z1724,Z1724⟩,⟨(R Z2741 u181 181),(R Z7701 u108 108),(R Z2741 u181 181),(R Z2741 u181 181)⟩,(R Z4745 u114 114)⟩,⟨⟨(R u65 Z853 65),Z6216,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1924,Z7056,Z1924,Z1924⟩,(R u57 Z3020 57),(R (R (R Z5055 u56 56) u120 120) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5168 u84 84) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z992 u18 18) u28 28) u148 148),(R Z6356 u18 18),(R (R (R Z992 u18 18) u28 28) u148 148),(R (R (R Z992 u18 18) u28 28) u148 148)⟩,⟨(R Z1976 u110 110),Z7122,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z291,(R (R Z5576 u114 114) u127 127),Z291,Z291⟩,⟨Z1177,Z6572,Z1177,Z1177⟩,⟨(R (R u107 Z2238 107) u108 108),Z7326,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3441⟩,⟨⟨Z473,(R Z5752 u127 127),Z473,Z473⟩,⟨(R u27 Z1566 27),(R Z6798 u18 18),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2581 u58 58) u178 178),(R Z7584 u108 108),(R (R Z2581 u58 58) u178 178),(R (R Z2581 u58 58) u178 178)⟩,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨Z705,Z6006,Z705,Z705⟩,⟨(R u99 Z1797 99),Z6899,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u126 Z2818 126),(R Z7743 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4845⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5223,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1067,Z6408,Z1067,Z1067⟩,⟨(R u99 (R u71 Z2022 71) 99),Z7162,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z320 71),(R (R Z5635 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6680,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2308,(R Z7366 u108 108),Z2308,Z2308⟩,Z3525⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R Z5788 u127 127),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R u80 Z1635 80),(R Z6829 u28 28),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u99 Z2651 99),Z7609,(R u99 Z2651 99),(R u99 Z2651 99)⟩,(R (R Z4457 u56 56) u120 120)⟩,⟨⟨(R u80 Z785 80),(R Z6062 u28 28),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u99 Z1845 99),(R Z6961 u28 28),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7783 u108 108),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩,(R Z4900 u127 127)⟩⟩,⟨⟨⟨Z161,(R (R Z5295 u56 56) u120 120),Z161,Z161⟩,⟨Z1114,Z6470,Z1114,Z1114⟩,⟨Z2078,Z7222,Z2078,Z2078⟩,Z3319⟩,⟨⟨(R u7 Z344 7),Z5670,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1445 u84 84) u91 91),Z6732,(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2401,(R (R Z7512 u18 18) u28 28),Z2401,Z2401⟩,Z3670⟩,⟨⟨(R u80 Z589 80),(R (R Z5847 u56 56) u120 120),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u1 Z1677 1),Z6850,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2691 u56 56),Z7661,(R Z2691 u56 56),(R Z2691 u56 56)⟩,(R (R (R Z4683 u56 56) u114 114) u120 120)⟩,⟨⟨(R u80 Z808 80),Z6160,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1888,Z7025,Z1888,Z1888⟩,(R u121 Z2955 121),(R (R Z4999 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5529 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),Z6528,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z7261 u108 108),Z2151,Z2151⟩,Z3380⟩,⟨⟨(R u65 Z415 65),Z5710,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1497,Z6755,Z1497,Z1497⟩,⟨Z2488,(R Z7536 u18 18),Z2488,Z2488⟩,Z3821⟩,⟨⟨(R Z651 u109 109),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1736,Z6876,Z1736,Z1736⟩,⟨Z2758,(R Z7708 u108 108),Z2758,Z2758⟩,(R Z4750 u127 127)⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z6232,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1935,(R Z7082 u18 18),Z1935,Z1935⟩,(R u57 (R u27 Z3033 27) 57),(R Z5111 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5126 u84 84) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u27 Z926 27),(R Z6254 u28 28),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1954,(R Z7090 u18 18),Z1954,Z1954⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z263,Z5547,Z263,Z263⟩,⟨(R u7 Z1149 7),(R Z6546 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2162 u58 58) u170 170),Z7280,(R (R Z2162 u58 58) u170 170),(R (R Z2162 u58 58) u170 170)⟩,Z3388⟩,⟨⟨(R u65 Z427 65),(R Z5728 u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1536 126),(R Z6765 u18 18),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u57 Z2509 57),(R (R Z7562 u18 18) u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3854⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u142 142),(R Z5974 u18 18),(R (R (R Z676 u16 16) u30 30) u142 142),(R (R (R Z676 u16 16) u30 30) u142 142)⟩,⟨Z1753,(R Z6887 u18 18),Z1753,Z1753⟩,⟨Z2770,Z7721,Z2770,Z2770⟩,Z4780⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5173 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,(R Z6368 u18 18),Z1044,Z1044⟩,⟨(R u7 Z1992 7),(R Z7129 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z3181 62)⟩,⟨⟨Z296,(R (R Z5584 u56 56) u120 120),Z296,Z296⟩,⟨Z1196,Z6594,Z1196,Z1196⟩,⟨Z2257,Z7338,Z2257,Z2257⟩,Z3498⟩,⟨⟨Z488,Z5769,Z488,Z488⟩,⟨(R Z1600 u91 91),Z6807,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2613,(R Z7592 u28 28),Z2613,Z2613⟩,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R u7 Z723 7),Z6022,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,Z6911,Z1818,Z1818⟩,⟨Z2842,(R Z7757 u28 28),Z2842,Z2842⟩,Z4864⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5234 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1075,Z6428,Z1075,Z1075⟩,⟨Z2041,Z7182,Z2041,Z2041⟩,Z3231⟩,⟨⟨(R u71 Z326 71),(R (R Z5647 u56 56) u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u27 Z1358 27),(R Z6700 u108 108),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2319 u173 173),Z7387,(R Z2319 u173 173),(R Z2319 u173 173)⟩,Z3606⟩,⟨⟨Z561,(R (R (R (R Z5825 u56 56) u109 109) u114 114) u120 120),Z561,Z561⟩,⟨(R u80 Z1642 80),(R Z6835 u108 108),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2661,(R Z7623 u108 108),Z2661,Z2661⟩,(R Z4524 u109 109)⟩,⟨⟨(R u80 Z795 80),Z6100,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R u99 Z1854 99),Z6986,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u57 Z2940 57),(R Z7808 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4927⟩⟩,⟨⟨⟨Z166,(R (R Z5310 u56 56) u120 120),Z166,Z166⟩,⟨Z1123,Z6488,Z1123,Z1123⟩,⟨Z2083,Z7233,Z2083,Z2083⟩,Z3351⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5689,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u157 157),Z6739,(R (R (R Z1470 u25 25) u30 30) u157 157),(R (R (R Z1470 u25 25) u30 30) u157 157)⟩,⟨(R Z2423 u43 43),(R (R Z7518 u18 18) u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3696⟩,⟨⟨Z615,(R (R (R Z5854 u56 56) u114 114) u120 120),Z615,Z615⟩,⟨(R u65 Z1695 65),Z6858,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z7688 u28 28),(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩,(R (R Z4712 u56 56) u120 120)⟩,⟨⟨(R u1 Z830 1),(R Z6180 u18 18),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1900,Z7044,Z1900,Z1900⟩,(R u121 Z2961 121),(R (R Z5018 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),Z6270,(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1963,(R Z7097 u28 28),Z1963,Z1963⟩,(R Z3118 u108 108)⟩,⟨⟨Z269,(R (R (R Z5563 u56 56) u109 109) u120 120),Z269,Z269⟩,⟨(R u71 Z1165 71),(R Z6552 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2187 u110 110),(R Z7309 u18 18),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3415⟩,⟨⟨Z436,Z5736,Z436,Z436⟩,⟨(R Z1547 u90 90),Z6771,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u121 Z2544 121),Z7573,(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R (R Z4040 u56 56) u120 120)⟩,⟨⟨(R u80 Z680 80),Z5984,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1761 u114 114),(R Z6891 u28 28),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u62 Z2780 62),Z7726,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4825 u127 127)⟩⟩,⟨⟨⟨Z35,(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),Z35,Z35⟩,⟨Z1051,(R Z6384 u18 18),Z1051,Z1051⟩,⟨(R u99 (R u71 Z2010 71) 99),Z7139,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z305 7),(R (R Z5605 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1206 u56 56),Z6620,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2262,(R Z7349 u108 108),Z2262,Z2262⟩,Z3505⟩,⟨⟨(R Z492 u90 90),(R (R (R Z5776 u56 56) u114 114) u120 120),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1604 u91 91) u127 127),Z6812,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2635 u179 179),(R Z7596 u28 28),(R Z2635 u179 179),(R Z2635 u179 179)⟩,(R Z4391 u109 109)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z6031,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1832,Z6920,Z1832,Z1832⟩,⟨(R Z2850 u56 56),(R Z7762 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R Z4882 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5263,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u150 150),Z6442,(R (R (R Z1101 u18 18) u30 30) u150 150),(R (R (R Z1101 u18 18) u30 30) u150 150)⟩,⟨(R Z2055 u56 56),(R Z7203 u18 18),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R (R Z3235 u64 64) u191 191)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z5652 u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u155 155),Z6714,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u155 155),(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u155 155)⟩,⟨(R u62 Z2356 62),(R (R Z7491 u18 18) u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3633⟩,⟨⟨Z575,(R Z5833 u109 109),Z575,Z575⟩,⟨(R u80 Z1649 80),(R Z6840 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2670,Z7632,Z2670,Z2670⟩,(R Z4624 u109 109)⟩,⟨⟨(R u80 Z799 80),Z6124,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1863,(R Z6995 u28 28),Z1863,Z1863⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u185 185),(R Z7813 u108 108),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u185 185),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u185 185)⟩,Z4974⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z5513 u109 109),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1127,Z6500,Z1127,Z1127⟩,⟨(R u121 Z2117 121),Z7243,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3357⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5696 u114 114),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1479,(R Z6744 u108 108),Z1479,Z1479⟩,⟨(R u107 Z2432 107),(R (R Z7522 u18 18) u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3732⟩,⟨⟨Z625,(R (R (R (R Z5861 u56 56) u114 114) u120 120) u127 127),Z625,Z625⟩,⟨(R u65 Z1703 65),Z6862,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,(R Z7695 u28 28),Z2735,Z2735⟩,(R (R (R Z4727 u56 56) u120 120) u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z6196 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1921 u109 109),(R Z7049 u108 108),(R Z1921 u109 109),(R Z1921 u109 109)⟩,(R u126 (R u121 Z2992 121) 126),(R Z5050 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z977,Z6284,Z977,Z977⟩,⟨(R Z1972 u110 110),Z7105,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R Z3123 u108 108)⟩,⟨⟨Z287,(R Z5571 u127 127),Z287,Z287⟩,⟨(R u71 Z1172 71),(R Z6562 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R u99 Z2232 99) 107),(R (R Z7316 u18 18) u108 108),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,Z3425⟩,⟨⟨(R u26 Z459 26),(R (R Z5747 u56 56) u120 120),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u27 Z1559 27),(R Z6793 u18 18),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2551 121),Z7580,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4096⟩,⟨⟨(R u80 Z690 80),(R Z5992 u28 28),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u107 (R u99 Z1793 99) 107),Z6896,(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u62 Z2792 62),(R (R Z7737 u28 28) u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z4839⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5189 u84 84) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1058,(R Z6400 u18 18),Z1058,Z1058⟩,⟨(R u71 Z2018 71),Z7158,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z316 7),(R Z5616 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1229 u84 84),(R Z6660 u108 108),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2267 u43 43),(R Z7357 u28 28),(R Z2267 u43 43),(R Z2267 u43 43)⟩,Z3521⟩,⟨⟨(R Z515 u43 43),(R Z5785 u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R Z6819 u28 28),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2646,Z7606,Z2646,Z2646⟩,(R (R Z4412 u56 56) u120 120)⟩,⟨⟨(R u71 Z746 71),Z6052,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,(R Z6950 u18 18),Z1836,Z1836⟩,⟨(R (R Z2872 u120 120) u127 127),Z7771,(R (R Z2872 u120 120) u127 127),(R (R Z2872 u120 120) u127 127)⟩,(R Z4890 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5274 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1107,(R Z6456 u28 28),Z1107,Z1107⟩,⟨Z2069,(R Z7212 u18 18),Z2069,Z2069⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u7 Z338 7),Z5665,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z6726,(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u62 Z2364 62),(R Z7500 u18 18),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3663⟩,⟨⟨(R u80 Z583 80),(R (R (R Z5840 u56 56) u114 114) u120 120),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1654,(R Z6846 u28 28),Z1654,Z1654⟩,⟨Z2681,(R Z7647 u28 28),Z2681,Z2681⟩,(R (R Z4645 u109 109) u127 127)⟩,⟨⟨(R u80 Z805 80),Z6146,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1876,(R Z7005 u108 108),Z1876,Z1876⟩,(R u121 Z2952 121),(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5519,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),Z6516,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2136,(R Z7252 u28 28),Z2136,Z2136⟩,Z3375⟩,⟨⟨(R u1 Z392 1),(R (R Z5705 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1490,(R Z6750 u18 18),Z1490,Z1490⟩,⟨Z2459,(R (R (R Z7527 u18 18) u28 28) u108 108),Z2459,Z2459⟩,Z3757⟩,⟨⟨(R Z647 u109 109),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1726,Z6873,Z1726,Z1726⟩,⟨(R Z2744 u181 181),Z7703,(R Z2744 u181 181),(R Z2744 u181 181)⟩,Z4746⟩,⟨⟨(R u65 Z854 65),(R Z6220 u108 108),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1925,Z7057,Z1925,Z1925⟩,(R u57 (R u27 Z3022 27) 57),(R (R (R Z5070 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z994 u18 18) u28 28) u148 148),(R Z6358 u18 18),(R (R (R Z994 u18 18) u28 28) u148 148),(R (R (R Z994 u18 18) u28 28) u148 148)⟩,⟨Z1977,Z7123,Z1977,Z1977⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z292,(R Z5580 u127 127),Z292,Z292⟩,⟨Z1182,Z6580,Z1182,Z1182⟩,⟨Z2253,Z7327,Z2253,Z2253⟩,Z3443⟩,⟨⟨Z479,(R (R Z5762 u109 109) u114 114),Z479,Z479⟩,⟨(R u27 Z1572 27),(R Z6800 u18 18),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R (R Z2582 u18 18) u58 58) u178 178),Z7587,(R (R (R Z2582 u18 18) u58 58) u178 178),(R (R (R Z2582 u18 18) u58 58) u178 178)⟩,(R Z4184 u84 84)⟩,⟨⟨(R u7 Z716 7),Z6008,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u107 (R u99 Z1799 99) 107),Z6900,(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R (R Z2821 u114 114) u120 120),(R (R Z7744 u28 28) u108 108),(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩,(R (R Z4846 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5224,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,(R Z6410 u28 28),Z1070,Z1070⟩,⟨(R u71 Z2023 71),(R Z7169 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 (R Z3210 u110 110) 126)⟩,⟨⟨(R u71 Z321 71),(R Z5637 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6682,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2310,Z7372,Z2310,Z2310⟩,Z3545⟩,⟨⟨Z546,(R Z5819 u109 109),Z546,Z546⟩,⟨Z1637,Z6830,Z1637,Z1637⟩,⟨(R u99 Z2655 99),Z7611,(R u99 Z2655 99),(R u99 Z2655 99)⟩,(R (R Z4459 u56 56) u120 120)⟩,⟨⟨(R u80 Z787 80),Z6068,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u99 Z1847 99),Z6965,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7787 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z4901 u56 56) u120 120)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5300 u56 56) u114 114) u120 120),Z162,Z162⟩,⟨Z1116,Z6472,Z1116,Z1116⟩,⟨(R Z2079 u120 120),(R Z7223 u108 108),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3320⟩,⟨⟨(R u71 Z361 71),(R Z5683 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6734 u18 18),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2404,(R Z7513 u18 18),Z2404,Z2404⟩,Z3689⟩,⟨⟨(R Z596 u108 108),Z5848,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u1 Z1678 1),Z6851,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2700,Z7662,Z2700,Z2700⟩,(R (R (R Z4684 u56 56) u114 114) u120 120)⟩,⟨⟨(R u80 Z809 80),Z6162,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1893,Z7026,Z1893,Z1893⟩,(R u121 Z2957 121),Z5000⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5534 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),Z6532,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u58 58) u170 170),Z7266,(R (R Z2157 u58 58) u170 170),(R (R Z2157 u58 58) u170 170)⟩,Z3382⟩,⟨⟨(R u65 Z418 65),Z5712,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1498,Z6756,Z1498,Z1498⟩,⟨(R u80 Z2489 80),(R Z7540 u18 18),(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3822⟩,⟨⟨Z652,Z5956,Z652,Z652⟩,⟨Z1740,Z6877,Z1740,Z1740⟩,⟨Z2761,Z7709,Z2761,Z2761⟩,(R (R Z4762 u84 84) u114 114)⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z6240 u18 18),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1936,(R Z7083 u18 18),Z1936,Z1936⟩,(R u121 Z3046 121),(R (R (R Z5112 u56 56) u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5131 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z940,(R Z6256 u28 28),Z940,Z940⟩,⟨Z1957,(R (R Z7091 u18 18) u108 108),Z1957,Z1957⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z266,(R (R Z5548 u56 56) u120 120),Z266,Z266⟩,⟨(R u71 Z1158 71),(R Z6547 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2171,(R Z7283 u108 108),Z2171,Z2171⟩,Z3390⟩,⟨⟨(R u65 Z428 65),(R (R Z5731 u109 109) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1541 126),Z6766,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2512 57),(R Z7566 u18 18),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3866⟩,⟨⟨(R (R Z677 u30 30) u142 142),(R Z5976 u18 18),(R (R Z677 u30 30) u142 142),(R (R Z677 u30 30) u142 142)⟩,⟨Z1756,Z6888,Z1756,Z1756⟩,⟨Z2771,Z7722,Z2771,Z2771⟩,(R (R Z4781 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5174 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R Z6378 u18 18),Z1046,Z1046⟩,⟨(R u7 Z1993 7),(R Z7131 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 Z3191 62)⟩,⟨⟨Z297,(R (R (R Z5585 u56 56) u120 120) u127 127),Z297,Z297⟩,⟨Z1199,Z6596,Z1199,Z1199⟩,⟨Z2258,(R Z7339 u108 108),Z2258,Z2258⟩,Z3500⟩,⟨⟨(R Z489 u90 90),(R (R Z5771 u56 56) u120 120),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6808 u28 28),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2620,(R (R Z7593 u28 28) u108 108),Z2620,Z2620⟩,Z4372⟩,⟨⟨(R u7 Z725 7),Z6024,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1829,Z6916,Z1829,Z1829⟩,⟨(R Z2847 u56 56),(R Z7758 u28 28),(R Z2847 u56 56),(R Z2847 u56 56)⟩,(R (R Z4865 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5244 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1076,Z6432,Z1076,Z1076⟩,⟨Z2052,(R Z7184 u108 108),Z2052,Z2052⟩,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R u71 Z330 71),(R Z5649 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u27 Z1360 27),Z6708,(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨(R Z2320 u173 173),Z7391,(R Z2320 u173 173),(R Z2320 u173 173)⟩,Z3610⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u140 140),(R (R Z5826 u109 109) u114 114),(R (R (R Z572 u16 16) u28 28) u140 140),(R (R (R Z572 u16 16) u28 28) u140 140)⟩,⟨Z1643,Z6837,Z1643,Z1643⟩,⟨Z2666,Z7626,Z2666,Z2666⟩,(R Z4560 u109 109)⟩,⟨⟨(R u80 Z796 80),Z6104,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1856,Z6987,Z1856,Z1856⟩,⟨(R u57 Z2942 57),Z7809,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4929 u109 109)⟩⟩,⟨⟨⟨Z182,(R (R (R Z5311 u56 56) u120 120) u127 127),Z182,Z182⟩,⟨Z1124,Z6492,Z1124,Z1124⟩,⟨(R u57 Z2089 57),(R Z7234 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3352⟩,⟨⟨(R u71 Z366 71),(R (R Z5690 u56 56) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1472 u25 25) u30 30) u157 157),Z6740,(R (R (R Z1472 u25 25) u30 30) u157 157),(R (R (R Z1472 u25 25) u30 30) u157 157)⟩,⟨Z2425,(R Z7519 u18 18),Z2425,Z2425⟩,Z3725⟩,⟨⟨Z620,(R (R (R Z5857 u56 56) u114 114) u120 120),Z620,Z620⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6859 u108 108),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2719,(R Z7691 u28 28),Z2719,Z2719⟩,(R (R Z4723 u56 56) u120 120)⟩,⟨⟨(R u65 Z840 65),Z6184,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1903,Z7045,Z1903,Z1903⟩,(R u121 Z2962 121),(R (R Z5039 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5146 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),Z6272,(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨Z1966,Z7101,Z1966,Z1966⟩,Z3119⟩,⟨⟨Z270,(R (R Z5565 u109 109) u127 127),Z270,Z270⟩,⟨(R u71 Z1167 71),(R (R Z6554 u28 28) u108 108),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z7312 u18 18),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,Z3420⟩,⟨⟨Z440,(R (R (R Z5740 u56 56) u114 114) u120 120),Z440,Z440⟩,⟨Z1553,Z6773,Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R Z7574 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4072⟩,⟨⟨(R u80 Z681 80),Z5986,(R u80 Z681 80),(R u80 Z681 80)⟩,⟨(R Z1762 u114 114),Z6892,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u62 Z2781 62),(R Z7728 u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4834⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1053,(R (R Z6386 u18 18) u108 108),Z1053,Z1053⟩,⟨(R u71 Z2012 71),(R Z7141 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z306 7),Z5613,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1207 u56 56),Z6622,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2263 u43 43),(R Z7353 u28 28),(R Z2263 u43 43),(R Z2263 u43 43)⟩,Z3506⟩,⟨⟨Z493,(R Z5777 u114 114),Z493,Z493⟩,⟨(R (R Z1605 u91 91) u127 127),Z6813,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2637 u35 35) u179 179),Z7599,(R (R Z2637 u35 35) u179 179),(R (R Z2637 u35 35) u179 179)⟩,(R Z4392 u109 109)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6032,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1833,Z6921,Z1833,Z1833⟩,⟨Z2851,(R (R Z7764 u28 28) u108 108),Z2851,Z2851⟩,Z4884⟩⟩,⟨⟨⟨Z87,(R Z5269 u109 109),Z87,Z87⟩,⟨(R (R (R Z1102 u18 18) u30 30) u150 150),Z6444,(R (R (R Z1102 u18 18) u30 30) u150 150),(R (R (R Z1102 u18 18) u30 30) u150 150)⟩,⟨Z2057,(R Z7204 u18 18),Z2057,Z2057⟩,(R u126 Z3302 126)⟩,⟨⟨Z334,Z5653,Z334,Z334⟩,⟨(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u155 155),Z6715,(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u155 155),(R (R (R u27 (R Z1365 u25 25) 27) u28 28) u155 155)⟩,⟨(R u62 Z2358 62),(R Z7495 u18 18),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3637⟩,⟨⟨(R u80 Z577 80),(R (R Z5834 u109 109) u127 127),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1650,(R Z6842 u28 28),Z1650,Z1650⟩,⟨Z2674,(R Z7633 u28 28),Z2674,Z2674⟩,(R Z4636 u109 109)⟩,⟨⟨(R u80 Z800 80),Z6128,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1870 u108 108),(R Z6996 u28 28),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u121 Z2949 121),(R Z7814 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4976 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u84 84),(R Z5515 u114 114),(R (R Z191 u67 67) u84 84),(R (R Z191 u67 67) u84 84)⟩,⟨Z1128,Z6510,Z1128,Z1128⟩,⟨(R u121 Z2119 121),(R Z7244 u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3359⟩,⟨⟨(R u71 Z370 71),(R (R Z5699 u56 56) u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1484,Z6746,Z1484,Z1484⟩,⟨(R u107 Z2434 107),(R (R Z7523 u18 18) u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3752⟩,⟨⟨Z628,(R (R Z5862 u114 114) u127 127),Z628,Z628⟩,⟨Z1712,Z6869,Z1712,Z1712⟩,⟨Z2738,(R Z7696 u28 28),Z2738,Z2738⟩,(R (R (R Z4728 u56 56) u120 120) u127 127)⟩,⟨⟨(R u65 Z849 65),Z6200,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1922 u109 109),Z7052,(R Z1922 u109 109),(R Z1922 u109 109)⟩,(R u126 (R u121 Z2997 121) 126),(R Z5053 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5156 u84 84) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,Z6292,Z980,Z980⟩,⟨(R Z1974 u110 110),Z7112,(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3124⟩,⟨⟨Z289,(R (R (R Z5574 u56 56) u114 114) u120 120),Z289,Z289⟩,⟨(R u71 Z1174 71),(R Z6564 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z7319 u18 18),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,Z3427⟩,⟨⟨Z462,(R (R Z5750 u56 56) u120 120),Z462,Z462⟩,⟨(R u27 Z1560 27),(R Z6795 u18 18),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2556 u114 114),Z7582,(R Z2556 u114 114),(R Z2556 u114 114)⟩,(R (R Z4111 u56 56) u120 120)⟩,⟨⟨(R u80 Z692 80),Z5996,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u99 Z1794 99),(R Z6897 u108 108),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u126 Z2806 126),(R Z7738 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4842⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1060,Z6404,Z1060,Z1060⟩,⟨(R u71 Z2019 71),(R Z7159 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6664,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2268,(R (R Z7358 u28 28) u108 108),Z2268,Z2268⟩,Z3522⟩,⟨⟨(R u107 Z523 107),(R (R Z5786 u56 56) u120 120),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6823,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u99 Z2647 99),Z7607,(R u99 Z2647 99),(R u99 Z2647 99)⟩,(R Z4420 u127 127)⟩,⟨⟨(R u71 Z748 71),Z6056,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1837,(R Z6953 u18 18),Z1837,Z1837⟩,⟨(R (R Z2873 u120 120) u127 127),(R Z7772 u108 108),(R (R Z2873 u120 120) u127 127),(R (R Z2873 u120 120) u127 127)⟩,(R (R (R Z4891 u56 56) u114 114) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z5291 u109 109) u127 127),Z141,Z141⟩,⟨Z1108,Z6460,Z1108,Z1108⟩,⟨Z2071,(R Z7217 u28 28),Z2071,Z2071⟩,Z3317⟩,⟨⟨(R u7 Z340 7),(R Z5666 u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1443 u90 90) u91 91),Z6730,(R (R Z1443 u90 90) u91 91),(R (R Z1443 u90 90) u91 91)⟩,⟨(R u62 Z2367 62),(R Z7503 u18 18),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3665⟩,⟨⟨(R u80 Z584 80),(R Z5841 u114 114),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1659,(R Z6847 u28 28),Z1659,Z1659⟩,⟨Z2682,(R (R Z7648 u28 28) u108 108),Z2682,Z2682⟩,(R (R Z4648 u109 109) u127 127)⟩,⟨⟨(R u80 Z806 80),Z6148,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1879,Z7022,Z1879,Z1879⟩,(R u121 Z2953 121),Z4995⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5524 u109 109),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),Z6524,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2141,(R Z7254 u28 28),Z2141,Z2141⟩,Z3376⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1495,Z6751,Z1495,Z1495⟩,⟨Z2465,(R (R Z7529 u18 18) u28 28),Z2465,Z2465⟩,Z3800⟩,⟨⟨(R Z649 u109 109),(R (R Z5869 u56 56) u120 120),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1729,(R Z6874 u108 108),Z1729,Z1729⟩,⟨Z2746,Z7706,Z2746,Z2746⟩,Z4747⟩,⟨⟨(R u65 Z856 65),Z6224,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R Z7058 u28 28),Z1928,Z1928⟩,(R u57 Z3029 57),(R Z5102 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5170 u84 84) u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z996 u18 18) u28 28) u148 148),(R Z6360 u18 18),(R (R (R Z996 u18 18) u28 28) u148 148),(R (R (R Z996 u18 18) u28 28) u148 148)⟩,⟨(R u7 Z1981 7),(R Z7124 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z293,(R (R Z5581 u56 56) u120 120),Z293,Z293⟩,⟨Z1183,Z6584,Z1183,Z1183⟩,⟨Z2254,(R Z7328 u108 108),Z2254,Z2254⟩,Z3445⟩,⟨⟨Z481,(R Z5764 u109 109),Z481,Z481⟩,⟨Z1577,(R (R Z6802 u18 18) u108 108),Z1577,Z1577⟩,⟨(R (R (R Z2584 u18 18) u58 58) u178 178),(R Z7588 u28 28),(R (R (R Z2584 u18 18) u58 58) u178 178),(R (R (R Z2584 u18 18) u58 58) u178 178)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨(R u7 Z719 7),Z6012,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u107 (R u99 Z1805 99) 107),Z6904,(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2825,(R Z7745 u28 28),Z2825,Z2825⟩,(R (R Z4856 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5227 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1072,(R Z6412 u28 28),Z1072,Z1072⟩,⟨Z2030,Z7175,Z2030,Z2030⟩,Z3228⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5640 u56 56) u114 114) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1279 121),Z6688,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2313,Z7383,Z2313,Z2313⟩,Z3546⟩,⟨⟨Z548,(R (R (R Z5820 u56 56) u109 109) u120 120),Z548,Z548⟩,⟨(R u80 Z1638 80),Z6831,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u99 Z2656 99),Z7618,(R u99 Z2656 99),(R u99 Z2656 99)⟩,(R (R Z4460 u56 56) u120 120)⟩,⟨⟨(R u80 Z788 80),Z6080,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u99 Z1848 99),Z6966,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2877 u127 127),Z7796,(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R (R Z4918 u56 56) u84 84) u120 120)⟩⟩,⟨⟨⟨Z163,(R (R Z5307 u56 56) u120 120),Z163,Z163⟩,⟨Z1118,Z6476,Z1118,Z1118⟩,⟨(R Z2080 u120 120),Z7226,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3322⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z5684 u56 56) u109 109) u120 120),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1447,Z6735,Z1447,Z1447⟩,⟨Z2411,(R Z7514 u18 18),Z2411,Z2411⟩,Z3690⟩,⟨⟨Z599,(R Z5849 u127 127),Z599,Z599⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6852 u108 108),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R (R Z2713 u114 114) u120 120),(R Z7663 u108 108),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩,(R (R Z4699 u56 56) u120 120)⟩,⟨⟨(R u80 Z810 80),Z6164,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1894,(R Z7039 u18 18),Z1894,Z1894⟩,(R u121 Z2958 121),Z5007⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5537,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R Z6534 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u58 58) u170 170),Z7271,(R (R Z2159 u58 58) u170 170),(R (R Z2159 u58 58) u170 170)⟩,Z3384⟩,⟨⟨(R u65 Z421 65),(R (R Z5714 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1499,Z6758,Z1499,Z1499⟩,⟨(R u80 Z2490 80),(R Z7552 u18 18),(R u80 Z2490 80),(R u80 Z2490 80)⟩,Z3823⟩,⟨⟨Z657,Z5960,Z657,Z657⟩,⟨Z1743,(R Z6879 u108 108),Z1743,Z1743⟩,⟨Z2766,Z7718,Z2766,Z2766⟩,(R (R (R Z4765 u56 56) u84 84) u120 120)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6244,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1937,(R Z7084 u18 18),Z1937,Z1937⟩,(R u121 (R u107 Z3047 107) 121),(R (R Z5114 u84 84) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28949 ok28949)
