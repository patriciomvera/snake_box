import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s41277 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 85771235573788) (lf 891797393312579610) (lf 90117)) (node (lf 6778429477) (lf 8043735273822407524396) (lf 6778429477) (lf 6778429477)) (node (lf 128106595147973) (lf 134702925594632) (lf 128106595147973) (lf 128106595147973)) (node (lf 1630361895557480490) (lf 675621309442588680) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1269899) (lf 1008916276754251848) (lf 891813892295540772) (lf 1269899)) (node (lf 130303739076749) (lf 864791188308705334) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 1130494776001740822) (lf 16040730831) (lf 16040730831)) (node (lf 9445854497302812360888) (lf 936839987327189000) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12013756563) (lf 900803493190123544) (lf 127556906319946) (lf 12013756563)) (node (lf 100617327796375) (lf 15033172026) (lf 100617327796375) (lf 100617327796375)) (node (lf 2040021) (lf 1103486373316771876) (lf 2040021) (lf 2040021)) (node (lf 3326235) (lf 7305586270103599759372) (lf 3326235) (lf 3326235))) (node (node (lf 1286173) (lf 8412580074508629049372) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 9150611993433217990732) (lf 5033730115) (lf 5033730115)) (node (lf 6778806339) (lf 134703463465030) (lf 6778806339) (lf 6778806339)) (node (lf 3211615) (lf 828753600833699860) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597573) (lf 94567328596012) (lf 747687700647411744) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 11543593004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 1103463281961631756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449747505) (lf 82465519747080) (lf 7449747505) (lf 7449747505))) (node (node (lf 7526974222789667537028) (lf 14228217940) (lf 1044931881713664038) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 7822338321638029361206) (lf 7449600047) (lf 7449600047)) (node (lf 5436416017) (lf 134705744887830) (lf 5436416017) (lf 5436416017)) (node (lf 3187075) (lf 127555160375304) (lf 3187075) (lf 3187075))) (node (node (lf 702645114753925252) (lf 8265060162915189489688) (lf 1044949476315889738) (lf 702645114753925252)) (node (lf 136351858475160) (lf 8486457142587358347328) (lf 136351858475160) (lf 136351858475160)) (node (lf 1117015867118911640) (lf 1130500274633703462) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 3309867) (lf 7305649320498383061004) (lf 3309867) (lf 3309867))) (node (node (lf 103364630315148) (lf 8412670146501176623132) (lf 103364630315148) (lf 103364630315148)) (node (lf 55530505183301) (lf 125358553464916) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497681061) (lf 1130517868430622782) (lf 130307497681061) (lf 130307497681061)) (node (lf 3391851) (lf 7674737328758622568468) (lf 3391851) (lf 3391851)))) (node (node (node (lf 4630585349) (lf 125351036878855) (lf 104465953177632) (lf 4630585349)) (node (lf 58827831894059) (lf 1008911876090232884) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921869) (lf 1103490769752735756) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 891797393312530440) (lf 2023635) (lf 2023635))) (node (node (lf 1302663) (lf 136348770959466) (lf 1044957170481479718) (lf 1302663)) (node (lf 1466419) (lf 9150593966940080570422) (lf 1466419) (lf 1466419)) (node (lf 14698586323) (lf 1130525562596212762) (lf 14698586323) (lf 14698586323)) (node (lf 3178761) (lf 1071964470836232200) (lf 3178761) (lf 3178761))) (node (node (lf 12282224791) (lf 7084324429206577840156) (lf 12282224791) (lf 12282224791)) (node (lf 35738356211743) (lf 9150503904843137646664) (lf 35738356211743) (lf 35738356211743)) (node (lf 745549) (lf 1103478677137915946) (lf 745549) (lf 745549)) (node (lf 3309887) (lf 5682272796012252938260) (lf 3309887) (lf 3309887))) (node (node (lf 14966579351) (lf 864785690750517292) (lf 14966579351) (lf 14966579351)) (node (lf 125907571875973) (lf 125359358771296) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608643239) (lf 134705745281094) (lf 128108608643239) (lf 128108608643239)) (node (lf 3473785) (lf 1044925283570057238) (lf 3473785) (lf 3473785)))) (node (node (node (lf 319495) (lf 105562176487482) (lf 6494001601647080685604) (lf 319495)) (node (lf 1351104630041640972) (lf 1008922871206674484) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1062962225558880396) (lf 134702523645972) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130791) (lf 747687700647411720) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026940557) (lf 9150287705672744402968) (lf 1044949474571059248) (lf 14026940557)) (node (lf 65425170161703) (lf 1026932871938015290) (lf 65425170161703) (lf 65425170161703)) (node (lf 1098995421161226388) (lf 138002265882656) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3326223) (lf 6272559594774731063308) (lf 3326223) (lf 3326223))) (node (node (lf 50029725442067) (lf 7084369465202851627036) (lf 50029725442067) (lf 50029725442067)) (node (lf 1441187619047604256) (lf 13422641224) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101321375) (lf 1103489672657010736) (lf 15101321375) (lf 15101321375)) (node (lf 3342663) (lf 765693303332274196) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 94565114003500) (lf 2886000675) (lf 2886000675)) (node (lf 12027736546106338197510) (lf 137998641561608) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8781695141208057757862) (lf 138004683096174) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 83571943833624) (lf 999900282413105174) (lf 83571943833624) (lf 83571943833624))))) (node (node (node (node (lf 548871) (lf 954848891969896476) (lf 7305649328194964455450) (lf 548871)) (node (lf 125905692565637) (lf 116559775957036) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399365) (lf 134703462531080) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 747678904554258440) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 13422878792) (lf 7674728330355460833316) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 1008906378532044854) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972615) (lf 134702523662358) (lf 14966972615) (lf 14966972615)) (node (lf 2056381) (lf 101166478606344) (lf 2056381) (lf 2056381))) (node (node (lf 29139004497941) (lf 1026904284635545624) (lf 7305793463174249873470) (lf 29139004497941)) (node (lf 9076653869361651925158) (lf 868410) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1843353) (lf 1103490771363348516) (lf 1843353) (lf 1843353)) (node (lf 3277089) (lf 6272586616372495335436) (lf 3277089) (lf 3277089))) (node (node (lf 15944730714125) (lf 105563585773596) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644359235) (lf 136353133035596) (lf 6644359235) (lf 6644359235)) (node (lf 15369789635) (lf 138002669437008) (lf 15369789635) (lf 15369789635)) (node (lf 3342687) (lf 1044926382947483668) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597575) (lf 1026915279751708679) (lf 127554354970656) (lf 1597575)) (node (lf 1035927981061849222) (lf 954863182198259764) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 120410416455883) (lf 137998104789004) (lf 120410416455883) (lf 120410416455883)) (node (lf 974947) (lf 792716001010696200) (lf 974947) (lf 974947))) (node (node (lf 385041) (lf 1117012563684425818) (lf 909828290939273254) (lf 385041)) (node (lf 4362477615) (lf 112162400469046) (lf 4362477615) (lf 4362477615)) (node (lf 114912724066449) (lf 137999044313114) (lf 114912724066449) (lf 114912724066449)) (node (lf 3252619) (lf 111063023042568) (lf 3252619) (lf 3252619))) (node (node (lf 954848892909928580) (lf 116558433779736) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1414164371814629418) (lf 8265123235300205346880) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6107586635) (lf 1103489671985922086) (lf 6107586635) (lf 6107586635)) (node (lf 3375413) (lf 1044928581433901068) (lf 3375413) (lf 3375413))) (node (node (lf 4228128799) (lf 8265123215508996046876) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 14227947604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 128108474179749) (lf 1130534361105285182) (lf 128108474179749) (lf 128108474179749)) (node (lf 3285391) (lf 1044949472692011028) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 1105972) (lf 122058139484192) (lf 2483200005)) (node (lf 90068884532267569981440010) (lf 918844280247222324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436448781) (lf 1130525561656688652) (lf 5436448781) (lf 5436448781)) (node (lf 2056371) (lf 91262015504392) (lf 2056371) (lf 2056371))) (node (node (lf 1187857) (lf 1138794) (lf 909828291207708714) (lf 1187857)) (node (lf 3959873587) (lf 12214681654) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 134701314785312) (lf 1728707) (lf 1728707)) (node (lf 3326217) (lf 936859778536783880) (lf 3326217) (lf 3326217))) (node (node (lf 13745439023113) (lf 8264916049926136627228) (lf 13745439023113) (lf 13745439023113)) (node (lf 11732417495893667069982) (lf 9150539933640156676168) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 794653) (lf 1130511270018580522) (lf 794653) (lf 794653)) (node (lf 3440961) (lf 828744804740546580) (lf 3440961) (lf 3440961))) (node (node (lf 35736342732825) (lf 1035922479140732972) (lf 35736342732825) (lf 35736342732825)) (node (lf 125908377182341) (lf 15033253984) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805324288199) (lf 1130517869235929162) (lf 135805324288199) (lf 135805324288199)) (node (lf 3219847) (lf 7674593214670058078230) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1630343) (lf 119856096297018) (lf 7674593222366639472676) (lf 1630343)) (node (lf 97318390292621) (lf 1008926169741606964) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1103490770289606676) (lf 5436465223) (lf 5436465223)) (node (lf 16577781943) (lf 855774093314916360) (lf 16577781943) (lf 16577781943))) (node (node (lf 1812111379) (lf 7084324427007554584600) (lf 936853188446388286) (lf 1812111379)) (node (lf 11437512784544503578646) (lf 1008922871206674490) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1827015) (lf 138003608223776) (lf 1827015) (lf 1827015)) (node (lf 3162391) (lf 7231790286609372577804) (lf 3162391) (lf 3162391))) (node (node (lf 85231410240267290920763402) (lf 8264961085922410414108) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 8412670172889455689804) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843297) (lf 1103492971191943216) (lf 1843297) (lf 1843297)) (node (lf 3195211) (lf 882786895388737556) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 8043645201829859950636) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 16441933832) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608659657) (lf 76967961526280) (lf 128108608659657) (lf 128108608659657)) (node (lf 954846692946640920) (lf 7674728322658879438870) (lf 954846692946640920) (lf 954846692946640920))))) (node (node (node (node (lf 286739) (lf 1008892087766876188) (lf 828755800259641370) (lf 286739)) (node (lf 125355399856260) (lf 119858310889516) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044949476249747652) (lf 134704133701640) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 61030076833871) (lf 882786895388639240) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 95118293082253) (lf 1026932874287022156) (lf 8191291207615796346916) (lf 95118293082253)) (node (lf 3288719399) (lf 12214288438) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 1103489670912180246) (lf 1712209) (lf 1712209)) (node (lf 2007277) (lf 999892582073188360) (lf 2007277) (lf 2007277))) (node (node (lf 83418980732527781374738436) (lf 7822284261949826400280) (lf 1044943977952362558) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 8043699256020504772672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101239497) (lf 1130517866685792292) (lf 15101239497) (lf 15101239497)) (node (lf 3227943) (lf 7305604284502109274124) (lf 3227943) (lf 3227943))) (node (node (lf 86322065875085) (lf 8043699236229295472668) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 119860995244116) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 134706147819630) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375461) (lf 1044931880505704468) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335443) (lf 100064886702132) (lf 891803990382395424) (lf 1335443)) (node (lf 3288653833) (lf 12214255668) (lf 3288653833) (lf 3288653833)) (node (lf 8043708269824413548682) (lf 1130496974353940492) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1666396739890462770) (lf 909809593067159560) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 647215) (lf 1035951068926492768) (lf 1071957877524906022) (lf 647215)) (node (lf 3288702993) (lf 954863183674900534) (lf 3288702993) (lf 3288702993)) (node (lf 1008921229322190992) (lf 1130500273828397082) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3318163) (lf 130854232637448) (lf 3318163) (lf 3318163))) (node (node (lf 10256524826167014998022) (lf 9150593950447406153752) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953559197) (lf 123158187999296) (lf 12953559197) (lf 12953559197)) (node (lf 122610245001371) (lf 1103492970520854566) (lf 122610245001371) (lf 122610245001371)) (node (lf 3506485) (lf 1044931879968833548) (lf 3506485) (lf 3506485))) (node (node (lf 6375596059) (lf 8486511165991677591580) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 123159932829786) (lf 117111747289283) (lf 117111747289283)) (node (lf 9003056068993060733092) (lf 1130525565414785092) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3482023) (lf 792716001010778134) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 954863185889493046) (lf 891820483057057824) (lf 11074117765)) (node (lf 11476942986) (lf 13422362676) (lf 11476942986) (lf 11476942986)) (node (lf 130305886871749) (lf 1130485979774369812) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224480056518695862450) (lf 104457765650440) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5435957261) (lf 702645108243398680) (lf 891813893100847152) (lf 5435957261)) (node (lf 169328347856932) (lf 1008911876090232890) (lf 169328347856932) (lf 169328347856932)) (node (lf 1744981) (lf 16443179040) (lf 1744981) (lf 1744981)) (node (lf 3260685) (lf 1071971067906097160) (lf 3260685) (lf 3260685))) (node (node (lf 101715094462613) (lf 900805692213329948) (lf 101715094462613) (lf 101715094462613)) (node (lf 12886466742) (lf 119860189937736) (lf 12886466742) (lf 12886466742)) (node (lf 1826911) (lf 1130525563669954602) (lf 1826911) (lf 1826911)) (node (lf 3195205) (lf 1044917586854330388) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293657) (lf 7527091331768779194412) (lf 53330676293657) (lf 53330676293657)) (node (lf 8412670170696942895236) (lf 15301689444) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526567) (lf 1130525566220091472) (lf 131407143526567) (lf 131407143526567)) (node (lf 112159246352395) (lf 7231916392896497319958) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 4899151881) (lf 475147) (lf 1044928583044513828) (lf 4899151881)) (node (lf 130303739125925) (lf 1117015860944044084) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989323) (lf 1130525562193559572) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 127554354970632) (lf 25233924214) (lf 25233924214))) (node (node (lf 5570256915) (lf 864774695634239512) (lf 999906881764573252) (lf 5570256915)) (node (lf 101717107957911) (lf 14227767354) (lf 101717107957911) (lf 101717107957911)) (node (lf 1630359) (lf 138004682096672) (lf 1630359) (lf 1630359)) (node (lf 3293463) (lf 8191020978444014092300) (lf 3293463) (lf 3293463))) (node (node (lf 87421711769747) (lf 981870486714007580) (lf 87421711769747) (lf 87421711769747)) (node (lf 141300197695665) (lf 116561923440716) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321425) (lf 1130525564072607792) (lf 15101321425) (lf 15101321425)) (node (lf 3178833) (lf 127553281196052) (lf 3178833) (lf 3178833))) (node (node (lf 12013887651) (lf 9150449846254446313516) (lf 12013887651) (lf 12013887651)) (node (lf 44535120453641) (lf 134701314785288) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 792710503452475400) (lf 128108541542600) (lf 128108541542600)) (node (lf 1026904287253135384) (lf 8191246163922941165590) (lf 1026904287253135384) (lf 1026904287253135384))))) (node (node (node (node (lf 1106053) (lf 10470121500) (lf 127555698114586) (lf 1106053)) (node (lf 3691307043) (lf 123156845821996) (lf 3691307043) (lf 3691307043)) (node (lf 58829040083011) (lf 16443572232) (lf 58829040083011) (lf 58829040083011)) (node (lf 16040902862) (lf 999880487445102600) (lf 16040902862) (lf 16040902862))) (node (node (lf 112710479093893) (lf 1035944471588290644) (lf 828755801064947750) (lf 112710479093893)) (node (lf 4228243499) (lf 7527172402059630149686) (lf 4228243499) (lf 4228243499)) (node (lf 5436448841) (lf 1130514567211335702) (lf 5436448841) (lf 5436448841)) (node (lf 17249018081) (lf 891809487940616200) (lf 17249018081) (lf 17249018081))) (node (node (lf 86321931657349) (lf 105563317338136) (lf 1044943978355015748) (lf 86321931657349)) (node (lf 136902151184537) (lf 112163071557696) (lf 136902151184537) (lf 136902151184537)) (node (lf 14295834777) (lf 1103512761596231716) (lf 14295834777) (lf 14295834777)) (node (lf 3457321) (lf 855760899175350284) (lf 3457321) (lf 3457321))) (node (node (lf 86321998758028) (lf 9150503880653881835548) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235375299) (lf 9150593983432754987092) (lf 15235375299) (lf 15235375299)) (node (lf 195719848296484) (lf 1103490773108179006) (lf 195719848296484) (lf 195719848296484)) (node (lf 3539301) (lf 127555698065428) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1089541) (lf 109960223064116) (lf 101166881308704) (lf 1089541)) (node (lf 162730942431240) (lf 475188) (lf 162730942431240) (lf 162730942431240)) (node (lf 981897982089117834) (lf 138001058463756) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007251) (lf 84664543035400) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 126453166194790) (lf 7674737338654227218470) (lf 1302673)) (node (lf 12886352044) (lf 981884781439172662) (lf 12886352044) (lf 12886352044)) (node (lf 6107603027) (lf 1103490770692259866) (lf 6107603027) (lf 6107603027)) (node (lf 3482023) (lf 936853181466918920) (lf 3482023) (lf 3482023))) (node (node (lf 10268893331) (lf 126454038577176) (lf 10268893331) (lf 10268893331)) (node (lf 35738356244535) (lf 12885770304) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126021967331803290) (lf 1103503965637296166) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3359035) (lf 7674728317161321299980) (lf 3359035) (lf 3359035))) (node (node (lf 10671579287) (lf 125354795368476) (lf 10671579287) (lf 10671579287)) (node (lf 125907840344261) (lf 14630600794) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029808136231) (lf 1130514570432561222) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375481) (lf 127553415413782) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221798021) (lf 1008906378532012043) (lf 936857579513495584) (lf 13221798021)) (node (lf 24741897609229) (lf 1035940071326974004) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323533) (lf 1103473178103300116) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 114354578259976) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 8043483061248158040088) (lf 7674728336952530599984) (lf 3288604689)) (node (lf 1499191) (lf 13422362682) (lf 1499191) (lf 1499191)) (node (lf 14295916741) (lf 134703328296992) (lf 14295916741) (lf 14295916741)) (node (lf 3211535) (lf 5682263784414951669772) (lf 3211535) (lf 3211535))) (node (node (lf 101165338640532) (lf 1008892084880834588) (lf 101165338640532) (lf 101165338640532)) (node (lf 1581121) (lf 9150611991234194735176) (lf 1581121) (lf 1581121)) (node (lf 1576312652513787934) (lf 134702523875376) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3211591) (lf 7010456383720266088468) (lf 3211591) (lf 3211591))) (node (node (lf 87046201075363972919787536) (lf 864785690750566444) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12027628456416746422278) (lf 16643981418) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 131407143297191) (lf 134705745477726) (lf 131407143297191) (lf 131407143297191)) (node (lf 702645106632753159) (lf 1044931880639922198) (lf 702645106632753159) (lf 702645106632753159)))) (node (node (node (lf 221195) (lf 1035933476472012864) (lf 7305703376888051138596) (lf 221195)) (node (lf 130304007577765) (lf 126450951569460) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 1130488178931875862) (lf 7449862223) (lf 7449862223)) (node (lf 16712130745) (lf 855775192826560520) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161191059) (lf 1026904284635496472) (lf 936857586492899398) (lf 14161191059)) (node (lf 101717107859607) (lf 14630469690) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966907031) (lf 1103478676735262756) (lf 14966907031) (lf 14966907031)) (node (lf 3162395) (lf 675616912067182604) (lf 3162395) (lf 3162395))) (node (node (lf 8043492070650799079562) (lf 7379562406379015110684) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1153027620231119024) (lf 8486511192379956658252) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589668560) (lf 1130534360165761072) (lf 140752589668560) (lf 140752589668560)) (node (lf 3277139) (lf 7674584206371291693076) (lf 3277139) (lf 3277139))) (node (node (lf 6778298403) (lf 8043699245025388494892) (lf 6778298403) (lf 6778298403)) (node (lf 1477224663142154248) (lf 134701985955848) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 61030076801067) (lf 909804095508938760) (lf 61030076801067) (lf 61030076801067)) (node (lf 774704907143184412) (lf 747682203089240090) (lf 774704907143184412) (lf 774704907143184412)))))) (node (node (node (node (node (lf 155653) (lf 864776894657298443) (lf 936833390257373210) (lf 155653)) (node (lf 29140078338053) (lf 8265096202707324796972) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027399367) (lf 138001460477960) (lf 14027399367) (lf 14027399367)) (node (lf 15906676941) (lf 693635708220506120) (lf 15906676941) (lf 15906676941))) (node (node (lf 1400971) (lf 1026930675263766600) (lf 936849888569327652) (lf 1400971)) (node (lf 6936768500368374268044) (lf 918834384642457654) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198023) (lf 1130496975025029142) (lf 13893198023) (lf 13893198023)) (node (lf 2056411) (lf 999890383049900040) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 918817891968040984) (lf 127557308973136) (lf 14161240211)) (node (lf 105015642742935) (lf 15301640250) (lf 105015642742935) (lf 105015642742935)) (node (lf 1745049) (lf 1130507971080994852) (lf 1745049) (lf 1745049)) (node (lf 3178785) (lf 1044917586317459468) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236565) (lf 8486367050803601473564) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570601027) (lf 125358016593996) (lf 5570601027) (lf 5570601027)) (node (lf 6778806307) (lf 138001998348358) (lf 6778806307) (lf 6778806307)) (node (lf 3244383) (lf 7305658332095684329492) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1138823) (lf 954857688331354156) (lf 792723697592205344) (lf 1138823)) (node (lf 127005875298467) (lf 136350985551916) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 1130484879725854732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 24696963152) (lf 738672804676943880) (lf 24696963152) (lf 24696963152))) (node (node (lf 7527046280383705464964) (lf 1008926172627337306) (lf 855785095410728998) (lf 7527046280383705464964)) (node (lf 1450033) (lf 8043699250522946633782) (lf 1450033) (lf 1450033)) (node (lf 101553310987325458780586000) (lf 138004279771158) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3195139) (lf 104465953177608) (lf 3195139) (lf 3195139))) (node (node (lf 7822122132367603810436) (lf 9150503878454858579992) (lf 1044957173300052048) (lf 7822122132367603810436)) (node (lf 1116998273120780440) (lf 954868681233039424) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1794139) (lf 134702523793446) (lf 1794139) (lf 1794139)) (node (lf 3391789) (lf 1044925282898968588) (lf 3391789) (lf 3391789))) (node (node (lf 1302559) (lf 8486457122796149047324) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 1035944469642133588) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909316706469) (lf 1130525565012131902) (lf 125909316706469) (lf 125909316706469)) (node (lf 3441003) (lf 8191246162823429537812) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1409392645) (lf 126453166161972) (lf 107764488110112) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 1026926274868150324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 42336231399437) (lf 1130512367516958732) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 909811792090447880) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 868359) (lf 1071984265803972646) (lf 1695879)) (node (lf 3691421747) (lf 123157516910646) (lf 3691421747) (lf 3691421747)) (node (lf 14295916739) (lf 138004279803930) (lf 14295916739) (lf 14295916739)) (node (lf 3211529) (lf 936857579513495560) (lf 3211529) (lf 3211529))) (node (node (lf 6715326495144419672198) (lf 7527046286976412385308) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638576148527) (lf 112163608428616) (lf 34638576148527) (lf 34638576148527)) (node (lf 745501) (lf 1130500274902138922) (lf 745501) (lf 745501)) (node (lf 3350935) (lf 675621310113693716) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 918828887084269612) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 1035951066711900256) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726957799) (lf 138004280164422) (lf 135805726957799) (lf 135805726957799)) (node (lf 3506553) (lf 828753600967917590) (lf 3506553) (lf 3506553)))) (node (node (node (lf 581639) (lf 109960223064122) (lf 828753601907441700) (lf 581639)) (node (lf 1351106279510409228) (lf 1026937269984591924) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1062963875027648652) (lf 138001058529300) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 2040055) (lf 765702099425329160) (lf 2040055) (lf 2040055))) (node (node (lf 14027202705) (lf 85772107743256) (lf 1071984266475061296) (lf 14027202705)) (node (lf 65425170161687) (lf 112157300195386) (lf 65425170161687) (lf 65425170161687)) (node (lf 1827027) (lf 134704133701664) (lf 1827027) (lf 1827027)) (node (lf 3178773) (lf 6493920523659648335884) (lf 3178773) (lf 3178773))) (node (node (lf 50031738724379) (lf 7527091322972686172188) (lf 50031738724379) (lf 50031738724379)) (node (lf 175926222913568) (lf 136352864600136) (lf 175926222913568) (lf 175926222913568)) (node (lf 14967070927) (lf 1130511270421233712) (lf 14967070927) (lf 14967070927)) (node (lf 3457353) (lf 792714901499150356) (lf 3457353) (lf 3457353))) (node (node (lf 11208532131) (lf 11543199788) (lf 11208532131) (lf 11208532131)) (node (lf 15503794375) (lf 134700240912392) (lf 15503794375) (lf 15503794375)) (node (lf 9076843046387410583718) (lf 666609712007053320) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 83572212269080) (lf 127555698081814) (lf 83572212269080) (lf 83572212269080))))) (node (node (node (node (lf 155659) (lf 954848892238331932) (lf 828753601236353050) (lf 155659)) (node (lf 94569074278532) (lf 8265123224305089069100) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107132035269) (lf 138001997414408) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960551) (lf 792714901499052040) (lf 7449960551) (lf 7449960551))) (node (node (lf 80999653353768227677749252) (lf 954875280248963148) (lf 7674737337554715590692) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 1026920777309962294) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714439) (lf 138001058545686) (lf 16040714439) (lf 16040714439)) (node (lf 2105589) (lf 882798990016725000) (lf 2105589) (lf 2105589))) (node (node (lf 46731190542357) (lf 83569997725720) (lf 7674728344649111994430) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 16643981370) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2040009) (lf 1130512369127571492) (lf 2040009) (lf 2040009)) (node (lf 3293473) (lf 6493947545257412608012) (lf 3293473) (lf 3293473))) (node (node (lf 18143888187405) (lf 8265042150715703230492) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 8265123246295321624660) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 134705074077790) (lf 15369789603) (lf 15369789603)) (node (lf 3440993) (lf 828759098391920660) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1204363) (lf 1026915282100977708) (lf 792724797103849504) (lf 1204363)) (node (lf 126456052375686) (lf 981884780365135924) (lf 126456052375686) (lf 126456052375686)) (node (lf 120410282221763) (lf 1130493675819008012) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 101165136265224) (lf 974899) (lf 974899))) (node (node (lf 647185) (lf 14630838362) (lf 936849888703545382) (lf 647185)) (node (lf 4362477613) (lf 8043735279319965663286) (lf 4362477613) (lf 4362477613)) (node (lf 1008921229322191048) (lf 1130493676758532122) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 3260675) (lf 114361557975048) (lf 3260675) (lf 3260675))) (node (node (lf 954848893111279748) (lf 8265123213309972791320) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1414164371814629402) (lf 119859653066816) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6107586587) (lf 1130511269750145062) (lf 6107586587) (lf 6107586587)) (node (lf 3391797) (lf 828759097855049740) (lf 3391797) (lf 3391797))) (node (node (lf 6375612447) (lf 9150566931048665137180) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115941660810297348) (lf 136353669906516) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130307497435301) (lf 1130512371275055172) (lf 130307497435301) (lf 130307497435301)) (node (lf 3408241) (lf 1044957169273520148) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630683653) (lf 425995) (lf 15570763808) (lf 4630683653)) (node (lf 94569476931722) (lf 981894675969933364) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724082885) (lf 1103512759985618956) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859795) (lf 93461307195400) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 16643981323) (lf 127555698245674) (lf 1140957193)) (node (lf 12282388643) (lf 136351656640566) (lf 12282388643) (lf 12282388643)) (node (lf 1728659) (lf 137999849668640) (lf 1728659) (lf 1728659)) (node (lf 3178765) (lf 999910174259494920) (lf 3178765) (lf 3178765))) (node (node (lf 18143619768329) (lf 94568469331996) (lf 18143619768329) (lf 18143619768329)) (node (lf 11732412989545260630046) (lf 116561655005256) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 696397) (lf 1130512369530224682) (lf 696397) (lf 696397)) (node (lf 3522881) (lf 7231799298206673846292) (lf 3522881) (lf 3522881))) (node (node (lf 53328528777241) (lf 1116987273641361452) (lf 53328528777241) (lf 53328528777241)) (node (lf 8412670172896167502018) (lf 136354475212896) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805324288167) (lf 1130525565817438282) (lf 135805324288167) (lf 135805324288167)) (node (lf 3416479) (lf 8191102048734865047574) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4899020805) (lf 125353654517818) (lf 1044926384021225508) (lf 4899020805)) (node (lf 130304007577771) (lf 14630469684) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 1130512368053829652) (lf 6376005711) (lf 6376005711)) (node (lf 2023607) (lf 882795691481792520) (lf 2023607) (lf 2023607))) (node (node (lf 3422724115) (lf 7822194189957278826520) (lf 127556101013566) (lf 3422724115)) (node (lf 11437512780695877238806) (lf 1026937269984591930) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2023647) (lf 16443572256) (lf 2023647) (lf 2023647)) (node (lf 3211543) (lf 7305577262904345001996) (lf 3211543) (lf 3211543))) (node (node (lf 85232590831888008332066826) (lf 819740901202378780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197744825) (lf 8486457149184428113996) (lf 141300197744825) (lf 141300197744825)) (node (lf 53332689952801) (lf 1130514568956166192) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244363) (lf 891794094777696276) (lf 3244363) (lf 3244363))) (node (node (lf 11476983971) (lf 8265006130714777223212) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 16844587016) (lf 1646665) (lf 1646665)) (node (lf 136904835915977) (lf 738667307118723080) (lf 136904835915977) (lf 136904835915977)) (node (lf 954846693215076376) (lf 8191237156723686408214) (lf 954846693215076376) (lf 954846693215076376))))) (node (node (node (node (lf 548883) (lf 1026906486276390940) (lf 7305703371390492999706) (lf 548883)) (node (lf 125355869642884) (lf 8412724198492798189612) (lf 125355869642884) (lf 125355869642884)) (node (lf 1663051) (lf 138002668584968) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 891794094777597960) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112710479126669) (lf 981901276328181844) (lf 1044949473765752868) (lf 112710479126669)) (node (lf 4228259887) (lf 7822284278442500816950) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412361) (lf 1130511268676403222) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007229) (lf 101166881308680) (lf 2007229) (lf 2007229))) (node (node (lf 86321931657363) (lf 8412580072309605793816) (lf 1044949475510583358) (lf 86321931657363)) (node (lf 106115288719513) (lf 8265060184905422045248) (lf 106115288719513) (lf 106115288719513)) (node (lf 16711950549) (lf 1103503965503078436) (lf 16711950549) (lf 16711950549)) (node (lf 3260711) (lf 7674539165976971395084) (lf 3260711) (lf 3260711))) (node (node (lf 103914386186389) (lf 8265060165114212745244) (lf 103914386186389) (lf 103914386186389)) (node (lf 13624729795) (lf 8412724220483030745172) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 138004682702958) (lf 1876069) (lf 1876069)) (node (lf 3391845) (lf 891813891221798932) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597587) (lf 9060171828) (lf 936839987327189024) (lf 1597587)) (node (lf 3288637449) (lf 116553870164020) (lf 3288637449) (lf 3288637449)) (node (lf 927853687049044106) (lf 1103478675124649996) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023669) (lf 936831191234035720) (lf 2023669) (lf 2023669))) (node (node (lf 81605370723245044590002182) (lf 1117015861950873696) (lf 7305793449980110340134) (lf 81605370723245044590002182)) (node (lf 532529) (lf 116560447045686) (lf 532529) (lf 532529)) (node (lf 1008921229322158224) (lf 138001058578458) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 3326211) (lf 882809985133166600) (lf 3326211) (lf 3326211))) (node (node (lf 10256632912558071889926) (lf 123155503644696) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12684992669) (lf 1026926275271098432) (lf 12684992669) (lf 12684992669)) (node (lf 120410684874907) (lf 1130514568285077542) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522869) (lf 891813890684928012) (lf 3522869) (lf 3522869))) (node (node (lf 4228112407) (lf 9150593952646429409308) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 125358956118106) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074083391570215076) (lf 134705745264708) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359091) (lf 101165136347158) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221601413) (lf 981884783653765174) (lf 936856480001851424) (lf 13221601413)) (node (lf 1417261) (lf 954875276826345524) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 1130488178797658132) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 107756703186952) (lf 2040053) (lf 2040053))) (node (node (lf 2214731785) (lf 6715317487938654404632) (lf 936849889374634032) (lf 2214731785)) (node (lf 169328347856916) (lf 105560230330426) (lf 169328347856916) (lf 169328347856916)) (node (lf 5704933445) (lf 16845832224) (lf 5704933445) (lf 5704933445)) (node (lf 3293453) (lf 127558247759880) (lf 3293453) (lf 3293453))) (node (node (lf 10268893333) (lf 918820090991247388) (lf 10268893333) (lf 10268893333)) (node (lf 12886466718) (lf 1008916274808094792) (lf 12886466718) (lf 12886466718)) (node (lf 53332690034767) (lf 134705745051690) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227973) (lf 6125012668180596998164) (lf 3227973) (lf 3227973))) (node (node (lf 87045020344130017658339344) (lf 7822239236948668891180) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412670172895966150788) (lf 136354743648356) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008828350631) (lf 134705745363024) (lf 127008828350631) (lf 127008828350631)) (node (lf 116557292929035) (lf 7305703369191469744150) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 79791760533807327459983364) (lf 1138746) (lf 828759099465662500) (lf 79791760533807327459983364)) (node (lf 103915460059277) (lf 15033172020) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731147) (lf 134705744871444) (lf 7449731147) (lf 7449731147)) (node (lf 25233924214) (lf 765703198936973320) (lf 25233924214) (lf 25233924214))) (node (node (lf 10134659219) (lf 918817891967991832) (lf 127556503666756) (lf 10134659219)) (node (lf 105015777091751) (lf 1008926169741606970) (lf 105015777091751) (lf 105015777091751)) (node (lf 2023575) (lf 1103473179177041956) (lf 2023575) (lf 2023575)) (node (lf 3326231) (lf 1044916486805815308) (lf 3326231) (lf 3326231))) (node (node (lf 120407194837147) (lf 1008892084880883740) (lf 120407194837147) (lf 120407194837147)) (node (lf 869299194305118384) (lf 8265123241897275113548) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 17248821471) (lf 134705745100848) (lf 17248821471) (lf 17248821471)) (node (lf 3211601) (lf 6125057704176870785044) (lf 3211601) (lf 3211601))) (node (node (lf 15235113123) (lf 105564659515436) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 137999849668616) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117020816129425608) (lf 101164465094664) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 1035911486239457304) (lf 1044943975268007958) (lf 1035911486239457304) (lf 1035911486239457304))))) (node (node (node (node (lf 1138821) (lf 94567060111404) (lf 8191210137324945391642) (lf 1138821)) (node (lf 3691372583) (lf 9150611975841031946284) (lf 3691372583) (lf 3691372583)) (node (lf 58829979623499) (lf 16846225416) (lf 58829979623499) (lf 58829979623499)) (node (lf 1958094) (lf 127553281097736) (lf 1958094) (lf 1958094))) (node (node (lf 112711552835717) (lf 1117009264881107028) (lf 828759099599880230) (lf 112711552835717)) (node (lf 7449468971) (lf 7822320307239519846454) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 1103496267982045206) (lf 6510223437) (lf 6510223437)) (node (lf 17249018049) (lf 909823886718533640) (lf 17249018049) (lf 17249018049))) (node (node (lf 117108525703317) (lf 7527172385566955733016) (lf 8191291225207982391364) (lf 117108525703317)) (node (lf 105565532897432) (lf 8043735284817523802176) (lf 105565532897432) (lf 105565532897432)) (node (lf 16711950537) (lf 1130534359360454692) (lf 16711950537) (lf 16711950537)) (node (lf 3195179) (lf 891789696731185164) (lf 3195179) (lf 3195179))) (node (node (lf 103364630364308) (lf 112160655638556) (lf 103364630364308) (lf 103364630364308)) (node (lf 8338874188302428700867) (lf 123159530176596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108474425541) (lf 1130512370872401982) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359079) (lf 7305793440084505690132) (lf 3359079) (lf 3359079)))) (node (node (node (lf 872488965) (lf 116557292929076) (lf 882802288551657504) (lf 872488965)) (node (lf 1400875) (lf 900825483422728244) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1103486371706159116) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 747682203089190920) (lf 2007219) (lf 2007219))) (node (node (lf 1695889) (lf 1117019160485757030) (lf 1044943976341749798) (lf 1695889)) (node (lf 11879678096) (lf 119858981978166) (lf 11879678096) (lf 11879678096)) (node (lf 5704933395) (lf 1130512368456482842) (lf 5704933395) (lf 5704933395)) (node (lf 3514795) (lf 909834881834975240) (lf 3514795) (lf 3514795))) (node (node (lf 12282175639) (lf 10201415704) (lf 12282175639) (lf 12282175639)) (node (lf 35738356244527) (lf 136352327729216) (lf 35738356244527) (lf 35738356244527)) (node (lf 1126020317460381850) (lf 1130525563401519142) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3391803) (lf 7674737324360576057356) (lf 3391803) (lf 3391803))) (node (node (lf 12819095707) (lf 126454307012636) (lf 12819095707) (lf 12819095707)) (node (lf 112713432342661) (lf 136354072559706) (lf 112713432342661) (lf 112713432342661)) (node (lf 13208400242012121219110) (lf 1103496271203270726) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408249) (lf 6125057705276382412822) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1105927) (lf 1035927979182309430) (lf 127556636950560) (lf 1105927)) (node (lf 26941055082509) (lf 1117004865827602484) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886822541) (lf 1130494775867523092) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 122052099178504) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436088337) (lf 8264843990133075312664) (lf 8191237171017337569328) (lf 5436088337)) (node (lf 34638307680295) (lf 954875276826345530) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916693) (lf 138001863180320) (lf 14295916693) (lf 14295916693)) (node (lf 3244303) (lf 666609712812425228) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 1026906483658752028) (lf 1269787) (lf 1269787)) (node (lf 35738356162593) (lf 125357748158536) (lf 35738356162593) (lf 35738356162593)) (node (lf 1576312102422429726) (lf 138001058758704) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3227975) (lf 7674539170375017906196) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 954857684640153644) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 134699569741832) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805189808295) (lf 138004280361054) (lf 135805189808295) (lf 135805189808295)) (node (lf 702645113813434392) (lf 882806692101259286) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 352267) (lf 1116998269764829248) (lf 7674638258362913259556) (lf 352267)) (node (lf 103915728511117) (lf 15435874356) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027448523) (lf 134700240994326) (lf 14027448523) (lf 14027448523)) (node (lf 17249018089) (lf 882796790993436680) (lf 17249018089) (lf 17249018089))) (node (node (lf 10403111059) (lf 10200973336) (lf 999907981276201030) (lf 10403111059)) (node (lf 135802102669463) (lf 1026943867054456890) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568218308758) (lf 1130500274499485732) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3195163) (lf 6124994649384040972300) (lf 3195163) (lf 3195163))) (node (node (lf 981871590655615114) (lf 7822284264148849655836) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1153027620096901296) (lf 1008918473831350348) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1859683) (lf 134702926594110) (lf 1859683) (lf 1859683)) (node (lf 3391829) (lf 8191093040436098662420) (lf 3391829) (lf 3391829))) (node (node (lf 55528894275619) (lf 8265060173910305767468) (lf 55528894275619) (lf 55528894275619)) (node (lf 1477224663142137864) (lf 138000520839176) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 61030076604459) (lf 936825693675814920) (lf 61030076604459) (lf 61030076604459)) (node (lf 85770967089180) (lf 765696601867157530) (lf 85770967089180) (lf 85770967089180)))))) (node (node (node (node (node (lf 286725) (lf 918820094950866972) (lf 6272631660065350516762) (lf 286725)) (node (lf 55528894341157) (lf 8412670155297269645356) (lf 55528894341157) (lf 55528894341157)) (node (lf 128107132035271) (lf 134703328296968) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676909) (lf 81366008102920) (lf 15906676909) (lf 15906676909))) (node (node (lf 1663115) (lf 1035937874518523976) (lf 127555698196516) (lf 1663115)) (node (lf 8707709976289488486564) (lf 954863182198292534) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972619) (lf 1103478675795738646) (lf 14966972619) (lf 14966972619)) (node (lf 2105595) (lf 127554489204744) (lf 2105595) (lf 2105595))) (node (node (lf 7748434236364146507923) (lf 981868287690752024) (lf 127558248497246) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 126450951569466) (lf 135802505322647) (lf 135802505322647)) (node (lf 1843401) (lf 1103489671851704356) (lf 1843401) (lf 1843401)) (node (lf 3211553) (lf 6051225687487578062860) (lf 3211553) (lf 3211553))) (node (node (lf 18143888236557) (lf 864776897476165660) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 126457528238156) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 138002266783818) (lf 7181492323) (lf 7181492323)) (node (lf 3277151) (lf 7674593213570546450452) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1204359) (lf 981879286095626284) (lf 891802890870751264) (lf 1204359)) (node (lf 100066766635142) (lf 864791188308672564) (lf 100066766635142) (lf 100066766635142)) (node (lf 99740291233317385855918090) (lf 1130485979237498892) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 24696963120) (lf 747680004065902600) (lf 24696963120) (lf 24696963120))) (node (node (lf 7527046286980976582794) (lf 1035947770391609434) (lf 882806693175001126) (lf 7527046286980976582794)) (node (lf 4362477615) (lf 8265060179407863906358) (lf 4362477615) (lf 4362477615)) (node (lf 114912858317001) (lf 1103512760656707606) (lf 114912858317001) (lf 114912858317001)) (node (lf 3219847) (lf 107764488110088) (lf 3219847) (lf 3219847))) (node (node (lf 954848893111279762) (lf 112160387203096) (lf 1071984268622544976) (lf 954848893111279762)) (node (lf 136352328261784) (lf 9150539929242110165056) (lf 136352328261784) (lf 136352328261784)) (node (lf 6376087627) (lf 138001058676774) (lf 6376087627) (lf 6376087627)) (node (lf 3457325) (lf 828753600296828940) (lf 3457325) (lf 3457325))) (node (node (lf 2214846491) (lf 954848890023739420) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 126458065109076) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 134705745215550) (lf 130307766132933) (lf 130307766132933)) (node (lf 3457387) (lf 1044943975133790228) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483134469) (lf 9329000500) (lf 108863999754272) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 1035933474257109044) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436448837) (lf 1130514566540247052) (lf 5436448837) (lf 5436448837)) (node (lf 2056419) (lf 936833390257324040) (lf 2056419) (lf 2056419))) (node (node (lf 1695903) (lf 1106026) (lf 1044931881982099498) (lf 1695903)) (node (lf 3959857203) (lf 125356540198966) (lf 3959857203) (lf 3959857203)) (node (lf 14295916691) (lf 1130534358689366042) (lf 14295916691) (lf 14295916691)) (node (lf 3227913) (lf 999907975236206600) (lf 3227913) (lf 3227913))) (node (node (lf 1253401) (lf 7822194192156302082076) (lf 1253401) (lf 1253401)) (node (lf 96111964126363120197550110) (lf 8265096218100487585864) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 794709) (lf 138001058709546) (lf 794709) (lf 794709)) (node (lf 3375425) (lf 6124994653782087483412) (lf 3375425) (lf 3375425))) (node (node (lf 999903581552459926) (lf 954857684640104492) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747289221) (lf 126458870415456) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407277777095) (lf 1103512763877933126) (lf 131407277777095) (lf 131407277777095)) (node (lf 3539321) (lf 7231871356900223533078) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1237127) (lf 116557292929082) (lf 7010510435711887654948) (lf 1237127)) (node (lf 97318390292645) (lf 1117009263874179124) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 1130507970007253012) (lf 1695823) (lf 1695823)) (node (lf 16712130743) (lf 792723697592205320) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 774702702281457688) (lf 882809992917844030) (lf 1204243)) (node (lf 65424633159703) (lf 1117004865827602490) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728711) (lf 138002668584992) (lf 1728711) (lf 1728711)) (node (lf 3195157) (lf 828743704692031500) (lf 3195157) (lf 3195157))) (node (node (lf 50031738740763) (lf 7822239228152575868956) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691421881) (lf 8043735291414593568844) (lf 106115691421881) (lf 106115691421881)) (node (lf 14967070879) (lf 1103490772168654896) (lf 14967070879) (lf 14967070879)) (node (lf 3490121) (lf 101165002129428) (lf 3490121) (lf 3490121))) (node (node (lf 11476967587) (lf 7527136367765052981292) (lf 11476967587) (lf 11476967587)) (node (lf 15503777987) (lf 137998775795720) (lf 15503777987) (lf 15503777987)) (node (lf 9076870068535266164902) (lf 675616911396012040) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 83571943882776) (lf 1071957876451164182) (lf 83571943882776) (lf 83571943882776))))) (node (node (node (node (lf 286731) (lf 981870490002604060) (lf 7305658335394219212826) (lf 286731)) (node (lf 125355869642914) (lf 8486484153190006341676) (lf 125355869642914) (lf 125355869642914)) (node (lf 15638012101) (lf 134703730999304) (lf 15638012101) (lf 15638012101)) (node (lf 7449960527) (lf 101165002031112) (lf 7449960527) (lf 7449960527))) (node (node (lf 81000833945388945089052676) (lf 981896878281670732) (lf 1044943976207532068) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 100062672142390) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845519) (lf 1103486372377247766) (lf 16040845519) (lf 16040845519)) (node (lf 2105581) (lf 891806189405683720) (lf 2105581) (lf 2105581))) (node (node (lf 46732801155093) (lf 10201022488) (lf 8191237178713918963774) (lf 46732801155093)) (node (lf 9076626847213796245654) (lf 900825485704495168) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1646745) (lf 1130514568150859812) (lf 1646745) (lf 1646745)) (node (lf 3326241) (lf 828747003226963980) (lf 3326241) (lf 3326241))) (node (node (lf 2214830101) (lf 109961632350236) (lf 2214830101) (lf 2214830101)) (node (lf 13624713411) (lf 8412697198885266473044) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 138003608961118) (lf 15504007363) (lf 15504007363)) (node (lf 3490145) (lf 7305703368091958116372) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335435) (lf 1026915279751708683) (lf 101166210138144) (lf 1335435)) (node (lf 3288653861) (lf 1008906378532012084) (lf 3288653861) (lf 3288653861)) (node (lf 120410416439491) (lf 1103473177566429196) (lf 120410416439491) (lf 120410416439491)) (node (lf 811059) (lf 882787994900283400) (lf 811059) (lf 811059))) (node (node (lf 385055) (lf 14630871130) (lf 999900283486847014) (lf 385055)) (node (lf 401453) (lf 8265096208204882935862) (lf 401453) (lf 401453)) (node (lf 8265082710607389065360) (lf 1130494776270176282) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3285391) (lf 122058139484168) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 119856968712216) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 8412724209487914467392) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6107521051) (lf 1103490771497566246) (lf 6107521051) (lf 6107521051)) (node (lf 3424565) (lf 7231916387398939181068) (lf 3424565) (lf 3424565))) (node (node (lf 2080595991) (lf 119857237147676) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853827) (lf 8412724223781565628506) (lf 117111478853827) (lf 117111478853827)) (node (lf 9003074085041039229124) (lf 1103496271069052996) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3441009) (lf 693636808134836246) (lf 3441009) (lf 3441009)))) (node (node (node (lf 4630814725) (lf 100064886734902) (lf 130854232637472) (lf 4630814725)) (node (lf 11544125578) (lf 1008916274136809524) (lf 11544125578) (lf 11544125578)) (node (lf 130306155323595) (lf 1130534357749841932) (lf 130306155323595) (lf 130306155323595)) (node (lf 1859763) (lf 96760244731912) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 16644137080) (lf 7674737340853250474026) (lf 2214731789)) (node (lf 12282388627) (lf 954868679756480570) (lf 12282388627) (lf 12282388627)) (node (lf 14698569923) (lf 138000118136864) (lf 14698569923) (lf 14698569923)) (node (lf 3195149) (lf 999913472794427400) (lf 3195149) (lf 3195149))) (node (node (lf 18143619751945) (lf 819740897712701468) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691372703) (lf 981894677043822664) (lf 106115691372703) (lf 106115691372703)) (node (lf 696349) (lf 1130514568553513002) (lf 696349) (lf 696349)) (node (lf 3547567) (lf 7305586274501646270484) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293661) (lf 11543150636) (lf 53330676293661) (lf 53330676293661)) (node (lf 7822338331541218279556) (lf 1035953265735155812) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608413863) (lf 138004280197194) (lf 128108608413863) (lf 128108608413863)) (node (lf 3383707) (lf 7305676347593705472022) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1677860873) (lf 9329000506) (lf 7010528450110397169700) (lf 1677860873)) (node (lf 103915460059301) (lf 1026943867054456884) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449747535) (lf 1130514567077117972) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 909817289648668680) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 8412490000317058220056) (lf 891820490707484740) (lf 5570207763)) (node (lf 105015777091763) (lf 116555346772026) (lf 105015777091763) (lf 105015777091763)) (node (lf 1826967) (lf 16846225440) (lf 1826967) (lf 1826967)) (node (lf 3227927) (lf 7453151215494289850380) (lf 3227927) (lf 3227927))) (node (node (lf 85232590957989897477251082) (lf 100066027552796) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 141300197744817) (lf 954875278302806092) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510223393) (lf 1103496269726875696) (lf 6510223393) (lf 6510223393)) (node (lf 3260747) (lf 909808493555613716) (lf 3260747) (lf 3260747))) (node (node (lf 12013854883) (lf 8412580083304722071596) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 134701180551176) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020816129425608) (lf 747674506507681800) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 981868290710913048) (lf 1044942875756363798) (lf 981868290710913048) (lf 981868290710913048))))) (node (node (node (node (lf 548899) (lf 1035913685262712860) (lf 891813891624452122) (lf 548899)) (node (lf 1368103) (lf 1008900881645305900) (lf 1368103) (lf 1368103)) (node (lf 50033081294923) (lf 134705073340424) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040902862) (lf 909808493555515400) (lf 16040902862) (lf 16040902862))) (node (node (lf 112711552868493) (lf 1008922874092453972) (lf 1044957170347261988) (lf 112711552868493)) (node (lf 7449485359) (lf 8265006136212335362102) (lf 7449485359) (lf 7449485359)) (node (lf 5436465225) (lf 1103490770423824406) (lf 5436465225) (lf 5436465225)) (node (lf 1941693) (lf 855780690384781320) (lf 1941693) (lf 1941693))) (node (node (lf 117108257235091) (lf 864774698452910104) (lf 7674737355146901635140) (lf 117108257235091)) (node (lf 136902151184567) (lf 918839884214009920) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101239449) (lf 1130525563267301412) (lf 15101239449) (lf 15101239449)) (node (lf 3309863) (lf 765688905285763084) (lf 3309863) (lf 3309863))) (node (node (lf 103914386186381) (lf 8412634117704157593628) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161600707) (lf 8486511196778003169364) (lf 14161600707) (lf 14161600707)) (node (lf 195719848542276) (lf 1103489673596534846) (lf 195719848542276) (lf 195719848542276)) (node (lf 3424613) (lf 909828289731313684) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1597603) (lf 9328607284) (lf 127554489204768) (lf 1597603)) (node (lf 162730942447652) (lf 123151745237044) (lf 162730942447652) (lf 162730942447652)) (node (lf 981897982156300426) (lf 1130500272888872972) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056437) (lf 999881586956746760) (lf 2056437) (lf 2056437))) (node (node (lf 1187979) (lf 1117015862219309152) (lf 7674728331454972461094) (lf 1187979)) (node (lf 106114751766673) (lf 8265123229802647207990) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229187940496) (lf 1130507970409906202) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3350935) (lf 891817184522125320) (lf 3350935) (lf 3350935))) (node (node (lf 10256632915856673923078) (lf 125354526933016) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 105565801250972) (lf 125357211287616) (lf 105565801250972) (lf 105565801250972)) (node (lf 1126021967331868874) (lf 1103496269055787046) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3359031) (lf 999900281742016524) (lf 3359031) (lf 3359031))) (node (node (lf 6375596055) (lf 123155772080156) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 1035947768177016922) (lf 125908377182403) (lf 125908377182403)) (node (lf 9003074085041038983332) (lf 1103512763743715396) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391859) (lf 882787994900365334) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074183301) (lf 1008906378532012039) (lf 999906875724562464) (lf 11074183301)) (node (lf 26941055131685) (lf 981896874993221684) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323589) (lf 137998641659924) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007269) (lf 108856349032456) (lf 2007269) (lf 2007269))) (node (node (lf 3288473609) (lf 7084252369413516525592) (lf 127555698294832) (lf 3288473609)) (node (lf 1387137825643986964) (lf 12885426234) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 5704818709) (lf 134702925594656) (lf 5704818709) (lf 5704818709)) (node (lf 3326221) (lf 130857453862920) (lf 3326221) (lf 3326221))) (node (node (lf 12416393367) (lf 954848888547082268) (lf 12416393367) (lf 12416393367)) (node (lf 105565935550622) (lf 9150593976835685220424) (lf 105565935550622) (lf 105565935550622)) (node (lf 12913153249393756454942) (lf 138004279935018) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3342661) (lf 6272586620770541846548) (lf 3342661) (lf 3342661))) (node (node (lf 87046200935750735069642768) (lf 8264961094718503436332) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670172896167501956) (lf 15435907174) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805726941383) (lf 1103512764549021776) (lf 135805726941383) (lf 135805726941383)) (node (lf 123154362793995) (lf 7674638250666331865110) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 1138699) (lf 900825487650652224) (lf 7010555471708161441828) (lf 1138699)) (node (lf 103915728511141) (lf 1117018059967332404) (lf 103915728511141) (lf 103915728511141)) (node (lf 6375989319) (lf 138004279754772) (lf 6375989319) (lf 6375989319)) (node (lf 3080313) (lf 792724797103849480) (lf 3080313) (lf 3080313))) (node (node (lf 10403094675) (lf 954846689523826712) (lf 1071964475802632260) (lf 10403094675)) (node (lf 105015777091735) (lf 1035947767908483130) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967005383) (lf 1130494776941264932) (lf 14967005383) (lf 14967005383)) (node (lf 3424537) (lf 8781316788803793485836) (lf 3424537) (lf 3424537))) (node (node (lf 120407060603027) (lf 85769020981276) (lf 120407060603027) (lf 120407060603027)) (node (lf 1153027620231151800) (lf 119860458373196) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 141302345490641) (lf 138004279984176) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244369) (lf 6493992585651732906004) (lf 3244369) (lf 3244369))) (node (node (lf 8338730055520019054755) (lf 109962706092076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477224663142154308) (lf 134701583253512) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 136355080093896) (lf 882782497342062600) (lf 136355080093896) (lf 136355080093896)) (node (lf 1116976279532273688) (lf 1044949472826228758) (lf 1116976279532273688) (lf 1116976279532273688))))) (node (node (node (node (lf 1204357) (lf 819749693805658119) (lf 7305793443383040573466) (lf 1204357)) (node (lf 6912663591) (lf 125355869110316) (lf 6912663591) (lf 6912663591)) (node (lf 58829979639883) (lf 134706147213320) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040902862) (lf 1071938082556772360) (lf 16040902862) (lf 16040902862))) (node (node (lf 112711552966797) (lf 1117009265149542484) (lf 7305703377987562766374) (lf 112711552966797)) (node (lf 4228243495) (lf 8265042165009354391606) (lf 4228243495) (lf 4228243495)) (node (lf 6510223433) (lf 1130517865746268182) (lf 6510223433) (lf 6510223433)) (node (lf 17248821441) (lf 936845484885409800) (lf 17248821441) (lf 17248821441))) (node (node (lf 117108257235077) (lf 8265042148516679974936) (lf 1044949475913236548) (lf 117108257235077)) (node (lf 136352328261814) (lf 8265096213702441074752) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101141145) (lf 1130496976098770982) (lf 15101141145) (lf 15101141145)) (node (lf 3244331) (lf 909804095509102604) (lf 3244331) (lf 3244331))) (node (node (lf 103364630364300) (lf 8043735265026314502172) (lf 103364630364300) (lf 103364630364300)) (node (lf 1613893) (lf 1026937270387376212) (lf 1613893) (lf 1613893)) (node (lf 128108474425509) (lf 1130514569895690302) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457383) (lf 7674728321559367811092) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1409359877) (lf 116557561364532) (lf 891809487940616224) (lf 1409359877)) (node (lf 58827026571307) (lf 918839882200645684) (lf 58827026571307) (lf 58827026571307)) (node (lf 44535388921925) (lf 1130507969470382092) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056439) (lf 101165404733448) (lf 2056439) (lf 2056439))) (node (node (lf 1302667) (lf 1117019160754192486) (lf 8191291208715307974694) (lf 1302667)) (node (lf 105564995944592) (lf 8412724203990356328502) (lf 105564995944592) (lf 105564995944592)) (node (lf 12470404363979179180050) (lf 1130514567479771162) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 3547567) (lf 999906875724562440) (lf 3547567) (lf 3547567))) (node (node (lf 100615985488019) (lf 136349643374616) (lf 100615985488019) (lf 100615985488019)) (node (lf 35738356244511) (lf 7822338331533634011208) (lf 35738356244511) (lf 35738356244511)) (node (lf 794715) (lf 134705745018918) (lf 794715) (lf 794715)) (node (lf 3244351) (lf 1044943974596919308) (lf 3244351) (lf 3244351))) (node (node (lf 14966579355) (lf 10469851164) (lf 14966579355) (lf 14966579355)) (node (lf 125908377215173) (lf 1026943867457142880) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777123) (lf 1130517868967493702) (lf 131407277777123) (lf 131407277777123)) (node (lf 3424633) (lf 6272631657866327261206) (lf 3424633) (lf 3424633)))) (node (node (node (lf 73735) (lf 100064887128118) (lf 127557308121120) (lf 73735)) (node (lf 1351106279510458404) (lf 13690830900) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1062963875027697860) (lf 1130496974890811412) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8121147447) (lf 15569518600) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436219409) (lf 8412417942723020161048) (lf 7674737344151785357360) (lf 5436219409)) (node (lf 30239992635415) (lf 981896874993221690) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 134703462531104) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260687) (lf 6051198665889813790732) (lf 3260687) (lf 3260687))) (node (node (lf 50029859676187) (lf 85769020932124) (lf 50029859676187) (lf 50029859676187)) (node (lf 175926223028272) (lf 126457259802696) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321435) (lf 1103486374122078256) (lf 15101321435) (lf 15101321435)) (node (lf 3260743) (lf 1044919785877618708) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 1008900880973905964) (lf 2617548835) (lf 2617548835)) (node (lf 12027736542807803314182) (lf 137998104625160) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9076870068535266394310) (lf 1130534363252768862) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 702645106632753163) (lf 891813891356016662) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 614411) (lf 918844284206678088) (lf 1044931881579446308) (lf 614411)) (node (lf 130304007577741) (lf 868404) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 137998775877654) (lf 14027448519) (lf 14027448519)) (node (lf 17249018041) (lf 891803990382395400) (lf 17249018041) (lf 17249018041))) (node (node (lf 12013723795) (lf 7822239225953552613400) (lf 127556637884486) (lf 12013723795)) (node (lf 105015642841255) (lf 123152416636986) (lf 105015642841255) (lf 105015642841255)) (node (lf 1843413) (lf 134702523777060) (lf 1843413) (lf 1843413)) (node (lf 3244315) (lf 6493929530858903093260) (lf 3244315) (lf 3244315))) (node (node (lf 981870491076804746) (lf 8043645193033766928412) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 1597507) (lf 9150593979034708475980) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 138001461477438) (lf 6913040483) (lf 6913040483)) (node (lf 3490133) (lf 1044925283435839508) (lf 3490133) (lf 3490133))) (node (node (lf 3557138469) (lf 9150503889449974857772) (lf 3557138469) (lf 3557138469)) (node (lf 114912455614661) (lf 16443179016) (lf 114912455614661) (lf 114912455614661)) (node (lf 1630363545429098570) (lf 999876089398525960) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 85771235524636) (lf 101165404782618) (lf 85771235524636) (lf 85771235524636)))))) (node (node (node (node (node (lf 548869) (lf 918820095219302428) (lf 6493992588950267789338) (lf 548869)) (node (lf 125905692565667) (lf 954857686116761644) (lf 125905692565667) (lf 125905692565667)) (node (lf 15638012103) (lf 138001863180296) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 738671705165299720) (lf 15906480301) (lf 15906480301))) (node (node (lf 1155085) (lf 1117002667811340360) (lf 7305766427282834440228) (lf 1155085)) (node (lf 8707655931444491223180) (lf 981884780365168694) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714443) (lf 1130500273559961622) (lf 16040714443) (lf 16040714443)) (node (lf 2056429) (lf 792726996127137800) (lf 2056429) (lf 2056429))) (node (node (lf 1220629) (lf 1008889885857628184) (lf 130857454469230) (lf 1220629)) (node (lf 7010591510958326464662) (lf 15435874362) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2040033) (lf 1130511269615927332) (lf 2040033) (lf 2040033)) (node (lf 3244321) (lf 6125012663782550487052) (lf 3244321) (lf 3244321))) (node (node (lf 2214830107) (lf 9150449837458353291292) (lf 2214830107) (lf 2214830107)) (node (lf 5570617411) (lf 13691076684) (lf 5570617411) (lf 5570617411)) (node (lf 15504023779) (lf 134704134553680) (lf 15504023779) (lf 15504023779)) (node (lf 3318163) (lf 8191102047635353419796) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 1008900883591462956) (lf 936838887815544864) (lf 1335431)) (node (lf 126455045701766) (lf 918834384642424884) (lf 126455045701766) (lf 126455045701766)) (node (lf 99740291233317385788735498) (lf 1130488178260787212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 24696717360) (lf 765694402843820040) (lf 24696717360) (lf 24696717360))) (node (node (lf 7527046286980775231620) (lf 119856096428122) (lf 891813892429758502) (lf 7527046286980775231620)) (node (lf 401455) (lf 918834386655871030) (lf 401455) (lf 401455)) (node (lf 123709085556937) (lf 1130534358420930582) (lf 123709085556937) (lf 123709085556937)) (node (lf 3227907) (lf 108863999754248) (lf 3227907) (lf 3227907))) (node (node (lf 954846693886673028) (lf 8412670144302153367576) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576050203) (lf 116561118134336) (lf 34638576050203) (lf 34638576050203)) (node (lf 6376087579) (lf 1130507971215212582) (lf 6376087579) (lf 6376087579)) (node (lf 3522861) (lf 7305658327697637818380) (lf 3522861) (lf 3522861))) (node (node (lf 2214846487) (lf 116558702215196) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 1117009263874359380) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130307766132901) (lf 138004280098878) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211631) (lf 7674755343157132083220) (lf 3211631) (lf 3211631)))) (node (node (node (lf 4630618117) (lf 136348770959412) (lf 114361557975072) (lf 4630618117)) (node (lf 90068884532267570048622602) (lf 12885426228) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388872717) (lf 1130517865075179532) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 90162369658888) (lf 2056403) (lf 2056403))) (node (node (lf 927828394321723526) (lf 868363) (lf 891813892698193962) (lf 927828394321723526)) (node (lf 3557187619) (lf 126456051843126) (lf 3557187619) (lf 3557187619)) (node (lf 1794259) (lf 137999715434528) (lf 1794259) (lf 1794259)) (node (lf 3260681) (lf 127556636950536) (lf 3260681) (lf 3260681))) (node (node (lf 18143619768341) (lf 8043555121041219354652) (lf 18143619768341) (lf 18143619768341)) (node (lf 11732417495893935505438) (lf 954873079279550536) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 794701) (lf 1130507971483648042) (lf 794701) (lf 794701)) (node (lf 3408193) (lf 6493929535256949604372) (lf 3408193) (lf 3408193))) (node (node (lf 53328528793625) (lf 1008900880973856812) (lf 53328528793625) (lf 53328528793625)) (node (lf 125907840311429) (lf 1117015860944126048) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 1130534361642156102) (lf 131407277777063) (lf 131407277777063)) (node (lf 3187075) (lf 7305658333195195957270) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1368199) (lf 116557561364538) (lf 7305658340891777351716) (lf 1368199)) (node (lf 103915728511147) (lf 14227767348) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436465227) (lf 1130511268542185492) (lf 5436465227) (lf 5436465227)) (node (lf 2023655) (lf 101166075904008) (lf 2023655) (lf 2023655))) (node (node (lf 1543675923) (lf 774702702684110872) (lf 891817192172601406) (lf 1543675923)) (node (lf 11437512784544503578662) (lf 13690830906) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728663) (lf 134705073340448) (lf 1728663) (lf 1728663)) (node (lf 3227925) (lf 7010429357724455305228) (lf 3227925) (lf 3227925))) (node (node (lf 50031738707987) (lf 8043600157037493141532) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691421873) (lf 8265096220299510841420) (lf 106115691421873) (lf 106115691421873)) (node (lf 1008928926708908190) (lf 1130512369932877872) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3162443) (lf 855765297221861396) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 7822284272944942678060) (lf 12013838499) (lf 12013838499)) (node (lf 15503843527) (lf 137999044263944) (lf 15503843527) (lf 15503843527)) (node (lf 9076870067985174806694) (lf 693631310173929480) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 900803497418096664) (lf 7305793441184017317910) (lf 900803497418096664) (lf 900803497418096664))))) (node (node (node (node (lf 548875) (lf 1008892087498440732) (lf 6494019610548032061466) (lf 548875)) (node (lf 1026915284114751620) (lf 981879283881033772) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638077641) (lf 138002265882632) (lf 15638077641) (lf 15638077641)) (node (lf 7449960495) (lf 855765297221763080) (lf 7449960495) (lf 7449960495))) (node (node (lf 81000834017446539126980612) (lf 1008918476045942860) (lf 1044946175230820388) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 1116992771199549494) (lf 3288719403) (lf 3288719403)) (node (lf 8781650092566125297862) (lf 1130507970141470742) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2105533) (lf 909820588183601160) (lf 2105533) (lf 2105533))) (node (node (lf 46732801187861) (lf 7527136356769936703512) (lf 7674737351848366751806) (lf 46732801187861)) (node (lf 9076653869361651826838) (lf 7822338327135587500096) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2039961) (lf 1103496268921569316) (lf 2039961) (lf 2039961)) (node (lf 3162407) (lf 7010456379322219577356) (lf 3162407) (lf 3162407))) (node (node (lf 1946329101) (lf 7822338307344378200092) (lf 1946329101) (lf 1946329101)) (node (lf 14161584323) (lf 9150566961834990714964) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 16443572408) (lf 15504007331) (lf 15504007331)) (node (lf 3514795) (lf 7674638249566820237332) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597579) (lf 1116987274916986924) (lf 882796790993436704) (lf 1597579)) (node (lf 2617548809) (lf 1026920777309929524) (lf 2617548809) (lf 2617548809)) (node (lf 981897982156300482) (lf 1130494775330652172) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 679987) (lf 891795194289242120) (lf 679987) (lf 679987))) (node (node (lf 647199) (lf 1035951068658057312) (lf 127555698212902) (lf 647199)) (node (lf 4362477613) (lf 8412670160794827784246) (lf 4362477613) (lf 4362477613)) (node (lf 941365585509941392) (lf 1130496975293464602) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3293443) (lf 15570763784) (lf 3293443) (lf 3293443))) (node (node (lf 84022336846697872777953286) (lf 8412724187497681911832) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559213) (lf 9150593972437638709312) (lf 12953559213) (lf 12953559213)) (node (lf 52232909840411) (lf 1130512369261789222) (lf 52232909840411) (lf 52232909840411)) (node (lf 3473717) (lf 7305703363693911605260) (lf 3473717) (lf 3473717))) (node (node (lf 4228112411) (lf 8412724189696705167388) (lf 4228112411) (lf 4228112411)) (node (lf 125907571876035) (lf 9150593986731289870426) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041039229092) (lf 1130517868833275972) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3457393) (lf 747680004065984534) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000375941) (lf 900819990092513334) (lf 891817184522125344) (lf 10000375941)) (node (lf 94569476931722) (lf 1117002666804314164) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724082829) (lf 1103464382010146836) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 12348293128) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 6346382606463792283672) (lf 882806693846089776) (lf 3288473613)) (node (lf 100067571941522) (lf 981890277923356730) (lf 100067571941522) (lf 100067571941522)) (node (lf 14698569875) (lf 138000520839200) (lf 14698569875) (lf 14698569875)) (node (lf 3244301) (lf 127557308121096) (lf 3244301) (lf 3244301))) (node (node (lf 1261025489527668744) (lf 864776894657495068) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 105565935550622) (lf 9150566955237920948296) (lf 105565935550622) (lf 105565935550622)) (node (lf 630813) (lf 1130517867088445482) (lf 630813) (lf 630813)) (node (lf 3178821) (lf 7674521155976508391444) (lf 3178821) (lf 3178821))) (node (node (lf 53328528744465) (lf 7084369473998944649260) (lf 53328528744465) (lf 53328528744465)) (node (lf 8412634141899923931268) (lf 126459138850916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526599) (lf 1130534361910591562) (lf 131407143526599) (lf 131407143526599)) (node (lf 83571943604235) (lf 828759098526138390) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 4899086345) (lf 136348770959418) (lf 7674611236765148987428) (lf 4899086345)) (node (lf 95119232770189) (lf 1035951066443415604) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 1130517865612050452) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 936838887815544840) (lf 25233924214) (lf 25233924214))) (node (node (lf 1812127763) (lf 94568200896536) (lf 936856486981271620) (lf 1812127763)) (node (lf 101717107957927) (lf 1117009263874179130) (lf 101717107957927) (lf 101717107957927)) (node (lf 2023623) (lf 134706147213344) (lf 2023623) (lf 2023623)) (node (lf 3277079) (lf 7674512144379207122956) (lf 3277079) (lf 3277079))) (node (node (lf 85232590957989897410068490) (lf 900805692213379100) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115557171377) (lf 9150539935839179931724) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457250336) (lf 1130517867491098672) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3342667) (lf 936830091722489876) (lf 3342667) (lf 3342667))) (node (node (lf 15235080355) (lf 864785693569187884) (lf 15235080355) (lf 15235080355)) (node (lf 40136939708425) (lf 137999715434504) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355080093924) (lf 765688905285599240) (lf 136355080093924) (lf 136355080093924)) (node (lf 1008889888475185176) (lf 7674737329858134196246) (lf 1008889888475185176) (lf 1008889888475185176))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235967004) (lf 999900282681540634) (lf 77978150488493595035746308)) (node (lf 3154436131) (lf 9150593961442522431532) (lf 3154436131) (lf 3154436131)) (node (lf 50032947060803) (lf 138003608223752) (lf 50032947060803) (lf 50032947060803)) (node (lf 1958118) (lf 936830091722391560) (lf 1958118) (lf 1958118))) (node (node (lf 95118293049477) (lf 1026937272333533268) (lf 1071984265669754916) (lf 95118293049477)) (node (lf 3154468903) (lf 105565330604086) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 1130512368188047382) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153058959936815292) (lf 882802288551657480) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 117108525670547) (lf 9150449835259330035736) (lf 8191246189211708604484) (lf 117108525670547)) (node (lf 136901614297241) (lf 9150503900445091135552) (lf 136901614297241) (lf 136901614297241)) (node (lf 16711852233) (lf 134705745002532) (lf 16711852233) (lf 16711852233)) (node (lf 3326247) (lf 101164465258508) (lf 3326247) (lf 3326247))) (node (node (lf 103914386137229) (lf 918820093004709916) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235342531) (lf 1008922871877861460) (lf 15235342531) (lf 15235342531)) (node (lf 195719848542244) (lf 1130511271360757822) (lf 195719848542244) (lf 195719848542244)) (node (lf 3457381) (lf 936849887495585812) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7158066364012550996100) (lf 105562176487476) (lf 792726996127137824) (lf 7158066364012550996100)) (node (lf 162730942447624) (lf 126450682773556) (lf 162730942447624) (lf 162730942447624)) (node (lf 981896882577490058) (lf 134702523580428) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007267) (lf 127553415331848) (lf 2007267) (lf 2007267))) (node (node (lf 1187975) (lf 15033491552) (lf 8191237165519779430438) (lf 1187975)) (node (lf 105564995944592) (lf 8486484158687564480566) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728595) (lf 1130511268944838682) (lf 1728595) (lf 1728595)) (node (lf 3449251) (lf 909831583300042760) (lf 3449251) (lf 3449251))) (node (node (lf 10256632915856606773254) (lf 9150620972045170425880) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1564735) (lf 126456722931776) (lf 1564735) (lf 1564735)) (node (lf 1126021967331868826) (lf 1130517866820010022) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3522871) (lf 127555697999884) (lf 3522871) (lf 3522871))) (node (node (lf 6375858207) (lf 1026906484061798428) (lf 6375858207) (lf 6375858207)) (node (lf 117111747322053) (lf 126458467762266) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 1130534361507938372) (lf 1892455) (lf 1892455)) (node (lf 3252619) (lf 891795194289324054) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 1008906381149601846) (lf 127556502716448) (lf 13221666949)) (node (lf 26941055131661) (lf 1008918473160097844) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1130493676355878932) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007253) (lf 111055640723464) (lf 2007253) (lf 2007253))) (node (node (lf 5435957257) (lf 7379400274593406222360) (lf 7305793455477668479024) (lf 5435957257)) (node (lf 169328347742228) (lf 109958276907066) (lf 169328347742228) (lf 169328347742228)) (node (lf 1531270608053633044) (lf 138001460477984) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162383) (lf 5534689831825006821388) (lf 3162383) (lf 3162383))) (node (node (lf 12416393365) (lf 981870486713958428) (lf 12416393365) (lf 12416393365)) (node (lf 12819284126) (lf 123158724870216) (lf 12819284126) (lf 12819284126)) (node (lf 12913153249393756454942) (lf 1130534359763107882) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162439) (lf 828747003763834900) (lf 3162439) (lf 3162439))) (node (node (lf 87046201075363972919820304) (lf 100067101294636) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 136354877866086) (lf 1630279) (lf 1630279)) (node (lf 135805726941351) (lf 1130534362313244752) (lf 135805726941351) (lf 135805726941351)) (node (lf 126452897726475) (lf 8191147084731138834454) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 106507) (lf 954868683447631936) (lf 7231916400593078714404) (lf 106507)) (node (lf 97318390243469) (lf 15301640244) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 1130534358286712852) (lf 7449731143) (lf 7449731143)) (node (lf 141303956300009) (lf 101166210138120) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 12013707411) (lf 1008889885857579032) (lf 909835988728627270) (lf 12013707411)) (node (lf 135802505339063) (lf 119853881704506) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716423) (lf 1130496975964553252) (lf 16577716423) (lf 16577716423)) (node (lf 3490073) (lf 5682272791614206427148) (lf 3490073) (lf 3490073))) (node (node (lf 711654513434574986) (lf 10469457948) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1153027620231151792) (lf 8412724216084984234060) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 17248821457) (lf 1103512762401538096) (lf 17248821457) (lf 17248821457)) (node (lf 3342673) (lf 7305649324896429572116) (lf 3342673) (lf 3342673))) (node (node (lf 1351717) (lf 7822338316140471222316) (lf 1351717) (lf 1351717)) (node (lf 1477220814650114056) (lf 138000118136840) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 136355080077512) (lf 891789696731021320) (lf 136355080077512) (lf 136355080077512)) (node (lf 10201653272) (lf 1044957169407737878) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 1335429) (lf 819749693805658123) (lf 7674737332057157451802) (lf 1335429)) (node (lf 30239724199971) (lf 126455380754476) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979607107) (lf 138004682096648) (lf 58829979607107) (lf 58829979607107)) (node (lf 16040902862) (lf 693636807732150280) (lf 16040902862) (lf 16040902862))) (node (node (lf 6346382602072256233604) (lf 14228185172) (lf 7674638259462424887334) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 109963377180726) (lf 7449468967) (lf 7449468967)) (node (lf 53331750363153) (lf 1130525562327777302) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303889002688) (lf 999895880608120840) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 117108525670533) (lf 109961363914776) (lf 1044949476047454278) (lf 117108525670533)) (node (lf 1116998273120780440) (lf 8412670166292385923136) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 16711950489) (lf 1103478676869480486) (lf 16711950489) (lf 16711950489)) (node (lf 3260715) (lf 936825693675978764) (lf 3260715) (lf 3260715))) (node (node (lf 846763051944411276) (lf 8265096193911231774748) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 46734412161093) (lf 9150611997831264501844) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307497681093) (lf 1103496270666399806) (lf 130307497681093) (lf 130307497681093)) (node (lf 3359083) (lf 8191237155624174780436) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483101701) (lf 119856096297012) (lf 127555160375328) (lf 2483101701)) (node (lf 58827831877675) (lf 954868679756480564) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436448843) (lf 1130511268005314572) (lf 5436448843) (lf 5436448843)) (node (lf 2023651) (lf 882790193923571720) (lf 2023651) (lf 2023651))) (node (node (lf 1695883) (lf 15435874315) (lf 1044949473899970598) (lf 1695883)) (node (lf 12886352016) (lf 1008906379203444790) (lf 12886352016) (lf 12886352016)) (node (lf 1745107) (lf 1130517866014703642) (lf 1745107) (lf 1745107)) (node (lf 3383707) (lf 127556502716424) (lf 3383707) (lf 3383707))) (node (node (lf 12282159251) (lf 774704901304713244) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211759) (lf 8265060189303468556360) (lf 35738356211759) (lf 35738356211759)) (node (lf 745557) (lf 1130534359494672422) (lf 745557) (lf 745557)) (node (lf 3277119) (lf 1044949472155140108) (lf 3277119) (lf 3277119))) (node (node (lf 12819095703) (lf 136349911810076) (lf 12819095703) (lf 12819095703)) (node (lf 117111478853765) (lf 9150612004428334268512) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608643271) (lf 1130525565549002822) (lf 128108608643271) (lf 128108608643271)) (node (lf 3449251) (lf 7674584207470803320854) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 1116992772475125814) (lf 6272640672762163413028) (lf 188423)) (node (lf 1351106279510458380) (lf 981901273039798324) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1062963875027697804) (lf 1130500273425743892) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 7986798647) (lf 130849265942536) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 8486204919017992585240) (lf 1044943977012838448) (lf 11879456909)) (node (lf 34638307581975) (lf 1008918473160097850) (lf 34638307581975) (lf 34638307581975)) (node (lf 14295802005) (lf 138001997414432) (lf 14295802005) (lf 14295802005)) (node (lf 3293455) (lf 6124985642184786214924) (lf 3293455) (lf 3293455))) (node (node (lf 32437539397651) (lf 10469408796) (lf 32437539397651) (lf 32437539397651)) (node (lf 175926223028256) (lf 1117002666804592712) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195727) (lf 1130507971886301232) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293511) (lf 747678904554356756) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 1026915279751823404) (lf 2885984291) (lf 2885984291)) (node (lf 12027736546106405347334) (lf 134700106678280) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 9076870068535266394278) (lf 134706148212846) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 702645114081869848) (lf 936849887629803542) (lf 702645114081869848) (lf 702645114081869848)))) (node (node (node (lf 1155211) (lf 954873081225707592) (lf 882806693040783396) (lf 1155211)) (node (lf 103915460010125) (lf 16643981364) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 1130493676490096662) (lf 14966989007) (lf 14966989007)) (node (lf 16712016057) (lf 909818389160312840) (lf 16712016057) (lf 16712016057))) (node (node (lf 14161207443) (lf 100065759117336) (lf 999910180299456586) (lf 14161207443)) (node (lf 105015642841239) (lf 1117015860944044090) (lf 105015642841239) (lf 105015642841239)) (node (lf 1745097) (lf 138001058660388) (lf 1745097) (lf 1745097)) (node (lf 3277083) (lf 7231799293808627335180) (lf 3277083) (lf 3277083))) (node (node (lf 981871590588432522) (lf 8265006121918684200988) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 4765294659) (lf 123158993305676) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 134703329247300) (lf 7181475939) (lf 7181475939)) (node (lf 3162463) (lf 6494001592850987663380) (lf 3162463) (lf 3162463))) (node (node (lf 6778363941) (lf 112161729380396) (lf 6778363941) (lf 6778363941)) (node (lf 13490512069) (lf 16845832200) (lf 13490512069) (lf 13490512069)) (node (lf 1630363545429098538) (lf 127552744161288) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 819740903416971292) (lf 855768595756744730) (lf 819740903416971292) (lf 819740903416971292)))))))
set_option maxRecDepth 524288 in
private def p41277 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a0c1798357044a02f406281a3038606ec01a81db03c6067421c919f141e333c6588c3519f6350c6b88d6b030a14bc12c8946941f017c8f391e9141e095412b8c2aa3d3017c8f78d0ca3cf1a240ce8683186233dc6578ccd1a9a354412d81850a5e251a8cfc1bf017a468c8f38c82a30b019c8cf81e323d21cdc3448685230a068c0e181bf03760dec1a882d9240d483690480b2a40b4814059520b8f6e1bb2903c07f23ca481c6ad52098dda1edc36d5207a3ee47ce6458bff00be0a5406a8cd3196647cc0a580ef240b1b748ab812ea30b1a243429184a40702cc36d86a90dda04da900c621182547fe3108cbea3fb47ec66081b518f147ee0d681b1193d47e62fd8c98a3ef01e403d8caea3eb037406a8c12a3db0144105519fa33e47b28f5ccb1035a321a8d8c7c70dd1467e8cf807f23ca019c39b81a3038606fc0dd91b100f60a6c8fa822505e647aa8faccfb18fe32ac6638d1501b211e48dc814b17dd46e602f91b8a333466436051f39916363402f8479016547c603391e985e608928d8c067044a0bcc6a2519f8d121a1c03f91e5050a1cdc341801f006200d48d691ed017203140d181c30146027c21c843b0302467c0df91b0a33f00c48d681db0d121a1c8f2828500f60a6c8f4805f233e47bc6588d711ad603bc23c852f0bf610948e2816a8dff1ea437f51ef846609546078a0f853601ec34184730bf6283c122871b0d4a1b6405980d9195214bc674519f99f632ac6638d151a1a03bc06c919ea3db0d5c1798cff23d7356c1198bfea3d31a2434391e5050a479c1ab82f30606322a8f3c031235a00d434180c5038606fc21c8c8718fe31e464c8c9f04aa17ec2978a0ea36346c464151e38d121a1405c91849a0f341c5f783ef1a1546c66668d43195e35446a680d9052a01e4077919f88f214bc00447378d121a1c8d8919f00fe1cdc8ec91e3050a47960f58250a3c747648ee8d92a3c3077c03d8457089e36dc6e7804d0702005a8efc35903a547761b482f306a1476639b8d1b1a7e08bc60f518d86b20b641a84737a33e46c413b8d79231a019c0f187370449471e0d6812e8d431a843748130a34b08c46bc470f8f8e1c3a8cfd19f017a46928cfcc4d19e2033403b868923b2355c8e391a50182070c0df81bb1bba329c662819d030a467c0a58c1ea33f03bc02f9193233e470405982971a7e089416c812f0dd61a9437d8169048226f28d2d1b1234a47528e3d1b123aa471c8d2d1a506a5471e62691b119e200c48d68cc5030a47646ab86890d0e0a2c0f18d3f052e018401a80cd233e01dc34180c5038606fc21c8ddd194e373c8c980ef0a5e471a8edc7c90df5476662691b123aa33c4066919f00ee094c341826504a2346c0188035008a46b4662818501161b2c35086f923b20d4c06281c3037e10e46ee8ca71b9e03bc297816aa3b346c48d291d4a3af05140e951d58d121a1c8e9c289051a474604181e504a1452e21d868322be114c2278dc71b6e375c031846906fe0fb48e68ddd090a159c2b4914aa39f1f1c3ab51cd88d2018c0d891cb81661b6c8e4c6a90eb60f628e3c16b01661db637d86ad8f921b62004c16b0df61bfc35286ad0db21db40598009084146c68d88d92a38b1bfc3d4876ca3871c0c0ea51c181de017c8da51bf86a6031c1ac846503a602cc8cc8702a37b1a0c8ddc08102f5465e8cb818500fe31328c7c6490c7a0194033830d231d46c68d88d7906d20d4c05c82b6a363468c6ab8cf1183e017406c919f051e01ec8d881c3037e06ec6ee8ca7198a464c0a591b981de46de05991b58db646ce35486ed026146c61ab82f3235f08c469f51ad837645f28c6d18d1a7d46ae37787a90e2546a637487c70d811b963e486e4a34f1f343d951a586d2364a8d1c083049946862278434a29f02148a746b18d621c528cdd15f09f51e863e587a084271a0c8cd420d841a007c109519f83461a0c0d281a7198a329c8cec081233703ec0bf51998f8e1b5a8cbc1810306061463b8c4d232b013c04f51938d0611d423891919b8e457c6e7518f81820d5a8c6c231183d462e05c8356a313019c8c3c1e304491ebe26f81268d731ae43d7518586f60d4a8c1c021230300d4105517f892211728bec68322f702040bf473785e6364a35ec6bd0e6d1afe19586bf0e7145b68b68738a2f307b40f786508d771aec3e140938126118a8b4d1690e7145de3dd91758f961caa35bc7bd0d6e1d241ae46bf8d7e1ee43395173820e0b4a8b8d153006d1d1635f8744a2df151450247358f9a1cd2396c72d06be1adc3a4516d8f9a1ca28b5c2c305a51bde35d86f6a2d31f343dc51678f7e1cb225ac60307861172255c4ab017612d28b2c01d00660f32125c08303ca092a8b1c4f909ea04128b0c0f70241451e1c99146a2bf02142418393087145761978696a2b701a433383e8a2b31d748abc7a90ddd455605f80c3006d454e0f381e90ca145460428c17229f121421c514d891a031a3bfc7c70efd452e1ec914989461d5c3e38770a28f021424184308aeb15d434b5145981e14bc60b51438d3a1a5a8a0c085071a112c23d8430a27f0ccc34b513d86621a5a89dc6710b2e44e63dd87938f961e4a89bc6470c7244d63038696a26703e4081819aa2631974339512f8986131401b512d855e189a895c2c906720ca2894c21d0469449e24c849d16f9) (ReplayFast.packedGroup 6 0x230c8be8031044a1a24040868302f606845dc8a7d256e33d40fe8a21013a15045c348c385be020446286890d06230c0d089bd02fa00c41128c5b031630ba461c1bd01720b7c10980810d0a1a2494d929f066e0ddc46286350d06191434388c3137a05f4018801d044a027c0508c5b04ee33d453e8201021e2f445d483c30b65230e16f88c3253606a40c092c118b6051c0738bf301a64b260e992c7a3661c1a960c6850d124a6c94f833706ee23141158a7d118a461c16f82c905464b045e88201258b0b4411a872f25871ec438c52c18c6a191431e86870c8e16bc95fc5cd09f51e9e17186bf16122314344868315920d0c5dc88c9118e32a41098c7d05be332c11591e5230e08942db8ccd198e00c401a81db14fa07f40be817f144209140d080c5013a1c6c21c861b170e1f246708cf1082a184e3d38612a33302cc8cc807285c71afc46282e30102084c94780f522fa06f495f893b25824b0c0a580711592231431e864705be2d8466584fb07c608aa961c6890d0e2f7456482df17e6461c8f28bef17ee0a2c12c8a20a58318f43238c7d193e2f9403884fb16c214142018bc90ad6327295fc68925364a7c342833702ae0dd2171c6bf066e4a6c94f92bf257a31e40838cb306322b2458486bf05920b8c53e92ab17b14afe6598cc30cfe0c8295ec6890d0a05441ba477d8c36329a35dc6bb0ef91afe35f8b08a56b1a2405c92b5056d4aee1b483508d7f1afc56452b9a3661c7295bc0810d0605fc0bd86890062007407a820b256b09dc0d052b38d523482958c405095d1afe16492b117b2197435f52b185920cac39c87cd0e524ac46be929319654ac631a86450d0e29f416881f704022f4433f85ae8f7b1efc3de52af8dbe02ca956ccb50426323a955d17705a54aa664592a7842632ca3bdc7cb0ef54a9616282d2a5470b1419552a18872367294dc35925362c2294fd29b15a54a761b48cb2a5372b2419c8b388e8b0d743a28738a5330b1416852979b3a11cc6d4529581020932949c1bb06ad084e0dc8212a51f0204341928ea5230204341803b007a30f4632928f81ea06440be528d8296052462a528b8902186a942ccaf0bf632f2927c2a3250a251c927928aa50b493c942928b9a4a08c45ff5145a28a2f9a944c49b08363722942d28506ae0c0c30b863d0c8e176427d9287891a186a942d24f054618f432380c5037e070c30f927f24214a0e24080c6a4ef0a3c1488d1ca49f493c8f9927725060bcc6408ccb17e6052c4775283a49e0a8c3549281a4ea0d5a920c47508e2490293fc5d909f549f61198cf4a4f703d48d65277a49e0a8c354927524f1465605c80bd2329494692892771846060c613527783160614629525198aa32a40c48c28a49f1a24928801d235a493c937823124aa2fac5f2805100aa06745ee8be10316051c467524fa49e49dc93cc35706260d4a93bc63d0c8e03140df81c30c3e08c460d85c509f549be03281bf24dd494692891ad249e1a0c1188be70c36121c2469145142149d6062861aa4a300c4928527388ca186a938cce1034e3262937c2f5028545b6162916ca49f1a940d1924f246645f4018801d24a3082c92a5233a46631e40d28c7ca49f1a940d1821324a20694927526d834633340d281a7195e084c641526b825e03bc0738c528d4b0a8c3525269848a02cc356871a93e70acc4f952658ae2159a352c7370d5208c4352847308ee492a352c7370d52499411880d900c20a544a3926917ee01ec05986d90d4a1c6c9358295055a078403d86830c8a18f412285fb181e492c8af85b90bce287a935c1e100f60a5412991d5048a17ec60791a1240149a6041824d23aa09bc92a52678d0635348af8d4aa4cb493c35452638d0610d491c843b24c300ec046525f83c216e4110525d8f6e1c4292dc0ef240549666418c5d17ee495e0a4812ea4ab08b41188beea4a71c1c362c7b70d8949461188be6a49f08c45f5524b8d06303c8af8c0a8d531aa48f9c1bf05ea0d5a354c94700ea492c64086a9034e332a03ac07500f201ec6568d1d037647ca925c0d517e51aa64a38c8100be1cdc921829501661b6c35486ed2496332a926c2d92405492e925814b17e5492e91e924980be04c2923c5fb1a6549160a581d2a4871a0c2398477248334cc8af8d2ea407017c901523d81ca03bc91e516d85a245b4195523f8f9a1ce291ed1ad195948ee0628356a4731a0c042915f086a310c2278dbca46f036406a8beaa46b0b448bbd1770ce148ce0d381ad19511cae39582d0a46334cc2dc8db8a45f1f24366522d8d0632b465e85b922be32ea915cdbd09f237428d3c5970c62469c3c852298c162ee2913c051013d48963e4871aa44706940c280b3011a488636b87c70d95468623d91a0a43f11cc23b8db88d6b1d8405986b50dc1487636d80b2a43718846a7521981660f6c36d92178f6e1d6a90ac06100c634ba909c5b9241d468603f86832341484634486850c9218f4186837b06a1483e1c283e0a40f16e41ed51f3a2fa47be0188250a3d31a0c239847723cf35ac8af8d66a30b17ec1c2852f084d084e04082129ab7457c6df4947a30a47548d18737128e356c6a2519f8dda04ba6adc737230a251c344868500f6356c1bd835106a60b6418181a3038606ec8f94d5b8e6e46144a38d5a941f021423d80c6928f47548d180670d12)) (q (ReplayFast.packedGroup 6 0x327c98a81bb191e0a7463e80d302b60c5c0d180c5017a0174341931701661b5c3e386cb23be309401d931b259e314407a817d03020234045843b04a610d494a8c99190617ec3be531b8426477c612803b037a327c98a81bb191e0a7463e80d30346017498b80b30db21f2435186d70f8e1c0c365815b062e02e405e8683043210640be818103a6022c98cc35904a60ada20cc21318fa031405e86830066039407a8439002e314464c8419031602328efc213037a327c98a81bb191e0a7463e80d30346017498b80b30dae1f1c381928f18a205341178c7f23be231298bc07b00ee320c97c8c24a62b1a0c23884751932457c64b5313830205f2988c1bb19ae052c0d1805d262231940738130a62306ec66b80d3037a368c0d180c5017a0174341928f01ea30f40be8077030202cc238846b08ea498c6ce52b59abe0b7c64351df8302084c0d18c7f18fa477c95a530f834602e434486870516331c8ef82b68c230a5c0f0807b0dba1c4c05982210b6e184430f91931bb94c3607781ad00f60c9c16f816925b24c2e90586fc8d5b005c05986ad0d451c863c38720a55301740a58c8b255206942768d8d09e2360c23a80b30db61edc3ad83df0b6e16e430b8d9299f733ec8e88d428dbf1cf43a087b70f0e1c4436f8221016616dc23c861d23254c1e9838cc4a5c70794971530988723432983c3271aad4c1621c8d6a8ea71edc3a9530383ca0a22980c0f324dd4bfe3a18760a5fb037c97c8d1d0532349c97dc369057d4be603f826904994bde232924325eb186c69f52f3a44202ca978c05104de079410552ef8db202ca3b6c32701661db40b452ed81a6332a975c0e901ce32b41098c80a5d3350c1938d5ea5cf020c8f252e5830206144628c38a5c7020c132824ea59f052496752e186d20c4296fc2f306ed47c60f191f0a5bb0c9c0b44c57807600f462b8c23118a317a96dc6c50d9d4b66077812ea58b0c9c12147a780f6090a38cc7190f811cae3e5872a82f702043448683056e02e406f817b0e8b45f407a81a08e170aac1b1455381021a24341801d00aa01440d0817c862f05c42a986bf0da60c5c1898b09167229f45ec82c50e161d1416882330e730d8c39c874a8e8b05c435f85530da60c5c5ec87330e731d343e286748e1705c435f85530da62c241898b3914fa1d1410986490c7a1c2c1888215058a0d6c39c92c48e331ec438c82348e7305c435f85530da62c241898a7d062e2f6416286890d0e07dc0fe8a210f4e1f3439c832d04760a1496bc28b118f037c15f47a78f7219d23a2c2c522da0cac11987448e1706ec93c46d38426192431e815924f60c2a2a9c05d0d7e084c040817105b21a0c324863d0f4e0d6496b80c5034606ec0de831123ca24ec0368bb9118e1b4c0a6814b18a24ab464f8c8301ea0a640be834903021d043c386df0e1602cc2a981d68da7017410980810d0631f466b8ce9199a052414c8c55069203d43a0817d0f0e060436f86d3016611ac238847524c6338293fd27f0c3d4b5e35f928d12751cee3e5873aa5ab017406981a703a604bc969d20b0e0d4a368be80f504264a3462892cf829a31f23d3c6bf042605c4324863d0f4e0c2c966c1bb06a51e9e35f893b04261e9a676c0b9057d1e9e3d392d119d91e9e0a592d119451afe0b887a719621afc6548be7046232cc65682f9259a31e2935c5c70c2d1afe35f8c5302ae32ca3d3cbe70f4e4a743d381710c9218f49358c7906160c4c65492cd829624ea935c7a70d7e314c95e80f30d124b3c656822f19560154090819d244f037c96547a782e2489c9358145259a4b3c324863d0f4e0c22968c67f06494b3e0b882f919654b36913926b18f2052c65452c18eee4ade3a186d4a44f4adc02e817105b232a41a9922701a6068c0df8c79029601cc36087c70dd204d295bc6bf18a601c46598157127549ae35f8c5302e2192431e893b02ae054c1855227807600fc6138cc39956257606f8277056d1afe659817119521afc0d4923305ea32d235fc95d19621a24083819b196605c435f8313137a49444628cab01be01fc0a282d9244e32d495b82f918f2479415b805f24d632bc8fb82530dde0a640ef87a919854ade656822f17cd489e4ae8cb10d12041c0cd8cb302e21afc18989bd24a2231465580df028a0b6417982f5195a31e415b806103ba49ac12982690dde32bc8fb87a9052e330e38f824492bb1a24083819b195205c435f8cb30626330c4ae898512ea0d6c8b68cb5045a0bcc6564cc3831a32a2462c07f01be09dc91348c38f7a1d223d3c3250cfe330a35fcbe7127605346544613995a08c465842e387de32da0b8c68905c605c4629819b137a184c49d810914f9184e34482e302e2066c4de8c5314fa043c2818ba882e31afc58482e30f4e05c456443438e42005c3c386ae82e3084c04088c50d060d0c46388c3256e03140de8c9f02e2320411591e5230e08942db8c8318fe00d40ed8a7d03fa10e41228c990e3611c430d87c90c26329a0b8c21311864adc05c80810d0a1a2494d929f066e0ddc341817102fa068496086850d124a6c94f833706ee4b2e13b82ba82e302e41098c51010200740b892c1137a062c6128277013d4ade10988c30d0a1a2494d929f066e0ddc462917d0062089464092b7258331fc1178be491871a14344929b253e0cdc1bb88c505be) (q (ReplayFast.packedGroup 6 0x1ea437781348aa7052c06986c70c22154a366ccc31961184636e86890832067406981a3018a02f402e8683008218448af84352342114c04e8dab1b5e09342348d49052e02ca308c03f1a1a08c430845538d1210640ce819b00ba01cc118822f0aa63434308c95d1ad5154e02780c5017a1a0c8af84350872114c683809d23010cee3448419033a06040a580d3025a068c06280bd00ba1a0c656807901de4b6437486ef0dda1f1c3d487b70d821b7437e816902d60cec699915f086a46842298d2f1a6e34ac1f8804100e50cee03c81a30c9218f42978d3b03860c44693929b0676107405944198346031405e8683037606f420c86110d9a154c9768d271a76332c99c93171a3a4a541288253006200d40be8439030234cc03e919b06b6348498f92f90f5230bc368808aa337052c99c92ed03a64b5438492eb0f52316c368928f011630ba2a9c1bd04260314973931323364c442a9519b8d0618f4323807b00fa466c6a64553a5ce06f40dd8213034601742a98d47199a034c93f92cf016549fe97380c50c7a191c150927f1aad4b3e30892e7199a052c99e45538c2206ec10981a3017a01743419321261e4b3c0a58cd7267e315414c803b01ea02cc0be86d703021f1c365808b04a609642a98cc6a61f4c8436686110376068c02e930f00064a44097829924194c3e99086cd0c2206ec0d180c5018202f402e8683261e05f4018803301ca10e409786ef0f521b743ae80b305320a6c1138d9d1b5216dc2ec920f1b354c860659320a61f4c3c99781bb261e4d040d1805d267a02ca9a0c299051e357a987c1bd0376084c0d180c500ba18f4323930f26424cf40598299053649fc6d4533d8d9a18440d1805d267a1b6a99fcc29251e3152990c15b062e031406980d719ca30a48d0932119c14c3e0c092e702b60c5c0d1805d010e032c99f8253047a096405986d70f8e1c0c987855383c6154c105533f81961b3430881a300ba022c367933d8f6e1bb409a5313a5ce1b3430881bd0376068c05c80bd00ba1a0c6d18ce91aa2034c0a5807b05324cf405986d70db61f1c3db86cb0e061bb4989812f06b20d6c072800301ce35c40be8c71056e060494782530116312299ec1bd018a1a0c95f8dcb22be36fc23b861b1bb94afe062846f08e636fc6ee8ddb8bb2187a366c6cd037a0b6420c8d3b25ce35440ad8317018a030405e8683044a376c01a8ca3087237742fd8dca8d9b184420c81bb0346031405e805d0d064afc9768d271996052c9209339262e347494a825104a600c401a81e502fa10e467a81811a6601f499e87c90d9a022c61792f90466348299ec6d90e0a02cc19f81d2a62f106492081bb1a4e4bb40ad83170346031402e807b053202cc36d87b70eb64c5c69985fb25e94ce601d803d185e4a3c62d53178832490406280bd00ba1a0c8af84391a5e0df41c683d907de34aa920c68324814afe06292bf262311e430d9192a57f4b9c30881bb262e1d5c3ad875d0f8e1edc3d486cb0db61bbc95f8d4726220a6c6d48ca31b4d4afe98b875b0f6e1b6c97381a300ba4ce466680d3257e355403e8ca301664cee1508d56a6734c5c3ad87b70db6056c18b81a3018a017403d82990166034c95f93218bf64c8299bc0c5017a01743418d0d22be10e4685837d071a341c1ec5335a5ce4ccc67b5317a62e4afe16c81bd0426031406080bd0d0618f43238225045600d421c92bf1b994c5e97382d902b60c5c060805d262e17ec1158d550b6e17349078d4aa66703048c3531785b2030402e822b0b6e483c6e18dc70b9a37826e1c5d91946370a308d31705b21842998c3ef07b54c6e2db8226a62f084c0de8c9f262a06ec647841919024b9c641829918fa034c0d1805d00f602cc36e87a90e7e4c5c643835b06914c5e10981bd193e4c540dd8c8f083232049738c83053231f406981a300ba01ec05986dd0f521cfc0d180b90692477e1ac82be9947031436fc5c70c3d1846109841919024b9c641815b062e031406080bd0d06089411580350872328c64c85c70bf6329a20cc15b062e06f40dd8213034602f402e86830c9218f410a83112636184463e8c8f193e034c14e93150dbe4c5c8ef80b3184a1b5c36c803b0f8e1f2436586a3045e31fc9718c8303c210640be8181011608fc54846df842618441188c868c231b7c308932f81a648dc66746118dbe4c6c0ad8317037a068c062805d046208bc6678cfb0c221ea498f532d88f2464a36fc0b90dbe0afa995c68315754c8e670915f19bd4c7e37781a3259701740a581348dbf08bc965931b037a068c06280bd00ba0d6498f829d26464cac67b8d1525f2094461581db00ee1b7c1a4532b837a4b8c6a892e30346031405c82bb0c3609dc6ab8c3108f201dc059834926531b74993c7a90e7d4c9666692e3198d4b2e05c80d30196331c9658c28a6470a7498d815b062e06f40d180c500ba18443d4873f06914c8630d8cf0a627068c05e805d0d06052c989531fa636056c18b81bd0376068c06280bd00ba1a0c66b8d0301a6052c9718d470c221ea43778709262704bc0e980e526254c6e0ad8317037a06ec0d180c5017a0174341931b05be335c6d18231045e086c10e80d31abe340c9718d4700f6186c6d484790bf602cc6ce86db22be10e43db8d9b06fa1d6c1f0531b8376084c98d931d84624ad298dc213037a) (ReplayFast.packedGroup 6 0x1b2c9208327068e2c1c58081cd0ad6498c2dc8d36a48336846cd856b07e2128a91ec07908f2068c3be92411b3a14bc2fd923ca4831a0c193852715f11df6341877d19ad47062fd8af698f301d40df8c5b08321a0c06980d50196035c6548cd719d233c46678c2919ca4be48d08ccd0efb338419385fb0a5e2bda03ac075017a32043be8c8304a207941178c7e8efb01d4062877d00ea320414b8c5b193e4c5420c8c7900f2068c02e91c1193214bc2fd8c7d01a602cc36c87c90df61da491ec4270026061c0b551c1883231e403c81a3018a02f402e868322be10e464b837d071a16e464983ef07b61d6c3db86db0166034c63e4c5b80ea1064324863d038607041888c8f18f23204118822f190e31fc9718c83064e316c10e8a9098b701d40e08c810462321c93a841918f2070c647822f18fe4b8c641832718b601e414e8c7d01a6068c02e923d23822c1a91ecca70d06191431e8249160a1c6c2f387c922be1b6464c84730165470634186450c7a329c2f385fb22be326262dc0bd03b607841288c828d431a0c2398477264501d603a86a118b604b4324863d066e0c448e05211a65202ca8e0c419195208bc11882df199e4c941938a90a36735149718cfe98b701d462d8cd6a30317ec6a34c5b80ea1a8405c823119a64bec6674c538386335a3dac7cb0f6a18c2374c1e1064e1aa612982428d4301d466545538d064cac19c8af886771a0c595407586761a842a986a900ea0b6495d8d2480eb1aa419d86a10aa6070c69d9241247a01d420c8cad0296034c0d180c500ba4b6496a86ef030a1ea461786dd25f202cc68e829b25e91aa6350833b0aa604b40628d212422186c35445538386034c20c81a3018a02f402e86830aa61ba462987070e121edc3d486a70dda1b7462d8231043608646588d7100f203bc059801708e20df49824c5b8296068c02e80030261314e37485530296034c0d181d918a61bbc3d486dd0386034c20c81a300ba08c410d8cb11ae201e42b580b31ade47a49458d7898a7068c069814b03a6060411786850aa60b641a886890dd20dec20c805d18b632ac09880e501ce314c02a81570241316e0d180ef02612ae612991948dd3154c16c81c325763634374822f19fd1ba620c8cb300f2052c06981a3018a02f402e92e325ca35140e991c1052e1c2405987a908d611c423a86d124c636122a9c4190462154c6588cb306d246022a9c1a30462052c069805d00f203bc96c92d50dde06040c287a923021b74389822f0aa60da461c88c519fd1a8619d814b01a610640d1805d0d42316c1188ab9196a357c07792d925aa1ba40c081850f8e498461e86c100e6231401f8d029573316c350822f046204b4324863d06220cec20c80c50d06191455c8317196232ac9718caf0c36331494285fb22be48b42f38ac69573068c0a580d3053a08bc062805d0d121a0c342807901de4b6496a86ef0dda1ea43db91810dba1cf41bb80b3068a186c19381630c22183455c4c5b8d42106419d814b034601746568d2701de4b648d992d50dda30bc0c081830f6e316c39e9195258e347414c8cf5864e0d12350c4190676052c0d1805d0d4232b4693807901de46cc61792c90302060c62d919504a64b1c68e8299064e4b3c4628cf503be4ae412152cf883232b46938d1d064e1a24342837715a94b1e97c826f258d4b268d98c2f083232b40a581a3017a017466183271a3a094497c81e5258f49f469051b3883232b403c833b0296034c0d180bd00ba06140e98cc30e120c9c3d48d1d0da20934129803b0115330e077807923651a8620c814b01a6068c02e82df196a03bc35086cd83024b22350c2df025a1a8219dc12d06b20cec16c835119860b7c36686a1a4c21a8401d803f187a340c462931c8d43106465a80ef0296034c0d1805d00e61a843605261825a10640e283eb258e36849308d9707de4ad2963c3f1256b13a46cd5261883232d407780790296034c0d180c50172017409886e90f8e1b2c38192b503aa15a4256843b08ae498461e52b5817202f40c1818518ca30f4027927f88ae0282366c41905b20d4416f8cb501de052c06981a300ba060436692c703a91b363448419033a0b641a882df196a03bc09681c50296068c06280b900ba15a409886e90f8e1b0436683eb09d2366c1f783f11b2e368422b84ac8d9b1a2420c819d03020b641a882df196a04b40e285510296034c02e8073007e08c436692b499870d6419d82d906a2052c20c81a300ba32b4693807901de0ce4692890d198606048d9c1690dfb46cc37e4cc3883232b44bb818302ae316a19dc3590296034c20c81a30172017419d9181195a01e496c86e90dde1f1c3d486cb0dba4bdc059927f19ea00fc1198d211a4a0adc97e8253198630ba93fc419195a01e41ac80d301720a9469088c5056e30bc129919b8076330a8c0c419017208c48c082bf196146060d182310296034c02e807925b21bbc3d486dd0e2633b411785529a0f16dc30f4cc3830a022a308cd5725c6346a2a9c1a3018a33ec0f08297016608848f485b70c3e35e219dc35908321a240ce833b0c2201e43448419033a01740a581a30c224b6411782310dda1edc37e80ef0302154c0b581690a5e1b3467d8d710476070c97446cda5f2257468a8cf703864c346814611883208c411786cc8aa7052c0d1805d0aa6)))) (q (q (ReplayFast.packedGroup 6 0xfbc21083a902c207e400b5335a4ea4c44991841900d64b9c8fb92f50346017498980b30db21f2438d8327267a090c1299334a67b49d49889323064e106403592e723ee4bd40d1805d262602cc36e87a90e7e1cf405c80c103b64b9c989933b844a0b648ef8344a66b1cf4999c0b905754cc620c806b25ce47dc97a81a300ba49d498980b30dba1ea439f86db0f6e1d6c39e80b901820f6c2db932b84560adc16c835906894c6602e80b30dba1ea439f86db0f6e1d6c36c87c90e360fbc1bf83db0b6e089c11581db05b2090c98c8344a6530d6415b532380d64b9c20c9321862e4c7e9428cc4a63b17ec213527f817202f493f4cc3883201ac9738caf03460174661531780d64b9c6668419195e068c02e8689186206740c293151aa2330e0e08c8302964b64661833903a54c56341852f1359481e9038d50a6270a6499d5311a5ea49d420c806b25ce47dc0d180c5018202f402e8683086a10e422591a108764c446ab8d4905424bf40595311a5ea106403592e723ee068c060805d053202cc97e8cb7187e00ec9118cdaa61f1544984c3d7260b18f432384faa5fb1b6c3db875b06fa00d402e83ef26360f6a97bc2d904494bd693a83d700d64b9c20c81a300ba11dc23a8469243e33146ab87371bba375c8d08da9038231341938cf1194e0614976c14b19854bae21c8d4ca59f47746c652c7a3ba322a61ac6c50ee91cf6035873d186a357c4a38ca31ae930d639e80c5186a47a430d8d789b2706144b74d2b8bf634aa20fc299064e004c00a816f083e092261ac41900d64b9c8fb873d1a860a640d1805d01661b743d4873f0db61edc37684190e7a32c403592e71a860c9c0d180c5018202f402e86890d0e333c6c98d710382321c0a580ef025e330c16c81810306061462f8c3526660a148ca4d93a5ce350c14c83270d062be41a5852f05b235ac21c803504491cf6062861b0e792b5635a83de8e7b1cf4035894719ae364c03592e7128e1cf420c86890d0a32a46668377064e2b526c9c73d19e2017420c806b0e7a251c9738c7919ae47dc0d180c5017a1a0c6c98ccd0bf61a8405986db0f6e1d6c9638cbd22be10e465d82e386fa0e3417183d8a58f0c9c39e841900d64b9c8fb81a300ba02cc36e87a90e7e0d2c16c92c6a593150c0b452c7a5ce1a243439333198e0a1412a89e29b2747dc35f8d9319994a8692d8c829b27068c1938d930e361f2436c86a101654a7e8af8dca9b270aac1234d2b8a5a2bda4ecc06b25ce351c20c91f7018a02f402e8683007e077c00b824506fa17ec950473d856601ac062861b128e1a143448377055a4b9c63c84190d0e34ac94f8cc51aae276414281e300d64b9c20c9307198a068c060805d044a364c16c82f9068a329c39e814b01de467e3db919ea53f01ac06280c1017a1a0c11992c7044a4cd494f803503c617ec98452c7883201ac97391f70346017496380b30dba1ea439f82d9069134ae20c806b25ce47dc0d1805d196a36a49638d2b01654b1e3068b38a4c7052c96a4d2b84661b6c6818d2b0f6e4ccc64786ed05b249060a592d8a43f487c6e3846f1b9d466e6d181c1191d464e36b80b293b30d6c19389d89a57340c6be82f9266531e69a082931a8d01ae062861b00d52b46193856b15a101d66ba85c51acd01ae03a81bf00d6316e62d829f0542349a62dcd3f053a36a2035cc7900ea06fc62d80bd00d634fc6788da91bba34ac6ab825103ca08bc68d4d2b8832331403c81a300ba464c05986d90f921c6c37d80c5017202f4341832703c2090c129919702d205b400980030a5e373c8af84350872371c21d838d244636dc62683ef234247346eb406b98f201d40df8c5b08321a0c0358d3b1b4633046958d51064e466c23984771ab7356c6e5519b9a5635440f08419198201e40d180c5017a017434180b30db21b6c3e487b70e361d6c12485fb1b96457c21c8dbf06fa0e342dc93311b6134ae05e82511a2b07941178d1480d731e403a81bf0346017434486830d0a11e48cd837700d6490403c80b30db61edc3ad8d2b258e332c6938d3324c63482963c231257308bc67d526386b614bc59552418832184a035d19b083201ac309519b88f231e420c81a3018a02f402e868323360c5c656924123ee32bc94280b30bf6457c21c86db245a32ec1be838d0f6e32dc3ad9330a483106491ed2e3045e32aa8cdc47918f2068c02e807901661b6c36e87b70f521d6c3c2806b1a56466c9038ce0a33711e463c81a300ba01e405986db0f6e1d6c0358d2b0dba1ea43c286d70f8e1b2c05e923d0a5e353412692f904a6466c622523d8346156a903c52f0ab534ae06280bd00ba1a0c2098439006a0df41c682511a923474920926680d711e463c81a300ba01e405986db0f6e1d6c36c87c90ed21bec36b87c70d9601d40df80c5017a1a0c322863d247a457c21a84390bce10ec1be9207071a12448d092b91a5601ac621818524c534ae03c8d2b185e01040c2808c80d701e402e85b907b601ac1f79223187d4ae602e8ccb19be336c920c5b92661481e05e80c50d0601d40df84790346017403c80b30db21f2437d8769247a10e41be915f0db61edc3ad92411996339466f83f1240d490662d80750d0a15e405e8683018a06fc23c81a300ba01e405986d90f921bec3b486dd0f521cfc91e84350876457c36b87c70ee2) (q (ReplayFast.packedGroup 6 0x319c6df4c5582c6060420c806b25ce47dc39e800518e2068c02e812d02be07144ec8737053602cc36d87b70dda1d6c36c87c90e361a0c2978c9322be33840c1818518da31144628c552329324e0b081a319be4c5c64b49d98e7a01ac20c81c523ba00140628ddb1b05057e035800518e24b9c096841923ee068c02e81bf02be0c9c14c80b313b21b643e486fb0e3605a4008824304a6106403592e723ee068c02e80b30dba1ea439f873d01724ca41a34c71818a1a0c30d932d1b7e4afc94f49d9830201ac9738005025a06fc0af8299064e10648fb81a300ba1a0c05986d90dba1f243d4871b0e7e49d44ec8dbf1bba319e674915f030606146e58c71189217ec8ca8253048d27660af8299064e1a0c29781f9068e276466f915f0ef927660c181c9121a05540a98c6283f31a0c8c8415f8d06366c6d1915f0a5e3672096d2670a5e3542002c41900d64b9c8fb81a300ba49d497a8005198a32bc0fc829b01650016002927500d64b9c341815f13b22bdc09681c31a8e36a490385fb1b3904b6096930893b3057c0968005034601744ec8c670386314c9768c8e98cf04b497a9275083201ac97391f7034601740e2873718ce02cc14d925101de320a633cc9313b304b497a927502c227640e1925118cd057e0af812d000a4bd493a841900d64b9c8fb81a300ba466c96380b325fa4c22963c12d000a1cf420c806b25ce47dc0d186d90f921bec0b580ef258e323a8cdc15f025a001497a9275083201ac97391f7034601740b3919b0166494497ec1c324ff351c14d8da8a4a301ac97384190346031405e805d0d06071439b829b199a320c6a8852f262e353437784390f520df41c6875d07b20fbc6a4519b800a068c36d87b70dda324c2a881c318a6463698b919a99271b6c3db86ed0dae1f1c381812d0e7a01ac20c81a300ba07148ee8cd3192646160a581d3231a4b62649c12d25ea01ac06280c1017a1a0c64f852f193210e497e838d192504b600292f524ea106403592e723ee068c02e812d037e466c6a38da9053602cc36c87c90ed2481c8c28d9ca40f106403592e723ee4bd40d1805d000a49d46d48d47053602cc06280c1017a1a0c67bc43925fa0e346cb415f82be27640e189d9037e4c22633c9d9037e1cf403591dd25ea106497391f70346017405986db0f6e1bb46698c57a62e322a4ecc181000a4bd493a873d083201ac97391f7034601746a38da919ae0a6c0c181850166319461e86d9118a46543e48d0304a61a8c38d89d898ab094c20c806b25ce47dc121824703be346c2fd9336800b01ac93a841925ce47dc97a81a300ba4c4c059800503f34bd493a806b0832031406080bd0d064c8c21c92fd071a32da002c1f9083201ac97391f725ea068c02e9275262602cc36e87a90f0a1b6c3db86ed0dae1f1c381800518ae353c6668c55198635442b5855698af001420c806b25ce47dc97a81a300ba49d498980b30db21f2438d86fb0e7a02e419381690022090c12982ba98ab00140fc841900d64b9c8fb92f50346017493a931301661b6c3db86ed0dae1f1c3b88703018a02f43418d4f199a0fc46618d510a5e15ac6a684a3157310ec21a4005883201ac97391f725ea068c02e9275262602cc36c87c90e361bec39e80b9018202f40c080051572494461f8327263205bc00880e90486319c1298053013d30fe666818318b92ae6002818103f2106403592e723ee4bd40d1805d24ea4c4c05986dd0f521cfc36c87c90e361bec39e80b9017a2ae4193920702de4c440098011187e090c129809f26620fc46234ab9830207e420c806b25ce47dc97a81a300ba49d498980b30dae1f1c3b886c10e7a02e405e8d4f199a0fc40c28c31118a013c0508cf7087600fc25181cb00e500160c0841900d64b9c8fb92f50346017493a931301661b743d4873f0db21f2438d873d0546058c903931118aa001401f8c5719ee30ac55c824298ab07e420c806b25ce47dc97a81a300ba49d498980b30dae1f1c360868524fe15e40e093352676339463e8c5507e20524039533b82c2106403592e723ee4bd40d1805d24ea4c4c05986db0f6e1bb499d533583f21a1493f8579038201ac973841923ee49d498992f50346017405986d90f921c6c0b1873d0db61edc36e87a90e7e481c988816103021bb499a527f80d64b9c20c91f724ea4c4c97a81a300ba02cc36c87c90e36058c39e86db0f6e1b743d4873f240e4c440b081810dda49fc0e09335267631f462a8131829204c299dc183262e314299ac41900d64b9c8fb81a318fe4c5c6148ccd266a331a63fcc83184a31fc99ad1950d53077c354531780ba052c0985311830a333466381df04b2090a93fc41903f2058c0c08337038a49fc0c18185262231bc638856b16014c460798153024230fe03592e724ea4c4c97a873d083247dc0d180b90182015c0278c31263230fa93fc06b25ce49d4989833725ea1cf420c91f70346031405c80c1017a1a0c6788ccd19d24c643be8cdb071a10e2903c06b25ce4c4c0d180b90182078c99d41f9883201ac97391f725ea068c02e9275262602cc36e87a90f0a1b6c3db86ed0dae1f1c381931126464cd46a68ccd262e07e4661920683f30e1436c87c90ed21a8c36b87c70e9e4bd439e841900d64b9c8fb80b9017a01740c08183118a317467b804f007e49fc0508d490876) (ReplayFast.packedGroup 6 0x46346dc85c51b994636235918580ba0fc41ef4dc380f214bc6e480d70362017423580b30db61edc3ad86d90f921c6c37d8065017e02ec2458db907e2330c121808902d2336e00983d8998701740ed801503c20f6c98d8d328113060434382530112027c052805308b90226343845f188a0224573415f8a5e1bf4626815f24cd008e0b181671986008c64f800519b6368c1ab835305b20d649318ce89a3700a4063402398e2008a39ec255249d008e011852f1986059c0b18005082a36741ab835305b20d649318ce0804714bc34183270e7a009c0118029018609449754cc39986336c6d18d15a3e6363266dc3271aa2020c663d1e504a2345469d4cc380ca1cf42978c2518e3121c30d4c6781be478a612cd9d23e6361239ec52f064e1cf4096808323ca09440f28c4d18493156070828c989b020c12880350d06121c21c4c2580d634ca39ec3270e791df604280c68e7b4a2c0afc52f000a1a0c34386fd010a121c21a8439006a0df41c68463010e1cf43be825102bd1df603c80d707e2473239ec293018e094406f8d428dfb353420cc08323ca094469981e500d708bc6864005818a106400280cb01ae01ac6138cbf2342186c99146a9989246846e84343989a46846eb415f9aa230c46a7852f23423532035c00501aa034c0358ccf02be4774669415f800a034c0658c2901ae33948d08ce100d64b9c666927519e217ec3418cd702be0c9c1c08af719b6105c22b8ae282bf001406980cb1852035c67291a119c201ac9738ccd24ea33c42fd80d5199e02a420c91f719ae1df41938ce9038231f4077815f198e078c13b91ec82bf017401f81df06860922002c06b08320314341800502be32ec8af8ddb26450716193816e82bf057c002841900d64b9c8fb81a3018a017434181c50386070464992750d521bf48af873d184a1bec3e486d918e202ca612c16b02da03bc1938c8e8e7b031403580050386324c20c92e723ee068c02e8c2518ce02ca354d275038a070c0af8005018a1a0c62a86a90e7a457c638cc53252d1cf66e38cdf243e11b40c292388d53060462a9275018a01ac00281c50386324c0e0815f0e7a106497391f7034602e402e868301661b5c36c87c70f921b0437d871b0ed230fc354915f18e203bc0b7832719ae3674930814b263a001c0394c71991e326420f931c8d53366c19386a898ab49d4062806b000a07140e18c9303824b9c6128c54838b01ac97381c524ea03140028c930e6e0a6c39e8c57a3ba35120e2d27500d61cf40028c7102be106497391f70346017405981c523ba06fc39b841900d64b9c8fb81a300ba02cc36c87c90ed2057c3418cc31a36457c62b801301de4c7464c4c5799a6106403592e723ee068c02e80b30db61edc3768c569a3700146c14cc380d627669738d44838b1b743d487850db21f243b4871b0df647dc0d180c501721a0c0e289d902da05ac0098cc3064e366c6d4915f263a3672661c6dd0f521e1436c87c90ed2352c9338ccd1aa2108421d85570ad215ac6a78403095927660d180b9017a1a0c0c089d9187e31fc6cd8cd722be060c0c28d9d18ca30f42fd804f084a10ec0504c7f8d06314e1938af8987f33c46d49197064e094c0b78011048527663418ccd187e35442ab81cd03962cac95e892c8dc31b840594415993e14bc64c415f800a01ac0d180c50d06057c0e181c1082a324c63f8cc30dfa457c6ed9297064e346c4ec8c529a37329c2398c9893b3017497646fd8382070c002841900d64b9c8fb81a300ba337c64b89d901de052c37e4cc3a5ce352c6ed8c249927324c14c829b1b36376c6d44c93a5ce351c6a58ddb262531fe20a815f0382070c002841900d64b9c8fb81a3018a017434180b30db21f2437d871b13b2457c6ed8c6718fe05a400880ef049247e46534c7f82be105463386db0f6e1bb40e185510346059c193918d19ad319e36d87b70dda1b5c3e38703038601ac9738d47198633324eccc971a96366c07792dc882b057c0e089d924ea1054629c6a119e1105603592e7000a3094058816102c6060439e841923ee068c06280b900ba060c0c2841508da11cc91c8c9918da311446291951a1a094c0ef82430e3a1edc3769316882b0614058816102c607e48cb8c4d08ce107420a825304ee375c57182471a36478438e87b70d4d309693384731aad27660af81c300d64b9c4ec8c2518a34c4c93f4c2582be07044ec81630302001439e841900d64b9c8fb81a3017202f402e868301661b6436d87c90f6e1bec38d87690dda3154354915f184a33c46298ce1083e17ec21182470876022412980a5185130960b081630302070439e841900d64b9c8fb81a30306061498b8c51184a231463f46a98302337c0c1818518d6310c46291950d52342a62ac41900d64b9c8fb81a300ba02cc36d87b70dda00140608d4b199a320c0a592d905b208ac2e68d5493b3001403580c51b86187a0afc005083201ac97391f7034601740968c7102be07144ec8737053602cc36b86db0f8e1edc38186ed18aa319c64f918519d1319e03592e7000a04b420c815f038a276439b829b18e247dc0d186830a5e324c8af8ce118ce3262649c005083201ac97391f70346337c64b8c67829646e262ac41900d64b9c8fb800518e2068c02e812d02be07144ec8737053602cc36c87c90e361a0c0c0816318aa))) (q (ReplayFast.packedGroup 6 0x452e66692f9185136de62392f91a9d330e1a180d7004611fc2968dc88687008c00286890d061a1c94d823b064e330c209915f090a4d0c1a191f91ace36dc91c808704ae0a244f14db788da364e30d81f886874d0c0118cc325360c9c14c847708d20d0c242861a868702143418023090a10e41c680050ace10d403c815b0d1236dc8a583431bae0fbc2538cf1033a364a9a1c6830046001466184850ace15a40428439071a0df421a843b22be4a6c14c81af00f2017405986d70db61f1c3db86cb0ee21d6c9a18dab008247e46b393472472095c047534787e6128a8fcc0850d0610e41c68029086a1a1c8f691f9018d4d1666384ed192d4d0e02e92fd07b20fbc2b88dae9987008c6619343267e008c661934308ca11cc30d861495a70d6c56953438d060014232856708de11a499a4cc38046330c296933f89d236e230ac4e91b8d01d603a8614a67b48ac64e4075846201d2663c1af00f2331a964c489091a371a661d29b053201e40d7805d01661b6c3db875b0db21f241938023000a1a0c2968cc30ace4cec96483d8a6770fc499ac5711b914b2637d807900264b22661d29b053201e40d7805d01661b643e4871b266a14b499d80670db61edc3ad8327004611fc6e483f11986090c129919101760aea99dd3350c120f5c94d83270c8a18f42f3852d266f48c4583533580464cd49438dcea66b4a6c14c8079035e017405986db0f6e1d6c36c87c90e361bec011841f25fa4cc6002805d0d064c642b383e10b6e187c991c5711bad4c6623f848d1bad4bf602e9318a53706bc01180790d064a6c0428485087200d497e82510826499c23b8c711aad4bf63418485010a10e401a82510d061214042843906fa104c02e926726461d6c3db86db016631c4989529b80464a1c94d84e9243d4a6e94d82a1035e008c03c805d01661b6c3db875b25fa4b9c6a6931b265313a46a5531ba5ce01741c2931b2647001402e86830ace0f641f88db0a63711fc6a7931987e20f6297ed29b054201e40d78023259e058497e93110a5a36e427c8cc719314c462748d2ea5fb0a840d78169258f01e420b8c2b1a4134362b88d369857020c12881e524f9105e1c2805d01661b6c3db875b258d0586041807900ba02cc01192e325f20934128825303b605842748db90db21f2435186d70f8e1b2c03c805d1a16310c01f841682c301e402e80b30db21f2435186d70f8e1b2c615803f045e34cc617838502c130ae36c87c90d461b5c3e386cb00f201746868c2b070a00ec0b0c16101154b3e1508079035e017405986db0f6e1d6c6a68d1d25ea352c27c92cea5eb0174909529b80464a1c19b86490c7a355c6e7808323ca34fc97a921f083a13e41888ca7253603bc16f8cf1151a058c93152f59aae020c8f28d3f066e316c0d7807900ba02cc36d87b70eb64bd46e384f9198e329a97ac0050d060e1497a83f11bae11fc93252f580ba0f62308cd570106479469f822f0c214bb69768db908ce4a2c6de52ed88de11a49458dc8a5bb0a4c14e8d20a59f331c6414db18ae2353a663c0ef0a4f0b7c90140238046149c96e8cc7068e368c354d2cf1b1a4bb21a3c6a900f206bc19383468d53032c06b86a8868f377414d868322be36fc23b808500ba02cc36b87c70d960d1c6b886211ba2468423d8ab918910d1e341915f1b6237746df84770536017405986db0f6e1d6c97a80670dba1ea439f800523da37441a38d150b6e08ac16c834a868f0214341837d087202ec1a352f59bba36fc23b805d1a7616e41ef4cc78a4e4b746638d50a5db08c46b84db18d06457c6df83ef07e236c48a08dd0998f021466352eb8b722c1296ec5270a5a372a967cd3b259e251a6c6c0051b1a0d4a963c5b907c1105e8e6808b082e05860b080169573095c55c52bf8c16461255ccab923994af68f68ce4a5674acc692527f9b360d4c1b48d82a4c300148f0cd2723c20d4a928c2d906ad47b6042868323d9481e1c691f981be118a8f6c47b01c6346e68d8438a3c70d5c18184faa3c30da46924da98e6e36a28d2d1a51a7d0d1e973931323be0d1a8e6c03b011d466e0698ce0a32f1b743d4873f1b9e0a6c0d88327068e0d648ca8d6b06b633828cac0bb057d46463108d6aa31b08c46c283691ad5008e638928b0045370e6b882311a75008e011861a882b119c02e83850829345602e841587e20f6a011c0231b96374405f848b1b7e46346d18cc71aa2105468a91fa882b00141ab83f10046372c1c2846700ba10546e14d8d86d2363220ac2d91b96119c06b807900ba1d6c3ae87b70f521b6c37780b3052e34ec1818ce9248210528c6c023091636fc1f88385017e119c06b807900ba06bc6638d51053202cc36d87b70eb6370e1ed8c558b6e185a612cd43046234720b4cd6b02bf08c469940238c36008c297863d0c8e122c2438c2509f5008e94580228113020c128802718a9008e638815f0532370c29781b1004601e402e84151b9203bc06b846b01661b6436d87c90f6e1bec38d875b0e2205a4044861f0b6e46346dc8ddb1a660b7c0f082208113372423580bf018602ec2458db907e2330c044824282bf14bc34186fd02be021424380290871370e9458dc298ab1a243438083049a094406381e518a9370e032802302be0a64638852f036201e402e8dc901ae11ac05986db0f6e1d6c6e1861f0b6e) (q (ReplayFast.packedGroup 6 0x1e402e82491b46349c0d883431b52316c2dc8ad4868711a4011807900ba121c6ce83850686315420a43438eb21d6c3e487b70ed21b6c21080b308820a5c61e92f91a8d092623483d7092201e402e81af0492316c24780b30db61edc3ad86d90f921bec36b87c70ee21b040d780bf07e211a4011807900ba1a0c1ec83df06fa001c009843700e605bc0b5843b064e128c30881cb0b72332a124c487035e02fc1f8846900f201740b080b305320a7437e8d1d070a4be412683d9185e094c3b08441256e47320b0c05d0db21b6c3e487b70df61d6c1ec815d835e008c03c8013070a05bc19386fc80470014011834302ba032406980d50196035c66b8ccf18520d4c03f8ce506d211fc686415d849205743418023000a05842b3857109d236f262bc61b1b5109261a18161004600140ae8c570c3636a423692e700f209241ab82d9060649842748d4b192e0a6c92d4c5782ba008c002834318ae36a4124842f09d248e2217c6490c7a0d4c1ab836909da0c32124c15d00460d0c95a415d80461a0c00281610ace0d0c0ae82492436186c4a3842ea53702cc36b86db0f8e1edc360875b00e6001c1ec521b849205740b08343004601e402e8c571b5211dc5838cc30eb61edc36d80b3034a333c1188cca98af058430d442f8ae23682124c15d02c20d0c124861b18ae36a2124c3f108d205743418023000a05842b38569068601e402e861b1b52330c90d816501660924217521b8c7a0f5c32285e7243536be69381678462357a0aec3d70d06008c00281610ace0d0c03c805d02ba47e40b3861b1b52487c56b829b24c202cc99a85fb1b5d49860ad81a52466335c6d8c30306ad36be1c28067000a017436c86db0f921edc3b4875b08460f641f0843b07d60fbc2db8227003e00b401a934301c636bc27e83cc95af4b9c3418db10acd059e0ae800502c247e4973834300f211a430d8da902ce36746a683570536338416c8303034a496c64c4167868601740b080230d0600142b3856902ba0fc430d8da908d201e41c283d90eae1d6c3e387b70ee21b6c25184410836059c05981650a0a2b5a0b3d2e7053630c446480df268505760b08343004601e4002805d0c3636a423b816724c22c1c3ad87b70db602cc0d2815d257a33820aec34302c2186c6d4847700f200140b3926100ba008c583875b0f6e1b6c059815d02ca06943ab87c70d96056c34484132536452c043803b011a106c0ce8974960f11dc1eb8683000a159c02e8b0706fa0e14963923126760f7a963c68324ff021421c526185360a7c62d83531a3a34dc1b4808301c634368c780c6960f11dc34180050ace01741f085b91a19059e1a181610c3636a423b8683004600142b3856900f201741f89261085e059c2dc927f053602cc0d28cca82cf01740b080230d0600142b3856906860f5c30d8da907e2498421784770c7a19142f3807902ce2c1a93fc3d70d0648c42dc80850872347401a8250885f11dc1eb86830dae1b6c3e387b70ee21d6c25183d907be10ec1be842f246149861f8834302c2186c6d484770d06008c00285670ad201e402e838507b21d5c3ad87c70f6e1dc436d84a308362c240b3c16501660a7c93041618686008c244848d1b5205849a48167247318846b34167800a0d0c011848924fe05861a18023091a11fc0b08da102ce35bc4a391c9846234da0b3c0050686008c23f81611b420d4c1b48d8882c30d0c011848d1b52059c0b08c57928e1c763108d5e82c3008c2468167068636a40b0829b090a119403c805d02d217ec12480b302ca2c22124c6db0f6e1d6c123c3f100ba46420b3c3430046121462b81671b3a47746c2416782ce315c1a18023091a36a40b0829b07e2119405d80c300f201741c285fb048e089c0ed824923921c72123c5b7082a1d6415d87c904a61c6c123416798ae008c2428343000a058c0b392391b3a0d5c1a982d906060d64928cce124c6326291cc46500f20d0c011848d1b52058414d805d02ca478605986db0f6e1d6c1f89191870a0f6262bc34300460584242800518ae46446ce835306d236128c8c023091a18f424486450bce0d0c6d480050bf62c142dc91e098af0d0c011848d1b52058414d848508ca01e4002805d02ca02cc36d87b70eb61c4493081e10b72105411092511b390586011848d0686058462b92e7128e351a62bc023091a11fc0b083431b52121424484650c8a18f42f38c572322059490dcb070b721884690519199864b1c8c84cc3852a0a7c6904c57a436350a0b0c34302c24b9c62b8d4682c30d0c011848d1b521214244847f08ca01e402e86450c7a179c66193372472058497c8d1d053e4bd493686b482c305840d28c28a4731a1c043844108be2b9a661c34308ca01e4002816502c648e4661816125f2351c1a983691a8905861a18023091a36a424284651862058461752398686008c2468da9090a11946a68d3302c30a7c0b04cc380760e14220808d0d9e1edc3ad92fc8687008c00286490c7a0cdc1a180c901a6035406580d7199e452c1938c2900fe330c9a493432472338466f8ccb09f2186c1888c7d19e22a3616f85fb15194d2623f84891b79330e1a180d30196035c614807f01aa333c8a5832701920014661934325364684672534380ce031a661c023090a330a94dc3d70c8a18f430d85e719c233c466585fb25d5) (ReplayFast.packedGroup 6 0x38c8f6861b018e34cc39b8083114e17ec68e48ab80d6008c12486110c361cdc002835306d2463c34188ab1b0636248af80e31b0a031c04188a70bf63512455c611049201ac002835306d2463c01186830c8a18f41eb861b0e6e179c2dc8d89114a038c063461180d6001421788aa84931844035800506a60da41248d8308fa3622124c06b000a0d4c1b48d250c7a092432283d70bce01ac39b80230d06340a308c61100d600141a98369115613a46c148ab9872124434285791156363261cc00506a60da466948ab80461a0c2b58bb08c2301ac002835306d218440d28cd28c2309241f8806b0e6e00141a983691a4a0014035835306d20d6403c805d053e02cc36b822f0f8e334c67f870325524b940e94249800a01ac1a9836909023624035848d0c22122c002835306d209246c1461183620694674424980d600141a983691a4a01ac243800506a60da403c8249052e31546c28385082a00141a98369004601e43ac87c90ed210842208d4525f230e2124c00506ae0b6402e80b30db61edc3ad871118aa345400a822080d701ac1248da101c6008c00286830c22186c6d488ab1b3601a48af8d0b9b3a031c621c6830106460445348ab9b52310c693461180d609246d08d2700461a0c322863d08fa12046cd85e71a0636a2124c06b0046092423286110c3622ac614c4e9160f1a0c23280050ace15c46de48ab8d061194002856708ee4c8a308c68324e64cb46ee847708e64a7c6cb4249835e01ac03c805d0492184430d8c5b01661b6c3db875b11562c1c988824900d618440d7807900ba001430d8c5b01661b6c3db875b11562c1c34185670aa2331c2b8933c91571a0c00293230acd184601186830c8a18f423f8489091a4c649a48c291a6d09260358023000a1a0c12486111a6e038c4558cdb915a031a308c1af00f2017403582490c36316c05986dd0f521e1401186830c22314c034800519b637446a880e3092d336e0d78c3f8046156a37ec1852629184662d806b00461a0c322863d0bce365c68186d90f921c6c37d81af004601e46eb861101c60c9c61f816c849301ac01186830492316c66d86fd08fa34dc57c83271a9e4b8c1178d1099b706bc03c805d01661b743d487850046191431e83d70bce342c011868319b6340e2dc8bb699b706bc03c805d01661b643e487690e361bec0118ddd1bae184423d919719970c9c624c41f15ab05b42a78420849306bc035807900ba121c240848b1b9234dc6de8385053a02cc36d87b70eb631541f0406b87fe01ac693824900462b5430d8da9256a310e34186450c7a0f5c614c5b90bce2eda56ac02300f2122424684851b3636a46ce85b9070a105468687618eb21ba63e4876880d701ac1ffc46508d211b42338d9280d70924035861b18b613a41ff44978106031a1ffc61b00f206bc02e80b30db61edc3ad8247268a34ba1a1c0850869091e02e83f1068501ae0d7824900f20174244848d090a316c05986db0f6e1d6c0358d2f048e34ca035c079035e017405986d90f921da438d86d70f8e1b2c2428489017e008c03583f1259236e43748425084217ec0038ad480d701e40d7805d01661b643e487690e361bec2468489090a008c0358db90dd21d84210406b80f206bc02e80b30db61edc3ad86d90f921bec011806b064e336c0b7406b80f206bc02e80b30db61edc3ad8611259e16e4971841500d50926248802300f201743418249185210641ff8da31a4e366c0d8915f1b3a186c62d8da901661b643e486fb0ed2340c68644198d0611ac2338d5a87ff06bc6148249004601e402e861b18b602cc36e87a90f0a365c1ff8d3b0aae15ac66543ff8d06457c03c81af00ba02cc01183ff0832314c36e87a90f0a1b643e48769035e008c03c8496883301e40d7805d01661b743d487850db21f2437d80230d06004c0b78327198e01c4117855b125a46cc0aa8c9e87ff1a0c0118c4318a61a0c8af86dd0f521e1436c87c90ed206bc01180791892155c5a883ff0832126c21043ffa4ce10841ff843d1a91310e36c87c90df61b5c3e386c1035e008c03c805d000e004c039816f02d608bc1938c429b2f1a0c322863d1b8e179c9148bb698530924011807900ba1a0c05f84651852368c6cd81b122be122c6ce8c5b1b5202cc36b86d90f8e1f2436587691a1a001c6cb8d471b5717ec21f84249b2f4be41268c3d04a611040474d0da63a10846a3844125f230f2681c68322be367401180790d0e0df4009838102d6365c11781811b4e340c20085a900b2231422f83ce892f124434186871892155c24b842116ea499c97c845e9893372c6a8842125f211046244c29849201740118c2908ca01e40d78c5b01661bf436e87a90f0a34340d78465198e156c2788c9e9a1b06bc2328d0b8ab634ea621c4910d061a142bc932503962ec237ec0230d0634bc57c83270df930a60d78465017e01e4243848b1b7234bc14e80b30dae1b643e387c90d961bec38d87690dd21084003841f15ab352c97c824d1886094c04746e9853a02ec05f8079087610f42208dab18864be40298d4b0dd2028a3b0c1af00f2107c37ecd4b045e4b8c685424980f2017423483f10492186c62d87611b4606c437e47618492186c62d83f108d201e402e81af0dfb02cc36d87b70eb60d0e1eb83d907be0df41c292c72462373a124c3f108d2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c9748af882d3350c3108d5682c30574002848d02c209246d891fa82c312340ae83d7000a18f432391e3090e01ac03c805d02d24d0405986db0f6e1d6c1f8805d02c246446ce4169890e057497383f1038905761eb806b00461a0c322863d02ba179c2ab81af036236a43108d211ae207e42dc8485176a17ec0b4455780d605744ec8079000a017405985570db61edc3888ad506ae476416c925f25652b562ab806b00462b541188c7f1a4d2b5663f8d5e93b3316c66191d88aaf01ac0ae81f90c4246920aec06b091a05740d88dc282bb01ac2ab823b02ba22ae93b82971a410576002815d06a6121c455918d1a6522ae03c805d23c1155e05f806b00f2309412881e50aae22ac148927c915701ac0fc48a78d821f1c3ab83d88aaf121c02e80b30db61edc3ad81f90c2e16dc11884151a6507e695c8d2082bb121c0358daf07e201ac03c805d25ba05720e2c06b00f201746a18d47052605760b080b280d7008c002868300d6019c973815d08ca07142ab861b114e36a42398ad503f1229e9968023185227622abc1c508ca0f5c23781f923da186c90f41f9a3f237220e2c46508d211b423381f91bb647e46dc415d80d600142ab815d00d64b9c033802300f2056c002805d0d121a0c0e288ab06a60d5c1ac82d90606322c30d873718620a6c05986db0f6e1bb456b80e323da031c03f88a7033a17ec4068ce1030a3112618c0051a9e333464180e3029603bc06392d500fe06146184c8b80f201743088347053602cc36d87b70dda2b5c23e8cd295af01746729241193922ae0e2815d00d64b9c0338023000a22ac30d8c3f18fe2b5a61fcda11b52038c8f68d0a95af1a0c6a78ad581c6336a455c61118fe1aa66d0847d1b350d1e1a38dd708fa371a308cd4f08fa352a1a3c481091636f20e2c15d00d601e400281c506ae0b6418183470c361cdc45580ef261e1aa456b829b24050d1e0e2806b000a0d5c181815d25ce008c03c805d068e1cdc98786a908fe12146a78dc90536184220cc419016522ae0e2806b000a0d5c181815d25ce008c03c805d193a320c8f6829b193218460598d3b08331ba436c434787ae18f43238418838b057403592e7004601e4002805d0d06184430d8c5101661b6436d87c90f6e1da43ad8c8b15aa07141a3856723f222ac99d83851a764cc256ac07900ba01ac97386110c363144217461182ba01ac973807900ba184456a8c51016630fc6d0847f1b4530fe36c87c90ed2057456a806b25ce008c03c8c3f068e11fc24293191a76372256ac48d09023742308c15d00d64b9c011805d15aa31443084c8b9a8e36846d491ed1a76367256ac079090e12046e48da11a9e0e1414c832701661b643e486fb0ed22b520aec06b000a05742abc1af24c105762ab806b000a0d5c18182d923ba0cdc0ae92e71916315a2abc15d00d6337c2ab861b19264ad46d14c93a5ce008c002868313b218548fc9329064e2bdc2fd933e93b31a0c6df8d511bba457c19391c11b95155e03c805d02ba01ac66f8c9301661b643e4876925ce008c34189d90aae33fa66fc15d00d64b9c0118079000a01741f88cdf0c36314405986d90f921da40e28d471b5234ec8fc8d9c838b1b6c3db875b0db21f243b486fb00d64b9c0118079000a01741a391f907b222ac00981c4868f008c03c8ddd1aa20d1c69d8dca99bf057403592e700ce008c03c805d0d06276462880b30db21f243b485571a8e36a469d8d9d010a33da2abc6dd0f521e1403592e700461a0c57c8557064e15ac66649d98c36057603592e7000a057419b835723ba498416c830313b23124645873699a7325c9208cde991701e402e8d45053602cc36d87b70dda322c96c814b19a531262458d8293b30574035800506ae0c0c16c833724c201e402e83f118921cdc98786a9090a276414d80b30db61edc3ad86ed1a1934ee1c2931c9a1b0f640098385026e32624ecc06b23ba2762624c64702ba01ac0028357060618f41eb8419891a13ea0aec41902ba06bc12484891b35057620c806b25ce0574628802300f2017434180b30db21f243b48c4919ff351c6cd8da922be36ac6ce4c4980d64b9c0ae8c5100f2017405986dd0f521e1420c80230d06156c6298d510912352a20cc15d00d6008c03c805d07e231240d781ad049236a464784851b3a0e14686876b0f6e1d6c20c4c4980d64b9c0ae8c51004601e402e80b30c221b643e487691892368c6d484851b3a0e146864c4980d64b9c0ae8c5100f2017405986dd0f521cfc36d87b70eb61b643e4871b0df6184405d8067004630fc193816f0026004468a82430b6e094c9954c3fa5ce354424288ab8db61edc3ad92e72636353220cc4191af9184603c805d085f02cc36e87a90f0a30fa20cc06705f208ac2db83de82bb01ac973802300f201742468487091609240ae8d9b1a9636e4193829901661b643e486fb0e361da46244249835e06c46d1415d890e123403592e700f20174124815d0166335c14c8ccc8493124403592e7004601e402e86850af2057405982490ad6368c14c8d5084931a0c5d8415d98aa1b6c3db875b0db21f2437d84151a2a05746ce406b800a192431e806b06a60d5c1b4830d0492119420c861b0e6e4cb423b8473245647b490f84f91b951066234842f08310926035800506a60da48c780230d06092430888ab1a6e) (q (ReplayFast.packedGroup 6 0x29445f855781661b6c3db875b2309022601180050d121a0c9458075011232d46d08081237a05fc01280f50d42008c9568cb50d060204002817f01ea31940a4929100ba1194243848b1b3a366c1c285568113186c94580230c7a191c246848b0d520224293c527197d1aa6011848d014a122c23280c3017e4a2c03a800500ba1a0c21f8cbb00f60a64109817f0166325c07280f50db631ac3db81490dda04bc35482df1a5d0226011848d0916121c31e8647011232f4293c21309f5022629392e7004612340528465018602fc9458075000a01743418089042605fc01880e501ea089c2db841500d61d7414c87a91906317437781308113149c9738023091a0294232928b00ea32bc14c80888a4f008c24680a5090e119405f928b00ea001434188a71a66107c65e829d00f6149a453c023091a029423280bf000a1a0c453817f00620944506829915730a7468e4a0d870a01f41f8928b00ea01748e548a7804612340528465251601d4656829d01111dae04091bd02fe009407a86a18d42031a38ec13118dd1aa6011800500ba1a0c65d821302fe325c01880e501ea31ac0a492f7025d149e109817f1932039429346a181be06822abc3f1114e01ca2a9d1cf0d8107e601180050d0632d46a3808103f110fe01180050d0632ec0fc8d4a883f008c0028683197a35340fcd1ef02fd02960d981b7193e084c660408998aa01ae02e807d0d6a1052011c06b01a60354667802300d6034c61c402380d603540698ccf00f2008c03580ab03f2022420f8da901ae001421f8067187e1aa406a80cb014a47b46ce8d3b0ed61edc3ad838500ba01bc1ec443f83f2008c03580d50196035c04480a5083e30f46d491a11b3a17ec21781f9011236a4011806b01aa032c06b80a5187a46846ce85fb0d0601bc5a684051b4d10be6938da90d06191431e85e71b3616e45da44258bf6338220fc41f03f10cee0698cf083f301ac06a80d3199e01ac06580d3229502966b78da118fe36da044d28b00d601d606b80d319c901ae035808900ea029439b894702c208c4921407580461a0c0fc8c5300e9091e1ad8ace80eb0224052932d00ea1a0c94b8da91b46457c23b8b068487154c19d41f9811201d403580230d121a0c34280a5265a05840e2847708e607e458383770d42457c6ce835b067507e63418d5a838b355c04191e5235d05868f48d78814b49cc044c06b011202940b0894703f105860528075000a0d5c0448161051e091c94582d900f234dc1818c9d02db03bc0d6920282c3022403a928b1a9e020c8f291c8814b022403a806b004601e402e8683038a05849738c7901661b643e486fb0e361da40b68243085e31fc6d08da91b36457c6ce8c430bf64c742128013002a10ec0b582450302094c12b8c3d01c20292217c24302da01d40e2807900ba0224035816125ce31e405986d90f921da436b87c70d96008c341842f1b4236a469d8d9d010a468423d8ab9187910be121841f804631fa121c16125ce35140b092e71a8e0714044806b18f2008c34486850486154c1bb833a84874b9c03c82d905f24a820b6c075038a01e402e808900d605849738c7901661b643e4871b0df6107c0b68da10902187c2e38da682db01d401180790d060c9c434816f02da004407481810486094c12b8255251631bc6238d110c36015405d809e883f4b9c6a784810c3e171c6aa43ffa48e34fa0b0c08907fe0584011868315f10ffe044824718563472123c231011107160d781a519ad05a621d84ae811301d40358023000a1a0c6b78169038a35e41238d6702ba11f40448d430bf62ee2123c9471a4235e434486830c8a18f434383d70b72179c5da8af5045e33ec11d85fb047e35ac50691a1051107160b4833700ea01ac6b786090902315a0b4c06b00f201746af81af02d235e415080b30dba1ea43c281c51ace357c0d7802309d2156c6b841c580d605a40118c2525ce07120b4c06b00ea4a2c6b7407587fe01d20aec68323cd01d6035807502d2251c8ec862102b907e611892b282bb0574035807502d2251c8ec923913b201e40ad805d1a4207e405981b123d613e46b841f98db21f243b492b90d06457c6b5802300f217ec98e8425070212646b18d7508022d320b4c1690c4201d412392e718a201e402e81690aae06bc05986d90f921c6c37d815b03f1091e03a81690aae05a4310807518b605740b482471a7e13c46638ca683f3355c98381f8848f18846e3416980d601d40ae8d5f1ace35e42748d71035e01e402e82a1085d01d60ae800500ea0d5c0b4861b05e6312203ac15d00d6008c03c805d00ea091c973861b18f21234243848b049236e46cd8d4b01661b643e486fb0e361da420f843f0841091e0ae816980ea186c24582311a5d01d60358d670916376c03a8d2082bb01ac01186830c8a18f41eb8ad502ba251c8ec85e70c42340c690415d80d62b54011815d25ce071456b8ad502ba4b9c011806b02d105760358ad502ba01e402e8c5b048e02cc0d7871d1b51091e36d87b70eb6091a612c3d70c7a19142f386831a42340c6bc4ad582ba186a0b0c3270462349a0aec06b004605749738161128e071456a8ad7835e155a56ac02300d605749738161128e05a60e28c5100f2017405986d90f921bec38d816903f20c9c2abc6211b5107e6011807902de00441568242838b) (ReplayFast.packedGroup 6 0x4c6044802302620584973843518e205740d48613042632a20aec68322be021401180050c7a191c0ae815f19750576341915f010a001431e864705c605740e2433b80ba1b6c3db86ed0c421c7464e41c5804601740e242e38046017410981c5996247dc66280d508ee02cc36d87b70eb6071417192c6838b008c6628cb108f647fa0b0c08902621a0c8af8085000a18f4323843f02bf084c0aec17f006610e424284fa8263008c18b834702ba4b9c1ff821315ae0d1c0ae92e707fe1a0c040800502fe03d40728089265e084c989841700ba04c46dc8c9918da35340a4807b02be02cc99684e91b95057e02e91b482630d1c0ae92e707fe1a0c040800502fe03d40728089265e084c989805d00fa04c4059921f08e211cc2748ddc8263008c18b92e70d42017436d87b70dda04c42fd86a882631b6c3db86ed00ba04c20aec089087e084c3098089082e05840af815c82c30d1c62d8089082e10fc19d823b083e058423981c4883f4a54129807d0d060204002817f01ea03948de8181265e084c02e80b30dae1b6c3e387b70d961bb420f82312672022c617826f24f9107e02e8c8718be2b54690433b8dde185419d4417868e02240118317082e4b9c1ff8213265e2b5c98983ff0d060204002817f01ea039410983d7243e008c18b805d083e01f405986db0f6e1bb435087150bf604c60988c768e2b0174354c13118b91a863548ca6883f01746a68c9918da01ec0a491b6882f0d1c0448c5b0d42084c3098089068e316c3508683010200140bf80f501ca00c4109932f07ae487c20f87150ace14142b88509251a247c1f8933b1bae34dc03e84168e2b0d1c0448c5b159e1a8220fc251083d1a861eb921f0046331465e8cad0d4206a465446a180fa008c65880d5082d184e0d981a918f90d1e1a3861a887f008c3094435a68231e46a14347811212341a382130c7a191c212c48b09f50d1e011848d014a120403a848b08ca01746588cbd197e32ec149807d23c102260118317000a01743418089068e32d49568da9010205fc948803301ea31940a4842500f60a6c2fd8d9d22be10e46cd846508f6121403a8da11b460fc40da9198884b07e41a3c089000a1a0c3438347087e4b9c293842507fe124404284350872481c9a1443f868e008c00286830d4210fc042915f087232ec019817e8ddf1a0c040800502fe03d4072821300460c5c02e807d08e617ec68e8c5d1906052416f812f0dde1ea436e80b301a6333219dc023014a1a0c040800502fe03d4072821300ba355c6ee8af500f64cb437787a90dba0cec05946a18112316c1a38023000a0174341843f0826021421a8439087600d4019837d071a45f465b8cc5195a48b402083ef08ee0f843ab87590ebe1f1c3e487870e9e1a8c38a83a9074e094401183170afe01748fb8caf03c2497c00b822f05c20b6c25d91a6887f0d1c0028089087e149e34486830ed50ffe0119320868f022401183ff0a4e02941a392e72626030c04492e7084a084c34180bf000a05fc01880e5237a0604232822505b21a848f68075193a353c03d92028d4302ec0118317057e0d6430886a10bf64942350cca724c633c2308cc8324c63332212c023062e001465f8cc523da4a121a3c02307fe149c05280bf01120c5c002868318b610941a386a1042605fc01880e501ea094430885fb114e457c8f68dbc914f107c03a847d1b711a8665f847d1975149e05f8023062e0014341847f2632121465f8dc902fe17ec01882511a9d109631e83d707fe008c0028647084a47b42934425804602940448c5b017e0c5c00286830c9218f421f821302fe0c4401880e501ea094420f80d30d42109467846a18c7a19141eb85e7141a229a21fc023062e3314656923d25090ffe23280c3017e0224011800500ba1a0c06b83ff087e029458392e726261a84109817f0062039407a8227169a104c8af9267192e31ac03d814901662ed611286db05b2467a5a6d2e70046124418b848f0b9a35546f085fb1b992c1e01183ff087e02940448c5b160d10fe05f8023062e4b242748485087e17ec6dc4b0781ae119405f800500ba1a0c350821302fe00c407280f504a2107c209915f24ce34bc64b8c6b00f60b7c0a49204883f1194011831700ba107c03d80b30db61edc3768af50bf634cc64c8ad518d92bd602e8ca718ee2b5469f441f88ca02fc02e841f1a3a320c03e82df0166482492c46a181ae119405f8023062e01743418cbb198a457c9428cbd25c64be4126807d1956309c12980b3007e1104910808e87ff030c05f808900460c5c00286830d42084c0bf803101ea094498983ff044e16dc57a848515ae0fc406b8465017e0174035841f193231b403d803d0292466257ac089159e1a821ffc0bf0d0600140bf803104a203d4072821300460c5c324863d06222b3c24283ff15af06cc6538c990d5317ec64143ffa626035c2328023062e01743548a0d00f602cc36d87b70dda0ffc02e85b9194e31dc56ac2df24ad1aa61eb863d0c8a179c06b846500d634cc3548c98959f084c9844a0d9aae16e468e48a79a3a320c354c2df158d1a8606b846500460c5c02e8cc505421a8497391f7250a121405280b30db61edc3ad92be8d43008c6628317195a1aa494284850d411aa6011923c8d43008c6628cad0b720f5c31e86450bce0a8406b846500ba))) (q (ReplayFast.packedGroup 6 0x149458c130112119c05986db0f6e1c4462a822103b607841288bf680470b8c0028c03000a303c011815f0d0a1a241bb815c847b078c108415da5ce00145fd815d250e09320afc1c50262008c11e92e7000a1a0c60f815f17ed08f6943823c868f001460d423d800a08f4601433b81661b743d487850aa908f6002823d181d0c5e23884731bb9008e01182e3800a2f9a011c023038902960fc80052401008e0028c0f0046029400281f905c62fac96e800517e605840d7807901b2018423980b30db61edc3ad8005198e2f9427c921318150b8e342868900460ddc002868317d645141ad8b2a849b001460f8bf717d617ec1938ad2814b008c052808304a20794124c1f9000a49545f940a5a4ea00140528c0e83f300145fd40a5814a1204341926503f1091e36e80b283f31a14344802306ee0576002868317ee2fec5f59145064e091a052c02325ba06bc03c800517e6304c5fb8bfb00c2037423380b30dba1ea439f8327035e00145f581f906b633d416f84ed17c9008e0028be7000a300c0028c0f014a316c34486490c7a008c188815d25c64be40ce8079000a1a0c5f98be5183e2fac5f78bdd00c20b7c2398045030a03344b592230836259a0aec6490c7a008c18880a502b90906030930c8047008c0e0823d800a1a248a28c1717d631fc5fb92f9033a1bf45ee41f98d0a15e40028683228a305c6098beb0ad62bca0e2c005180505860028c1e82bf0c9c695415d800a2fdc1938160804700145f38005180601e4052802301060944013824d04a64be497181af02be059c002815d181d059e071847d018d05760028c1f08e62fcc030815c82bf01e40d780a5243e4854011808304a2009c126825325f24b8c0b3815f02ff038c23f80c682cf029431e86450bce00143418bf3183e302c8a28d02814b00145f3861b091600146018079014a4a2c0118083049a094c97c92e3242a4bb40afc005181e05760028bf318262fbc5ee829d008a1104068812da5e6023a011c6450c7a008c052815f035e06b41248d9d1a4e351c6d48c8f09f217ec2f38d9b085e16e40b28b04814b04b465a9287014904b69438248804700140ae802302be04b460186490c7a0c4419381671a66326416f8a9082cf0c9c324863d062205860028bf317ca2a3460f412d8046057c324863d02ba0c446a38d4d1a3a320c16f816107ae13a4341812d1575058634186450c7a352c2f38a0d0a5a2ada0aec075004605740afd31f0d7d057600286830c8a18f45f98c03181e307c19385fb15ee451427c85e725d6302a011c61b000a2f9c24680050262008c60b4131800a303a011c48b242a119403a802323ee05743e486d90eb21e04059852f09164854232928b000a304c6058385026215520aec4650ed21c6c37d852f000a332c6014131893e0f62044c00517d6036c6094075800a2fda011c02305320a5c69340239572351a002c005011201d4098835306ae0d6416c83030046057c919815d090a149a0afc0230262059c0444023811204c4002835705e60d4c344868506f6057c0448131000a0d5c18182d906a60d64973852700460574246873682bf0224098800506ae0c0c97382e282630224002868302be0214098817f006610e4242835306ae0d6416c815c82bf00143418131010205fc01882510262084c044815f0e6e008e03a8023062e49b42fd927082bf0224002835306ae0d6416c928702bb1a0c040800502fe03948de8181042601d40ae9263036a33a20aecc7d0356327a03ac08900ea05840ae815f02cf31c44a3415f811201d40b0815d000a0d5c18182d906a60d6497380850d0607148de817f02be149c0c080e5090e184414d873682c3001406980d7257a4cba03ac08900460c5c002868302ce4b9c1a9835706b20b6418181f900ea466c0b08081237a05fc0c080e5251618442fd873683f302240b3800506ae0c0c179835325ce1a2434281f906f61a0c1718081000a05fc07291bd0302022493d835705b20d4c1ac8023062e1a243428527251a1b4c30881a10536090411e8737120a239c945848d013a15e44819289120d0b8e1ff861b0c7a191c246842483f302240b3800506ae0bcc1a986890d0a07141bd815f8d060204002817f01ca00c48de818101120d5c18182d906a60d64973806700ba149c94686110176119403d91bf0166057c63e41c58112059c002835705e6008c65941678112192431e815d02c2084c99792cd25260da4186416181a6008c654415d8112001434186490c7a05741a9835706b20b640b08081042646f40bf830d030200c4072836904a222ac3084161811200141a98023195a0a4494e8cb082bb05740448023062e0584306873682c349cc0aec1310d060204002817f01ca00c48de81810426022402e835306ae09441ac82d9251a184403d80b30dae1b6c3e387b70e061bb40e9812f18f904c621f808900460014324863d06a60d5c1b492a706190226011800500ba1a0c0448131196a357c9568081042605fc99780310066039407a815d1b3a10e4232848708f612140fc825118a236a46d1807b036a0cec059415d804604c49568cb50d060204002817f01ea31940a480e5004a00c4044932f062e01f40ae8d2725ce351c21a85fb1b5205840b381b5250e368a0b3c05d02be02ca0b0c46508de376c6cd415f80ba2ed20aec08902ce) (q (ReplayFast.packedGroup 6 0x316e2bf860098af00741054af583a62bd40454c5580a60282629c0550421312691787588ef3017c3bc9159026d311e8d886ca988b062c0454c438caa084261fc0cf0886011c0964c3d80820fbc1ed8c398aa601ca618c563185f131c29a4c2b837203ec0bb4c298c0e1182613c0bb0c3530960458af503a9307e0d982df025d306e263855d0a69305e0688047088e023a081c1772376040c29a4c13881e1e5a607c0e30575175604e819c8b9f173c2ea865098171644328439784f61a5a1cac397072a19423b6c07b05321db2603c36917ed300e1c883cc97ff11f41f447cd84fa1f325fdc36705792fde07182be97e710041f44bef88d61d8a5f5c065037e031a5f3c5a90bed2f961b7869697c300ec1f9844700e62f7696d808c82a30154079815102412ed68d891c2969b06fc1b482f5069d2cae1b68696960f070c8a64b0586fe0f6257bc1d5011a2bd69178704860b0c1417f865095af05740b54ad58a8e0752569c2c506512b3e223808c95730b448ba874706b92ade23e84ac952319fc2fb4a8d850209fc34b436b86d60c92506c5b70be927a61b5869692d700d41e74907a5a64922482c7632385240e2b884b291cf4924985816a9157009c10548a786fe0f6a3e6c45901451f2e0df87c981e6050a143c1ad01de4922141c2870d2a0a0a3e3c38b08020f423dfc77109451ede2d483d08f6715a429046d181de069436786d124161c2409781d305b20d641a747b181c2115c05147a987160f423d2c6cf0f3f482c924439187220e3c328479d80a20a0422d80a28e271c4c8ab81368f37052c37e47978cfe17d23cac66b06210c3e3358308860f0c1c321830e8f1f03bc09b400980fa0022096c07702591e36066922280d711bc035478980f64b123c3c0d7268d1e1603e8d3a8ab711e42ad4781853a331a3bcc471241d05ee0d3817a82cf01a40b34777834e4c5a3b7c4691a291dae00291448ed3015410547678d064542039c05d00e5023e03b808e848b01ec122416b80f205aa0b7c07902dd0f7603183dc87b7018c1ed408b80ee022a211c07d08450f6603183d887c3018c1f043df80c60f7a110c061044104de02f81368267017c099413580be04d2097c05f025d108603e8420811b01dc046442780fa109a37ac7bf0de91d963df87948e471f2c39146a78f6e1a9a373c7b70dcd1d8e3e391928e9b1f1c3b3474b8e9a1d2a399c74d0e651c9e3a687268eb71e3c3c647578f1e1d923aac7b10f491d463d8879c8e871ec43b147418f621e5a318c7cd0c611cfe3e6879e8e4b1f343cd471d8e861e2238dc7430eed1c563a18754897b1ea425e47118f521e12384c7a90e111a8e3e486a28d671f243a846318f6618c225ec7790979005e35980168d5f1abc00b46ab8d56005a353c6a7002d1a8e3518016868b0c9c0d7829906891bf6077805f238d1bee02a91608863021421840a780fe029a051c07f014516be32a85ae844b019c1124433810a10ca21bc085086d08a60338228844f019c113422b80ce08aa127c083049d14de34185368a731a0c29c453b8d0614ea29ac6830a690fa603483e8828701940a140a180fe028204fc07f013d16b632a85ac8b6b19542da45b18caa16c22d9c6550b65138632b84e08d03194c3404179810205e20bbc08102ed05f6040817c8df3104c0b8425181060942377c00524951bb60a893008dbb001460b46db800a304a36cc00518151b5e0028c068da700145f946cd800a2fba35fc00517d51aa60028be48d4300145f04615800a2f72309c6030d2d1846129820a8a4f115c25745258e5e127e3d88724887f181c142442f885e06140c18eec885f3c740c48f6c884b1a741979134883b06bc20e92d303a510760d7806105be4b621a5d2110695105e2b384c70a750de63c3874086e70de4347837284871d0c3b7417187fe008c1b48ced06a505763e386f88047008c1ff40b380ee033c12d80450115008e0028c03000a303c0ae80b325ce10d4342868906ee008c03e8213000a2fec91b8be517d6017c0d9835b02e22f840738147048606f460b8471236d090e002821317ca017c36691bc82e300145fb8bfb0d121a0c343928f01ea2f74144917d04ae27a40de8525182d02ce0028c03000a303c01182130c9218f418886850d1205741bb824302b605c420e807d25ba084c0af8081000a1a0c5f98bfb246e2f945f582df03660d6c05986d70db61f1c3db87030dda05ec5f080f502fa0c6c0c091d682f7039c0a3812e82bb07140ae92e700ce008c10986890c9218f43428687082e0dd4185817b230e4b5a20bc02302b610940b8815d25ce00146078bf7082e17ec60f442582ba4b9c0118005181e2fdc20b8c1f085e038c15f85fb08e60a64002821317ca017c5f581a900fa0c4c212893b0166051c0668be1251e2f7221cc081037a05fa217c00525ce2fdc2fd84730532084c5f2805f17d606a403e8c13011202cc36c87c90e361da4212817b04a6091400a81df08462fbc220895d17b9109636e87a90e7e0a640028beb03520b6420fc3590691105e935834687ff00145ff415d838a008c10986490c7a0c440ae424d840244ea0afc05f00c232020aec15b02e2084c04080050d062fcc6078beb17ca018414e807d03520b7c0ae8c1f08e617ec5fb929525c64be41298bef17ba0334022812d08362aea0aec07d00c2) (ReplayFast.packedGroup 6 0x181c04e8288814f014c05347ad8d7a1eb434d8653065e202c41e87e28fd739dc85283ef214d1f8e0b187ad0fc6198c3d647e39002142c2f847ad8fc61af41978163017e01fc04187ad0bde181430c828905160a8c0fb802d044a1fac45e885f1182087430590b08fd71fac33887bb0f8245d49619299106244a442147ad82c602fc04280830f5a432c8808619117217ec88347ad82c602fc30c802d044a205c40c91068ecb1d943d648198c16217240bc21d215d204e2c3880d87c6178a403c66110031a6c34046bd8d7a1f8e6b788010a86153443387df10d11af635e85070fc6233235ec7e30d7a201c45a87df0a7a22a2403c7e30d7a22d42a2889c8ff317a42d646bd8a02353435e88950a7e228a35ec5010d791f8e3fc8d6f100e20342a187e3100e1f7c27e88a2901b1f7c4068163010a020c0408817047e404429690c8900f35bc40c854d11411ff68bb92a48fc715243f186bd0fbe1ff429e880c8ffb1f7c03f80810662067c083853d107e10bc89846bd8a8a14f46a68892885f1eec8ba92a48633241c0ec416390161af418c88cd02c61ff421747ff821a4aaa3fec7fd0ff335bc3fc854d10461f7c2a188248ffb1ff46b787ff0a9a150c42887df10a51ff6426802d044a0da41518c771ade354430388070ffa35543ef854f0a862232403c65d1026201c40b86710afe1eec3e087930d72165422286269aa30cbc69fc07f0036020c0168211051531de426837110e70cbc435c655107b181434b47fd907a21cc19387fc909b0cbc422c07f01060a2414186051a6520d62cb88218e821cba217c319119a213432e8c7702c6208441a86bd063223344268d6f10020cbc32e807f010600b40408793044a19c43e092c30d7210bc0fb884505120a8c1b4823510e61ff416f8d790306062477c485b8586042416948458c0a21b4456886a885f35bc400808500fe020c14182a306d220f43fe886d085e17ec31248359ade20046aa87df0a8621a20b1c319119a058c426865d106a20460fe82c324691f8e2a287e310a11ff603f80811ac621ca3f5c65d0cb6216a0b1c319119a35bc3f587fd108a34fc408883d02c635543ef8d509023020c3ff88110cba0ab433890370f8215b464c4845847e356c0fe88449ab7217432e8673108a1eec8ba92988ffb094c00d802d1ab634fc3fe820b1ae9356e12980b500fe020c0408f091ad6401412d82bb201d1ff603f808104b2095478547eb863223346b787eb0ffe1ff432e81fd119345dc94c47eb9ab61af46b785431192094c00d802d04160dbc1b282251aaa1f7c42987eb107d356e34e8253017a02d41ab82bb06ed232641e823f119120f60418d5b107a06140c48f60907b356c03f80831dc2060c78a480b817a02141ab8022863335bc18c47eb810607f46ba87eb064e4194734823120e91fae8368fbd05be417a3f1c7df0a7a214a18cc50106311f7e04280811ae10c6618c87df1b061ffc2a688508fbf1f7c40587e3021e1faa405c10b021220f23efc7df0ffa04344054d83810a360c2a6853f0a8a203460d88109b0700ac18c801b024200b411286bd10160c643f58d830396141c44a4d839ebe38147a182df04623d9c1b48f629af33d0476b81851e8535d603f808301023c148028257200d35c6260853a9adf0cc46a34d6b803600b41054d639ac60b7c7a08fad03163bda6b3c2bf050516f62de86509ac701fc0408ff91ea6062c7834d5f98860a2a6adc07f010602047848ffb03163d526a2c289016a0afa69bc5870ca134ce00d802d042122b62bf859690e701fc0408d331a6d1af643980bd0056050c456815502a6140c6a286bd1ab522b66a688ac85d319741744d339a663d9c0c48f189ab714fc4054d379a6e3ffa6abc27905751af60b1807f01023ff4786818b1ead0ba617486730d7a1f126aac02b003604a26a8c5491145353e259845e9a9b02140408d4b898e14ea6a2c02b017a35140a14d49866206726a3c07f010206726a2c07f0102054c0cc4d438316060c7894d3f84a634ee05a82ba9a6f3d640c58f0e9a67060c0c28ee69a5f07ac1134d2ba35204ba693c0530145348634586851a3b07c40f986509a2b078c1134d11992e0ccc050442788de0e141f08761084d2fce1c58bf29a1b11cc1c285b907c1342e2dc83de9a07230c93f4cff80fa11c43b14cfb819e03646f44cf7837605da67ac47d095d33c62cc8ce9a27219c2448cce910fa0e8c4484ce9874a0e7c4414ce58c4a338635c87c0987330e41ec4cdf8486005a66dc03b0882023266bc52f0841334e02a8126999f17ec2114ccd81ce03bc76c4ccb820245ea663c05f236d330e02c85a90421330602c8036997f16343348650996f16cc3018605014d1e8e24187a2996b069c9068134996706ec1a74cb189fa14141e64cab84fa32a606f80a28e93459c3a44ca7813a068264fc57d0b2d327634d8696825703d40bb41258256007409247a387260fa21eac7650f450f2e1e5802107a9326635c8626992f03840514c9380a6114c1c683cc991f1304270425f80ee01ec12f4c8b8982321e1e184e0990704ec640c66b09f50c2e335830a98ff0f0c2d94c7d8aba14da63cc58b006d31de3dd867298df047c2704c6d8b16162401b4c6b898214d2461c4c70a6d0d7e461835e84bf0abc12f4c65858a0cb262fc07d00f6316a62ec7bd0f45)))) (q (q (ReplayFast.packedGroup 6 0x16c71b85e1034e3c4c40a87d71d7e073c1bf86b48f7b485c1f0478b818602dc1f58769093a12cc75546f58ade1e2c3de86f5029e40fc0ab8e4ea07f19d43fa48998ed20fac06180b70966226281bc5870b5d40460ab8324a00319d41fd87578eae1f0a44cc49d1d5607dc1f585171e263b3c44c8e9d1ec23ef62fb85f50b0e16ca7b0c0b70bee181415d489980ce08b47404769893a0fac7b08fbd0ed222641f79000a01f01e43c650018a2e3c4c06180b700ce12cc11790b49fff04846d7c3310649226606180b700d2019c259822f21711da67de83eb0a2e3d840ab85210cae226424e8daf018602dc0348067004e3ffc1f7900118a61da419285a7065e1a5c1b884b3200f42e4802c23121b9400606180b700d212cc8454fff9f7a0fac28b8f611e26127406180b720023ef41f585171ec2055c29086571e26226424e8ffea00312cc8444fff9b5e145c06180b700ce009c6298769064a169c197869706e212cc86c823121693ff62be85949133127444c83eb018602dc03484b3223d226624e83eb018602dc1f788990966447244ccfbd1ec20fac28b8f12902b1fcc2a288990236152440a4fbd893a0fac06180b71f7a3fee2598fa88bcb45d416b45e18bca18fc2f04fbd893a0fac06180b700d23ef42598fa09f7b12741f583ef1b0a3e747de85170bed3ef60338f850b523ef27fcc7b71f7b08bc7bc4f61893a0fac06180b71ec212cc7cb4f61893a0fac28b80c3016e01a47b0852109be12cc7d9d0f91f5b0fbc8774f61893a0fac03385031ec20fbc7b190ab21de3d9e88187b7045e420a7b1c3eb1b091ede01480190f6d36a66d38da89ec3030c05b8069096643e27afc0250032064c0944f598b5236327aac0770076023436786cb24161d8c10d812e9e233c4480081891e353c460c581831e213d4e0a590509e9301a40328fb702923daa7a1c57f1e83214c33a4c87897e321a78ec27b056d3c6616f829d19693c56303809d08c51ad635a83e09e27055c26f85209e1f0e142104f0d835a46e2783c0c1004a45ea754c0c11b970d941aa431f8662046c18f4daf8186030434185670db91cae39587ba9b57140c192442f885e19d26d1c2df240936866d08de9031238e26d0c18b0306379a6c9c2050b3119e603b807d0fa237cc2298ea88a2f368c33c8dcb0cfe145c28080b700d2019c6d090a7057e364a6d0c3eb016e019c014801907e20fb473b8ea507a216a415f8daa90c719fc01280190a1e1fbc6cd8daf07e20fb43d78ea48e5b312475345179b42372c33f867900ce01940128019028a366c0838f07060e049c19b851710c621d444088390e5a4a92783c50b018219e40a28dcb0cfe019c0328881109e40b47d982df06aa41026e5c6791b46372c2858501028a009400c81271e1a3c1c72e8f09028e386a786c025028a0064093888110fe20e40868f709e13019471b4f0780d201941f88ff30296416a6d0c50f0a161f9a33cc50f1b42009400c81450cf219fc2808e11824e366a6ebc0691bae0fc41f98f9a9baf01a470983ed1c21366e0328dd698930fc41f990ec90af31240464801805200642d283d08cf3199428586788ccb199418a88008cf31a6c6d18f070d02019478483f11c6e0fb475f86790052006442b8d9b07a2137c70d8f0b828e397242bcf0900ce0fc442b8e849e1301a40388ec68d03198c3404f079e0e213a41ec83d04213c1e0a28067004a0064331850110fe20e4093810d1f1220e400c8027043a22146cd8883042208047be4f05893a1fba55cc2c315713be6159836290af127442b4c3d86fe30f277bc06900ce39f48338233213939a60338e8120d208cc84f4de18a8a22626eec82105a1215e42b821d115d375e6e88dd71c1a01946edc1471c55375e0328e4f1ba337440a5814d1e9137467b281491f65368e6e5850b1b451c4e38982209b9f009400c81269b47368c33f8d851d9e4174032814b1fe9368e06180b70966368a6e6c0651c6a396c0a38e189b97143c6d0c7ef0a0236826e4c35910c9370e1998ca69b7f45d4169488191021f9c0e888749ab7039c6634865816e0afa41dcd5b1cb91fee3fd883a905707f4100882a90672194419810d0fc936f60338db99d9e36de85f822f212536c60388e4e9b5f01a40328fdd1d4e052c8224dab9cce08b47494da980ce39dc84d823320c5369e118822f20e5368e0328fdf1d56052c8234da18a8a1fa26cec22f1d9d366e03480670b0e178a6cbc0691d4e08bc8404d9380d23a9c11890d09b1b006401382109b0b030c05b84b29abf1a4c6af4d838d8e1d741f883d9000e01ca6bcc64b0c9e07d26bad15507d135c624583e89ac7173468a4d5ba07e08c481a4d55871a10c26a8c295019e487263bd1790449239e297816e8f1f06b43c748cd89920e6432848bd852e088245cc191025522d60d98136915310a461848a1835a03bc0c1814711cd22760e8889586be19d2449c48710d30e64219486782b60caa42fc85f10ce237408689a090cf0424087892690bf23e44ad810b14c520ee3ed87e9021e1f823fdc83b0ff60434404483b8216042441d485d80ce089c01680c690a71eec3c9859490a3196c337484d897e210e3358650907f1a748ae4831874620962bf85949047131c29a87a309f520661d085948ff3161c3fc48178d1a15dc231480b8c1616142fe47e38666) (q (ReplayFast.packedGroup 6 0x3d84744c86517cb0dc45f24e8380ce08c47c24e6b818602dc7fd44eb818602dc2754e3f82da2fec23a87ed07e238fc2b58e049c7f385425085589c2b01dc03e8de308a638522acce6f00ca38040da805b0ab21b82701c67f1eed2fee3f68bfb00d2384c7d2867f00ce3e0c1f58f550bed2fee7d587ec941b08fc89546bb8d7619d244bc06900ca192c31f84fa8f5f052c06987ae8fdb1fb444b83eb141a36142848dce8fdb225c1f58029003228341e6844b02da030c05b80651f2a12cc0ac8d9b18363c1c3f6852f1ead283644b83eb018602dc27e84b2912f01a444b84df1c1a3e4c1f88f96912f0fac03388971ece3aaa44bc16d112e006401283f11c1a393c2b588b70a12049a2acc71d0ab1225e03490f900d23d3475348918c9e190c27d47af81de28323c5c8210b311bd61f580c3016e12ba0c9c0c3016e064a33cc2a304623bda1b7c1771c810c7e1b78bf685cb417c0fc42678052006432b865507a1064e22a84ae82db1bd417283eb1c0605b42b885771d5a396c76986dd182a19fc0c98e9f17ee3d845f2419380ca38d40d381570dba305406180b7004a006406c8267095e3fe475e81930f15099e33f9010832710ec0338e83052201a4762805b004e113430384591d96093c6fe846f1d22011c12b812c82db380c172905502da3b3475683ed02ae3fe475e416d85ca1bd4701905507d602dc03380650ae622441f6816d028a055c28a83ff1cee38ac5fe8ea51c9e40fc34b8f5f1c7a03bc0c98297053a0a447448ea31d26099c5fd419387da3a941f5802900320f3421d867901b6019471581a708d2331a0b6c19302da3fe4752419380ce3fe473d416d804a00640b681930f5e0c7a39ec73d00e90c7e1cb802500321b5c75f86970cfe3ffa0c9c0b70032064c75f867f0bee180c30285a7014639ac0228df482db01940b681931d7e38b472981a701b619fc234805b063e3a2c03d82970ec61b2c2fb80c3016e00a400c86030c0a169c05184331cd637d475d82590882023a18fc027049e18142fb419389be40fa0b6c02703260d1c128867f02da01d20c9c39703261a5c33f816d063d0e5e012801920c90c7e0128019004e373c09084df0666093c74541939ff23afa0b6c4690326225c82f906702da034406d8de917d20e5a0c9c46901ba05b436b84df0f6e49520b6c29700f601940128019024e048432b84df0d2e38b40c9831f1c7e0b640b65067816e0aea832c657024d417e0618029258e05c244bcff91d2d224670182e50dea4124755488b9122222c1d08896a0ab380c37a82e500d23a9c824c1572081380e37a82e51c0613f4824444d818602dc22684aea0930fbc1f9839d00d241242b88f9f21f54126034802500323d4c7d94e038dea0b941f5806900ce380c2b8904902ae145482a8f4d1ecf3d9c8554f4d87d601a403383f11e99415662490eea0930b9437a904189fa373a81fc02900320f4430183cca02f411c1f890449fc341441f890529c07380c82a8fe11ff3137c6e74fe182ae41227d5c4df1f3d380e03480250032380c88b90fb1f0f137c7a9c157024d380e7a983eb07e23e1c2bb84fd1c053e8e8868c0721b5380e70190f11f3f055c6e74f35895e180c2fb4e0381a60014033806500b600a400c83d1079a1954301843b0896115c6e7869702ae3d7c80b90ad1fc243fc79a80ef035a380a7c3c067223642f489184df0f6e08bc8484f53804a00640a287af00d201947c383f11ea63f9a7c3cf871fd2052c8294f878ae23fac0a590549ef70fac2fa46f58dea22da7bcc333104d3dde1f585f69e9b429c87e87b71b2d387631582d29c331eec8ba916a9c1f0b7c88742e59e9a0b940348e130dea386417280691c1e3e8428180691c263e946eb80671f060fac70e4f4d85ca01a47098e0f1f423e946eb80671f060fac7a685151c3b1edc70e4f4d80d2384c0328f4d1f463dac0a584fd0fd2157429f87ec9eab16a470ec22f1eed383e03482e51f4620062b88f6285cb0fac06180b705ca0fc44008fa912063eaa400c2e507d620046c283ef07e2383c7ce4e1980e21fba707ce0f1eb23de2707c067045e3e12400c3eb05ca0fbc1f888009c0711bc506c1851ea9200603384fd10023e1c7cf87b7045e3dea400c4fd00ce15c47c28ff91f390b9617287818a0e145a275c4b31c2d0b9637a8e1900ce38240328e0117be383435083eb09c613ac172855d09fa15c42b98e051c2e069c06d8dd71c3611a473788011e0e1a5c701807901de1e049018e0f05b23aa2172c3eb11663d8c70b8e1b08d2387481f8a0d0faa0b94457503f81b6381270ec0651c02069c70242e59c1a39bc0338e0900ca38045ef86a100b60b741728e1d058216f2737c0671c1202dc14e82911c1e4bec70542e5a43a485c1f0801307120e1c90182e50ed10b762dc829f243a485c1f0801307120e1c90182e505ba1da633786310f711bd62b4849d0ed21bd47b18e1691331d7490b9157243a002c92446f58ad21da424e83eb018602dc03486f509663b0a3c5c6970662048237ac769093a0fac44c878b0b721bd244cc3eb018602dc259861b1da120567ff86968f17030c05b806709663a0237ac6090a2e12743b4889907d6030c05b806900ce0064013829f0dea12cc7668e6f042217d4275859d0bcd1bd623b86090f16145c24e87690dea0fac034806700ca) (ReplayFast.packedGroup 6 0x51c60486d903aa1f5c0c58e831bed124e2b4806900ca38bc0d380e7028e492490587070de61c7460486d9018202dc012801901b607543eb81810316060c6fb8e410142027c0bc86070a461a5c2b98ec508d615521b7c06900ca38bc0818e55034e039c0a3924924161c1c1f58d851d86036c24e81d50302062c6fb80db00d2019471781a701ce051c924915700ce39f405b805b0032027c1b78e8d04d2127424a8e990faa0a44123436f81b601a40328e2f034e039c0a3924924161c1c0338e7d0182009403d8297198e124c1b781d48fe7062c3f948bb80f6078435148af80861fce066808c8faf01a40328e2f034e039c0338e7d0182016c3eb81d50e0e482c0bd8c1f05b2372c75a47d7818201a4012818106df060c1b7475783162bda25dc019004e2a3410543f78c9613821cbc66f0eae0fda081c3eb018602dc25d84b302050b76290816d897e1382081c397020601a40b68ea71d4a0fb4755416d82060e5c25d816d00d23a4416e8ec30ad622da16ec103072e375c70281570cfe0fac0b6855100d2019425d852109b613ec3338e9f1d2213ac03384751c2e0b741f6856b1cf63b042dc88ae85bb019c02d8e811da216e445787f311761f5c0e782dc9d3f030c30e4e9180d238fe7298e5907da3952702c0691d8e3afc1f68ece9beb0fb47404bdf9bf60fb46fa47e59d2e0fb474e44bb872e05b43f28bdf1c0a12ec72e4e3d8aa21fb25efc7e5072e393a3f2c7e5072e040c0b683eb00d206ac5ef83ff17fa38347538ea508ea0fb41bf8eab1aae38f46f98e83032e38fa71ec6d5018602dc02d802500ee033402386e1053a12bc751843b011a06040c28e1399ee38f26abc0691d4e11d406192ff07c216dc2dc861d1d612f7e1cb816d07d601a45ef8e131d8e15446ab4e838aee39bc34b4bdf89fa2f7a737c0c3016e11642574bdf82da15441cb8bdf07d63e7c70d85070fd939ae02d8e150dc233ec0668df09c2b0a4470a4e0188ea154406192ff07c216dc2dc8e010c3a3b5270bc0651c5a36be1f68e3297bf05b4081839717be39ac6d786970aee41246eb488b87d6222a6ebcdd71c2d39ae2a8806900ca4c125efc0250032195c7a98bde8fdb1a343f685789c2b0a5c7434e01818602dc3468579095e180c2f643f587d601943548be31c5a0fb47198e370aee19fc1fa4daf80ca38547008e3702ae38fc33f8dae9c2b11d40d5855107d639ac7418e150d261a2434a805b0032009c33f8d571bc639bc1058077019a20fc1238325063a455c0a282d902693a0e00c802704fe082a735c69507d6385433f8fbc9c2b412470d481597ca2fda3f2c39700ce39dc8248e088ab3019c5f886d307e90e5e0b6855107d601a40338559072e429c7c18d5721750fd63f68696872f156400280690fca0fd470a8577072e3e4c6c08697102a38fe01280190252145409048158032009c199820b1b2d0e5e2bb800500d2009400c83971b823e9434b81571b9e04842898dae872f15dc03483971c7e31a40028be5102938fe5fb881584623e321cbc67f000a009400c8157072e205270acf6307eb0fd41f9855902da15441f5806921f23e8488f8d578cfe055c0348065004a006409384db0bea199c27d47e58fca0fd402083f30ab2040c0b683eb018602dc034806500b6009c7d98fdd089a06d425790f7208a10ec303845908e2034c1278f33218e0a5c0968257057643423f2c5590fca02dc0348231045e437c6ab908c8fcb0fd41f9855907d619fc7b087e50fdb030c05b8f348fcb01a480244b984b6023a1fac559020605b403490ed1f360fd43f2905100d243b488a846b1f36055c0328fe7029612e23f2c069222a055c0328fe71fc215ac0a587ee87eb040c2ac806900ca3f9c828814b092243b47cd815722320fd433f87430fea1dee3e086748ab315641f7810300ca1dec7a5814b1ed11dee3bd8559028a41023bdc55907e20fbc08183eb00ca1dec0a58d851fd11dee6c290528ab30fc41f7816d02060fac06180b700d21f942ac8fb3096611d428484b88ab30fac08183ef07e215640ab85091b0a3e722acc16d07d6040c1f783f10fca11d406180b7097212cc7ce810307de0fc406180b707d605b423a87e5097212cc88e84bb8aa21fb42ac44b9836a15a428384fd0fea1fa433a87bb0ef6135c25d84b924922fee2aa871d0de51fb603480650cce13ec26d8f9e8fcb01947ed8f4b1fda19fc0ab87f50cea1eec8ba87e1254a1f922acc67f1ef5040e1f580c3016e00a400c8bfb02060f3426f85590fda0fc43d78fa88fdb0fac0148019079a137c70d47af996212b22acc3eb0052006408183cd0a0600641f5802902061fb433f83cd09b205b42a8806900ca13ec335832082071fb401280191f0e040a275c065035606d471042bd80ce3a0406d8e48820710ec0b68bfb08ea1fb41f582670aa2030405b806700b61a8471f84eb1cd606d42ac8e1b1f523e240c9844b08ae3bcc7b887af04623d747c88be5057a370c081455982da2fec3f68e3f09d615a423a8e831c2e385422b8de31c0a03342ac4e838fda0fac133867f1d060fac2fb85a91d22019c11882331ee53a460338f7f045e3dd2741c6a11d1539ae35083eb04ce01947a781930aee1a5c735831f1e8d39ae0328e0100ce08c47a244eb9c7e1fb41f584eb1cd61a841f582671b0a19fc7418f8f1d17))) (q (ReplayFast.packedGroup 6 0x107400285271d1639a2293c67f07d60fbc1f8841d000a08bc11884939d1641ea22dc3ef07e201a40338fe1206641747ac822f204d10761338dac86df0a4410dc0d9198d085e08181071b36085c10d8eab048211a408180651c56039c08381591c9e1f3c0d380db093a1e7c0328e2b034e019c73b805b004a1c1c90e81d5053a06040c18e131d45086e10b80671cee090410d8ea506fe0dbc3798f630ae2355c756436f842e040c0328e2b01ce393c0d39248843f010c03b80e7034e1fcc06686cf0d96482c3538763043e04ba10dc21b0876040c10b83eb043237cc02180651c56039c72781a70f4a1fca10dc3eb018602dc01480190f5d086606180b70a4d085e10b80d3019609041f783eb018602dc10c84af1e2e115c821421980d2085c0699016842f09041f8806900ce085c7d990ab220608bc7ac9082842f09041f783ff07d6030c05b8067042e35fc852822f046241fc86782bb17ee09e441f84b2842f0ffc1f5821704323d646d442198326099c06180b717ee12cc41f82ba842f0fac06180b70052006410b910108961eba10bc2410206019c85780651fc6039c01e805b00fa11bc1c282170dd6412c0bd81a71882086c90e421780ca3f8c03390af00b61a8c10c8217240a069c825431b834e0ade073924884ff06d4924427b84b6022a13ad11907e6447a120c36f020601a4120904504ea40f413d906704fa01a466e86d91d1109ee0348067206200f478d80cb15ee09ec367808b04a622ac117902484f72bdc03480651f6e039c0339031020e3d2401e83eb0dce482c1178111183e4094268904f20b61edc603905107e6416213ac36f0482019c0348231206109061b7806900ce019413d827f048209d40d38fc704623f4a13ac36f00d2019c803836f02060534069803d07d601a4033806507e612740ea87070dce124c15b82311f8e42cc13a90ba856f01a403290d721be3f4c13ac7b701ce1344088424184ea0dbc08180690db2041c05b80670482107415b8d81214e395462481a11b2e1e748a1895c856f107424e836f07e6090413f8103029a034c01e810707d602dc034805b0052006436880e7034e116c1b481d50e0e0adc373920b1b8604440bd84d105b20f3418d831d2232147c431445b87d6040c1b7827f083a0fcc3ed86d101ce372422d47db80d21b641f580671a5a19e485d46d180d21b640328c951fe619e633f8e8a88b70534069803d00d2069c93181d305be1c1c117910922221b9c843811109a21eda20ec27f04f60dbc081806900ce019487c90b91fde039c432835906d2383c931424184fe09ec1b78103029a034c083806900ce01943ed815908b619e485c8fef203e09041ac8369083a443a120c14d007a01940348fef00ce42e406980c1016e08bc84582b704ee4b8c1298f3b219a022c12086d1221d19e61b78103029a3904746445b804a03040bb427f84f6040c0608069004a06040c1827f02ee407a13fc02503020304081836f07e605dc0c1818100d21b6405b8067003232e4788900d202a4074050845b1d1208c4809427584f60dbc08180690db202dc00c86950d1e1a4c13a8579100206040c186791e22027c13f90151d12124a400c36f0206053413a8e4106620ccc05b88148cf31574783427584f60dbc081814d007a19e4043818b1002375c24e806700d242e47378231115609d486e467984f639546fb8103020e01a433c81991e223cec746c49d101d19e6349868f0d2a0dbc03486d90976124c5f286789cdf01a403390b9045e422a6fbc36f00d2019c0ca8df71e4e39bc1188f2e9cdf019c0348f270d261a5436c80b717ca0adc11782751e41395613d836f02060534083806900ca43e40ac8f049bef040c0c5819510020dbc0a6803d018200946eb849d02ee019c03490b9016e0ccc1988231056e43726ebc1a701a602dc612880f04a60cc440ac2b71156124a400c10300d201947ee8fef1e0212744004195818200940ca817690031a540348065004e062c4078333049e209c7e6825704b2205213dc27b034e019403481ab10023fc213dc3eb018602dc13d84b29883482c073817b04321a9a40ac69300d21b644558dcb20f11fb607387768cf302dc78e44938cf201a46eb427b86de040c0a6810707d602dc034801918821c1c3f68493102a1a5468884571bee1f6c04f851f04f609fc7de867921bd37de05b80690032009c6e182bb041637da40ac14d00d2019c03288151f8e039c3cf481580d21b641f5822f1d0601a400c8027188634223f6c36f02060534083881503421fb4720c5090fb520561b7810301a600f4382922f07d6030c05b8af7102a05a40464df78cf2375e77b822f20f122ae00c88aa9b9702dc5f282b6902b1a4c34a80690db2019c7998f27046220547974af7818201a4012818115ed31062b4836f0206053406980c100d200940ea818109262bde0bb8f108fdb01a4081836f0926062c79983eb15ee3cf42b8867f0fd92bde0348c410db21f5e2bb86968927060c0c080c1016e009400c80a1089e124c3eb8c1b02f11f5e03486d907d632e47414493816e060400c809f030603040348067004a09fc0bb9009045e40321b7c0690db2040c1f580b700ca30247538e2f01ce39540a381a72492482c383836f09263b0c3eb80cd01b237dc74c8e831cde2f9478e47d78ad201a40328e2f034e) (q (ReplayFast.packedGroup 6 0xfc46f4845300ce39241f58e5d0cfe12442fb84b5002d066612080ab042e0664226836e88a33a14750822d1ce10dbe1f883eb0052006435f8e5d0cfe11441e785a506dd114624884b508a11136120821703320fc422683c31cba19fc228c3f11eee3972226c3eb089a00a406192c70482085c055819900320f3c280836f87e20fac13380671c9239742d482bd06de391a226c0c30052114421942bd97ca0c920ccc08707e20fac13380c300ce00a40cc92c7057a19fc3db8e491c8e3a2c1b7c22d1c990af61f88e5c843f19fc72e419987d612440148019079a40fc22f40ab8482040c10b845b0156066410f846909221f4c1f5826700ce0dbc15e8e7f1d0a127403e867f089a3a2c73a444d80ce39240d3814501ce00949248cc724160a4c3838e7903aa06040c18cf71c750dbe28482410206085c22d80ab0332087c234814501ce016c281850f002e069c06d849d24921f54459920b1e32331c383829103b20c6635b8674802f0fac23480e70186016c72b8e5d00fa0e143db8e470092077400b92ff1a1a0f846838e5e843f124c3e983eb04ce396410f8e9d0cf23b3a10fcec908de01f40338e81028a15620ccc0ab07d600a400c81990a060f320ccc3eb015600a406192c704ce085c2288e890156114c1f5819908b6019c10f80771bf637b46f8849d1bfe1f5428a87b7045a37aa10fc0ab08a610ec1f5819908b60904081821f1cb239346f484691cba037418c81b5035a396c71c85311e0d0c6602180671c920a4402d812d04b63d64723421f8156114c21d83eb0332116c0a2810301ce0904033821f1bf637b46f8846906dd087e0d381450206039c10f419988961a9a055c45b020609043e78319033202ac7b1421f83161e9445740ab828a1f4422680e70ad215c428f837f00961bd40d3843b089e087c05584750eae37f210fc06700b61a8c73a821f1be11a8e0d380e700ce03643ab8ded0fda37f228fc1a700ce39ec74b8ebd0522036423a8cc6889b039c1f580b700ce00645f48e491c9a0a442268d850ae2396c0da8475198e33ec2278d10889b113401480c3258e02dc3f241998482116c18c87d10f9e051408180e700ce016c0cc851f08de0e143518e7b1ca63a5c7598291034e03646d146a381ce019c02d804b0dfa39247268e51052206cc60f82df240a1bac67d86a31176077472592f11c8d1bf602580e700ce016c0d386fd1d2a39d460f82df053a1bac90286a3117603340ee8e871be24bc473246fd81ce019c2ac8e790526086a2acc0e706dd147e1f58e571d363adc0d380d906b6241c0ec85691b090666120845b06321f443e781450206039c033805b004e066472b8e7f1d763a6c0d3837f009603643cf922f0d4622ec0ee8e8f1cda093c129826f188a37e20ccc2170fa6090422d83190fa21f3c0a2810301ce030402d846f070a147c347869306ca06640ca855900960d3c16c84bb10021bac0bd86fd1c712006033805b0d46200440281e103be3982402c0671ce607747314801804e09ce139824e8ab311bc07380670ab10dbe0d3836e83331a543e8814501ce0fac06180b700ce118425685710a2a06642acce7b1d2e0a44729821b834e086a0ccc69508c203040128019004e222c0cc8f070a6a05dc3258333041616ca0ccc1071b420664404839f1009147e12082170fa6116c18c87d10f9e051408183eb018602dc40084b30fa61f440a285710aee145428f8559034e06d472d4559902a1a5c1f580270dea10ec614824f0ab2397471e8e5a8ab3019c43185591d09218e1c2846f00b6087c7358e011bf920563488655180a1184445480188de039c1f580671ec615c47418c1517d22fc45fc87ed836a0dba3e9c0c124f2008a3e8c0c3005201f43e892c702611f463f687db00fa0fac06180b70fa2113c6068e8309651f463ed83eb018602dc25687d10a2a3a0c3e9839f18091fb63ed807d00ee0fac06180b717b618546fc844d0fcb1f5c25947db80f201dc03d80c1004a009c3ed8de71bde093c19981768fb701e403e80b700320654688844f1c851e7e37592488633090422d87cf0fca3a4406c81a7028a040c07387ed0f3e127418c479f8f3e3a4406c81a7028a039c06080250fb6307c905870703a606040c181771c891f6e74881451d72069c07389070fb6074a3f6c45b0f9e090415987e48fb700940c0818319ee39123e7c45b042e0514120810307d6124c7488e05034e19fc7b0906710ca3ef4129835904ee2f7c021818b0f5f033457a479f80ce37d473d46e7a0be030c05b867f17ee3d8425985f70576195441f46d1a0be0fac5f48e5d0cfe2fdc7b08be48d4f030c05b8029003212b428a83cc8a4f069c073852724161c1c0ea81d903160d645fb8f2c8c2315a40d380d3000a02dc00c82190a4e482c38381d503b208bc0c08359013e0afc6b08a8d20ed149e13f8c1f1f45116e22d849387d614246c2445b84820fc41f78103000a085c1f58067083a116c2938493217e42d433f8e8b1eb239a2249c3eb07de0fc420e82310c221a9c33f8005045e124a353c3f11b79184611883eb07de0fc420e8005016e184488e879d21c209dc6e5461187d60fbc1f8841d000a19fc7ac8e8b04624362293c3ef07e2149c3088f391eb23cfa308c18b01a600f400c80270fda1bac91786110115149e1f880671b6e19fc1f583ef07e2) (ReplayFast.packedGroup 6 0x1a0c03e8cbd22be32ec03d8caf25ce32b46268cc50c8a18f435642e58d0605f401991bb018a49fc0dd80228053009c1288025018245f48fb80650d520b8c07780690db200a434180c324fe04c423782e500ce1b4c14881ad004648dc92683568dcf17040b446e5868610cc260838d09c11b4603c807b18c91ab62dc85e7117d098610282608d4f08042cb46a380620074108467ba53600040078c388cf3078c1144611801e0f622bbcc5d0ce5156632685e28a4f189c28fcce10ce9143e8d4807287bb0dfc1ee44eb890e187a25dc48d0927070c2b3445b83c222f2226c53f0a9a152c4c8427587e209d2210cb5d0c162d8220ec6690b0e17721fac7650c490dbe13285a904f707941074273898214da138c1bd025509b6068846d0259099e32883910483163c01b421f870210f421042198b8a35c210bc5a900b2083c2fb826d04e219ec34b41dd890a14c42b3419981f649ba0cac6670bb905a631f86370c8a192c081d179044d02ae1bf8469182e1b3c02dd21707b1012632d857d10a619c200bc065002e085c1208169009238841f580c3016e12cc1f583ef04ce0fc403286a900ce02ac7e48ff51eb219fc7458fbf045a3f52024c16900ca005c354821704820fac033804907de0fc41338d851f923fd433f8e8b04623f52024c103002e019402d8de5031601240b4810707d6030c05b81a11d1a12cc719405b802e01945f181690d52085c120810307d63d8c0558e331e12127433f8e8b1c52065402d818d101d0656784806500ce38941f5802900320f3c2d48193845a388a02dc01700ca0fac5f1821702d23d8c7198f090cfe1aa47458e29093a02741568826809305a400b824107d6030c05b8049073a0fbc2598e16809305a403280170482040c1f580c3016e019c02d80270326389471082731c5a012471984ad043210ec2258de51c62010c23783850fe61b2c3a684210a463c1c70f878d052e09447134049802e01940338e25042e090408184691e12127406d8f591c4601240ee81991c520a4410f8de5032a0dbc70f83330306203a10fc49d0206062c12d8f791d190666349869500ca1aa4744419380ca019c1f88f630156087c7fa4169802e085c120810307d6066413d83ef02d21a541fa416984ce00f42b885770ad2019435480c3016e1a5c74181931f6a3fac77f80d3029a06ac0b4875684cf01941338c9087eb15c41f5806700ca0fd420e81ab1fee3f2c37382311fad1076032806708390fd603283eb00ce0fd420ecfaf1f721b9c1188fb087eb0fbc1f5806700ca0fd420e8fc51fda1b9c1188fd0883b019403382191e063bec37382311df90fd60a680d30d2600f42b480650d52019c0c58757184a10ec1298dcb11560fd411882331f750fd61f78065005200646588fd084f706642b88065002e1aa410b824102060fac5f18e211c6a13ac1fa87d7083a1f6c13d8de4883b11d403280b70032086468881951c5a10ec2278e1f06fe38c407481830a5e10848e2816a84f7019400b81990482085c2b88e3509d611d4710810307d6010c066818b1c6e01940338e2500b61b9c714829125de48bc13d808b1c46094c45543f587d61a540c983f486df09cc05b806500b600640ca80a31c3e114c0748e311c420e140d286ac84e70194013807b00ee389c1398de48333005c0cc80651e120904055836f1eb2388a1b7c065002e06641f582170d52090405582671e1219fc284836f1c52019c1168e2483330fac12080170156019410b806707e23fd47e4867f083a14543db8198883b005c120806507e23fd41f580ab04ce1aa410b841d06de3f5220ec01700ca09041f8806704623f2210fcfc91eb206661178fbe8157019470b83ef07e23fa200bc217048206641f783f1002e087c88e867f07d6107403390b5000a02ac11890d906df3d8415e421f87d6030c05b84b3020606640a4824107de005c073821707d6019c2b485770ae2087c0d380d306de42dc11886110a4d0dbe2b481030332052412080ab01ce11d413f84fd0de61fa438e836e843f019c81790570dce08c481d4199802e02ac08180e7042e090408383eb08b6051c35f821f0332124c2bb85711cb62fa436888971c9a397471e844d0bee12ec2d9444d97d21132249c103002e116c0a38e90889b37a467d84928333041c1f5821f05b9005e055821702060e7400b81990cfe11340a387f52002085c0cc867f0156040c2268147034e039c1f5803d0a1e148426892490dd61b940c681108a1f15a422680d30206085c0cc867f0156051c0d380e72492482c38381d906b20c92226c217033202ac0818241002e1fdc33f83eb04ce039c08380c3016e019c0a48e491cb2064c10c86e71bd2393467d84930a4212b41e1822d0899124e0338e49052201dc35f87d70ae237340da847524060b6416f8ea91ca10666081819908b6052472e445b81561fda1b7c53f0aa906660558103028e1fda00bc0ab020600a400c8017028e12743f78cb10156040c00b8147093a036c0d380e703320f0c924920b0e0e07540c087fa8333040c00b814701560fac24e87ef0052006427e83d0802f09041f883eb04ce02ac0818217020e005c35f8e5d0cfe3a2c2908e4d0332321c1b7444d9b1a391a1b7c24107e2085c7018e5c8333019c724802900320f3c2d4822d1c8d005e0cc8241042e040c01480191962)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c2a6d3cebd1cce369c8314efd83fa08d2720c1fd253136367208d8c9def0b2c77b47b180a61ec277dc2f10ca13b2e27984e70ca13af67658ebc9def0b3401b4ed1864a0ffa766c5450a8e2dc2765c233045a39da764ceaf21aa3b1611890ae8f2b19ac26582cd0ca112ee25d856703821e52761caf12532299a760c09d08bd320e64185209d7b426c6d38e929d770b3c1c8467b80c619ea75bc057024d3ab60b9853a81f3050464040f781ee03e43284ea989920e6a74fc2c505862a2274ec091033931f60ba84cf18f92ae619c8ab89b53368c6d44e9b840a20d274cc6670bbd1e2e3c582d09c5b3fa471683f11fcd206651d857f10313a5e52e854114d53a5611d84130c013a462bf85fc9a37121c68d4e8f8a7e29aa746c2051d172b3c3168e7e9d130e941d18b40995b394c6564e878a8e296a742c6670ca209062c682409d070ec42704da18afe368273fc77b0b2d39e6264858d19892efe5df8545173d1d3696084a2832b19340ca46cb8e9a1b2a3bdc7410ef539ce73986748ed319743b44e758cde39ce89c88ac975b14fc5d64a0b941614fc50143f587ea22b26c6cd8d173539be04c81a09a37021468d4e6d8a8a2e72612c2c3184939ae2a28a669cd3056c0cd4e6384022732500c545140117fe2bf85fe9bbb08046ee4e5f9cbe22b2730c60b14f5397e3938798971b151429e8b8c9bbb344441088ac98833774456465f8b0a197c305821d0b7512962528c409cb7066c0ce8e59809e049a72bc2b30a4d3956209917e9ca712141a14e51855a18923fac2ad0fe9392e23d83429c8b126c534c2ad0a4d297e53485450a7a297a721c053033d390629e8545172138f615786249c772e6c2a58b7e978b182c5e24e358d1a0dea719c5450a8e294a718ca610a96295a5cccb990a8a151c5b74b999732152c5be4e2b890a10ca406c6671019389e2c385b094d329a45304d9782761e5269bc01f006a0f325b3cd9716ce151c29e8b64968b195469b4b3d967a151c5a24baf8a7e151455a48278c0602644134b8f8c06008404c83c719711aee5d78b8e89af1aec26b42e7858619741734a698a7e29a25d7c5450a7e2eba5c7cb8f1731388e155835c9653151429f8b289a9f01fc04280b5017e353a3f3c0170fcd18be31792aa971f14f45c74c998cde32643e04e198cba196c5634ded893612745244a5594aa37b270bc5850c1617fa52ac5470a7a2952656d15f068632b427d4aa38a8e14f45514cb9997211826fccdf91415384e1cd80369c1f151c5c44e05878637fe1c68432896f12dc3178dfe9c0707f41684b8b8b16161c6ba4af78c062bda5b3cb8b0a822d9a700c107255537fe8b984e09bfb2ad42a08aa49bf7454c1054df98a8227ea6fbc1fd1a2137d61c6843691cf239c33a4df386420dd26f8c6690b1e19426f7cdef175e150c4d94def8a7a15244d54ded94ae15045344deb9bd625642a18a689bd714f42a4895696eb37ac29e854716e937ae5bf854117612c465888b130a822ca2588c53d0a8e2c426f4c057079d379e3338266906b20d416b4de59bca26664cc8547136537962a7854916f9375e6eb85470a9226526ebcb770a9e26ba6e6cdcd16fe153c4da4dcd8a8e15244cd4dcb9782151c5c14dc99b92295c2a789589b93151c2a489529b7b13046dbc05900aa13826d4cb910a822dc2555caab0a7a2ab2500ca010a7a280a35bc6b70ce133a667488249b4714fc2a58b748ed30b0c3b44da183fe44ea6cbc53f0a9615145b94d8d8a7e36162a28bb09b07042c47d4d5f8a8a25a2392c7250f7131e62da85af078e31e269bc66b1a6d1cae39591309aaf07340e488f69aa30814688c2c305a1342e6858d11131e151c4cf4d118a92153c5b34d0b8a9615142a689929a0f0a8c142439987321642681c47b086533ee1c9848308651cae161872a99c3161c662c6670ca132f623d84b2997707340e4892e997349fc23d8462900320044c04cb5865e225a443c017110d21d600b8874995f3ef42da4cad818a050a64ec03104a12d760628b5c9923041c9524c5d82b63192626c0330042049a622c49d0c45310625480c6984b04341694c079e2a0a8c24885268d33194c34c869697c30e6493f4bdf8cce179a5d2c48716b92d861cc838d0b5907ce0f981e50b5d2d76128803524fd15de32d857710152bde1dc87f895eb06e407d8178959f1cac33a495d8afe1a9a483c10f021a238a473c5e50f7522fe265865087ab15fc1ea8830917b04fc45dc4cb02091d263a483629167008410848af8c661a5a455c02704a1225e3298c9c87ab0f54300488b8c162e9243fc05908c50eee1dd846290c71ccc16948539c3244c21afc35f226121361e38839841216ca413c3c708c5205602f8cb4901f043408788da900b005c41c48018396244a3fdc01710fd1fd624e86268fe7074446847ef880a179c2f747ed8172094401881768fcb00a4744476d835e1db23edc4871a051f563488d5e8fa7035c6c147d180ee35423bcc1b50ef101ae06b806a84eb124413a44b9808a12e23e7c1b111cd1f3632b884c8f6f11dc68547a581a22b3a3cfc0e319e91e360218c448f1303445f0478585321e223b3c46f0f09156e0db855a86df01641b7421f88ce087a0eec1bd03b91d9602187f286ab070c1aa475781c2344237ec0e10f9905ee02f817a8deb00143b346ad80f2) (q (ReplayFast.packedGroup 6 0x170c2de508b8802086227bc4ef09ca194227ac4f509ee45e249fd131158924a60699244920f143419248eb920e24a2467c8cf11d62514086893e91d7042408589c4919f23ac467810f11c93e9e8458fa708863bba845c447087a3bb2641c68b0ca6195c31c8579190530366029007181908f632a823ca11348943c2508780b20f4a841c653064a30da803c0530caa195c803507b80ae04a2803c38d200d41de329832518c141d66978d15051541b6329832517f941ae00983d89b074214857822f1d5d241e4838d8312bd419e51689d5040a2af2832c10102ed417e5598af106722c9a82dc3f107da3afa662c4bf1989223e301888e914744c48b4912a911f0f0c7a7488d9146223c29e888c914715042a388a2882f1a0c05f80bd010a020420b50558c0e44fa829c65520a3181441f4d4fa42e3e3a458c6031a9e0ee47a745598c861562452c8b10a7a2292827c18503a9412626f83d0a0874bfc7e2504187a6104263cc60318f140fe01a8033059d40f630185ac87ef0f0c1fb8c7e90c7209467487990c56218a81dc28b206322ac24b4f478066133429d8f470a6940be353894ea04f2c742a4897a95e715242a289a092e725cc579854912e125ce2a1853d12e54096214855f0a6920e630283c91071407e14580df014140762c5820718fd0e961d28824a037306480d8dd28f530fc41f987a91b81406e1f88dc0a02f035c61e47d5805a020c00d807f0faa1af280ac0d701aa35b2099c0e70265404e53681ff138d404610081fd142518b631682d0a01b195432985f68aa7154c7c75009889e038423d84ae8f5336cc02c87a88e9f473c3a7500788a60f4a802c45718a9400606b8c388f53195432b87a89fff19a41884ffb858a3fe611f832c9fef3a645ef83e30bed341e19c912b06ba08ec6834e5f9cbe09727bdc2a31ef53fce32b913e9fe314ec13885349fd719442f391791fd525ae00f896a9fd70bf41124fe984023a2a7f3c6050b5d3f7624c86269fb70ab424c852688a311447ed8231045e41f27edd06b0466428253cc05d1fb519f63448687050a1cf21b5c67d06d528de4e48a37047e29e27edc05f00c638ba710c1ad034a38827ebc56b03ad3f5602e80d5051e091a7e9c6950339314e0f18c529fa3195c7e6c6830d2d325e0288c969f973c1c1c680229f93180c2da4fc7834a06ac0d4901a9f8b06a406d86e094eb07f40ff8a749f7f00fc0394fbb98ae04827dbc03102413ed6077816a9f6712142988d54910b069c0a588849f630b941714faf853a1d8a1edc38508de0f6a7d5c03b00e53e9605c80c5095d3e8e0bb8ebb803a3aea195c2c906553d1e0de81769c533d1c7148e0a9d7700cc1e74715806a00cc75d46d58e2a1b5246fc9b111be07444c14fa183d60892224c44904c53e7e7cf8b311232072c4c44f9f9f3e26d40e489329f3f07440e688e29c570e3471542eb80be01841754f9d869a0dca7bdc57f0e821d547bd85969f37016478b4f958b7243f279fc03d01d2060c069816b1e7e01ca7c9c1b5056d3e3e237838507b13e3607481a502d504de0da8136988f1d94623817a9f13038423d844f014200842184f47829a052c7a34f87877a18143fc4e0186724a8a433c2c910cd227e087916a910b034c0e9925300e5220e1f7911c90fb227c43e866309fe221a43ec89f0cce005c43e84ff110921f6335889f1f0e005c32c84ff109e0b0c43e8e0102d921f600b84ff116e220c2a3887c91070e7400b83c30092220a7c3c4ff100920262a488089137151444d489f913e3e162a288b69e1705247854f838c9a18fc1864f7b8bfe07dc11d82849ef3080473f4f698c0a0fdc2d94f679a3a094218dc14706353d8e04e8c289e771a742bc484d8c0e213263fc60318fd12e606784b88f1b03343c64dc78c0a3cea39bc6831b8e1cdc8af8022842f102c10b4f1980c23c627b0c05f2409226602f889898730fcc02080728fa7052c3e983f122ae1ddc009800318713d7e03c8f0c8e931d249524f5d856a031a7acd1651d6d3d5e02b83cc9eab04249554f5384a20a2a7a7c07f010a11827a6c081010a14ea7a5c7a317fe11727a4c13f06193d162da85af0b120f32714c14d028e38a279fd1db0d85175e2eb865098630cc40d0435383860d4a59fc5350a7630c40de80c6967b2cf42a2854b167d3cf633485e2898b1304262917a9e77162c10385ae83e707cc1284f398342067407a8cd2822705d4089819e9e6b0b348bd4b3b9a9a3c0c01b4acb95962cea12ec23f04b9376e2ae88c29ba337447278ddb1c19379e25f8de69e4f07e479386149d9b0ed426184e095bb2b74579854115bd2b7629e854715b922fe33388be9c773b3471d4f33a2f6067278bc0851e2d210e34188428e7b07e4011873d0d993cbe4f3854513d53cb62a38b0e8c0328e453d8a7d139a161411f86009b2f0c246cb832490873bdc3a2c4c7108514e634b87450339105e20b85389e4f468c927825700e91e9602387a49e4306e407d81429e3b06ec8bd4c578062315a78dc029033a06840408f0901ea49ec02b80231e2f0e3401b4f11886e16241c685b28e7b468c39e42458bf60912784c03500621a0c8bd91ad018a3c1e963802295972c2c19c8aca9e07133c0ba8f031e0b38ac29d4f038a6a14dc219817522a93c060b985369dff19a477b86509d7b00f40394e6783a2) (ReplayFast.packedGroup 6 0x3bac2e790fb1ae104e6012802b001e03248a580c709023bba00ac0fb1db21dbc76f80250056003c77a80150192452c0638eef08fa11fc23d8eeb1de23bb4297813885b7094477041399a1a1c442ad40159dea03ec76c81af0ede3b7c03080790e261c7c64e92af243a1ac490b813909e23bac2dc87b707c200541c4838704420b8416d8ee50c62378c3dc80710cde3bcc33f89368e3f199c77a80fb1db206bc3b78edf00c203fc07e801d0062308c61086510b0e094477081e1064e1c7c3c28253041e3b740ff8b02993b03f407d847908ee3bc48b18eea8e3f01e438980e50e3e489437f92ef02de11dc23985231dd6457c776476fa19a1dba2edc5d30bb6194260fc031044d1dbe01882248e271c4c01882250e261dbc77a82a111311dbe38980312222089a2ebc5d10bad1c4e76f8297193a3b82379c1b721220bd477340078366052c003910d0dcf452c6118c2100e60fc47758ef30dce13da003c1b300be452c0008007000600fc0978edd0de6482c68a92ff0b6e1dbc77585d91dea11b4150921c8aaf3b9c0d48eda8a1f128c21d8245228d107e8a584911dda3e9c23384a2848b148c2aa4137826e06ac76d413787e2452c23b8063053601ec12386e122ae4bfc122841f0b723b7c11582d922323b5c8358136883f01ec14d847700c6452c2ab424580c6452c37092ff223506ee14d8244830f16dc0c38edf04560afc15d832f20ea18142f783151dc9061e2db85b91dea123430e400f9bc6143c1f581871dde452c8768eeb001e3b7c06283f31dd23bcc5f984e90b6e17142788ef11dea3b5c20f9139053e1c4c7af8ee703763b62287c1871dde143c2358ef121da13a4775450f8a1e378a3cbc29d0e25143e76d81871dde452c0078edf0f2e01e4000800b1db206e40dd8ed71dce052c2878c1e8f2f3bcc8768eeb227e3bd42e28ee5080e1e5a89fc1871dde452c8768eeb001e3b7c03081a322720a7c90e86c500e6000c663913ea297035c6f15143880e3bca876c00f1dbe43b476b81bf1dce0a740d181b91db201e40c38eef1db6036c0308de307e211a490e9217018a450a8a2c3ed1609450e1ef87b7229543b60c38eef1db6036c2348ccd8fa6378a0c3c1871bc5107e23a841f1dd5061e0c38ee7037e06ec76d8ed7199a43b48ab8776a1db3bcc0c38ee703863bc487681bf1dae06ec6668edb01a645448a18eeb083e3b6403c800f1dbe01840d1822f1dba4514123441f88f211c477a841f1dd945160078edf052e0a448a25143830e3b9c0dd8ed900f23b6c06981c31de206fc76b90ed001e3b7c23a82311e1a3b8c14b8ee1045e450c76e515187d6102c77480410a1e09fa20fc39304310c7e1188ede830f107c76b8edb01a606e476c807903823bc40078edf053a3bcc03081a3018a02e46118c21081e3b94259856909e23bac23a82470e120c7c771835b030e075a18fc40f1f4a031405c84b3063e0aec30387d6883f107c8a6c14b1db5107e0078edf05be068c09a800f1dbe0b7c14e81a30de20de41188ee3083e2fda8a5c5b70c3a3bd28a2cee11dc6450e1328c0ea27f13c476b50ed837e436676d814b1dad432622584ae994703546f14899a18e3b9a0edd0d9027b1734113400f801e378c89c8ca31de901be23b8ef4801f378c0078d1504563b748768ed71dca0bcc037400f9de6378c02e81a3017216dc2e385cd0b963bd47758477001e3b5c0df81b91dce3b6476d82a100f2034c61e92ef1dd2489409e82251f42076c770878504a60ab415d8ee2827b030405e8c231842088c8768301027a330476e400f9de6171c77a85cd1dd611dc6f1800f1bc602e411281e31dba08cc77182bf1bc63b941198ee306d201be44c8eda801f3bac77a85b703460b6409a86f325fe0f7c1f0806f001e004c7b082a1053643247734ca399463bca89dc6f325fe0f7a388c7110eb944e676d8ef3184630840a58ed71dca44e476f82f9045608942e584e722f144e689c814b1dae13c477580d3034601740df8ee7054206e476c8079243a485c03887b6a27311dc23c8eeb226f13a4778513589e23baa44ccef31bc6034c77381a3017201746118c2111320b648c482251f4208ac7728edd003e00d40f781ed1dc216dc2e685cb0b8e08cc3288eeb1dea3b8c23b90ef187a1b147748fbf07d60fc477784d917ee0c7c1e68371226e0aea44ccef31bc6034c7738c231842328c77a82a111323bac2e682271a5e3b8427a807b1de211e440a489983460a8423b8899102a01ec0078ee107c216dc697512b9bc64624850512984ca0aea891c2d9044943268648ee0a23b0a4c1508ee31dea038c2409342a23716dc8c251199a2a08ac8768edc8847119c1c08422a22f0e541f45115864e05ba389c1b300be0b7c006921d240649740088220801b002c00687128f1f08848d5878ea223171c779510da3524b2a87fd0dd1bc543ee2018eeea1ef06040bb50f183520a4c3b150ef80f60a6490e50ed845e438677282f91dbd33061c88cc0a1bf477c0ec50dd84663b8a86dc3691dc9422614c817725de422476c50d99842308c0f781ed09ed435e1f88de2a19b0be477250cb88ee0f7a864cfa1218f0bcc7724cb385b232cc76c50bd8462378a85dc53122bd42de8488ee4a14308cc76e509f82aa3b92848d0911db542763108ef4a123069476c81551e41423613b87b08b7b))) (q (ReplayFast.packedGroup 6 0x4dc23382e0826f0b6c0dd81871dc20a5c03d8de31dca05bc777914b1dc60594034813700ba003c90e925d08b60b6415f8163018d0b863be8eec85b73b9477192fb0aad06ee0c38ee103c20a5c6f18ee502de3bbc8a58ee302ca017423284890906122c7788eed1dea06ec37981b51dad06ee03d92af0e4206ea0c3cde3045e14b20b7cee3057e3bcc0b2847d080a30846118279057505967798c231842061c0b7816484f312bc21284b284d7102c8644165830e3bac09b800f1dde0b6c77681651dc2020c24b93431dbe0de40328ed71bc609e4035829d04d509e60d38eda82cb3bac09b8de31dde0b6c77684150ebe1ac415f81651dbe0a5c22d827900d60b6485b8ed682cb3bac09b8de31dde0b6c77684150eb21ba40c38ef3001e0b849a18ef501020a6c2fd87671db201ac0b2886c85b73bbc16d82be86f3003c432849685b7061c007808526863b7c7758137018e009c0328ed705b609e62348de32296017477283691dce155c16f90ef24ba116a135d0db1dcd08767d091890515077e0038eda830f0aec2328de300ba00340078253030e1a5415f826b04f23b8476e807b03be3b941b48edb03423b9c06981a92111061e15f8c2318422f947724137857e3bcc0c38137080e3baa09bc1371dbe16dc10e4187826e3b7c2db81871dd608762dc86171de9061e2db81371dbe156c777800f0f46061c244821d09163bd210ecef11dda119c03e914b06b2378c02e829f21b63b9c0db92af06f208741a4418780d2061c063455b8b6e3bcc007817f1dea16e4775847d02ce10140c3c02f07d104de2db8ef31a2a34bc09b8eef17ee0aec197828b0c0a103c2f841378b6e3bcc6978ee10c2e3bd40ed8eeb1bc604dc0c38ef08a5b3b8c8948edc89f30a5490e41bb8576094c0dd44f588d20fb445343e18546078c87f8edc83b7076c7794387925243dc76c434584563b6c0718eef000f3b9416c82f905e60bbc76b80071dcd0c9e2e28618863f05540a184e709e63bea0bfcde302fe3b8c77984810dbe0c7a170c5c710b908a61c5908a82ff3bcc2408c231842038c0b7c40f095e3b940718bf717ca181c15d4139835633fa057c0e3250500b66f1802d02723b8c0338edf1dca02dc610822f1dba0aec13c87e4805b00b4007817f015d00b6006802d003600bc0428eed1de611bc77585c5080a35d209cc067063d02be6f18ee304623b7c0b78ee7225615c416c8edb06b6378c0578465001e308c6108567027219ac2638ed9259645e43788379068a0b6a09ccc23184204e20b7cde30462005476f413983ba3bb42378eeb0bb213d41134015801e431c1ab400d80660c9c775816f1db20034232847508de3bc4776853124fd00360068ef1027205bc76c83271dd6005476b802504523b8c21c8eef199a3b6a114c34f04520c9c77580151dae03940188de307e2307c2db83df0eba455c11282d9116a2262114c00d1de204e400a8ed71dde3b6c0d38de302960034778816f1db20c9c77580151dae1c4c0728cc70cf601f41f78eed1dd214c48a04139804a00ac00780c92296031c23f8eee801b00c40068edf2246003476f80151dae06d438980e50272480c03d92e71dc104e601882290b6e089a006c0151dae13e41938eeb02723bd42dc80151dae06d438980e504520034901413985c204e476d42e1806201ec16d41398272005476b81b50e260394663814b1bc505be170816f1dc50b861708ef5002a3b5c03c83271dd61c4c012802b001e04e41c380c701c6378c76d8eef029611a4786438785c23bd400a8ed7035a01e41938eeb00be1c4c232848709021b847768eef25fe0e1486b83d882df05bc1a7d0bd1dbd0b861938eeb02de3b7c2dc80151dae003c1708387194608a477182df1dce0d3c772438782de3b7c1c380151dae05bc76f83e11dca0b7c77382e1001e0d3a1f0c32707c23baa170c3271dd611dc0b78edf0b72005476b81ad00f21c4c07282d9240608a61938eeb002a3b5c07280250056003c064914b018e3bbc23f847b1de21de4776416f82b60b8400a803102de08a2170c2e11bc6034c76d42e19de6171c17083271dd63bd41f0c477002a3b5c03c81ad01ca1c4c9014327802a3b5c19383e11dbe13e677282df1dce0b6400790bd1dc60d3e1b4834e87c30b84193c0151dae1c4c072832708ca1224241847d1de23bb477781b500fa452c90143279bc60c9c77180332286132c1f480151dae13a4778914d1946005476b8713184630841188edf0bb617640808ef51db211e47af4327864e3bbc015800f02cd0c9e89b914b0066450c1f485b70996005476b871301ca308c61081b508d6480c03c800d1db23b7c08085da85c300c4891416f859a22ea00ac76f1dbe00547738de304623b945a68ee2802b03ec76c80e50062005417086ff02de123424383e11de105be17086ff01f63b640d780e5006600c427c816f1dda09448a78ee10a4644520b7c0fb1db206bc17086ff01ca00c41288ee1064e14b40b744f981f63b6401980ff05c21bfc07280311de20e241f0ceed0f9e0c9c16d43898a6e49fa170c015027203ec76c81af0ede3b7c030807901fe03f43898033048e0b84778838908d213e47754389806603f407f801501f63b640d780790e261dbc76f80610272091c0158025001e0b847788eef02fe0e1e85e8ee285c3308c610846b08ea) (q (ReplayFast.packedGroup 6 0xa7414c909891af235c4bc81d1131505de7d28176998b15742bc48c389da30ac4614cc3974215344dc4ca38c8618ec6514cb38c86328e324864f1ecd28060d28a00869306dc1a44425834a109264ec657198931ae2158f469253069c4944c4d80f63f525ebc03117ad311e2378f0e884710f4211477d81c61df261cc4692289308e8ea8f269843032c7d54c1f83063e325fdc1b923392fbe07090048fdf1fbc2fb421783ca085a055c3ed01552cfe2638b3e89770cbc7a9448d891a12ea5ebc01d1e052e2e3448f1a8e8b1a0c3a24b4d8b122e2a595c2cb1be12bfe5fd82b695df01548b84a01819a413a49bc053071a114c1e748bb88f643221a4c2a106910d9e1b38b2a8e5b1cb487c48b5823e045c12048a78772117244cccfb18d521b615184910c4d21a62c985ee900f089c68a858b0b5d127e24f826284430a7c11045eb8bd6201a432c4e90b0e4a1c2ee4835844607d23f2cce50ce11f4e0838e688f9f161c63f47b79e720a323d1cbd70c162f623cdd04d1fca052c758478b8c0610ac1d984608efb120425947798aca3c023b7c58f04a1102e26f840a8ecf01ec934471f80ae4122389d03f07291c4602b84df22ca049a379c4df1d6d1bc610088348dcf040c18646dfa05a3f0c0a58e768dab151c4fb46b58ad2280233fc2c90f6918b602383a70daa023230cc2050f2645d431685968b9f3df48148f231f82423c8498441188d156e8bc82ce8aaf2bc4296c545160113e6577854515fd125e20784aa8917047c26f8e12891311a43e94431834e0752212c14d1e7d107e162878a8457171c1154261890a09820bec17702fa06f429a400388e6000a205c057189a0f42202c47b08610f862388cd6878b0674027819a870f08fc70b417981ea05e21bcc6330c7a10921b7c36f06f23934117902a86f308cc1168e4886df408c723823120410d3e63685b0868b430c84b822f1da90b861709029212a15ac84942e185c20d1411790350ad643021a2ce5d0ad63b4a170cd9d217d0b7e1e284e085b72ec4135ca6b0c5619d43dd91751c06284427e8b911c3a041c08789ad1b8636a2132c0711d5d09861c6927e84b700cc010812084ab042c08689568017002c7988f2304aa3ca20f6c4a708c507ae7ef8f9702923aaa0efc1bd22f5076e34e833106e906ee16282051ff608fc130818905a9061e1618f5482ff182c31141658c0a16ca09bc0e1013d04be32b86968163181c760406f8c9a18fc184402d828a04946e8401588a637d2007c0d909f1003619883768017002c862825920f9002e12d825720e1001e06d8bee80070e0466740018002378c0018edf05220a7414b822f1dc63b9c7708edd1dca0da40bf40039db600040588137016a378c00780151dce0a4c88e8ee31dde001c0c3400180163b8c6f182311dbe002c77180011bc6000c850400b800204dc0718eef00163bac23591368017059476b846908ee11d47778ef5005a3bc2001c1e3044e3bcc6b185c700de3baa000c00100063b7c86381651dae04dc0648de30456462476e82331dc63bcc07185cd1dde3b6c3e98eea800700040b28ed7026e03246f1805d046208bc7718ef31dba3b9407183691dde3b6c0a581a7001a1d8c360800b0006331a006c1651dae3b6c0d38de3029601e4659812e801704dc06480bb016e02d46f1800d1846308461c80731dd20fc42d480591dd61f1c33f8bf30716140c1918ef71bcd00060b28ed7026e032405d8de300ba3b9c0d9800b1dc6038c7778edb0296000476f82df045e3bcc0dd8edc8003002c77180011dce061e6f191891dba00fc09b81651dae3b6c0a580e31dde06cc064805d044a3e840f68ee121de1b14373400b8002378c119823100163b740f18ede8017378c11882251dbd00067738137016e378c00681871dbe077c03d807d1dc23bb40f580011dd23e6c76e81db1dde038c86e400183be002c00082d902ca3b5c0d981370192378c1328ee301c63bbc76d83f3029634ac039426583be01e476c800b05b2059476b8de3001a003c76d835b21ee498a0efc2d902ca3b5c0d981370192378c02e8763243a1c0c90581db02ca3b5c0d981371bc600340078eef01c63b6c771879b06b60e1a0edc1df1bc5061e16c81651dae3b9c0d98137019202ec6f1805d030e08bc1188edd1de63b8c0718eef037704bc3b1921d1ec21b0492e8003002230e403982211dd20fc42db8bf31dd504be09b80e31dde059476b80c91bc601ec0058ee1025e0dbc8ab8ee90d8e30e20c3cde302ca43620b7c50b064905960b2816f1dbd05fe13282b882df44d40bf91cf026e05bc0718eef1bc60fc423487b71f1e0f7c77a8eed0b6e13aa0bfc13702de378c6118c2102fe3b7c1a2866709ce45e411290e102ff1dc46f1822f1de63b74772813702de3b6c0718eef019202ec6f1800d001e308c61084f109ce13cc276831f1dd6454c77883f108d2330c2b584a31dd210ec434841e82df3b8c1a78165801a003c84f90cd0285058e23d826a826f04dc1a78067026e328c6f1805d001e058c7778a0f1dda01f40b28eeb08de0e14119817f1dba3b9477a8d1523e2462417c82950b6e3b9c76b81b30d6905960b18eef00ce003c23e80c7005e3bcc2e6840517fd058e779813702c6171c84e4163826e0f8411341379dc6059409b81db1dbd04de0b78eef1dc60594034800f0376) (ReplayFast.packedGroup 6 0x660128019004e14340938321028d00a601f8884804f143428280250032049c014840f018602dc0338019004e12c46e182bb0a1500a600c8025024e141443e88b7018601a40338065004e030401481f70422206c30d841d02b20c4416088491bc2226c33a865b0f7623248ba883305a905661b581479b361fda014c159066206840338065060e00a43f3836f0fee38a40a3814d032500a60ac802900ce019413e86970c764b843fd430782b2019c03287e106e20db418347e18d1a22ac14240c182b20cc400c8025024e068472d887d016e01a40338065004e0aec10580a30fc211443f380c106ee0c44346864f19020774206845c8183056c060806900ca009419b917b1066131c8b68c811056077441dc603114d1f9e03387e7107638241168e0a907708bc1198f7e906f15fc7bc481b82b20cbc0148019004e310c41e47fb80ce019431d863306191f9e0338f731c0e08c47ba47e1816e0aec03380650032009c3f0820b0fce38a41b747e7855a206a0b7c3ef20b105660ac87fb25a205ba0c9c1931c49142e105845082df019c05b82bf02de1fec0ac850b00ca0acc192883b106e38a20b7c1590ff605bc3f348618c1638f2428c46907b120163028ff28fd3196c3f447fb8a1a005c44447e98c161f923c0c333013a181c14641598ff620140ac87810fd105662868158909f06ac0ea480582b214147c247fb828a009400c8e110f0313fc0acc159004a00643c087fb10a2049a3c0c50b100a1e04443801709fa140c440887510c2213a43ac06700ca0c1c19b889490c344c43e2874b0e560d8c0fb82a3173521462848f8482b301940ac8dd10fcd20de2808dce8a1721d441b850b10f520de41b8cb310f2220c05b8067057e21446d387bb03ee45d494c8860996732cc44180b700ce0afc7644cb3816e006401385e9057e08444418b9b80ce369a441c8750a16241a393c0571c8506ee3c88799247e1c9c39981ba84eb09d47678883223d09d613a905b1d8d2c6e30684950c452b3e808901283132b3c0c481851edd2b3e00081831e3d26d64a38f068e9f111c02383ed06fe13d43a783a892e725cc09a49aba25e13824cfc37f00c611dc90c497d8d061944266c4cf099a00da4b9c477227525c6028821092df055c4abc4df024924ce75086211d9d24ae7108e39034e387a480c571095510762f4841c91eb02e406284b291d707fc73148dba20e3e54857407b80f60a3c90e48d981c612ca3b0cc470ec23e3a431c201083d1d56243843284ab0ccc016c02d04aa1d546f88dee8f8f072477c475590c61f1c21787549143126c313462b8c5636fa431c333005a09546f547c784aa00b419987c71bd5203e2f490368f8f095467f802d06661f1c407853d1359203e2a487c784aa00b419987c71256150c46d47c784aa0ccc4078107005a04244cf89a9097e13843e389af078615044c947c78eaa0b141008ace8eb725bc08489008eab00b4199825512e51cc68d8831a86bf0d7c4af46738a82266a2fec5fd0cb3153429f89ac8bfb2e442a189a6884f109c4684101820215342a18b1a84ab142412a456f80b216a43e342db8b7e2fca12ac4fd005a09542a685431721095627e802d066609544ab853f12a90956283833309fa00b44d385690a7e26ac46c897105b609543fe412d819a04b2080c97d0a7e25ea016c02d0a1213f4199810105d30ba4475810b0212299a174c8e312be04344d34101820200b419982e912be0ccc016810105d210bc4bb44278a9a23d2174c4fd05d20d7e2a68a6685d313f42a6842f15e104061998df1005a13f4080402d865e0ccc6f8802d0cd632cc32c82e914e626d45808b3115863a7c19c92ab031a0d7a174c32f0666358c19783330a4637c401686590cd632cc17485491c2e25da174cd9d1ac615244bb896d058a1ff4339835f11420ba2138c545164d00b61998d2b098e00b429b85511a9637c419783331966140c1388cd70a922c044998109085d09c67cf8413098e26d44af89771312151c4cd89bd04e2041c2708c87073a3d0c4dc4271a54a1d243fe872f0e6218a43aa875b0bfa18842b740498a06333a016cccd0d261a242638333005a159483286510af614c4138832f1b9a01244da8545134e1384643839d1e8226e2024cdcd098e148c2a4854d14e62e6c28184e1190e13a47cf8933073a2f04084804910c63dac2138f6c999b0ccc6f88cb3937e15245e54101937e15345d5402d866630ac080850d09fe0cbc6f88f9f064a049401688eb1ec9120e2a3893082030ccc61588231a1a131c27d832f02024b346664101898e0ccc61584fb0a6a33ec68686930d12208c595839300d23d3483281011dee32cc05c809b1c02131c27d8535090612ca700c32f0d2a118c15f8f9b05053436199832f02b637c46868e1d17962c045988ac31c0245a48984e1d8a9226fc339c54912da197433987bb0e7625dc70089889a1b0ccc672432b86720caa67fc33319fe140c6864cff866633fa70bc33912d9384e2a6854512b129864aa854914c137c619985010a0e34aa6f3cf711e163ee26f1c64d0dcd36762a4895e9aeb0b141008c409ae30b146204d638a922622695ccff1a1b269c2a48b9a99ff15342a289b499cb257c66bc54914e5333e813854d0a8a25fa666c6930d12176c188498b935e15345c9497594fa25d40878aec8533)))) (q (q (ReplayFast.packedGroup 6 0x2cb44ae8a40849b32ec1264db18a9a28fa0fdcdf703f528ee4a78a4111e228ec0e58db093bf047c08b88088a530fdc63f811f022e223c404432b8cba19bc3e2874b0f761cec195852913be399c57d44d39e2a1f8405840ed8cba19bc3dd8793115a20943d087b90e6a1cec8ba8d5109a603b2126c57f0cba09346e748198afe093440c8a3c980f301c4f68df71485301e4568a13840207fc4e0486d90da1e024dec10d085d25062a29066921326f442d893a91d32db42a38b969147197433787bb0e76301a339c5430ce5227624e89fa8f4f384450c476981e63962357c9e716420e1c56646ab8a8a2c4a269d1310f72197416184d28a57197433787bb22ea244c6128a428a53228c19c889d142512f632e866f0f721cd43dd87a10e7645d43c98825115a12f44e28a0d146512f66a880ec87072c7c4f38d51147d0cae4768a0d121107ee8b588e902122502076c04d18be15fc32e82c322d607ec3b482eb070603b435786ab0e4212f4294852b1d22316c195829b0f4d39261f78eae9303290c42d89809aaf28a45578e8d13a532ee73a857f19d226960fb839d19011fce6ab87f293233204513490f8e56214c0c381f7020e0fdc48748dd934a2642400c8dd1976200459645d38c7e174a180c6430601391e1978e9c8f530fac3d44e3381b638ca244c0d30911142e6ce850a97af00cc5eb4d9d8b123672261c4c31d05390e34486871ea5122e26d848a830f19740c34e3981b243c2003c1ab000d38ce0d58fd69903056474a8f62935f26bc5134c078336056c790832b1ba2242a4d7cc070f01256619c89e091bb260446e81d1135d1fce3f989589847008404d805719712e6e5cd8433018a04ac6404631818a308a26ec651072213747ab44d38afe33a426986309c530f942f34de18d0635346f040c181820d725e4cbc90a8a2ea2712cba10a8a2f02130c02322be098427d4e21955e151455e4bafa2de284a555cbaf1555387e5c68b929c3b30c407a8d4895632ac451489d31ff62a1270bc92f0a922372709c54514da1ffc4974cd7924e153446e4c6d817231b2654cba915e22c9c5068a0898f31a343478284972b070c1ab4b7781ea049a5b2c2771951294e0838c8e9363150c5b249a3934615142a689b093472e542a489a2934b14f44c94953934a25542a58952934b15342a78a52932f2ddc4d2854b132d2dde2a6854f16d9204e6e3822510252b8614f81e10bf61d9a4d0caeb0a962b824cac99513412da63258cd7101129265248c7916ed26865b489a092c7258c3958dc89c2328345804e0b93fe151c50c4e099c6638c2703caa91c03152c5594d5fa0be152c5548b1906722b9a5b8cb830a962e82598cabf0a8a2ac2138c27116612bce0e184fa92c7258c2a4854f1549266e57989a70a96266a579c54d0a9e2dc2556cd5f155a15244b249958a9a152c4ca496392c6151c4b44aa195e62a842a7896495e715342a589629027199c409498b95e6262a6f8c98d0a9e2d0a097c607025d159625f85350a762d642b290649bdf014c6184deb88ae2e2c6864de1898e20f26afc54d1abd228e11f88a28fff197416187fe9b9f29042a38a3c89b319542d184d89b7f3cd41884a0b866621aa35ac6b5141536761d9903c9b3703dc0914d6380a201540d04a619c2629821a7c117023e0d3a67fc3b519fd352e1e1903c8fef19543a2858b0fed343634e913c96f3133429a4b6b96d62de42a58b949a071a0c43548659c4e102481b868d10ca15e24f4c66d0a410d961b289e899ff161c1e48b3a96932d240114cd7822e1382666c13f0621136626c86509983145c3e648078c9a18fc403830c96d715142a38b6a992332445814cb59a3a0a12107c0350042083a5b4c54f16d132ce25f84fa990309cc2428b9a98f3152c5c94c6d866205cc1e280a31a911de626387789847323c7d18272973713047f84b598cae1a0c2608650969305c46114b3f8a8e29ca59dc65706e2206a180c64f060213ea583c25505152bbe1428971051126762a785411339174e32585d309f5157e2af8535204a3cec2168d029537088c79e4a498a8e15145b44a0f81e60c324d5c34d018d25f62a48a4c91932a742a28a9a8993132441e48b7812e0f3a45ac503064122ae19985d4914f2d8c44dcb5b1fd2294244ac2e7045a1ada006c69d0019222608792aa910f1a741bd45ff8f221cfc2ff4885a2f63522436c86d1e29220e8b58881820e370a38ac715079d21f61698a4d0a8e292243dce7314f90566199815890f33c840cd4017802e26aa43ac01712f9133600b84cc9093005c5774843802e22d2245c01709150d3e00b834e8483005c120483d802e3a12419c017141d20ae00b8cc0815f005c057481b802e3bfa404c01718d91fee00b8f5c8fef005c59d47e7802e2cfa3f0c0171e2d186e00b88428a2f005c77b44a5802e1292285c01718f1099e00b82668873005c583441d802e10e2063c017018d00de00b803686e3005c897436f83920d8a1a5cfa50af10c1e1ae823b05461f8a0c9c60719690566303809d0515051e35c8f7b0c49030e5a48e8916b103060d487e519320a8423680db069502de1798fa080d3038c9a1401780d2141c00b40698a2e005a033c3ef216901961bf83a680331a74198837a802f005c44484ff0031009e1168bf08033006428288b70a8a2022012c32106e5) (q (ReplayFast.packedGroup 6 0x1e848ba8cbb0a8a0e0a085c4c11e0a09ca007c00f1592003c08589150cba19bc3dc87350f7645d44858339072e29f2085c10b001e197433787bb22ea242453e410b829e042c32e866f0f721cd43dd9175001e29f40f5c3971bee25620a7c00f029e29f20e3c3511af9053e085865d0cde1eec8ba866d0646003c8b581070666228a036c06d1739042e32e866f0f7645d4007810b13de37dc53e410b801e197433787c10e861eec8ba810b14fa30948b58d111646041c0fb8f6907ee0e741de8b15049a2c32085c65d0cde1eec8ba8b33018329f4036c2011a21003e00788ff00da003c08586750f8a1d2c3dd8a31029e071c40f881d13a60acc77c810d137a18ac06041c78cea1f143a587bb22ea13f40e3414f8cea1f143a587c12586053a0e3c1c70e1639040e88a88838f0cfc4ea414f85561c2c0fe8239029a239a085ca25139e19d43dd91751c822a02036c10b00da003c33a87c50e96071c3e186f7029e25b20e3c7c71299053e0e4836f0212239c119814e821701b40078a2512c204242178a8080db042c036800f038e0ccc7008aa9013a395c24888271b862ddc0ce41c7821601b400781c71cae12440f58aa8838f042c036800f0566395c3f48499158e3e1c54f410b80da003c1b084fd021628bc0e38aae86c319d43dd879306c228b4517857f1cfe20942a381f7073a26ba1b0c6750f8a1d2c41b8abd067f074477c41c7937a2a2a085c6750f761e843c9857f106e39fc4128a2903ee0e742a5899080db2a5c007c00f021601b40e3865d0cde1f143a587b90e6a1f0435c87bb22ea0cfc1598363031a45ac47d4341a2d6063477c433f91a21f743ec8ef9072e0acc72b856d01b60d0419f860d0c4907ee0fb810707ed071e46a854f038e153448841c7921e23c2007c10b0cba19bc3e2874b0f7645d400781c703f60acc1b7881312bd07ee3368323057213f40fd42eb9bee252a0fdc65d0cde1f143a587bb22ea0acc1b790390fe607446fb8948838f003c08581c70cba19bc3e2874b0f7645d4159836f12be30944d341c780da042c00784fd038e197433787c10ea219b432f89a306c214820e3c65d0cde1f143a587c10ea21eec8ba81c70566395c1b78ef90fe6074446b8d1122d612640fb810707ee264a0e3cf870566197c1b788df1df1003e085800f0cba19bc3dd917503f6291a007c10b00da003c27e865d0cde1eec8ba81c710b636c20e3c97b184a253a007cccf0cba19bc3dc87350f821ae43a887430f7645d433683230cbe14ac7c38a3b0586216c175880312fe25e458d8071188a1274727862707f60fe40e3800f06fe1ef2295c98310b62912213c5871939042e036865d0cde1eec8ba810b084e14ac4778df711f52066203840d1d26434480b90ce8a57197433787c10ea21eec8ba865f1cae24e4295891f0932249444188fa8a573e1c29588fa884f042c48c43978cba2254688410b8cba19bc3dd873b22ea042c2138397102627345068a389027309435bcdf714110e5e213810b00da197433787c10d721d44159865f1cae1894304852b0922197433782b30f824b0c53d85870cce0d845288071093208dc52e82151e2a179c1ce83d7072d14ae159865d0cde1eec8ba88831abe1ada213ca470216197433787bb22ea309459343618bd2204a085c4fd021619b4191865d0cde1f143a587bb22ea0acc1ae8363067207441b08a351bee27721b0c2b306c607441ae8339146a45ac083833310f23742085c4fd02150936038849907f507ae1e18f14821719b4036865d0cde1eec8ba8a47064637dc8b58d11020e07dc1fb8b110d062f5c64783bd09561de434f8143100a07ac4f5849b13c901b6085806d049a335c32e866f0f8a1d2c3dd91750a56217c159916b06de256a036c10b0cba19bc3dd8793115a09340368201084d01b6085806d0cba19bc3dd8793115a08043e2874b05660dbc4af406d849a197433787bb0f2622b40368201147e20c4282889a82170d8408589349003103c2fb410b849a0d84085865d0cde1eec8ba82b3100229dc6128df711062812400c24d06c2042c32e866f0f8a1d2c1ae833913411836306890486c3197433787bb0f2622b43d08fe9049a23ac65d832b94ce152c52e424d89fa01b2085c06d021613f4295410b8cba19bc3dd8793104a0e7445681f70afe1e848ba8c071902080451e854b103213fc51f406d849a01b470b8fe911a2152447b406d8cda0c8c126865d0cde1eec8ba879306560494085806d1002217c7b2406d8cba19bc3e2874b0f821ae43dd87a10f2619b44128c5f1fd21fcc82585f70bde101c1f585b71c9e4114159806d0c4a0d843078341133d042e09289811b9e15fc817895d039628fc0858f64865719b4191824d0656244c40088f2922719b41918fe90fe623ce82584bd89fe17da195c65d0cde1eec8ba8793130215fc81785491b9d09363368323049a12f41958e10897b197433787c50e961eec3d088f31b423fa425e88e491e724bc72b856d1df112f67f48cbb11ee151c479432b849a197433787bb0f2613fc489832b115a12f42a28ace9227197433787c50e960acc1b181d11226384c5c949138cde1eec3d08fe9197638c2126c65d0cde1eec3c9866d0646244c1268e11913617dc132491392262574478424d89fe197433787bb0f2645d460387a1049a14ae2958b1e9b9f) (ReplayFast.packedGroup 6 0x359a0fac1f506e11c9615987248bff17fc456490987660cfa47fd153181523de1c28cdf188d1b5636a8a0285930b247fc48f38a8e15144fb48f180a22d92392c2ad13e1197e89887250cbd005e6458016906340a47e0814b1ce10e7e87e8e4921e5030e1cf80c2872325ac1c88590903b207441841379972013c09b809f08ba02ec5f048e9889a07aa411c66b0aba376c6158505104515de0bf8e550aed1abe3578b2291c321bc71e8a088d571aac58748df8a8a2bea43cc54b15d107260e4887903a226ca43cc9170392261a0b7ce3f1fc20fcc0b7483796be2d0420d8b4e8247137c09141cd839a23823e1c879106e386a091c1230f851b9665e84608c6337d471586310dc9222e4378545178a2f2243ac021006a021443a834290df222c5d443a1a03e0a121cfc3a1173e0e7c1d18b8087430e841d18b6e893720bc11f886e8397449c24d41c98396072459741cd9262073448b48d78a8615245b948d58c162f3a468c7cb2476124c27d47e78ba61322216c779085a1f9a464ceaf2096052c7f148bf880e13ea3eec6830d0e008c7e587dc916317dc1a348a38c2e228a409c8131531228e2109106900717dc40148998cce09042f348958d7e084c00681f925021a92109c1a5034e0b8c10986a8911b115c47a8f32911313a444c4883995a00cc21b45bf8b7e13da43ccde7029a052c7a8481f90f2207c1f783f3221d21e68858eb307e24422264c8bf099200da436c3e7018d123e1f3848e90b3415c75f814b1fd91e6e210879a90ab11f4259449b9682126c5aa48379e1638da418c91b0936247240fceb507da3ae240ec49d09322482409c49b153910b621680c68fe71fcc73b47bd9c5a1ef46d78e2e90071cb445347f3a14e0fc485547c380ae0f4212cd0631e4a096484c406780ce1f0a3eec4630685048e019802102451f0e7408e7b07da39f2033c06707e60fc4859406780ce42e2000c03d007600023dec3f307de3fba3d3c9331da91d4636d86d707da1b62396d1031d5e0fcc87943978e5a0e5c7d68eaa8def0f0c25544b59d5e440c1f890fc8943126424e8aa4892b182c4dd439798920fb4752435d844e0c321a0c37b06ea4ccc1ab433d9012330219cc3c9023e323a126c88f07862da2101c7250ce1005e00b83f683f7151c2a0854f1351005e44783c30c063b3465c8051002e407404f80bb01c249fc25a41eb933a26c44c7410b8982042c1c6853a823731ac28b4113997e090440d40499ece0562007c049001e2b22088cab30a9a25b2007c00f0a1207ac3a880490cea1eec8ba811b0222044c2a2824c822728a494c8a84822301243a881eb02362ab400781131556148c0c086750f761cec8ba81450222151451681fd13a904464e98a9314522a145588203058a4a9411f832901d20442089caab155a0514199809d11621e2c0fd8209040e044c01b41fb955a060433a87c50e961f0435c878110da0a8c1dc85270c4a232424a84a10c1e127454a885910aa0d8c1ae81a91209046e02486750f7645d400783c3023604540fb81fb145a25a44738543020e323c55a41fb8a9214f44a68967023b294c4734115911e0fdc63f8115023a202208dc3c302360fdc64781f703f614f4126ca2d25322a220fdca2b25322a1a0f5c1eb0092003c2818e211aae15fc4a08e7e8223044419e824c83d71d44024800f0a0619d43dd87a10f262ab4710857f1cfe2694412414f855a0972036caa31bf90126024806d14fa197433887bb22ea1ee439a81eb1bee27ba076c8e90a9603b2060c08300fe3512036c341029e012432e8a7d058601b406081fb255625d432e86710f721cd43dd917506720e5a0fdc049068229f40a7806d01820b0c32e86f713090306161865d255607ec395406d809229f4161814f0cba003c33892ab0f7645d428180c1021e01b2060c9b70cba19c43dd917501811bde4448b228683053c024800f0a06265a0a7c0490cba19c43dd9175029e220c53e414f801e1424024814f001e140c0768b6c829f003c28180490a8e152c5cb40ed8a8a2dea024c0490a12003a024c00f0a0603b4024865d0ce21eec39d814f0a8a1e9a0a7c65d0ce21eec39d8ca881db03b400787bd0a06181c12a865d009219c43e2874b0f761cec0a7854d12be1bdc4bb414f8cba19c43e2874b0f7645d44d3834114cd03b63de800f01da140c0a7850904aa1a0c435866d0d3d053e32e86710f7645d44418e8f14cd03b60a78049001e1424076414f8f7a003c32e86710f7645d4441814f0a0614243e146f78dee1caa3ecc08300fe0a2a3e3c1f70e5503b62818a6101da262a3e1ca630a8a29b20a7c6710f761e843c987c68093003c284800f0a06012432e86710f7645d40a78545148237dc4f5414f8cba19c43dd917513ce37dc51f4049801e140c0248b270a9a2622024c00f0a1219b400787bd0092140c0a78b2904aa1a0c34f886a829f197451f82c311024aaa024c00f029e1424024414f801e142400785030f7a197433887bb0f42053c65d87c2829f2c7c0a78b1c8f8f15fc67489a511591f0e2a28b2c8f7b003c2848751801e140c71d470b8e1615142a58b128e173cb458e46f783ee341a371ce1f171a2eb2306c7df111914ae33685f487f327142a289c68707151c56d436f9466151451a436192fa254219fc6031f7a3f22126cad70dc5053e32e866f0f76))) (q (ReplayFast.packedGroup 6 0x2f9432f41f5897600dc7f385a50be907ce302828b03ea17d40f943058c0a32bc1da83c90caa1a0c5eb87df098212ec40d8886814719b40bb8249014e042c182834f01be349c051811f02d90d3e9998309866235240d0811722f50c1669d8339069e0ed46578cab1a7631b41a784c1076a2f5c19c880911123aa42d88669195e1a3434191a3066219541848d490a620dd418284fa869f0ce418fc5170fed0c265eb833910121304341865517ca352448b85b10cd2169440d831f11120d3c2988ea885fb008c1b483fe849319b40bb80a7049218146578e3b0c0a0cc432a8d0d12222e2c17bc01502e1092671d80a702ee303c79d855d0ac2172c06f82ba83eb1814197828b0106161c0b286690caa20e41da851725ce2d647888171061105de6e684fd1335029e08582f70b0e029c19881770c0a0a141468165108a025c2d783b525ce145c12487cc82ef029c198866d03ea05dc71a8cae82ef042c17b80a705fa05dc306838e83eb029c08582f705fa05dc336860d071e32bc343868d23460cc433485870caa0ddc176834d05e607d21c7c3c9076a19a42c3851716b237d439e8cff234616920bbc3310cd2161c32a80191ade0034176834d05e6468c0bb868703eb07d45a284c507890bf605383310cda0bf4657868d06f6029c336810b05ee0bf465788070d0e0cc42c386550032003425082ed069a2d148998e5b0e8a45ea17ec2f7014e042c2c386550b6a0cc43348f9d06e60dec342838f03420bf47ac438f9a4e014c61383cd071e0e2c7f542fda2ca34dc19886690342352408c84dd1eae02048bd87e1099a0bf41c58535250e179a2dac0a70caa042c17b8669102245941988019001a128472d82ed1d6e46b40d080531805029e08582f70b0e029c302832f050a0a340b2884518aa014c05d85af076a381428b87ed184e327400281f90046319c8f9892b0d4916be69b8250814f029c6e644e39236323a053c4fd014d05de34e86550d2e2444788873c814f342c053869d02ee1a541bd40a79a16042c18982f70d3a05dc3438695014e389c1bb82ed05e6042c5a2869d0cd2161c32a84e3251616fc2f344e389c615e22d2c2cb10690d3e26480370c9e0f9427d40a7824a34dc05385a5049e002c4678f7d1f2208cc70d41778d3a0bdc2c385b322ca05dc47442f78cda204c19882f70c0a1cd217bc8130cda042c2da82f70bea18341a783c9122e16bc42e8bd716e9245e34383b50792167c66042f786621a7400c8d6f001a0bb417b82f3234617d44428917069f16c4325834f09c1245e34386550792167c0fa47358e6a0a12443c5f51fcd204e4098dcc910b19542d786450d2d204e27e85b48dab3c4401145b58cda042c36a88130b6a17d44f48331027638d432f48138b6a042c408c66d100f0c4c29047b98bea32bc0298f448e6b17d46e382508dab16d4685465f900e16ba2e5ce1d110916d6336810b0b6a1a542fa869d06ee0dec17984508b6b172c29585b48b97042c32a916513360cc400c800d0942396c17682f71d6e46b46f78c0289430c4c443430986ce2f9418441779bb605dc66242e78d3a07ae19883408217172c007865f0cda0b9c3dc806d05ce19b40f585cb001e0cc432f87b90c0a1b5420b83fb077a042c39a867502b61eec39d8c6504760a1415185270942204a3dcc6050caa140c41f874386420ffa32fc2e703d6197c36a800f06621cd433a87bb22ea1cec95281070336056c3a18547154e3fec4e84743957e3fec4ea47359506151c54446d5944e151c516465f89fa172e70382e785ce1b545ba43fb82ca277c7b4432b8cbe37e2173c2e70fbe07ac19c8bd71012130434186d5001e0cc4195865d0caa19b433787c10e861cd4302880502ca3f9c1ce83bd076a12ac2fa80370f72151c5a183fb0b9645e23dcc6671a420a1415189190a4d1cd648a8e0a8dab13f4173465f8a8e14f44fc42e7865619740f586550cbe181436a800f1e2219c43dc873505ce34345b342e780460cdc17383ff24aa4aec0fc44bb8c0a162c404809709751b5632f8e3b0d06181432a883f001d197e195865d1022197c226c6d50a96113232fc1eb001e1a74198866d06821424190444d8a8a27ea20dca070a8a2852195ca5d03d6003c195841b167d0cae195891714fa11344e18a5714d2197c6f68a59123b0ef4497444d8656245c53e865f089a0ef449789311c8a2722226c5470899245e288887394ba27347ed8a508837181453e83310caa34344888f1114d604c420d8a5c889b247452641eb924a2a84492800f1266197416186710f7645d46e6869d089a245c2a781eb1c061a0c43989f6922f2494226800f1b9a1a7432e86710f7645d432a8917065e18147e681ea889b373432e86710f7645d449982c3001e227c32a854b089a380c3419051128524ce49289529263197c537492f8bd2389a1fdc49d07f6149c119823120d1249627e8dcc893f127c397492189fa372248ec9c71fb6295a48dc25b173524665ab849916fd09b614f826c922f25544a28df712c924560fe872a913b188c71e889c922709441d048e185661fa2430c9ff16322e144308b868d5f19d43e086b90f761e8447086ae90bb166c42e88088b6317d42d849118d3a3f32487c1b515fd242e5fb85330161217605e80b5017e217422844d989b2323a0fac1f50ca10dc6041807f016a) (q (ReplayFast.packedGroup 6 0x1ebe19987b68313062480181891a863d6a3bdc6051ea51dbe6e380370412142a1e6c66b0a2e0f3401b473d8c0a08241e48cae8e6b18142c582070b651c9e34181928aef19ac2bb43fb87860fea385c2cd11791bb608a80a28dcb130434186571b7a37ea357c059006d166e2cd83048cff3c2472d45398c0614e2087c9b914ee043c5d0466f8be6360a311c5ef20f9183e15c85f720f918365d38545178d17960ff820107f116c637284aa8b5f07fc10088e48aef0b347a4455d84b6130a2adc8cd086d13de08f872709c10dd65e5854517550d36198834d06e91316538854514c906ee10281ba82330cc408c42fd9a3a0e820fdc1fb05f912ee7078bca896f28642a28a08895339ac53943d1810601fc14443c58ede4b9c79e402f8102020c03f8fd30515006e00d802f07a23d3a1ddd1750e7616ba04cc09910fd0ca604e83331b861abc0ce42e781320eea164c009001d0ac620581a0812712a404940f18bce101c2ef4009896e19b42c985b10c46195c00486070562144407842b18b6212dc00486750f761e4c6e1810705620e744128a7d04021792158c4b70c4616c40048f151ec611ec27f88d9047f1f8c8e88780835f11546f540f191623432004c66d0012188c25b851506420b9a004c0090cea0e743dd8793104a07cc2cc4009896e188c6b784c50b6205b44218117020e13fc2c9889b06621cf432b843b030219d43dd87c10e761e8435c84f7097615741e287350cba214c2bf85231bc2273451c82c10c1a127458d823f0cfe0b24307852718b60ca407881af0562002227bc667097e195c8c5928109ee1c2c2ad44f78e760cdc9408bdf09d212ec39a885304e6219c51c44c589ee0e743bd84c489ef188c27f85931136195c33685ed0aee48ec8c587af09660d1c13a84f7207e0fa22bbc66d1c3212dc2d886230a0619bc3e086b902da041c3dd86ed066212ec6f988530d1a15dc53d47af8c7e1934322923b231612cc88b82748e7b047c737473589761574429853d14d51c2e15d89468ab7156c32846ed94fa18643fe89e08d5f03d475b46958b6a2122311c4b70b62169404e8d49252612dc2d885a5013a181c6e18d4901ea0cc433685930c461a52355d275015e31c405846239b86027412983590302188a34acf39024e007c7a946238c4617dc32fc40d081e3c52311c14502ae412c8758f3703521ebc01d8eae8b4b16942bf88eb1cfd18363dd8793104a0e743e086b90f423a44311862508261244151845d0d1a0dda2d2c5a514f9180631e88ae8233046473745b1888a07dc74585b08b6b00d445945b1888a07dc43d45afa54a1f4c951455d8aba29ca2b0ca8d1e710666376819903350d2e0de834a8977158451844b78b6212dc32e8600896f16c42d784bb0b6a15fc674839d0ce21eec8ba84b70f6a0b0c300cac30a9225b22dacce50b6313f42d7cfe906bd16967468a208ac33a344eb44bb9fd229f20ddc1bb11590d3e1a780a30976375a19ac25506690c7e18f8f52869f3fa4490834e8abb3a3450c442d805e10b226ec58f0b4913164128ffd17a912ee25d84fd069d12ee05184fd1329111622280a309763fa46e544bb888a3fa427e80a316e112864568ae289171974559444594ba2cfc52e854b09fa299a213c8211b250e3e53b8ac5122a28721b8c44501ae18b21a7cfe912a50ce65248fe91c110cae68b8d3d045e30620f9c20114f9042e1988fcc814719b408580a3012e07cc1958587107205941da83710a2e109c6d583fe8657025c2c381f302ca181440780a304aa34dc7a980530b5e0e841428091057d07d61998d0283e707cc195809703e6247433a87bb22ea028c08581f50cda0c9415c8338865719d43dd917509fa0caa19cc587097e19a43ef8b59071e0b0427e888909c212ac083839710f907d628181f3812e07d4051866d012e07cc2c3810b0caa0ae41928da9069e389c71d87450aba0ce46d3434f812e042c32a85871b52122c3a28c1b0aba0d3c67d83010ab1122e0f989e8869f306c2ae8cfb071a10cc19c848717bd0ce62e6830083e7025c0f981f5821619a471d85e910c907ce04b810b014614242c386550cea1eec8ba8b671c122cf43a282c10e16380c72b88f3093227ea0bbc7e116f1025e0bb8339069e0ccc04b83bd1a8e0fea04bc177069e0ccc30283390146042c32a866d03ea05941b8863f0b1614340f9813f04a2202404b828a869f0ce427f80a3069e122c0768b6b055a1fa20fac339069e05dc08581f516cd122e0768b6b11c23cba1e6c13f0dcd0cae56e8a551c820caa19cc34f02ee028c336869f09420d3c5ba8177069e042c1e68bd70c1a0ce440486830cea1eec3d091750f9a029c16082cb191e041c444848b05a6104c30044a18c0a0ccc2fa8884879b19b41a780a302ee1a7c1e683331a062d9a1e6c6af0cea1f04445854b167a1ae444e86aa878b29f42178b08869f13f42828177014619b41a78605195e181419991650a123adc3dc81a0869f1abc2a586750f821ae4430431f809e244a17ec8d711b907ce19281f28147028c27f82fc860b192c4ef84e083eb105c0fa42fd8146141471d424997f636fa0fac3c1075e0c7a0f9c64b0c8a378a053c3c9076a0cf2051c1770662029c085866d0492028c3028caf07920ed41828f1103e601fc134851703ea04fc1a782fd084d0d3e32a85f5068e) (ReplayFast.packedGroup 6 0x31045d341c383b6064c25b81c503d207142a281c31fd228fa0e1cd2b0f020a8c0e141db832612dc0e281db178e13e46ba84c484db3fa452f41db832612dc0e281db1fd20dba0edc1db096d07a60fb828083b734ac0ed8a72838b34ac0968bbf038a2bec5368d2b03b7220421741c58a8a34ac0968bbf1b862bac083842f14c5070e29381b18ada1ce20d1d2a50e5248fc162833302b208ec196815b0ba9064e25b8d2b1b1a38ec20b81a3025a1a8c2da8193006e0ccc6b141939a5638ec096841703461a8c2da81f70326194c00f81e503d2079c3f182a30362222c30d8e2107ea2cc20d8c6531bc1068e34186530c0e0ccc0d141939a5638ec34186530c0e0ccc0c981a382b21e042ea919519da40c443d85330cc601220c9cd2b082e04b419985b50d46064c6b18036832734ac0c981f7160207943f182a304e22ae425441938a8a0b64695905f095209c41838af082cb2acc2a28ac282c3058443c8ade82c315141c1415f8ef234aa09ec6ab047d02964ed854513b902261e3861a810701f447b40458a2e0c3a001c347000601141038250808b000c973812d05ca1ab434486830c92191431e864708761814129865107720ecc7d886cd0da60184041828d0c2a05c4022844b174a1bd436d8161036209b2041d2e70da6018404186830876005404a845704d2008c09886db03f2119c06e82910c42058410c84390db21b741c283e103621062001c645109a1a24341812d0c0a000c1458cb705ee10fa001c6890c0a16a47a7800301120a24614846308f6038c0634089825a181412980890b5211740528c7102c1029646280a481b3084c35f4089918a46840118fb100ea07e435f81312516069406c8161128e17ec23982970da5000e30285a91e9e04b417286ad0d0610ec05c80c5034602240198cb91e0e49fc46281c317d6117494586d700ea07e435f86a90dba04c40b089b513b2000c06c805f265a1062044c6050b523d3c103812d0d1218f43238253108a0594462813d08ba02241c9837b06ee47cc579413d8346031405c86450c8e46841cd8023026201d40fc86bf07ae04f40e18beb25160c5c06c873702be2b8436940898b52231406280b91e9e0b94356845d08260e4c044819303b62fac7d8807503f2071436e86db0d7e0d6c56841db85ca1ab42d488c5260a064e06286830926070421a86ef0dae071453c86db0d7e11a48218c38811310ec2b4857903820d4c37781f9038a29e43a886db0d7e02242348e390f7d05962d4812d0876181461484632516104c0b086150dde1b5c7d8807500c611dc023829b201e1afa096c6550666027408c8dc30baa03d4096905503ea14e478e8f09018a1f7412887b4825b370c19985d501ea020408c809d025a05943428dc30666175407a8081013a19540c9884507661e2c7b188cd16ba332a0c9cdc30666175407a81190f02076c3c083330baa059434281190caa242c7b341658d0a370c19985d501ea020432a86410c8618fc42681930a16059433b83b9107a17d214fc0b1083a14d20edcced22f5064e0c98dc30666175407a8081013a21141d9878b1ec62d748bd41939b860ccc2ea80f50102046404e812d82b21f8c4228ced0f1645ea08cc119094a16a478a8f6308f6081c6b78655013a0ccc3028dc30baa03d4422878b0726197c8bd8bfb1e3a02e40de928b0b6209e41bc81db0c920a7c36e812d062104662528d6f0caa0274199860502b20fec6e185d501ea0ca408c88090b660ee41d98b8b006e34340c981f10bea37848bd888d16ba117a194c333013a0ca439a877a894b35bc6ce83330ede370c07a85d4860f370c08392a50e5245d491f8747060e2b4a173c607094a0b9c269449f855a37dc0fe849e8cff17bc8834513889612ac28983ca82c7034c482412d8aa20bcc17c869d06620c540068f3b01c6303c53c85f704a621ac0fa86bf00464cb4109825118a2392c0b1900908761b5c30a80470259194632a85b30d0e19422b0c6a31ac6158433f82108ac3158410648878b520f2a365c38108860f84365808c820b192c3268104910b007c7db45b9960a0f7c87a85b9214921fe106867d1a2d21f66b1820a90f74be4071845e8ecf4be40d0467d8cfa29d410089ca8cfb29d450d429f87fe1a0c43e887f10f6008434186450c7a00cc01a829f110a05c214fc87f0da6058414f806110f600d40fc88870262094423980750cfa1afc91b81e10bf6460c10982530ecd221e34186450c7a00840198035110b457c3f085e70ea2304c1a3487f806a089243dc035044a1a0c43d887da50249d46138d1b004521ee322863d02c238a421048698cda2424051486785561492432c2ad0a4b07f412ec25d0a4a3902430c2b3055a27b242eca5125322b62422c209040e00da000c00100e520d6031807d08de4872410c44707db0fb43678753242e0dfc27a83a90b6e21a23abca13148607f44f6457580b2014c7a942819d1621ea0a3c60b028d01460288757192e0a042ba4813888e452427a40cf819e01ea408c0f719a51e1e233843d0f0d203e27a8759245e305c0ff874e900f46c48e7847520d609fa3fec04100e6400406990328fef01740318ea68fdb096c0908517141d025e04b87d387863f223dcc3f7012d059e0b385e68f6f429c23a90ac852f018414b449b893623023dacbf70fc50a5e0f082970ecd))))) (q (q (q (ReplayFast.packedGroup 6 0x3246918d2501c6038484d8f25205a39dc03b803b00ba03ac047823300e6418c1f580f11d8a033c85387eb01da16a410b922f0bee4264289828f215211bc97740cf81ca42c4071909b1cee3b14059c0bb064d023e07580e5216240b40708f2501c6426c06480bb0d821b0c362922f025603c40ba8f810272023c19390ae811f0fac73b805d007601dc3f587b709be015c71c80cf215e428c84c808f20c612e4059843b030206148b28cf72015023e44385a9087609ec129808e827339dc01d857109d21fac02b90af092e10ec25c808f20c6094c12b85a904f64262095c173027242a4095813c8273038c07290b102e6100c1c982191d9104ae81680f1019203847928e7701d605d47c086c70e121b0402e80b90272064c0e98181030a04ac805419381c60aa484d41758d8e1c24361922f03162b543b24173a14e1b048d880eb01ca42c40b9846f0f6e42a42b884ed1f860a1c0ee900a82e71b048e783d9160a3e3c1be90a52152112c3aa40eb9cee03847928077205a038c84d8d231a4a1b7c0a68f8101e613c427684e709e6429c3db90ad035603ac73b902d0dbe05140a68f8102c313c407981198de61faa075c05d01c6032405a8da710920df415391ca81cb39dc0708f250076032407580e5215a05843f5811900e6059627686de82330584853847701ca42b4071909b052a39dc02e80e11e4a01dc81680c90d8204643b181a520150586072813d89d242b2072c0eb01c6426c14a86091cee01740708f2500ee40b4064847903561f449778763242e1b149178703027a1fac0af80e51f02062c3c682ab03a5039681681ab01c23c9403b8e7708f2038c84d829501d6429402e87d10d8a182490b813d0fd6057c6d380b51a46349402a84f11f861394277821b22a6039401b8393215230fc129918282bf13c436f413d9cee308436f84f10b72429a08cc6c3245e1b0407590a501c6426c14a8e7700ba0384792803b00ee40b406481191c721d8c85181a71f8603ec09e8443215214c45fd413d811a060467b411988ee11cc85390bb215103b602c803b1d8a16a4076820f04a6023c3c6843b1f02137c44340eba05a03ac078c1ab034e42b42768fc281d703ac853847701c6426c14a86091cee01740708f2500ee0324977922f081239dc0708f25205a038c84d80b51d8a369c2d4805901da00cc44c85f081db0f3c38f843b0eca3e02075c0e321360a540708f2500ee40b405d80b51a4634941fe838b22b613a427884e5215a3f0c36f84790436369c07291530d5d029673b90ab0fe60fcc5f990a4813340b473b86df029a1f247c0408998ea31cc34b4083810602645e482710952219c2ab408381120264041866d050205843dd91751c823822044c08901d6020a044c0ed014a161c6958d8d0caa105c198809904a602248c18d630c3502266c680a50b0e2bdc301865501da105c04185b310d20222076c099010612a448a816481d738947f484a8814b222c04180990a3e3942041c083098a020c7048d2b0662363434188970c0603ac041809914fa03b42a280a514d903b60528a6281d70dbc041cd8d0d0634ac19880830caa03ac27c869b0c260582075c08301d61834432809881d734ac6c686830caa0cc404c869b0c2621940764083810603ac04c886503b503ae7368bbc81070264102808309f235c430640838132081404180ed1ae20582041c08301d603c404c82051bba0ab472f811881e30264102813d1662057c2a28bc30cc237dc156872f083e1d0496186b90746165c11a8e5116a615ec10a860901e1057e09e8099040a34ac0c08b971bee0ab424f872f083e1d0496186b90b2e08e43138581093a0dc2075c099040a0c5430c87ab01d61cbc3a088ad0b32057c5d18b970bd61fd45a3415f8a8a0e8c5e185eb16a503ae94c80ea827b2bb42a28afc81d714b476140838876026412982051b1a148c2db8c9f0f221e6439f8733041a2f2409e81c502e6057c33282d105ae101c20680eb058e420483f87f71016012c04141739bee02620afc099070e046209ec099040a0c5494c8d5102332a142a28a88814b0ab40ff8e5e8133029404c86bb032634ac0e184b7023209b437140999a560a2c0c981c3096e105c04c86390d1604f4189823f013a181c19882b50baa3ce40b9829f085240ea09ec09d0c0e0cc41a691d311521fea04cc4171a560a2c0c98683038612dc04e811906620264325864d0c7e01248a982510fc6352414f81751ac6044c1cc4099838622a46958193096e070c303809d05161a0c14b8417027a0464052815f0856131c33587790c3601243fd80990fc64b9c7fb87ef1116441a14bc31317ca1eba0afc417051612dc0e181931a560a5c320864f099e0bdc3c0815f0ff50bde0e184b71a563d8c3418193105607940af87fb0fc50a5e20b8ead0ff61d1465187e28517064c69581c3096e04640528e2500120dd20edc8df15d5071634d85f10d0102960e281c303261a6c3298d2b06621ad43418613175e029420d83f9058a179462041c58386064c3938d8c8387064c2268b670d0634ac19881c30d3621ac52480ed02c235d470441c397320a043dd9175038a05820c9c1c302c2064c0e1828103b61eea140c675173107a60cf823b18b9076e8ba8b99038b382494c81f701460ce20e1c1930386076c2a284b7098a13e416281c50402) (q (ReplayFast.packedGroup 6 0x21543f5401381a6010400880730d821b0c8d886b300ca0e9c853801309e21ddc7e1408b808200441f5840300e6429c36186b300c901de27e812480230044816405b9a661a52022c4f10fe5004673b86df09e20594856814d1f021b7c07980d3028a429c045900b008a004409284d109be09cc85287eb00820dfc090825b009e3c940c286cb0c5a111c854843b080a42aa008c1bf030242b40d580f301a61bcc3f590a52146402c3db90a700ba348c69284e709e601dc7928f67002101160458165008a05347c086df01e605146918d25013219ac2738ecb00b63c9403f804f107a202472c84ff0a021a54337405ba0161edc85390ad01a6061401d80f3000e1bcc0b090a5160a1b2c3ac805b2151022e0b287b7029a3e0436f80f301a605140dc88b91e4a43dc85380f30076022c85486f302c242947c7844310ad022e0dc80f3000e1bcc0b090a5160a1d6402dd22f0f4a20cc855404582ca05347c086df01e605140038d231a4a193c32180451e4a022c17f82cb0de642940b084f1214e1edc02d900b01022fec61581b9185e10b44198251109242ac12c80aa80b742b40d580d3030a016a045c0451e4a059485681ab029a3e0436f80f301a605143e58f2109e2402c85387b7030a046402dc05b00ef428c01d807700ba001c5828759242e48bc90e808b0526094c047c2bb21350116326864302ca42b40d5814d1f021b7c07980d300ba05140038d231a4a013c02281bf0372402c278808f01421bec6cd8c7f09be13fc28087eb114d023e3db90a700f2428c027807f030200440f8803706fa023c1ec9217243a0a4c84d8269049d023e1f587f30fd6115c7d24011a14e01e484c82990eda43bc95780130022485c390878507b2094c3f987b10fd50116027807f02ca1b7c079814501320bfc165804509e2428c093837d214e1edc26f87eb07b2485c87782512131001e05a80b9000e190c81680951e4a39dc0488181011e05140a680991f02013c3f6408f812a3c9473b80df21360384856902d011e42ac06480cf213202941378da6819f06ac2b5846b189a1c2415981d8814b04ac0034091812a3c9406f909b1cee0384856902d0356023c855846b014a032406787070e121b146269099215e02443fe8fbf00e6429483180390b5209bc13d4091800e02547928e7701be426c04790ab01c242b4235902d0356033c3848c4d213207c407880fd028a05347c0804f049e024409040cf812a3c9407880df21360384856902d0356023c855856b000e032405c8e3303aa0d6c0a290a305fe026204ac0e1215a40b404790ab0ad611ac05280c9019e128c3b9922f012a023401d8e76812b03dc7c0902d012a02e40c0818501c9033e04790ab088e033c85240f7811e42ac07090ad205a15ac23580a50192010c0c580f7214a033c3a6808c825707c4127409581c2001c32785230a6e02540c080070172419204ac095205903de223874d0f49025607090ad0356023c855856b01ee3c94064812b03aa39dc36f84f1012a429a095c0e1215a06ac04790ab0ad611ac09540f7811e42ac07090ad08d6001c06480b901be426c816856b035603c407b90a306b638cc095c7030efe155207bc0fd03560bfc0a18555028a1c7438681d481e3023c85580e1215a40b42b580df213639dc05280c901763f0c36f84310e0e1c0c36288070ffa03c48538621214a2fcc2e290b081e339dc0528c211e4a037c76440e1a05a39dc04790ab09d2038485340ed88ce42a2072c179201502ce8058fb32151001e04790ab000e02cc8538e77205a038627684891f8502ce2748007800e42b404790ab015b15ac8164007a15a02b485380071e4a40b473b80958356023c855846b014a032405d80950eea1e0c251843b0882111c85490a5048a355204ac0a5011e42ac90b86c51842051436f814d1f0203cc61c805b8de64292003c0ad214e42b400390ad21520e1481681ab01be426c031808f215611ac05280c9012a426402d807a812b037c9788da6800f037c84d808f215611ac05280c90176348c00384a30c4210ec85790b111261d5427585c310e9001e8168063011e42ac23580a50eea1dc490b80950c22001a04ac0df213602ec1479099012a10cc01a8250812b037c84d828f012a4262056c0ad0165025604a824b1b4d02b685680e11cee039485480ad011e42ac23580a5019203b436086c90efe1c6c28740ed814a03c2072c08f215611ac05280e50eea1dcc36287530dd203b484d80df1e4a39dc078c15f184103b614a828f1cee42bc85880a5011e42ac11490a5008210f41c08423075208cc2ff40e5814a023c85580c90946110421e8f25214a037c84d829501c9038607080b39e4a037c84d808f2156188485880b3215d038604790ab215a11ac05280c900ee13c47e1805f036a0382072d0b1045242ba070c76306761dc429184a30876110407040a5814a42ba070d14721510296070808f017603942e280a481cb038404790ab019202ec6918d25216211b407290ad01da42945f9838b05b616fc2e484f11f86017c0da8e7701e2426c06f8f25205a1b7c03b856b02723e0426f805701ee04ac83d90a303020a840b1413983162ed418d412b817202d428b835681e342c40478621215503b604790ab01d70fcc73b40e589d2038604787f2819f023c85580bb087611046ff90a8811f) (ReplayFast.packedGroup 6 0x1148548385242e00f442890aa800f00f40218f2500764294029807f008e42ac2b580db0356154402280131f020044003870703aa07640c081830552027c805909b04d209dc07d8af502ee35e429a4041807a011c855856b01b606ac00880070082426c025920b0e0e437a025c01306363e02020c0131f02039c023803d215615ac06d81ab00220aa40ec8707241609fa01dc03d008e42ac2b580452152004401d8e76807b00f402090a70fd60142020c04b008a42a40238471035601f427880411f86455c02f8063048d014602580470356011485480631a9e20d2025c0a900263e0401e90a500960114854801100a23f0c73b84f1214e1fac03c405180263e0418d8e7722ae1b1c90587070152004c7c0803d214a012c02381ab0022001c03987eb07d611f4259856900ca076201ec0470356004c7c0801100a200f47e1831b24161c1c04580a900ed022e023803d1f86004c7c080e7008a42a423881ab00fa00440318cc6807b022c805803d0a462fea01ec4f1214e022c805808d008a42a401e8e7701a601741f58051008e11c40d5807d0022058c97785690dd2311c21d84aa811b03ec0dc80810026001c063848121620a54150829b2136428c84c8bf719ee0cc43b3408b9cee034c0098f8100ba014402290a9008e11c40d5807d002214bc60f86ff02ba091c381807783a601961ac82a517ee426a01ec0772016020404581b91cee011485480131f020044003803d01a601cc36091cf018e11f4032408b80263e040088fc31cee00f406980730e621b0203bc047008a42a40098f810a5e109473b405180263e040c0818b17de3c92023d0ad09d2011c3f990ad00a2001c23f8902808f011c856404380263e040c5804280c7034c73b404789d2429c02290a90026011c7c0405189d2429c02290a900263e041f5804789da3e3c0458fc2808b0114031813c808b0144792902d00263e040c58043008a42940258011008e10ec73b87eb0131018e81681ab00a23c940098f810316010c23d80cd0022001c20184f100823f0c3758139245e15a403b84ac80a3018c22780508117456418d406380a240b40238403201101468558045214a004403186c100a1018e02290a5239e46c461c808b214d011603180451e4901e62a98072808742ac06880131f02010c0088e7700f242a42208cdb01321b3c3f9920b011713a402090ac80f3011485590a500221e2473b404180263e0400884f10081018e2298053071a004465880631926140c804808e80c71034857404580263e040088063008a13a427890ad1f8606d415b91570d8e308473b406380c642ac22580472059018e73b8063214e01e47e184ed215a40b40098f81031615ac04a4079891240b2031c4910fe5011627490ad07d6001c02291470a46018c45d90aa80c7004c7c0801108d613c47e180ad121d011621d844b08a63c9403180451f85018e0098f81002206d415b86eb245e1d9481640479cee011c85380131f02034c03186c10d8e473c38480790302062c7928f8917de14c485287eb012101e623d8007096200442b4857103aa06ac856406381a6004c7c0803d08f60044003807307d612ba023c0131f02004480580e90306069473b803d01a6018c38387050d8a476c039816b008e1faa031d0a71cee034c0098f81007a402c0d2818308f6004400381d50ad212b41f5840900e6429436091cf2362018c1438b051f8607043db407780263e0421d844f0eca3c92031c0071065011e291914080833e4c7e1403ba00230d43c34013802600ec28480768077004c2b48011030200ec7928191205a402c0d28047214a010485580db03aa1c1c3628051a00239da020c047214a00ec792902d0322402c0d28197002606042b48011000e348c6928e770082034c0ea87070d8a01cc1f587eb08fa12bc22c87d6808f00ec792902d0322402c0d28197009e06040098007008e115c0468e770ad200446918d2501a60754384805120c608cc84d86fd0fad01463d884571a463494846826f00a2426c84c87b71899011e01d8f25205a064480581a500f206040098569002242ac06d81d50e0e1c34362871b008e429c0318469120a39dc3f98fbf01160a9c83188f12135011e73b803b1e4a40b40c8900b034a004c2b48011030242ac06d81d50e1a1c6c38386c5032e001c69280471f7e418c3ce8699011623c4764840117cd022e21d845301da128a023c38b00763c940c8819707d642bc26f8f570ade1754045403b8026011c852803b201603d428486f2812b032c0088c21012a1b1c8568709109d02361fe8cf4807740b473b803b0196011c8528087002606042b4801102b628040ce87070e0a1a3c362920b245e308404683eb0876028400980110ae21c4485681531f8603bc13f40a18af213a43f94047808e032c73b4047802602847e18047073a06042b48011000e39dc3c490ab205a10c438387050d8a48bc610808d0fd642bc21d847d2561028600981810ad200440a984ed215a39dc81681ab03aa1c1c36281611841026661080cb17b9025606d80110076308436186c7245e1c240468cdb140210ec05940918f6e2c12009c0130105023e40e90aa8117001c8318233011d004e27f8503002642ac26f90a501d6004448f4013802613fc25540659f1e429a009c43b09a2137c8528e77000e40b4069808b0026))) (q (ReplayFast.packedGroup 6 0x140421b85f516c1019e27e84ff0c8a000c3418501005219ac25f85b707fe019c04284370726394c1a180f909f602ec24382f901e9019e1ff82d9004604c417a82f30df21aa436981f90522016c789927b0e6a0b8c128878f03c201d202dc3ff00460bcc36981310df207e414882f50d5201f434182d90d42039c06c923724061a94238848d0db9015e00f82fc8053140401480570c9a18142d984ff0b5a17d42db88390a0607dc03484fd059a192412a84bf00b613846a38107067a0f94033409b9d0e29ca033c4ab058212ec33a87bb0f8245d435c885d05aa0e5c0b78a7314fa23ec17882ef05da073c58d87bd00ce1e5c40f405b80ae140c03481528053140427f806900ae0b34324866b097e195c270805b088a026c0348157097e015c27082cd0cae1924335805b0a06060427e80ed05e20c944488359120217dc0e5827520ba424c76780291fe9026e034815704aa351c16582cd097e015c270811f006e195c324866b00b613f41f285f3088a12ac0e587a30c2e4492034c057059a0b2c04d806882af140c02b815389fa138c0fd409b8c0e3d3c04d850302da00dc09083931ec501a62818057059a0b2c32684bf0c0e3d3c04d816d006e048475488ab085601a202bc2cd0596192402b87e102ae01fc01b80a707620e2c1d684fd0a0216d422284ab0bee03b40e582f105de0bb476791212226447c82e8ff5217e034c03e846f02963c62076c4ab0bee12d40a980ec82af13f416582cd00ae1f8412a84bf09fe140426f81a102fa055c0ae8c87098634cc28b415d85960b3402b87e10c9a19ac12a84df034215940fd41579ea6181c078834f02ad015e16682cb0c9a095425f883909fa026c02b8059077e014c2ba850101e20684318834f02fa055e0e581891331026e12a84bf0c0e026c16f80551ea5054e2ac8195250e0c02081c5f70e5903b62f688a2816b17dc22840a186e61a7a034c2cd03be03e48bd4041888a072c2558db8807700dc6a381208057140400e802b0066140c27e86a3097e195c33580a1064a15dc1ff80410b8200ec1a78157209500ee12a869f025d002e0a9870b037a057c2b3813f0cd60b3418892e703ba0b943e686570076132c01580ed00d202d4372800b00ee040a005cbef25ce0e743e1800b121a23ec43188ec81db0b3409f830b0cd60c440a9870b05ca1f3432b802b05b203b45f287fb2686037c2cf86e50f860572076c03b02a61c2c97382e5059a1f342bd8501073a19ac05a86e502c20f0c0b180ed00e21e9a076c0ed11f5058e5ad836110c61d6c3784161888a379205ac01d04aa05841e180b50b3e0e820b0c0311d76181c577415f82a61c2c0de85632375057602585ce814304fc16680310cd602820abc1c90399054e4ab896f059a00c4015803309960074286871f0caa0ffc03b83cc818f0f041d785170caa0f8c2f48587018e132209ed2df06f504e66308c630d2d04ae4108c16824f078c4b84119824a334c62b86a300064152082c4271aa103de0308fae81eb21b42f340f38d46334a078c455095503b6471890d11de24d40dd893a81d7130464789370a7503a694c8b0081cb22b453e40e185662282068c1f7020e0fdc05140cf8fa61f3c27f85f4819b161c0b440cb86663a72063c58f153502f60d68fb4805f0ccc01740b9912a006205ac68309b102ce19f81f70239000e3428002815b0acc7ee40a99cc21892052cc191b820fbc6d940a1864a0d7204fcc7f0145026628d8082812b140400840918a02020a047c0551f75023605f861e81170f0c1db85f280f319ac6cb40778caa3382032c8eb143a07f453b404b8b5e012a031c67d210901466a583c3111e0c12027c04f01ea0644090404d866602740f48158808f196c10185ba808b11a44094043857208340288043055a011a021c051008a010c10682b900ca051403190730c4641f418e82d91cfe149c314858319e21f940268e6480cb010c0228051041a0ae4192907300c70acc74589c080a31d5c15980430a4e1d5c15c805103622b3a028c5050a1217dc19290d4809b16dc23680d7187a400483c86c10b9a1c3c1109060809723b40fe88f8808b218402182b90cea1f143a5804b0eae0d8c02285ef21aa0c9418e815702aa051416c8050808b218402186750f8a1d2c025875706c60ae42db8045064a43542fb840d080e103c1f590cf21a2434c749804d0e9e0dfc27a84691e561d6440c86b3029a052c1d58f8b1f9e13443b4404590c20ae402290d500bf14342fb4045828a218402186750f8a1d2c025875706c60ae418e82d9008a17dc0ab815500a33e447ec8ea102f6034c90587070a4e06342b68430808b0fac0a286750f8a1d2c1b1831903521f0435c92c30f761c8c29386250ada11b4150805104be01140308efd1081011606d804480a3036c414882d008b0114370404b90c2083415c8047a0e6241c3074045920a1c6c2a784a280871c94106867d0572183c83983250a3a0ae410687250cfa41cc192860f0a32020a020c81b18ed00f68718ed50466425a01dc4ff0a0a020a009c0bd037a041401b40118a0e020a003d02d000e017473b4007808e00f4855856b01b601148548471035601f40098f810022001c48281810306402c01e90ab01b60114854804708e206ac03e80131f0200446158d5b1f85001e0208fc3000e13c401e90a70fe6) (q (ReplayFast.packedGroup 6 0x8628080210322045c08f808109fe001425f8657004a00a4333824107fe327416781e71a3a01245838605114e1c540158102805300a401580250a06001479084ff007a00ea015c4fd004a00840c8811709fe001412a88f5095600ac8be812f2526028201ec4ff005217d4012872c8077185c3cd891e8057038c25586070b6100a626f8020804b140c0028320804312fc270802507160ed42618021006613fc28180051e42195c0148667196606f48be8714805313fc27e80250986140c25f84e1076a14040028f210bda12ac3e1881d0051009601585010a0600147908dc300764a4c012403b897e138428084fd0a0613fc002825500760f3c4b585f71b6e0894020403b864206846e88277014624f2015c0050056001400785010a060c8c12a8351159635f401e8ca7007500f628084fd0d3e201201dc4bf09fe095402b81a0805714040078503064613f479084c31ba2120c49140298bee0c8488140138f46185c190867e80174c0c146400589fe195c25f866b0052016c00580050a02004c2f98346802716d447f4005800a195c335800b097e454c02d8db70421001600580050a02016c25f80130d06191433583ff00560bcc17c8260805717dc2f140138c8a19ac25f84e107fe314c54885e2800b0014341800b05b212fc1eb83e507ce457c783801309fa1384249927b09e21ab48fe86a90dde0ffc36e82e305e611c40778b490da605c41378e1503f248dc9014013897e002c6db805b079e3c1c341915f07ae001428182d909fa124c20584f10d521bbc35083ff0dba039c03e82f3036a11c45a486d302e209bc22b8e1503f247d4901400b8a0613fc25f803509c2019c01d803509fa016c2808029007a002c22288b10f9a072c00984ab05f2440a009c5d312023ea47678ff5029224f2005c03b007a088c033801304aa00a401a84fd00b6140425f86570c0e0b7c26187d9006e04fc029802b05e624dc04e80230bae002c3f340538c0e00a412a865707fe0c2c097836704a231e201ec03b00ce004c02d850104aa00a401a84fd0cd612fc32b80410c0e0b7c3ec803d07fe15dc133403d84aa181c3ec866b11620d94666826680570a344588be48027019c02d8501005200d427e84bf00261a1c30387cd09c203c42bd839d064a3e648818eaf039620740a486751fc61eec2788793096a16545ad40138a0200d427e82dd04aa1f6401d802900b6140433584bf0cae004c1468053007a1a1465f8267079e1e04015403d9da21a5a009c2550fb2016c32b8069126e004c0b88696802700ec13484dd00b624dc02980df00ce00a401a85010cd612fc32b86850f9a32fc13383cf027e115c04e803d00ea01bc00984e926861782037c0290d0a1f342e9806e80eb057c247403d8ba200f2034c4bf00ce00ec27e805b0cd6195c58380691ecd01be33585e109e202147c14069960e19143418e4325ce0f1474c896b22be1df422f4057916e138201dc05b0a0217cc01a805b0a0200a43358255097e195c01d860709860d1c3e6812f0b2234740f78285007a2f941b6806e807b0c946c1403b806a016c014866b097e195c1a387cd0722138201ac66b097e195c01a8687007a45e4113803d007600a401a86870f9a181c02d8501097e195c65f85c11bd213f4255827516b611140e58a4f0402424a01ec03b006a181c280803d09fa12ac03385e1250e11141708bca807b016c01a85010c0e17b422286170f460d1201dc657097e19ac014805b006a1a1c3e680570a02181c27e8889007a00ec03f8cab00d2210c0fd40698bda114202bc39522f2176c2c8403b897e19ac01480350d0e181c3e684fd0cae0e54444803d04aa00ec2c78d1d110a0fa414180bb018a0c2415f403b8076045c0fd403d823e07ea01ac03d04aa016c28080290cd612fc32b84df00ae1f3401a806922f216442e085db00ea0c2c12882bd050901d6179839f1192247a034c03d0cd600a418880570f9a3e0c12a865706d61a5a01ac02900ae1f3401e82550cae00d42c6869700d23e0c3358029011901a602b80290f9a163401a822680af016c28088b0807b137c0338347007a04fc3358255097e195c02b88c31846048202bc057063d00f603384fd027e09543ec805b0a0200a425f8657023e13c42768069014e03340898ff300ea04fc0668f63009e00f41cf9019220244145ad88370a5e3fa4525403d895609d430b869f08422f9401e40cd87fe49bc01140a7805219ac32b80a7013a0d1c2ad40a784aa01d65fd819c80d3047c0a0813f00b600a433584bf0cae1a0c5ac8de10a6a09cc1cc88b91a3a2c1a033c05b0a0217da02dc05b09fe140c034860504aa1f64033813f014e01d2033c2550052016c3e6850300ce162c25f80770cd621ac046c227010b0dac18840758a0232ba034c02900b61f342d18067097e140412a807500d2138203ac5a30c0a195c18282bd07a101a60338501064a00a402d84bf00ee1814335865702a20d9468a831080cf13fc02d82550cae00a425f80770f9a162c2c486050a021cf403383cd20a60302033c6570cd600a425f805b00ee1b9c09f87cd0b16162428085f50e7a0f340668b4d0fbe229404688da80b70ffc03384fd005201a401182f305ea0b64098805b0d521b4c0b8807d24f607e417180d9246e0a4407792030d4a119430e406980ce13fc00186830c0a) (ReplayFast.packedGroup 6 0x2c2042c65514ee195c5d0889f13721de404240bf8caa1a4c34586530cae1a4453f8bab17a6080405f8d8f19fa17dc351850d127a334c0868138817f194c32a8bd314fe080432b8bab06422c2c20f83a30a1a0242033c01d0caa194c10680670cfa33f4190805f018d019e32a8009071d0076066806701921a443498ced0ca60c7405986550c6e18cc31a863917ee231c10e8ff7017e0d5440688bf0a1a00740a140cd80ce194c18e8d7b001e2b2a064c653063a1954106806519f9019e16c80b30caa194c0218bf7057e231c12980c9019a0344048900d19d6374c80d8d8f0bb20c9417982f91bbe05146d28ca108da0a8403340d18b6e194c32b83eb07c61434192906d210633446c38d8108d202ac24483df1afe32243ac813f245e3adc3c69076819b194c32a804304a618dc05f880d07c6143419290831b0e3604055840d1afd02fe3298655012217dc6e98c190f520caa00dc6550cae1a4407180af017e006c25740af8c6e18cc05781668167195432985ef0165032e32a86930d16195c348885f024a04e2063c6550ca621fa059c0b30ca6185c3d18dde81772ff40a58cd08167195430b8ddf01664b8c68b80bb018e182c0f940c78c162f4205dc6171bbe195405d88d5179902ee9718d170476195c30b8ddf10de1a4433a87bb0f261e840f98825074a316c1ce8b8508264be423040b38c2e377c6a980b317aa195446a865710de19d43dd8793074a2e1405d85f90cea1eec3c9859703ee20941ce87a11902287c7468a368177153424a40b38c1619545e8857d0cea1eec3c986a714f9024605980910a0e02ce5288b63017602cc5b18a510cea1eec8ba885d03ee07f4051812d13e902ce5b18a511be226342a68543169600d41e180b2817b1cac068885281773fa45ad404981321a740fa8a0b001a23c40244063841a018a017c02f0ff5025e0748a72808f025c2cd809e802302f40088b1f025a02ec32a80471642161c0018795109a21dc08080c582363782008ca3f00223fa459240bd80222c944f38acd0cea1eec8ba8e41147d011e05e8011164a196c0088b25008e16145914047808e1f9433a87bb22ea28fc1169299159902f63058b22817700440078b24814f29cc5e38a1704ba2c02050c7d7072d02660019052811b27340a78a388117082442680a2810b14fc01a4081818e1fe203fc3311a1a066c784887c80fb00d41568541170e149457340759b7a0cf2012c02501ed01be012899e80d300947e24067804a205202bc0250dc1014e0128246806700943b14031804a487200ec4ed09fe03ec01987db01fe0fac07e84f1027e01dc07d8033003a00c480c90fd22024414297876108764102018c0ff01fa0074018822b0b7a001c5fe8c43045e33f2026c2ad13e500be699802e8093181400186d4806b00d40298bba806b29ac01a804903fa284201ac03516a2013413586710f7645d42888b9105ae043428e892c809b00d45a88bb10a8a13fc5c8404980922ecc0268b9100de36a4026c03509fe2d42024c20100921cac5c88005157500d604a8bbb006a01345d94035812a2eec33a87bb22ea00d402b81f71a2229aa02bc035012a2eec33a87bb22ea028c5358df7142204b44d6854d10b62e4408a892c806b02545dd83eb1576015c03480a30c06019c4d6854d1722027c04b87b9022a022c2c48035026d019e04a8bbb00d2028c02b8bb70cea1f0435c812d142248a4728405780ae29ac4968095177619d43dd917500ea07dc03340758b0e02545dd86750f760fac051809f067e2e441ce810d09ae18ac3174057812a2eec33a87bb22ea01a453580a30dda2e442a689ad025a015c508406f825a15344d6406983ee02545dd86750f7645d45358067a5322be202bce4115f1014e28085071b0a2e42027c0a3171e093404f404980922eec026cfe914d50126535804909a20262024cb51074601240fb8205142219646d18607066605643c0823b0a8a2ec434c8bb90df20f52024c41f15f101066698657109100f634e8d490696172a01dc09d186100de083804c8057205c2b9804f04e500a65fd92e704a2328c0188f1d0621009601286750f761cec42586d110e1009604a88ca804313fc27e84aa8027008412a819b09be13fc28180250a02001432b802906a2462c91d801304f21814015402989be13f427f85030a02001401480130c0e1814255802b914e0c840814013804a008472384df09fa095427f84bf09ee045c28080050cae00ac2558013006e327401d82cf17ca1cd440140378482161c69f401389fe13f426f80211c8e00ac25582550a0612fc27b81170a0200143d685f50026202445383210e59004e00287ad09be140427f8037114e13fc27e802509be0084723802b0956140c25f81170a02001432b80370bea09d42778713109211140094037804a045c28084bf04aa008427b84ff000a195c39a85ad006e0b3c73c85f48077001412a84bf0cae199c64e82cf03ce32d2015c09d0b623c52014c4df09fa13fc2818021097e009428080050cae0c8c0078acb21ca3a8c5b183f307de43a487380cb156e11f427784e90e260e247b140258a02008428184ff000a12fc27e84df004a0c8c0078acb038d0096341863d1c8e009446880231156220a012c6d705c61a0c0c083d709e213a48af86ef0d521dac7b180bd156e1c0436d8243043d)))) (q (q (ReplayFast.packedGroup 6 0x432a800b0036001c3298d6d17f2350468f8d59202a35cc2fb8031081a3582019c6c91d7900c62db80010ca60f8c6b2846909ea30f43af81450d620c8416c845a804f001c00086550ca6009c10681e525e2094c621803900b200c46b68bf91866358460b844707e635cc1f68091080e3592018c02703ca310c02c80390caa083412992f10016001c3298031046234d46168d291a7a305c22385f707da101c6964031800e009c97881e51886016401c8655041a094c00d865318222f6c6028621182e111c60c8c1d07da1714604402780160072012cc0907b613d4606401d803a00945f6823119e500961198026803b00045fc8cf9045e347a00dc0070ca619542f78dd3000235cc31086171bbd002e00086550ca6002c2f78d2f183235cc00e80010caa1a4c34881e30081002e00d8007006200cc005801b000e195410680250b8e0072012c655041a0092019c01b000e17342ec8dd30c42377a005c01b000e002c018cc190b8e30743108c108017006c003800b1b7637042e386211b89002e00d80070062171c80d80910822002c00e403184a6006c2db80070caa18dc31986530bba17dc1f58031006600fc6da84f50eb248bc60b82331896049c68c403f8c42006a019c001202a194c6ea8dad052a11dc61e806f028a361c19082f305f2367c0d98c9a8063002c012c0250466343a012c6210466346200dc5b7000e000434986911ae635b45fc85cd0b8e035c6b28d7707e200940188c3300660a147d08d59016e0be46ae8c85054206cc037806b00363582019c001000e35cc2e68d651ada009467c865500c900c60008d731ada009467c83f10122195434986530d22021c146867d088a1034231402580021954329800b047a049c1068d61007230cc129812a8037401c6b4400b80b208f2003c0071832103c80640078002001c00d840f0015006e003900d0035001e00386550ca6200468b401d8466345a00dc001001708cc6b940078016001c201800707d6006c00086930d161a4401280311ae600fc04480331942007400086550d261a440f182f91f420106577820c807f00046b9865518a60072019c0011ae603540a48ebd0d8246c401982d9026500ce019803f0cf234f201fc001046235ca019c6370c6646242f14031881e001a012c007081e3062003c091201a029480680010caa11f460c8d730b6a0fa427484f11bb2328400385d9003b08c469e4007836a00046b980d500ba18dc31986930d161a446ef85df052a11e400380530112455c0a482b68017016400086550d26195c348820d0b6a310c1e984570015006e32a86531002363a003c0550479000605985b70caa194c32b8067006600fc09d813f000e011402584f109da17dc1f5840d081e006c0698001045e34b469c8d291a6a11d461e880f029a30b472c8c58803701746648cdd19aa339c6718cd9053a06dc23a80d707ba4bfc02b40018096195400e8067006618cc0038653016600fc27885f7081e10341f584ed008a017409f8141027616dc15186930c6a195c31c801b1a66489c2da820d0082017c79c825308ca30ac7e38025000231640a680be804b367c6ca8d99015630ea000c0d300ba0a7401280310d82485c00083df029a31a200dccf31a2634246808d051a1e11d414e801b07b9017e32a8d330ff60832025c0330c6600fc0598637009501160198633007e02cc31b8045009713c42f140458066001c01f80b30b6e195432984f109da30545f88be91812300423a8061053a17dc1f5840f07be304400dd2ff00d1001e00e836917fa00fc01980b30c6e18cc27885e300ce00fc0a08033016613c427680070036320a003c01d06d200fc2768d8b09e2360466880d30066001c05985b707d61034207822f1afe361c67e856b244e011461b403f8066019c00e80b30c6618ec18683691ffd00ce00e8359016616dc05785c70b9a00fc0258a7900be0da4039803319ba33bc63d8cd5054206cc80683eb081a103c66c8ce301ae01ba019c1450ca6195c069814d0296313c64a8ca5191a049423b82a1035206040188033242e1c0c1ef81d707d61eca039c0b30b6e19543298be317d230746048c01034e0a842fb83eb081a103c6028c1101b601ba02fc0bb1911012e05786550ca617dc0338303003a0be405980af0b9a36042e38d911af60b641ac85b707d6432c3ae9327069213b46c5403f815e02cc0338223042a0a8c32a8653007e04ec17c8141027e24f447d80bf040207dc02587f10196111417385f6807f02cc05785cd0b8e019c16c85b70caa194c01f80b117c6307460481a700e500fe057821505461954329803f00be02fe49e87190ce900fe01f80b1816602bc2e685c700ce0b6400e85b70caa194c6688cdd19de31ec1b48cd5036601ce2fb83eb12e500fe05980af0b9a171c00e86550ca6034c01f8c89192a32941b48477191a06a415085f707d619ea01fc0d3007e02bc03382d90caa194c0d3813522ae1b1c7bb8072815f019c10a82d9003a0d6415186550ca6195c6c7836906260be46d28ceb194206a4057893d11f604d433a920b0f821c1c9618235046e0804494854d124d02be0a58c18810b14240414067803a195405f800914ee2b143e3801d0faa019c05980bf0012195456291310f7645d404287fb14ee195c5d0889f137218dc329844502b23e847fb80af090e) (q (ReplayFast.packedGroup 6 0x10401d804d0cea1eec39187c10d7211243134041803e19d43dd9175014607dc4e6929913c500ee00f80a30cea1eec39181f70076023453e403b807a19d43dd91750032007c05181f71c060b5c160869d0a1213f401d82e90b42012a01bc0a303ee011a00cc035006e010400780190ce5011e33a87bb22ea297494c8ae68083007c01b805b1b5100de01a80370a8227fa01ec505001100de03e8e968063145c404803a805f07f416b818f04c5005e27f8016805b007c01384ff002e19ac37280290055009e27f805b002d007e016801f004e26e2016c02d004e152427e8bc0805b007c0138cc2803f00b4013801f003200bc5e0401f804e2f4400f8b02805f009c5e88a770ad219d43dd8b0322ea1cec00f80371b9500b63368043005a19d43dd873b22ea009c53b8037160500b633a87c10d72009c5c18b35015a03840488bc10a222dc2015c66d019e0d3a014c04f01461f3c3ef8046802b04b405182070c0a0ccc0608209099a1a0c336858701020104284809107ca0c9400a4027805200ac2a58027088a009c33a87bb0f2600b40fb84a0805b009c015802d0a962e1a016c0270cea1eec3c9802b22ea20941d284d5254a2972015cfe914cd00a62d280050591009e7f486750f761e4c07281f70f4229f42d2857f104a0e746408ce500520b2433a87bb0f2603940fb87a114fa16942bf8825073a32043e086070f26164c0a3895f14f615342a1866914ce00d4013802b1fa100a633a87bb0f2629f4412839d01ca07dc3d085a50afe3204016402789821f7c64784c305be0e7428b805d0b29007e53b88651439006634e801f20a604b40fa8505007a012435f8213004e09dc00c81f90d4a4a1c9458f3a804f007c82986450c0a16cc09685050a121a740fa803d00920cc430083ff06d202e414280290e22066a00fc5050a0e1424198801f005e1a741908031027a22c401380b48063007c13e88b1008900be00c83ff04fa00c200fc0130a0e007c28483310d3a014c22283cb033a0d2c49e85f7018621648798f2105f6066417c8249001a131c2af802e805713fc28a8123005501762bd8b58806f4a6495281f7006d0006000807e80b30004062405780020462029c0010ac1012e000810a808b000468640418002206a01fc0010f2900ee00087448073000430d403380022caa018c001107d009e0008a8c804b00048a9401d86420d0200ac0010fae02842d484b4801702442d6872d073e16242c38bfe8013142400b8015001219b4048800f06420ffc00e800b004a00c429080270c0616ac8c4872d073e1e7c764402783ee009a018c66d0012005400b8321003a002c01283ff001e07dc2d38521004f00042a68d0d0e56234a012c00107fe0244038810d1d5e38342ce85f50cce2042005c001002a19b419083ff0122003c00b81f7001223ec005867500e2169c3e092c30a4208e40128d0d055a04944678e0c803b0054336832107fe024400b81f7001200743e092c3004e23ec00580710b4e08e401282ad1389009e3368017012200743e092c3002a0c841ff800f03ee0024013807104723abc15185a70a4200640928e0d021200941568944804f1cac47e4025800207dc0488eaf047214842d485f504aa02843eb85c51d561884758401b8a06023a00bc4fd002e006c00a81f712c5005e281801b002a002433680910c060f0c2ae80170df6136c19083ff00ee17d47a5839e804700046b5820b0bea079c41e401b8026140c00d8873001202f400d8091001200540fb866d11ce041c27e84ab02da01b42d48889064212d200dc0010012180c00a81f70cda0244007801b0a2a1d0c686401b825a006c539872b1585006e1e1853d006a047424e8a691399005600480a30036005404f87d3111e166a00ac0090036020c000800f0662028c3018d0d1222191c31e86450c9219445c581af002a3cec5ca8022803b122c338401b8012028c00d87cf0a561f4a00dc1110012006c04180a30cea1eec8ba800f01321534175895e80372acc00480a30cba19c43dd9175001e299c35b809901050026007801b004e00740048ac5126a1ffc5d0401d89fa002400e80350a7a2f0200ec009003624fc3dd9175003a4a944298a8a803b002449f87bb003600740048107004e1cec0128331143a2c0c5e88ffb02b603ac0cf40278a06021200ec01d0012006c0138025958a26e40c38934803b007401280278a06007404140258cda004c290401f80021a7419786070076415404e88ab1222308c78482111ea5007600e801b00120244562865d0ce21eec8ba801f1706324401d401f80122b1432e86710f760cbc24c8c990546003419b83bb1605007600d8009158a26e4161865d2556042408785151269006e0048a7680170244336832104ca23ea003c88103450006013801b0b6e002c00380010caa1a4c3298691003a08341448031003e30445f88bfd17ea018460c85f707d60094019803907c6302201ccc1101ba11a427a921702aa01ec5f181a717d100ce60c840d180900962db865306420b6422d871725fe188460e85c50049007e34880010d2619541068aef003e0a242da86a30ca6195c80a82311a6a34f42fb8033028a03cc62c814d199100ce1f58d3d0b6e00cc69490010d82473c27a83e31a5900ce32a86570ade401c8438d2d1a62027420a812925fe00cc62c4031804e) (ReplayFast.packedGroup 5 0x10400a80110e5e151c35c8029225a00da012c11f022e004c00286bd1012137c00c85b30d1a07aa00cc501000a22d200bc501001d001628085030056001425f8045005a005c27e83c3076a0ef4027803b0db600642c3803323462cec1058039004e00f40fe906e803300ec2fa804d1d9d005e27e8005097e00b4335801903ee082c01280170a7a00a41568048803313f400284ff0056003419f80530a8e0062016c02b097e0f24637800e8057140401f4015806200bc00a802b005a07441578748807f13fc2818045000a00fc10685f7009a39c202bc03f041a17dc4184053806200bc4328014808f0c84023401180220b4a027c3bd0ded01360388090806b127404840178d0600d2007c04d001e153400b404d89fa00642a4800e803f041400f4011858a0b0c008401d803a152c00b400180022f4a025c0011615012600080a6808f00040314045800224f2020c001013500fe000867c807b000424d403b8002072a01cc001108d00de0008b2e806300044fe402f8002296a016c001162d00ae0008b7c8053000450b4027800220ba00fc001158100760008b88803300045e5401780022eaa00ac00115c900460008a8e801f00044df400d80022f62004c0011445000e53f8001801200b401a801f0012003401481f7000219d43dd9175000500360068009003e016c004800f003e00ac00487df0d06003400f8c57230601d2007c00f0cea1eec8ba80090002007c01581f70a92025a007c0350002003c4a586750f7645d429e809703fa29ca007c00d0012016c00f400d802e00260008082800714f404b40018032000c33680010012003c34e83310a3a0072004c01f002a180c00083b903da021c7a780190126129c41d8af7000619d43dd87c10e461ae40138009054601340068f3b090a26aa004c03b03fa098a000c015003e006400186030002209c5c784910d06011402685268003007c00c84fd0006002433a87bb22ea00044348011006a14fc5048a671c822bc2008cd4d18fa00c2000c6750f8a1d2c00a801f003213f400186030cda35ac8c18c570416202428b81e3007200d400080790a7e0cdc5048e230021000634e80010a12015a013c9cd14fa0ab4054401989fa000c00c87bb0ce9006639191750032153450482ad005e0d7a00cd17512960d7c72089768007000c00a801f0132003c013812d104617f2001c015003e02640078003004e04b43018587011600fc19a80c100b217f200ac01f00321a0c01e803720a6010400a805b1335010600f80190d0600dc82986750f821ae405181f7008e141404880ad09322ce40bf8b36807728843f48a1e806f007c05181f7006e))) (q (ReplayFast.packedGroup 3 0x1f2402b40198a02002c0098042802f0084008c5030a020014190801122050056539801f0051004628084bd0017140c2808005064214040058503008a13fc27e8c87007612ac7cb8eab029a411a005c5010a0613fc00280150c060f0c0088321001500462818011002e1bec28084ff000a12fc19083ff00ee17d200bc0150a02140c008805509fe001425f8013022e014419083ff0045005628084ff09fa00ec25584bf002e045c00a801100aa00648818d890045005e008801b002b1404281801109fe001425f860500261bec19083ff00ee17d426f800a8023005c2808503008a13fc009800509fa0094294803b020e) (q (ReplayFast.packedGroup 2 0x219400140058a020014009800e800b140427f8011000a002c00c801f0036000425f8015073a138408380171d35007e01a8028803700d453940198a2a17dc0234015806a005200bc57f00190046280800f002e004400584ff0a06006400d845706620ac200dc00b0a02140c022801309fe001427e816d11ea) (ReplayFast.packedGroup 1 0x95000a003c00e804b001a0024001812d058a000462081f7000d00260258009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41277 : (runProg 6 (evenMask 217) (s41277,get4 s41277 0) p41277).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h52 h56 h63 h64 h68 h80 h84 h87 h90 h93 h107 h108 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s41277 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4068 u93 93),(R Z7300 u80 80),(R u1 Z4 1)⟩,⟨(R u20 Z879 20),Z5269,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1847,(R Z5994 u68 68),Z1847,Z1847⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6731 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4486,(R Z7524 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R Z5418 u93 93),Z1121,Z1121⟩,⟨(R u71 Z2013 71),Z6184,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3119,(R Z6813 u68 68),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z430 65),(R Z4814 u93 93),(R (R Z7757 u28 28) u52 52),(R u65 Z430 65)⟩,⟨Z1381,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1381,Z1381⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6366,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3449,Z6910,Z3449,Z3449⟩⟩,⟨⟨Z652,Z4985,Z652,Z652⟩,⟨(R u1 Z1666 1),Z5741,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2515 57),(R Z6542 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3752,(R Z7097 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4200 u93 93),(R Z7398 u80 80),(R u65 Z23 65)⟩,⟨Z943,(R (R (R Z5309 u63 63) u117 117) u127 127),Z943,Z943⟩,⟨Z1893,Z6030,Z1893,Z1893⟩,⟨(R u56 Z2888 56),(R (R Z6749 u68 68) u80 80),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z295,(R (R Z4588 u63 63) u127 127),(R Z7586 u52 52),Z295⟩,⟨(R u7 Z1149 7),Z5454,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2049 56),(R Z6226 u52 52),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3318,(R (R Z6837 u52 52) u68 68),Z3318,Z3318⟩⟩,⟨⟨(R Z487 u90 90),Z4852,(R Z7835 u52 52),(R Z487 u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5612,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u108 Z2294 108),Z6408,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨Z3524,Z6952,Z3524,Z3524⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z5015,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1724,(R (R Z5778 u63 63) u127 127),Z1724,Z1724⟩,⟨Z2593,Z6584,Z2593,Z2593⟩,⟨Z3803,Z7153,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4289 u90 90),(R (R Z7444 u28 28) u80 80),(R u1 Z39 1)⟩,⟨Z1038,(R Z5345 u90 90),Z1038,Z1038⟩,⟨Z1928,Z6074,Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R Z6772 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4716 u117 117),(R Z7630 u52 52),(R u71 Z327 71)⟩,⟨Z1235,Z5492,Z1235,Z1235⟩,⟨(R u121 Z2115 121),Z6284,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3351,(R Z6862 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u107 Z538 107),Z4924,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1559,Z5661,Z1559,Z1559⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6450,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3611,Z7037,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z749 71),(R Z5195 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1754,(R (R Z5842 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2643,(R Z6646 u52 52),Z2643,Z2643⟩,⟨Z3862,(R Z7213 u52 52),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4370 u93 93),Z7490,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5375 u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1975 u110 110),(R Z6130 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z3046 121),(R Z6793 u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4749,(R Z7725 u52 52),(R u71 Z364 71)⟩,⟨Z1359,(R Z5536 u93 93),Z1359,Z1359⟩,⟨(R Z2187 u110 110),(R Z6328 u80 80),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3390,Z6889,Z3390,Z3390⟩⟩,⟨⟨Z606,Z4953,Z606,Z606⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5704 u63 63) u117 117) u127 127),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u107 Z2434 107),Z6502,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3651,(R Z7070 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5231 u93 93) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1791 u43 43),(R Z5960 u68 68),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2662,(R Z6712 u52 52),Z2662,Z2662⟩,⟨(R Z3986 u90 90),(R Z7254 u28 28),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4082,Z7313,(R u1 Z11 1)⟩,⟨Z909,(R (R Z5276 u63 63) u127 127),Z909,Z909⟩,⟨(R u108 Z1855 108),(R Z6002 u68 68),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2825,(R Z6735 u68 68),Z2825,Z2825⟩⟩,⟨⟨Z267,(R (R Z4510 u63 63) u127 127),Z7541,Z267⟩,⟨Z1126,(R Z5424 u93 93),Z1126,Z1126⟩,⟨(R u71 Z2021 71),(R Z6194 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3199 126),(R (R Z6819 u28 28) u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z452,(R Z4820 u93 93),Z7769,Z452⟩,⟨Z1389,(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),Z1389,Z1389⟩,⟨(R u108 (R u107 Z2275 107) 108),Z6374,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3472,Z6920,Z3472,Z3472⟩⟩,⟨⟨Z657,(R (R Z4990 u63 63) u127 127),Z657,Z657⟩,⟨(R u1 Z1675 1),(R (R Z5752 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2541 121),(R Z6552 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3757,(R Z7105 u52 52),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4229,(R (R Z7409 u52 52) u80 80),(R u65 Z27 65)⟩,⟨(R Z967 u84 84),(R Z5317 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1899,(R Z6044 u80 80),Z1899,Z1899⟩,⟨(R u57 Z2939 57),(R Z6753 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4644,(R Z7591 u28 28),(R u7 Z305 7)⟩,⟨(R u56 Z1191 56),(R (R Z5463 u63 63) u127 127),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2069,(R Z6236 u80 80),Z2069,Z2069⟩,⟨Z3322,(R (R Z6842 u28 28) u68 68),Z3322,Z3322⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4867 u63 63) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5625,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u46 Z2300 46),Z6418,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3563,(R Z6980 u52 52),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z713 7),Z5029,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1735,Z1735⟩,⟨Z2602,Z6600,Z2602,Z2602⟩,⟨Z3823,(R Z7165 u52 52),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R Z7450 u28 28) u80 80),(R u1 Z43 1)⟩,⟨Z1049,(R Z5352 u90 90),Z1049,Z1049⟩,⟨(R u46 Z1939 46),Z6092,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u121 Z2960 121),(R (R Z6780 u68 68) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z334,(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z7646 u28 28),Z334⟩,⟨(R u57 Z1248 57),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6298 u80 80),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3359,(R Z6869 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z548,Z4930,Z548,Z548⟩,⟨(R Z1578 u63 63),Z5670,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6464,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3616,(R Z7043 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z770,(R Z5203 u90 90),Z770,Z770⟩,⟨Z1758,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1758,Z1758⟩,⟨Z2647,Z6656,Z2647,Z2647⟩,⟨Z3868,Z7222,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4392 u93 93),Z7496,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z5390 u90 90),Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z6142,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3059 121),(R Z6797 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4771,(R Z7736 u28 28),(R u1 Z392 1)⟩,⟨(R Z1364 u28 28),(R Z5544 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6340 u80 80),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3422,Z6893,Z3422,Z3422⟩⟩,⟨⟨Z620,Z4959,Z620,Z620⟩,⟨Z1637,Z5711,Z1637,Z1637⟩,⟨Z2454,Z6510,Z2454,Z2454⟩,⟨Z3663,(R Z7074 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),Z5239,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,(R (R Z5970 u68 68) u80 80),Z1814,Z1814⟩,⟨Z2695,(R (R Z6716 u68 68) u80 80),Z2695,Z2695⟩,⟨Z4010,Z7267,Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4096,(R Z7333 u28 28),(R u1 Z15 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5291 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1867 u68 68),(R Z6010 u68 68),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2837,(R Z6740 u68 68),Z2837,Z2837⟩⟩,⟨⟨Z287,Z4530,Z7558,Z287⟩,⟨(R u7 Z1135 7),(R (R (R Z5430 u63 63) u93 93) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z6202,Z2030,Z2030⟩,⟨(R u126 Z3204 126),(R Z6826 u68 68),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z462,Z4828,(R Z7780 u52 52),Z462⟩,⟨Z1393,Z5600,Z1393,Z1393⟩,⟨(R u108 Z2279 108),Z6384,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3501,Z6925,Z3501,Z3501⟩⟩,⟨⟨Z683,Z5004,Z683,Z683⟩,⟨(R u65 Z1695 65),(R (R Z5767 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),(R Z6566 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3775,(R Z7126 u52 52),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4256 u90 90),(R Z7416 u80 80),(R u65 Z31 65)⟩,⟨(R u20 Z976 20),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1919,Z6056,Z1919,Z1919⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6758 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z316 7),Z4656,(R Z7596 u28 28),(R u7 Z316 7)⟩,⟨(R u56 Z1198 56),(R Z5469 u117 117),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R Z2080 u120 120),Z6252,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3326,(R (R Z6847 u28 28) u68 68),Z3326,Z3326⟩⟩,⟨⟨(R Z515 u43 43),Z4887,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u126 Z1542 126),(R (R Z5637 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2336,Z6426,Z2336,Z2336⟩,⟨Z3569,(R Z6990 u52 52),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z720 7),Z5037,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,(R (R Z5822 u63 63) u127 127),Z1743,Z1743⟩,⟨Z2610,Z6620,Z2610,Z2610⟩,⟨Z3830,(R Z7191 u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4332,(R Z7461 u80 80),(R u65 Z67 65)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z5362 u63 63) u90 90) u127 127),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1956,Z6104,Z1956,Z1956⟩,⟨(R u121 Z2964 121),(R (R Z6784 u68 68) u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4735 u90 90),(R Z7690 u28 28),(R u7 Z338 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5514 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2136,(R (R Z6310 u28 28) u80 80),Z2136,Z2136⟩,⟨Z3376,(R Z6877 u68 68),Z3376,Z3376⟩⟩,⟨⟨Z575,(R Z4940 u90 90),Z575,Z575⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5686 u63 63) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2401,Z6484,Z2401,Z2401⟩,⟨Z3633,(R Z7051 u52 52),Z3633,Z3633⟩⟩,⟨⟨Z777,Z5211,Z777,Z777⟩,⟨Z1762,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1762,Z1762⟩,⟨Z2652,Z6680,Z2652,Z2652⟩,⟨Z3931,Z7240,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R (R (R Z4419 u63 63) u93 93) u127 127),(R Z7510 u52 52),(R u20 Z161 20)⟩,⟨Z1109,(R Z5401 u90 90),Z1109,Z1109⟩,⟨(R u7 Z1992 7),Z6160,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6804 u52 52) u68 68),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4786 u90 90),(R Z7745 u28 28),(R u1 Z405 1)⟩,⟨Z1370,(R (R (R Z5550 u63 63) u93 93) u127 127),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2224 107) 108),(R Z6348 u80 80),(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨Z3428,Z6898,Z3428,Z3428⟩⟩,⟨⟨Z626,(R Z4971 u93 93),Z626,Z626⟩,⟨Z1650,(R (R Z5716 u63 63) u127 127),Z1650,Z1650⟩,⟨(R u108 Z2485 108),Z6524,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3689,(R (R Z7080 u52 52) u80 80),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z854 65),Z5245,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1825,(R Z5978 u68 68),Z1825,Z1825⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6720 u68 68),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z4028,Z7275,Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4120 u63 63) u127 127),(R (R Z7360 u28 28) u52 52),(R u65 Z19 65)⟩,⟨(R u20 Z919 20),(R (R Z5297 u63 63) u127 127),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1877,(R (R Z6022 u52 52) u68 68),Z1877,Z1877⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),(R Z6745 u68 68),(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩⟩,⟨⟨Z291,Z4570,(R Z7568 u28 28),Z291⟩,⟨(R u7 Z1143 7),Z5443,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2042 56),Z6212,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R u126 Z3302 126),(R Z6832 u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z477,(R (R Z4837 u63 63) u127 127),(R Z7801 u52 52),Z477⟩,⟨Z1439,(R (R Z5607 u63 63) u127 127),Z1439,Z1439⟩,⟨(R u108 Z2283 108),Z6398,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3512,(R Z6937 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z5010,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u65 Z1704 65),Z5772,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6574,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3783,(R (R Z7135 u28 28) u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z35,(R Z4266 u90 90),(R (R Z7434 u28 28) u80 80),Z35⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R (R Z5339 u63 63) u90 90) u93 93) u127 127),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R Z1923 u117 117),(R Z6064 u28 28),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2952 121),(R (R Z6764 u68 68) u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4696 u117 117),Z7613,(R u71 Z320 71)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z5484 u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2089 57),Z6266,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3335,(R Z6851 u68 68),Z3335,Z3335⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4897 u63 63) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1554,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1554,Z1554⟩,⟨(R Z2345 u110 110),Z6438,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3589,Z7011,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5046 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1750,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1750,Z1750⟩,⟨Z2632,Z6632,Z2632,Z2632⟩,⟨Z3858,(R (R Z7200 u52 52) u80 80),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4343,(R Z7469 u80 80),(R u65 Z71 65)⟩,⟨Z1082,(R Z5368 u90 90),Z1082,Z1082⟩,⟨Z1966,Z6118,Z1966,Z1966⟩,⟨Z3018,(R (R Z6788 u68 68) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),Z4743,Z7707,(R u7 Z342 7)⟩,⟨Z1341,(R (R (R Z5531 u63 63) u93 93) u127 127),Z1341,Z1341⟩,⟨(R u108 Z2164 108),(R Z6318 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3384,Z6885,Z3384,Z3384⟩⟩,⟨⟨(R (R Z593 u68 68) u80 80),(R Z4945 u90 90),(R (R Z593 u68 68) u80 80),(R (R Z593 u68 68) u80 80)⟩,⟨Z1606,Z5696,Z1606,Z1606⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6494 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3644,Z7059,Z3644,Z3644⟩⟩,⟨⟨Z783,(R Z5222 u93 93),Z783,Z783⟩,⟨(R Z1787 u43 43),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2658,(R Z6702 u52 52),Z2658,Z2658⟩,⟨Z3973,(R Z7246 u52 52),Z3973,Z3973⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4450,Z7515,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1115,(R (R Z5408 u90 90) u117 117),Z1115,Z1115⟩,⟨(R u7 Z1997 7),Z6172,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u108 Z3107 108),(R Z6809 u68 68),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4793 u90 90),(R Z7749 u28 28),(R u65 Z422 65)⟩,⟨Z1375,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1375,Z1375⟩,⟨(R u107 Z2233 107),Z6358,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3441,(R Z6902 u80 80),Z3441,Z3441⟩⟩,⟨⟨Z647,Z4979,Z647,Z647⟩,⟨(R Z1657 u80 80),Z5733,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2504 u80 80) u110 110),Z6532,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3703,Z7090,Z3703,Z3703⟩⟩,⟨⟨(R u20 Z868 20),Z5260,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5986 u68 68),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2732,(R Z6725 u68 68),Z2732,Z2732⟩,⟨Z4056,(R Z7294 u80 80),Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4071,(R Z7302 u80 80),(R u1 Z5 1)⟩,⟨Z881,Z5270,Z881,Z881⟩,⟨(R u108 Z1849 108),(R Z5996 u68 68),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u126 Z2815 126),(R Z6732 u68 68),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4490,(R Z7526 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1123,(R Z5420 u93 93),Z1123,Z1123⟩,⟨(R u71 Z2016 71),Z6188,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6815 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4815 u93 93),(R (R Z7761 u28 28) u52 52),(R u65 Z431 65)⟩,⟨Z1384,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1384,Z1384⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6368,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3469,(R Z6915 u52 52),Z3469,Z3469⟩⟩,⟨⟨Z653,Z4986,Z653,Z653⟩,⟨(R u1 Z1668 1),(R (R Z5742 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2516 57),(R Z6544 u28 28),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3753,Z7100,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4216,(R Z7400 u80 80),(R u65 Z24 65)⟩,⟨Z958,(R (R Z5312 u63 63) u127 127),Z958,Z958⟩,⟨Z1894,Z6032,Z1894,Z1894⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R Z6750 u68 68),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z296,Z4624,(R Z7588 u28 28),Z296⟩,⟨Z1182,Z5456,Z1182,Z1182⟩,⟨Z2052,(R Z6228 u52 52),Z2052,Z2052⟩,⟨Z3319,(R (R Z6839 u28 28) u68 68),Z3319,Z3319⟩⟩,⟨⟨Z488,Z4857,(R Z7846 u52 52),Z488⟩,⟨(R Z1445 u84 84),(R Z5613 u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2295,(R Z6410 u28 28),Z2295,Z2295⟩,⟨Z3528,(R Z6957 u52 52),Z3528,Z3528⟩⟩,⟨⟨Z705,Z5016,Z705,Z705⟩,⟨Z1726,(R Z5779 u117 117),Z1726,Z1726⟩,⟨Z2596,Z6592,Z2596,Z2596⟩,⟨Z3805,Z7155,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4296 u90 90),(R (R Z7445 u28 28) u80 80),(R u1 Z40 1)⟩,⟨Z1044,(R Z5346 u90 90),Z1044,Z1044⟩,⟨Z1931,Z6076,Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R Z6773 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4717 u63 63) u117 117) u127 127),(R Z7632 u52 52),(R u71 Z329 71)⟩,⟨(R u57 Z1239 57),(R (R Z5493 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2117 121),(R Z6288 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3352,(R Z6864 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z540,Z4926,Z540,Z540⟩,⟨Z1564,(R (R Z5662 u63 63) u127 127),Z1564,Z1564⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6452,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3613,(R Z7038 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R Z5197 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,(R Z5843 u117 117),Z1755,Z1755⟩,⟨Z2644,(R Z6648 u52 52),Z2644,Z2644⟩,⟨Z3863,(R Z7217 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4374 u93 93),(R Z7491 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5376 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z1976 u110 110),(R Z6132 u28 28),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6794 u68 68),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4750 u63 63) u127 127),(R Z7732 u52 52),(R u71 Z370 71)⟩,⟨Z1360,(R (R Z5538 u93 93) u117 117),Z1360,Z1360⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6330 u80 80),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3412,Z6890,Z3412,Z3412⟩⟩,⟨⟨Z609,Z4955,Z609,Z609⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5707 u63 63) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2438 107),Z6504,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3656,(R Z7071 u80 80),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u107 Z1799 107),(R Z5962 u68 68),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2663,(R Z6713 u68 68),Z2663,Z2663⟩,⟨(R Z3988 u90 90),(R (R Z7255 u28 28) u52 52),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4084,(R Z7322 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5285,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1856,(R Z6004 u68 68),Z1856,Z1856⟩,⟨(R u56 Z2826 56),(R Z6737 u68 68),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨Z268,Z4514,Z7547,Z268⟩,⟨Z1127,(R Z5425 u93 93),Z1127,Z1127⟩,⟨(R u71 Z2022 71),(R Z6196 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3200 126),(R Z6821 u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z453,(R (R Z4822 u93 93) u117 117),Z7771,Z453⟩,⟨Z1390,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1390,Z1390⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6376,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3473,Z6921,Z3473,Z3473⟩⟩,⟨⟨Z663,Z4995,Z663,Z663⟩,⟨(R u65 Z1689 65),Z5761,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R Z6558 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3760,(R Z7118 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4230,(R Z7412 u80 80),(R u65 Z28 65)⟩,⟨(R (R Z968 u84 84) u87 87),(R Z5319 u90 90),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1902,Z6048,Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R (R Z6754 u28 28) u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4646 u63 63) u127 127),(R Z7592 u28 28),(R u7 Z306 7)⟩,⟨(R u20 Z1193 20),Z5465,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2077 u120 120),Z6240,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z3323,(R (R Z6843 u28 28) u68 68),Z3323,Z3323⟩⟩,⟨⟨(R Z492 u90 90),Z4876,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5631 u63 63) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2302 46),Z6420,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3564,(R Z6982 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z714 7),Z5034,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1736,(R (R Z5788 u63 63) u127 127),Z1736,Z1736⟩,⟨Z2605,Z6604,Z2605,Z2605⟩,⟨Z3827,(R Z7170 u52 52),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R (R Z7451 u28 28) u52 52) u80 80),(R u1 Z44 1)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5355 u90 90),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨Z1951,Z6098,Z1951,Z1951⟩,⟨(R u121 Z2961 121),(R (R Z6781 u68 68) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4731 u63 63) u127 127),(R (R Z7650 u28 28) u52 52),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R (R Z5508 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6300 u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3372,(R Z6871 u68 68),Z3372,Z3372⟩⟩,⟨⟨Z551,(R (R Z4936 u63 63) u127 127),Z551,Z551⟩,⟨(R Z1579 u63 63),(R (R Z5671 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6468,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3619,Z7045,Z3619,Z3619⟩⟩,⟨⟨Z771,(R Z5206 u90 90),Z771,Z771⟩,⟨Z1759,(R (R Z5852 u63 63) u127 127),Z1759,Z1759⟩,⟨Z2648,Z6664,Z2648,Z2648⟩,⟨Z3875,Z7224,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4400 u93 93),(R Z7499 u52 52),(R u20 Z157 20)⟩,⟨Z1106,(R (R (R Z5396 u63 63) u90 90) u127 127),Z1106,Z1106⟩,⟨(R u7 Z1986 7),Z6144,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6798 u68 68),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4774,(R (R Z7739 u28 28) u52 52),(R u1 Z395 1)⟩,⟨(R Z1365 u28 28),(R Z5545 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R Z6342 u52 52) u80 80),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3424,Z6894,Z3424,Z3424⟩⟩,⟨⟨Z621,(R Z4962 u117 117),Z621,Z621⟩,⟨Z1639,Z5712,Z1639,Z1639⟩,⟨Z2463,Z6512,Z2463,Z2463⟩,⟨Z3665,(R Z7075 u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z849 65),Z5240,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,(R (R Z5972 u68 68) u80 80),Z1818,Z1818⟩,⟨Z2700,(R Z6717 u68 68),Z2700,Z2700⟩,⟨Z4012,Z7269,Z4012,Z4012⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4100,Z7346,(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5292,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1871,(R Z6012 u68 68),Z1871,Z1871⟩,⟨(R Z2851 u63 63),(R Z6741 u68 68),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z288,Z4560,(R Z7559 u52 52),Z288⟩,⟨(R u7 Z1137 7),Z5433,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2035,Z6204,Z2035,Z2035⟩,⟨(R u126 Z3206 126),(R (R Z6829 u28 28) u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z467,Z4832,(R Z7789 u52 52),Z467⟩,⟨Z1426,Z5601,Z1426,Z1426⟩,⟨(R u108 Z2280 108),Z6390,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3503,Z6927,Z3503,Z3503⟩⟩,⟨⟨Z684,Z5005,Z684,Z684⟩,⟨(R u65 Z1698 65),Z5768,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,(R Z6568 u28 28),Z2560,Z2560⟩,⟨Z3776,(R Z7130 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4258 u90 90) u93 93),(R Z7418 u80 80),(R u65 Z32 65)⟩,⟨(R u20 Z982 20),(R (R Z5330 u90 90) u93 93),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1920 u117 117),Z6058,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2949 121),(R Z6759 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4666,Z7605,(R u7 Z317 7)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z5472 u63 63) u127 127),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R Z2081 u120 120),(R Z6256 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3327,(R Z6848 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4888 u63 63) u127 127),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u126 Z1546 126),(R Z5639 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2339,Z6428,Z2339,Z2339⟩,⟨Z3570,(R Z6994 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z722 7),Z5040,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,(R (R Z5827 u63 63) u127 127),Z1744,Z1744⟩,⟨Z2611,(R Z6622 u52 52),Z2611,Z2611⟩,⟨Z3833,(R (R Z7192 u28 28) u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4340,(R Z7463 u80 80),(R u65 Z68 65)⟩,⟨Z1076,(R Z5363 u90 90),Z1076,Z1076⟩,⟨Z1957,Z6108,Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6785 u68 68) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4736,(R Z7692 u28 28),(R u7 Z339 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5517 u93 93) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2141 46),(R (R Z6312 u28 28) u80 80),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3378,(R (R Z6881 u52 52) u68 68),Z3378,Z3378⟩⟩,⟨⟨(R u108 Z576 108),(R Z4941 u90 90),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5689 u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2403,(R Z6486 u52 52),Z2403,Z2403⟩,⟨Z3635,Z7055,Z3635,Z3635⟩⟩,⟨⟨Z779,Z5212,Z779,Z779⟩,⟨Z1763,(R (R Z5862 u63 63) u127 127),Z1763,Z1763⟩,⟨Z2655,(R Z6682 u52 52),Z2655,Z2655⟩,⟨Z3935,Z7241,Z3935,Z3935⟩⟩⟩,⟨⟨⟨Z163,(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7512 u28 28),Z163⟩,⟨Z1110,(R (R (R Z5402 u63 63) u90 90) u127 127),Z1110,Z1110⟩,⟨(R u7 Z1993 7),(R Z6162 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z6806 u68 68),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4788 u90 90),(R (R Z7746 u28 28) u52 52),(R u65 Z415 65)⟩,⟨Z1372,(R Z5559 u93 93),Z1372,Z1372⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6350,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨Z3430,(R Z6899 u52 52),Z3430,Z3430⟩⟩,⟨⟨Z629,(R Z4972 u93 93),Z629,Z629⟩,⟨(R Z1653 u80 80),Z5725,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u108 Z2486 108),(R Z6526 u52 52),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3690,Z7082,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5246 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,(R Z5980 u68 68),Z1831,Z1831⟩,⟨(R Z2716 u84 84),(R (R Z6721 u28 28) u68 68),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z4030,(R Z7276 u52 52),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4190 u90 90),Z7367,(R u65 Z20 65)⟩,⟨(R u20 Z922 20),Z5301,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1879,(R (R Z6024 u52 52) u68 68),Z1879,Z1879⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R Z6746 u52 52) u68 68),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z292,Z4582,(R Z7578 u28 28),Z292⟩,⟨(R u7 Z1145 7),Z5444,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2044 56),Z6214,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u126 Z3303 126),(R Z6833 u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z479,Z4838,Z7809,Z479⟩,⟨(R (R Z1441 u84 84) u90 90),Z5609,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u108 Z2285 108),Z6400,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3519,(R Z6939 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R (R Z5011 u63 63) u127 127),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1706,(R (R Z5773 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2589,Z6576,Z2589,Z2589⟩,⟨Z3784,Z7145,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4274 u90 90),(R Z7436 u80 80),(R u1 Z36 1)⟩,⟨Z1023,(R Z5340 u90 90),Z1023,Z1023⟩,⟨Z1924,Z6066,Z1924,Z1924⟩,⟨(R u121 Z2953 121),(R Z6766 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4702,(R Z7616 u52 52),(R u71 Z322 71)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R Z5487 u63 63) u127 127),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2093 57),Z6268,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3337,(R Z6857 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u107 Z529 107),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1555,(R (R Z5652 u63 63) u127 127),Z1555,Z1555⟩,⟨(R Z2346 u110 110),Z6440,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3591,Z7017,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5050 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1751,(R (R Z5837 u63 63) u127 127),Z1751,Z1751⟩,⟨(R Z2635 u52 52),Z6634,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3859,Z7202,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z88,Z4352,(R (R Z7472 u52 52) u80 80),Z88⟩,⟨Z1088,(R Z5371 u90 90),Z1088,Z1088⟩,⟨Z1969,Z6120,Z1969,Z1969⟩,⟨(R u57 Z3020 57),(R (R Z6790 u68 68) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4744,Z7709,(R u7 Z343 7)⟩,⟨Z1352,(R Z5532 u93 93),Z1352,Z1352⟩,⟨(R u108 Z2166 108),(R Z6320 u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3385,(R Z6886 u80 80),Z3385,Z3385⟩⟩,⟨⟨Z599,(R Z4946 u90 90),Z599,Z599⟩,⟨Z1614,(R (R Z5697 u63 63) u127 127),Z1614,Z1614⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6496 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3645,Z7063,Z3645,Z3645⟩⟩,⟨⟨Z811,(R Z5225 u93 93),Z811,Z811⟩,⟨Z1788,(R Z5954 u68 68),Z1788,Z1788⟩,⟨Z2659,(R Z6704 u52 52),Z2659,Z2659⟩,⟨Z3974,(R Z7249 u28 28),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4462,Z7517,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1116,(R (R (R Z5411 u63 63) u90 90) u127 127),Z1116,Z1116⟩,⟨(R u71 Z2007 71),(R Z6174 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u108 Z3114 108),(R Z6810 u68 68),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4798 u63 63) u90 90) u127 127),(R Z7751 u28 28),(R u65 Z424 65)⟩,⟨Z1377,(R Z5566 u93 93),Z1377,Z1377⟩,⟨(R u107 Z2241 107),Z6360,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3443,Z6904,Z3443,Z3443⟩⟩,⟨⟨(R Z649 u93 93),Z4981,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1658 u80 80),(R Z5734 u117 117),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2507,(R Z6534 u28 28),Z2507,Z2507⟩,⟨Z3708,Z7092,Z3708,Z3708⟩⟩,⟨⟨Z873,Z5261,Z873,Z873⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5988 u68 68),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2735,(R Z6726 u68 68),Z2735,Z2735⟩,⟨(R Z4058 u90 90),(R Z7295 u80 80),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4078,Z7308,(R u1 Z6 1)⟩,⟨Z882,Z5271,Z882,Z882⟩,⟨Z1850,(R Z5998 u68 68),Z1850,Z1850⟩,⟨(R u126 Z2816 126),(R (R Z6733 u68 68) u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4494,(R (R Z7529 u28 28) u52 52),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1124,(R Z5421 u93 93),Z1124,Z1124⟩,⟨(R u71 Z2018 71),Z6190,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3195 126),(R (R Z6816 u52 52) u68 68),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z436,(R Z4818 u93 93),(R (R Z7766 u28 28) u52 52),Z436⟩,⟨Z1386,(R (R Z5577 u93 93) u117 117),Z1386,Z1386⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6370,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3470,Z6918,Z3470,Z3470⟩⟩,⟨⟨Z654,(R Z4987 u117 117),Z654,Z654⟩,⟨(R u1 Z1672 1),(R (R Z5746 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),(R Z6548 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3754,Z7102,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4224,(R Z7404 u80 80),(R u65 Z25 65)⟩,⟨(R (R Z964 u84 84) u87 87),(R Z5314 u90 90),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1895,Z6036,Z1895,Z1895⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R Z6751 u68 68),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z297,Z4632,(R Z7589 u28 28),Z297⟩,⟨(R u20 Z1187 20),Z5457,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2057,Z6230,Z2057,Z2057⟩,⟨Z3320,(R (R Z6840 u28 28) u68 68),Z3320,Z3320⟩⟩,⟨⟨(R Z489 u90 90),(R (R Z4858 u63 63) u127 127),(R Z7848 u52 52),(R Z489 u90 90)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5615,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u46 Z2297 46),(R Z6412 u28 28),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3531,(R Z6961 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z707 7),(R Z5017 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R (R Z5782 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2598,(R Z6594 u52 52),Z2598,Z2598⟩,⟨Z3806,(R Z7156 u52 52),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4300 u90 90) u117 117),(R (R Z7446 u28 28) u80 80),(R u1 Z41 1)⟩,⟨Z1046,(R Z5347 u90 90),Z1046,Z1046⟩,⟨(R u46 Z1935 46),Z6080,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u121 Z2958 121),(R Z6774 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z7641 u52 52),(R u71 Z331 71)⟩,⟨(R u57 Z1242 57),(R (R Z5498 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2119 121),Z6292,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3353,(R Z6866 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z546,Z4927,Z546,Z546⟩,⟨Z1574,Z5665,Z1574,Z1574⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z6456 u28 28),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3614,Z7040,Z3614,Z3614⟩⟩,⟨⟨(R Z754 u80 80),(R Z5198 u90 90),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1756,(R (R Z5846 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2645,Z6650,Z2645,Z2645⟩,⟨Z3864,Z7219,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4382 u93 93),Z7492,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1103,(R Z5380 u90 90),Z1103,Z1103⟩,⟨Z1977,Z6136,Z1977,Z1977⟩,⟨(R u121 Z3048 121),(R Z6795 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z387,(R Z4768 u90 90),(R Z7733 u28 28),Z387⟩,⟨Z1361,(R Z5540 u93 93),Z1361,Z1361⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6332 u80 80),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3413,(R Z6891 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z615,Z4956,Z615,Z615⟩,⟨Z1633,Z5709,Z1633,Z1633⟩,⟨(R u107 Z2440 107),Z6506,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3658,(R (R Z7072 u28 28) u80 80),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z843 65),Z5236,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u107 Z1805 107),(R Z5964 u68 68),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2664,(R Z6714 u68 68),Z2664,Z2664⟩,⟨(R Z3994 u93 93),(R Z7256 u28 28),(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4092,Z7325,(R u1 Z13 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5287,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u108 Z1858 108),(R Z6006 u68 68),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 Z2828 56),(R (R Z6738 u28 28) u68 68),(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z269,Z4524,(R Z7550 u52 52),Z269⟩,⟨Z1128,(R (R Z5427 u93 93) u117 117),Z1128,Z1128⟩,⟨(R u71 Z2023 71),Z6198,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3201 126),(R Z6822 u68 68),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z456,(R (R (R Z4825 u63 63) u93 93) u127 127),Z7773,Z456⟩,⟨Z1391,(R Z5594 u117 117),Z1391,Z1391⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6380,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3475,(R Z6922 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z5001 u63 63) u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u65 Z1692 65),Z5762,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),(R Z6560 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3762,Z7121,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4231,(R (R Z7413 u28 28) u80 80),(R u65 Z29 65)⟩,⟨(R u20 Z971 20),(R Z5320 u90 90),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1908,Z6050,Z1908,Z1908⟩,⟨(R u57 Z2946 57),(R Z6756 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4648 u63 63) u127 127),(R Z7594 u28 28),(R u7 Z314 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),Z5466,(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨Z2078,Z6244,Z2078,Z2078⟩,⟨Z3324,(R (R Z6845 u28 28) u68 68),Z3324,Z3324⟩⟩,⟨⟨Z493,(R (R Z4882 u63 63) u127 127),Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),Z5632,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2304 46),Z6422,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3566,Z6984,Z3566,Z3566⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5035 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1740,Z5817,Z1740,Z1740⟩,⟨Z2607,Z6610,Z2607,Z2607⟩,⟨Z3828,(R Z7173 u80 80),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4316 u93 93),(R (R Z7452 u28 28) u80 80),(R u1 Z45 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5356 u90 90),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1953,Z6100,Z1953,Z1953⟩,⟨(R u121 Z2962 121),(R (R Z6782 u68 68) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4732 u63 63) u127 127),Z7668,(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),(R Z5511 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2126 121),(R Z6304 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3373,(R Z6875 u68 68),Z3373,Z3373⟩⟩,⟨⟨Z557,(R Z4937 u90 90),Z557,Z557⟩,⟨Z1585,(R Z5683 u117 117),Z1585,Z1585⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6472,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3620,Z7046,Z3620,Z3620⟩⟩,⟨⟨Z774,(R (R (R Z5207 u63 63) u90 90) u127 127),Z774,Z774⟩,⟨Z1760,(R Z5853 u117 117),Z1760,Z1760⟩,⟨Z2649,(R Z6668 u52 52),Z2649,Z2649⟩,⟨Z3881,Z7231,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4408 u93 93) u117 117),Z7503,(R u20 Z158 20)⟩,⟨Z1107,(R Z5397 u90 90),Z1107,Z1107⟩,⟨(R u7 Z1987 7),Z6148,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,(R Z6800 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z396 1),Z4778,(R Z7741 u28 28),(R u1 Z396 1)⟩,⟨Z1368,(R (R Z5547 u93 93) u117 117),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2222 107) 108),(R (R Z6344 u52 52) u80 80),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3425,Z6895,Z3425,Z3425⟩⟩,⟨⟨Z623,(R (R Z4965 u63 63) u127 127),Z623,Z623⟩,⟨Z1641,(R Z5713 u117 117),Z1641,Z1641⟩,⟨(R u46 Z2469 46),Z6514,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3666,(R Z7076 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z851 65),Z5241,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,(R Z5974 u68 68),Z1819,Z1819⟩,⟨(R Z2713 u120 120),(R Z6718 u68 68),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z4018,(R Z7270 u52 52),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4102,(R Z7355 u28 28),(R u1 Z17 1)⟩,⟨Z917,(R Z5294 u117 117),Z917,Z917⟩,⟨Z1873,(R Z6018 u68 68),Z1873,Z1873⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6742 u68 68),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z289,Z4564,(R Z7564 u52 52),Z289⟩,⟨(R u7 Z1139 7),Z5436,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u56 Z2036 56),Z6206,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u126 Z3208 126),(R Z6830 u68 68),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z470,(R Z4834 u117 117),Z7798,Z470⟩,⟨Z1427,(R Z5604 u117 117),Z1427,Z1427⟩,⟨(R u108 Z2281 108),Z6392,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3505,(R Z6934 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z686,Z5006,Z686,Z686⟩,⟨(R u65 Z1700 65),Z5769,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6570,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3778,(R Z7131 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4260 u90 90) u93 93),(R (R Z7421 u52 52) u80 80),(R u65 Z33 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z5333 u90 90) u93 93),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z1921 u117 117),Z6060,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2950 121),(R Z6761 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4668,Z7607,(R u71 Z318 71)⟩,⟨Z1222,Z5481,Z1222,Z1222⟩,⟨(R Z2082 u120 120),Z6260,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3328,(R Z6849 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4893 u63 63) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5642 u63 63) u127 127),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R Z2342 u110 110),Z6430,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3572,(R Z6998 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5041 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,(R Z5828 u117 117),Z1746,Z1746⟩,⟨Z2612,Z6626,Z2612,Z2612⟩,⟨Z3835,(R Z7194 u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4341,(R Z7465 u80 80),(R u65 Z69 65)⟩,⟨Z1077,(R Z5365 u90 90),Z1077,Z1077⟩,⟨Z1962,(R Z6112 u80 80),Z1962,Z1962⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6786 u68 68) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4738,(R (R Z7695 u28 28) u52 52),(R u7 Z340 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5520 u63 63) u93 93) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u46 Z2154 46),(R Z6314 u80 80),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3380,(R (R Z6883 u52 52) u68 68),Z3380,Z3380⟩⟩,⟨⟨(R u108 Z582 108),(R Z4942 u90 90),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R Z1604 u87 87) u127 127),Z5691,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2423 u43 43),(R Z6488 u52 52),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3641,Z7056,Z3641,Z3641⟩⟩,⟨⟨Z780,Z5215,Z780,Z780⟩,⟨Z1764,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1764,Z1764⟩,⟨Z2656,Z6686,Z2656,Z2656⟩,⟨Z3947,Z7243,Z3947,Z3947⟩⟩⟩,⟨⟨⟨Z194,Z4422,Z7513,Z194⟩,⟨Z1113,(R Z5406 u90 90),Z1113,Z1113⟩,⟨(R u7 Z1995 7),(R Z6164 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6807 u68 68),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4789 u90 90),(R Z7747 u28 28),(R u65 Z418 65)⟩,⟨Z1373,(R Z5561 u93 93),Z1373,Z1373⟩,⟨(R u107 Z2226 107),Z6352,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3434,Z6900,Z3434,Z3434⟩⟩,⟨⟨Z632,(R (R Z4975 u93 93) u117 117),Z632,Z632⟩,⟨(R Z1655 u80 80),(R (R Z5731 u63 63) u127 127),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2488,(R Z6528 u52 52),Z2488,Z2488⟩,⟨Z3691,Z7084,Z3691,Z3691⟩⟩,⟨⟨Z859,(R (R Z5257 u63 63) u127 127),Z859,Z859⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5982 u68 68),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6723 u68 68),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z4042,(R Z7285 u52 52),Z4042,Z4042⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4193,Z7370,(R u65 Z21 65)⟩,⟨(R u20 Z926 20),(R (R Z5302 u63 63) u127 127),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1885,(R Z6026 u68 68),Z1885,Z1885⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),(R Z6747 u68 68),(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨Z293,Z4584,Z7581,Z293⟩,⟨(R u7 Z1146 7),Z5447,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2047 56),Z6216,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u126 Z3306 126),(R Z6834 u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z481,Z4842,(R Z7810 u52 52),Z481⟩,⟨(R (R Z1442 u84 84) u90 90),Z5610,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u108 Z2286 108),Z6404,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3521,(R Z6940 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z5013,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1712,(R Z5775 u117 117),Z1712,Z1712⟩,⟨Z2590,Z6580,Z2590,Z2590⟩,⟨Z3789,Z7147,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4276 u90 90),(R Z7437 u80 80),(R u1 Z37 1)⟩,⟨Z1027,(R Z5341 u90 90),Z1027,Z1027⟩,⟨Z1925,Z6068,Z1925,Z1925⟩,⟨(R u121 Z2954 121),(R (R Z6769 u28 28) u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4704,Z7624,(R u71 Z324 71)⟩,⟨(R (R Z1232 u87 87) u120 120),Z5488,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R Z2105 u43 43),Z6272,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨Z3339,(R Z6860 u68 68),Z3339,Z3339⟩⟩,⟨⟨Z531,(R (R Z4903 u63 63) u127 127),Z531,Z531⟩,⟨Z1556,Z5653,Z1556,Z1556⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6442 u52 52),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3609,(R Z7020 u52 52),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1752,(R Z5839 u117 117),Z1752,Z1752⟩,⟨Z2640,Z6636,Z2640,Z2640⟩,⟨Z3860,Z7203,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4356 u117 117),(R (R Z7481 u52 52) u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5372 u63 63) u90 90) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1971 u110 110),Z6124,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u57 Z3022 57),(R (R (R Z6791 u52 52) u68 68) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4745,Z7713,(R u7 Z344 7)⟩,⟨Z1355,(R Z5534 u93 93),Z1355,Z1355⟩,⟨Z2171,(R Z6322 u80 80),Z2171,Z2171⟩,⟨Z3386,Z6887,Z3386,Z3386⟩⟩,⟨⟨Z603,(R (R Z4948 u90 90) u117 117),Z603,Z603⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5701 u63 63) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2428 107),Z6498,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3647,(R Z7066 u52 52),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),(R Z5228 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1789 u43 43),(R Z5956 u68 68),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2660,Z6708,Z2660,Z2660⟩,⟨Z3975,(R Z7250 u28 28),Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4470,(R Z7520 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z1118,Z1118⟩,⟨(R u71 Z2010 71),(R Z6176 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u108 Z3116 108),(R Z6811 u68 68),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u65 Z427 65),Z4803,(R (R Z7752 u28 28) u52 52),(R u65 Z427 65)⟩,⟨Z1378,(R (R Z5568 u93 93) u117 117),Z1378,Z1378⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z6362 u28 28),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨Z3445,Z6906,Z3445,Z3445⟩⟩,⟨⟨(R Z650 u93 93),Z4983,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1659,Z5736,Z1659,Z1659⟩,⟨(R u57 Z2509 57),(R Z6536 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3713,(R Z7093 u52 52),Z3713,Z3713⟩⟩,⟨⟨(R u20 Z875 20),Z5266,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1845,(R (R Z5990 u28 28) u68 68),Z1845,Z1845⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6728 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4060 u90 90),(R (R Z7297 u28 28) u80 80),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4080,Z7309,(R u1 Z7 1)⟩,⟨Z897,(R Z5273 u117 117),Z897,Z897⟩,⟨(R u108 Z1852 108),(R Z6000 u68 68),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u126 Z2818 126),(R Z6734 u68 68),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z247,Z4506,Z7532,Z247⟩,⟨Z1125,(R Z5423 u93 93),Z1125,Z1125⟩,⟨(R u71 Z2019 71),Z6192,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3197 126),(R Z6818 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z440,(R Z4819 u93 93),(R (R Z7768 u28 28) u52 52),Z440⟩,⟨Z1388,(R (R (R Z5580 u63 63) u93 93) u127 127),Z1388,Z1388⟩,⟨(R u108 (R u107 Z2274 107) 108),Z6372,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3471,Z6919,Z3471,Z3471⟩⟩,⟨⟨(R u46 Z656 46),Z4989,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u1 Z1674 1),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2535 121),(R Z6550 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3756,Z7104,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4226,(R Z7406 u80 80),(R u65 Z26 65)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5316 u90 90),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1897,Z6040,Z1897,Z1897⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z6752 u68 68),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨Z298,(R Z4636 u117 117),(R Z7590 u28 28),Z298⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z5460 u117 117),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨Z2067,Z6232,Z2067,Z2067⟩,⟨Z3321,(R (R Z6841 u28 28) u68 68),Z3321,Z3321⟩⟩,⟨⟨(R Z490 u90 90),Z4862,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1461,(R (R Z5616 u63 63) u127 127),Z1461,Z1461⟩,⟨(R u46 Z2299 46),Z6416,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3534,Z6964,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5020 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,(R Z5784 u117 117),Z1734,Z1734⟩,⟨Z2599,(R Z6596 u52 52),Z2599,Z2599⟩,⟨Z3820,Z7158,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4308 u90 90),(R (R Z7448 u28 28) u80 80),(R u1 Z42 1)⟩,⟨Z1047,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1047,Z1047⟩,⟨Z1937,Z6084,Z1937,Z1937⟩,⟨(R u121 Z2959 121),(R (R Z6779 u68 68) u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7645 u28 28),(R (R u71 Z333 71) u87 87)⟩,⟨(R u57 Z1244 57),(R (R Z5502 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6296 u80 80),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3355,(R (R Z6867 u52 52) u68 68),Z3355,Z3355⟩⟩,⟨⟨Z547,Z4929,Z547,Z547⟩,⟨(R Z1577 u63 63),(R Z5668 u117 117),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6460,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3615,Z7042,Z3615,Z3615⟩⟩,⟨⟨Z765,(R Z5201 u90 90),Z765,Z765⟩,⟨Z1757,(R Z5848 u117 117),Z1757,Z1757⟩,⟨Z2646,Z6652,Z2646,Z2646⟩,⟨Z3866,Z7220,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4384 u93 93),Z7494,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1104,(R (R (R Z5381 u63 63) u90 90) u127 127),Z1104,Z1104⟩,⟨(R u7 Z1981 7),Z6140,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6796 u28 28) u68 68),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4770 u93 93),(R Z7734 u28 28),(R u1 Z389 1)⟩,⟨(R Z1363 u28 28),(R (R (R Z5541 u63 63) u93 93) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z6338 u80 80),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3415,Z6892,Z3415,Z3415⟩⟩,⟨⟨Z618,Z4958,Z618,Z618⟩,⟨Z1634,Z5710,Z1634,Z1634⟩,⟨(R Z2451 u127 127),Z6508,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3661,(R Z7073 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),Z5237,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u107 Z1808 107),(R Z5968 u68 68),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2665,(R Z6715 u68 68),Z2665,Z2665⟩,⟨Z4002,Z7265,Z4002,Z4002⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4094,Z7332,(R u1 Z14 1)⟩,⟨(R Z913 u84 84),(R Z5288 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u108 Z1861 108),(R Z6008 u68 68),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 Z2829 56),(R Z6739 u68 68),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨Z270,Z4528,(R Z7555 u52 52),Z270⟩,⟨(R u7 Z1132 7),(R Z5429 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2024,Z6200,Z2024,Z2024⟩,⟨(R u126 Z3203 126),(R Z6823 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z459,Z4827,Z7777,Z459⟩,⟨Z1392,Z5598,Z1392,Z1392⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6382,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3498,Z6923,Z3498,Z3498⟩⟩,⟨⟨(R u46 Z670 46),Z5002,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u65 Z1694 65),Z5766,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),(R (R Z6562 u28 28) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3763,Z7123,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4248,(R Z7415 u80 80),(R u65 Z30 65)⟩,⟨(R u20 Z973 20),(R Z5321 u90 90),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1918 u117 117),Z6052,(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u57 Z2947 57),(R Z6757 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4654,(R (R Z7595 u28 28) u52 52),(R u7 Z315 7)⟩,⟨(R u56 Z1197 56),Z5467,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R Z2079 u120 120),Z6248,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3325,(R (R (R Z6846 u28 28) u52 52) u68 68),Z3325,Z3325⟩⟩,⟨⟨Z514,Z4883,Z514,Z514⟩,⟨(R u126 Z1541 126),Z5636,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2310,Z6424,Z2310,Z2310⟩,⟨Z3568,Z6985,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z719 7),Z5036,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1741,Z5821,Z1741,Z1741⟩,⟨Z2608,Z6612,Z2608,Z2608⟩,⟨Z3829,(R Z7189 u80 80),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4322,(R Z7454 u80 80),(R u65 Z66 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5361 u90 90),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1954,Z6102,Z1954,Z1954⟩,⟨(R u121 Z2963 121),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4734,(R Z7689 u28 28),(R u7 Z337 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5513 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u121 Z2128 121),(R Z6308 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3375,(R (R Z6876 u52 52) u68 68),Z3375,Z3375⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4939 u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1600 u87 87) u93 93),Z5685,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R u62 (R u46 Z2368 46) 62),Z6476,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3632,Z7048,Z3632,Z3632⟩⟩,⟨⟨Z776,Z5209,Z776,Z776⟩,⟨Z1761,(R (R Z5856 u63 63) u127 127),Z1761,Z1761⟩,⟨Z2651,Z6672,Z2651,Z2651⟩,⟨Z3895,(R Z7238 u28 28),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4416 u93 93),Z7507,(R u20 Z160 20)⟩,⟨Z1108,(R Z5398 u90 90),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z6152,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z6801 u68 68),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4783 u63 63) u127 127),(R Z7743 u28 28),(R u1 Z398 1)⟩,⟨Z1369,(R Z5549 u93 93),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6346 u80 80),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3427,Z6896,Z3427,Z3427⟩⟩,⟨⟨Z625,(R Z4967 u93 93),Z625,Z625⟩,⟨Z1643,Z5715,Z1643,Z1643⟩,⟨(R (R Z2479 u44 44) u64 64),Z6516,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3670,(R Z7077 u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z853 65),(R Z5243 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1822,(R Z5976 u68 68),Z1822,Z1822⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6719 u68 68),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z4022,Z7273,Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4108 u117 117),(R Z7359 u28 28),(R u1 Z18 1)⟩,⟨(R u20 Z918 20),Z5296,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1876,(R Z6020 u68 68),Z1876,Z1876⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6743 u68 68),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z290,Z4566,(R Z7566 u52 52),Z290⟩,⟨(R u7 Z1141 7),(R (R Z5442 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,Z6208,Z2041,Z2041⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6831 u68 68),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z473,Z4836,Z7800,Z473⟩,⟨Z1430,Z5606,Z1430,Z1430⟩,⟨(R u108 Z2282 108),(R Z6394 u52 52),(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3506,(R (R Z6936 u28 28) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z695,(R Z5008 u117 117),Z695,Z695⟩,⟨(R u65 Z1701 65),(R Z5770 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6572,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3780,(R Z7132 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4262 u90 90),(R Z7423 u80 80),(R u65 Z34 65)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R (R Z5335 u90 90) u93 93),(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R Z1922 u117 117),(R Z6062 u28 28),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2951 121),(R (R Z6762 u52 52) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4670 u63 63) u127 127),Z7609,(R u71 Z319 71)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5483,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2083,Z6264,Z2083,Z2083⟩,⟨Z3333,(R Z6850 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R Z519 u43 43),Z4896,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1553,(R (R Z5646 u63 63) u127 127),Z1553,Z1553⟩,⟨(R Z2344 u110 110),Z6432,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3579,(R (R Z6999 u28 28) u52 52),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z725 7),(R Z5043 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1749,(R (R Z5831 u63 63) u127 127),Z1749,Z1749⟩,⟨Z2613,Z6628,Z2613,Z2613⟩,⟨Z3854,(R Z7195 u80 80),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4342,(R (R Z7466 u52 52) u80 80),(R u65 Z70 65)⟩,⟨Z1079,(R Z5366 u90 90),Z1079,Z1079⟩,⟨Z1963,Z6116,Z1963,Z1963⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6787 u68 68) u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4739,Z7705,(R u7 Z341 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5528 u93 93) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z6316 u80 80),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3382,Z6884,Z3382,Z3382⟩⟩,⟨⟨(R u108 Z588 108),(R Z4944 u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5692 u63 63) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2425 u63 63),Z6492,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3642,(R Z7058 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z782,(R (R Z5221 u63 63) u127 127),Z782,Z782⟩,⟨Z1765,(R (R Z5868 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2657,Z6688,Z2657,Z2657⟩,⟨Z3955,Z7245,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4432,Z7514,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R (R Z5407 u63 63) u90 90) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z6168,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3102,(R (R Z6808 u28 28) u68 68),Z3102,Z3102⟩⟩,⟨⟨(R u65 Z421 65),(R Z4792 u90 90),(R Z7748 u28 28),(R u65 Z421 65)⟩,⟨Z1374,(R (R Z5562 u93 93) u117 117),Z1374,Z1374⟩,⟨(R u107 Z2232 107),Z6356,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3437,Z6901,Z3437,Z3437⟩⟩,⟨⟨(R Z646 u93 93),(R (R (R Z4978 u63 63) u93 93) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1656 u80 80),Z5732,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u108 Z2497 108),Z6530,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3696,Z7088,Z3696,Z3696⟩⟩,⟨⟨Z864,Z5258,Z864,Z864⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5984 u68 68),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6724 u68 68),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨(R (R Z4046 u63 63) u127 127),(R Z7290 u52 52),(R (R Z4046 u63 63) u127 127),(R (R Z4046 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4195,Z7378,(R u65 Z22 65)⟩,⟨Z928,(R (R Z5306 u63 63) u127 127),Z928,Z928⟩,⟨Z1888,(R Z6028 u68 68),Z1888,Z1888⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6748 u68 68),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z294,(R (R Z4586 u63 63) u127 127),Z7583,Z294⟩,⟨(R u7 Z1148 7),(R (R Z5453 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2048,Z6224,Z2048,Z2048⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z6836 u68 68),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z484,(R (R Z4848 u63 63) u127 127),(R Z7825 u52 52),Z484⟩,⟨(R Z1443 u90 90),Z5611,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u108 Z2287 108),Z6406,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3522,(R Z6941 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R Z703 u110 110),Z5014,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1723,Z5777,Z1723,Z1723⟩,⟨Z2592,Z6582,Z2592,Z2592⟩,⟨Z3801,Z7149,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4284 u90 90),(R (R Z7442 u52 52) u80 80),(R u1 Z38 1)⟩,⟨Z1032,(R Z5342 u90 90),Z1032,Z1032⟩,⟨(R u46 Z1926 46),Z6072,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z2955 121),(R Z6771 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4707 u63 63) u127 127),(R Z7625 u52 52),(R u71 Z326 71)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),(R Z5490 u117 117),(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6276,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3341,(R (R Z6861 u52 52) u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u107 Z535 107),(R Z4921 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1558,Z5656,Z1558,Z1558⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6448,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3610,(R Z7029 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5056 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1753,Z5841,Z1753,Z1753⟩,⟨Z2642,Z6644,Z2642,Z2642⟩,⟨Z3861,Z7210,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4364,Z7489,(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5374 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1974 u110 110),Z6128,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u57 Z3033 57),(R (R Z6792 u68 68) u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4746,(R Z7716 u52 52),(R u71 Z363 71)⟩,⟨Z1358,(R Z5535 u93 93),Z1358,Z1358⟩,⟨(R u108 Z2177 108),(R Z6324 u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3388,Z6888,Z3388,Z3388⟩⟩,⟨⟨Z605,(R (R (R Z4951 u63 63) u90 90) u127 127),Z605,Z605⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5703 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6500,Z2429,Z2429⟩,⟨Z3649,(R Z7069 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),(R Z5229 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1790 u43 43),(R Z5958 u68 68),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2661,(R Z6710 u52 52),Z2661,Z2661⟩,⟨Z3976,(R Z7252 u28 28),Z3976,Z3976⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4474,(R Z7523 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1119,Z1119⟩,⟨(R u71 Z2012 71),Z6180,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u108 Z3117 108),(R Z6812 u68 68),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4812 u63 63) u127 127),(R Z7756 u28 28),(R u65 Z428 65)⟩,⟨Z1379,(R Z5570 u93 93),Z1379,Z1379⟩,⟨(R u108 (R u107 Z2270 107) 108),(R Z6364 u28 28),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3446,Z6909,Z3446,Z3446⟩⟩,⟨⟨(R Z651 u93 93),Z4984,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1663 1),(R (R Z5737 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z6538 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3750,Z7096,Z3750,Z3750⟩⟩,⟨⟨(R u20 Z877 20),(R (R Z5267 u63 63) u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u108 Z1846 108),(R (R Z5992 u28 28) u68 68),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6729 u52 52) u68 68),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z4064,(R Z7298 u80 80),Z4064,Z4064⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41277 ok41277)
