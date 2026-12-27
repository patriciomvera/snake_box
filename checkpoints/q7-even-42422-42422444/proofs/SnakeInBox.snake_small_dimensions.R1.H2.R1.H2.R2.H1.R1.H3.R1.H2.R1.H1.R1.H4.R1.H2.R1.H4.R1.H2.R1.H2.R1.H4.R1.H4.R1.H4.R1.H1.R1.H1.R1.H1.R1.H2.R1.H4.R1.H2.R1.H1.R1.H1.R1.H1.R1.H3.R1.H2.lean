import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s37413 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819738704125280280) (lf 7453376395475658784780) (lf 90117)) (node (lf 783720904639398026) (lf 1026926274868150312) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448521) (lf 125358956118106) (lf 14027448521) (lf 14027448521)) (node (lf 8121147447) (lf 134701180567588) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269899) (lf 119856096297012) (lf 8781559987581718446100) (lf 1269899)) (node (lf 135802505339063) (lf 136350985551916) (lf 135802505339063) (lf 135802505339063)) (node (lf 52233044189211) (lf 1117002666804592712) (lf 52233044189211) (lf 52233044189211)) (node (lf 2105537) (lf 1103490773510832196) (lf 2105537) (lf 2105537))) (node (node (lf 3422773267) (lf 1144026463994478603) (lf 936849887898239002) (lf 3422773267)) (node (lf 46734143692867) (lf 868404) (lf 46734143692867) (lf 46734143692867)) (node (lf 1585320401457250336) (lf 134699569741832) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260711) (lf 114354578178056) (lf 3260711) (lf 3260711))) (node (node (lf 4228112411) (lf 8412634115505134338072) (lf 111063023042598) (lf 4228112411)) (node (lf 120410282221763) (lf 8043645207327418089526) (lf 120410282221763) (lf 120410282221763)) (node (lf 109412288167125515646877738) (lf 1130507970007253012) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3375457) (lf 999907975236206600) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1597573) (lf 94560953106443) (lf 7674539170375017906196) (lf 1597573)) (node (lf 103365704237220) (lf 981901273039798312) (lf 103365704237220) (lf 103365704237220)) (node (lf 14698586323) (lf 16643981418) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161204) (lf 138000118136870) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 139275) (lf 1116992772475125814) (lf 111055640723478) (lf 139275)) (node (lf 12953559213) (lf 9371846803936382615596) (lf 12953559213) (lf 12953559213)) (node (lf 9224371956933029675162) (lf 9150593979034708475980) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 1130525565549002822) (lf 3383707) (lf 3383707))) (node (node (lf 14295408787) (lf 1144039658134208523) (lf 111055640772640) (lf 14295408787)) (node (lf 125908377247941) (lf 1035937872303685684) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789603) (lf 16441982984) (lf 15369789603) (lf 15369789603)) (node (lf 3424565) (lf 104457765650440) (lf 3424565) (lf 3424565))) (node (node (lf 2617548835) (lf 900814488306286632) (lf 855785095679164458) (lf 2617548835)) (node (lf 100344237589254090412032012) (lf 8412697182392592056374) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718439) (lf 16441982998) (lf 17114718439) (lf 17114718439)) (node (lf 3391851) (lf 7453151215494289850380) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409392645) (lf 126450682626059) (lf 101165002178580) (lf 1409392645)) (node (lf 16040452267) (lf 136347495776296) (lf 16040452267) (lf 16040452267)) (node (lf 14295916741) (lf 8412724209487914467392) (lf 14295916741) (lf 14295916741)) (node (lf 2056413) (lf 138003608223782) (lf 2056413) (lf 2056413))) (node (node (lf 1695889) (lf 15301959780) (lf 909820588183601174) (lf 1695889)) (node (lf 1144019871287656622) (lf 981879283881033772) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15101305037) (lf 9371954912317672259668) (lf 15101305037) (lf 15101305037)) (node (lf 3293455) (lf 738667307118723080) (lf 3293455) (lf 3293455))) (node (node (lf 1261025489527668744) (lf 8043555118842196099096) (lf 936856480001851424) (lf 1261025489527668744)) (node (lf 12027736546106405347334) (lf 1144030862041055284) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15369543845) (lf 134704133701640) (lf 15369543845) (lf 15369543845)) (node (lf 3293511) (lf 12348342280) (lf 3293511) (lf 3293511))) (node (node (lf 88255274378863047984037892) (lf 119852807651368) (lf 999906881764573252) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 119859653066816) (lf 1695823) (lf 1695823)) (node (lf 1007699) (lf 134706147213334) (lf 1007699) (lf 1007699)) (node (lf 3424633) (lf 6272586616372495335436) (lf 3424633) (lf 3424633)))) (node (node (node (lf 319495) (lf 1008900883591462956) (lf 999900282278887444) (lf 319495)) (node (lf 100067571941522) (lf 7527091331768779194412) (lf 100067571941522) (lf 100067571941522)) (node (lf 2040021) (lf 8412670170690432434248) (lf 2040021) (lf 2040021)) (node (lf 141304358756543) (lf 134703731900490) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2214731785) (lf 954873081225707592) (lf 1071964470836232214) (lf 2214731785)) (node (lf 4765294659) (lf 864791188308672564) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862863) (lf 9150621011627589025888) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244315) (lf 855765297221763080) (lf 3244315) (lf 3244315))) (node (node (lf 12684845197) (lf 123155503644696) (lf 882806693040783396) (lf 12684845197)) (node (lf 14027399367) (lf 136347495776308) (lf 14027399367) (lf 14027399367)) (node (lf 1892581) (lf 1130512367516958732) (lf 1892581) (lf 1892581)) (node (lf 3342673) (lf 111063023042568) (lf 3342673) (lf 3342673))) (node (node (lf 56628540203047) (lf 12885426216) (lf 8191264200311683235902) (lf 56628540203047)) (node (lf 14966972619) (lf 116561923440716) (lf 14966972619) (lf 14966972619)) (node (lf 2056371) (lf 16441983008) (lf 2056371) (lf 2056371)) (node (lf 3408255) (lf 7453223273088327909388) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548871) (lf 864774700399067160) (lf 81366008119316) (lf 548871)) (node (lf 1417261) (lf 954873077803057192) (lf 1417261) (lf 1417261)) (node (lf 15101206733) (lf 139652607492186) (lf 15101206733) (lf 15101206733)) (node (lf 17114800375) (lf 138001058660388) (lf 17114800375) (lf 17114800375))) (node (node (lf 9887652990688889487364) (lf 9329000500) (lf 855768595756695574) (lf 9887652990688889487364)) (node (lf 135252279746738) (lf 8043645201829859950636) (lf 135252279746738) (lf 135252279746738)) (node (lf 52232909905947) (lf 8265096220299510841420) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195139) (lf 1103496271069052996) (lf 3195139) (lf 3195139))) (node (node (lf 14161191059) (lf 1035944471588290644) (lf 8191210137324945391642) (lf 14161191059)) (node (lf 55530505183301) (lf 918839882200645684) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101321425) (lf 81372115009544) (lf 15101321425) (lf 15101321425)) (node (lf 3244331) (lf 84664945688584) (lf 3244331) (lf 3244331))) (node (node (lf 6375858207) (lf 8412670144302153367576) (lf 882809985133166630) (lf 6375858207)) (node (lf 981897982156300426) (lf 9371846809433940754486) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7315742765) (lf 936830094205911060) (lf 7315742765) (lf 7315742765)) (node (lf 3514795) (lf 1071967769371164680) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 1105960) (lf 882786895388737556) (lf 1204363)) (node (lf 1433647) (lf 1117009263874179112) (lf 1433647) (lf 1433647)) (node (lf 1728707) (lf 9150485886046581620800) (lf 1728707) (lf 1728707)) (node (lf 17249018041) (lf 16845832230) (lf 17249018041) (lf 17249018041))) (node (node (lf 253963) (lf 13422362635) (lf 101166075904022) (lf 253963)) (node (lf 69823350956087) (lf 8412634126500250615852) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810525) (lf 9371972922318135263308) (lf 1810525) (lf 1810525)) (node (lf 3260681) (lf 1130517869235929162) (lf 3260681) (lf 3260681))) (node (node (lf 954846693886673028) (lf 139646433312779) (lf 909820588183601184) (lf 954846693886673028)) (node (lf 8412670172896167502018) (lf 981896874993221684) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 16443179016) (lf 1876069) (lf 1876069)) (node (lf 3522871) (lf 114354578259976) (lf 3522871) (lf 3522871))) (node (node (lf 12013838499) (lf 1008900880973791272) (lf 999900283755282474) (lf 12013838499)) (node (lf 121510062301387) (lf 1008906379203444790) (lf 121510062301387) (lf 121510062301387)) (node (lf 17114718383) (lf 16443179030) (lf 17114718383) (lf 17114718383)) (node (lf 3244399) (lf 693631310174011404) (lf 3244399) (lf 3244399)))) (node (node (node (lf 4630683653) (lf 139646432772107) (lf 936830091722539028) (lf 4630683653)) (node (lf 4362461225) (lf 11543150636) (lf 4362461225) (lf 4362461225)) (node (lf 14295802005) (lf 1026926275271098432) (lf 14295802005) (lf 14295802005)) (node (lf 2105533) (lf 1130511270018580522) (lf 2105533) (lf 2105533))) (node (node (lf 1302663) (lf 1138794) (lf 108863999754262) (lf 1302663)) (node (lf 1144019320927797406) (lf 1008900881645305900) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1810637) (lf 1144030862041235540) (lf 1810637) (lf 1810637)) (node (lf 3227925) (lf 882782497342062600) (lf 3227925) (lf 3227925))) (node (node (lf 50029859659795) (lf 10200973336) (lf 936857579513495584) (lf 50029859659795)) (node (lf 8486430125394151096454) (lf 119853881704500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 56631493189671) (lf 138003608223752) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490121) (lf 111055640772616) (lf 3490121) (lf 3490121))) (node (node (lf 125355869642914) (lf 7113965608) (lf 999907981276201030) (lf 125355869642914)) (node (lf 7449747535) (lf 12885770304) (lf 7449747535) (lf 7449747535)) (node (lf 679987) (lf 1130496975293464602) (lf 679987) (lf 679987)) (node (lf 3539321) (lf 7674539165976971395084) (lf 3539321) (lf 3539321)))) (node (node (node (lf 40133852209157) (lf 94567060553772) (lf 7674701299961603538964) (lf 40133852209157)) (node (lf 11363716796102272647188) (lf 819749697295401004) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843353) (lf 8412697192288196706376) (lf 1843353) (lf 1843353)) (node (lf 9445881521099734106302) (lf 134705074077790) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 5436088337) (lf 1035937874518523976) (lf 999913472794427414) (lf 5436088337)) (node (lf 5570617411) (lf 1026920777309929524) (lf 5570617411) (lf 5570617411)) (node (lf 14967070879) (lf 9372063005305799114848) (lf 14967070879) (lf 14967070879)) (node (lf 3211553) (lf 936830091722391560) (lf 3211553) (lf 3211553))) (node (node (lf 103364428988556) (lf 136349643374616) (lf 999900283352629284) (lf 103364428988556)) (node (lf 14027399365) (lf 109963377180726) (lf 14027399365) (lf 14027399365)) (node (lf 1892553) (lf 1130525561656688652) (lf 1892553) (lf 1892553)) (node (lf 3424597) (lf 882809985133166600) (lf 3424597) (lf 3424597))) (node (node (lf 88859811120685952352403462) (lf 14630469672) (lf 7674755370644922777670) (lf 88859811120685952352403462)) (node (lf 16040845519) (lf 126457528238156) (lf 16040845519) (lf 16040845519)) (node (lf 9224480056518695862450) (lf 138001460477984) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 83571943604235) (lf 909804095509151756) (lf 83571943604235) (lf 83571943604235))))) (node (node (node (node (lf 286739) (lf 981868290710913048) (lf 101165002047508) (lf 286739)) (node (lf 24741897609229) (lf 1117002666804314152) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206673) (lf 136354475212896) (lf 15101206673) (lf 15101206673)) (node (lf 2089207) (lf 1103490771363348516) (lf 2089207) (lf 2089207))) (node (node (lf 9731940485) (lf 139646432870411) (lf 936833390257324054) (lf 9731940485)) (node (lf 136902151184567) (lf 864785693569187884) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357961242) (lf 9371900864724097204300) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 1130525565414785092) (lf 3260675) (lf 3260675))) (node (node (lf 1220629) (lf 1026940568519524363) (lf 90162503909408) (lf 1220629)) (node (lf 97926090784102505085681668) (lf 1026926274868150324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17248821457) (lf 134700509380616) (lf 17248821457) (lf 17248821457)) (node (lf 3178801) (lf 909811792090447880) (lf 3178801) (lf 3178801))) (node (node (lf 122058542669978) (lf 9150593950447406153752) (lf 909834881834975270) (lf 122058542669978)) (node (lf 44535388921925) (lf 9150503894947532996662) (lf 44535388921925) (lf 44535388921925)) (node (lf 1957999) (lf 1103512760522489876) (lf 1957999) (lf 1957999)) (node (lf 3457381) (lf 5682263784414951669772) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597587) (lf 109960223064104) (lf 999880487445200916) (lf 1597587)) (node (lf 909359) (lf 1026943867054456872) (lf 909359) (lf 909359)) (node (lf 1744981) (lf 9150503900445091135552) (lf 1744981) (lf 1744981)) (node (lf 1007723) (lf 138001863180326) (lf 1007723) (lf 1007723))) (node (node (lf 385055) (lf 14227767307) (lf 999889283538255894) (lf 385055)) (node (lf 106115691372719) (lf 8043735273822407524396) (lf 106115691372719) (lf 106115691372719)) (node (lf 6510321749) (lf 8265123246295321624660) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 1130525566220091472) (lf 3195149) (lf 3195149))) (node (node (lf 10256524826167014998022) (lf 900803493189976088) (lf 111063023042592) (lf 10256524826167014998022)) (node (lf 8412670172895966150788) (lf 112157300195380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13134604257418382426180) (lf 138001460477960) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3440961) (lf 765702099425329160) (lf 3440961) (lf 3440961))) (node (node (lf 1017911383730454691) (lf 1116987273641295912) (lf 891817192172601406) (lf 1017911383730454691)) (node (lf 121510062301381) (lf 1026920777712959542) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105553) (lf 134703462531094) (lf 2105553) (lf 2105553)) (node (lf 3359091) (lf 101164465176588) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221601413) (lf 11543085063) (lf 7231889370199221420052) (lf 13221601413)) (node (lf 1369129474180087824) (lf 954857684640104492) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 1827015) (lf 1116998268758081600) (lf 1827015) (lf 1827015)) (node (lf 1153058959936684220) (lf 1103496269324222506) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 1695903) (lf 17046757502) (lf 130854232637462) (lf 1695903)) (node (lf 106115691421881) (lf 9150611975841031946284) (lf 106115691421881) (lf 106115691421881)) (node (lf 69825364451359) (lf 9150593986731289870426) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227927) (lf 999876089398525960) (lf 3227927) (lf 3227927))) (node (node (lf 10404368998033136959498) (lf 1143997876691959832) (lf 1071978764487606304) (lf 10404368998033136959498)) (node (lf 44535120453641) (lf 1035951066443415604) (lf 44535120453641) (lf 44535120453641)) (node (lf 13208400242012121219142) (lf 1130484879725854732) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3293515) (lf 101166478606344) (lf 3293515) (lf 3293515))) (node (node (lf 125355869642884) (lf 864791188308672552) (lf 999913478834339920) (lf 125355869642884)) (node (lf 6375989319) (lf 116561655005256) (lf 6375989319) (lf 6375989319)) (node (lf 2007251) (lf 1103489671180615706) (lf 2007251) (lf 2007251)) (node (lf 3391869) (lf 76968364343308) (lf 3391869) (lf 3391869)))) (node (node (node (lf 79791760605864921497911300) (lf 1144008871808172043) (lf 8191237155624174780436) (lf 79791760605864921497911300)) (node (lf 30239992635415) (lf 109962706092076) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101239497) (lf 8412724213885960978504) (lf 15101239497) (lf 15101239497)) (node (lf 17249067257) (lf 1103490773108179006) (lf 17249067257) (lf 17249067257))) (node (node (lf 1204243) (lf 954875280248963148) (lf 891797393312579610) (lf 1204243)) (node (lf 14161584323) (lf 12885426228) (lf 14161584323) (lf 14161584323)) (node (lf 17114587295) (lf 1144050653250650218) (lf 17114587295) (lf 17114587295)) (node (lf 3326241) (lf 2147663880) (lf 3326241) (lf 3326241))) (node (node (lf 990895282450497676) (lf 7527172385566955733016) (lf 7674737337554715590692) (lf 990895282450497676)) (node (lf 58829979623499) (lf 123157516910646) (lf 58829979623499) (lf 58829979623499)) (node (lf 136354878750920) (lf 1130488178797658132) (lf 136354878750920) (lf 136354878750920)) (node (lf 3359067) (lf 1071961172301299720) (lf 3359067) (lf 3359067))) (node (node (lf 2751766537) (lf 868392) (lf 2751766537) (lf 2751766537)) (node (lf 53331750395977) (lf 119860995244116) (lf 53331750395977) (lf 53331750395977)) (node (lf 958549) (lf 134703730999328) (lf 958549) (lf 958549)) (node (lf 112159246352395) (lf 882806691430170636) (lf 112159246352395) (lf 112159246352395))))) (node (node (node (node (lf 1106053) (lf 1035911486239457304) (lf 936830091722407956) (lf 1106053)) (node (lf 103915460059301) (lf 1026932871938015272) (lf 103915460059301) (lf 103915460059301)) (node (lf 5704933395) (lf 136354743648356) (lf 5704933395) (lf 5704933395)) (node (lf 2023607) (lf 1130517866685792292) (lf 2023607) (lf 2023607))) (node (node (lf 11610988677) (lf 900819990092513334) (lf 12348293142) (lf 11610988677)) (node (lf 1116998273120780440) (lf 7822320301741961707564) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 122610245066907) (lf 9150566957436944203852) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326211) (lf 1130514570432561222) (lf 3326211) (lf 3326211))) (node (node (lf 10182981044251920580612) (lf 1117015861950873696) (lf 936838887815544864) (lf 10182981044251920580612)) (node (lf 117111747289283) (lf 918844280247222324) (lf 117111747289283) (lf 117111747289283)) (node (lf 7181475939) (lf 8254652424) (lf 7181475939) (lf 7181475939)) (node (lf 3309873) (lf 90162369658888) (lf 3309873) (lf 3309873))) (node (node (lf 10625756950164884619280) (lf 94561490010152) (lf 936857579513495590) (lf 10625756950164884619280)) (node (lf 51132727140421) (lf 8412670160794827784246) (lf 51132727140421) (lf 51132727140421)) (node (lf 69826438324303) (lf 16844587030) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408231) (lf 828743704692031500) (lf 3408231) (lf 3408231)))) (node (node (node (lf 872488965) (lf 119855827861544) (lf 7453223277486374420500) (lf 872488965)) (node (lf 4228243495) (lf 125351439925288) (lf 4228243495) (lf 4228243495)) (node (lf 12544308438262509879316) (lf 954868681233039424) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1007725) (lf 138002265882662) (lf 1007725) (lf 1007725))) (node (node (lf 1187979) (lf 14630871130) (lf 111055640772630) (lf 1187979)) (node (lf 140200686117023) (lf 9150539918246993887276) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832853205) (lf 9371927890719907987540) (lf 14832853205) (lf 14832853205)) (node (lf 3162383) (lf 666609712007053320) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768341) (lf 1143997876691861528) (lf 882809985133166624) (lf 18143619768341)) (node (lf 56630151028807) (lf 1008922871206674484) (lf 56630151028807) (lf 56630151028807)) (node (lf 107598678076771388835266596) (lf 138001997414408) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162439) (lf 909817289648668680) (lf 3162439) (lf 3162439))) (node (node (lf 29140078370853) (lf 105557411659816) (lf 1071961177267748926) (lf 29140078370853)) (node (lf 990906280989769924) (lf 9372062982216054931510) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974947) (lf 134704133701654) (lf 974947) (lf 974947)) (node (lf 3506547) (lf 936825693675896844) (lf 3506547) (lf 3506547)))) (node (node (node (lf 882795696851353733) (lf 918828891312324652) (lf 882806691967041556) (lf 882795696851353733)) (node (lf 3557187619) (lf 94565113954348) (lf 3557187619) (lf 3557187619)) (node (lf 16577716423) (lf 918844282260521032) (lf 16577716423) (lf 16577716423)) (node (lf 14093884496544902529086) (lf 134702926594110) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1140957193) (lf 1116998269764829248) (lf 999903577189629974) (lf 1140957193)) (node (lf 140750441922748) (lf 1116987273641803820) (lf 140750441922748) (lf 140750441922748)) (node (lf 140202833862875) (lf 1144034160576118874) (lf 140202833862875) (lf 140202833862875)) (node (lf 3424537) (lf 81366008102920) (lf 3424537) (lf 3424537))) (node (node (lf 981871590588432522) (lf 109961363914776) (lf 909817289648685092) (lf 981871590588432522)) (node (lf 1477224663142137864) (lf 1117018059967332404) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15504007367) (lf 1130496974353940492) (lf 15504007367) (lf 15504007367)) (node (lf 3490125) (lf 936842186350477320) (lf 3490125) (lf 3490125))) (node (node (lf 56628540153895) (lf 981884780365135912) (lf 7674728344649111994430) (lf 56628540153895)) (node (lf 14027448519) (lf 126457259802696) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 1130517866014703642) (lf 2023635) (lf 2023635)) (node (lf 3506557) (lf 909804095509102604) (lf 3506557) (lf 3506557)))) (node (node (node (lf 221195) (lf 109955995041803) (lf 8191246162823429537812) (lf 221195)) (node (lf 11437512784544503578662) (lf 123156845821996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101141145) (lf 1026930673317609544) (lf 15101141145) (lf 15101141145)) (node (lf 2105593) (lf 1130517868430622782) (lf 2105593) (lf 2105593))) (node (node (lf 5570207763) (lf 1008918476045942860) (lf 7453250302382673575962) (lf 5570207763)) (node (lf 15235342531) (lf 14630469684) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 138001863581764) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309861) (lf 12348211208) (lf 3309861) (lf 3309861))) (node (node (lf 2214846487) (lf 8412616101106624823320) (lf 1071950177184858150) (lf 2214846487)) (node (lf 99740291179273090748661770) (lf 136351656640566) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076604459) (lf 134700106825748) (lf 61030076604459) (lf 61030076604459)) (node (lf 3490139) (lf 999906875724562440) (lf 3490139) (lf 3490139))) (node (node (lf 10994736874783114616842) (lf 918839882200645672) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 12396644407632502292496) (lf 14227947604) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007253) (lf 134705073340448) (lf 2007253) (lf 2007253)) (node (lf 126452897726475) (lf 999900281742016524) (lf 126452897726475) (lf 126452897726475)))))) (node (node (node (node (node (lf 155653) (lf 10201653272) (lf 7674755338759085572108) (lf 155653)) (node (lf 95669055742090) (lf 105560230330408) (lf 95669055742090) (lf 95669055742090)) (node (lf 15101206735) (lf 126458467762266) (lf 15101206735) (lf 15101206735)) (node (lf 8523800679) (lf 137999715450916) (lf 8523800679) (lf 8523800679))) (node (node (lf 1400971) (lf 123154631229492) (lf 8191291198819703324692) (lf 1400971)) (node (lf 104465954169010) (lf 139649520484396) (lf 104465954169010) (lf 104465954169010)) (node (lf 51133398278219) (lf 1144024264971468872) (lf 51133398278219) (lf 51133398278219)) (node (lf 17248821441) (lf 1130512371275055172) (lf 17248821441) (lf 17248821441))) (node (node (lf 5570256915) (lf 981901273039798283) (lf 999900282681540634) (lf 5570256915)) (node (lf 46734412128323) (lf 16643981364) (lf 46734412128323) (lf 46734412128323)) (node (lf 1585320401323032608) (lf 137998104625160) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3309863) (lf 122052099096584) (lf 3309863) (lf 3309863))) (node (node (lf 6375596059) (lf 918817893981454360) (lf 114361557975078) (lf 6375596059)) (node (lf 120410416439491) (lf 8412580088802280210486) (lf 120410416439491) (lf 120410416439491)) (node (lf 109412288176132714901618730) (lf 1103489670777962516) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3408225) (lf 1071965570347876360) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1204359) (lf 94567328481320) (lf 8191048004439824875540) (lf 1204359)) (node (lf 103365704237196) (lf 1008922871206674472) (lf 103365704237196) (lf 103365704237196)) (node (lf 14295916739) (lf 17046683754) (lf 14295916739) (lf 14295916739)) (node (lf 25233924212) (lf 12348989478) (lf 25233924212) (lf 25233924212))) (node (node (lf 253969) (lf 12886007872) (lf 114354578259990) (lf 253969)) (node (lf 1581245) (lf 7822338316140471222316) (lf 1581245) (lf 1581245)) (node (lf 9224371956933029609626) (lf 9371954907919625748556) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178761) (lf 1103512763877933126) (lf 3178761) (lf 3178761))) (node (node (lf 10268876933) (lf 126452897759334) (lf 114354578309152) (lf 10268876933)) (node (lf 117111747289221) (lf 1117002666804314164) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 16844636168) (lf 15504007363) (lf 15504007363)) (node (lf 3473717) (lf 107756703186952) (lf 3473717) (lf 3473717))) (node (node (lf 2885984291) (lf 918828887084204072) (lf 882806693443436586) (lf 2885984291)) (node (lf 100344827939107644646129676) (lf 9150566945342316298294) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911055) (lf 16844636182) (lf 16040911055) (lf 16040911055)) (node (lf 3441003) (lf 7674512144379207122956) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483134469) (lf 136348502523944) (lf 882786895388786708) (lf 2483134469)) (node (lf 16040583343) (lf 139646433312808) (lf 16040583343) (lf 16040583343)) (node (lf 14295916693) (lf 8486511185782886891584) (lf 14295916693) (lf 14295916693)) (node (lf 2056381) (lf 134706147213350) (lf 2056381) (lf 2056381))) (node (node (lf 1302667) (lf 15435874315) (lf 936842186350477334) (lf 1302667)) (node (lf 1144019871287656606) (lf 9150566939844758159404) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1843421) (lf 1026937270387376212) (lf 1843421) (lf 1843421)) (node (lf 3326223) (lf 76968364179464) (lf 3326223) (lf 3326223))) (node (node (lf 12416393365) (lf 8412490000317058220056) (lf 999906875724562464) (lf 12416393365)) (node (lf 12027736546106338197510) (lf 1008926169741606964) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099004218327990436) (lf 114357464334344) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342663) (lf 104457765699592) (lf 3342663) (lf 3342663))) (node (node (lf 125905692565667) (lf 123151745187880) (lf 1071964475802632260) (lf 125905692565667)) (node (lf 5436465227) (lf 123158187999296) (lf 5436465227) (lf 5436465227)) (node (lf 1007667) (lf 138004682096662) (lf 1007667) (lf 1007667)) (node (lf 3449251) (lf 7010456379322219577356) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 1008900883859898412) (lf 1071957876316946452) (lf 581639)) (node (lf 29140480991253) (lf 7822239236948668891180) (lf 29140480991253) (lf 29140480991253)) (node (lf 1745049) (lf 954873079279550536) (lf 1745049) (lf 1745049)) (node (lf 140204310388927) (lf 134704134553680) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 139273) (lf 981894678989979720) (lf 936857579513495574) (lf 139273)) (node (lf 5033730115) (lf 918834384642424884) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862815) (lf 9371981940512506298464) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277083) (lf 882786895388639240) (lf 3277083) (lf 3277083))) (node (node (lf 14832328845) (lf 125354526933016) (lf 891813892295540772) (lf 14832328845)) (node (lf 14027399367) (lf 139646433312820) (lf 14027399367) (lf 14027399367)) (node (lf 16711999717) (lf 1130514566540247052) (lf 16711999717) (lf 16711999717)) (node (lf 3277139) (lf 114361557975048) (lf 3277139) (lf 3277139))) (node (node (lf 88858040197222780681601030) (lf 13422362664) (lf 7674737355146901635140) (lf 88858040197222780681601030)) (node (lf 16040714443) (lf 119860458373196) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 16844636192) (lf 1859795) (lf 1859795)) (node (lf 3441023) (lf 101164465307660) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 155659) (lf 900803497418096664) (lf 738671705165316116) (lf 155659)) (node (lf 3020251173) (lf 981894675969933352) (lf 3020251173) (lf 3020251173)) (node (lf 14027432081) (lf 125359358771296) (lf 14027432081) (lf 14027432081)) (node (lf 2040055) (lf 1103486373316771876) (lf 2040055) (lf 2040055))) (node (node (lf 9887797105876965343236) (lf 136348502523956) (lf 882790193923571734) (lf 9887797105876965343236)) (node (lf 135252682408119) (lf 8265006130714777223212) (lf 135252682408119) (lf 135252682408119)) (node (lf 52232909840411) (lf 8412670172889455689804) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 936856482887630916) (lf 3219847) (lf 3219847))) (node (node (lf 12013756563) (lf 116555346771979) (lf 7453367395972985421850) (lf 12013756563)) (node (lf 55531042054213) (lf 954868679756480564) (lf 55531042054213) (lf 55531042054213)) (node (lf 17248821471) (lf 137998641561608) (lf 17248821471) (lf 17248821471)) (node (lf 3260715) (lf 101165404733448) (lf 3260715) (lf 3260715))) (node (node (lf 12819095707) (lf 8486484142194890063896) (lf 891817184522125350) (lf 12819095707)) (node (lf 981896882577490058) (lf 7822338321638029361206) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7315693645) (lf 1103496267847827476) (lf 7315693645) (lf 7315693645)) (node (lf 3375461) (lf 999913472794427400) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335435) (lf 327691) (lf 891794094777696276) (lf 1335435)) (node (lf 385067) (lf 1144030862041055272) (lf 385067) (lf 385067)) (node (lf 1728659) (lf 7822338327135587500096) (lf 1728659) (lf 1728659)) (node (lf 2039993) (lf 134702925594662) (lf 2039993) (lf 2039993))) (node (node (lf 385035) (lf 13690830859) (lf 882795691481792534) (lf 385035)) (node (lf 69823216672815) (lf 918828889097732140) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510321755) (lf 1117004865827848268) (lf 6510321755) (lf 6510321755)) (node (lf 3293449) (lf 1103503968053215306) (lf 3293449) (lf 3293449))) (node (node (lf 30238247673875) (lf 774702701744554008) (lf 104465953177632) (lf 30238247673875)) (node (lf 7822338331541218279556) (lf 1008918473160097844) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 59930162520133) (lf 12349038600) (lf 59930162520133) (lf 59930162520133)) (node (lf 3277119) (lf 122052099178504) (lf 3277119) (lf 3277119))) (node (node (lf 15235063971) (lf 1026915279751708712) (lf 1071957877793341482) (lf 15235063971)) (node (lf 114912724082829) (lf 9150593966940080570422) (lf 114912724082829) (lf 114912724082829)) (node (lf 1144045712428351662) (lf 138001460477974) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3285391) (lf 76967961608204) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630814725) (lf 94567060111404) (lf 999880487445250068) (lf 4630814725)) (node (lf 4362444841) (lf 864785690750517292) (lf 4362444841) (lf 4362444841)) (node (lf 9003002017000365523092) (lf 1035933474525855808) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 1130512369530224682) (lf 2007261) (lf 2007261))) (node (node (lf 1433735) (lf 16644104312) (lf 111063023042582) (lf 1433735)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 9372062998708729348180) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 891789696731021320) (lf 3293461) (lf 3293461))) (node (node (lf 1270031589404983306) (lf 900803493190074392) (lf 999907975236206624) (lf 1270031589404983306)) (node (lf 1646665) (lf 1117012562409111604) (lf 1646665) (lf 1646665)) (node (lf 65428391780391) (lf 134706147213320) (lf 65428391780391) (lf 65428391780391)) (node (lf 3162443) (lf 114354578309128) (lf 3162443) (lf 3162443))) (node (node (lf 1026915284114751620) (lf 136347495333928) (lf 1071965575314260038) (lf 1026915284114751620)) (node (lf 5302214727) (lf 136352327729216) (lf 5302214727) (lf 5302214727)) (node (lf 111830139851395718072385586) (lf 134702523695130) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3187075) (lf 8191048000041778364428) (lf 3187075) (lf 3187075)))) (node (node (node (lf 40134926082057) (lf 94567328989228) (lf 7305793440084505690132) (lf 40134926082057)) (node (lf 1387172460461588500) (lf 9150404810258172526636) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 2040009) (lf 981894677043822664) (lf 2040009) (lf 2040009)) (node (lf 9445881521099733975230) (lf 134706147819630) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 663569) (lf 109960223342664) (lf 1071978764487606294) (lf 663569)) (node (lf 6644359235) (lf 1035927976698888244) (lf 6644359235) (lf 6644359235)) (node (lf 140202699612367) (lf 1117018059967381604) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244321) (lf 999880487445102600) (lf 3244321) (lf 3244321))) (node (node (lf 120956615032972) (lf 139648178307096) (lf 1071957877390688292) (lf 120956615032972)) (node (lf 1646789) (lf 112162400469046) (lf 1646789) (lf 1646789)) (node (lf 2040037) (lf 1130534357749841932) (lf 2040037) (lf 2040037)) (node (lf 3473749) (lf 909831583300042760) (lf 3473749) (lf 3473749))) (node (node (lf 2751782949) (lf 15033172008) (lf 8191264204709729747014) (lf 2751782949)) (node (lf 8781650092566125297862) (lf 13691076684) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2007157) (lf 134703328296992) (lf 2007157) (lf 2007157)) (node (lf 9060024331) (lf 828755799320117260) (lf 9060024331) (lf 9060024331))))) (node (node (node (node (lf 548883) (lf 1008889888475185176) (lf 882786895388655636) (lf 548883)) (node (lf 3020201997) (lf 954875276826345512) (lf 3020201997) (lf 3020201997)) (node (lf 8265082710607389065360) (lf 139653010145376) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114783927) (lf 1130512369127571492) (lf 17114783927) (lf 17114783927))) (node (node (lf 11611021453) (lf 12214919222) (lf 999883785980035094) (lf 11611021453)) (node (lf 136902151184537) (lf 9150449846254446313516) (lf 136902151184537) (lf 136902151184537)) (node (lf 104576584825608357357895706) (lf 8265123241897275113548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3285391) (lf 1103512763743715396) (lf 3285391) (lf 3285391))) (node (node (lf 46732801122323) (lf 1035947770123173978) (lf 101166075904032) (lf 46732801122323)) (node (lf 97926681079912863791333380) (lf 1035933474257109044) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1153045214564942032) (lf 137999044263944) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3211569) (lf 936833390257324040) (lf 3211569) (lf 3211569))) (node (node (lf 35736342700049) (lf 9150611964845915668504) (lf 936856480001851430) (lf 35736342700049)) (node (lf 59928820162635) (lf 9371864823832450269238) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438324327) (lf 1130534358286712852) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506533) (lf 666609712812425228) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597603) (lf 109960491499560) (lf 1071938082556870676) (lf 1597603)) (node (lf 3154468903) (lf 123152416636968) (lf 3154468903) (lf 3154468903)) (node (lf 51132995625029) (lf 8043735284817523802176) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007707) (lf 134703462531110) (lf 1007707) (lf 1007707))) (node (node (lf 647199) (lf 14228217940) (lf 12348342294) (lf 647199)) (node (lf 106115691372703) (lf 8265096202707324796972) (lf 106115691372703) (lf 106115691372703)) (node (lf 6510321741) (lf 8486484175180238897236) (lf 6510321741) (lf 6510321741)) (node (lf 3244301) (lf 1130534362313244752) (lf 3244301) (lf 3244301))) (node (node (lf 10256632915856673923078) (lf 1026904284635398168) (lf 114361557975072) (lf 10256632915856673923078)) (node (lf 8412670172896167501956) (lf 1117004865827602484) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13134604257418382426148) (lf 134703328296968) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3522881) (lf 101166075904008) (lf 3522881) (lf 3522881))) (node (node (lf 1351717) (lf 1144008871808172072) (lf 909831590682116158) (lf 1351717)) (node (lf 114912724033677) (lf 9371972910223507357750) (lf 114912724033677) (lf 114912724033677)) (node (lf 17181819088) (lf 138001997414422) (lf 17181819088) (lf 17181819088)) (node (lf 3391859) (lf 882782497342144524) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074183301) (lf 11543085067) (lf 7305676346494193844244) (lf 11074183301)) (node (lf 1369129474180055056) (lf 981879282806980652) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 2023647) (lf 1144019866924957760) (lf 2023647) (lf 2023647)) (node (lf 2089087) (lf 1130517867088445482) (lf 2089087) (lf 2089087))) (node (node (lf 1695919) (lf 17046683659) (lf 891817184522125334) (lf 1695919)) (node (lf 141300197744825) (lf 9371972904725949218860) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913153249393756454942) (lf 9371954915616207143002) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277079) (lf 1071933684510195720) (lf 3277079) (lf 3277079))) (node (node (lf 10671579283) (lf 100065759117336) (lf 101166075920420) (lf 10671579283)) (node (lf 44535120437257) (lf 123152416636980) (lf 44535120437257) (lf 44535120437257)) (node (lf 13208400242012121219110) (lf 137998104789004) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3342667) (lf 882798990016725000) (lf 3342667) (lf 3342667))) (node (node (lf 30239321546787) (lf 900819985864507432) (lf 1071971072872398928) (lf 30239321546787)) (node (lf 7449731143) (lf 119860189937736) (lf 7449731143) (lf 7449731143)) (node (lf 2007219) (lf 1130511268944838682) (lf 2007219) (lf 2007219)) (node (lf 3416479) (lf 101164465258508) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760605869320014209030) (lf 1105972) (lf 8781532965983954173972) (lf 79791760605869320014209030)) (node (lf 34638307581975) (lf 112161729380396) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950549) (lf 1008916274808094792) (lf 16711950549) (lf 16711950549)) (node (lf 2105599) (lf 1130512370872401982) (lf 2105599) (lf 2105599))) (node (node (lf 1543675923) (lf 954875280517398604) (lf 909811792090497050) (lf 1543675923)) (node (lf 15235326147) (lf 13422362676) (lf 15235326147) (lf 15235326147)) (node (lf 9371954918371161129118) (lf 137999045009434) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3178789) (lf 90162369576968) (lf 3178789) (lf 3178789))) (node (node (lf 120958896734348) (lf 7822320290746845429784) (lf 8191291207615796346916) (lf 120958896734348)) (node (lf 58829979639883) (lf 125356540198966) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084363) (lf 134700106776596) (lf 61030211084363) (lf 61030211084363)) (node (lf 3391835) (lf 891820483057057800) (lf 3391835) (lf 3391835))) (node (node (lf 1400875) (lf 16643981352) (lf 1400875) (lf 1400875)) (node (lf 53331750363153) (lf 123159530176596) (lf 53331750363153) (lf 53331750363153)) (node (lf 958517) (lf 138002265882656) (lf 958517) (lf 958517)) (node (lf 116557292929035) (lf 891813890684928012) (lf 116557292929035) (lf 116557292929035))))) (node (node (node (node (lf 1138821) (lf 83571944275992) (lf 999880487445118996) (lf 1138821)) (node (lf 95119232770189) (lf 112157300195368) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107586627) (lf 139653278580836) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 1130525563267301412) (lf 2039929) (lf 2039929))) (node (node (lf 13758472325) (lf 954863185621057590) (lf 104457765650454) (lf 13758472325)) (node (lf 136351858475160) (lf 8265042159511796252716) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245001371) (lf 9371927886321861476428) (lf 122610245001371) (lf 122610245001371)) (node (lf 3449251) (lf 1103496271203270726) (lf 3449251) (lf 3449251))) (node (node (lf 83418980840614172431630340) (lf 1117015862219309152) (lf 12348342304) (lf 83418980840614172431630340)) (node (lf 125907840311491) (lf 954873077803057204) (lf 125907840311491) (lf 125907840311491)) (node (lf 6778806339) (lf 16844587016) (lf 6778806339) (lf 6778806339)) (node (lf 3326257) (lf 2550398984) (lf 3326257) (lf 3326257))) (node (node (lf 10625756967207516225552) (lf 819749693805658152) (lf 1071967769371164710) (lf 10625756967207516225552)) (node (lf 59928820162629) (lf 954863183674900534) (lf 59928820162629) (lf 59928820162629)) (node (lf 69826438291535) (lf 134701180551190) (lf 69826438291535) (lf 69826438291535)) (node (lf 3424615) (lf 7010429357724455305228) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1409359877) (lf 123154362794024) (lf 7674584206371291693076) (lf 1409359877)) (node (lf 7449468967) (lf 1117018059967332392) (lf 7449468967) (lf 7449468967)) (node (lf 12544308434414017740820) (lf 9150539929242110165056) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 893021) (lf 134704133701670) (lf 893021) (lf 893021))) (node (node (lf 1187975) (lf 15033491552) (lf 114354578309142) (lf 1187975)) (node (lf 140200551833775) (lf 9371900847131911159852) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832853197) (lf 8412724220483030745172) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 76967290437640) (lf 3211535) (lf 3211535))) (node (node (lf 13745439023113) (lf 774702702281457688) (lf 909831583300042784) (lf 13745439023113)) (node (lf 12027628456416746422278) (lf 1026937269984591924) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 13134604257418382180388) (lf 134703730999304) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3211591) (lf 936838887815544840) (lf 3211591) (lf 3211591))) (node (node (lf 55528357437477) (lf 109955995041832) (lf 891820490707484740) (lf 55528357437477)) (node (lf 990906280989769868) (lf 109964048269376) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974931) (lf 138002668584982) (lf 974931) (lf 974931)) (node (lf 3252619) (lf 999876089398607884) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 954857688062918700) (lf 891813891221798932) (lf 1105927)) (node (lf 3557187603) (lf 1116987273641361452) (lf 3557187603) (lf 3557187603)) (node (lf 135254830104774) (lf 9150503904843137646664) (lf 135254830104774) (lf 135254830104774)) (node (lf 14093884496544902398014) (lf 138001461477438) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214731789) (lf 1144019867529101376) (lf 891820483057057814) (lf 2214731789)) (node (lf 140750441922744) (lf 1144008871808679980) (lf 140750441922744) (lf 140750441922744)) (node (lf 123710025195679) (lf 9372063002007264231514) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490073) (lf 738671705165299720) (lf 3490073) (lf 3490073))) (node (node (lf 10403094669) (lf 112160387203096) (lf 936838887815561252) (lf 10403094669)) (node (lf 114912455614661) (lf 1144039658134208564) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911047) (lf 1130507969470382092) (lf 16040911047) (lf 16040911047)) (node (lf 3178833) (lf 104465953177608) (lf 3178833) (lf 3178833))) (node (node (lf 30239724199971) (lf 1008906378532012072) (lf 7453376422963449479230) (lf 30239724199971)) (node (lf 14966989007) (lf 13422641224) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 1130525562596212762) (lf 2023603) (lf 2023603)) (node (lf 3539325) (lf 936825693675978764) (lf 3539325) (lf 3539325)))) (node (node (node (lf 352267) (lf 112155286732811) (lf 8781541973183208931348) (lf 352267)) (node (lf 11437512784544503578646) (lf 125355869110316) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867118911640) (lf 9150611991234194735176) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17249018081) (lf 1130525565012131902) (lf 17249018081) (lf 17249018081))) (node (node (lf 1812127763) (lf 1026932874287022156) (lf 855785094605422618) (lf 1812127763)) (node (lf 15235375299) (lf 15033172020) (lf 15235375299) (lf 15235375299)) (node (lf 53332555735073) (lf 134703328747588) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162407) (lf 107756703105032) (lf 3162407) (lf 3162407))) (node (node (lf 4228128799) (lf 9150485864056349065240) (lf 104465953177638) (lf 4228128799)) (node (lf 99740291233317385788735498) (lf 139650191573046) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 58830516477995) (lf 137998641709076) (lf 58830516477995) (lf 58830516477995)) (node (lf 3162463) (lf 1071964470836232200) (lf 3162463) (lf 3162463))) (node (node (lf 10994736874783047434250) (lf 954868679756480552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396644407632502259728) (lf 136353669906516) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023543) (lf 138003608223776) (lf 2023543) (lf 2023543)) (node (lf 83571943735320) (lf 7305766414088694906892) (lf 83571943735320) (lf 83571943735320)))))) (node (node (node (node (node (lf 286725) (lf 10200743947) (lf 8191264172823892541452) (lf 286725)) (node (lf 94569476931722) (lf 1116998268757737512) (lf 94569476931722) (lf 94569476931722)) (node (lf 14027432137) (lf 14630600794) (lf 14027432137) (lf 14027432137)) (node (lf 8523800631) (lf 134702523777060) (lf 8523800631) (lf 8523800631))) (node (node (lf 1663115) (lf 125353386082356) (lf 8781587009179482718228) (lf 1663115)) (node (lf 1107989974287311026) (lf 7379562415175108132908) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 51133398212635) (lf 9372062992111659581512) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162371) (lf 1103492972534120516) (lf 3162371) (lf 3162371))) (node (node (lf 10403094675) (lf 981901276328181844) (lf 1071957876719599642) (lf 10403094675)) (node (lf 55531042021443) (lf 17046683700) (lf 55531042021443) (lf 55531042021443)) (node (lf 15101321437) (lf 81371712356360) (lf 15101321437) (lf 15101321437)) (node (lf 3162411) (lf 130849265860616) (lf 3162411) (lf 3162411))) (node (node (lf 4228112407) (lf 9150503878454858579992) (lf 122058139484198) (lf 4228112407)) (node (lf 8043708269824413548682) (lf 8412616117599299239990) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742821) (lf 1130512368053829652) (lf 7315742821) (lf 7315742821)) (node (lf 3440993) (lf 936859778536783880) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335431) (lf 9060122664) (lf 765693303332274196) (lf 1335431)) (node (lf 846771849111306380) (lf 1026937269984591912) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916691) (lf 139654620758136) (lf 14295916691) (lf 14295916691)) (node (lf 2040055) (lf 16443179046) (lf 2040055) (lf 2040055))) (node (node (lf 385041) (lf 12885426187) (lf 122052099178518) (lf 385041)) (node (lf 1548461) (lf 8043699245025388494892) (lf 1548461) (lf 1548461)) (node (lf 9224362949183415074970) (lf 1026932872340865100) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211529) (lf 1130534361642156102) (lf 3211529) (lf 3211529))) (node (node (lf 14295441557) (lf 1117019160485757030) (lf 101166478606368) (lf 14295441557)) (node (lf 125907840311429) (lf 1144024264971190324) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 138000118136840) (lf 15504007331) (lf 15504007331)) (node (lf 3522869) (lf 108856349032456) (lf 3522869) (lf 3522869))) (node (node (lf 2886000675) (lf 954857684640038952) (lf 909828291207708714) (lf 2886000675)) (node (lf 100344827939109294114897932) (lf 9371927874227233570870) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040911023) (lf 93466743095318) (lf 16040911023) (lf 16040911023)) (node (lf 3457387) (lf 8191020978444014092300) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630618117) (lf 136348770959400) (lf 891794094777745428) (lf 4630618117)) (node (lf 130854635823274) (lf 1144050653250650152) (lf 130854635823274) (lf 130854635823274)) (node (lf 14832804037) (lf 1008911876761583680) (lf 14832804037) (lf 14832804037)) (node (lf 2105589) (lf 138004682096678) (lf 2105589) (lf 2105589))) (node (node (lf 1433739) (lf 15436177510) (lf 104465953177622) (lf 1433739)) (node (lf 1144019871287591070) (lf 9371927868729675431980) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14832804045) (lf 9150611997831264501844) (lf 14832804045) (lf 14832804045)) (node (lf 3178773) (lf 765688905285599240) (lf 3178773) (lf 3178773))) (node (node (lf 12349284500) (lf 9150359763266782461976) (lf 1071964470836232224) (lf 12349284500)) (node (lf 15503777987) (lf 1026940568519524404) (lf 15503777987) (lf 15503777987)) (node (lf 1892455) (lf 138002668584968) (lf 1892455) (lf 1892455)) (node (lf 3424585) (lf 107756703236104) (lf 3424585) (lf 3424585))) (node (node (lf 125905692565637) (lf 125351036878888) (lf 909835988728627270) (lf 125905692565637)) (node (lf 5436465223) (lf 125357211287616) (lf 5436465223) (lf 5436465223)) (node (lf 811091) (lf 137999044313114) (lf 811091) (lf 811091)) (node (lf 3473785) (lf 7305604284502109274124) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1630343) (lf 1026915282100977708) (lf 7305766418486741418004) (lf 1630343)) (node (lf 1387172460461703204) (lf 8264961094718503436332) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1843401) (lf 9150539933640156676168) (lf 1843401) (lf 1843401)) (node (lf 140203773386943) (lf 114361558327376) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5435957257) (lf 1008916276754251848) (lf 999907975236206614) (lf 5435957257)) (node (lf 5570601027) (lf 954863182198259764) (lf 5570601027) (lf 5570601027)) (node (lf 14967070927) (lf 1117015860944126048) (lf 14967070927) (lf 14967070927)) (node (lf 3326235) (lf 891794094777597960) (lf 3326235) (lf 3326235))) (node (node (lf 12684796045) (lf 126454038577176) (lf 909828290805055524) (lf 12684796045)) (node (lf 1646791) (lf 1144050653250650164) (lf 1646791) (lf 1646791)) (node (lf 15504023753) (lf 1103496267310956556) (lf 15504023753) (lf 15504023753)) (node (lf 3375445) (lf 122058139484168) (lf 3375445) (lf 3375445))) (node (node (lf 88859811084653856798556166) (lf 13690830888) (lf 8191246189211708604484) (lf 88859811084653856798556166)) (node (lf 14966972615) (lf 123158993305676) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 138000118136864) (lf 1859763) (lf 1859763)) (node (lf 3473791) (lf 882782497342275596) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 286731) (lf 918817895927611416) (lf 81366410772500) (lf 286731)) (node (lf 3020251149) (lf 1026930672914726952) (lf 3020251149) (lf 3020251149)) (node (lf 15101206729) (lf 126458870415456) (lf 15101206729) (lf 15101206729)) (node (lf 16712130743) (lf 1130507971080994852) (lf 16712130743) (lf 16712130743))) (node (node (lf 81000834017446539126980612) (lf 136348770959412) (lf 891797393312530454) (lf 81000834017446539126980612)) (node (lf 135252682399922) (lf 8412580083304722071596) (lf 135252682399922) (lf 135252682399922)) (node (lf 50033349713947) (lf 954875278302806092) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227907) (lf 1130517868833275972) (lf 3227907) (lf 3227907))) (node (node (lf 14161240211) (lf 1144030862645379156) (lf 7453376403172240179226) (lf 14161240211)) (node (lf 55531042086981) (lf 981890277923356724) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490641) (lf 16441851912) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309867) (lf 882790193923571720) (lf 3309867) (lf 3309867))) (node (node (lf 14966579355) (lf 9150566928849641881624) (lf 909831583300042790) (lf 14966579355)) (node (lf 981897982089117834) (lf 8265060179407863906358) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7315693613) (lf 936830094608564244) (lf 7315693613) (lf 7315693613)) (node (lf 3391845) (lf 1071978764487606280) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597579) (lf 1138728) (lf 909808493555613716) (lf 1597579)) (node (lf 385063) (lf 1008926169741606952) (lf 385063) (lf 385063)) (node (lf 14698569923) (lf 8412634137495366893632) (lf 14698569923) (lf 14698569923)) (node (lf 2056315) (lf 138001460477990) (lf 2056315) (lf 2056315))) (node (node (lf 647179) (lf 13691347020) (lf 891802890870751254) (lf 647179)) (node (lf 69823216672799) (lf 9150503889449974857772) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241869909) (lf 1144026463994724428) (lf 6241869909) (lf 6241869909)) (node (lf 3326217) (lf 1130525565817438282) (lf 3326217) (lf 3326217))) (node (node (lf 30238650343447) (lf 83566373699608) (lf 107764488110112) (lf 30238650343447)) (node (lf 8412634141899923931268) (lf 1026932871938015284) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 55531981545509) (lf 16845832200) (lf 55531981545509) (lf 55531981545509)) (node (lf 3350935) (lf 130849265942536) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 1035922479140667432) (lf 7453340383171314171946) (lf 12013887651)) (node (lf 121509793849541) (lf 9371954895824997842998) (lf 121509793849541) (lf 121509793849541)) (node (lf 2105583) (lf 134703328296982) (lf 2105583) (lf 2105583)) (node (lf 3309935) (lf 738667307118805004) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000375941) (lf 94567328546860) (lf 1071938082556919828) (lf 10000375941)) (node (lf 11215908652483279650832) (lf 900814488306352172) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1827027) (lf 9150620994035402981440) (lf 1827027) (lf 1827027)) (node (lf 2007229) (lf 1103492970789290026) (lf 2007229) (lf 2007229))) (node (node (lf 1695879) (lf 16643981323) (lf 114361557975062) (lf 1695879)) (node (lf 4362592289) (lf 9371954890327439704108) (lf 4362592289) (lf 4362592289)) (node (lf 69825498701915) (lf 8486511200076538052698) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 909804095508938760) (lf 3162391) (lf 3162391))) (node (node (lf 10404368998033136959498) (lf 918817891967991832) (lf 1071965570347876384) (lf 10404368998033136959498)) (node (lf 44535120453701) (lf 1144034160575987764) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 138004682096648) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 122052099227656) (lf 3195211) (lf 3195211))) (node (node (lf 125355399856260) (lf 139646432870440) (lf 936859785516154954) (lf 125355399856260)) (node (lf 6375989323) (lf 139650862661696) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 138001058578458) (lf 2023669) (lf 2023669)) (node (lf 3219847) (lf 8781343810401557757964) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79790579942186610048679940) (lf 1116987274648551468) (lf 7453367392674450538516) (lf 79790579942186610048679940)) (node (lf 1499191) (lf 9371765739143089799212) (lf 1499191) (lf 1499191)) (node (lf 1646745) (lf 9150566955237920948296) (lf 1646745) (lf 1646745)) (node (lf 9445881521099197104318) (lf 138004682702958) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14026940557) (lf 1117002667811340360) (lf 84664945737754) (lf 14026940557)) (node (lf 13356277955) (lf 1116992771199516724) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612319) (lf 1144039658134257764) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277089) (lf 1071938082556772360) (lf 3277089) (lf 3277089))) (node (node (lf 120958896783508) (lf 8265006119719660945432) (lf 7453340379872779288612) (lf 120958896783508)) (node (lf 1712329) (lf 116560447045686) (lf 1712329) (lf 1712329)) (node (lf 1876169) (lf 134700106694676) (lf 1876169) (lf 1876169)) (node (lf 3490133) (lf 936853181466918920) (lf 3490133) (lf 3490133))) (node (node (lf 22542605918217) (lf 15301640232) (lf 8191291226307494019142) (lf 22542605918217)) (node (lf 1712209) (lf 136353133035596) (lf 1712209) (lf 1712209)) (node (lf 991349) (lf 134703462531104) (lf 991349) (lf 991349)) (node (lf 100064618266635) (lf 7453250294686092181516) (lf 100064618266635) (lf 100064618266635))))) (node (node (node (node (lf 548899) (lf 1008889885857349643) (lf 891794094777614356) (lf 548899)) (node (lf 7315234853) (lf 981896874993221672) (lf 7315234853) (lf 7315234853)) (node (lf 1728595) (lf 126459138850916) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 1130514568150859812) (lf 2023655) (lf 2023655))) (node (node (lf 13758505101) (lf 12214255627) (lf 90162369658902) (lf 13758505101)) (node (lf 105565532897432) (lf 9371810775139363586092) (lf 105565532897432) (lf 105565532897432)) (node (lf 104576584816600607743361050) (lf 8412697194487219961932) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293443) (lf 1130534361507938372) (lf 3293443) (lf 3293443))) (node (node (lf 46732801155093) (lf 1144034160575987723) (lf 882795691481792544) (lf 46732801155093)) (node (lf 97926681115943860034904068) (lf 1116998268757737524) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1859683) (lf 7851999240) (lf 1859683) (lf 1859683)) (node (lf 3244337) (lf 999883785980035080) (lf 3244337) (lf 3244337))) (node (node (lf 53330676293657) (lf 9371972893730832941080) (lf 999906875724562470) (lf 53330676293657)) (node (lf 44535388921869) (lf 8043735279319965663286) (lf 44535388921869) (lf 44535388921869)) (node (lf 61030076833871) (lf 137999044263958) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539301) (lf 666609713215078412) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7158066364012550996100) (lf 112159246352424) (lf 828752501322055700) (lf 7158066364012550996100)) (node (lf 4228243499) (lf 1117015860944044072) (lf 4228243499) (lf 4228243499)) (node (lf 46734814781461) (lf 8265096213702441074752) (lf 46734814781461) (lf 46734814781461)) (node (lf 2089211) (lf 138001997414438) (lf 2089211) (lf 2089211))) (node (node (lf 647215) (lf 14630838362) (lf 107756703236118) (lf 647215)) (node (lf 140200686117047) (lf 8412670155297269645356) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241820749) (lf 981901274113589332) (lf 6241820749) (lf 6241820749)) (node (lf 3293453) (lf 1103512765488545886) (lf 3293453) (lf 3293453))) (node (node (lf 10256632915856606773254) (lf 83569997578264) (lf 122058139484192) (lf 10256632915856606773254)) (node (lf 1630279) (lf 1144026463994478644) (lf 1630279) (lf 1630279)) (node (lf 13134568224772871192612) (lf 138001863180296) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3547567) (lf 855774093314916360) (lf 3547567) (lf 3547567))) (node (node (lf 29139809902627) (lf 100059182432296) (lf 936853188446388286) (lf 29139809902627)) (node (lf 121510062301325) (lf 9371981917422762115126) (lf 121510062301325) (lf 121510062301325)) (node (lf 958547) (lf 134703730999318) (lf 958547) (lf 958547)) (node (lf 3424627) (lf 891789696731103244) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221666949) (lf 11543863340) (lf 7453250299084138692628) (lf 13221666949)) (node (lf 1466419) (lf 1008900880973856812) (lf 1466419) (lf 1466419)) (node (lf 2023623) (lf 9372062987713613070400) (lf 2023623) (lf 2023623)) (node (lf 69826438225983) (lf 1130525563669954602) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 7600842271574581133446) (lf 900825487650652224) (lf 909831583300042774) (lf 7600842271574581133446)) (node (lf 106115624304824) (lf 9150620983040286703660) (lf 106115624304824) (lf 106115624304824)) (node (lf 12913288357932668928030) (lf 9150621008329054142554) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293463) (lf 81365337014280) (lf 3293463) (lf 3293463))) (node (node (lf 14698143899) (lf 8043600154838469885976) (lf 882795691481808932) (lf 14698143899)) (node (lf 1477224663142154308) (lf 1117015860944044084) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 13208400238163494748198) (lf 134699569954828) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3391821) (lf 891806189405683720) (lf 3391821) (lf 3391821))) (node (node (lf 30239724216359) (lf 918834384642424872) (lf 1071978769453793374) (lf 30239724216359)) (node (lf 7449862223) (lf 123158724870216) (lf 7449862223) (lf 7449862223)) (node (lf 2056439) (lf 1130512368456482842) (lf 2056439) (lf 2056439)) (node (lf 3441021) (lf 882782497342226444) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1138699) (lf 425995) (lf 7453376399873705295892) (lf 1138699)) (node (lf 65425170161703) (lf 116559775957036) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101239449) (lf 9150593976835685220424) (lf 15101239449) (lf 15101239449)) (node (lf 17249067233) (lf 1130514569895690302) (lf 17249067233) (lf 17249067233))) (node (node (lf 1812111379) (lf 981896874993221643) (lf 101165404831770) (lf 1812111379)) (node (lf 13624729795) (lf 13690830900) (lf 13624729795) (lf 13624729795)) (node (lf 1843297) (lf 137999716098084) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 2550317064) (lf 3195173) (lf 3195173))) (node (node (lf 1302559) (lf 8043681219631762702360) (lf 101166478606374) (lf 1302559)) (node (lf 58829979607107) (lf 126456051843126) (lf 58829979607107) (lf 58829979607107)) (node (lf 59930565173323) (lf 137998641659924) (lf 59930565173323) (lf 59930565173323)) (node (lf 3440987) (lf 909834881834975240) (lf 3440987) (lf 3440987))) (node (node (lf 10994466657705893576714) (lf 17046683688) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 101553310987325458780586000) (lf 125358553464916) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040053) (lf 134704133701664) (lf 2040053) (lf 2040053)) (node (lf 119855827861515) (lf 909828289194442764) (lf 119855827861515) (lf 119855827861515))))) (node (node (node (node (lf 1204357) (lf 1116976279532273688) (lf 1071938082556788756) (lf 1204357)) (node (lf 103915460059277) (lf 1117004865827602472) (lf 103915460059277) (lf 103915460059277)) (node (lf 12470404363979179180050) (lf 136354877866086) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 206716307161204) (lf 1130534359360454692) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 13758734477) (lf 1026920777309929483) (lf 107756703186966) (lf 13758734477)) (node (lf 1116998273120780440) (lf 900814490588217388) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 120410684874907) (lf 8412724216084984234060) (lf 120410684874907) (lf 120410684874907)) (node (lf 3514795) (lf 1130517868967493702) (lf 3514795) (lf 3514795))) (node (node (lf 10182981059645284720644) (lf 1144037459715145824) (lf 107756703236128) (lf 10182981059645284720644)) (node (lf 125908377182403) (lf 981894675969933364) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 134701180551176) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 93461307195400) (lf 3375413) (lf 3375413))) (node (node (lf 87046201075363972919787536) (lf 11543085096) (lf 999913472794427430) (lf 87046201075363972919787536)) (node (lf 44535388872717) (lf 9150539923744552026166) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503516619794991923246) (lf 90168208162838) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3457383) (lf 7231790286609372577804) (lf 3457383) (lf 3457383)))) (node (node (node (lf 2483101701) (lf 125353386082344) (lf 8191093040436098662420) (lf 2483101701)) (node (lf 7449600047) (lf 1144039658134208552) (lf 7449600047) (lf 7449600047)) (node (lf 102762974726246480931749908) (lf 8265123235300205346880) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1711434936395595868) (lf 138002668584998) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1302673) (lf 15033524320) (lf 122052099227670) (lf 1302673)) (node (lf 140200551833759) (lf 8265123224305089069100) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810651) (lf 1008922871877861460) (lf 1810651) (lf 1810651)) (node (lf 3244303) (lf 693631310173929480) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768329) (lf 94568200896536) (lf 891820483057057824) (lf 18143619768329)) (node (lf 98531217785703672605851654) (lf 1035944469373550644) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369789637) (lf 138002265882632) (lf 15369789637) (lf 15369789637)) (node (lf 3227975) (lf 999889283538255880) (lf 3227975) (lf 3227975))) (node (node (lf 55528894308389) (lf 112155286732840) (lf 909834889216999492) (lf 55528894308389)) (node (lf 990904631520952460) (lf 112163071557696) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974899) (lf 134705073340438) (lf 974899) (lf 974899)) (node (lf 3375481) (lf 1071933684510277644) (lf 3375481) (lf 3375481)))) (node (node (node (lf 73735) (lf 954857688331354156) (lf 909828289731313684) (lf 73735)) (node (lf 12282388643) (lf 1144008871808237612) (lf 12282388643) (lf 12282388643)) (node (lf 1843413) (lf 9371864833728054919240) (lf 1843413) (lf 1843413)) (node (lf 14093884496544365527102) (lf 134703329247300) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 139277) (lf 1144019866924613643) (lf 936856480001851414) (lf 139277)) (node (lf 140750441906360) (lf 9372062976718496792620) (lf 140750441906360) (lf 140750441906360)) (node (lf 17114603743) (lf 1026943867457142880) (lf 17114603743) (lf 17114603743)) (node (lf 3162395) (lf 81366410756104) (lf 3162395) (lf 3162395))) (node (node (lf 12684845205) (lf 116558433779736) (lf 828755800930730020) (lf 12684845205)) (node (lf 13490512069) (lf 1117019159478976564) (lf 13490512069) (lf 13490512069)) (node (lf 16577781959) (lf 1103489670241091596) (lf 16577781959) (lf 16577781959)) (node (lf 3211601) (lf 107764488110088) (lf 3211601) (lf 3211601))) (node (node (lf 56628003266595) (lf 1026920777309929512) (lf 7674737351848366751806) (lf 56628003266595)) (node (lf 16040730831) (lf 136352864600136) (lf 16040730831) (lf 16040730831)) (node (lf 2056419) (lf 1130534358689366042) (lf 2056419) (lf 2056419)) (node (lf 3359103) (lf 738667307253137420) (lf 3359103) (lf 3359103)))) (node (node (node (lf 614411) (lf 112159514787892) (lf 7674755343157132083220) (lf 614411)) (node (lf 11437512780695877238806) (lf 126455380754476) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 9150620998433449492552) (lf 1794139) (lf 1794139)) (node (lf 17249018049) (lf 1071961173174108222) (lf 17249018049) (lf 17249018049))) (node (node (lf 3422740499) (lf 112157300195339) (lf 891813891624452122) (lf 3422740499)) (node (lf 8338874188302428700867) (lf 15301640244) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457348688) (lf 138002266234954) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3211559) (lf 108856348950536) (lf 3211559) (lf 3211559))) (node (node (lf 6375612447) (lf 9371846792941266337816) (lf 107764488110118) (lf 6375612447)) (node (lf 113813212455107) (lf 7379562420672666271798) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288176133265261609034) (lf 1130496974890811412) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3318163) (lf 909835981346619400) (lf 3318163) (lf 3318163))) (node (node (lf 96218878664867) (lf 981890277923356712) (lf 96218878664867) (lf 96218878664867)) (node (lf 12396644407632368042000) (lf 139652204838996) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523817079) (lf 134706147213344) (lf 8523817079) (lf 8523817079)) (node (lf 83565568262155) (lf 7453340366678639755276) (lf 83565568262155) (lf 83565568262155)))))) (node (node (node (node (node (lf 548869) (lf 10201686040) (lf 8781559983183671934988) (lf 548869)) (node (lf 95668988559498) (lf 918844280247222312) (lf 95668988559498) (lf 95668988559498)) (node (lf 114912724066449) (lf 136354072559706) (lf 114912724066449) (lf 114912724066449)) (node (lf 7986798647) (lf 101166076616740) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155085) (lf 125351036878859) (lf 84664945688598) (lf 1155085)) (node (lf 1107989974287311026) (lf 7822284272944942678060) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 52232909905995) (lf 8043735291414593568844) (lf 52232909905995) (lf 52232909905995)) (node (lf 3187075) (lf 936856482484977732) (lf 3187075) (lf 3187075))) (node (node (lf 12013707411) (lf 1026937272333533268) (lf 7453340374375221149722) (lf 12013707411)) (node (lf 46734412161093) (lf 900825483422728244) (lf 46734412161093) (lf 46734412161093)) (node (lf 123710025212113) (lf 134700106678280) (lf 123710025212113) (lf 123710025212113)) (node (lf 3195179) (lf 84664543035400) (lf 3195179) (lf 3195179))) (node (node (lf 6375596055) (lf 8043735262827291246616) (lf 130854232637478) (lf 6375596055)) (node (lf 927853687049044106) (lf 9150485880549023481910) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742797) (lf 1130514567077117972) (lf 7315742797) (lf 7315742797)) (node (lf 3490145) (lf 999910174259494920) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597575) (lf 100064618266664) (lf 101165002129428) (lf 1597575)) (node (lf 103365704188044) (lf 116555346772008) (lf 103365704188044) (lf 103365704188044)) (node (lf 1794259) (lf 8412616123096857378880) (lf 1794259) (lf 1794259)) (node (lf 2105593) (lf 12349038630) (lf 2105593) (lf 2105593))) (node (node (lf 647185) (lf 13422878792) (lf 90162503909398) (lf 647185)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 9224371956382669815962) (lf 9150611993433217990732) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227913) (lf 1103496271471706186) (lf 3227913) (lf 3227913))) (node (node (lf 14295408773) (lf 1144040757645852683) (lf 891806189405683744) (lf 14295408773)) (node (lf 125908377182341) (lf 954875276826345524) (lf 125908377182341) (lf 125908377182341)) (node (lf 1035953273856082082) (lf 12348989448) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359031) (lf 111055640723464) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 981879282806915112) (lf 936849888971980842) (lf 11476967587)) (node (lf 114912724082885) (lf 8412724203990356328502) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718415) (lf 138000118136854) (lf 17114718415) (lf 17114718415)) (node (lf 3162479) (lf 8781316788803793485836) (lf 3162479) (lf 3162479)))) (node (node (node (lf 2483200005) (lf 139647037456424) (lf 909808493555662868) (lf 2483200005)) (node (lf 4362461229) (lf 819749693805723692) (lf 4362461229) (lf 4362461229)) (node (lf 14832803989) (lf 9150593972437638709312) (lf 14832803989) (lf 14832803989)) (node (lf 2105565) (lf 1130507971483648042) (lf 2105565) (lf 2105565))) (node (node (lf 1695883) (lf 868363) (lf 107764488110102) (lf 1695883)) (node (lf 9371810785588483047582) (lf 8412724198492798189612) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1810645) (lf 9371972926716181774420) (lf 1810645) (lf 1810645)) (node (lf 3195157) (lf 101164465094664) (lf 3195157) (lf 3195157))) (node (node (lf 1269787) (lf 9371720692151699734552) (lf 909835981346619424) (lf 1269787)) (node (lf 15503843527) (lf 1035947767908483124) (lf 15503843527) (lf 15503843527)) (node (lf 61029808365607) (lf 134705073340424) (lf 61029808365607) (lf 61029808365607)) (node (lf 3457353) (lf 108856349081608) (lf 3457353) (lf 3457353))) (node (node (lf 94569074278532) (lf 126450682724392) (lf 936857586492899398) (lf 94569074278532)) (node (lf 6376005711) (lf 126456722931776) (lf 6376005711) (lf 6376005711)) (node (lf 811059) (lf 137999044362266) (lf 811059) (lf 811059)) (node (lf 3506553) (lf 7453178237092054122508) (lf 3506553) (lf 3506553)))) (node (node (node (lf 22541666164741) (lf 1035922481355735084) (lf 7453340371076686266388) (lf 22541666164741)) (node (lf 1387172460461703188) (lf 8412535047308448284716) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 2040033) (lf 9371900862525073948744) (lf 2040033) (lf 2040033)) (node (lf 9445881521099734106334) (lf 138002669437008) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 270353) (lf 1026930675263766600) (lf 936859778536783894) (lf 270353)) (node (lf 5033746499) (lf 1008906378532012084) (lf 5033746499) (lf 5033746499)) (node (lf 17114587355) (lf 1144037459111002208) (lf 17114587355) (lf 17114587355)) (node (lf 3178785) (lf 909808493555515400) (lf 3178785) (lf 3178785))) (node (node (lf 14832279693) (lf 10201415704) (lf 936849888569327652) (lf 14832279693)) (node (lf 14027399365) (lf 105565330604086) (lf 14027399365) (lf 14027399365)) (node (lf 2040039) (lf 1103503963892465676) (lf 2040039) (lf 2040039)) (node (lf 3391829) (lf 130854232637448) (lf 3391829) (lf 3391829))) (node (node (lf 88859811120685952419553286) (lf 14227767336) (lf 8191291225207982391364) (lf 88859811120685952419553286)) (node (lf 16040714439) (lf 125358016593996) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 16443179040) (lf 1728691) (lf 1728691)) (node (lf 3506559) (lf 891789696731234316) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548875) (lf 954846692946640920) (lf 765693303332192276) (lf 548875)) (node (lf 7315234859) (lf 109958276907048) (lf 7315234859) (lf 7315234859)) (node (lf 14027399313) (lf 15033253984) (lf 14027399313) (lf 14027399313)) (node (lf 17114783975) (lf 1103489671851704356) (lf 17114783975) (lf 17114783975))) (node (node (lf 9887797121270329483274) (lf 139647037456436) (lf 909811792090447894) (lf 9887797121270329483274)) (node (lf 106115288719513) (lf 8486367059599694495788) (lf 106115288719513) (lf 106115288719513)) (node (lf 104576584825608357357961290) (lf 9150539935839179931724) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3252619) (lf 1103503967650562116) (lf 3252619) (lf 3252619))) (node (node (lf 945853788618653843) (lf 1008926172627337306) (lf 7674755346455666966554) (lf 945853788618653843)) (node (lf 55531042021381) (lf 1008911876090232884) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101305041) (lf 16844505096) (lf 15101305041) (lf 15101305041)) (node (lf 3391789) (lf 891797393312530440) (lf 3391789) (lf 3391789))) (node (node (lf 14966841503) (lf 8412724187497681911832) (lf 891820483057057830) (lf 14966841503)) (node (lf 1679437) (lf 918834386655871030) (lf 1679437) (lf 1679437)) (node (lf 7315497005) (lf 1130525562193559572) (lf 7315497005) (lf 7315497005)) (node (lf 3424613) (lf 666609712141336588) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335443) (lf 105562176487464) (lf 936830091722489876) (lf 1335443)) (node (lf 516143) (lf 1117012562409111592) (lf 516143) (lf 516143)) (node (lf 14698569875) (lf 918839884214009920) (lf 14698569875) (lf 14698569875)) (node (lf 1040507) (lf 134703328296998) (lf 1040507) (lf 1040507))) (node (node (lf 253959) (lf 14228185172) (lf 936838887815544854) (lf 253959)) (node (lf 11732696719620923834398) (lf 9371864818334892130348) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 6241869901) (lf 9372062994310682837068) (lf 6241869901) (lf 6241869901)) (node (lf 3178765) (lf 1130534361910591562) (lf 3178765) (lf 3178765))) (node (node (lf 84022336846697872777953286) (lf 10200875032) (lf 108863999754272) (lf 84022336846697872777953286)) (node (lf 8412670170696942895236) (lf 1035940071326974004) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 59930162274341) (lf 134702925594632) (lf 59930162274341) (lf 59930162274341)) (node (lf 3408193) (lf 90162503909384) (lf 3408193) (lf 3408193))) (node (node (lf 15235113123) (lf 94565113888808) (lf 882809992917844030) (lf 15235113123)) (node (lf 112713566560397) (lf 8486529194683838267446) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958097) (lf 138001863180310) (lf 1958097) (lf 1958097)) (node (lf 3482023) (lf 76968364261388) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 819749699509993516) (lf 828755799856988180) (lf 11074117765)) (node (lf 1369119578441187344) (lf 918828887084269612) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 1728711) (lf 9371981922920320254016) (lf 1728711) (lf 1728711)) (node (lf 1810621) (lf 1130514568553513002) (lf 1810621) (lf 1810621))) (node (node (lf 1433759) (lf 16644137080) (lf 122058139484182) (lf 1433759)) (node (lf 175926223028256) (lf 1026915280154820652) (lf 175926223028256) (lf 175926223028256)) (node (lf 69825498701855) (lf 1008926170412744794) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211543) (lf 936825693675814920) (lf 3211543) (lf 3211543))) (node (node (lf 1270064574955216906) (lf 1026904284635496472) (lf 936859778536783904) (lf 1270064574955216906)) (node (lf 40136939708425) (lf 1026943867054456884) (lf 40136939708425) (lf 40136939708425)) (node (lf 65427854647335) (lf 1103463281961631756) (lf 65427854647335) (lf 65427854647335)) (node (lf 3260747) (lf 130849265991688) (lf 3260747) (lf 3260747))) (node (node (lf 1026915284114751620) (lf 12214255656) (lf 999910180299456586) (lf 1026915284114751620)) (node (lf 7449731147) (lf 112163608428616) (lf 7449731147) (lf 7449731147)) (node (lf 2007267) (lf 1130507970409906202) (lf 2007267) (lf 2007267)) (node (lf 3375485) (lf 738667307118886924) (lf 3375485) (lf 3375485)))) (node (node (node (lf 79791760533807327459983364) (lf 1116987274916986924) (lf 7674728321559367811092) (lf 79791760533807327459983364)) (node (lf 34638307680295) (lf 105564659515436) (lf 34638307680295) (lf 34638307680295)) (node (lf 2039961) (lf 9371927884122838220872) (lf 2039961) (lf 2039961)) (node (lf 9408965512754617893054) (lf 1130511271360757822) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 13959831692) (lf 1144024265575612488) (lf 882790193923620890) (lf 13959831692)) (node (lf 13624713411) (lf 1144014369366392884) (lf 13624713411) (lf 13624713411)) (node (lf 17114587343) (lf 9372063008604333998182) (lf 17114587343) (lf 17114587343)) (node (lf 3293473) (lf 84664140349448) (lf 3293473) (lf 3293473))) (node (node (lf 120958896783500) (lf 8412580072309605793816) (lf 7674728330355460833316) (lf 120958896783500)) (node (lf 1663051) (lf 119858981978166) (lf 1663051) (lf 1663051)) (node (lf 2040009) (lf 137998641578004) (lf 2040009) (lf 2040009)) (node (lf 3539285) (lf 999903577189629960) (lf 3539285) (lf 3539285))) (node (node (lf 2751782921) (lf 15435874344) (lf 8191291228506517274698) (lf 2751782921)) (node (lf 53331750412361) (lf 139651667968076) (lf 53331750412361) (lf 53331750412361)) (node (lf 958565) (lf 138001997414432) (lf 958565) (lf 958565)) (node (lf 1105931) (lf 855785093665898508) (lf 1105931) (lf 1105931))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026904286984699928) (lf 909808493555531796) (lf 77978150488493595035746308)) (node (lf 11068532857727317475340) (lf 1008918473160097832) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107603027) (lf 15301689444) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 1103496268921569316) (lf 16577781943) (lf 16577781943))) (node (node (lf 112711552868493) (lf 12214951990) (lf 2550398998) (lf 112711552868493)) (node (lf 136352328261814) (lf 7527172396562072010796) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 981896876067078220) (lf 121510733373595) (lf 121510733373595)) (node (lf 3318163) (lf 1103492972668338246) (lf 3318163) (lf 3318163))) (node (node (lf 10182836929063844724740) (lf 1035951068658057312) (lf 891802890870751264) (lf 10182836929063844724740)) (node (lf 117111478853827) (lf 1144019866924613684) (lf 117111478853827) (lf 117111478853827)) (node (lf 6913040483) (lf 16441933832) (lf 6913040483) (lf 6913040483)) (node (lf 3260721) (lf 1071941381091704840) (lf 3260721) (lf 3260721))) (node (node (lf 10625612834976808763408) (lf 9372062965723380514840) (lf 1071964470836232230) (lf 10625612834976808763408)) (node (lf 42336231399437) (lf 8265096208204882935862) (lf 42336231399437) (lf 42336231399437)) (node (lf 61030076833839) (lf 16441933846) (lf 61030076833839) (lf 61030076833839)) (node (lf 3359079) (lf 6272559594774731063308) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1089541) (lf 116557292929064) (lf 7305649324896429572116) (lf 1089541)) (node (lf 7449468971) (lf 1144037459110920232) (lf 7449468971) (lf 7449468971)) (node (lf 12544308438262509879364) (lf 8412670166292385923136) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2056411) (lf 134703730999334) (lf 2056411) (lf 2056411))) (node (node (lf 81605370723245044590002182) (lf 14630469643) (lf 108856349081622) (lf 81605370723245044590002182)) (node (lf 140200686117039) (lf 954857686116761644) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305051) (lf 9150566961834990714964) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 1130534363252768862) (lf 3326221) (lf 3326221))) (node (node (lf 1253401) (lf 1116976278524985368) (lf 130854232637472) (lf 1253401)) (node (lf 56629748359235) (lf 981901273039798324) (lf 56629748359235) (lf 56629748359235)) (node (lf 13134604253569890156580) (lf 134703462531080) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3195205) (lf 882795691481792520) (lf 3195205) (lf 3195205))) (node (node (lf 55528894275619) (lf 426024) (lf 999903583229689918) (lf 55528894275619)) (node (lf 121509793800333) (lf 1144014369366818870) (lf 121509793800333) (lf 121509793800333)) (node (lf 1007735) (lf 138002265882646) (lf 1007735) (lf 1007735)) (node (lf 3473779) (lf 909804095509020684) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221798021) (lf 900814492534374444) (lf 855785094202769428) (lf 13221798021)) (node (lf 3691421747) (lf 1026915279751774252) (lf 3691421747) (lf 3691421747)) (node (lf 14967005383) (lf 8412634141893413404744) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544902529118) (lf 1130534359763107882) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1187857) (lf 918839886160166976) (lf 936853181466918934) (lf 1187857)) (node (lf 1153027620231151800) (lf 9371981911925203976236) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321435) (lf 1117012562409242714) (lf 15101321435) (lf 15101321435)) (node (lf 3326231) (lf 693635708220506120) (lf 3326231) (lf 3326231))) (node (node (lf 14698111123) (lf 8264961083723387158552) (lf 891802890870767652) (lf 14698111123)) (node (lf 1477224663142154248) (lf 1144037459110920244) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16040911075) (lf 137998104838156) (lf 16040911075) (lf 16040911075)) (node (lf 3457357) (lf 909820588183601160) (lf 3457357) (lf 3457357))) (node (node (lf 56628003282983) (lf 954863182198259752) (lf 7453367415764194721854) (lf 56628003282983)) (node (lf 14027448523) (lf 125357748158536) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 1130514567479771162) (lf 2023651) (lf 2023651)) (node (lf 3473789) (lf 891789696731185164) (lf 3473789) (lf 3473789)))) (node (node (node (lf 106507) (lf 109960223064116) (lf 7674737328758622568468) (lf 106507)) (node (lf 65424633159703) (lf 119858310889516) (lf 65424633159703) (lf 65424633159703)) (node (lf 16711852185) (lf 9371954905720602493000) (lf 16711852185) (lf 16711852185)) (node (lf 17249067201) (lf 1103496270666399806) (lf 17249067201) (lf 17249067201))) (node (node (lf 3422724115) (lf 981896878281670732) (lf 909811792090546202) (lf 3422724115)) (node (lf 14161600707) (lf 14227767348) (lf 14161600707) (lf 14161600707)) (node (lf 53332690051105) (lf 16845283366) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227941) (lf 93461307113480) (lf 3227941) (lf 3227941))) (node (node (lf 2214846491) (lf 8265042148516679974936) (lf 909820588183601190) (lf 2214846491)) (node (lf 99739700883462732043010058) (lf 12214681654) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 59930564976683) (lf 1103472078591655956) (lf 59930564976683) (lf 59930564976683)) (node (lf 3473755) (lf 936856480001851400) (lf 3473755) (lf 3473755))) (node (node (lf 90068884478223274941366282) (lf 900825483422728232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396576851988690042896) (lf 126458065109076) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007269) (lf 138002668584992) (lf 2007269) (lf 2007269)) (node (lf 123154362793995) (lf 936849886958714892) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 1335429) (lf 1143997877296545816) (lf 7453178241490100633620) (lf 1335429)) (node (lf 103915460010125) (lf 1144026463994478632) (lf 103915460010125) (lf 103915460010125)) (node (lf 1745107) (lf 139653412798566) (lf 1745107) (lf 1745107)) (node (lf 206716307161204) (lf 134701583253542) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7527046280383705464964) (lf 1035927978913873974) (lf 108856349032470) (lf 7527046280383705464964)) (node (lf 136352328261784) (lf 9150485875051465343020) (lf 136352328261784) (lf 136352328261784)) (node (lf 9224371956933029675210) (lf 1008918473831350348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3547567) (lf 1103503967784779846) (lf 3547567) (lf 3547567))) (node (node (lf 10268876947) (lf 125351439925259) (lf 108856349081632) (lf 10268876947)) (node (lf 125907840344261) (lf 1008916274136809524) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369789635) (lf 137999715434504) (lf 15369789635) (lf 15369789635)) (node (lf 3391797) (lf 12348293128) (lf 3391797) (lf 3391797))) (node (node (lf 1335331) (lf 864785690750451752) (lf 1071978764487606310) (lf 1335331)) (node (lf 100344827939109294114947140) (lf 9371900852629469298742) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13503584176538181550126) (lf 137999715434518) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3359083) (lf 7305577262904345001996) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630585349) (lf 126452897726504) (lf 765693303332323348) (lf 4630585349)) (node (lf 12819226795) (lf 126450951569448) (lf 12819226795) (lf 12819226795)) (node (lf 12544308438262509764628) (lf 9150566950839874437184) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2105595) (lf 134705073340454) (lf 2105595) (lf 2105595))) (node (node (lf 1433745) (lf 15301640203) (lf 882798990016725014) (lf 1433745)) (node (lf 864796144030826654) (lf 8412697176895033917484) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305045) (lf 9150593983432754987092) (lf 15101305045) (lf 15101305045)) (node (lf 3260687) (lf 76967961526280) (lf 3260687) (lf 3260687))) (node (node (lf 18143619751945) (lf 7379472332187444281368) (lf 909834881834975264) (lf 18143619751945)) (node (lf 12027736542807803314182) (lf 1117009263874179124) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15369789605) (lf 114357061681160) (lf 15369789605) (lf 15369789605)) (node (lf 3260743) (lf 93461307244552) (lf 3260743) (lf 3260743))) (node (node (lf 55528894341157) (lf 116553870114856) (lf 936856486981271620) (lf 55528894341157)) (node (lf 990906280989720716) (lf 116561118134336) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1007715) (lf 138003608223766) (lf 1007715) (lf 1007715)) (node (lf 3408249) (lf 693631310576697356) (lf 3408249) (lf 3408249)))) (node (node (node (lf 188423) (lf 981879286095626284) (lf 936849887495585812) (lf 188423)) (node (lf 12282388627) (lf 100067101294636) (lf 12282388627) (lf 12282388627)) (node (lf 1745097) (lf 8043735289215570313288) (lf 1745097) (lf 1745097)) (node (lf 141304358887615) (lf 134703463465030) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 5435957261) (lf 918844284206678088) (lf 999906875724562454) (lf 5435957261)) (node (lf 1597507) (lf 12214255668) (lf 1597507) (lf 1597507)) (node (lf 15101321375) (lf 9371972933313251541088) (lf 15101321375) (lf 15101321375)) (node (lf 3195163) (lf 101165002031112) (lf 3195163) (lf 3195163))) (node (node (lf 14832328853) (lf 119856968712216) (lf 855785095276511268) (lf 14832328853)) (node (lf 13490512069) (lf 1144040757645852724) (lf 13490512069) (lf 13490512069)) (node (lf 1108016365720846534) (lf 1103490769752735756) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244369) (lf 108863999754248) (lf 3244369) (lf 3244369))) (node (node (lf 56628540137507) (lf 1116992771199516712) (lf 7674755366246876266558) (lf 56628540137507)) (node (lf 13893198023) (lf 139651399532616) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 134701180551200) (lf 2056403) (lf 2056403)) (node (lf 3383707) (lf 828752500785184780) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155211) (lf 119855827861556) (lf 8191264177221939052564) (lf 1155211)) (node (lf 105015777091763) (lf 11543593004) (lf 105015777091763) (lf 105015777091763)) (node (lf 52233044189259) (lf 9371981927318366765128) (lf 52233044189259) (lf 52233044189259)) (node (lf 2105569) (lf 1130534361105285182) (lf 2105569) (lf 2105569))) (node (node (lf 5570224147) (lf 112159515033676) (lf 909828290133966874) (lf 5570224147)) (node (lf 1613893) (lf 15435874356) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348640) (lf 138003608412254) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227943) (lf 111055640641544) (lf 3227943) (lf 3227943))) (node (node (lf 2080595991) (lf 7822338305145354944536) (lf 108863999754278) (lf 2080595991)) (node (lf 120410416455883) (lf 7822284278442500816950) (lf 120410416455883) (lf 120410416455883)) (node (lf 109412288176133265261609002) (lf 1103486372243030036) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342687) (lf 936857579513495560) (lf 3342687) (lf 3342687))) (node (node (lf 783720904639398026) (lf 1008911876090232872) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027448525) (lf 123159932829786) (lf 14027448525) (lf 14027448525)) (node (lf 8121147495) (lf 138004682096672) (lf 8121147495) (lf 8121147495)) (node (lf 83571943833624) (lf 7453367388276404027404) (lf 83571943833624) (lf 83571943833624)))))))
set_option maxRecDepth 524288 in
private def p37413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c3a993ce391a7a4c3c0719238a64b05dc05b808b26471ae43e586aea643014404f531f81ba084c127529d87ae4a7298ec3cf07a63a62970c6fb0e061a1c34b86a30e824b8298dc6bd016d4c6605b86b90d7a1a1c34786a30e7a4b869708070a62f1eec39e53158e061df43a053138e32093a988c19f040d4c3e0d281e4a61b1534985529d80fe18dc94e47178c8618fc31a85e10baa0a2438b530b85ce0d0a984d273047e4c1e0178206a60b08fc10353039baa48ec6eb530180da000c09752e9a5d20f246a252ff8112093497ec6b125f71f3438952f9810a0f5c06a52f7a5e602da977d2ef016d4bd63dd86d0a5e71b44978c7bb0d794bbe35f922d025d4bb605b86bd25d71a3c3688134a5d308c496e92e7816e1b0412887198d2e1c62972d2e31bb6061c6ca52e382fe060c6df52e1800e0cf296fc07900f6372296ec0eb01c6351296dc04f038d4b663e586cca56f017c95b52cb80be00f4070813d255b01b4940c0b725021a8a945c7ab0dc5387631a89f50b2627ba4d6c635135e26cc2c989ac8d374ab470e8e450d3607b46a6469ba5161a6a94ac26d05964b4293fd23704991a6e9568e1d1c8a0684965807f0d3608243218221047e081c01792b11bba01e493f929525ad49fe11f92cb00fe081c012927f078239b406a818f1d6d4b5e11680610c6a02dc94286bd05961a3c16086ff04da078a96ac2cb04da0b02950d2a10df54b4e0bf812ea55b37fc9568d4ca55f1a1c3668130a55b4b2c34d821b1cae39141158635255e0b0416592aca55f4b2c34d81ef0436395c0d2822b04da4abc6e152d1849a48dc0f152cf8f961bea966c18b02dd4b2e963869aa5931f3436f52c78c864b161118227010608fc944527f8d36190c05c80bf24fe088c1139289834e081a93fc69b017a18d405f82c50596030405c82090c6e025c07683891d6637fc6a68eaf2512017403e8e45045a07bc93f52c38f961ce2960c3c500c6060c95fc0b70d7a1a3c39e833aa57b053405b874f8dbe1a4e3e686ba8013053436f86e30d161a4c35d874f016e00241bb52bb8dc61eac3a7529ba5361b0295cc6430c7e18d438bc2dd05811a6e9468e570d3637fc6a6805d01ce4a24115807b0e2e063c0c58eb71b863774736813d256f03ec95ac0b70d7a4ace34786d102611c5e1158635058a0b2c6e18e45027a1c5a958c18b24e51a6e31a82291c8a1a6c16082cb1bfe3534956c717027a370a38bc1ef01ce4a240cb86ed0d261c5c129469ba51a395c34d820b1c3a08346b58e45034a08a4067826d255a370a957c06103c61bec34386a301c64a24955813d000601b2956c04f038e00bc9398ddd02fe03ec6ff8d4d2557018409e81ef025e078c954c6d30f561c02953c6430c8205b2952c12f00da4a8e36692a18f961a8a94fc6e90d8f1f34363469b933a1a6c0e48e1d03d63912946c08325194a761d58388a4470214911529b83c64a6634b8702a52f48ec22d529581ce37fa949c7e125231f4c3d0528f8e0602dc34b86c0a51b08fc101528ba51237fa0e4c1c9003e0742944c1791b8502be05880af250f06940f15285849a4a0e05b871125031f2c35c527f8c6e03ac12687110d0e1ae405b83c3078a1f8a736c63707a20f343f1cea524763aba3cdc0c901960b22350c44902511a6e34d862b1cd91a6e350863515ba2b6431682a71a9a26c42b08ad50a3a180c93f879b0d361f8c32c527f83de154a350c6350c5a0a9c93e86a10bfe158456b46a1854e18b493e863515b618743de86a10f2e15844d98ad70a3a154c0f78d4ca4fb17f49328658a4f7008493cc033038d49de301865924eb1f7435087cf8f9e18f2939c63723ef02040ac42c38bfa47da160c2c3019e0b02938c635048616ac937c0d105891ca633985a10cd11a7e34f8728a4930a8c26492488d3b1a743e352658fba1a84932526d854617e4328526b812a0efa934c5ff0c39499e2fe92568e3f1f4c38f52658f7a1872931c3ed0b65498612e8034a4bf06ac01a525d809e072a32dc6050cb5496e0ca82ce8e4f1f7c393525989fa1d9c3e98782a4af18bc32d5255898e1942912c2670e4318f49128720a4a70d1417e525184ae076413c47698f861da2927c6350c1219a236dc69d0db549363b287718fbe1dc23dac5cb0eea1f0c3da524b8f861c82924c09502dd482e2ee85cf2415491e151865083ff08fc0ff5245898a0c841dc524389fa49063e087c30f0948fe00e8031065548f60d3821903fd143617a850ca47702141ef82f5071948e612792378df61f2c38852358c6a19dc919c2a10ca148c60328615069148be39f922d8f561b4a915c3490ab215742f45229818e033401a52278c7a1e3c912c7c30fa906ae0d481ab0bd1488e1f0838ca4430fa406a521f89820eea90ec3c307f11dee3e5877aa43713041df52198c6a308a90bc7390f961d6a286c08507be0e12283c50d0a0e194290acd3d09163522908c08505de4842909c3d900ca0d6c1768348a4230e9c1eb8384a41f13241528650a41b177c2e8920b854648262648650a40f12bc31983710b0e123c31e8771240b1f7c3e752038482080a900c5ed0c3e14cc8ffc7bf0f1b1f4c3c651fd898219428fdc4ab092147e62f685fd0c5e157c2c891f78c3e19648fac7bd23e71f7c3ee46238bda188a8f8c5ed0c021882212c423084a00d230ec5ed0c39) (ReplayFast.packedGroup 6 0xa329c5c77d0d821ad405b83c7079a0f449af8df2a71335c496b8966a70f01740708179032e04bc9c2d2f50dd54e0e3d5870aa5af49cc08292d71ade4a9e09f8d989b9b15840e64d719ae237146898d95027a259a6b8d2a71ae2050c6e653818c560a7a35bc7610e5a1ada9bfc6a30f961b34099537d81124dee38693798efa1ad29bbc7c10e614a9e08892a68c3f187c9b8c63d0f7e1f4c3e8536d832e4ae695986ea8fbb1f749b48bc9054e190c31f82d88c4317b4310469d8d3a1db290cc29b05ad1f7695c8dab1b9e396c90c8d810fba4dc44b347dd9cb648646c0846f0fba0a5a90cc637180a48640829273031a39ec2668c0f0286119c14d47dd9cb62c042f98de902721f744b352b9a57218d45bb8b01058227c49bb92a70be61f749b689668fbb18dc602921905261f746105377947e371c0f78d128fbb4dd43de87df0fba499c2668469181d4dd62fe861ea6e71f843b9c7d30ee54db631a818b0592090c9b6812d0b354db66cc936d027e343a9b8c1391bd11f063e187c0a6df1b0405b536d9b2a28fc6b746218c42105c25687bf08721d9e3e98766a6d34da490c532f834a4cbc943536985522dda9b2c4090b654d2694382a904a54d0673a83cf1cfd4c9e0409326a67f062c1645327840a080c01780cf24e54ba601c803b1ab6056c6c052d7827a04ec6ba52158fbe1f749334cf79b9215e46eb4717a42a344a057c0af0e2d251e115822d1c4124e61f484f2815f02bc03a89390b220a9c67b8da31bc6348c09e8946a5ab0f441e69348a47307c47014a3f820a4ac249cc0af147e01d2382c14302d91a2e0c5816c82a718d491c40af815e1a2c94686430c824d0c0a9801d25624b7c96a89390e0a4d44027816ea5ab1a2c51fc2430c6a28fa0a9c68b048618d40a98a3f947e48e6164828f058928fe12185d50c6a177c068818f0b5607462ad845a82a74a340a992b125be1a2c1219343015e08b403089390e0a4d4431581d1053e0b2c2b08635135b16ac1e092e6928f18b431a8947058618ac4a249399a4a37946d381ef027a24aa382c243045a018431a81a525ae0f042d5854524724c3a0a9c68b04864d0c057928d0c6a24e406885ab0a8a00a4018863701a20e34017822d00c2054c96f81c726a2269c4d7928306e61c1249cc031005200bc3458243268602bc1168061251a18dc31a82c50596071c9a889a7135e208494283c106e616ac1c685450e0b4c9c72740af8d16090c116928d0c6a05d4051868f05920b1413682cb0e0a49cc017801d038e4d4493f80ae8d171a2c382817524e600c4040863714fe1a6c946863f0d1e15e43fe838d07ae16ca3fecdf302f236da382d33f1b2a05dc6cc468f9bca05e46d3468b8d1e07bc34d928d2686349434592d48d1f1a3c34d822d00c218dc2ee85d5135a26bc410855f0b3248ec941934101ce15e46f946978f961c12347c63515051a1e31f92628b3728fc34d80750b361a1c345c3cf07a64cea343c69b00ea28fc2cd80e700c208c43438d2500f602dc9b186bb0d7a1b04345868f0d2e1c1c3a686ff0f5a1ff496a820d1a0601fc49c52d580c21a6c118807b016e1af434786ff0d761a2c38381a50c6a07dc2bc933b0a9a07a413692e705960b0249cd35100f608c431f804f127234f42bc859d0a8a153469c80650b6603b41ec8363013e0d241c782df06f124e631f929d0b651ff60d2807b00c208c431a8209258e07dc2bc8d3d26764a742a692e925aa07a2343c083047e080c1038209258e086c017819f26a24ac496b80791a25166e07381ef0b36020c11f8203040e4b1c012802f00664ac4343936700f21ff409e8d948d0f18dc1e083c9079e0f541c68ea91d5a03b40c780d48b3707bc07380610c6a4da49b283c107920f3c1e9936b0b361a1c351936d1b6e04f449c859912694db631b923b1ac236cc01c813d00d94dae31b8e4f2476392a9b4c07b0ffa04f46d3536583de039c03082310c6a02dc35c86bd0d0e1a3c35186ff26c6369c09e806d127224d4002859303c94d8e0308231016e1af434786ff0d721a1c3889362947f01d434d86370bba17549a18d1b03de4d946f9923b0abe37bc2a68e1d147d4d96030823100fa0f3c05b86b90d7a1a1c34787110dfe4d946f29367810608fc10182070412067c96b536580c208c49b1c635250e09b416093618596094a9afc637071235841c7803901154d760d2854d03d14d6e05b9359a5e24a1a9abc7bb0dfd4d566d38d7d1a4a4d4e09d812ea6a307ac0f78d1ea68f1bac37dc7bb0d4d166e03082310c6a1ae437d80b7079e0f4c99d81ef261e16542cd8a42a67718dc69e923b1a714c2603081ef267501d603a93511b464d1c0bc8de280eb01d403c807b1b8e38840c59308a6a3039c6f153479b46017c34d934b046202dc35e868f0da24d1c6f1534f84da4bb29a3d347027a348a9a3d347269b017c098534b8c6e0f3c1e993499c7248ec71a52ed80be4bb29a3c0f101f64ac46e3534581a20b226b0c637010a48ec1c48d6107563a729a1c0e701c6346a9a0d28d01ce379297dd2fb0d614cfe0bc817f1b894cf638392fba5f6093a99dc03b00d94ce671c854d1d314cde97e808ca66b1f343585283a506093a999c26d250d4cc631b8dc71bae153491d8dd4a40b172c31e92050f614cbe0fb932d8dfa4cae3e68706a5e34bc437f532980c2)) (q (ReplayFast.packedGroup 6 0x90410383511c72069c11c8e15278702dc0f6803d27831af437d8070a77f35a494e8eb09ad735ac94e8eb2a77b39546ac8e5309164a7472746c38d8602da9ddcdbf091636da9dccdc3079e36da3f1c6370fc54ede31b8e731cf648ec2458e74a76b04ec098538d80ba04f40984cf79ae233dc6ee52e9846a4ba29bfc33526bf17542ef845a86eb08d4009801502a20dd40fd531980ba4c6298ec24b13e14c0e0fd801102954b5609e938ca5674c7475283cb1d5d391e043816e9c1b017401e81f100da1a9c3dd8715049e4a9c1058e469b5f1ae405b4d9f816e4a0c35c87cb0e224a9c723820b1c19356e96f8dc9034a4a3a358c637079a0f4498145958b2a08ec11e8e2c8b2b391411c8e7e86f71a8c9da427584ea09bc90240758b2a01d43588175019e030c02e8d951b4636fc03c92d51ab60dec6d382070066069c6cf81ed2566370c11d8daf01a203242a2854d1b664c461b28348a56701d43588d950b2a36fc06180d1019e0dec6d382071b46069c6cf81ed1ab64b5403c817500ba18d42d58545256608b4947d28f03c90dee03a85951b7e356c6d192d50d62365403c817501a2033c02e863504660dec6e185ab0a8a07bc6d7c1e50e061df4360931086f701d46d182330b2a36fc6ad86b11b2a01e40ba805d1b5e36dc24585791b32038405b86bb0f9a1b7c3a6837b029b004c0a64daf8d62365403c817501a2030c02e863724760e346d982df05de15346d7834f067a1cf43dd86bd262302dc959c0e11b31165603a8da303de01d40c78dab1b320b3403a8da325aa063c6d5823900ba4acc0f292d50d62365403c8d9901c205d402e86430c7e0b645e4937f1b8616549af52d5819e030c0cf81a5040e369a959c075031e36ac6d18d9901c208e491b407580ea4acc96a9310a75748dc0f3531180ea4c446f4535f84760174071935ea6ff08b406880cf0c6a16ac2a281e5246f48dc129531180ea4eac6fd937f256607bc11686b11b8a01e40ba80d1019e030c02e863501c64edc6ff85ab0a8a094c38a87bb0dfe07949879310a76f0f549b393631bc94dfe03a86b126fe37129d5c18f1bd14dfe95981ef00ea4eac165937f1bd14ed61a4834b00e14ece3e987b30b954dfe95980750c6a0b04136822d00ba03ec0ba937f0e061df436a8134a7574acc03a92d58d624b546e25379a6f21c0a96ac273047203ec0ba805d026a1b4c3d5870103de4dfa959c0751bc539be31b863527660aa460441d18c6e2f0203ad2b3031e39bc96a80d1019e18d403a85ab0baa177c0e852d5827a038402e92d50dd61eec35386d1275607bc03653ab827a05d402e800302614b5609e80e102ea065a95cc05d03da00f403652b3a57205d4959930aa5734b54959ce6f25724aca9c5c6fb0e294ae6358813d01c205d402e82731b9e03ec9b64e6f85964e2c73792b2a55f4abc3514e6f8d6218d413682c104e6373c07d813d01c205d402e8e6f25720662737c6430c821ac40b7863504da0b041398dcf01f6064409e817501a202f402e84f502621b343e586a327560d2c2288e73069e0d447378e790766104a9d5c13d01c201740f78072a56704f4358817500ba371c03c80fb02964acc370530b827a0384985539b8a8a16aa9c5d2d5027a03840ba930b83de08b495252d58d6204f40ba805d1b8e01e407d93aaa52f18dc2ea85df00f601f494b8e4e8d634b540c686b11c814b56358818b02ea034406780c300ba18dc9cd8e2d1bc64b549858e21264e081c1048033034e0e347018e3900fa0b3411781f125094c2e35892d5031638b49cd81471ae205d406880cf00ba18d403d8235016e1af43dd873d271638e42bc8e450b561514985855b1c694ebe01c803b1aae056c6bd538b8d624b5406880c300ba18dc91d838d1c6a0b7c177833b069e38c296ac63725a94ba611e8e56a54f0b341294d7589f20fea6a9c09d04491ac60c593af268607bc358818d02ea0344061805d25d208e495292a7027a35d46fd815b1aa601dc9bf938b0e054dfe06780c3250e078c988d3111bc94a9602e93010efa1c0c0f18011000a4a92980c05d0d561b549804e6d87aa39b2978d2f103cd4ba6358818b02ea01749748de901c204f49bf806ca76718dc5b753b180ba04f409946b1a76207bc35853b183164ebe02e86430c7e36646d580e104720b640f782cd114a36640c58dab059a06346df8d5b02ea4d7e05b86b90f961c441294d5b8c6e0f341e88db7247636ca358c18b00ba09cc9748de901c204f403686a30d4a1f2c3e686b90d9a1ac4116818b1bd204f40ba805d1ab6360407981309ab7062c6f480e1031a39ec0ba80d1018601740ad8d5b00ee02dc1e683c707a24d7c73a53ad81f605fc03d82732757052c9c693a9a5ea1b82349c017016e1a4c344470d8efa1c32944c08325114e860f793a0a74f07240e693a5834e088a9d1c72d0e854e866f1813d1b454c8e99180b6a73f013c10d81a7038d4e7635d80b68e9f02dc3a7814aa73703846f152a782764a9a9a3d347032d4e1e09e9386a733017406c808900de4e3e37d86b2a71b03ec097538980f607d26b8cd710fba17842ea938d1ae21f744f89389271e17842ea828d02a6090c9cbc1ef00e94dd62f69374a72b49cc0828172a7274ac4146539180a6013c0b9538f8bc217540a28a3f050d4e266b887dd0bc217549c4938d8316) (q (ReplayFast.packedGroup 6 0x67c0f242af8c6e18d403a83e909e6017415782e706860cec2a283510b560904246c5091ca50abe2d793c4842b03ec13992ec829318dc0a482af042a48ec750848d0d824b8c75b8e41046e0f4c03c805d034a153467fc1ef251d1b0606c80e5277d12360a482af1d6e18dc10a923b1d420f4c03c8e551c8208ec2a680e3091a39ec0c08e410d8218dc91d8ea103de4c62360c63724763a841a783511d224844758421581c605241578eb71d5a0f3c10a8e7b091a39542bc8e4103de27c2246c07900ea017431a8083047e390410382c90476067c0d3826d1c3607b40f187030efa1b0497180b6890b15e4981421582920abc75b83cf00f2060402e823d016e1aec3e687071c82085472a8579034a07ea10ac2af1c82052475b83cf00f2060402e8485091a07bc10a454b816e1af43dd873d2619151e2a68342842b020c11e80b70d7a1eec37f8cff0c5a4a0c1048205033e069c94781e31c36152c2a3826f042a4812157c637055e48ec9af4e7f8d3639fa90bc54d09011d3e02e8e451d4a3a540f7803f069e01c2395c38f07ed0dee01c808c855f122c0a48e6d030601e4757872b1c9e0abc73a80e31c290abe245837b045205247578e6d030601e402e82ae8e570dec114814909163abc736818300f2017411f8e75055f195407180b70d7e1eac39582ae890302dc360877d0f5a167a1bdc14909163abc1bd8e4f046e39b40c1807900ba120407180b689030524245837b1c9e060c03a805d0c6a1af43dd86d10e9e1afc3d5872b1d5e08dc0c18655055f0abc1668df286f705242458eaf1cda060c03c80e309020dea70ace3903de4d8a6b4c63f0b651d3e73a82c904da4eec96a8df286f7017404182071c720094019819f034e08ec70a80b703da00f435c928f0f9615141bd93388903031c0a4848b1d5e39b40c1807900ea017431a82071c72067c0d3823b1c2a02dc0f686bd0f761bfc0f1826d05924eec1398e74829301e403a805d0c6e12040a4808524760f8c1c493c9071a3a841c78e5505be0bbc748803f069e1d3c758929d1ad2036467e82291c8208340d281ef03ea01c46cfc6fb0e1133f604283e30c6e367a3a7c07900ba03941e282750452090c7208e7b03de06049e04275878a039431a85ab0a8a0fdc90b92c0829316bc2408ead090a123467f807900ba18b475880e50786052411482430482390473d8e5503de06940c080b70d761af43e687bb0e0e1bfc94181fb250e083c2bd82748293120475881490e9e395467e92e382ee37ea706c1ef1c1933f631a85ab0a8a12047568075264239ec1648cfd25c648de1e1805d05ce48da990c6350b5615141e180e500f2017411a80b70d761af43e687bb0dbe1c1c39e837525824b8e2ad8ea0a583017491bc35106791d3e03a86430106080c1038025034e0354244c093044d05262408ead1d62031c06083e71d420b9c1a884891cf6052472a92e30e9d383691b92868e9f0d442408ead01ca01e402e822b07861d3a67ec26d00ba1cfc3d586d31bf64b549dd414980ea18d4164826d1d62039403c805d040e39040cf81a71c3607b401e80710d461f2c342801702924d6a244c48107ce3a841a880c1018e0f0c072807900ba06042448e55046a1d3e05b86b90d761f2c3e6875b0e0e0fdc1c7837107220e540fc8e911ad20824990448980ba081c72081a704724f0c70d44818b5e1d3c121822901a60314245863709024edc73a8e79071a0b7c96044818e9e08a406980c509021224245818300f2017431b8e0d19fa48ec1c4838d071e0b7c17793bd1c7a3a7474681ef01c60f4401f834f27834f0405b53bd830601e402e80e5078e4b0405b8e830d720d4c70cc7cb0eb60fda67ec05d0c5a33f47548e3901ca0f1c0d281ef016e4a3c35c86bb0d7a1f2c3e687bb0e221c1c37f824f03f6078c2c4851d04e938363a782410916060c9de474f8b5e1d3a6f7c6371bdd1d3e3a780750c8218dc31a863f1c1a38642d593c7010a48ec1c4838d0066009c01082ef01aa0efc04b85130ac215a40e593cf27964f4e1a8834f1d194f2e31a8bdf099a2f529e3c74f1c1a122c0c18e75277603ec955c0750c6a0b24136822b1c7206949558df29c3317542ef8e1387ce116a706c48b030601e431b8e0d1c2602149e4838d1ca64dac16f89472581384e73a8ea91c9e03941e38e3903de4d9a706c079018e0f041f18e751d52393c07282071c72069c70a81ed26cd1d3e2d7874e9bdf02146cfc38d004e38623a7c2a700ea190431b8635278e07cc11a874f010a48ec1f18389071a16ac019802700420b7c17780d5077e035c04b85610396367c7098db31bde04f4706474fa78e08d4245818300f201749dd8ea901f603941e3874e9c3318dc04293cb0711367e0c1807900ba0f449608e191c7a37dc0f68d9ea7a301741a88340a78f122c0c18079278e4f249ded3bd26d54f1e7548e4f078e020c10393c5033e069c9e353cfa76e384c9e6c20b015d4d6e758807907864f3472a823326b54f3675883c300f24d9a94dd29b016d4f2e20580d4a793020c1208207006618dc1f1838ca78f017431a8e991d5238e470a83e701ca0f1c11c81ed0b56151494753bd8b5e0f4424580790c8218dc9e2808507c60e241c6803305be0bbc1df8087045e4b049de8241040d4b0603c80e506a24b029e2c05d1be6393c75480e10106) (ReplayFast.packedGroup 6 0x33326f1d2f1016d33f611992868e9b051c3218641256633f474e4739816e1aec3e686df0292053a343c73b07fb1f343a64389810a0e220a6c0b70d7a1eec39e86bb0f9a1b7c0a4814c867f017405b86b90f961a8c0388005251d05360a6833a855f06040a48079029905269a18739067e18dc0a4863500ea0ff427982af0d0e142403c86371c7a3a746dd81ef247605fc75483cf26c64d9c72942af8e720cfc1fe82af1cfe1a1c3a18e3d045a1c6a3a1c5af1cfd1ce61f6863f0b660cfc1fe86350e7208a42d5855b045a38d239cc3fd067e1a1c38dc07500ba18d412182c5059216ac165826d0a8a156c71a81ef27551a1e19f8149055e1144739448d816e1ae435e87cb0f761a8c39e806f000e0cea19fc48d066a0ff4157814900f201742ee85d5067e39fc2af83d30e7208c439e87bb0d7a02dc0bb8de30a9a07bc4f7433f891a18dc0a4863500ea0ff427982af1bee1d0c1e5833f069e35ac3438085071a090c1778def1d190cfe1fe848d1bee1d0c1e582af028e190c320833f048639e467e8e74867f37dc03a805d0c6a16ac2a285af1cf238f46f982c503de0cfc165871a9bef16bc1168e3c8e8712340a486370c6a01d41fe84f3055e01743438243058a16ac16585450b5e37cc71e834303de1c6e3a182530e5a1c6a6f9c2df05ce358475446878a1239e2246c637029218d403a83fd09e613d41578687090b0d441e2805d091a090c242833b05be0b9c6b08e74891b0f1431a85ab0a8a123239cc3d3066a18dc31a807509e6017439c82df05ce358499c8d6b0681358631b874f810a0e3239cc3d30c6e18d403a84f300ba0d0c2a69210891b0d04242c7390f961d6c1fd43fd829218fc1ed83e90b650dd62c98be8855f4d0c1ba82af010a18dc0a483e1071a0bbc91d8e830c6a01d427984f507120e3c0a386430c8238d41fe8e471ac10ff60f7803f00ba0d4c03886a70f761d7c1fe42af890a05241ba82af078a021431b83e1071a0bbc16f863500ea13cc1c4840900f2017471e8e8d034a07bc01f834f00e21a8c3e58685002e03ec6dd44858c6e052431a807506ea0f8427984f5010a0e3417782df07120e3c91d82af046a060403c805d016e1ae435e87cb0f761abc3ad873d090a3a0c01f848d1ac20834046448d86a60fd2242c05d091a0cec1a785091d190dd60a48375090a37cc1ba8373054e190c2f085d50c7e0a349b482d91791121619a83cb078a3a449594375855e08d40c0814900f2017405b86bb0f9a1b7c38383750e9e12146f9c4511d311d3e1ba82af046a052498c874f042a36da67fc4511d491d3e31b81490c6a01d43a784f309ea0abc11a80790302017405b86bb0f9a1c1c35c87cb0eb64c640d281fb06e208546e1921d0b5e36ea3d0c05d0a8a33fa10ac18100f208523a7c3e507d23a921bac2af046a01e40c0805d016e1af43dd873d0d761f3438386df029201d431b863506ea12143d084f31ad61d3c19d4d6b86a21424754474f8dbe1d3a3d0c2af046a01e40c0805d016e1aec3e686df0e0e0dd4242859102920f6c3438ea88e9f01e43a74485846a060403c84848e9f004c0a54375855e08d403c818100ba02dc35e87bb0dfe1aec3e687070292132c316863506ea38e40d281ef03f607d498785890a3a15f42a787a10fa61f8432b89f486eb0abc11a80790302017405b86bd0f761cf435d87cd0e0e1b7c35c87cb0e2207cc153814906ea12343a782450b5e38f40f792a71bed1d3e03a805d0c6e18d43a784f3068615142d585091d651d3e1ed83e91d65123602e8e40855f06040a480790c6e0abc1b7808524760f841c4838d071e00cc177848d1be64f2410282090e9e1f8c71a8e83079207bc01f8d61266e4b8a3a7c63724760f4c1e28e951ad61d3c01f938f011937ce1b781470c8619049b583c51ca633f694e816e891b18dc1f08085071a0bbc16f923b054e017424693c90b2a02dc35c86bd0f961eec351873d0e9e33f49818e3499fb017419d8343069e1534718448d8c6e18d403a83e109e613d4042838d05de0b7c1c4838f06de01749b58e49091a0d3c39c873d0f961eec3ad86bd07ea02dc729822919fa4ba2157c18102920abc7578e03079e4ee49a58273261637ca246c07500ba18dc31a84f306760d442464e4186a20cea701ceaf029239047018149030201e4986931988a238d2986c23d00ba02dc228930381061af43dd86ff0d721f2c388823d00ba07bc9718209040a067c0f182731b654b8e11e824ea5ab07bc1274e03847a01e40c0805d016e1af43dd86ff0e7a0cd47018e39267207bc0f280150685380e03c805d016e1af43dd873d00ea18dc31a82e70a8e380c06984f306760d44908c5091c79380e04186bb0f9a1a2435c87cb0d4601e402e8207003e00bc0cf81a71c0600f40f8801700da01c407a8137069e35ec3508e308a8f0b9c02e80b70d7a1eec39e85469c8308f403c81811c813abe0a482af054e17842ea8eaf1c8a48441b9828d1b864da407d8273270e37fa908ce45054e16540c08079042a370a157c22f055e11447564eb184e64a92756cead1d320f0c2d78e9c9d5b0f2c1e28e918b5e3aa2157c3e9030201e402e8635016e1af43dd873d0dfe0abc7488e4b0d8209049cd4e9187d2060403c8e1b1c83388410a8da69c3718d4120855b0b551b0602e8e351c96020c120820703de)))) (q (q (ReplayFast.packedGroup 6 0x1af43dd86ff1b2a09cc0a681e282930b340cb40c7924e040c2ca81490c6e020403a8159020a03c40179343066a4acc31a80c726fe13cc232850908d24b5c4ac83511ad63acc71e807d0a8d031e0698207018d052619a92b3016a37746eb8dc7029207460bd8dc4829301f407185468207249c66782750206020403a93430c6e0564082826f048203c4117805d029238846d18d7b1c7201ec09d81310da61eac35f81d1016d0526667863700ea052413a810301024d0c0ac8105045e07bc228857a83a317842ea828d016a35c4321863f06e607420a4cccf04ea040c04080750c6e05640118031029238d42ad93108293333c13a8103010201d49a1863702b2008c082826f048200c411781ef029215ec98884871b6e282c6c3457b9b66282c6c24487834a01ec02e85450f424c3c1e687031b7e363c3be827302764c02137c22f0c6a16ac2ad8e35124e36cc5be8d84829335f45058da6820708bc05a8dd71baa371c22880b51baa386c6e481a51ae215dc2bd807d03de038c679805d0c6e18b431a81491bb61ac494780b702061af43dd86ff250e181c1378c09090e11fc90246bb81da05ca13acccf04ea249c9a18637010201d40ac8105045e1f8c12086bb18d338e46db8d8716fb07bc505c27302764a92493c18502f6366235dc2e7079601f41178637010201d40ac810501e2017405b86b90d761af43e587cd0f761a8c34486d10dfe1ecc4938da3276a35ea493c637010201d40ac810501e201740d28017007635bc0f78273250d1ece31b808100ea05640828d7d1b4e1ecc71047e38c6e020403a81590062007431a85ab0ad215842d7937f09e61174234832f25ae4f4c4ac4275999e02d46eb80b500ea190c31b85e10baa18d431f8dc704ea13cc28484651b2a0a346ec82d91b8a09cc1a882cd16f909d605a8dc703de09d41208dc9034a0f2c03e822f01c635c402e86370c6a052405b86b90d7a1f2c3dd87110eb61bfc2d7825303c63764154835107ee0dc4604427585ce02d46b886370c6a16ac2b485af1bb20d4413a837114151ece09d93088f2f18dc040807502b2041407880b51ae2017403e83cf0af238846be8da7027609cc09786d30f561afc05b80e11bc915460a48637010201d40ac810501e2017472b8eb70aa201ec73686d30f561afc05b80e11bfd1d3605a8cf68e7b369c9c38de4818f0f0405a8d7100ba031c03d80b70d7a1eec36885510af238e46db873d1b0d154602e8dc31b261cf472240c78782034c063805d0aa238846d3807d04e602dc97993548e7b09cc9a94739816a37746e3854d066a17542ee855f047a03941e0805d0c6a05246ed8655124e02dc35e87bb0e7a4f4236fd2c30d45053e040814e8aa302d403a86371bae393c0a7d30702b105260c281891b7d040605b8e190d7102d69a18149029e02d4080869b269607bc2a840b5829e052432186370c6a18fc36f80b5180a30242cc82d91bfe0b345e040b5829e1b7c05a8637268239fc91d83d30e991b7e2d780b5029218dc2f085d51cf238f46dd8273051a2dba360c6430c6e18fc73f8e4505b237fc0f782cd13f907d61e093c91c363ab20a7c149029e07d49cb85518c6e27a229ac05d03de39020fac14f016a01d431a8243059207d411585af04da01e46dd82c381f605fc97642af84860b2413682c50596083e02e8e0c83eb053c12180b50b5e01d431a82c904da0b14165805d1ca6020c94682071c7a08240cf81ef045a4b420e8ce6f05b207420a7cdf300f2017408085950e7105360cf820504124a0a081c05d016e1af43dd86ff0d721f2c38881ef269104062d780b5029218dc0818e3c816b052431b85e10baa04041e080b5078a0f241e187e30e36053c91d8e75029a38e20a7c3c5029218dc0818e34829b0a346db827316dd040e0f789e882030fb431f85b3029a0404081871b128e08b470d8e34820701d431a8243059209b403c805d07d20f9c71a8ea103de08b40c19367016e4d6472541019be6052403c805d020238b4116814e820305342c8814900f2017431b862d0c6a08bc05b86b90d761f2c3e686a30dbe1c1c1578c0518123a0c0a883530022040c08081f5041e082c1618c030a3a180c2a887970f321f7c3e9878b0f6614d42e58c0119ea150467c42c38ab61e8471a42af80f201740a6822f016e1af43dd86ff055e0b0c7258e7b00ca156c1a5835306920bb472442c38c6a090470d85ab0a8a1b02157c14900f2017406380d307d20f9c6f78e351ce608e40f780b70d721af43e587bb0e221bfc9418253041239bc101826d250e392a0a6c3ed0c7e16cc6fb8351029218dc31686350b22053415382430b5615a42b0856718de31a463685ef058505366fb80750c6e18d40a681811bde13cc27a8484829b0d440a682ae9d07052403c805d02a2000c03893a100dd053603c805d04560532157c2af045e08b471642af9bee0d4403c805d0c6a02dc73d93c904824e6c1574e7b80f2017405b86bb0f9a1b7c35c87cb0d46052471081ef00e2000c0a84df787da18fc6fb85b29c8f1654118869a9c83034c06382070406067c10492d09c6302dc1fe86ba9c07132c22d4df78bbe175419a83e908b537ce0c0817f1b55053e05b86bb0f9a1b7c0a74def8302060c73d4ccf87ce0fa49af42af8d7a1eec39e86bb0f9a1b7c91b92c1055e39d2666cccf0b26) (ReplayFast.packedGroup 6 0x5a34ac695002d1a4634880168d1b1a3400b46898d12005a342c685002d1a9e070805d0d4d1e8611f82068f2f018467e475381f6017c969415982ee0562394c6350e5107fe04181fe8e9b020c91e4385810a0e1204fc07f013d0e1e0428386871702141c542078106081a100c0830401080e0418202840b020c102466f8c6a19ba336c6350cd919a631a86688ccf18d4333466b8c6a19aa250c6370941128e31b84a2894b18dc252449f8c6e127a1a4c0650691150e2fb8542889717e422544a78c6e129a3a1c07526751cf603a8d4c8e7301d46a4471b80ea3512383c0751a711c0e03a8d348dff01d469146e380ea347a36ec0751a351b4e03a8d0e8da301d468546cd80ea340a360c6750ca11afe0738177027e4c2435187cb0dba0562353d34700d9056603c81588d371a9c3dd871504a51a3e071930885b70a84110416b8b5a19420b4c16b0c9e05a20cfc68f033e463488391ad1ed6435416d813d22750b6e34d9067009a05fc07181a500f207bc116806122761ae495c806d00e60b6c8b6803f069603b404a91d723be0d448ed82ed0a820cb235cc0fb02fe1a8c3e586cd27190b6e07182db01c601b401f91d700e601fc104809f071e0ecc8ef80b706a2478422891da8d3703ec0bf80e300c24abc98440b7816e0f1c27c86b90f9607e63ad83f8833f1a3c34d917721ee42e403d818101f6052c03d822f0dc61eac38581fb03f2067c0d1820925b6456234dc2390d3609cc8478eff218201e40f780e3034a07ec38387cd0e264a9c850469b8d7e3c448478185261643ca347c68f0d821a6c8bb8f491fd208bc03d80e3007208349be81f88d3709cc34d908e8d831a3c360868f00f2060435f91771e9242e47f4822f00ba03ec10681f925d61c2235fc23900c2060403c86bf034a07ec38487bb0da21bfc94381ef1dfe03ec09a46bf8302430435f8f568d1f463488391ad1ed63ff411680790d1d1b0687b8f111f8e43e4030823903de01dc106932e8d7f4c2c89446bd89e6109c25246b1a7061b8a34dc079047209cc77f90c11f6e1a3e0f780e3034a083416dd33d03f50b5616d864905a918b68c082732195166639687528b2b1f2c36e457b80ee037410980430111154602f936c8a8f1b9c0cb453581e604e4097448780ea34b2242c1bd24010e3602f80611b4509d60419202820709d40814373848216aa157c3db0b6509d632185e10baa18fc16c828d00ea348c68d8d0f059a09cc5b340b781d60f1c05b426f80ea34f20e8c6bf016d056607a814a829b01d4689413180c24eb2081c0751a61031e991808c816b349403ac0c700ea18dc31a8131010a02d40ac8031071a034c1f082c505920b2c136814c816b04c40428103014602c406380b500ea18dc31a8dc703a2372411f82c50592081c165826d006614d41c641d1816a371c0f78637026248ec0638d710bba17540e8869b0abe38720e8c103014602c406380750c6a0aba098c0c700ea18dc098808102b200bc9828131018e074434d8103016a35c434785790ff9074606380750206028c05882a70c6e18d42c88243058a0b24165826d0d1e05341f4874309e61c6c27a8485041e38f20a6c637010201d40ac80f1020605349c381871bf505366cc817d1b7d04c608180a30162031c05a807500ba18d46e381ef0262020c946823f040e082416282c9033e4a52098c0b50206028c05880c700ea18d43a682af1b91040e9a18131010a01d431b810302b200c41c680d307820f8c723814c820704c431b923b018e02d402e85dd0baa371c6ea81ef045a040c34d855f07a615346ad884126cd04c69a180750c6e04c411481d1010205640178207128d074605a822d1b8d04c606380750c6e04c40408159005e4c140e880c7016a35c431a826f0d364d2c2cc81ef13e909be0e883c10c6e04c4040807502b203c4063863504860b1416482cb04da1cf438d83cb255636da0e8c131018e053411f81d100f601f472741d1816a35c40638131029a08fc121869b00ba02dc35c87cb0d461ecc2bc8e14829b18dc040807502b203c401780c700ba18d416282c9040e0b2c13692d70e7a01ec05b86b90d7a1f2c3dd86e70da2065c0978d988263031c15380b51bae371c09883cf07861d0c6ec413183de02d46eb807d018e01d402e8635016e4d9c35e874d1b921eec12186ff26660b22063c0c71c5a031c6d5813102f237a2098c0c7016a36ac6e78637010201d40ac81051b0204ec9a193090d461f2c36680f100ba04c2063c927045e18dc063923b010a02d403a814d1baa38d4071815903de04142bd414d818e18dc91d808500ea17542ef814d02b200c41c683e108b50536117810306de02d402e8ddd1b8e4cc41e980e303de05346b082ef1ba60d3c19f92e1001a07920a6c0b507ae0f8439c8dd8820718dc91d80b500ea01741f193c91ac200c417792731ba637546e392df007e0d3c07181ef00e21a8c3e586b9016e0f142d78dd8818f249c0818595029a18dc040807502b204149a18c6902061654063814d016a35c40e8826f079e0dcc360426fa64e082403e8637010201d40ac81052686017405b86b90f961abc351826f275e368c6bd80890276355c036821b247109be03e805d016e1ae43e5871104124b520e8c79719fe15420a6c0b51bba1d346eb8dc700fa0f3c0e881ef01c6020c05a805d016e)) (q (ReplayFast.packedGroup 6 0xa8c35181c9259e078c136856b052d1c2e68781a500c209bc0cf8935017e030406b89f103de34ec7888f851e4e05dc6f18ee71dfe03ec38581371bb1378e0bb80f51b8a1c2e115807b0e1607dc12581970dce1e241e283c9078e3df47c48f870ab6376e33285aa8e171c2438592f504da04bc77f4dd3807e1ae40364d359a6a1a8a6dac26d052d36ae019832c9b471e2436186a32746368a681c6a31b561aaa49acd0f034a0184115807b00fe067c49a81371a0607bc7888f851b7605dc0758d3d0f124dbc373870d03ee367e12581969a0724d46878d5b1a063c446ca8143203d34e635486ed0331340e49a8d5b026e343c3588d03009a013c6c94d038286039c09b81a51b26340c104809f099234e41dc49359a1e0694030822b00f609bc03f819f126a07ac0f78f391a763c447c2804f1b7605dc0758d3d0f124dbc373870d03ee0824125809f071e066c08084f509f20d2c7c3862b08f6491420f84531b3d24d66ad8db51e22423c09e89349b2b0694115813f1b2936d66ad826f033e1ac46e98935027a36d46ecc62b053e05940b382d30ca1374e49a8dc3827e04f480b4da380e2001c19d4d5b9b4643ca692d3852699343e68790f68f2f039c6b846b1833e343c6dd86b101ce05dc030822b00f63bfc07d8797026e4ad46ad8d3b04de05940b3865105a60b0432f86611b851e5e0cf8d0f1b761ac40bb8eff01f634ec137816502ce19443cb8d249a7b0f041e383c507923e1c7be8f89031e019469e46b182ee06941158ee701ea1ac26e7d34d275205426dfc1770e124bd49a68efe8e171c2c99586ed273a065c1e383c91b7d33e608c8cf90d89356e1368d5b1dfd36ae38c93611b55363e6c782be9b8b04e477f4dc39f0e0f547c44dbf9f0e3e241658665058136ee6878da303de3c9a6dbc025038d36ce2d886509b5f082404f4da39a1e069479380e31b463f641068d029b57069496781e31b4f09b415f4da3a262067c6878f271b4636ac8168137214203ec0bf8da70f2f09b45be87969b5704ec8504da39e4e343c0cf8da3226242846ad826d0286369e03a8df102ca059c69286508d63052c35881fa9b473c9c68781a5045636548164d9f8356073a6ccc0e30d1e01b401f906c9a47038c115820b1a45364e0d2822b1b26082c81c8d958d1e1a5e351869703f5364e07181a50456348c0fb90390e121bec3474d8f8486199a6c3c6110ccd36160bf80fb2699360602080889afb0bb41af832e9af748b49a64d758cca090c1634d71834a340e1158d029adf489c29c4d6b9b6e36d43284d5b8f2e4aa43a94d3d84860352687d1211e9234f47a480e71a1d18a616986289aaf15041974d0fa302343c82390b901f6050c315829b053e09b416593869a1f460407a862b217234d48c081770dce065c16582971a1e1b3c96481589a9b1dc42474d49a5ea1eda6a2c2cb057d34f609e90b89a7315040e44d35a5b21eda698c0ed0766027a696c2ed065d349616982990ce20b02691c1a3007a07dc6cf806c9a3f02249bd81f69a371acc689d2f52699343e13690b902761d4a685d2a300d9340e99e81f699ff1ccc16742f385e60bc42f446298c520a5a67ec6750c2213743334cf9a5b24d3267bc6f70e1133d63dc878709f91f8e06e804304261f8a679c7590f71333e20b8307086d31a699a808896fb1c049168134941704f43a949278c320a32141c2830bb60a2a420d31506791ff607d8134816f03ac05b400980fa00223f1c07725fd031e03b80c68fbf018494747db80c2378a3ecc0db26491f5e032922a841f08b410747d580c64b823e9c17925951f461e38d748f9b132c94b47cb845e4a9a10ac23904291f0e031935c8f7701dc9cc453582f214d23dbc17927191ebe0bc930a86f701dc1bd471780ea1c5a3d6c053038d1eae317927c8cb718bc32d407180ba01c2036c05d00d901be02e806e80e7017403945838c62160a2c0c6310b0115fe318857e8afb18c42be44938c66124a247c633091d14de2f785368a7317bc29c414b80f2052a0f1c06103c5023603b808c83ef01ec0fb415180f2054219ec0630679022603b808886f301f41bc433b80c60cea1a1c06306850d06031834083d301840f441e580c207920f3c06103cd04d602f81348267017c099412f80be04ba1bbc07d06ed022e03b808a811f01dc04742698be609a2133c5f304cd09ae2f9826a887717c421d443f8be210fa21ec5f1087910e62f8843884cb17cc13241fb80f607ea32bc62f0cad12563198494892318cc24847a78c6647ea21bc5f1086d196631786588cbb18bc32e453b8bde14ea298c5ef0a6114ce2f785328e8b1f0c3a246d98f861b623c7c7c30f1d1e963e987b68eab1f4c3aa470f8fa61c3a346c7bb0d191bde3dd86f68d931eec36447898f9636ba342c7cb0d091d2e3e587a68e6b1f2c3a547338e6a1cca392c7350e491e1e3c487868ef31e243bc476d8f121db23acc7890eb11d263c487488f3f1ebc3d2479d8f5e1e723abc7af0ead1d1e3d787468f231ebc3c846998fbe1a623bfc7df0f3d1cb6396877e8ec31cb43b0477d8efa1eb237cc77d0df110763d5841c8ddb1eac37646898f9a1a2239bc7cd0e6d1bd63e686f48c7b1f6c31e47b98fb218f23dbc7d10c791ece3eb863c8f631f5431e45cb8f72172a3b1c7b70b951a663d885ca883b1d8c20e40178d32) (q (ReplayFast.packedGroup 6 0x2222970c60125c14ace39292b2a5c309ec34fc61d0d3e1f2296dc4cd09214b5e042808125ab109c25252d380fe0204261816ea5a30a8416e52cba20e10da960c5ed0c3a1efc95ac78d0f4a16fc29952b38f921872509c051013d28265128a130612282293bc62f0b12164c93b52af8c8a18fc0d7c1ad035e17a2955c07b04564dba954c2a522154a9e03081a10d090d7e176835ea5430f3c173929d8a9a0d0a94dc3870e9e4a5e25d8ea4a52b01f41e68788a51f03740738ebe873b0e441ce8ffca50f180c32c5215a42a1ef222cd1ff0c390be6214845905f217a247dd28711be0c2c47d5287861a0c1c473527d872a0e447ce523d8bda4dc48f84e2d9c5a0cea36fc3e70ccd0d061e283510dbe0d0291cc22d0462413291bc039072a022a915c0530251488699a808aa4231e1c3dc520581ca0f0c3705203a32e038c1e786e0a3f7020c11f80d4a3df03cc07d8f90a3d7042c8fb51e98d121a92634cc690d491b8602f92b4829705fc68986e10295478610992fb011944ee1ef913aa3bf406c2289014a3b705e48ebd2f7026546b60c5823f057d3ace2588eb309f9469622e8465065546369258730a2ef132404e8172a2db145c29951658cfa19428acc4bf0ca144862fa9120a2770bd41a451318f1e1e8a894c09d044d0cce13485c70a710ca619480210665448633c8650a21703b404f510980a20ebc177832aa20f1db43dc50ff899a12ac27f50f98f7e4dd273fc5851cfd43de3b3878d0a62171421b50f38842112a86ac3210895432e30c845aa183095c154827aa1731ecc3cf8580a1430c842a1509389ae1282847c67f0ca1422673d8774a0cf1864143505582ba194281cc78309f9407e2668492a0031db43e3861c9fff1dd43b484389feb08fc1624fe18f7e187275bc6810ca13ace3c187850ece1f0421c85bb0c393abe093844a9d5b148428f80349d5310e408881729d4b109c2504ea18812144a73ac4ad1ce93a762d485a701aa10442894e998b52035274ad377059d3a4631e85b70c393a36273866a9d07069c1004e7f80fa01ec73c4e7b8f82187273cc5190b0139d620b84949ce708fc99f466f8c2219ba3a0c0610e824c5c94c931b001a0792737c07d079e1e22736c01d038d395e32783b89ca712ec25247638aa61e743b14e4d87121d3c177921a830739340bf81829c9b39348448187221139360c281810312424a0c1c18303024362725d3350e750cf619e86df8dbe01c2724d2d90d5d39162fb81cc9c8303741cb8045011938f606e8397008a031a71cc4c302e538d601f834f067a38b636f806e9c43401c2a690009c3b387479380d91fb1387607080db1d99386e2728e19884e127a05bc089016e066270ac2cd02f61a9a706c18504e604ba6ffc54106d60cb26fdc427096e135c24f46d581ba4c4c36a4df780f2018411c8181253537ce01e80709be300e40454def9bde0f1c1e891e89bdf47bc1e291ea9bd3184c333467b8cf619426f2c2f905ee17a26f1c4c1077118b631691b29bb30bcc1954dd387b20d226e2c1291b87131c0b74dbf8b4e199a6ddc417091d36669ab81e29b2b068495c92a103c50d7e1af83489b2717dc0e44d7d80720d4c1ce806f1ae34e3c0454d6b89561ec26adc0d3082534f633b86689a4713143284d1f8c5611ea35ac18f0d6933de0d181f719ee0702687c2e10675340e15282248f2f066404580b7a66a1ba2047c08f016e469235fc2f3065d1ae625a863c8d6b090c91042d38d921aca0f3c6c70231067e95481e6816f343c0d2822d016e083404782d31ec102de04790ff011e3fd46dd8d0f011e067c7b080b7027a432a05bd0cb0d6a01340f78d2301ce459405b80bf017a03b48e686b900da01cc01f8351237a47142a084491af91ae6073822d1a0502de0f786b5009a039c05b87970412027c1d986b91ae246f205bc1ef02ee039c03d822d00c247343cb8209013e0e3c35c80b700e6473c1a8845123891ad635f905c85a700e406c8d1e811f0b4c0cf8d0f045a356c073808f21f23f1c0d2820d03ee1c2437d908f1e2207bc01c813d00d9023e04786b51fda34f409e90c09a7b00e40f7817701ce01b43518595218203ec0a546b5845a069435a80391ad51ad60f780e71f6e03ec09e8d231fc21ad401f8fff0a82072410487968d6b04f469a806c811f3d5c6ca8eff1b2600dc09b81a502ee01e4073822d00c204e47668ee7041a01140fb8f7526561c34224939d0d6a04a4047802900620e3c195836701de34f47c24d959dfe069411680fb1d9a08346df81f69b2706941168ecd1ad7039c1068d1e9ab743cc6dd91288e1700cc0e64697a69a48b4348462987b2104a169c26f033e0b4c8bb8e4d1eae1a5c82a90c122521ebc13681670c5205943284697a1f21afc89442d384de343c0d2870b05a607bc69d8f111b761a5c49ac16702ca36ca358c21f0ca11a5e7738dc51e223b9c77f822b02ee03d40738dbf03ee092c2a842d38e1603b468781a50456356c07382d31e22365480f804d211e04f43cb8209013e0ecc885803f0d2e01b2169c70b1ab6343c137819f0d6224d46c98137027a18ac0b281671ad60b4c14f4d93809a03b43cb8209013e05940b383b31b2616c46b54d9381ce1ebc1368dd31d0a18a43284d71807e01b249acdc301ce03b40d2822b1b26013c6b88209013e0ed41d9816d1b32) (ReplayFast.packedGroup 6 0x475c7b28f4d1e063cac2648651285e3dbc3f68619051a179c22d542f81960324a16c2d10589475e9fa802700320cbc2fb832b283a033406580c909e612ec32891d705460b128ebc47b026e50b402d8f411df2506c7ad822d030a09cc8eb542d819a0324279844d08f6009c00c832b028650b424d910902d150b625d8e5302c20eeaa15c0cb019250aaa0ac7c70f0e5052936d41d24d950ae16882c68fdb016c13982390fda476aa12c2a3024a0a62a0ec0cd019218d431b84f30e7149b6222941d24da5092a14c7bf284f1c7c1325425a7ea508e231829e9e7b3d340f58f3ca84309cc977541d869a0d447ae84492839507e3409246a83b0fbc1f993f11e8208b477c8edf01e650640bc8f1e85a7022c1698118a83701dc03e87f11d8e0ebc7b054198dc2118c3f45417a80e3d7aa0ac4b109fd0cf600a80050679502615491b6a7eb18ac23093f5004600642378128a647163499153f5a81211bc9fa828b08d60194013801910160d441a9856b065e46eaa04c46b27ea5024a09c145101550269fa8027003211bc407856b065e502440b541182524fc2a06c065281a503e1a8835320d55036032940b9dca0d34771540986163d72095c12d02561a4aa03c35106a646eaa02c6a325860cea725ce4b0115500e08a843ea80309cc41353ffa5721a8c0f08788a7fb12c421b4e3585c238d29fdc0651e8e07c48ab515b9e9607c48ad53f9a656099241fc0651dfa3bcc782854d03d620fa9fbc825022a20da9efc7fb27be2002145c28b27eb04dc230862b27e74fb49f8d3f127e63b7c09c8ef8a7e73c7c9f8d3f1027a04fc80853f1a04e04ec84c4b7d96fa07a29f7cf0102723ba29f6c023003204a29f5c4bb1b654fa609d813d206120be7818f2b02723baa3c0cf0304e63dba145c46b27d21894315882f004e006423784611026207c405880f0c0612c427e878123e6495c153828b100215ac3fd8817065e0764185917ca7d311bc2b38818a2ef0a948bb53e78e3e099a9f2c8e51016065446a53e381e61b829f0c13d027e4062417c62b105d4f7e0ec8818910b1324195484b910a212c0dc81bd10c94f6625e8650905f11ac230882ea49f01948648f5f027a44ba417c46f00ca009c00c80250ad60cbc0e6882f238e460c7b191bf22ce0d3c0f68830905f006401286090ad607342b386710bea16bc9278667089a4f6415a882f27bb4f6c0f781eb1e654f6e7a081f122a54f6606680bb0826009431a802327ae098490585e8a7af032c06482be905f20bc3fd483d83de1fea417c02700320cbc032883b106220dc41e883f105e0c2c0ca9145223a153489e53d5a19a3d8c09e9132a7a701947af81ed22c54f4603281ef1ebd4f3e00c802503994f2e15a8282892f033401383a9092e0e12003c6a90e7e0d4419d800700dd4f1e1168740a78b08b43ef47d58faa07929e1c5e30bce06c29dfc10b020e05b29dec4bd02e54eee0d093b9847607929dbd22906914ed61f383489b7f19cc6df53af818202fc6ed53ad875e0bbc1c253ab8c2619a29d4c23101ba4c6a24cc49923ed1d461bc859d0efa1d423fec17f0ff94e8602f818726dd4e6e21482fb0bd14e6624d850ca72f061409a4dcf82fe03ec09c8dcea71b06549c2ce950c454e0e08291f6a6ff0f8c17d8386910b4dfc41e81b911094dfe0df81bb10494df63df878d0a614dde2d0860f0ccd4db62c7839ea6d7107c9b4c6190bd14d562c59354a4671a0c919433386160ccc21d85c50b9214e4995826686671dac3b787910e4a0cca9b3c5c704d14d8e18593618a3214c29aec61908da4d62982c5bb0b7a4c129adc4c30a254bae30982b525d54d66213849f2276116a9aac3090a614d4e2be92930cad4d2e2e284350a714d2628b858b0a620e7c9a3c7590f254d063d9875707494cfe25584cd091d4cf6152809d04454cee8e18f67069e472a99ccf4122fa0d3c8bf5337a2ea46042bc9186a643222441648c18f62225e9258264905b20b446785ed112e215499092d3117a47c446087bf0f4a4c9631888c8918312c425588b3109f4bfc45c482d90aa225c427801b0056159c462856b1182072c41681bb03b2454a394c60f0e513fae1098feaa64706ec29d5315810a020425e84a2a623130498a45cb8b964c3e3b6843690bf131c151885ea56713241dd48ff8b1e23fa6e1c07f0102370a431c4b72621213e98788cf26462224427485f8bf23ada42ed2b304cd213e427860105464b4c992886310ba12c430e87bf0ece01fc040816f02d212f4088930d10bd4cce2c3886aa6631644334422580fe006c041802b039a0892997c53326571e44391488985422222993c25704cd4c8e98788cf112e0a8c96988bd23e24c943df932311654c9603f8081098e05c4092829aa5a70a8c96953238ece0a8c99085ed09621e9403f80810c66170445c8439097a04440b853218b12232298cc3cf09014c56042807f08120eea989c5190a654c46042808109b2128a47fc58911fd4c3e14982a31b894c3620b8438a5ff021404084b925fd4c2e25987b0a61304440b4530786e21602982c4392607099c980c7250edd371603f8029003602046e28168a5ff108425252f380fe02040b752f1807201b2975c6770cd5155e2ab85e8a5d31ecc3c88530a5c7006c01581cc911301fc0418222894f0214040842709ce129a426c84d0b12))))) (q (q (q (ReplayFast.packedGroup 6 0x2ec03291c7219244bc20980e107de43f407d87b7245a1aa42aa806d007200fc7f983b32375155603293d122fd0fbe0ae87f5019a02ec20980651cbe4faa055c34b283a4fd403280270046006401283f301560fbc72f8f5f22fe43248e494070aaa416c224847b065e04dc229844d225e14f42a081790bd2458c95c86a325b22364099455587de04440a280ab00ca0fbc7af90c9027604442aa4f098a824f3a6ddc0770072022c35986af0df64bd43c4806d03aa04ba1f7c68706a602ac1a593f500ca0fbc6dd81dd1c63436c09e913c9b9f17dc3284dbb87de1a1c05588db027e04f48ef48db80ca427c09d902a904f4df431143ef8d0e0d4c05583ef07e60d2c03280270032209c2aa846311b60cbc6dd48db91b60d4c0328dbba81a436c8c780f3227a248e3db922d0d521a3a46dd41d00ca150446d90b7223e411401d80f30f6e48b435493fb00d9244e25d87f491b7150429e85f700ca008c01288db213e43948568453089a07b495c85e90d46244c869827f04c1244e02d817b04721fac3c448db8bee14a403288db12260824491806500b61a8c35292d90dea4d34099800b000600440798789206e07540e0491380ca244c3518923a5721a3c81b491380ca016c01292d9269a04cc00580f304e61e24832823303fe414a46dc065004600940588179222e452c0f68453089a36542f488d984da09822aac35301560fc41a593f5103a203431187bf0f8a1ef43c6879d23e6155440b847b10cf107c26290d48aab155440c88670b22168440f88d78bfa195a2aac5ff0a2e155429b889f83da1fea433c0650c2a157c28a85310b0a206a41fc63b095212c4407841f08960c8440b85310a32206a413c14310051ed6139823923b51a1e05580651f021ed41f783f30d0e04dc0a18ee51e4a019477e817901e63d1c3fcc22d0dc11ed6032807d00f23df4787878189361fd2343c06501563c9405580651dfa05e49fa834b08f63d1c1f783f107e60fb43438ee501e604e411694188d0f019469b941d0892111c343880d032a507c46b468780ca3bf40bc941d27ea0efc0328f471dfa34dc0b2815b0ca23c3c34085ad00f203ec14c8f8304da08ec97644fb813a0efa0eec143089211ea055c3f307e20fbc1a880ab0d0216b41a586470ce61ed4413868709f60772343c47d00b63d3477a8f4f093608c47a4807d05ce0ddc2cc86c302f23c6a27dc42708fa1e0424d84fb1e0a1a1c77f4781819603240328f8d08b6153430c8615058e1e0444f44fb88fa0fb49fa8027003213ec231832b065e0eec2b0883f02f2219c2a6809d0ff1219e02d8f89045a01f41738e3106ed20fe41f854d1e5920fe4928909282a188a27dc47d27ea11ec22484fb1e5a3c9c343c2e725421a1c1bb44fb89f6200c0ca813911b2236c6848d051dda3b9c2fe823b0a9a0b9c3a885730c3d07761a6835107de0fc41f983ed27ea3d747bc81dd0936118c1dc880d11ae0654791482786960fcc1f78351069a02ac32386490ce616b43da847d283a4fd406680c91d4a1af44138f451df63dec786823b1225209e23e805b104e112441f88670476248c7788ed51dde03d403c81772579248e4898f071dae05e407981392831244e02d807901f605fc95e48679e0a3c5c7768dcf1e5920fe77a8f091dba373c78d4827804e0064197847b221215842a08137044e1fe44138ef51e123d3c03c817f04624ada413c83f0a9a3b4c78b822d00ee046a3fcc9231212249443386310be212c4311858926e11ed606680c900b6009c2798f4d1e063e3411d87f51e2a01e40bf86c327461d3c9508f8681570d341a883ef07e20fcc9fa80cd0192008c0558f5d1ef207743fc84f30f6a194c77d8f4500b601e40bf82151ed219947bd823b242d1fe66998f791df63d14a0e80cb0192108425c844b09ce1fe478682151ed250b432847f99a6641520eec34d06a23bec1a5847b026e050c791940d02f203cc9a686cf07fa077423e8dcf1e1a126c7ba82e706ed077677d81791e8a0334064802309e607743dad1f71e19167e2a6859e83bb01e410a92b71ed208ec3328f7a81570d441f783f107e60fb41a593f524da11ec09b8f6f01563d047b28ef9283608b427387f51e16046e0bf92b6815749b41a593f507da0fcc1f883ef06a23dbc308847b026e009c00c832f0a82158429e85f7283a050c79e844d09ce17a412a87f5023602ac76e8ed51dae1ed40bc8215256e3b8411d86651dd9046e78d8ef11e0e1ed40bf8215256e3c8411d86651e5902ae12a802700320d2c19785410ac20d341a883ef07e613ec0558ef51de61ed402381a103ba3bbc07a822d02351fd6064802323ed0776064802302ee47dc777411b80b64e74361868927460cdc3fa40ab8696016c0798179269a1b5c97a93a30fea0cdc0ee8f2f01564c6c03b807d1d8644247a440ab808e05e4079934d0d9e1b1c964922d0192016c01180ab0d22046c3b28dcf23ee3c2208dc047106e06d408d4765882e10dc3b2877102b212420eec0f3269a48b412a87b503ba1b823fac909124a0d0c31182e70f7a1dc46dd891283bb08e402d833703c2075c0ee8691104e011c13f8f348f6b01f403c87f90fe61fd473a85490a9e17c431984170f693cf602d8f4d1e063cac775817901e63cf49a6822d0fd64bda7b7d3f508f604dc0138019065e17dc195941d00ca) (ReplayFast.packedGroup 6 0x142480c904920de355c81d87f5205e408407093e101f6152e69a92b884ef1fd40b44215842a119c9fa421587de3bac10a846912321fdc09b8d091dba3b5468280cb0192016c17482771dd20f1476c817901d21ed48ed82711dc209b477682eb8cca0b2213bc1371d623b6210acedd1daa341c76f86d1089a114c13b84dd09ae1414284850b1db23ba40bc80e9078a0ba43fa86511dae01e407d821525da3b84136942a84ef0d2c48c854b1dd250341e282eb0aae09dc2a28edd107615c40f585411db509de3fb8277122d155e0748ed885d73b540bc8ed884ef0ba46848edd1daa341468386d100b609c413b8eed04aa155a174c22d1db909de98d93170686004c17582e925da09dc2a742718a9a08ec98d93170686004c17582e925da09dc138854f8c3a1a643de43ef89ea02ac1f793f50a9e3ba42a58ed9026e3ba4758ced502f23b740328ee500b616bc776923901ce0f4c2a6873f0686003c00986e08e7f1cfc98b922d2636002c9a6454b8696033405d84131dba3b540328ee500b611ec262841f08963b641d383b302f23b9c75c807d0796036c2d78eed2472152a2a7c4f5283a4fd41f7834b00ca153c69b8f5f028611ec6a1c447283e0a7a436cff30ca1153e6a1886d01560fbc2a7834b283a4fd401180251d66350479d922b088e3ac2759d41d27ea033405d841327da17e4262900e9a8721b49fa80ab07de153c1a5941d003200946948f631e6611ec2238db3054a071a436d3f501560fbc2a7813702863d8c7a08f330b5e3d9c2a6886d0ac24f3a36cc5190b0a14ca2a7c3ef01564fd42a785010f0a1f0436c81411a7e050c78f4d3f8c4620723fec143053d153e1a580cd01760fbc2a78413071e50749fa85af104a07740a1847b0bf2111c3fe8db2904b3d0477c8f67034205e41e9854d03d6039c3f593c48ffb05740b282a3053e016c7a0822d1ece3d747858ec707a6012c7c347498c460d6436ac7490f8d153e0558f8b1ec60d2c9fa81dd02863ddc170804b0a9e3c040bc8f4b034234fc6a181eb01ce1b542a4454f80ee01e4767815b1e251526116805b273a4dbc9e286892532153c2a480fd01fe078c34c812b0f7a187440e46d59e9608b478080c900b6008c0568339079607947c286fd0d1203ec789849b23ed0fbe055834b27ea0fbc41281dd028611ec2238eb30daa0d3c3fe8fd523263c3c86e4fd58bf250749fa900e9f0f01e43ec47fda7ea050c23d84470bf20774a0e91410b5e36cc8a2911d213a0f4c11d80e302ca50940ae8fd504da43bc03b82c28dab4fd40a1847b088e3e1c032914927ea050c23d84470bf2507403285af1b66453484f911f047607b40b2942502ba3f5c13690f104261b543fe4f878bf250749fa8f87201f36cc7f9c2a3053d3e1e032919921c63c3e0f6813d0ff53ace412834b27ea0fbc0a1847b088e17e4055941d004a3acc1a78eb127ea050c23d84470bf2507403290ad22e2455c6d98f0f222d3ace412834b27ea0fbc0a1847b088e07740558eb31f0e4452759c82506964fd41f7814308f6111c2fc8eb29f0f17e4a0e93f5215645bc8aa8db31e1f1ebc13694249d6750749fa80251d631eb414f8d7585423ada492c2391d6121b649288191d66049448448358e3e09aa412c0ab06964fd406680bb00ca20d483b84130b5e41ec032907701c620940d98f0f1aea193c1da8f9f044e084c4364d7580ca41140f78d749e1f00f4032904504760e3c80a907700b6188c3e387870a0204f40bc92b90d461a94737933520ea022c70ec3ab1f3d35d642186230f8a1f1c3a3878706aa13f417f84b1095620dc8798838904b019482281ef202a210c31187bf0f8e1c7c3c385010f5e09c41328824906b02ac1a5941d069e21a43a8906f1c3a20d46ba93cf207535d682481ed007a420c80c93f51aea0b2c42186230f8e1e1c28093e102f21a9a6bad049045a038c0d081ed2032032481793e102f21ebc95c8eb104da1a8c83492cf1aea07942a69084906b41249fa83210a8240ec0f68843106a188c25992429c3b50741a5834f10d21d44837904927ea355c81d81ed1e1d21a601380190bf217dc1978d828ea3033405d84130b5e21a482190730a9a08ec1e9838f0196009470e906d05ce1d442bc820720a1387682181ef01c641cc11d838f019600941d483ab1b663e74152820120a20834994937906f521a61c783a707660ec46d98869054a38727c1cf9302f23e3a434cf95054a21a27bdc17921d921a6826904701960094100903f041a15e44344e1d80b6387480e903321023e9c07181ef045a04f40bc807d07963dbe01c92ac9c3b016c1e98f7b1c3a40b480b8fa1027a05e40f7807700723dba7bdc54d04760f4c065805b004a01f417387510af208048078f97204a00e406c81ef027a05e47b7c06d0df64ea21f7c0ab0696033406580bb00ca00941f7905f20b64104209834f071e41641d385af20ba418c1e582e7047615343a88579040e413a1f7c34b27ea0fbc09b924f069e11ec2248f4da18e04f489643ef87de200a79ec38f00ca016c1a7803f22fe4324897823b01c205e403686a30d4a39bc99a91c50756022c7f94f35a38e3c561a791be87df02ac1a5846307de0d3c1a58f151e2e355c0f7917c9aaf009c00c8d569e2f07bc9ed4f1581564fd4787c8431d6620da46cd3c7001e0d0a1f7d41d019a)) (q (ReplayFast.packedGroup 6 0xd2c1f782ff0ea20e3c44fc0d90072412402d8019004a07bc11687fd018e40ec41cc2090a82072a41bc3d11dd23b5441b83a70766061c7738eb91dba016c2d78eed25424c5c9d4483780ee01f475c83af1dcd1dee2518351042a0e3c1e8883705d23b540c380cd00b63b6407483f90eb61dec94a878909a63b9c03b847d275a3ae241bc4a306a2085427c8ed88947085403284a3106e41dc41c84f9205520e60328ee5110a40540c383c701ca41141a5805b004e006444f88390d861d84695832d1d670e3c1fc4d2b8a8240dc0f687d32055227e0328ee5110a0f1c80a90450696009c00c902b027a34ac196889f0a821fdc81b81ed0fa534ae03290151dca04f4442818701ca4114265805b071e12ec6958f9f075e41d424f929508421a8c6ab92b9206d34ae03290151dca22140c383c701ca016c03b8d278d861d841fc4d098342078a442c065045a411241cc0cd00ca01dc03e8f9f275a41d241bcf0f04e11a7634e86228f6b019432fc5e30bae116a251c2710696128c28780650e0e0fbc2888651004e0064204832b08ea11cc7f944a38696019413882150996033405d841307620e9c787901520ea061c1e684a30882127c2318065202a3b94265902b08b604f430888111026133440f44a380ca033405d84131e1e0ecc7cf862b00ca3b9403b9015208a016c23d8137206509c61a583ef042a01940138019090e2214138865f06560e9c3da905b094620960ae8db2894701942aa91c5099643f4251848b10711ed6138834b0cbe1ed46ab85af1e66209478f47b58f6a0d2c01380190cbe0cbc17f8d571a4e15ac78b8837108620ec31184b11a11349e23493ec8f6b09c41a580270032197c19583b3071e085402d901120823e640c3803901b2355c81a81ed0ff9197e10a80650892416c80883d1030e409c82090111dbe016c09e81450fd240ca138c06504e21124313cedf20b60d4482f4271842a0d2c02d8eb307a209c47b190cd2306061c6ab916727aa44cc01e81ed01c201b435192c325b204cc3db800b00264ffc1a14271842a3acc1a58019110a008c1a88edf1e3e03a427c827108d204a2138c4871e3e3be40c3802700320cac1c7941b1a56349c7a083d107de016c313865127da057409b846f1e161ed448c80fb04e24d343d586d70e5a1352313cef91a56349c7a0805b0c4e11ec48c813704e21ed47b387ab1eb6197c48e4eb3842a01948e3912f09f201947af924f1d6644ba442c34b004e00642228884a07f179c81ec5db08b540ce07181ef045a1e2437086a3000601b2816c2710f55409674d83531d01408e2a693baa04306943ef4d399a7201b280ed32b0a753e1e109837b271e01b27a9c1ef27f53b5e90a9374922f130419548fb80324aa432847fd845a068410980c7011a0ce4359935703c91a860f593c48a0b032c012820904021414760820b1d89141610682131e610fbe01380190bf217dc19742159dae08541f785050a12143c7b287391a8e507c31587fc8a0b0fbc10a89170a0a3e2c7b2834d02863e1c7bc4505842a3b5c1f789170a0a142c47d834d0d4204dc0a18475090e3d0477c8d291e3e19440ae8f0b01f608b41a68f5d0696009c00c832b071e506c0748ef902f20f1437046a18d423e1c7ae46a1804600643508f529ff34f3405a4f53920e1c0c3288f0d8c563fca483c0230032241a770c0cb004a4fb422482a504023d4a161c23300f6008c00c81290bf211243288efb02ba5094786826d0585241e2fc812891f70fbc10a8ed70a963d8a478c8fb11e20c24483491787de3b5c48b82149c6312b4986491780ca3d7c2a5c143202d0fbe76b821507de11741a7835305fe01942a585091dc247222a5c0650046006476d8f3487df01d476b821507de0d2c0328027003238c448b85090a0a142c7fc80e1203a050c23a9021065e17dc328815d1d664334880918301f6355c2a591669d670d2c070806506a243248bf81791aae3acc8b15021a80e46fa80ec2151dae405e22e93ec9ff301947898f0f1fab44cc1a8912e9e2744f41a89140922f245c8a18f131f0f11249f64f13828644d2787c4491dc1245e03280230032245c8f291c91dd7112476dc1430251245e718834b06a23b6c287851108ba245c8e08ee182864fb248bc0e100ea016c0138019065e0cac2fb838f074e0ecc9f68651028605748819185219e473c7fc80fb02fe245a76dc0e123ce43a48ce844902f2355c75991729c63008c00c81370d42019476d83511c613b6e76d90dd027a450276dc50921be04f48a14ed787de22ea6ddc561065d218615288609a0b16f413345578f7e1c7c99342158aae08540328ee51a0a41dc1a980e5281a405482283ef069640ac0bc813d1b7611d46ab90371d6734e495c4dbb80ca3b9480a9079205604f482d862b103a117440784dd09ae207c4089375095a34263df8767087d227e0328ee5281a41141a5802700320cac19684750a82227c81b4d0580ca085483c85090aaf0fbc10a80651dca34248224215842a0d3c1f7834b0aae341443486d10ea134260f7883a9a0b0d3c1a8906f1a0a3c2481d4d05a09207b441d4557869608541a783510aad245e1e58dba8aaf016c013801908ba155c841904b203641c423491a51aae40c49f483a7207a038495c87e91bf641fc01e81a10d4a1fd4173902301f61a222abc45d09ae) (q (ReplayFast.packedGroup 6 0x23ec4348d45216e3f9c16181970d660b2c16692f52316369c29a4d4583de04fc070803b01960324032805b00da1a8c35286ab25b24cd438c82c31f6a14d43e5822d04a609b46a28ffa9a930b0c6a486b291f712fc414864f0c9a19240328707043e3d4a358c4bf03be1ac437588690df604fc03288fb216e03cc68948fb827e038403287072572363420484c30cfe23ea436c50f10d936360328019004a39147084869897e077c09f80e100761bac37d806d0dd24cd4434808904123d4c48bc0191b6d21a6032868f1fcd1ac627a84bf03be04fc0708198897f019438381df003234dc77e80f31e4a04e40bc934d25ea1bac25f86b11efe143c43480db1d961414436486989ea019477e817902720662358c4f500ca3bf40bc80f302724d3497a86eb01d2066225fc0651dfa077c792817901e604e49a692f50dd61b3c1a584bf1efe03a40cc80ab89f202aa25fc0cd0176104c1c7933500ca3bf479280f31e8e0444065805b004a45dc1748ecb07660eac7b98f7d00920b8c22382011ea9111e03d81a50d110ba602082c381b6022a138c027003212fc48b421f8032009435881c6842b178c22541df842a077c138821f0586111c1a582e9019a02ec20984cb0c5621a476c8eb1026e350e23d8839898a155620f844a888f0b0c13881df042a019402d84871a523b7c7af8f411df23d741e8818705c216bc99d854d06864e8c44289351d8d0b0e13881df00ca0b0c7af8f5d069a3d8a161c1df04e2155416181430c560d2c22382150996019410f847b0886116c2ea88389a570194478cf231e520d3479248d9869a3d2a20ccecf069a3b2210fc271042a087c20c8ed905d20b0c46c488580ee08b406e86c28833087c1388f1e843f106413881df042a01940be821f090e34a476f8f5f1eba0f441a682e11ec6143c44288f11d8e059443648f180b601dc06d822d0d8522160328f5f07a24e8c1a1854d0b5e3d9a10fc27100ca0b0c10f8ee500ca1c1c46c486d8a22194210fc4c3043d219677d854b869a3c0210fc21503be09c416182e90832087c32885110a96155242dc34b11e11556a068ee885d3132c032935e8587008c00c85f91db6341a10fc21f1daa050c786421f87a205f4161821f0c9e1934321805b0032009431588d91d720ba40e3807701b648cc0e8829f052e48b409b826d0265087e00c8025043e071a161c4cb0c9e192428983d100320b0c282c40925510b0e315864f0c86192407385050aaa3b8c0a182c31dc1155615287b508ba150c42d830b10c910661388f410a963b72138c06500ea09c420c917f208a019471988d88833106401f827100ea08540328d430aaa13d42878511110a05f44368e5f0ca2019486480e1003200941528d2b038e4f4a436c0e10a22143c27a806510da40540f78d2a90db18ac03a8143120e21b2442c07500ca40ac8978ded11b115561388075042a132c1a58555110a0194434902a9b131324225488584e201948974555819a350c05d834b0826106401f8271042a01944428555249e16bc79e91ca910b05f407080cd0176104c032805b1b12405409e88850b5e41ec1ea81ef00da1a8c94a878920ea01dc70e4d8980ea132c434c14310d1350e20c835304e201d40ef8065238e41dc81288d89a7309cc3d74d2b827a34e2223c447098611ea46cc62b0286008c00c8d430251227e308881e811b084c046441984e2077c10a8065237641ac44f88d9227a01948dd91e3078e41ac0a190db027a106246cc06523c6050c86d8f1309f204f4409489f83be09c403290db227a04f41f691bb20d6050c1aa862b0fdb1d1c40e87518f8a188a138c271069e077c3a89013027a40a23a8c75104e204dc80b475184e204dc1a8834f00ea077c10a84cb06963d34434875084e309c41a8834f042a0f440ef834b00ca016c3f68187113e3cd48be85af2676153407181ef11b240ca44fc34b03be0d3c1a8889f028611a43a8489f842a0d2c0ef834f06a209c4265889f0812405c837489f8ea201d4434c90700ca18ac23d8443088e116c41cd41f0c320a623a8c07510d21d448374419830e13d4233845d103a203c31187bf0ece10ec20c8417269a20de269872d0dad1fb603a90c721ba404c0a1862b1b5a102423d8447201d09c61a8834f03be08541a580cd017601943f68271028611a42098f348fdb0f4403a805b10d241bc80990430ea216c40c3850f11f640a47ce813d00ee40ca138c21509960d441a783d103be0d2c0328271237e43747458e87232618ac0c3901708f6110c22d86190c22450402d80e1027a1fa440e87ed205a207a138c0cd0176405c20941df8696009c00c81df0656118c00c834b004e077c138862b0656110410a84cb00ca116c30c829a83bf09c401180191dd6077a3bdc17d030e3bc2251cf4b01d23c6a0efc77b106e077c2048ee883bf09c4315821509461dec41b8839030e0f4444f8d2b07660ebc8248d8d1b12077a695c05b1f463e541d38fa11f2601f409e9032913f0f441c78839030e102444f4839871e0f4480c83b31f1e40240be8ed501b200e4806805b003200940f7822d0ffa031c41c900a906f1dec368821509460f44138834b07de0bfc41b862b0ea240648248d8d1b12061c6958fa3075e077e83e82e700fa08b40f780e300b640cc98d813700d24c5c2a483430022077c9764d2b8da2) (ReplayFast.packedGroup 6 0x4a3c116817f27c51fce0a9850f0a2211d432885f71a660ef442d47f1879603cc3f887f30a1221b46a38d171a4221a60c38d448fe70d2c06680bb08260ed443481791a22039c3f94d119b66244e1168d2090d3345c43447f387961b823f8c1110696033405d87f108260ed40b647f18a1221b46a38d171a4234440c380e7045a4ada0a9c0cb0192054c0814497819a009c03e84971ac209ba24bc4970e9601f43f883b5075634ec6d947f18e960d2c06680bb08261fc423a886d0fe60c1c69944978e9601e403e80771a021b3475e8ecd092e36ca3a5c07700f6032c012874b1d8a0a94100474b80f201f400c816125520eac7884419897e167c695813703be244c0658025083201ec1038f5888333ddc02482e102f21d2c079805b1b1a4cd436384470d123d640d08f3b02320c1c161939f08313636367934c9227167c69580e702f204dc0ef80ab11b306640bc80f31a49211e13691ac8e9723647a2459f826e12fc0ef834b069e244c758859f00ea1be488e8deb01e6033405d805b01c61a3c11686a325b23a1c8a18509082616bc1da83ab1b66451489f81611cde05fc877459f9d62244c25f834f03be00ec09b834b0b3e44747e88f0910860364888838f03e23e1a2cfceb1122612fc0ef859f01c60d2c42183a7071e04dc3a54843819a02ec0138019082611d4195474b807603cc34786a30e963f64784807d05ce4a9c7e7474b8d1e3634352459f9d6212fc1a781df051604dc079862b0d1e07bc11686a325b21d2c4218e871c1a3b5c8a19139108e19948a283d30b3d3ac60ef813712463ac237cc3ef0df13ac648984bf069e077c09b834b08d205e4070803b1d623acc06680bb08260e9c1c781790b5e3b6476a8ecb1d8d3b661e983cb23353b5603b807d1fd13b2e0658025046208ac10391789d8f038401d805b273a4c6c99a86fb05863c2403681f11fb93ace06680bb08260e3c02d8fe50b5e01dc16191970d5e0f4c11887889d63033405d841302f203cc1d983ab232216bc03e91970462480a489c4bf06a20d3c0ef803b026e1b2c07089232326244c0368f0922b51b2e1a5834f06a200ec07980651e26448c3658fdb1e123ac488c46cb8d963c2488c46cba24600ec02d81ed03421b2c1d7914f00fa0b9c8f4868e9d6306840f6807701b24ae435192d9259e4a9c9a68337016207926d3c767086d079e0f386ce9a8b08b4689c0e70dc123ee33986508517077c08893f1051623ec7b181df1df203cc78f817901d202ac6898ef902f21bac0cc48fb851623ec6a286d7274612fc7ae82e11e8201942d7933b07a64a726a2c28b03be3be40798f1f02f24d3247dc1df05163be47a08d29090e12fc1a5805b0df23b1c47d838f074e3d841e582e71e3e04be020807701e605e416180db0d661abc97a868d0f12076c0974d3582f2346c16148fb8696033405d80270032351237cc0cd017600641d98413255219fc13886508517038c14546cb8176009c00c832d013e34d429482090d961be40e043b7804e00641db88fa8517077c14584bf069e369c347917c9b4f077c01d828b00da3c2478b428b8516369a745d1d5239e15e48d4428b8516077c35192d9097e0d4489990cd1b6f05e441fc0f326990a2e0ef8111028a0d2c3529335097e0d441a7803b019a02ec745841310260e3c1d98eb11b6e132c1458d3f0f7e1f1c3c68787107e13f2758d09905863ec2745c6a90dda13d42848db72132433c0be81989b6f077c35192d901e636dc89a8e87830e4d326dbc91303bd369e25f834f22fa0d448df86ab0e321a8c96780cb00ca00942d7933b0a9a08c40f7824f2652082410091a29b1b00ec9104d35804e006469a832a9a8b104c22e832a91b7068411687e30d920b2c359935703c609b414c46c984260222283c4c70aa912fe0ef8507097e019484f80f30222236c88f868f0d461a9437a86c7266a038c01d834b00b6046421886c92292351489e83070602022c2238fd7224e4e7c88b92a700fa1fc41d591469a8b0194013801906560e3c1d9808b1fad1b26032911f03de0d2c0658027003200941f683531e26355c19791170a5206840e0820904160804893450783be12fc01d834b00ca038409f85070d9202c4059817902f6432485b90e306a602ac34781ef21b61a8c35286ad0c564b3c36387611a8a10c408c801101ee078c970891908ea20726a2c02700323acc19546c9897e077c09f80650d924664871892381e6248a364c4bf03be04fc070803b069601941a980ab03321bac37d86c900da3d4c34790b7231e355c0798d3588620462055c4f50155244e0798d3491f7111419546b18d1e08b49404507897e077c1a580cd0196032405d80650d6205e40bb817b02fa432485b908d21a6439428387f505a20b1426c816108260e3c6a245078d6205e4032817d21ca05dc8468db10e0e141c0328db10e0e0d2c06680bb082621a64898db28d6312fc0ef834b019a02ec358841310d223ec6d38db70992363270ec2c3271e1a3a6dbc1110c9605ca6d3c0cd01760d2c209813f00ca016c1d583b51b1a36c474b807d0b5e3a8c1e790329b1b01943838db291f7033405d834b082612fc032870703be38cc47d8fe71a930ed46d948fb80ca42dc07980cd0176104c1c7803b1a9121a61a580cd01761ac4209838f097e077c09f80e10076032c064806500b6)))) (q (q (ReplayFast.packedGroup 6 0x4e40bc80f3069600ec0f3847b086233e20f3c4f5025a03840ef828b0c56029c09c817901e64d3497a86eb033a0b2c14f412d8696009c00c82771b760a2c31580a703be12fc00b812d05fe079c3f6835883cf077c01d845d03be12fc14580a7002e04b4315834b03ce490469f4277851618ac00b82ff014e12fc0ef834b004e0064096881d103217fc30e87bf0f8a1f1c3b387470f0e0d6401d81e708ba4694365880f074e37ec408821f895a105c21b41e781e6204c23d85010862079c743412d8dba18ac1a583ef01e6044406680bb00b604ec78d8f290df23afc020928f04e211ec209838f064204b410f42719e3608b403b86dd00b613d44368509105e061c1e8888525da1cb4136827309aa3c84329942a849b1efc0a9c4ad082e369a095d2650cad005e0ef8017027202ac074817911b102ce0d086a0802f12fc1a8834b014e077c14581110166005c75f862b08f603ac095838f075e219c793807d05ce054c10fd3cf1e31054e25f83511e3603ac145862b1a2a34641e280a703be03cc02381a103d64a9c2a4875b030e1a1c1fc412b9e3608b405d802700320cb404f85290a82082478c8047034207ac0e086f30dee4b3c38a81e3049a09b41658298802f02cc25f81df004e00648d28351002e011c10f401786a23afc1d78f2705ce01f41c78f1b06960fbc138822d01d60f141f680f300b6054c92285411e3206840f580170d1204ac37e81e282a701f436e80eb09ea19fc1fc86510eba4f3c75940b383be12fc14580a70166037c020835102a60e3c1908f1b279e3c6411681eb23c1076e97d808c82a70d2c01381df097e01040798019065a14a403b83511e36150478c81a1045a07ac10981c10de64b3c953833703c904b60d0822d03d602343fe86b3025a3662059c0df0082021c1a883ed0696016c013801906560e3c05981531aae3c6c78c81db0a163cac0c381eb0ff9076e1d681110a26135c13b41538696347a059c34b004e006419583ed0992009c00c83bb0655029e25f81df0516167c05380b302a60fb40ed84a31e3602ac78d8179026e23620edc469097e077c145859f014e02cc0a983c5026e03cc231801702f203a405587f70ff1005e1a583c501e60334065805b1e4e01f41738d571e32011c0d080eb045a005c37093a3030e061495083431e563c8479685451bb5054e09b80f30696016c013801902a601dc02082d31f0a3d2c79483cb05ce05e406d8281071e0cac218811927c61b1496c868503b614d2169c15306960bfc09b8843071e0b4a20cd2110a050b4e02080f308323c6c7a4817901b60b0c1e582e70f2e0b4c35986af09624bd42ca87351d0e1d941bb44198082021c1408f27251e488439d92a11d890a0602080f31a69054e0a9813701e60d2c14086f91d9a3afc761807d07963512140cf291f0a0f2c03e8f4b026e1fc2059c0a70696009c00c80b3025f118c19540b3814e0ebc1a580b30b3e04bc03b8ecf1d7e3b0c05587f708ea355c76081eb0fd504be05383af071e0d2c059859f097e077c0978f291d7e0f140758281030e05fc79587811e0d0a060208f1b045a016c0638213043f3c2478c412f814e0ebc1c7834b0166167c09b81df01e612fc0978ecf1d860f146a2412f82f204dc0ef80f3050102ce1d38842814f167c145813703be03cc25f834b019a02ec20c8497043e02cc0bc80a708260e3c1d5812f1d920a0668d82e8825f0d2c06680bb08260eac1c7817901e60b84024812f07a6363499a82c30b5e3b4a097c0cd0176104c1d58179025e3b0c11680e727c504be06680bb08260e3c0bc805b01b604bc9f182311d6109fe2e885cd08b5029e09b8497016603cc27a85090502012413f8179071e0eac2a880a707a21e5c768455182f203cc07387971d8621a4768428182f23d147bc822d01ce0f44370427f819a009c1c34149850209fc2f440b3816603cc1a580191a2e3c6c11681490aa21424795818707a21b8494783ab2551154668b814905a2192406680cb019202ec20985af07563cb41e98d110fea4f5c24d82c50502199a0a4c027019a358405d886d08260ea46d940b381e61544170885b0166029c1e98d250ea60524762c5af1e593ac62d78f4e8ea716bc7b8455181e63c8c7b4817901ce0b342a8421f897e167c20c8497026e077c079805b043e1d4c1e582e710b63d147918f69045a05e4073942090b703cc02d804910b63c6c790822d030a383413992ef0d9e4a3c344844703423c749cf8f1890b703cc3f88f43045e344a3f8c0f31a891d4e02d8f271e923dac0bc80e7045a09cc97783d30b5e3e2210fc4bf0b3e106424b813703be03cc065805b004a087c7938f491eea05e4170804901ce363499a8689088e06847ab8f390402082410d80891d99087e1458153097e167c20c8497026e077c07980cb0192016c1e582e70fe21924326864f05a2216c0b08eb100920afc136821f1d661b3c29a87531e0d3ace02d86891d663b140d281a31e5d3b1679f81a11e613ace0658025043b08741004eb1879603cc7584d4582f2351242dc64f092e04dc079834b019a02ec1de84130a1211d442d8eb19e8a08b47918d1382f2344a42dc64f077a0064012885b26121fd424f85e3054a1fce0e385428fe312fc14581530b3e106424b813703be0d2c06680bb0fe21fcc2098e6f89920ef2688cf1b1e0e) (ReplayFast.packedGroup 6 0xe43dd4271878609c20e0c18d038113ee26484fa8aa31a0496845498552196a1bdc0d906f5141603c863700fa375c91d8dd500f637246e393c91bba17742ea85048a6b009406582070046032493992df0da6053407d80650e0e009c31b80cd0e9e09bc1e586ff045a18d40bf810326864d3c16444d38cee134a086c18d021914462c793328a1f19cc9bb450b8a9a0cf2282c54d0abe230a280c62f0f65135631786331229134e15a93aa897f06ec2c6916c894700bc00e81cc891b1234000800f1c5912663088d3c892f179c144448ba54601ba1fcc13f0076385219ec33d0fa90fbe1f4818f0cca13ca1dbc4e71d490eb633a866a874318641444337861a0c2c503421d80720872086c10d09310b4e0d381ca8587265c0358a44818f037c1e480c68517149401a412b8bfa04aa13bc6810b6509c6171839106ed08ce2ad93b4843b0364634806c83bf043424e91f683b70b146f482be83830f8424d84f2825b130c152908e8163162c29840ab8bfe145c9be861c814f12cc1d040a38b16480200bc54d2771002600b84bf014600240538ef10696033405d83510156104c85140ab86960d3c05886d3099236cc1a890a2814f00240518017097e077c08880ab025a03d4096834b03820edc1da80a683830d2c1a780b10da636cc1c7834b069e02c409f80e106a21b4c06680c900b6029c85d83af0ca2439c03e83cb05ce08b434786a30e6a1e241bb817b02fa11f486b90e90cc213ca096c34b027e03841a8803b019a02ec01380190826029c85d832d0a52150485781ed03424ae435293350dea1b240e08daf1f7102ae00480a3002e12fc0ef81110696033405d8027003202ac0968413014e0cac2228172825b077c0558009022203d626481728157005c77a8d0d0012028c369828b097e0d2c07a80a71e020edc1e280ab0c562464116812d1dea0d2c0138019065a150477981eb107504b61c786510fee03a402d86731a4e24743bd817b1dad03d668686d30696033405d8d49082500260518017097e077c1a580cd019202ec02d812d05fe0d3c02488651dea3bc410e84130b5e0e3c78280e7045a0f4c2a681db02c20eac7778eff01ea05dc004848b263211f4781865309e5076e77a822d1de2039c1c7821d0c9e016c75d83bd0fb209dc777877b0fea126c781412d8146005c36984bf03be0d2c06680cb0176016c012812d1dea3bc410e8efb03b63c0420986f9071e0e9c75d8eff00820f2c17382c30d5e1cd41bb847d0fea3bbc3ec8233040e3bda0edc0171dea12fc0ef83c501d23c247798047034208b40ed8ebb054a09c20edc0ab04262182096c11100760d4409680a721763c2485781ed21464f8407092b90d461a9499a81da85a3082404441dba59e42ec0d0822d03ca0cdc3648fb902c2424403c80f5254d04b601d86d30696033405d8413071e04b437c82d1212e3eac78480d9212a07c4109822d03b50b461a586d30df2033405d8413071e3c242d782d103e204fc070803b00da1a8c35292cf266a0b0c7d790231f790b4609f803b1f5a3874853412d8196427485a813f0b5e43840f7822d0d1e153435192cf26524eec85f874d2155028e00b828b097e077c1a5812d05a60d3c05180b10a1e1444369865081630fbc6d640a3869e00ec284834b019603241d680b101460fe409f817b02fa437c86c90bd1e120b4415f90b104da07bc6ca43f9814602c436980cb0192427484b90a50df218ac78481891f56425484d81ef05a20afc1368d95026e236a1d6c34f00761424369834b00b60eb484e9097214a1be41e88fab00ee0364116939d266a3c243649094875b0d3c284834b00b6038409f83ad07f2125c86f90b51f660f440b0908b045a1a3c03c9280892f1b4c02d86f9074e3ebc7dd8fb707a201f435843f9804e006495491a51f650eb609f80e1007613d40cc80b70dd6082437d806d122e07bc0f890a685a704b428480170da612fc0ef834b1a1a3c0c3bd886d075a1d2c1698eba875b0f4436980190df24aa40b08efb071e0eac77782e11dfe03d4245837725760542169c017025a12fc2848f030ef60f4477881df0082036c13bcef500b608b49ce93350d9202247798209122d09c610e80bb00b600640b0809f1dde0ebc07a8eff1de20b9c0bb8692843b032c012807b00ee3bdc10e8eba825b005c09684bf014e09c47848ef284e3005c09681df08d23bd40f587fb08ba4fda096c34b097e005c05381df0222032c0138019004a00ec1a890bb21464f84070812d08ea0cbc6ab8529215e07b40d092b90d4a1bd40e0820904160804861412d802e12fc1a8883d2175029e432834f06a2437200bc4bf00ca005c096834f014e3c4c25f812d069e0d4400b80a72326077c09d8922814f029c0ef8017051604441a580cd017609c420988391a3d09c605381df025a04ec3f484bf069e005c284827102f209dc491919484ef13d40ef812d027612fc1a780a701e60f44743845d0dae119c407872d103a134c126862284e3016c8a1911d030e0f44819412d802e029c0ef80f3051612fc0888019025a04e436e827705a614442878d170ca2141468b827085a7077c00b812d027234aa140c34d1f1509c675f928f04e109de088834b0c56141c23d41e7898e112a096c0a71005005e053828b03be0bfc00b862b025a04e440e8749051618ac05381df025a)) (q (ReplayFast.packedGroup 6 0x3a46748872504ca170c2de861e95832b042c3858915492b2620b92da954f2b242c38589154d2b2664f858f159140962668a88a047170c132501fa7e20024a094c6b992e0c1c63547e98b9216f43f447cb8992026c3e5443b8d3a10ea13cc2570c0209e2668c4b1095a33425afc5ff16bd40666688417197d30f62568c3c9d872d4c5ab8b551d8604aa80bc5891bad4056004880aa027025488483b307d60352430c4ad10c12ed62fe86010bfe2ed23f9c0330042147c3f94b4996c613345a45011819213cc3da4b318b1e2cc2807c4b309562ca2806c07d2409402e2f9922499af18cc3188cd69d231f247484da79b4e0ef2804c2fd00693fee08c929f03313fce2fb88fa9fcf0c847f2c2ef070d3f76679936c9fb73f6c2c38589155d3f6e56d858f19592636231898c9faf3f5c2c3858915593f5e56c858f19553f46092817295832b042c78c969a7b10542e48d3c9f9f06e41324fbda6ea1cec3de91f31f7711fc7804fb98b1e1cea69ecd3d08953ed60d581c69f67051c24a4fb1837a26ba7d7c62f0c6633627d6c1b91d513eae3008dd69dff18cc77f4ec18ce23b0248ac9150b6e170c42e4f998bfe3ac27c5d3751f1348043df85c7284d3e1e2de93f88f73162c3dc4f858b163ac27bfd1e723da0d3c7c5486990d2188a7bed32b22d93dde25984ab19293dd60df81bd13513dce7b984af095632827b9ccd1096632627b8cba3187e0aa466d4f6b8c2e14942f44f69837e06f44d84f59965612bc5a1414180d605027abc5ed0df93d56340935a922b17b448a4f539ea612ac2598c9a97432e9c2558ba09ea7328c2578cd29e9f0fc427e4f49837e269a7a1c1bb13792b3656681b9146d28c60dc8a309dc31614770499388c6264a79fc2a923e21f643de84f723e6196a79eccdf096632a279dc05700a6112a79cccb9095e324279ac5870b0a322a3f8c7f104013cc61c483d707c609da797cab109562aca784c5851e113b8e2f98ee29e5b17cc3d24f258b123c92795c5871e493c9e2c2845926c13c9674a92931e013c8e2c687a49e434c3c3c94f1d837e06f44cf4f1b88163c66264926a9e2f489c9b04439822a10e26d7c1151b5d1fc629087f09e1f0dbc4334f0d861610da785c4ad096a326a784c519037a14ca782c057065d246648c8e949e0717fc6eb4f018b26180c32b4eff882e3b1a2a7c2570a9d3bde18690f69deb06ec9004ef38b0e3b2a776c40509f5324e25684b50962324a775c4ad0962334a773c1150e953b9604e8d189dc706fc6e44ee18b122a3276ed3f922d923062f988c09db706e4512443fa60610fa76cc1bd13653b4e25a87b29da3145c2ff92009d9f095c303869894af16142c48a569d9b12fc4e54aeb8bfe2baa765c62f0bfa375a20cc19508313b2630b82889d8f17c49654dbb9b7647c2762c1b904d53b0e5ab859316a13b0630486669d7f0bec6f483869d770fb4759c5910b653ac62f6861e9d5f06fc754c25704c92aa62c28aa885f700cc01082fa9d2b14742c9857c994b16242c38a4e959f1ec43c780b095572b3c2c6858b15552b3e567858f19492aa62c48587155139ee088874a85f70bec17787f29cf3150c2b6832a8e974c143a54e1d8b0e161464e4dff8b0e16146534de987ae0f8c2d94ddd837a45b26edc3d7070d1d262c580aa887b1d2421e4dd78be6187a6ead107087d272617a83df070d271e4e389cd1392164c9434ba5974a47c466d4d05882e3412472c00911c9372631885190b0a371e91385329b77095ca1448dd859a195446e4d998c6a36626d7c8690c39369e3a783ff077d366630885e8864713141918eae9b2b1e8c3c793609b1b17b42f78b589afb19c43a94d57801223ba476c00911d9235600488d48fb30aa43ec48eb801223aa445c5ed0be6222a6a2c02f0062081c069874e940f033c0688a069a7f00c401081289a37027415287811a3534f608882669a6b095c1344d2b863e13ea693c11504cd19ee2fa867a9a4b04543104d1f8b0a39e268ccd190c45196630282a90cb1346e2fb809d054a132441e4d1989921efc3b38ea89a2b19dc3334d118c2a157a682c6310a3a17fc2a74cf98eda1e4a634c3e30482281e10380330e9d1d2e30e87bf0e3e1d9c3a5492385fe150a48ed4290c4524662fe8e7b0f45245e3df8622922b1e943d887bf2496341430e48db8c563c7a442c593267521b638e826490d320d43df4867882e4cfc2fe908890cb10ac2f44861882e39d4926843690b710ac86548438856043a41dc83b19c920f66d983be9077133466b4813804207323fec67f0a251fee2e686508ff3009406582068fef17d48b247f58a3a160e2c985828fe3069c2a147ed8a9a03ac05947e9a00210da2abc55723e11f6674a91f08fab415c831865520c11f462f685f1167d1f2e19283be8f87017c8ed47bb8c6242e23cbc00910ed1e062a082268ef710fc980826a8ecb002447047538c1219aa3a6cc0d0b26304a3a5c4390e931724133473b8c5e1cb62fe861e8dfb4dc431146f98bfa180457746f78c5e18c45b146f58a6a507a379c0571bfd02de06d80b6800f039400346d780ee4ea2365c30926910d060728340841f038c107408d80860232223c061088d1b262c293628d6317e49b5414b81f6052a350c4ab203d1a4e06f8d7c8d0f08d49c4468581d21f42330c0e70f95167e11b87c28b2b) (q (ReplayFast.packedGroup 6 0x132c90252178c5e48546288b15188e313461885f31e0212cc2c39274a42b04ac908cbc90b262f1a902c087229945be9ba8ed70f7a0aa48f98b771e022dd28a6d16f229a1d363a68c0ea2df45bc8c8c4b109662f828b7d16f232213f48b892038c5e17f4758837507e2161c5ed437586ea2faa8c8c7850f824dd48b8cc210b2630728b7c62f02562fec6108bdd23fe2fb219ed1f709e645bc8b890cb052e46448e9865507aa457c19e91b0a2e345c43829202a2df45bc90251d3a3a619548da516fa19645bc14b865507aa457c8d891b5067b45ec19e8f5aa40b432c382916f240746148e483418a9a0d0219ec54d03d60cf25d2c09d174a455c8f1c4cb23c547fe2c385f123db0fc49a051e3a3c6304a648c4b1096632428f3c3a307e2161c64151e3984a188c3e3878717de12cc27e83f117bd2e9627990cb17490cf6071833c974b324c8cb87bf21da2e946788c85199632bc674902d8b0e40b28f0d16b07f3461c7b391b9226e07ac1fc516b8caa46c48da917b1eb644ac07482310a9a07ac19e5135a19e46147b291b71a7244d2492d18722d63d9c86891b903d61fb607189248e8b19548af91b1236a1fb48bd435983e207ac7a042c38f821d148768c85195e0b0c1f88358a3bf11240b651d7854a08842fb824106e6081c06880331fea040c8eb832aa3b71864215825f0bd147168e28656a3af131c0b54c3b992630ec62351cba23e468a5a6c3ef124d2d2e5aa8b4b099a2d328e2c65916e213345b7465d8cba4a1c66a84cd19c146a65fd8bed060e2f728d2caf715ea0c1c57951a3990a0c1c665511f97de2474893830716490936311911f049a449a660c19121960b0264dc7bf0f8e1d9c3c38c6f043e319c6488f4f198131be6698c9b18de13f28cec09d256546468c8916fa23a466c3f08bfb0ece45ba8cdc65916f1447688e9374a32f1d9c8cacc09043e2ff261dd173187546468b89173231b2efc9ba87bf0ece087c5e042f384c20bca6fbd4091bed45a602a81289bef3d948db9185220645a407181ef034237da8c5c2a916f10d068b48f65230a47248e8803d03de0d028bccbfb180e2fb4608906917b945ce61f84cd188d45c66499170973b2f042578bbc97232e8c5c88b9d170e41a45d55171825630ec623511da23a1efc3b38b6d043e2dba8b7c21f180d459608381090bd1456e00488a6a2af12f424f514f88520bf25bdcea916f530ee6188c3f187641a4614514d825630428a5c91d19d12d368a58b4d02562c8c59f8b3320d22d2a5a6cb25169a2cd48348b40a2972d540958b56a28f114c2f45145946a076467051438c3a1efc38f8ea916e22dbc5bd886716d945065e18bc1177e219c5e6508f8986423a89fc0c9058a0a0a89ec09302dd44e621784a0a24f24745a0511f923a2d3288ec2a90f5543761528f398126088a785cf0b1e710df690f8e4d06fa488a86dc30b1e2d3bee86e8efb06a2436a88ccb07222f14649aa5111966a12bc5a651078012215a878c1f321e14406109821c867b0d4419e50fd86a21232878c36f0b0143be28c857ca1533ccc854915322be34e488950ed976a1872870c30d21c143a626e850ea1cf130c89042f985f20bf2872d0e5095a12bc64750e5996e12d464c50e18616316a86fc30926453a7633a84c31d3a199a86cc4cd09fd435e34082d8a17f133485f50d58632494a869c68105b942e685c8aba9f0f3e1c299428b8a460a2a85dc58d217542c62f790b09deb14642c28ef4a18703a408050bf8d021ef48f99267054e486285ec7510a653e2e2fe858d037e3e2a85dc5ef037e1ec484ac78f249609ac13281110b8e425422550a78b0a429a85ccac5082e17b452e854f14d942de20283bea16b16342c28ad8959312c42668ac926e6196a858c1bf1d2142be33986688ea31e443a850ad8ce64eaa6cacd950afd427e84f86228a9f18042a74ab78b1a161455b50a78c3a427e8ff93129a9b35343c54eeb9dd6330250bca17095e28b284ec09b01e9349e12b8d269db306fc76c4f49837a3d2265cc4b1095632e276cced914b9426e28b93b298df0fc4637509585fe14e2848c4b11e5d423627c91b4a117164c547457f8a3215fa78bc6311e2d317e25884ab18bd24b60dd892ca1130c2c10f5085837e4fe49895083a4b64634133508183b2154a83fc371073d41f61858b1895572aa45554dc98bde3722835c01f005e41aa83dc16d02de013409445cb8a3a172a831c25720c541e60688412a0eb16442658ec0a0e717b439d507187c20e227decfbd123141b61b782ff077141ae094816ca0d30c1c1f89259043d41962e48fcea0c704549818e3088330fc420c5061897a448282ec3071d8d416e02b9279065541562649120a0a712cc2588b26a0a31e943f08656a09f18bc3188cf0a09b0f841c3504b83722472824c4b30e75411e0a3816ca08b0454718470983461a343849388a0872b0439d503b8ee62b2281bc4cb0cd532c6553873a9927324c658502d882e0dc4815c30707e210dc1cf87570ed54006300900094c329842c7858714d129865c7858914c14006800821e994b0c1c10f4b31a4861872551caa30b1e161c55b4aa3991a16245514a59994a2cc452c5029882e1e9a813c01f00660caa635c7670f4a18cc2e0863118d610da658ccb1096612ac6434cb1991212bc658415382a62b027d7c6311f5d) (ReplayFast.packedGroup 6 0x404e31187bf0ece04ac809903397e6087c5ff5013899a3bae9fe8bf09d873ebc65c8eeb19e23b0c6654eeb8bda188c80987be997332e477550138ece10dc3d285891991394e72980a704120b0c8098051201a027c18d85410a7a01fc2fb915b251a2b72809c63f24e216ca806c0bf017a0b12729ce53014d3b0e2c48ec69ca7014403f892704aa394c18d89a70f2e23b48258ce29ca7179c02882ff010e40cc265914d23c537de132871d175b47cc8b88bac9a632c0c0dc89f29a0b08247ed85ed0c461efc3e387870dee2b340dc8c9109fa0fc450f46f78dee3b0c64887a49983113422981aa95bb269c0d8803510cb186443241838bda3412053c0a70a7a15040c1910905de0ebc50980c11ac2284c05f80bd15b60a5c16290b895b7284c05d805100fe2b5e4d386b095ab10ec0954acb976a187a4d3c25d1bed267e065913e888316b466986508307029c1618adb0b66192433f818286b3216c93086b085870144698418395b6029c89385410a7a17dc16183b321420c6c2d9863f220e014417f807f08f60d648a5818302b6110420a8145052e18642f4810b24c111065419105087729f42c98a7e8307452c23d813707661324883805100fe1c1421d8349089e115406980d1078217a416281830296110412e813115ae19548e991b3234243ec862822b01d601f408d4441806a03c412f813115ae19548e991b31eb64684862822b201910ee264847b0e0a441c02882ff00fe10ec8098441006a0914160825d074124967ad91b101d6017487e414ba206052c8674441823e10ac81e810e887705b46608111082a2a0421d8a7486b301fc229844d0bd20d640ad810b028a00d412e829686b3132c09b84c91ca61c1449286bd01a60b14220803504be0d62492c4cb026e063c9df8035088309741acd0a902622b5c1ac8acb22de26c2161cadb014e150429e80510bee284c88580c10b660d7c31f8647124a0c744928a13017e02f416280c100a21124220816d0586455c8fb93bf0bd217ec4cf9423226a42a41ac89a9099a269a4cfcfaf15ba3f6c7a98eb08587441c03f84cb09e6114c23181570bd20a7c01a825d21520d644cf89b1058626ca492ca13017e02f4162805122160cac91f82f115aa455c8fb892502d92b668658296924b48fc83d813703ba24943c24ad589961e16541878519462b642c98ad49597422c54847858c5e04ac56c8aad15aa2eb45658fd70a3a180c3c2935295b7029c88391270a8214f4028807f0bee16b42d791ab013e1324850831b15b61ff435a8469053e42e6854835913392b6e02891ab013e132485c80d301a20fa416281030ca2059456d51c981e64e1a882ca810bfa04ac30e87bf0ece29e484884cd086e2ac256dd3b515b542e69da80512356027c26485ab019e090c081865102c2059435e8adba20e014403f9105006a4f0c81e81b095af3ebc56e8adb15ae147485c510590b644128d5c0bf018216aa893c5410a7a029c0288203017e090404f83b3214216cc324867f0406034c1af85410bee080c05f823f0482034c067820500a2027c1d984c9005e449c8a591f708f604dc3828341124b060c854892506b20f548b589b2a297109c8ab5127820613cc2138453035d2b0e56584cd1585441614b814508f5029e2a080a6a1a3161c77f503386560bb48654df784be00d2677c3db0825339e15489e099c700244184cd3a4e2040a098d1052356461c8dc813121a131766338c771906321462e8b250be212c42c38e90975b195c3018c1c974b161c39047bb80c240ca3c2c7e70f0e47cc25984fd07e20e4c63285f10f9d1a768a58b568c5b2fbc64881db224e1a7409783f98b7610da0edccf1190a413c8ff8cca825f187448e87c7164a1e1c7a740a7813a0a9402882ff00fe021c2fb91d7025e0dbc89d910905de131c7f3838b019a034c06883c107c20f5c31b8421058a1284847815b02ae00d411081f3035e17ec231829f226a42a4053916b07f21f52053c1db0c3a1efc3aa929117de029c6738ce30a3a161c2c040a78966479c05341db99e232bc6778ce916ca14742c384b30be61eea097c2a50bee04bc0ed908f07d70a7c24342c38bfa18743de87c723e61e1c2a4895316d62dc45b481fd832a12cc8e441db854a08843fc8cd3063a131c0978051013a475c04982ff00fe17dc29e81db01a607f411f83490826109401a810308924efc358829f0bd2114c89a90a90586474c3ea83c723c1076e15284c7012602741f585b11b66104c08180d107b6076a1f5c2a5044216cc1f5862c8e8b473c8ea83cf1bed0fae31f8207035a1fe4049807f0d62107c160829d255e112422a84530faa0fac1a080d523a605d41e387850caa1d1403e91b28f0b24947b3813b21a118b610382ff0c7e06b404e86b1083e4abc161c29d0582114c5e691571ea618b4161878517be2fbc8e483f1059a46d2316cbad174a18b28e4c3f10a050d068c291c906824752669c12f00a2027415285f7065600cc110847b040e423c11f8102988b132c8ab412f854a04bc1104c43988a164c621433d994645e2097c051013a0cf40698207006604ba19ec4630679328e9ba812b0f8e1e1c1ba874d0966480c27e4ba599ce328c1b88cd2867b014404e91d701260a9417f85f7065648fc01982ed05e2081c0678229047e040c84784130b66191c5d2833d22ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x123627c82cd23b23db41a791dc85ef0b3484641f79faa3c7a0edc0a70ac217dc10482a5013a0bdc0ed84c30cfe423c2ee86370a860e2c10d844104de040c05a85b30e7a0b041158dd30af209b437f8707034a167c99681f683b7076c29082f70132027403f848d085e00d46ab88eb0eca1e5c00488ed11be23942c384b11d9512360ed853f0919137e91490110069123617b81db0a42175c2f182a50ac2088410380cf01a613cc1a4845a885f12f421741db814e150c10d81c305ee0264049809d054a158403f85f70b96137c0ed8dd3276a4edc2d9842b0919137e31b84bd0ca216b426f442f885e055c56e904d0949137e25e8637084e17a456e861909ca456c5ae41db84360264049809d054a324c1c581b300fe076c50284df085600d44758797001223b477988de89bf01fc26f84410c3e23b401a86bd10b621946778d688c3f137c65184cb0c3e175422d461f8bd236cc30c82c1052e187c8e986551eb646848d9917b280e15e40f78a0e89bf01fc32081670bd2186414b901f09be00d20edcc9300fe021c6ab8c5d03b62fbc56b80350b92188c31684cb10b61af614b84de8c5b1f1c3c387bf0ee6324c64d8c6f060e123c1b88cc88b97029c2a181c303660bdc04c809d0ac2021c12a862d066a27241a483e52296172a316c6bd0c592b7625e915709420e1c0ab92288d7b12f412a85e100fe40fc27284e9070e1af40ab80350f2e2474476462d810e095464981db140a01fc31688ed134e0b0414b918b235246ba316c5db0bce380c65142f7854a17dc31682f7211e121c2618031085b0a7c14b85d527261c1217bc62d0a3e029c049809d054a15842fb8add085a0bdc31484410b66123631f84550bd110b62fb80a70ac2147c2a181b3043618b456e802701260a9403f848d0c6e10b432885e905fa16b41c1861916bb0b0412280d509d213460aa84a0891b2b7404e82a5091a10a4649803105fa0dbc1c480d301a20f041f183d71bd20b148fb907b0c7e04dc2f484d115ae281430c8b43852e462c8b891b895af324c62e8cdb17de332c674902d19e113462de8c930c461ef48f98ad7140a134465149258a9a38d2268c619052e450c8e291d3142208c432a892509a22d0a56bc5bd0c32450c582448d8852021c152809d15ba172c0318c9303b6281401882fd0712034c06883c107c60f5c6f482c523ee41ec63b863f026e0a5c2f485fb15ae462c8dc90fb1eb646d456d823102ee501c072848c95af324c04381db140a188c3de91f315ae471256ec09d0c82316c8a784551bc918b628f80a70a8606cc0188033054a15842fb85e70bc20954130908f0c5a2b72442cc2918a22214626462da276027404390cb06de132c640862d1bee2d845ae8f2b166518b634e8bef234618b2640c91d19462d5c88f862c98ef44ec1c483e12195316e32384bd169337a41c44add854a178484782550bce027404382fd066a172c22891568cbb45c432e45cb9926076c56b85ca95b745c49ba8ca30f92195467f4ad7a2e22474651874d14232d242668593168d172e2e591a9049b09345084a05977e2eec5e18bc1179240b45de45cb9f5e28145088ce51696338465f90190be6180c2e54a11923a2bea502c24d1696099450287230e8e0d541f88bec849b04ac48e84cd15f1076e34e8bef239609340ed483180124f7441849ff942228d41f88a1c93fb27fc26689fc814f15840534a0598ca320462d90d118d9277e30b89a70bd124de5928dbb17111d5631187bf0e3e2dec582461f8bfa187409587bd099647cc8a591c48b6b249c14b44df88f6047c0a2434198ce320c63f8c77164a12c431885891e063212101ccc12295032e65c8ec30b6a16ec0658ccb082e336a065cfaf0c46187c3df85890ece332410f8cd8814f029c10482c3040619fc2d985910986150429e805100fe17dc66987fd09960fa426f812b068246ac2d5809f0196090c18d8add052e4f746358ce713bd0d0626180a704120b0c3fe83e900a201fc1028241004a0d0226fc0a704120b0c101867f0b6601442fb8cd30a8214f403f8d5709be46ac04f831b15ba0a5c9ee89f489bf355c26180a704120b0c02887fd07d201fc1028241068300cc22e832b012a137c06a42038a8214f4053820905fe021c101836f22120bbc1d78a130182358456b829727ba27d43178463068224dc51a89cb140a284450e85f30b1e12cc20c4341a6ea1efc3aa834095af082456d434193ca27ac2c784b30745080e2a080a715ae0b0414b93dd13ea080c63582f199ce273a101c0a705e20c841048a13017e080a178cad7052e0b042a080a705fe0d041788c6b1ca7394c854d18b1795394e85084cb0caa452c72950a1a2de4852635d1a10416457a178cc2508f608241608103052e014417f82f10656132463592d502b60512635cbb50c3a465c3df42f1976a18743df85ed0a8214f42fb803300620c6c17882611fb617a49ee8453145628dc8a584b118d50d0656b82970a8214f4053820905860bfc9ee89f3041208140d68033052e4f744fa82c1020617dc1a0914b084e451a1a0c2c11ca6164410180cf01a60d2427983410caa0f548b5915e9ca744748c64ad79ca601fc02880a704120c8450980bb0a7a0c74806810315ad422e2109156a0973b1c81ec58918413bae26693fd196b32d42c98cb28f4f19543a687a71dd5) (ReplayFast.packedGroup 6 0x26c2f385e104aa06a42258651038e04440ad8125024216c42d6809d053e09844cf803505ee3ebc1268f53179a1a745f7841916ca321467889970be60cf220cc5ed123a2d8c5928951067b161c20c424d9f5e131c2258111049a3dcc19e8c51162a30c42f98ba504d10cf67d784c70896049408881f705ea10b419e84511d16473c8e091d1072232aa19ecf7310760cf42668195131910b656d9136867b2d5419e8ca0849b188c65187bf0e3e09a42f6824d14223d645a98b2b0b0e1cea17bc4a10996114417b869d17de12cc097904f16ca33c419ec587201504be259891d16be04ba17bcca3110a07de4b48c1117ba06540fb41db898e01fc2a185e30a3e14842258125024e048414f88310069026e053803703b602742aa814b0ac217dc29f842d098e11040d9841f08c60bdc225829f0222121c6d985e908a6115489a848d067a026a246d0ed0f7e1c7c13584e5179a24dc5ab848d03ed13968e985b52676139458345b58caa28447ad9407163d155626385f70c6e1084225815b094a128422983e127360e1a0edc5f7014e00dc02781c70ac2052c29081db085b0b0417bc46307d61ac20edc2f7184a0bdc02781c703b6131c2208463053e121c3588cc1226a0cf65a1917285ef013c0e381db098e06cc17b841f08960444434873d162d0bde26393750f7e1c7c20f846308960a7c08884870d6242841358af109ca195450884f714a9076e26386370842112c0ad8cc10941052e01b84c7014e05942aa409b99d2321462a82f703ed023e61d8c931ee20aa45d584cd172100de0c880370986076c05385610bee023c2a185dd0bca147c847816102ca026c7d7833d085a052c7eb90e50b6a172e5d687ce8b6b19fc265935b0b5e374c234829f21ca3f5c0c885cb0f9e47cc8b89287267631f20a5c5b50b5e374c302814b02551816234829f0b96052c3d545cb89960a9c32a87d526763d9c89b813f12b1052e0a5843a8b6b1ff4265846921423b5c14f82a720cd10b62048e5724461ff219ec42d0ffa488c1dc833c885b102419ecc251fb63c2c7d786fd032317cc3e8414b8bda0dd42c7873b096a12bc5f8409b8bc6130c849408f806e130c0ed85f7009e071c01781a9011e026c3218cc10ff9026e261908f085a121a047c409221500de01b86bd03b6029c2b085f70136052c04a819106fe44ec02781c7273e456c04784270679167e12185aa89ef4dd443487bd23e6092c4e3433d897a18dc03f84a102c219442d68203a1962d720c8c4270321052e02781c70c6e027c06083870405026e053856103b6456c01b86bd00fe150c290809b0295064625e8637094a0ee40b08db28297052c2eb84bd26b2132c3c292171946043e12589f28137026c01a81570bca178c23d811f021d052e5418bcd049627d2047c637198100de0a58095099200dc02786bd03b6029c2b085f7038e0cf4047813106de0ee41ff8191054e11fc5498c3f162a311c6288c4d095617cc93b447fa4221eaa0c8c5af032104c68a0859e811f0cf402781c7035200bc9cf8095099204c42d783ab07fe16d402781c7005e4e7c27b91f7054e023c5fd8cd1058209b432f82a708fd13de160826d0cbe0a9c0c5808f17f6334423fcfaf08fe2b0c5fd85f10cba1f843d285890496290223fd17122a2467c7c687af21d5023e2f693751dae1eac3e48733059e11fc04785cb0e7613dc3a645cb8b1210ea23fd3750f921ccc16787ab1dae17b42e5873b08fe13dc66645cb8f5615cc98e843a8b6b16bc02781c7032300949cf807f032104c626483b922761d3c91180d301a20f8c16291f70b661924098907a848b18148604191848a040c06a8db302c2064219ecfaf19721fcc2e5414b806e013c35e81db014e1584885809f017e02f4060900d23561fc41a484f30b66191c32481c7005e06a48fb906b11ca04c609b8927052e052c09885b523a500de01b874509920cf23a2cc931409137e4fe81b9204a2a2a01bc8eb014e150c29086bd03b615842948745006e0cf62fb80a70a86177404d85210d7a158403f833d1b6605840b285e50bc6043c26f433d8bae178c48c4037992614a4053856103b61af42a1852111d61d142f285dd0bc617dc492833d1b6616c40b08036867b16cc324833c8cbf063c27980d305890cf6507833d0cbd283e06080d1013e007402691f702d9197e1a4865e867b324c265833c924b324c53047458bca178c32384a90992058c01b45b5878e195489591af22f646c47ad80e9124900de1c5820514c216cc076910b082633bc6e9803701a603441628a0f0b6a2b643a245b58caa16d48d991a127ba31ac8af8579046e33da530c59114c2034c06882c5141d29862c885ab0486283e7d78a0f1fae2d2c2f987cf23e6249c8cd4a0f924e1392475c0a70a86148435e81db0ac217dc2ee85e50bae239426485e311d624661dc913b2446116a475cd5700fe239404d8035099236cc0b08165021d239665c8faf1fb63d5c6124865a6ea1efc3b984e510ca092c4e789eb13d22b244f34865855219545b78b6d20522dc23f9c9f504962a0a39ec9cd049629720c8ccc103211af60ed80a70fe518b685084cb22ae0dbc90893750f7e4a445378bc7179215f628e85890af9187e1548a6116ee24645ba45cb98a62a5462a8c4f0b123e622cfca9322e631447928c4c89cb17f49ba91f52389)) (q (ReplayFast.packedGroup 6 0x1f2c29e8744840704ac2f682030e7613f42c483ed17f2301478783ba840712ac2588cb4818f0a1c8a5828702620d04128856122b6111c01b836f22760dfc06383bf0b5e102c2be84410cba4c5421382028883150c22085e3219515f631187bf0e3e15540d9842721961f522aac5430bae4d62063c341050e0dfc2b0913b05f60dbc223873d262a18dc098825122b600dc2fb8325074e14f42a08035018e1d14220c6230f7e4a4416090a1052e1554154865516ee15f45ba40c7818e19242d9859106e61eac26f89a70361031e31b838f08821d1456a86230f7e1c7c16082970faa474c06384df8552297a063cad50c461f2439982cf0f563fbc8d8817d0462010c03180c6850f04c41a082510ac2111c01b84df077a0eec17f92130d7a177c0a382870c461ef48f987ab24ce092c3a684cd13d11af631187bf0ece2b5453b821f099a2aca2efc24d0bbe105486588648bbf188c3de91f30f7e1dcc3b390130f4e499c1258eeb13d50a1e1538e530c3211ec86585e70bbe0a1a126c24d14f1137e1a08447006e0bec3a780d11bd219240b7847fa3ee041407a4131868209442b08447006e04c423f914b0996485223fc2510ac248542658561227600dc1288447068204c421390cb0fe629bc4f081b915e104c631187bf0ece1c7c2b0813106de0ef41dd82ff07da1af426f921508fe099432a85c92025137e31187c70f0e137c0958ad5188606e427e84b113f51af6585821f1619052e081814b0dc50d062b0819b0d7a1e6c7ed8a8306821e1431187bf0bda1bda3e8c9e5096a279a3cdc6bd033615843cd46bd84a2066c2b08447006e0bec3748de90c921af47ed8b0502e60444434891519222b3235ec16f209a1af43e8873d13920dbc24e88e5036605cc088843b2196187a21dc7ab09ee10ea472c5430a4248a40b9812308f51f463e8832a910b2aec10f8ac490770bfc8ca47f395e236ec5b347d594923aa452f47d180aa05ca3d6cb05150627d40dc8b7a8def1bdc6828bef1d2212d45fe479b99461e16265914a8e8b269c389473d82ae44e2389c42726d11bbe328939502dd1ba617d83868d7b1af421391571392432a35ec4270c59066e649819a8d3b279c7628af68cbf02f483c4447898e130c26484bd0952066e2b088e50322066c3028ca30caa111a302cfd717f646a477f8c068aab3fbc109915e883331b466a8a2f196e32645d1830703b24622128c0370bee0a8c34082510986423c0b78173147e0b62128c03704a21a042638418816b0bec3a740afa51a02bc10680b4883317dc151855484a31a0415180370bee106412886510c0a4b1c16c465d834e0812302c2a302de05cc0ed87ac888f111c6584251806e094423d82a304461a0416c8551051e39cc2efc14302d10cf620985b28587062c8fb4251899212f425484190d020a8c01b81910b6a177c915856104a20b5c153833c84a3064426484bd09520a3c16182510135177e20c85b5097a1a04151803702d247dc0c582d88b6b00bc73644198d020a8c01b85f708321556328816f02e628fc08144e585de00d2223c447025512361778542867b13940cdc191067a0644246819a883300dc20c82a3044e12f42648191095213967d78fdb0dfa026e665809b19d1123676b8447899a410a216c01f006639e220cc0370546089c161c4c9032212a419e84a9097a13240cd819105861cec0a38aa314b239ec0b4433d99623042161c19103364dd439d87bf154640ec560419b8336301a0a4ccbf19420c1c63a40a7879a37ba04dccf1190a32bc8168cda806f00dc34082a30bee026c26386510bba029c2a181030dc6131c151814b0832076c8ef40a78136117401b86810bee0a8c04d84c70ca2121c05381490bbe131c0ad85410895052636e86370baa177c263814d0e0a05dc2cd85610b3e0fbc70940a78d0217dc15184c70206194204dc0370546026c2b081490986132419e8051065600cc20c82c3014e284a19ec5610d02150c19e82dc88331a0411087a105b10cf686b85e30d020cf42d980ed082633bc31480d301a2432c164433d8b3e090c06882c905c70a3c23d42519fb63ebc565424d887629dc266812a833713348bc41498d020a8c165807f0bee19442ee8535090e1b8c2a1910902061b749a1814902da05340bb86d301f6077427a819b0dd21bbc964871902a21c5c0a582090126094435a8e4682974a347fc414982064ac40ed923f013a08147fc409b806e1a0415182cb0bee013c9cf809b0986423c2a086dd090e02d42b0824d00f6056c0a6817702860a6c915802f038e1b4c104805f05b208ac9a1859b056226b204dc541006e1a0415185f70136059c3288487028611ea04dc561006e1a0415185f70136093432084c90296024c2a882d90a7e0b8c0a4829a85c70b8c2a8828f0592034420985ab04ed0bde3b38bfd18122f7c6678bee85c7034c121841304ed09369cf804f0d020a8c16585f70ca218dc38180b50da2012412681c704120274798810304de08ac17186ff02da4d0c958825101e2111c389424d854605b40edc02f2562040a04dc561006e1a04151920d0296154404d847a8297013c04f910b014f46ac13b409b809e1a0403f828f0136027c0e182d9085210ac3cd8034813702fc05e82c905b100de04d845d006d026e01b84c7014e158403f85f70296076c0d9804f273e) (q (ReplayFast.packedGroup 6 0x131c04d822305064b347fa40cb898e3f4414f409ba2b6031c01b82a505f6089c0e18251052e023c6e181c50366131c2fb8425089604440908125006a0984243851f0ca217a42d885ad08aa114c1608297226a026c0fb8bca81370b0487687bf0e3e09ac3aa91d315e64ceca0386551eb5023e2b080c7054a094401b808f053e032c1138487054a132404d40cb811e031c152803709ee089c0b9816f020a48aa047c037018e023c22381c309920a942fb82f681371504065408f8bee00dc06382a509ee047c11381c50446069c041812f04a2081c06780d3047e090429f8541011e309421388ed0136080c9ae816f0382114417e409b884e23b414b809b02de11440e081572011026e8d48286811f123404d84f3011e249c0b7825f23ed023e1608297011e0a1c20c91b7099a052217cd2d7085e00d2097c12f0992031c15280370bee135c0e182f78446081c06782fb077e16c4377411fa11e38e40b78637023e0b0c081412f818e00dc15284f7044e070c0e281b304a217dc29f85410446081c067812f0cfe1bba097c2a50446081c120823f01a6033c05f87f9010607cc19e84130c7e04bc14182f7084e0dd496a915702ae098417c803486eb109c1c3803104c217a42298ea50eaa0dbc31187bf2522172c48e82570b8e2ddc2c18b7485ef2ed431187bd23e61efc1c48c9309e60bdc1438a05194647148e98655073a0dd2097c29702de249c12a825f23ee4d742658ca317de04bc60945cb8382469414344f78986191c06382a5006e135c0e1833c885b148421644d7818e00dc223c2a5044d0cf61118207017e034c120833c85f7031c15280370f01093626b8ea4819717dc41e40c78ac2031c33f8447006e032c204921f1bd2393426b87fc8197031c06584e51fb619fc75f8c251bf617b412691110df909365f78c1f181212bc781410f884212940ae844a8197031c33f8ebf01962a046fd8c0717da12bc12640cb84a2031c33f8ebf0196043c6fd85cb0bda1af45ce873a821f2b54265908b0bda29fc53b8a7314fa161c7de40cb818e19fc0658ebf1bf502be05786cc8197032c12882fb032213dc08785cb84961bda087c6bd021e1cea065c0cb05f7439430240cb818e094433f8ebf1bf617b42e580cb05f6092c3e845cb8bfa18743df876714ea087c53b457d88d20a7a2aac409243513de53a8a73060e29c217dc73b0b1e2bd42c793750f7e1c7c5f085cb0fd20992065c0cb021f2efc25a8bbc81974dd43df871f0e76163c6158b0913f21fa47e740c784a2032c6ab80c7088e00dc2aa84f7077a0efc04282fb07ae102c6d3842108960c8c090810e89ef13dc61245558196031c612832109ef3f6c27285ed17de1bf42598c1289cb18c461144df8c663022065c561019510ee2c7858917d50d6625584b317c5032e063844704a200dc0658321077a0efc04282fb07ae102c6d3842108960c8c0908125053e043c01281c71061043e2fb80350a42150c10185af0cba2d72065c25101962a040878bca849b18bc6108b0317da301c2f9837109c9032e06580c7088e093497f842108960444090812708760d6426f908b099604ac2f6862f0af9137e8ad85f706de0bec01a85210a86080c0d9861f09ed0d6622380cb018e094412684210896049c09092ff0c6e456c26f82fb1392413401a862d0a420d6226fd08b0996485a21dc4470196031c128824d0842112c093812102224bfc8ad85f715aa132c84582fb006a14842a18203036618b426f843a819718bc06382ff0aaa2a047eb872d17ba30445818bed07e21a742f984b306de1e94065908a8e5b18bc6108c1117da301c1b8869c8aab031c2aa824d2116132c651457d86ea1d342c784b30e5909362be824c8def17b44f889ef13d216247de457d994617b42be8aa7181e2ffc7de8c0c8afb15f42668be28d7b163c2c48c2e8aab031c22380371fce37a432485548d3b2f745818bed07e217cc2c784b31fb9177e0dc89ea8b972bd40dc89e48afb17b42c790488aab11240b9449d824e05ca065c4cb2071031e0638c250196031c8278447006e158424e83bd06de2a040c88bfb182212c4272cc210b121f3c3bf8e9518391276063904f05fe2a04698819117f63044258904b0b9212741328b02893b1c9481e863c8197031c0658c24833719240b940cb818e1584065819b091a3f5c0c8904f2296132c2e5448d891a32fc2598c8e891b12c425a8ca08197031c1288447006e0bec37489c90716413406980d107c60f5c16285b30c9205bc24e80cb20b646a456c828681970bec1c58447209a15842aa8037088e1ba41f183d70b66192429e80cb02e511061f884b120560e7c2e08cf286833fac8ae4287a35e470432a91c28197150c02a80ca8263021427240cb891a39e2063c447006e17dc311915b0f7e1c7c3b38341018e032c09883bd06360c9429e92d704061eb2098c6230f7e1c7c3b38341018e032c3e3878722b6111c01b8a8302621eb41438c12840718dc3a241318c461efc38f80c70ac21d9c1a080cb2276109c86587ac8197111c01b8131077a0bfc06588848263111c01b82fb1076369a063c3410c461f1c3c387bf0e3e15848ad8447006e04c406384cb02562b548b7874d04060a1c1dd83ed09fa12c45fb859317f10a1e265808505f6070414383ed09fa12c40b481110d390a1e31b85f7077e) (ReplayFast.packedGroup 6 0x3e3a56ec17d1f25079600881e481cb05ec117878880e303940384adb80f6408256cc1ef1d712b5e75c850b81d608ec0f783510a152b56152809302e50abe33980d505ee0abc6df4ac18c622b02557c58d0b162aba566cbc505522dca565cbc705522dd2564c455089e17a2563d0a918492b168f88bb289d313a4268c4bd09a12b0e339889a958318cc6024abb89920ee2551c55f0ae12a5602b8330921301442fb85f905de2422549c13d1bcd2a2e0bf8d7a94df17d414b8d2894cb0bbc1974a618dc210bc523c013067528c65738a65037e2e9a517c4171ffe123a4dcc9b91e3a28020e7c32f0066073a508c01f00660cba487c5850b1a21aa43ec88110fa12ac9888882920b131419081528d83130c36048f98c6622e247bc90511f212ac47b4905895e12cc487487d910212bc43e48f380fe020c681412f825e241425788f2941f44ac09e90c4818b04ec82b40c3818a030c41682be940b112419749fd806600c413049ef898e0a8c27249e18c76227a360c6350d81271e31b8c04935b139c6c3499f861a13821bdd38f06f526364c68b3e932f0d44708498d861a2cca4a8c58b0ea524de4e18b4f03762952385c0570e160cba492c1ef1bc124667ba8a31158d0e962c583a5268e14ea486c5c704c923462c688d092130ebc198442581ca1092477c5851e2d23ae2778dbe91d3185c14648e58c0e420246fc5f9054a495246bc1bb0db123560d7820091a306fc3a948b5a1ee3f82453c01f1b55227e0de875291371844278866a910b0174442489381c6224a321c6430442052a449c0e701d63ca2442c05f00c63bf23f1c17f02ee3bc2166c2cd045e1f8a439c5f90c6e12e43284865899a235a42ec04101b602242c782e890af03cc0bc8ffa9083193c111483d94f620ee52481bd133920be25684170a320c3405883711a99116622c86c8901310246f1450b87a6142a361c17b01d21b0a3fcc241040d1fce33b82030cd51fbe51d89cb037e26c23f4c1b903762d623efc7df15d206e453347df837a06ec52347d1807a1f42002c1ef00090ce603183390f11054607d81508fab0a8c0b747d183e201b23e5c03900dd1eb61b7849e8f0b00743c247a780ae00d418e81ce8f3701ec03c8fc08f0b00c419642f3806600c41794781854a439a00ac00f002a1f7a3aac3d5079213f213ec05f00c209f21dbc4b9076d1d4e3a985b91f0d1d4e7c4861c8a9f17cc2a741cf80ae073a3a6c5ef258216e42db8dc68e8b17fc2c986568e7f18dc830473d87c20e122d6c5190f221e7c2d685328e770a8486b472d80ae04c2380c4e722951bf6675858b19551bde02e93c08ddf061c41f46cd87960b9c19d46bd856a0a6a30ac2a7206d17ee0718070859f150c40b429989663e12055c82f015640c409e901a815704ec09f90a480b712c43a54027804e182c46540278156008c00c861b004e016c40488d50c32117c14c941080b702ac013846d11a9009e30a88bb0012009c16785fb00b611b436645fb9022133444f42cf8c3217ec45d861d0f921ccc30d80ab026e065492d82991e3e446c84c81ef2801009e25e88bb0012009c0ca880308da229a013c6151176002401384b1059e186444d845f11310b3e30a88bb004e12c400487d90c2223bc22f890c80b7184423688ee804f17ec45d861d0f921ccc3e387870a0603ac02d82cf045e06241e385d909961fbc24f8009019a009c080838f070d1a7625987a48c2b02ac45186190c2217ec30e87bd23e6224c2a488d0802f0f4c0d080168177131c92340ab8d3a02ac305845f11d902ae34e8615001202ac22f88e88157186434e86bd001217ec22f889904ae02ac05d88390222217205dc69d0c161844445800908be23bc45d85cd0a6a033405d841311be12cc7dc885705421a0413b86510b2212e409586cd899a238a055c61108be182c2e680ab004e006401b832c81570bfc00485350642131447380ab0b1a35d442b46bd88be1e5a34ec60b119621cc45d861900121a7444c889b08da12c477388008d3b17ec45d861d0f7e0024305888b0c22185430c82570d3a0a8c35e88b50c661b3423688e1006e105c84d88e68d9b1efc3b390bf121a411440f46bd8546173429a84bd1d6d1a7630e87bf0e3e002448488e908da349c40c465b8c220194316c42709ce116a2ebc5e50bae0a2230fcf410a9a3d7a302d1e900e1172e2c2878d252245b42d6c4f7036607cc1104215842a150a003c3c5000d160e09c8db6814f132c053457f813a39ba289c58521dd13de2c2857e89cb18d47f944e18b0a4d82046c0dd0119135e06d8d8085f719c417d424d896e0932252c4bd0e79123631784e488a717cc6c6442f80be1cfa00bc54d1082005a212c353007e01ba002c7010d5201b400281e4883304f40038351245a1edc00980031c59046e03c811a873b17bc791437f8be237521bac5ef25690be626182f90cea1374289433d895e1ec217dc6090cce090c3a942f98b5e33f217bc5a71d310a1e1bf849e84a313846df420385720adc06a41f7899a196a0e2c05100aa05a20a9c07f010a0ef20a4d00f1eb104be25684b511ed026e25e809a823f12b477f40cf897a0be2065c7bf02a62a8a063c18f0589026e8ab84a51c36063406a408f87ae104a01bc561011e031c1528251006e17dc065809b090e423a04dc03704a2031c152808f0196)))) (q (q (ReplayFast.packedGroup 6 0x42cc09e8f4083c7145c0f14533837a14ca1fbc3c507ed14ce2f987b30c7a1e443928532927316340df878d0e3e14ce4868532920f12c46eb46f5913e278a1f7c6810015031e06389390b5e03ba1d0c4b31e9d031e121818f0cca0fbc06382a302e60b2437a85d3120e0a3c1d040c7848619940634419878a1062505c17903310fbe25e84c307dd24e6332818f04861ad404082c50faa4b4c25e89389413161486d47eb84062b0c17b4337866e1fac50c48d580aa34fc1974847810e08341a0484396321fb61868b1a8fd7282419b830714191afe02a86be866f0cdc50447db9b1e19aa3a0c1f11c290d8e1b186288e4305bc026816c8def01740f7822d25591a6e3d885bf0a6117ee2c5858719d9142e150887289b71844857442f89b6134219fc02f003a072a175c18f0e5109ce3c6871f26ce14ca0fdc67f23f907a633f915883cb162c2c28c9683c70c3405841e1854a05b20d2c3bf07760bbc3a7419b87ae0eac1c440a980ee08ac106928280e310842fe844b05fe3c9a00ac7211f59004618c81e6801b039c217400b85460b62002c6470335000e028813080032dec0388001001603bc0028fa11f2600447cf8f8f1d723e5400186a325b24b3c207913b0a8a07943db40059f1e0f3c1e6800c80073e4c7ca8f8f1d7204f400580ef000200447cf80d700da00540018f9d242615145ba800480233e3c1e983d1001b3e9c1758fa480033e547c78eb916aa2b6400580d7001a0b2c34d8ad90016035c75c806d1f060004054400d95b200347c780110bf602a67c787bb1d7100467c7800b01ae3ae403d807901523e5c7c8884725490036038800b01ae3ae402e8f8f1f360614006931b26ae4bd47ca8273034a00449cb40159d7200fc00a400d9f363e3c000800d00e2005435192cf1f2a069613981e280e3210c75c40158016035c75c8b1500d9002e005801503c23e7a005c1e91f460cfc00a8f9f00ca3e541168eb903de2d7400581a51f2e07ec7ce803f06a601c437b86a300fa00349678fa103c60f7c8fd8ad683f706947cb808303d23e8c19f80151f3e01947ca822d1d722d7402e800b05da07ec98d807d1f420f7c8fd80d51f3609045a780151f3e01f47d083df06bd07ee0d28f97010607a47d180151f3e0194005850b03f60d248fd80d51f3609045a741fb9f2a08b45ae8eb900ba0cfc00a8f9f07be3e8403e81ef2506082406981a51f2e35446a7844f08aa23520d2c1e91f460cfc00a8f9f1f2a08b475c81ef16ba017403d81a515b64aac98d85450e1a1bec0388f9d05da142c89d93b51f423e9c2bc81fa8a173ae47ca81ef03d23e8c37d80711f3a00541ae8f9e80e300fc1a9807083d33e0c0f48fa100fa00547cf83d9067e01947ca822d1d7207bc5ae800b0e822b6c28587ec8e833e541168b5d03d23e8403e8eb900ba0cfc00a8f9f03de15149098f9d007e1d02285c33f1f2a08b475c81ef16ba282c3ed41e9802a3e7c28585450fd63e6c19f8f95045a2d740f48f8e8fd700547cf83d9067e01947ca8b5d001647ec7cb8363227615145a181e188a20782285c36322750cfe00a8f9f00ca002c5a58fa7067e3e941e383cd1f463e841b092f90b4a44ea19fc33f002b00547c741e195ba3e9200ac5fb1f2a08b45ae81e11f4e0f4c00a41e196a60cd47ca822d1d7207bc5ae800b0a1607841a883c51f4e2d8c7cb8083048203547c785fb0fd62d825b1cf831f2a01ec1e28eb906a208b40f78b5d16c301746d14ad79f36282e1398f8e8e832c54956442f84624c6a0f0cf9f1f2a08b403181e107822b5c7d383e307d23e847d2807d05ce10bc56e92be8a9b05f494a42eb9f263ae47ca854d00161ebc69c826d05d63e6a2a6c2431f2a34e47cd40158a9a2b643a080150685210e0f78f948fdb3e6c8fd8f968bf705e47c944a184be210a245c74f070e12ec250442f86a23ae211dc1ef0bf508ce217833a80173ae4005834b0fda3e8c0f08b631f3e3e5406883531f3a0d7c22885450ab63e947d38f8f04662c5411d81e902363e6c0c58f9080171fb47d1800b078e3e945b1833f88a23e7a005c00b1d71075e11c81e880173e4c3f68fa303c23e540eb80790002002c7c8818b1f1e3e6c09e848b1c19075e7ca822d0fda3e8c0f081d71f2a05d40f7833e83c303a47c941d79d7215145b18f9f0fda3e8c7ca806102ea03440eb8b91069244ec1768fa100fa49f408041d79f2a08e40f081d71f362c545b08a0a97232d8c1b28f9e96c72d8c7c74b7d869a343a5b1c7ed1f463e4c1e280e908323ae23f6c7ed1d7108ce1e882331f3d1fb63f68f9b03163e4c7c791ef16c62dd691687b696c71fb47cd818f1f4a2c547c7818b23de3e4c0708b6316ea3e7c1198f9100f23e54030817516f60742119c3d5079a3e9c1198fa096f708b47ca4b758fda3e6c0c58f9100f2063c7d28f8f162a3e540ba83d10f752d8e1a583691f3a00fc2458e8684670bd411947ed9f1e2c547ca81ef1f2a05d43f64b61a54601ca5afc1af040d2d760738f928fa3038c3e84a0b83163e4c5058f8e96ab04f47c94b15962a3e4a5a5c3d307aa2d2c7cf4a0b94163e425a9c5af1f45067e0cf8132969f3e9c1e480eb0a8a08a47c781e91f292d2e2288fa483d3061402f827316964c6c9769357002207a25a5c00b001a2df25a1c07b034a2b649e24b178456082c1274b15827a) (ReplayFast.packedGroup 6 0x6f428b82571d9e21b2055cbd1042217d40558673168618d4907802317ae2f4c5388567095a16345ec87b10f1e12fc4f1468797ae2f74538858d0dea2bca108c21118c231943438a9911a22c6a297c52f12391a1e055865b8ce618d490785cd0c8f2e9499e8535834e105610387f9047e19a20b8c2a5013a15fc0b8836f1f650e4e2c68585153908460558bd717a62f74256821114e216348588af284232f4c2568417054a3b92055c0ab179d068e9448222819b0dc453040ab97ae2f4c5e8830d0b16047a032c30d06e220bc83a8a6080872dec48b402798ca438463d4025890a278a011c63117b500660218211034602249bd8686801302ac23380ab08d6009c32d80ab004a008c00c80090f2e338c47381bd08c211bc09488e1202a045481a4027804e02aa012c0ab00ca0094013c461004d019606683930f6a06cc055806508ce118430588bb27ea132c22d8415084e002440588e1113221dc62f811508724c0469a40cd8156119c05580cd27e90e4e23580aa85c30d3c8c94025815614d400c80250f02071a16bc2e10621005e1708016815702ac41442cf8b160cf2066c4cb11d9032634088de8157456c23680ab05ae11944458803095222ec14d881d08be1ffc407881109922034064881f099a17f4433907307262cc2064c417059e4bac2659207103502ae16b846510060b3c0118019026e0a6c22f81290ffe200405582b50c9e191c16c82ce815721fc45d80cd019202ac447480188be200c2548801115d02ae27984cd0155200608a874b11951ffe25e880285af008c00c82d7026e117ca0842d788ca200c3278647059e117c23687ff101e207426484bd101a204416b82a711c620048f887bf0f7a1d9c393821f04f20c349ef8565102d238e16780cd01924f2c27988ec9007117c401484b83d63482401c0230032212c236812905364fc440148a3896213345c8484b88da0064011812904da0b3c15182cb0a6a006401286811b9e0734451884b0ca235dc6ef8d1d2392366a45ac34f2291228e16780250ecb0b6c3d0873a804f0b3c1498291001201949fa8027099611ac22d876511321e5c80a842720c6238a167c2cf0f6a4e02418c4b921e5206623e83848f6b11b48ad465b8ada456a2ebc5871d610cf6319833c8a57162c45a448f8b16145c56742cf99b20b3c247880f08be20c2247c46d10610b3e1678cd9106211b43ff42cf99b220c466988a308ca11b401388bb00ca207416784cb091e17f430085ff103e200440c82830bae1994688448f89622cc430e87bf0f7a1f1c3b3877323e61e1c66d881f0cb620443198417043e3ac417f839b091e2032167c4b10be20194476845b0f6a200420a84270c02095c6dd91f1102206cc3df863320021e949d982ff0a560b3a66dced70a920a9c141880099b320c422f813727e523b60328481219520c680f811119a623b401180190f2e20c43b28cd9025120c6451879719a623b4004845d08c64f9466d88311131336e14182a7270920c66dd81b3106133663a584b108d222ea66ac44922d1334e2358019004a15ac0e6883099a319fc20685b2874b0c241d24b5f847e2d7a3bdc63b0ef52b0e15e8ac28fd71fac10184da94c3138449bd1310a25246648c8936857f082c7ef4233857e3454164400f94c2003c1194ccf80ee01f47e343fb87920fea666c04f0399332e665817702fe425a665cf7b210d1f8e3f18f0702f23bba062c0c51eb533262fc8d2299831fa44f94cbf9db232e64e68cb7837606f452e4cb58076038409f806c996301ec115931a995706341f0927300623582556caad194e163c5684aad8b1a162c5564c77a16a2b442c48cea9247133463b48ef8c06133492b47838bde23ba0d2c64f03491cbe30882ed0dbe0d22046c08d25fa4c7a2dec5bd27cd185628a892289ff1e0c397819524b6185427f4ca383de0cda162c243058932862c2889e9937036497843b78ab20d7a11cc4e7076e1844335818b0fb508d611c823522e92b365668c1a96bf176c2e985e10bce2d7a36fc4ef0dbd31460bb8c5096f7162c5bd4c9782f24ec2648c4b11e1928be2568a2e99070a8c244450b8d02142a5bec3c516f902be96380ae8f9703643e548eb8c2223aa3cdc0770f3511062f884408137109c04d4c818be63a4263ec589210931de2589068821f12f408747138c6e1c4a637c2a1044d31ae27a909098bb16146ca4c5b895a40b262ac25d1ed520de41b883e98a7014c92f4c5181b60662627c05f030a4dba2ecc18b23f5125e1208e82849b0d84286824d0c5112062ec84968313062432a8480989b505c8e34c47824e048414548b589660c3445a4c438f1a17b425993550b1616fc3d2448f89fa123c1f6836f157530fe30584e726b1134e2d084d298770a9c39d4c3193de00da611c1a70ff1304e2758dbe979b4e9c1134bc9812603ba5daceb10c3a16fc9be487385461a044394bad854a44825d2c2a522512e8e3418b9d85460b725c8c417261a1244088904696f712d477b4b75896a41725b1c5ef0a2e162c913935496bb145c9aa41e98bf207a2260c67f09823a825aac057039d2d4e194832f00a2487a507ca0f1eb52d3e03b805d01b23dba5a5c5850b1a2a425a1c5ef0be2318258ac525040d2b762b6803691ab112446a4a0580aa281256dc9fd1bc92b6631b93d895af0a449e54a0da236)) (q (ReplayFast.packedGroup 6 0x180430e87bf0f1a1b6427092910b0a1ef4393871f0c62375c7578483036d12163188f56883b180430e87bf0f1a1c7c5008485083a30dc4fc8c2d0b0e27da4fcc41f054a02741918bcc93ef121422e8c41162218c463d44858c0218743df878d0e3e280494885850a321b6427081b305fe33a4242846513ed121628c85850c0227dc22f89f9090a2c3c584852b161527e64fd878113f127de28c858513ee121488c8b0893ef27e488b89f6940328c45008a8d1f5a2c42518c6d9132b3c744dc81bb149507a624381e8919712c4518488b982e1e045f5470d9d622a2c61e46958c02120c3188a8b08ca2bea348cb5b1a4e2652241c58523e21ef4318860104ae10cc6eb441d8c0218743df871f12de349c58842e58c6248f4300861d0f7a1c9c3df92910e3e1e3427086d915ee3abc0db42398c0218743e4873305ca2bf4318860108ba258c11c901714f508e66058cdb24b608e456642e5898e18c42c2888b247a117457d84ab1e7e2c1457c82398ce608e20dbc04b1cfe1464318860104ae4c9c0db854f04fa0b9407c86950d221c3420e84830a26347c11b938889e313c44654ae58b0a33da531cae5173223445314cf7a14e14647938ccf83660bfc674452da47a12a4296487f887629fa296cdbb05fe14b443f46df854244f21fdc0eb07f5106607084188ceb184436f44e38cea138a211c079199d0046211801099e712c468c469b8bde1a6a678c05d2559181602e86048153037405446f781c61bda545c4b11d611d0607d8a8a88830c1c220403d807a1d02072c0e701c933ae2f98ece99d320a4878857e9117188c3df871f0f1a18c428c888b09c1339e5608ce599263d5a4bfc30b061225fa671c8f71ead1a66185830917c110ce2f685191e4e10cc34c4ce1868a157a66fccc70962337a5d3cb9909622e9a66dcc0b0956300266cca9917e212ac5f94b97893213bc101417185fe05c2573c125098e07824abc95715ce3b9c5cb4155817a05525a8cb5109622cf260fcb2f096a2cf21eec3db07ba08ca5d7c6010bfe2eba565cacb183d334e5fa84b517cd333662084b1186d322e27487db89ce1f6a575c60115d52076332881c8e43269c3908c9c98b317dca0f4b39a0a62ce425a8b2a973f2e4c25a8b9e971b31645c684b5172d316625984b11715312e05f80bd05920fba0c4c3d5031129a66258a670b0a29a2625c5890b1a2ec25a5cb4b1dc2312255bcab7156a16246614a9d8406167a272c4e5006d2a3e6258589151d2a5e62c8a970b0e2a7262cc5890b1e316263dc4b31f5531e6076822298e3302c2598be68b7716ec2e0843698d718c453f4c6598d63cbc2568abc98c3139c25c935885770aec2d490ac98bf139c70c4c5789861a0c92347ad9d2a132c3d64c53815e040a623c18f09e50b162c38b008317062c1624c2790161ac25ffc61b006d2f7e20583ff01a9138e30982bd09c619aa14cc5fd0c5e0a625e8c58b0d3912de25b8650979f00cc01081ca9723107c22d4721896a32ea0aac2a3097a0554390809f0fa913a621384e8970b0a8c8694b4385464ef2598cf4913812c1e1508bcc959f17e431b84210bd12a7e200840f01a92a165e480d4809f013c0b447ff950a1ffc63c4a9b844233341114a99895a12c45ff4a5794ae2c02542c7ff0b0e315a530c5fd0956133459849df89623b9a4d3c4b30962322a4d0c62f0c6233b24b8c631182d24fe15980d48cb33acc32c48578272215a498cbdd004b24c45eb8bdb0a3216142fe80248b5b16142d6493181562f7a48ec2a5013a13240b748ed97aa12cc5e748e78d06002a471c68305b905c6264817091c3088c0d58ccc90ef17bc97444539bca1f5a055c0ab08c2114a417c673017500960128af2817717e405d445388a619cc05585f90c6a02ea229c45317b9207e31a867311bd114e41784530ce602ac31a89791296207c49f88770b1625c41528cc890ef227c498481f929623444bc4797854e18447464453903e114c0558bd717ba19cc31a88df14e218ec3398af317aa06fc2558ed10f2e2f4a229c81f0ce602ac31a88df11c221dc31a80ab0ce6237c229802311c618f43d287250f7e47c454f8eaf1645238e011923d18f521de31a80ab0ce6237c43b88e187262f5a43bc0ab08a6238431a867311be131c0118611083e238c43b90bb1eae2c8a471c023150a42ec5834877804621dc54d48e18ce6008c6138b8518e2184c43b44f78f161dfc27b48cb89de0352061c2b50186080a436c86d137522ee161889b23ed22be161800a91334c9c447c11122ed222e17f887f9a7a153a43bc7a509fd21b60df89a090cf427c580482f88c602aa414c2a51aa5207e22e80aa903b19dc16c47eb91d61faa004c00918a5206e0048c468bb300242ec428b80120a2a3f5c0090fd5205e00492f880070024001472d80121cb2157c009055d204600489de901f002475647f380121fca3d3c0090f4d080e004820285ef002417b40cf8012033a04dc009013504c60048130901b002474e480b8012269a401c00923f51ad600486b481ab002406a4035801200d2400c30d12e102ae05584bd0c22139c28793588fff162c2c28c58875b002430983ad057a3a723dac00910c613642138611085e3a722ddcec70b763ac23cbcbd90b4226b2058c4b5061a14ac2dc85bb1e4202c23c0cb7b1fc11bd60d98c6e8423) (q (ReplayFast.packedGroup 6 0x16ec78a8f6285fb179417e406b80d60cda2ddd407069a3d72289c0d3268913762f78a0883db459c7b181ed230510762f887b30f220c2c29885c51d8d0eb626e83ac85cb18dc25e8dce836f203c61341938f1a4a44270906d0a25060e31d8e951e020dbc622404783062ddc023846905ca06dc0c98183083a2db42588b70883b060c0238321024a20c45b784ab16e10b9617281b70c76060c0238463174e298c28c88cb21790b960db81930306011c23186230f7e4a443c6863b174e146485e8239999e13820dbc631036e3d5c0c185bc836f0a940db81930c3608e20dbc7c90326060c31885ed0c461efc3d2858514d22ba45cc888f0e95064e0c180470326060c3188f570b0e2daa0c9c4631719060e0c181931602180430e87bf0e3e0b920c9c1830c0218743df871f0326226458041938cb2060c5f585bb0c7206dc02381830c362c046dd81b30326107460284bd0fb516ee0c1804708c6185465e84b50b7518560238463030612cc5fc85bb8c0218743df87670306011c5808fab0b760c1c2368022836f060c5f5804708c6060c300861d0f7e1e343e081b719ba32f42c5830d096a1a6a0dbc183036e162c60b41b78966011c0c18601032614ac4b88dd71601064e2318bf882e338c410f811102e1060e30a8047032606dc30086310c3611a411c856d0e1a192401b894d0ac2060c54c8eb10b1229e20c1c6010c622a2c2c48a4904ae29f40c18a768e1b18540238193036e118c234860117e618c430d82390ada192401b894d0e1a3ac42c48a748e1b12ac5f84615832606dc30d87d8836f1c340db858503d3162453d41b7808e11a423186010c6248f40f48a8b181606dc30a41e9808e11a423181e917e63cfc2558bfd0ce625345f8470d8326180430e87bf0e3e226457e85850c3a1efc948878d0e1314647938ccf0db107a6023819311ee118c384861b0ada11a411c80370c9215844a681e90c6218044ab870d0b122a3c0c18a8892af18c45438c3518661624255923c929b184464548f78e122d2c3188601008e118c234861d03d23ac43de8ccd08662efa384c61b0e12064c3ecc2a50473132411c4709832618045d281b30c3a1efc3c6871f0db23aa458846c18bee1b0423280368327064c32cc469008d064e02384630e1218c430d81930cb21f6491e8ce709521f6e274856d09ca00dc32486110fb51f662c48a728cb318c42c38659247a12cc5f9419395561f640c94857953e2a12384c0470e120a948f887bd0c62180430d856d09ca12a425e8eb10b0e2bd42b084630c622f845f48be30a3a105c6754709808e118c0c987090fb319643188601247a2a2c59c81b7193919663188658832718c479a923d167206dc0c9448991e6122406a47c988c6011a384c5850cd3161c5f342379cfe144c68f82370e11176e2ed87f916be19a2399c58714e51b6e97f88f68cb3161c25a923c8af33d847b385791ea1188652884b114a9185657b84b115f5140e152809d19e5033618680cc83d3095c5784047808e2ddc02381e912cd107620b90010c2a153a0f4c1e90c0218743df871f008e2c04172c9f11f5a29fa0f4c04703d22c020fec2c11cb507a628186010c3a1f1c3c387bf0e3e011c30d88991a4e07a414e86590ada0b9465e8c6303fa32320f4c6010c3a1efc38f85031a4e011c30d829d03d2330c2428a2683d3180430e87bf0e3e226415287bd0e4e207c0f48621083a12141548cec8c43290c5198a390532286a281c6010c3a1efc38f80471406140c5488fad1601140e02386010c3a1efc38f861b0a0631241728b011a4e30e2281c0471406180430e87bf0e3e2c04242c1bd1d51011e0238953090a011c28145bd8b12297a281cb67139e092c52f44858c4216f431187c70f0e011c30d829d0cb20b9436d84850b0e255c0ca850307da1ccc5718ee717151cce15284c91a561392242c61b008e188414e865905ca121436dc2a509522e3427284051a551886023862115be32845b946218c461efc948878d0c6217b44ee85850a3242f427081b305fe1e9467489d5222e12cc5bd89d313b611c44eb45bd808e0a9430d86db17060b945708b7f0c4604543df85bd0c422e0425e82388db727446508ae0883b3aa40f58278808f186c023841d0d2b15b417c80368cb317dc241c48702591076023861b0906196420e85f70c3615b401b8635098e107c30881ab1e76071a348c1270242203a32cc61b053a4f7430d86010c3a1efc38f829d136e4c9c088852da7e224ba241c0470c360b9420ec56d08f50b961528245898e08e62b684e482830d142b8413189f604c48ce404782822bf40238141083a180430e87bd23e61efc38f861b1d5208e4122867f05ca102432c84830d22331a241d0e908ca15c2172c6010c622aa46698dd6848b24644b189df17e908e6318889919a63eac2c38f351a4e26020c9c9a71975011e0a08afd0862050420e86010c3a1f2439987bd0e4e1efc38f86311d524c9c023845d0472207c44c81931f56161c70e898119520aa492d41939e7a091479f87d910ae064c4c741418c0218743df878d0b0a050417286c90d2a00920a0c6010c3a1efc3c684e105fe161420e92910e3e18c420f845d0a5a117c0f3823902222b9440f848313ee05044a69117129505063e386db032a05043ec8b2493ef2c7c88b8b2a890726f488b89ba836f) (ReplayFast.packedGroup 6 0x32f47848a22813709cc23880cb013610342858a15143228e42c39072813709cc3b28c8308e2222416d868126ea1ef48f980cb0c36302c3f68c0108f61f5c2b4824106e637a404d476584e60b6c238868101962a7c39d82a7047e0b243d585910b66197c2b48764906716142c58a1b090a2e3a3fec1bd0db22faa201c58b1e590fe61fc827301962d6c4e68b3508062d5c0588b41081b1a0444c88de88070fe40658b5b166a010c22e8b4085671a0c150840d0aa21cec14d82b1056612242b885a3080616ca399ca33143602c451344599ce61c121fcc27307f24dd43df878d0f8a17f415084711602138439985ad0b2626942b487fd164e116458c47fda22e267c58d47ed90ca3aec53047d786da16ca238c2db054211c447382a7047e0acc76b84890996100c7aa4733a6ea1efc948878d0f8a0a8434082db0a1616b40f985910b26347c2d983ed0e662cac5308b288e67445c1b88b1d0ad22d1a34ec37104dd103626192d3081a1cec3fe8c830d6a09da238c4c30542186c16d873b0aa239cc382829a87f3032c57e4273819621fc13983f911e2234444f89b287f3032c43f827311e2273459a8cb707f22d5c259874c87f309cc43f845d07f2234454143f9939a2d0452e8b35061a4c8c3c9876d096a0c341fc878084e721fc39984711f1629cc065845d1f1609cc3eb89a884e7032c55593750f7e1e340de82730a76044417f850688e31ccc43f883308e216349ba87bf0c5e17b44cc869c88e321fc399883326ea1efc3c6847111d226f2238d3750f7e1e344d584710fda26ea4d5c83313334dd43df878d11d3235c5804833a6ea1f0431785ed149e162c419930b14a920ce52793750f7e1e342388a4d0fdb445c5804733a6ea1efc317887f01961ccc7c587ed0d2223a23f6cf8b1066162c539473393321fb439949a5965e0c3459e47eda6ea1efc3c6858d03761fb425f862f073a15a460f49998bfa293c3c08a5090ff032c60d80cb0c5e17f443f8eb118e2032c22e887f19a641ca399c6910c5e4dd43df873311d23e2c4df8b7b137923a64d18999134a12d479647339432289425a87328fdb1e3449c87ed0a75218e799834f22c51fb63f6907d164d1fb686f87ec9067227c8398a51096a293a34ec69d138520364d98a3d11a227323ebc4b30e651d96340861b00160a9c3d585710b220db413b46b193a2274a348ca65135510b61518ad8864f0a9417240cb8ac2032a122c4bd155d032e2b6824517fe032c31a867311be10b41528613082a0882065c76501960c9c2a187d70d210c9e0658327063a2ffc3b282450fae202c31a86b08faf144447440cb8eca2ffc12285f7101a032c2a1851f0bca178c31a88eb124e1f5c86586650996324c339862319ce1f1c553878724c613f2065c80d0eca0bfc31180cb19cd20365ff82450c26304c37487008ecb119422e824515221d9430d8469075a33f400d802d276a0cac14f85af0b7620ca26cc86309b22032419d3dd10652abe273935c9553034c9374a9f85460a3c16e46918bc61a440f347658ada1d9254cc327063a06da24ec4c709391f6e81387da91d34bfc9928ce291c709740d84205a51a08140d688e88ecb091430d8681006e0ad400546c1851e238a34ec69d137910ee14d8486848b186c21d82a5048a011c21d842d0ec910ee023843b0546186c122443b95321b046498ac108763d5a54cc4bd008e18dc62c4a918c362b72547cbf1022a257a360c61b0d820a8c0234215898e150c34882148e1b100c386437b86f6326a543c64f044d2a160dc8dba896f19fc25b46b18a7a1ac2532c58b0b1a268a43fcbe70b1e29ea399c5fd0c5e4dd475887bf13560e742c589a2887721fc21d8732935726ac2c78a18906f061c41b44f19e7213c2531c9a90962269247dc63511f5285e2d780ef05ed13de27b86d8942b285450b452b93ce27ac29589e48dfb37fc37e4a5f8b6610142b841af8c6a06bc20a4a4b8376276a521cbb117362ea40588b8e9117222c5fc448f861a123a518c2b705722a7c13b4a15895612cc50a402791fe009a504c5ef1add280e9f093ee8cdb18c461044ed858647dc0c6866c89a313b426848f1955e23c22a9c5170aa528062588c0a93f72f0c2588bbe93f312d45f949f79e02164c2e587e091e332a42c78ad2916b23c47898353116925ce532921e900325cc400897893bf3c7c4ef912c8f6745c461242fd8bce0bf21bfc7b306fe3b1c3c8934a93e318bc82848ff93e227dc662451191fe144442c49f7860e0c2c65349f186120c2c64744b78c6e12da4efc34f225d276e2f78dc693af144c623845a870713a41c1809a93ab0d9422d40c5818a43124e9ccbb060e32724e8c309061632222bcc579266d25d64ba897d099a25da4d3c1790da5263e22889c92115255e2ac8ac8926f503c837834f20ed23dea058ee8919700c41974899a6a21bfa3edc5210a851c3610182d887070e0c06a45c58e1a3d022a5cefb0b8a152c77e47c980ae0cb23a5c4c507791c368bf835123050a067bc82811f010ea602a832e811f0ea40474707a2c60d448b341cf8a82073a32cc2b7055d15e60f7857880db094c9c5806c85c30b8432c8f4a8d3724dc36c46599e8a0d347a342e185c20d4c1a8918e85c30b848cc4615807600e4000419d81c206722e2c353069e438a2dec71b0e060d3438345bb989a))))) (q (q (q (ReplayFast.packedGroup 6 0x178c28a80af1036362417f91770262163441341318ea2138429b8fb1160102be263931102a6370c17f82a5121e2b0427588768107131c294841f02621024057814b21aa072c041815305fe4b8c41487c483970c8c2fc88110591052e098923b0b5e157a057c103015e02740e4814a8263107c191852905920fe409885bd233a072c0a54131898e1fec20f83230a520b241fc85f90bd2204412a825f0632004409883bf022205940fd88fb0c461efc3c6871f04ce2c0452b86d90822170425589188b7b48ec294855f0ad231a42d1874f267a0c645e786e30b7a183e307886c87f317e40198c5507f21d3c91d85a30abd0fe6081919d251a07241fc47fb80fe02141dd47c5921e16dc275c4eb11a2227c41141498292278450a4099854a026218fc31f006d1ea62f88ed287ef0d341fb4785a5b24b0c1e88a471d0d1e0601f806f084a038489142f185e227d23b2d39b1bb51d1e00e88ca8e674e6c1c246f9817e356a346d02f1e5204ec851468b90c64582290d17f07a24612140cf7f05020d441a991e4838714840e185428a63186429846758bea18d4338920e8c8f164c2c489f08c87015c01a45558be62712192cbdf077d0c6e18d832510150e961528475013a10241d289730aa918862f78bd08c1f06f40dd8a4c8bf70a9439f45db837a372204bc09701dd14ee29489190962176c0dd853a8bb7298c0de86208b832cc47a481bb14a50dfe2f7837e8a7706fc4df437f86160dfa29ccb01037e26ba25cc4b9125606f449d453184be0a22292c93711ed146e3188966896b0c2c593448f8bde12d424744ef85460e921c1c3830a610dfe1bf85bf0b823c8429c43838b820e0c3c944eb910612ac44044b9837e24b2208c4b90a490df6208809506f912765ab84b1168110ee294899487071db464840cf8706033a15ec2bd17bd026604c849c873b1e84142435586160c24615401b803600b4197815285bb0af414142c9804a011a143c61b08f5074e0a1917681eb101c78c40c389d60a1a012c02503a6186c23182a30d0210ec664402583a6009406182a3099219dc0d886468187009433b81d3099218d415186510c360b7414d82c906aa030c04a814301e90d56277867504fd0b2601282998cee002a0eac27b001100960e981d5004909061b58eec83ab027426487d50e7639cc99e402583a60094340920a804b00940e9868107de0a8c264868b0c36146c151868102860b720d8c5d50ff5009615181d30c36132414c86810a76146c1d28529039220b41f7928d0592434c12185b30ad20fb401281b10bb617342af8335073a09040ea8cb70c0220047f042418bfa4dd43df87c50f7a1e343a391f306aa0c2c2fd82411dea2c021cec529101a0e7487c45db8c8619420d8c1c9054610b42e985cd0362157c3828157068a00d229dc1d30c3614a4340800b0d02144c2cf8a5e873b1dcc3b3848d0a5220344f489e7095a228c1ce89a88a6b1a0428dc2a305360b721d2c12321390a660e9840909820e9414c86230f7e1e3449c883b0db229fa1d2c09d0e76031c13b429983a6176c30e87bf0812132458081930b2209da13dc0331025000e45387850005074e30d85290d02074c04d874d25c6002c15b82b904f6183c3318a310ae109ee34082af0a6a43720e9c6810c3614a40e9809b0e9a128c285800b05861544573829a83ab1be457741d38d02026c00581b3054e0e9414c85290bfa4dd43d58ed70f7e1ef41ea878d0e3e1c9c36c87331602290c419825704f234d476892010a7609f413d81d503a60124079851b0b3a1ea4346890b0f0223f21d2c7fd0d02002c04d81b30a520a8c11284c327222c1c2328087012620741f680250eca20043df83a4903b09dc35a8f54874b47c45c98b9f074920063c6871f0db22edc7548b0085330a6405847fd8a521d323b2c5fd0a52222c34c8f268e9b072404d470d8b1a292a37cc8d114d917ee55887ed1565176e57590e90df108de1b782368b73162c18685b78bda2ed42dc85b725d114ae3198b628a4b41cc65c874c858b0b1459640b196ae2d040588b34897341cc76c874c88e326044c4830712f111664bf8800870700b41c141ad835a176a206c635105d0fe629288e2831308f40c44071897201c21b1c61118c108462f9821085b705cc08282c282ab184468a409b81360554159c2b507dd0556065809b0cee186c0aa88891906002c15c82b705ee0abc518860f0ae1055615980cb01360b6c1b1815515821684555861b170a0a6c2318c9307f22bac758436381360b6c06582b3155616844b88baf06c605562d0932102aa12f417b83ef275e198c62f84271392116a1fcc3f904e6267463e873287f32aac44f436398163ddc75842db8196186c15982db15822aac5c2829b08c6339216dc09b0cee26b2159c09b19fa0a8c40e92d3054619dc7aa84110e1909ce12b89ce81370fe4065809b04e60acc16d8a1f194232b216dc5fb091a227c51b84b31ead0ace65489a11e7a17ec7ab427384e6032c30d84c30d060a8416d82b30aa21cec54f845885332fbc14c8a2b016228da14cc58b113d09060de86d917f1026e13980cb0c361a042388c830136237c2ea85dd02060a9c3d585910b660d8c8fc836d0ae1026e04d827307f211c49ba87bf0f1a17f412087fd0a5509069ba87bf05321e34317824117ca100e25a84028483) (ReplayFast.packedGroup 6 0xb5e22f82e323060b5c230846307310b5e23182e3230611248be8367086228344bb8f41007e109435186a525b21cdc16b8311062a45fc0098529015611444be9185099e4d348594399889245f40888a0d07320e6c7a08353129624544bd42e3941a02a41718449076e117c314841319de4614845933908c623ac4ba43c98f963d021dbc2e301520f5c22f841286cb084c1bd42e3898a0e3c218844922fa3d045068e251c52446c07082e3267236cc2d79187046211448c283d502ba43d408d90b286bf0b9c1e594050f950b8e070803f141a01bc35186a525b21cdc18880130f6e42ca078c209041a084c8ba865d22a502a6078918305c6461488d84f91e8202a406b80c12166283450586eb0dce1bc437d87850ec21e048bf83fb22fa0d7c2ad918686b711448bf42e381e2460c7a0911b04671144119917e85ab0fd43af931716f90b4688d8233883242ca0c4c54127b9042e1b28455089e114a05fc4f9223502e61b587c881530b4407880c10152156c17140a985a203047128e2906b6101c8be835f05da0edc2a289570aba113c859805f230a461c06b80bd017e02e40548fe300a2202c88d823305aa45ec33788dd031102a60789183230e08c48c2818700be0f2406b80c11c4a38a403b93a103121df48bd859d16be45d499b80a92536042c9ee440781e2460c1b3c3531e810d6e22882d18b8a03c607885af230d03c67a080ed1fc600e406b82d106ce4ce40788a0d00dd03c61b3917f07a603c48c282311e8201740768fe300ee446c06b86a306b61e240bb90f486cf03c417ac451230903c61188f4100ba03b47f1803900ee446c06b83d502fa4e743c493350dce283467880f12082367c26b40f1a23605f40768fe300ee3d041ea80d704620b448be805d0dae1bec1b39339141a10bc05c8e251c52014c859844f08aa344c0d580f1006a0bd48c08e3d041249ea1b3cf41141a1f2a1adc6a304623d0402e80ed1fc601dc88d80d706b603b47f1911b06ce1a9499a80c10172389471483d3079e45fc8c082f527320e3c20382e9227648c482084570ab24594004436786ce1a921adc35b0f1110be03b8f4100ba4e741b3d3350af6454a168d11b05a20d6e0bc90b285a30d6c8bf83d304623d0402e80ed1fc600e403b80d7273a4cd41688a0d19e10b461b38f4101da3f8c01c911b01ae4f742a08057085e0b445e7442f865a28141c782e920810d6e1188f4101da3f8c01c80772236035c06080b91c4a38a41ad82ed246211442279185216628341ea817d19e2344c9ee80f10356190a171cf41230617141a9835f22f9033e21c82e3019e092c4fd42e385c6110c66c8637019e12a462c872111a22ce2171c4430c36336415180cf0412127421784830d022b640e484b11c0a15a417144b1819e082429d8919096202ba217c6810886009466c8637054610bc283c5f72411127621c84830886141c29c82b319be278424e45398886009421745078d02483466c848308864dd43df87bd252247cc2838b0108222d42283c63b113e10ba241ccd90c6e12a462c444389520a8c66c86370fee141a21cc9eb0962279a217ca0117e9033e22184390a0e10bc24180cf0a4706cc5d24515913e27aa067c63b019d120e24183f71815120e25884828a0f2fec2588c1089d70aec06a44d98aca00da241c3f717e9110e8c889f917c910ee5d28c23267910e62fa84a90cf210e421d8bad0c6e336221dcad918c910e6152842f94ea12c453c4411895218ec3d6874485730ae444d43f9934e1b721fbc56b0fb10efe26182a318de4e445834333822a1dec199439d8a820ca2191c56b01550c66303860317710aa624d873c818f1ad403f80c685171fbc14587e91ed2296a145ca3b0fd22b42133c2a30bee18d433b9208840b095c154908283cb12c408a84ff0e3e1d9c0f241eb8366026a0f2c2670b9210e20eac56b15b9072e30e93750bfe31fa0abc6810859042e2f481ab02161cb20a5c22d03d634220a4c6b707ed04c648c8195024b10ec4dc8b1103722a32057cab51db62cea00cc2c90c2e118c00c408380ae01c602882268033020c294801900e2026c02b827b0ad20cb2038c0710c360a7c05785f9090502be038801905fe207c04180af0c6e020c038881f00320bfc05782c90c360a7c15284c70bf214a420f8c55131e05ac54d839d0bca3442057c6230f7e1e3427087c70f0e05242db858b03ca30bc64f8983195a065486c40198032141a038c52901062aac00c80af026214a409286311eae12cc25789190b821084038842f09b232fa098c1311e86293a098c8d1113e268a092cb01113e14e2057c0830a522aac0674019810614a409280af054a0a8c0b28aab0032033e3a9886680330b2430d829f040a14a421d84b908ba24640ca938d1fa63c7c89280d9003102be2248dc3024e0b2409280af0c3614a40418443019e0a7c24381210bf2315401a881b19c1033e093809b25c607240e681a7103609dc2b4855f21ba117431440af8bf20b2409381210886020c294861b0b4a168c0578125053e168409880cf201a0a0a067c5a30b4a049c2918033068a033c1c4914e8263131c979812710163b22057c09b25c607240ea8b070206024c49f40838bf2020c31b842110e64bfc1918047015e20441c090d4815f020c97f8873008e1084191828b1036055c25040838106)) (q (ReplayFast.packedGroup 6 0x302c2308bf3019e13746074133826630445ea8c0b17ca0c2457d89eb037a11bc4b0833308c22fca0a9c3090b1606f480e848482672f9457d8c0b0b161452094c129008e3042094cc1116e204a45428a78825330445b881d90c021a7c61d8278821306f44f54107928a296c08a8ab881ff33e45ae40fd8ad61a52078c58f0f6103a60f78f5a81bf1f7c4da899b037e277206cccbf147a2b4c0dc8b5a80b3050c02c40458972011205fcf27160102de204819281530aec5618bde814b0aec33985b3057a4eaa045c1d90005021620b817080df187c7b34055819606cc6dd404d856a1cea00ac5f3002901164a1894f037224ca015c677241a13442648153054606c41f78f1b0cb100a65cb8154801f17fc18c40038006446a003c3e90cca167a001c00702fa00a48208a0d2166160c97a922d0dd61aa400180a5032e3d041248cb48007001c8598029208203cc0019181079a05f403e8a0d0dc203847a04007a30a1144003800f0b89004e33080e50e21003e003918508a24ce48c283db001e14240548413071e000c8c0845122fe0b9c1e5802920820ec41d98fe305d21abc39a83790006389471485af1b66004c99b80570a8208641694007a30a11448bf8003230200a40039040801f11448bf8003230200a4820834b000f1b3406c90b28007000c00382f48007000c7f1911b0056022c02a4007a23605f40018fe30052410401583d701b628340548361008a42cc36788d9266a13d40268412800701bc1d591832236000c8c284f9078e03a41c7800703f1000e1ad911b001e43d40bb8079017e02dc03783ab23060e3c001917d010a02a427d80df045203540c7917b047a08d413a918681bf0d341e280632185003e05f80b700de0eac8c1800322fa0d341e2911b01d2021450680a9031a035411490b302f2003a05fc06f0756460c001917d069a0f1488d80e9071e461427c82d4816f01bc1d59183223603a450683e1016d01be03791832236000c8be8029208202fc228917f21660f141a68d0f01b348bc2c140bfa23601bc8c180e9141a02de8c2817d09f2066400386e680df446c0548e2500aa0d84126850d0c52058425b4007800645f496192d916fa01bc8bf40038006001c7f1406f88a201148c2402ba30600a48208041141a3d04349917d00de00ac1ca8007230101be8c18a0d1e821a4c8be80df0b8a02dc2289181230a48dc35992f5008b00a48208a0d0089004e7a09153141a4f74880400381520ebc50982a506d644240018461088a1392003c0292082283400380b708a246148598187107e48b435483c8800f001c8c183a700aa446a003cf4101be02fc8bf83c50052410402082ef141a01bc35186ad25861d8419d801321662834003922d078a361474390f5230a1cac15440bf87da171205bc451230a0d2c1ef913b015202dc286847d017e460c209856108ba0ca205fc029208228341e390b3017e20da05bc38f075e3f8c8598029208228340c3883f0d9e4cd4174911a8117013435992f5005241042c190b280ab3d0407080550d521bb41eb80a901160db4209408b941a13d4284819902fa461202ac0e10052410401d8a0d196a01bc99c82ef0de64f72026c02920820e3c1d582e91fc5011637790b2805338a47128029008a3f8c054804d00aa01147f1802902ca389471481fa80ab04b404f4045805201148be805521ea04142348cd480ab446c7a080870052130c27a8a0d028e31440b786eb0c921bec97a87cb00aa00a45068509230a42cc07d8e8680ab4d6c22885c4808b00a4859804509ea283488d817901e202da015c7cb01b235c2014c029069628340158fe31e8203c42ca402b8056389471489348057460c7a08a0d005645f421286a90dda446c07486931fc6056c87a8177033213e411991848057446c859802906ba45fc20c8f408053446c7a0802b005245f450680552306022c3498fe2811738a40454055805638a47a080e100aa022e0b2816722410156014917d1e8200fc0158a0d01523f8c02a808b0d661bec3e593390ace18a489d8e6e80ab02a41c783970cbe1be440b9180805700ac498911b21663d04070802922fa28340548e251c520d9c99c918308a216bc3149185230e0f54118811b21ea1324412402ba1663d0488d802922fa14a401583672672460c22a84510b5e16c43338036805700fc0708a0d015201bc35186a50d5a4b0c96c87370ec21edc0098313071e00ac8c1862919de45fc2908d0e805708cc3429184805300a48bf82d701523d0402a8329005611bc88d90b30832460c20988eb006d00ae16b802b22d10156015802922fe0b5c7a08055230604a4859911b1e8228341d98fe3074e46041af83cb05ce036476a838f1c46389c08383430a8a042464d81790d460ce496c87350f6e04cc1bc80fd01fe181c28e85970ec504a62379168821306242b841079e82036401c838f1c95015601482d122fd00ae859810521ea28346c286cf266a0b5c91f838f005245fc88d8f4101c210648c183b31be23f8a014c2d700aa0bb46968107005600a42b093b6820f04a416b80551a5a14f4084810700aa34b4176832b1c4a38a48b28d990c160c7a094c2d700aa34b41768035101e04a487a8a0d1c4a38a47a090b30e8205740d48ac882bb1aa450687d122a504a616b80551a5a0bb41958105025213240ae846f09c9) (q (ReplayFast.packedGroup 6 0xfac10482cb0dfe1b8c0a5822d26a24d0c93f4085854a08840b58083083e17e462a84610f421864042828482d7047c0a0c4610ae1047e22f84c7054a118427240838106041622e809180b20752041c46108be020c2fc85e10c320a9426385e50121020e15284631b8a097412f841f0106079c09381410069035e12e8619054a105454d40858e760a7a041c4610106097412f808500fe00d42f08a99062e0bb42f28619054a17e426380918ae205ac2af4085854a089c2a0825d054a089c0e68083854a020a00ec01d005e373202cc23311d600247f2870100122b0c15d88eb0a8207e400482330a82032c11980090ad6021431a85f70a7a476c54c81911fae335c7b982ff035a19cc2b68613117630445ee81c51bb2179c86584cb17f6047c67a83f1193100262b58635010a06b4309862d11d608cc2b0800900b20e2408282a9038616d40db80cf0ce622ec56080d70ada16cc0e3809106260ad400382d7152e3d5c5ee41c78ce6021400485b31586285a0e1c673054a070c04982f4836f107c0f38127036d041628f914e80b319cc00481ad0a8601642f190cb0cca16ca02cc5430bca249a004c0090b5e42b2004c085046606b40e386130bee18d4004876507da0aec02c82fd23b610ac42d81050c5a132c560856b0452079c29f80cf0322032c7eb8cf518210bf638082c280b3021411981ad0c26002415a82890b5e15ac02c829f0286128202cc085055203b433986130ad6199c14f82fd0a7e016440742fd835a021411980090bee11346cc4009855203b433986130c6a17dc2f385e504be150c2d789ad09da2d2417e800902d1071e15d86730fe2184c0e18414835b0214154856111d619cc2b686130c6a17dc39783490066008428f8de50a86071c1528319035a31e218cc673010a15842b688eb069200cc010872f0a3e150c0e382a50c6a373c15485b30ff2024c4204233810a0aa404a823285af09b42dd88b505c20a0414f822d014e04dc2a587c3023601f416b4233810a0aec5618bdf055223ac33986350bee141c78c853d06361c4c0d240859192129c45c82330632158448280cf264a0c7c46288b31e06188c2c487bf010a215218fc905019e4c9431a8f571a36213218cc56b119d08ce992856b0ac208cc46288cf119222b42ff85d6862b18f4392826b13e606e454043139016249a188c5170e190bd620a822280e301c419742e7894648aa171c5ef0aa90b5e788910f06a2443216ac2f70b650b4e0f8836485a30c2c19942bd8c7a2824392890c849b299c0128a6a846b1b64580419382fa0f540064065849a259411a895b05a20b4c032896b0c060af405184c905aa257c26686570fc21f9c3c384fd07da0b5c4b1819312cd0b5e2b5805485ab08d44ad84c912ca0b4c032896b0c06015431b8bad129224f42f9842712ce1624323850109961e7c24f836f1d290b4e15e805508c2033a168c96500ca25ac2c98966846b259415e80a300aa12cc169895907e215ac4b186cb16ba0dbc3c9823505a10b4e2b7805485a30154230895d057a028c032896b08d62564491914b12bd0af6233805480cb019405182bd08ba257215ec065014601542b7895901fa258c3da895f095a13744b3406592ce09340328964849b159c02a42358f0e132c1d04065849a257c25580550ad601544b1823512b60194230895c849b151402a84bd0ade30fa11ac0550cea24f4771894880ab093411a896300aa00da126c2350ada258a122c88f087908d611a858512cd08d64b4824d129101564b4894900aa258c1228234855323ac56184ea846b23444a8893d0cb6256a02ac96900aa087e3e0862280ab25a410f805504ce011a02ac21f12a6252402a8968843f25a44a4821f12be1ed4051823512b6032c25981b3055224f42c78c80855317dc152867315b108d611a82a9127908d610f895f12ce146c273929709761ed44b485ed100e16243d880cf064208d4274815b05760c9210fc9690bda18cc07e80a30956087c154893d0f6216244b342a98c6a346a10fc9690ac225942ff861d0f7e1d9c07e80a3095619cc31986350bda256c078893d11be25742b6821f060e2562149c517090a06f49974279a0ca2dd213ac2a32241093644f892e849315ac5eb4245837a24ba11ec58b096614ca11ac32108be350a0e7c4af039d06a6152913c82ff03440d4415182fe0542061c4bb018508ce36d80ce84530a9427842198c6210ca0fdc67725a107e61528488839f161c83f41a981a60f720cbc057039d063e1498ba2831303f45eb41778b0a1c220b8c09d077d05868a28baa810b1d9c3b9808482bb161c98341098e0e3cca051c129014615bc60840a3814615a409440a395f604a40518a7911a20572051cc0d0bfe2bec09480a30ada042460540a38c3a1efc38f878d15f604a413285c7014605762b68c0a814704a429b80a305fe3bb45f2412993d605740b08c0d02520574608817102c230342ff861d0f7e1d9c0bb8bf3026622f457d8037158623ac15d80d5031240cc6d7824512c106260b88bf317aa22f417f830717ca2f7c78c417795f606cc0bb813307ee032c2b58c1082ef177c53c417182e2207c0ae8037026505c60ae89eb026629e41258c31178505862b08132825304a457d415d8ad604ce6058afb026605746088161022223448bb8a7882c30424434415d97aa) (ReplayFast.packedGroup 6 0x20b43f5407780ee2f4c03d856d180101ee57c8be311a229dc2b48c03103e1d241868bf080ef01dc57c8c0111a2196c53b40778ada2f4a020c13f000201ec0be80db196a1aa4376819909f21a9499a82e90966217436386a3043a0104353805d0426091c2a6807d00ee1ea422087250eae0e7c1818089022e181412c82648113044c4f1846d129101f608c811d01ee17cc44b80f080f7010470a807b196a1a8c96c821d0412084c10685831b3a369424b81a703fe39f203dc001196a1bec02e819280f31abc362808905d2217431e872500f203e407b8b751f9e047203cc11904f2045a03bc5f10d71013621d8276805f21a452c8f568003231c01780011cfe087c3d1402f809a00bc0ea891e809b00bc000804d0f461f049ba861d124217fc056404d805e013446188bf0002186c26c404d80fa01ec28e87f50b0224842c4858710e20fdc480402f917e000401782cb008e00c607e8058805f00040188079005e0344047402f8002013401888a5004a00bc9ba80771251013603c8001114a028401888a500024dd4068804d00ee2242068c00100624dd403c88a5124201de2698076809b06f40df800100624dd44528849009a208203cc03100f20002056c561118502860128031011f2274300861d000101e62b08077a4d2230a018c8a500621efc94888bf1cfe231a018c5f70f7e1dcc03c807d00621a0407e80a300ee013404788d280ef21d4387807700f6214c41581b9042e16244634031806217dc3b9807900fa234c34080fd0146023e350842d116d00c638f803110a621d444a8fad105500c633b877300f201f42068327116239d445b402f8db244c473f4001919a043c2338001114a214c125882a800301f403b807b024217ec047810d1fda108c0008d7d05f600bc161400181a20484086842300ee01f403d8fed00023ff480685d8800301f4086807702420004803808f02964012000c0d301a217ec090810d0846023c03e8077200a062c7fe860b0002116c235842b23ee197c7ec900309f2028a000c07d00ee108c7db90051ac60a9405091210ade057c1a480011fb200c409c91f70cbe11bc80184f91029028605080ad00fa01dc2a281d71fd1034e03e810d00ee04846b1814081a317ec090810d084601f403b807b1fda034c068814e805f00bc103410d821a049a0a0c2a520a9049e03b812100f6023c3cd8d590bf60a9482a8140821b023c2fd8c691d8204347fa8127011e3b04090807900ee3f2c7e68fc302971954469410d8bf6281a047c5fb02420a9403c8077021a02f40c68423123a05bc7df8fa90a1a3f14235808f1d7a10647e4410d8bf604840a690710c1617d403e807700f6358c7f6842323ee47ac086802f0bd2052c27986710829052e03b807d00f63fb406983e907ca2c540a588c2829b19d427983e107b64aca0a5ce211fd104860908505029612f45d6414b829619c40908505013a053446f80cf116222dc03c807d0c6639d43bc85ef0f7222aa0a6c56b117d052e46982a50e7e135409085050cf2237c067809d0146052c0a688f5120617c43e7858b0ad624420a6c8ab1162248c2b788a8829722dc3b8807900fa1a8446941418a1a17d4305903f08b61ccc06881de8243058c0908bac824f281c6a291f6824314140ed81210f42040a090c50500fa01ec72787cd19563952087c10f119a11bc45b812108c222c2090c07900fa01ec73a87770f3e0484151812710f613243fb8b010c6a39fc44888870fea158c461412780fa01e4430830708d621e2090c07d00f239d43ba8769208a2012087c8cd054619f42fa8ad8819300440674099854619dc172406980d2234458285fd0c3a1ef48f987bf252216343178eb11f16026405184ab00322be457f842103062c0204cc0cf00d216344689073160901a646880a30c461efc3c6929100d212a406784ab160208d427082ff01320dbc1058d1e813317e447d810f15f101a62c68f570c622c02033c2b1127d00d6034806713c5004600884c7054a05b401a881f0106026406482c0813300d4064844908ba117c26384630022107c01a811108c2207c04185f9053a011c56391af1eb602641a9834f236a46c40d4862907b211542288adb091615fa04cc9591852321463a8b87040a2c8a01ac4610022118c263881f08be020c20f845d089200d414e8047158e07f201ac6370baa1b7c01a89d7020500d6381814d0c6e0cd4228923b0e861b4c38b857f02a218a4372871b0b3209c2008c01102b60a9411381270242020404280350446050404191ad013219e422f84c709ca09ea04cc10311bd00460088099006205062858681115d047e501868c8023020c40f845f054a004404cc11f22ee0262008c4c708c2011c8278463053a117420f81e705fe004418e86fd02e6021c9f88959130a264c4c884b30bde47b204cc41f03ce117c04c832c81f723841104085a74a089a041c45f023e050426380830bf21864042841f0356047c79d81cc810703ec04186370bba18642af845d169a2e4207dc6410c6e18d4136841f066a0d141a38103029611742258c47147e141497286d30e861ce40a683cd01f61bfc116934325d9052e20f80850c823cec08f832d020618dc19a863508c609b422e8c4711aa1b4c3a186d10e7203cc03e8187079a314c37f83b3045a4b74976408588c6117c230826d010a)))) (q (q (ReplayFast.packedGroup 6 0x352c0d3c3d5001904e60f78138834707bc715419d9d023a241a88d32833319142d985f70b9a17d42e889d504fe156c2b8419582fa06720c9c09d1529062e0c58d1d03de38020c5c1f1109506264cb8e1682ff17d42fc847b0a1209fa0b7ce711bda0b346af40179a6634dc68e80171a41032602b85f70c9a17e40e4827b1c8a0cc41d98084817728a41868a1c815736a45498d2880b70f3c5a740438bee17d42b840238046010c5ec40238ace008a021c0230ad62f5c4f1804315e6176c5ed404f8dc602ea021c05b0086013c0558077095a004463340ab8952008c31b80c9054a19ea027c3230045010e02780ab0062010a027c04300b62a84136804e8087016c011804306462e2202dcaf300b618ec011856b17ae29c44f18ddd0f1647cc3bf8023095218ec5d6863717b62f4c7dd8e9480b7010c027c0230ad62f5c4f181bb041212a40e48b6904962eec1488e0904e9010e4f18023049218ec1498af280472f7401180430311008e0118bd702de2f745eb804f006d008e5ee85ed0046188c3e0818b032a1ec41c9858518e62c0431187bf0ece1c7c04e82a50326318c02d817f19e506562948687019e2f740c9c0830591062e5ee86230f7e14a42f680230ffe23b43d2417f886a09120bdc17b020105be0188036819706f4811853280f7033c7ab4059809e032c03d8058825f25c43d240cb81960a94112809985760a9404c40cb8bda01ec06786230f7e00c404f87a5019629ec091c58514fd032e03d80690b12305a04fcc6b00d225c204cc2a911d62b0c04981a303f101ee02786230f7e01ec15d84e30c22094407e84c3054a07e411280d52722024c9d3407b8f6a17b41d69311025e23e428887a4809f00ac023402f8682211c15f402b8056053c03d402b80f6099c03d80fd00f600c404c807b019616d40158677117600bc091804e805f00ac33b807b019616d445d8635017605fc0b4809f22160304005856d00f6158403d80cb0a8204dc015927b15820e2c1a482770cca05bc01788b505c20a04053822d0a96060e079811c82ff01ec0158ac10cee18d405d8111005f033c06581b3005d05be0678a971ead026630d853480f719dc15c80990e9a00ac04c816f056601ea0b7c2a32492025423f40c3a486188a04cc61101320a640b7809b01860acc15b817f25124374101416f805624749c1917681331cec061809901820bdc13b416b96e62bf46008bf512c61804692415585460b6c3ea40c38546089204ccbc9040501c678280708057139c30880c300564bac33b866b1a2a12f40aa9315013105561f18e1a813312f401280990406024c56a811116e6180412b861d0f7e1c7c37a8268818700ac06184bb246a173421d8d1481874bac012809915d218044b887b501462cb425982c51d6100ae3da809925d600944b8802b1556109c8ab850f175e05549bf83e307de028c1c38663151627f45678b99019e48f2015d2eb0132109c8ab83810186129425e82a3105a19dc31a80bb03621fcc04a8b4300560ea4236916882273aa45b54091830e044a004c1d5029e02442a080fd02d60024023416b83aa19cc1fb856b0ada057c1938c210cda2fb45ee8bfb180e161c20b8b74816f2bb40ec89ca812302dc07e8090816f15ac0a78297088e15b42b582a509ca059c05b414f83aa222431a8681029e207c3f5856d1a36002c0b590dc82db08b407b416b8f424a243ed415f903e00520a8c6331ad502d615d8613055d014e07e867300b2253200ac0b511d61ba438089ef01fa016402380b50ad63f5c7b98cd700a62284437888d002a2112029c0530ad60544224821482a303f402c89ef052e02da029c41f0c2218d42fb81ab0b6a014c3d381e6816b158431a867319920c84475883908be0d8c05a81650e95014e02986351f69053e15b85a90931022631187bf0bda1e9483984de8027022420e40018002004a0a6c0010d2d052e0008c4e8283000437b40e580020392006c001001904e60008b60824f0004678412180021b0a059c001016504760008d12822f00043dd411380021b82080c0010201043e0008688821b00040e8410b80021e2207cc001263503de00092e681af00043e940bf80024a1205bd3f1028a0152021c0f701f214a40558043021a2c9458093750bfa1efc05f82ff0c1e02dc00c80d6816f4a4428c858519d1010e07b84c308ba042c29480ab03961efc5928b1b16022c840218593016e2c62086c0f7021706f44f140f9836603de48b878d0db22f6a078c0fd0ae1036e26086b526c9035e42183090969023e068808f01ae2c34529824b1381035e06b80d11782092c4f440d7811e035c237894081af18ac329808f01a22a242e08529039201dc1688ab108e6444c0ca8abc81a70bac28740d18c562e12047c675011d02b631585ba811f02b4315808e815b18ac2a8408f8ca601dc1a586710c1217d404785af1d8214241ed8413054a11340d78c78811f194c03b834b0a52118419488eb08de119c04786710c6a17d42dd80d70215028631581fa811f302430480cf0ce2023c59b8bf3130e2e5461984ff0e3e1214510408f80ee0c2c067808f0f062c02047c077011e0c2c067940305a21dbc0de87251a4e2762047c9550ace18ac4c5808b125d022618585bf0c720e0a03ec5c105a101de604807700fa02ac2b78c0680fb15b41918c6c80f7) (q (ReplayFast.packedGroup 6 0x9ec634818b044228ec520828b0d35005e01c800d002e126c0cd801700722424006849b031a0204000864508ca070416a80f520e100e6006801709360f84000864b0bee193401c8227010a09ec25183850e5a42da01cc00d002e126c1b780010696132c2fa85f908ca11b40e0865300b201dc01c8ab9020e28ba01cc5f900021194067801706de0034265814709360d2c0e0865300ee124c3ba878f0bea11b402c80550ad230742fb8bfb145e04547668b58802f00e401e81f3000215a4006864b0bee19142fc801705fe0da42d9859107d20dcc02c803f031609ec9cf83bb152900fe2fb85f51482317451d4017800217d401985691a760d2c006864b0bf234cc01f818b002e352c1f485af06e60ee46a080590722287201fc001006634dc2fb939f0392340410480dd1c820e5c0a4836d1a8100f60068001006615a41a580510b22001c01c8d371a4234ec6978063045a0f2c01e85af007e350469980eb072205ec68b403d801a132c3268d1d044200f201cc03906d6000201fc64d0bee17e402b827b0392064c9d3403980ba00040198569001a0144003834b007200fc071805b1c6638bc71d8e2b1c6e0f141178391020206146d0405b80020d2c2e685d30bea07bc116823b0d561c6412982cb13e60a34023403f8b5e014201cc03b007e00e46c1815b1ab9014600086450fad010e2fb85f5158e0b24566403d8bee17d42fc828b00b200f2020c2971cb100f609580d8800300046948001001a17e42fa80331a6e008c01e8d33069a35042848d0d0b5e352c1e9823108f604dc0a18d170306341a01ec0011a1a010c2fb85f90002010401e870b031501062a285f70bf20ca41d98051121235041978d3b01d60f0c13d8d211a3a02cc0bc8d16807b17e42fb8329071e00043858d011a3a244c046403388a20032000c00d08a2008c00684cb0bee17d42fc800100660d4c1a788ff1d36142406780c30d6100ce01185f70bf20ca400685f5033a3a0428485af1bd611ec749813704620f4c6d6811d1cba03cc0a18d828003008c00685f50bf20e3c000803306a60d3c74d85090b5e11ec75182311b6200f470881f1011a357c1d58e97079e035c6f6403d869e17dc0e481d31cbd00ce01185f9001a17d40ce8e810a12038c2d7847b1d2604dc11883d31b5a046c6e8803303de38ba019cdad0b5e3a4c11880331c1e035c6f540338b5e04dc00680331aba02746c94033871e192c2fb8645010e0dec1de82090382126c19f84ec80030e3c00685f70bea17e400080330a120ecc23d8d5f026e00f41bd820904262d54708403d83e2032470840338bf217dc325801b0bea3a6c019847b026e36c401e8e97078638cc08b81791bd900f62fc86450b66008c00685f7007900ce32285b30bf217dc325801b004600340198e97007b0bbc4848f0501de062435a81f102dd00ce0068ded09ea3a6c32285b301c617dc2fc864b00360e3c02e836f078648745a9875d0eb60b7c1fe80e506ee39c423e837d0d6900062fb85f90c96006c011864506a2010420493651bea00f45a98ea700660f2c02d8e17000204f46dc405b8bee09ea000cdf501c6017400681f10fa200043558e770e321ad41218b17012e0804728403d9bea00342fb85f905de24241d48f0501de362c70b86b5027e00f473b40418bf217dc0118351071e17d423d8137008236e402d8ea705de24247828d6505a6385a02dc02306a219142d981370bee17e4325801b06de0f2c1dd804300b638ec0ba811680b700341f485a5012a0352020c5f50bee173c2e685af154500360d680ab0332192c2fb864d0bea17e40068329076610240ee8172801b066405581ad00b606a40068041081201ac2fb85f9124a0cda035c0230bee17e420485af00d617dc2fc803f00da0f546518e4280db05f40a0806d0462390a036c17d01c213d402e85f500d901060d681a9033202ac02d864b0b9a19342fa85f90ba2116c23d8137028601e402086bb0c5101e602e8d971ae6038c2d78187107e37f497a823107aa03e2020c0ab035a17d42fc847b028604dc0d4819900b605f40208d6d0b5e36441ea81171af1010602d817d035a17d42fc847b026e06a40cc805d008232d435186fb25b220fc2d781a71b8101060d4804103de3682020c38f0352160c36792f5266a0ba402081ef1aa901060cc83ab00b605f40d480e100ba07bc0c5939f1c3e38dc1e68cb0801b17d42fc8deb001a102423d8137028636b46c18583245a1aa43478e2e801b37ac0718cfb004617342fa85f90bd6174400680cf08b611ec3148137028636b40768d831aba18542c1804125b201e2006c00d02160f344e48e84821737ac08585af1d25042e6d6813d09ea05f4071805d0bea08c4036c10b0dce0654165857c801b37ac0be805d1d0216bc1e88e93001a4bd46d6817f027a050c41f8d8280b706b405581a9033236f402d81ef1c7d016e6fc813d02f216bc75a823101c6008c2fa805b1d1e00fc1a7812700da3a7c1e782cb1d5644ec2a28e3f1b6a067a02dc2310bee17e419483a707663aac02d8d66835b0db40cc406d81c601b2055c199035239a46d481870b5e39ac1ea80ab022e000a0d4cd4703320fb42fb85f50bf209fc19a8361004606a420483291a66009c31186d506ad06a61b08d0d0bea17e423d8d29026e061c02f81431a2e341c41f92f50b5e) (ReplayFast.packedGroup 6 0x9602c881f007a01a402c8019004a00ac049c01904962f12034c01500b100f600c89ed007a186c0af8adc807b01645484019807a004400c403d8c461efc3b380690046024c0069089007a1f042f682cf17c1024e0348023007a1a6401e809300d2188c3df878d09c20064152808717e6008c31187bf18863232049c03d00d2008c31187bf0f1a1b245bd8bea80d3119402c80cf007a01a48398093113e28ac2dc8a1e8127016405840698b0a162c5f5803d803245dc00c803d0c461efc0888523106900f631187bf25221e3400c8b01046a161428c8238805b127c0064019807a048c016803d0032123431187bd122e4a443c685ed0f4a033c5418a7f10a2292453a85fd09c21b64201821905fe0c141878a7304b608dc404403d922e24e43c68b0111ae26da00cc61b0032117c01e80f100d100f622e802d0032188c3de91f30f82245c2f68123012600f400640938842123494885ed0f4a2a0c53f841114f900b631187c1122e1e3429485ed00b2131c049932525fe00340168aab0f4a0b3c43e893910b100b603f802d2622369c03482ff09c221aa049c2c90576016431187c1122e1e3429485ed0126117c1d68069026629fc2c284e102a20bfc006809d898e0204210883109a2059419240938c461f0448b809d0a522aac2f68093067a02aa04eca7312722bd2049c52900d2027c051862114e50226218805908fa12b40444061860e008a02bc01d054618fc31a8637001a015c5d2822100c22a7c16c85131ce6311c1c4871680c3015c15182210c7e082416586ff00c208b49a883f905b24d0c2cd81f5017d015e31f8057026e190431b8635003a0a8c1658a9f05b2144c0aa8c47013a086c1c486dd07f21bfc39c826f2686251c03092950a8d015e08186410c6e18fc10482cb02aa0fe4049809d04360e344a3859b2686031c39c8b4901ee0f34137401d829e119c261801d077e02ec04992d304120b2c14d88e700ce0f0402b86dd134e1bfc1c680e702d902ee261848700ad0076151818f08ea11e40a781710176009c360801c8177053c23c847502e20ca406a409b8366026c60c898d037a02ea06ac70300ed0326340804281871a04059c2a500f902be18481ce81571ed40064001800203ea04bc00115b5023e000842c810f000425b4085800206ba040c00111f501f60008ad880f3000462b4077800204b2039c0010d7d01b60008d4880d7000417940638002483a02ec00122c9016e0008d9880af00049194051800236ca023c0010355010e0008650807b05440514021803e00842934025903e29ea00ec047007a0074021802502d5010e0008156803b1174012802b10e600740218bb3174229a4839404380460094021801d10e6003402b802b00a21f1c3c387bd0e4e47cc3df87730f8217b4300825704fa028c0a8805b15a61624676405b895613340fb886514c243fc1d082ad05561d541f98121021a166494581590d4212442b9841b06f1015e2ab802516e501469ba8ac4807b118c000803d09920a8c00e8043004a00ac0e486810ca22b644d086e3001a121c05780df01b2105c25693750a9e41cc3df87050ee6051c24a85750fb900f63a6801d804a00740158c1a803b007401e8011050d00f62318001004600749ba87bd23e61efc3b38051004a1a0401e842d193a2fcc652800c80a3027402884ef160d014630d829b0aa10076000805109860a84012802b00ae04440f088e7054e39cc3d58c170b2630548478221003a4ac202bc05126ea1efc38f8171008600945b981eb1a690146012802b000233b49698683054212dc096873b001a312c28980db07121a746544043804a2bf201ec00105461a043f68ad9001900ee49782f1141d00e62dd8022806711bc0324017819e10da006caf9001a11bc019800d0ace019400b81bf001a00e401d804305a200f2021ccb3097e288201dc7950e4a2a3c135403988c2003200bc065001a010c01c8011006600ec5f9856f0046005c516403b93d20034235802300ca010c01c8011019e0a9401d862f0bb6005c11e89c720aa321a01cc039157e0194006846b08c2008c03e8ab08087119c006403b801a30240478032807315ac006403380660036603800d181201640af8c01001a301c6048059103e057c01d845d007100ee0068c071812016440f88d114ed0036603804300ae301c53b80510076300405183f706b20032028c057180e17f431187bf25221e3453b81770c5e0044028405780ae29dc603804380863e2c57c40438ca6010a02bc0110002271c096800900ae30040678c070c461efc3b3871f0bfa18bc57c80a317e2091448385030b9214ba02bc009180e188c3df862f1802014657c8be308062fc2021cadd180101061bf8022807f0c2c011403d8ade008a01dc0fd180100e65298069168900ce2b58c00802f06f4168400da0e6161c55280091929001e2c18e4905d1000600086450fae003400b80010ad2001a00bc0170ba617d40198927008100ce00b8e2b045a34bc07181a300020d2c2fb85f90596094c38a86fb047637cc039803b1c1604dc1738d7e802f193432282d9007a003427384db0b5e00e4000801700660d2c2e985f5124e29bc14b80e31cc6372c0018e5f1cc20f0c1178181027100f62e989270c9a191416c804280730dbc00686450b660fa42c885f70c9a17d42fc80590e9e))) (q (ReplayFast.packedGroup 6 0x4e00b856f00460be400a856b0862033c05180130ce62bf430481e50065005e00782f9024e000400b80310032145c0128431019e00ac01080268057000400b802a804b000400b80310032003c01e858d004a036a01ec017000200c4091800f024e000400b803100420be400c851713b6009406740218032170c07880bb025e3b7200bc2f90ce618d40048063103e02cc00c811d002e2fcc077802101f1005e33980b3023a18d403180090032003c093848f017d005600a80fb0566000200ac03d014200f440f86350ce6018c2b78023002a0d54152807d001a2efc20b8bad0952003c17c804316262c2407f80168087010c648940308de25b2021c76b0f222f1c0f18bbc802b00f440f8bbf0ce615ac30482f916223104237801512dd00f617c856b0ade000456b803d178a028c5788125169645b43ca87250f261db401182650b9232442308bbe807b003c5e3402f8f2a1c940654021847a01a200fc62b225d00560f28bc480030054304800f0ce618d42b788eb009a007c000844d0cce0084011856b0c5616bc01e85ba80430054304802f0ce6013431a800f0ade23ac00f8001089a199c2148023008615ac15282950b5e01c42dd401f812e0d22000c0150c1215ac3398635003e0a940428000803f0054017804d003e15bc011856b05f218ac0e489df27ba1a2c098892e803f00542b780430c1215ac007863500d61d1c197801f04c2008402d404d88de0052021c461002900f60e4802311aa4fc40228108805f0054339862b1739007612b80b0802b007432d8014803b00540078127003a02dc0178002803b01640448611002a003c093801d0126022c017c03d052d007600781270a3a02c400781270ce6181c7d687230e3a1e743939251054e4cc44724015817e00742b682f90252007400480150ada02ac011805918b6003400e80530ce6023a00ec019003a0224014c1bd01e1007600c858b001e049c7be80f10032022424280b0801f0be433985a10e52003c2b0801d056a15a401180290ace042c00c8123135a016400681030a321b643c587930f2a1dfc3ac8725005e0c241b8815d015e0e8c078820d0242054c126402f822603d2014c01d0ace002a00ec00f0ce616842b0801d0ace00a42d9850f05f215a467780ed003201646e481b3088d00a617c86730c6a237c067401d803a159c0e493dd0111007600781c90ace15a4091829704da508c0118329022e42ac8aa8f370f5e4452007c00f0e52034c2d082f90ce618d42d983ff0816159c2b088030032016431885850a3200746648223019e009e09189da803b19cc2d085670ac2006406985b300b21464318856905f2193c00e8bdf0202006c97180dd25fe23cc00680d909561c3200ec6730b42159c15d8729056e0a5c06985b307fe102c4018561001e0a940e4802f27ba0202007c72901a61684339863500fe15842b38019014a16cc5ef83b50756014415b823f052e01642bc807b04e631f415280808017007402b868100c6003c00583ed0022053c01380c3001a008c00c805909c21e4c3ac876d039e422407c400b8d0200a4968800f0016053c008805700c60ca40618137004616cc5e480c70ae2050c2ad85250a962d24170828101e6224c11680a7012100a6008847b001f01640268569024e010c66882770802103c0338029001e053c00c82a10236030c2e5800d0f3203942a98141016d00a6444802880cf2224033873a808715a4150814f0d020b2c104859101ce1cec12192d1017a015435e85ab07820f9c14d826d258a221400880570086059c0b1811f01d6026c11580f70fc6083c665409b803213dc04d8c5c817b1cec1218889019a02f40608856819b15a439d84790d024b4414782a7029e00642c882a1024e172c3cc85ad0fca222454e85a7001e154c09581390186003447780cd01ad039e4448401081e2a7439d40e581ce053c00c82a1027e03920a0c139082e18cc0a780190ad2049c10880b0827f13344fb413988be02aa026c405009904ce2b481268033006460c40b7803202da097c019198104b600c8314825700640b0412780323072091c0190515048600c89fe804f0064013411d8032335a08dc0190f65045e00c88fe821b0064827410b80322ab2083c019158d040e00c8f728203006448d40fb80322f2a07cc019191d03d600c8b3281e3006458140ef80322cfa073c0191469039600c8a4481bb006442240db80322ae206cc01910dd035e00c8cae81ab006461240bf80322fb205dc019150102c600c8b78815700645fd409f80322d92049c01914d5022600c89f2810f006452d4081803226c203dc019139501a600c8a2880b30064610403d85461324040402b803200c463b402588be15c200cc02503aa00642f686230f8201ec006802b01260cf45f3402b80b200f4034802b00ee186c12083a507d501a600c807b001a016433f803d003a29ec03481c915fa02240dc804f17e901ee02c803d0c6e01dc03d82a3005501ee04380598146188c3df8059015606cc04f80190c461efc38f8afd04ca1724281807a813f00642f6809e8157188c3df80190bda027c5d28058813f027c60b8be70b0e04ba04fc01918e1024e3348c1680f700445fa405980b2006401289a100d201ea02cc0190bda188c3e080a300b221cc006815100d307a460b4059807a00ae00c809314f5) (q (ReplayFast.packedGroup 6 0xc41a482df1eba3be47b28edf0096017c0c380f3026a1b3c08781a10005003e13d801906910036009800f090e0032007c011002600140038017001e0114799400f8026001c005800f054a121c7ae8039004a00540368a86802f004400980050016003c00b8f5d27ba0cda00bc011000a004c005848700723ccc78f804d054a01b42234011801214c40098005000e002c0078cd506521c2c7998011002e013478f4017801e004c0059177065100468bb8044800b0014009807527ba0036004803d002e072402382a500422a6a002c0070016003c00680051ba634fc2964005801a002c002802b003e11448e089f50022028a00fc007005224ba006c0070016003401a892e801b002c0168023001a007c09e90c7005301d4003800b0051007e03a80070016007c014c02927e100b6004826d219244bc0708c97027a342a010c009007a0a245af8282803300240248282802f1204004c01d00110036003892e8013002c00d80210002004c01d82e313ea18bc00680090d22005c00780cf066e1e948b087e11232037c01f8549002300640084017802600041948017089224bc0198043018900260098037090e082446f800906520cdc7ae802d02ce3d3410e8ff0805b431c7ae905902760514497400d8076006c0108013000600dc24381c904f6082446f800901720cdc00690c71eba000411680e3049e1c6402786f90cbe374c017802d008246ec8de83cb0295013e01b804e80770084009803727ba09ec05c803b009f00e49da85b28077000400d86f90cbe374c2d7802d00750086264838f090e0004009802500120724001803327ba010c8af822d011a3fbc0b28145004101060278f5a8077000c0748041000607bc0374021804200ea026c021026101260108aa8808700841784009975a0022020c021159500fe0108124807b183400440378cf20022019c021058100b601082c6804f18ac004401788ee0022002c0090ade0012003c46f00110016004846f0012119c003800f005a399c9ea8017000a24bc0138063073a07b2013c00927aa065c8b3856b0089005e003800f005a4f5400b81ed125d005e1ce854122ee284492e4007801e033c899802d20be4f544a48e65237e01247b1804d08a243348e880f302f2160c367922d07fa1b1c3548119196a01840138007002e00747fb8259036a44ec8b388c1239a4e7c1e691a70aee0de2016c009005a399c9ea8029237e003c00e913b0ad62aec00a40318692003c69f402d9cce00e4014ccd511aa0024312853d00b9007e004862b003e236c011912c804b4484004402181a2002200ec5670011006e23380088033133401240118012182c26584cd08b6003489d802c801715bc004c00f015603c4010811500aa03c400d801900120a3c00e8001021a033c0c8800b00221ec4925805304c9008607880010012002c086801b019e0644008812c803703f4004800b0392048c15184c3007d006600080090016006456e81c8803300240058001011200a40678031013e021c3178033003600641888133004100c601880338012002c02940318012382401882a309920322018ce070052033c00d80090016004405f80ab006202ea014c089001203f40148e0900f100c600c812f006d008607780110081002607880090042033c01981910002004408680ab017618f43928001021a3b1c2e48fcf0111002601080cf00660044000810d0112002400c80290061008605580f101f600cc000801101aa010c07e862f003201dc02c80210a3212b40288a08806703ec0558043006602fc186803c80670bfc1fb8eed0065010e02180ba80a7004c0914051837a022201ec0090031004600d80190b0a0162007c011001e072401e404fa35e008c8d8403d88c2003c01e801108c60004027885f053a041c160812322bd013e09186e2801f117c230800e807b041401e404da37e3d8c01191c6807f1b8c064403d88c200f4041803f01f6010e1258088807f1a0409181c9009d00f62308083017500de1868030806700fc00c4015802a11c2018c5ef057900a60148018805f0f5c40c4023869e008a015c3530045009e1808022801b12f40064025884e0032010c6370019006e0008adc802f017c0a640158a521162009c00103a9003e01b80018042000400980170ade15ac55584c9001e02a4230801a801f008400b856b00262aac2b7800f0ce60054397913b1575005600b862b0ade008c01080ad05fe15ac17c81c9006224640098a570c1200543398635004e11dc012825504c601cc313402794ae182402281e508c22ada012c0170c5600842b58013155613243fd863520aa295c000863b08ee0b7455b80b5087e030404a8111142e05a495981a509363b02010c0170ad60a9411280990001004e00082f90146005400982bb002e15bc01186090ad6003c17c867300420724012847700ca00ac01384b309560034427802f133a26dc4f281bf0152027439780318c560422017c01500260084017824b149100be00b8013002a008433982f9001e15ac012847700ca182401580270956003421084c7037a4254398879724b500ae53d824b13d9009e013802b049626da015c93909fd009e41e837509fd00960678af717ea2fdc53a89e7005e12fa010c0170ade008c2b5800f0ce618d41528063175a207c39f84a917c22fd45fb852b0019) (ReplayFast.packedGroup 0 0x9c000801b003a0014003800b002600440068451001e3ccc00c800904da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37413 : (runProg 6 (evenMask 217) (s37413,get4 s37413 0) p37413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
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
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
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
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h24 h28 h29 h30 h64 h68 h75 h78 h80 h83 h84 h88 h90 h93 h107 h108 h116 h117 h118 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s37413 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3990,Z7016,(R u1 Z4 1)⟩,⟨(R Z1072 u117 117),(R Z5121 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 Z2062 120),(R (R Z5560 u29 29) u93 93),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3022 57),(R Z6350 u83 83),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4284 u90 90),Z7162,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1374,(R (R Z5233 u29 29) u93 93),Z1374,Z1374⟩,⟨Z2299,(R Z5703 u117 117),Z2299,Z2299⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6602,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4551,(R Z7357 u28 28),(R u1 Z404 1)⟩,⟨Z1714,(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),Z1714,Z1714⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z5954 u68 68),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3503,(R (R Z6759 u68 68) u75 75),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z719 7),Z4853,(R (R Z7591 u28 28) u83 83),(R u7 Z719 7)⟩,⟨Z1902,Z5435,Z1902,Z1902⟩,⟨Z2744,Z6136,Z2744,Z2744⟩,⟨Z3758,(R Z6866 u68 68),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4123 u84 84),Z7063,(R u65 Z23 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5149 u84 84),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u121 Z2115 121),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6404 u83 83),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4364,(R (R Z7196 u75 75) u80 80),(R u7 Z302 7)⟩,⟨(R u126 Z1541 126),Z5257,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2344,Z5736,Z2344,Z2344⟩,⟨Z3341,Z6644,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z473 78),Z4691,(R (R Z7417 u80 80) u83 83),(R u78 Z473 78)⟩,⟨Z1755,(R Z5358 u90 90),Z1755,Z1755⟩,⟨(R u121 Z2542 121),(R (R Z5978 u68 68) u83 83),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3566,(R (R Z6784 u68 68) u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z814 1),(R Z5061 u84 84),(R Z7643 u28 28),(R u1 Z814 1)⟩,⟨Z1946,Z5482,Z1946,Z1946⟩,⟨(R u120 Z2856 120),(R (R Z6182 u75 75) u83 83),(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3803,Z6895,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4171 u84 84),(R (R Z7097 u28 28) u83 83),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u108 Z2164 108),Z5632,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u126 Z3198 126),(R Z6440 u83 83),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4400 u29 29) u93 93),(R Z7232 u75 75),(R u71 Z322 71)⟩,⟨(R Z1601 u93 93),(R Z5288 u117 117),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u126 Z2388 126),Z5773,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3388,(R Z6717 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4776,(R Z7463 u80 80),(R (R Z572 u28 28) u44 44)⟩,⟨(R Z1790 u43 43),(R Z5381 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u116 Z2602 116),(R Z6010 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3649,(R (R (R Z6808 u28 28) u68 68) u83 83),Z3649,Z3649⟩⟩,⟨⟨Z887,(R (R Z5080 u84 84) u90 90),(R Z7745 u28 28),Z887⟩,⟨Z1977,(R (R Z5513 u29 29) u93 93),Z1977,Z1977⟩,⟨(R u57 Z2943 57),(R Z6230 u75 75),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3860,Z6920,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4226,(R Z7134 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5211,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z5666,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3247,(R Z6546 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R u7 Z339 7),Z4474,(R Z7271 u75 75),(R u7 Z339 7)⟩,⟨(R u1 Z1663 1),(R Z5314 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2435,Z5845,Z2435,Z2435⟩,⟨Z3445,(R Z6739 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4819 u29 29) u93 93),(R Z7523 u28 28),(R u78 Z686 78)⟩,⟨(R u108 Z1849 108),(R (R Z5413 u90 90) u117 117),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6076,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3696,(R (R Z6842 u28 28) u68 68),Z3696,Z3696⟩⟩,⟨⟨Z935,(R (R (R Z5102 u29 29) u84 84) u93 93),Z7784,Z935⟩,⟨(R u71 Z2018 71),(R (R Z5532 u29 29) u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2960 121),(R (R Z6298 u80 80) u83 83),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨Z3882,Z6953,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3998,(R (R Z7038 u75 75) u80 80),(R u1 Z11 1)⟩,⟨Z1076,(R Z5128 u84 84),Z1076,Z1076⟩,⟨(R u120 Z2070 120),(R (R Z5565 u29 29) u93 93),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z3045 121),(R Z6364 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4300 u90 90) u117 117),(R Z7179 u75 75),(R Z268 u14 14)⟩,⟨(R (R Z1391 u75 75) u83 83),Z5239,(R (R Z1391 u75 75) u83 83),(R (R Z1391 u75 75) u83 83)⟩,⟨Z2308,Z5710,Z2308,Z2308⟩,⟨Z3319,Z6610,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z422 65),Z4570,Z7367,(R u65 Z422 65)⟩,⟨Z1724,(R Z5341 u90 90),Z1724,Z1724⟩,⟨(R u108 Z2485 108),(R Z5959 u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3521,(R (R Z6766 u68 68) u83 83),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z725 7),Z4862,(R Z7597 u83 83),(R u7 Z725 7)⟩,⟨(R Z1921 u117 117),Z5453,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u62 Z2781 62),Z6149,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3763,(R Z6873 u68 68),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4134 u29 29) u84 84) u93 93),(R Z7074 u80 80),(R u65 Z28 65)⟩,⟨Z1129,(R Z5155 u84 84),Z1129,Z1129⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5596,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u116 Z3115 116),(R (R Z6412 u28 28) u83 83),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4375 u29 29) u93 93),(R (R Z7205 u28 28) u75 75),(R u7 Z308 7)⟩,⟨Z1560,Z5262,Z1560,Z1560⟩,⟨Z2348,Z5742,Z2348,Z2348⟩,⟨Z3355,Z6656,Z3355,Z3355⟩⟩,⟨⟨(R Z490 u90 90),(R Z4719 u117 117),(R Z7428 u80 80),(R Z490 u90 90)⟩,⟨Z1759,(R Z5365 u90 90),Z1759,Z1759⟩,⟨Z2560,(R (R Z5990 u28 28) u68 68),Z2560,Z2560⟩,⟨Z3579,(R (R Z6788 u68 68) u80 80),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z845 65),(R Z5066 u84 84),(R Z7649 u28 28),(R u65 Z845 65)⟩,⟨Z1952,(R Z5490 u117 117),Z1952,Z1952⟩,⟨(R u120 Z2860 120),(R (R Z6194 u28 28) u75 75),(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3821,(R Z6901 u75 75),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4187 u84 84),(R Z7102 u83 83),(R u1 Z44 1)⟩,⟨(R u24 Z1187 24),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u108 Z2177 108),(R Z5639 u117 117),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3203 126),Z6464,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4408 u29 29) u93 93) u117 117),(R (R Z7250 u28 28) u75 75),(R u71 Z327 71)⟩,⟨(R Z1605 u93 93),(R Z5294 u117 117),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z5785 u117 117),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3415,(R Z6723 u68 68),Z3415,Z3415⟩⟩,⟨⟨Z612,(R (R (R Z4785 u29 29) u90 90) u93 93),(R Z7469 u80 80),Z612⟩,⟨Z1814,(R (R Z5393 u90 90) u117 117),Z1814,Z1814⟩,⟨Z2629,(R Z6020 u68 68),Z2629,Z2629⟩,⟨Z3658,(R (R Z6812 u68 68) u83 83),Z3658,Z3658⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z7751 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1987 7),(R (R (R Z5517 u29 29) u93 93) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2947 57),Z6248,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3864,Z6927,Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z156,(R Z4238 u117 117),Z7140,Z156⟩,⟨(R Z1312 u28 28),(R Z5218 u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5681,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3259,(R Z6558 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R u7 Z343 7),Z4494,(R Z7284 u75 75),(R u7 Z343 7)⟩,⟨(R u1 Z1674 1),(R Z5321 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u107 Z2440 107),Z5852,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3470,(R Z6743 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R (R Z4824 u29 29) u93 93),(R Z7528 u28 28),(R (R u78 Z699 78) u80 80)⟩,⟨(R u116 Z1856 116),(R (R Z5419 u29 29) u93 93),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6092,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3710,(R Z6848 u68 68),Z3710,Z3710⟩⟩,⟨⟨Z943,(R (R (R Z5107 u29 29) u84 84) u93 93),Z7818,Z943⟩,⟨(R u71 Z2023 71),(R (R Z5537 u29 29) u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2964 121),(R Z6316 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z3895,(R Z6965 u83 83),Z3895,Z3895⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4018,(R (R Z7043 u28 28) u75 75),(R u1 Z15 1)⟩,⟨Z1082,(R Z5136 u84 84),Z1082,Z1082⟩,⟨(R u120 Z2076 120),(R (R Z5570 u29 29) u93 93),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6374,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4311 u90 90),(R Z7183 u75 75),(R u78 Z284 78)⟩,⟨Z1427,(R Z5243 u117 117),Z1427,Z1427⟩,⟨Z2318,Z5716,Z2318,Z2318⟩,⟨Z3323,Z6620,Z3323,Z3323⟩⟩,⟨⟨Z440,Z4627,(R (R Z7398 u80 80) u83 83),Z440⟩,⟨Z1734,(R Z5346 u90 90),Z1734,Z1734⟩,⟨(R u108 Z2497 108),(R Z5966 u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3545,(R Z6773 u68 68),Z3545,Z3545⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z4887,(R Z7606 u83 83),(R (R Z754 u75 75) u80 80)⟩,⟨Z1925,Z5462,Z1925,Z1925⟩,⟨Z2825,Z6166,Z2825,Z2825⟩,⟨Z3780,Z6885,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4142 u84 84),(R Z7079 u80 80),(R u65 Z32 65)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z5172 u84 84),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2136,Z5606,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6420 u83 83),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4383 u29 29) u93 93),(R Z7212 u75 75),(R u7 Z314 7)⟩,⟨Z1584,Z5269,Z1584,Z1584⟩,⟨(R u62 Z2360 62),Z5761,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3373,Z6680,Z3373,Z3373⟩⟩,⟨⟨(R Z515 u43 43),(R Z4756 u84 84),(R (R Z7447 u28 28) u80 80),(R Z515 u43 43)⟩,⟨Z1763,(R (R Z5369 u90 90) u117 117),Z1763,Z1763⟩,⟨(R Z2581 u52 52),(R Z5996 u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3616,(R Z6794 u68 68),Z3616,Z3616⟩⟩,⟨⟨(R Z859 u83 83),(R Z5071 u84 84),(R Z7734 u28 28),(R Z859 u83 83)⟩,⟨Z1961,(R Z5495 u117 117),Z1961,Z1961⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6206 u75 75),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩,⟨Z3833,(R (R Z6907 u28 28) u75 75),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4197 u29 29) u93 93),Z7110,(R u65 Z68 65)⟩,⟨(R (R u24 Z1206 24) u56 56),(R Z5198 u90 90),(R (R u24 Z1206 24) u56 56),(R (R u24 Z1206 24) u56 56)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5648 u117 117),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6474,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4418 u29 29) u93 93),(R (R Z7256 u28 28) u75 75),(R u71 Z331 71)⟩,⟨Z1633,Z5301,Z1633,Z1633⟩,⟨Z2417,Z5821,Z2417,Z2417⟩,⟨Z3425,(R Z6728 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R Z625 u29 29),(R Z4798 u90 90),(R Z7487 u80 80),(R Z625 u29 29)⟩,⟨Z1825,(R Z5398 u90 90),Z1825,Z1825⟩,⟨(R Z2634 u52 52),Z6032,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3668,(R (R Z6819 u28 28) u68 68),Z3668,Z3668⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5089 u84 84),(R Z7760 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),(R (R Z5522 u29 29) u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2952 121),Z6262,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3874,(R (R Z6933 u80 80) u83 83),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z164,Z4251,Z7149,Z164⟩,⟨Z1355,(R (R Z5223 u29 29) u93 93),Z1355,Z1355⟩,⟨(R u108 Z2279 108),Z5687,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z3291 126),Z6574,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z387,Z4514,(R Z7300 u80 80),Z387⟩,⟨(R u65 Z1694 65),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u107 Z2446 107),(R Z5871 u117 117),(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3475,(R (R (R Z6749 u68 68) u75 75) u80 80),Z3475,Z3475⟩⟩,⟨⟨(R u78 Z703 78),Z4838,Z7547,(R u78 Z703 78)⟩,⟨Z1879,(R (R Z5424 u29 29) u93 93),Z1879,Z1879⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6108,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3733,(R Z6855 u68 68),Z3733,Z3733⟩⟩,⟨⟨(R u24 Z982 24),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2041,(R (R Z5543 u29 29) u93 93),Z2041,Z2041⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6326 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z3931,(R Z6993 u28 28),Z3931,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4030,(R Z7048 u75 75),(R u65 Z19 65)⟩,⟨Z1107,(R Z5142 u84 84),Z1107,Z1107⟩,⟨(R u57 Z2093 57),(R (R Z5575 u29 29) u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6384,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u78 Z290 78),Z4322,(R (R (R Z7192 u28 28) u75 75) u80 80),(R u78 Z290 78)⟩,⟨(R Z1443 u90 90),Z5248,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨Z2334,Z5730,Z2334,Z2334⟩,⟨Z3327,Z6632,Z3327,Z3327⟩⟩,⟨⟨(R Z462 u14 14),Z4666,(R Z7406 u80 80),(R Z462 u14 14)⟩,⟨Z1743,(R Z5352 u90 90),Z1743,Z1743⟩,⟨(R u57 Z2512 57),(R (R Z5971 u68 68) u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3550,(R (R Z6779 u68 68) u80 80),Z3550,Z3550⟩⟩,⟨⟨(R Z780 u14 14),(R (R Z5057 u84 84) u90 90),(R Z7613 u83 83),(R Z780 u14 14)⟩,⟨Z1935,Z5467,Z1935,Z1935⟩,⟨Z2839,(R (R Z6176 u75 75) u80 80),Z2839,Z2839⟩,⟨Z3786,(R Z6891 u28 28),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4158 u84 84),Z7089,(R u1 Z36 1)⟩,⟨(R u7 Z1146 7),(R (R Z5179 u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2159 u44 44),(R Z5613 u117 117),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u62 Z3181 62),(R Z6428 u83 83),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4392 u29 29) u93 93),(R (R Z7221 u75 75) u83 83),(R u71 Z318 71)⟩,⟨Z1589,Z5275,Z1589,Z1589⟩,⟨(R u126 Z2380 126),Z5767,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3382,(R Z6713 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z547,(R Z4767 u84 84),(R Z7453 u80 80),Z547⟩,⟨Z1771,(R Z5375 u90 90),Z1771,Z1771⟩,⟨Z2585,(R Z6004 u68 68),Z2585,Z2585⟩,⟨Z3642,(R Z6800 u68 68),Z3642,Z3642⟩⟩,⟨⟨Z875,(R (R Z5075 u84 84) u90 90),(R Z7740 u28 28),Z875⟩,⟨(R Z1971 u118 118),Z5508,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2939 57),(R Z6214 u75 75),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3840,(R Z6912 u75 75),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4212,(R Z7129 u28 28),(R Z87 u68 68)⟩,⟨(R u57 Z1244 57),(R (R Z5204 u90 90) u117 117),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2232 107),(R Z5659 u117 117),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3233 u64 64),(R Z6534 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4462,(R Z7262 u75 75),(R u7 Z335 7)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5308 u117 117),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨Z2430,(R Z5834 u117 117),Z2430,Z2430⟩,⟨Z3434,(R (R Z6733 u68 68) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4814 u29 29) u93 93),(R Z7495 u83 83),(R Z651 u93 93)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5406 u90 90),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2642 116),Z6056,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3677,(R Z6824 u68 68),Z3677,Z3677⟩⟩,⟨⟨Z926,(R Z5094 u84 84),Z7771,Z926⟩,⟨(R u71 Z2010 71),(R (R Z5527 u29 29) u93 93),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),Z6276,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3878,(R Z6940 u80 80),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4267 u90 90),Z7155,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1363 u28 28),(R (R Z5228 u29 29) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2286 108),(R Z5694 u117 117),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6584,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4528,Z7337,(R u1 Z396 1)⟩,⟨(R u65 Z1701 65),(R (R (R Z5332 u29 29) u90 90) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,Z5922,Z2463,Z2463⟩,⟨Z3495,(R (R (R Z6754 u28 28) u68 68) u75 75),Z3495,Z3495⟩⟩,⟨⟨(R u7 Z710 7),Z4843,(R Z7577 u83 83),(R u7 Z710 7)⟩,⟨Z1894,(R (R Z5429 u29 29) u93 93),Z1894,Z1894⟩,⟨Z2735,(R Z6118 u83 83),Z2735,Z2735⟩,⟨Z3739,(R Z6860 u68 68),Z3739,Z3739⟩⟩,⟨⟨(R Z1047 u29 29),(R Z5116 u84 84),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2054 u56 56),(R (R (R Z5547 u29 29) u93 93) u117 117),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6338 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z3955,(R Z6998 u28 28),Z3955,Z3955⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3994 u29 29) u93 93),Z7022,(R u1 Z5 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5123 u84 84) u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u120 Z2064 120),(R (R Z5561 u29 29) u93 93),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z3029 57),(R Z6352 u83 83),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4288 u90 90),Z7164,(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1388 u75 75) u83 83),(R (R Z5234 u29 29) u93 93),(R (R Z1388 u75 75) u83 83),(R (R Z1388 u75 75) u83 83)⟩,⟨Z2300,(R Z5704 u117 117),Z2300,Z2300⟩,⟨(R u126 Z3306 126),Z6604,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4559,(R Z7359 u28 28),(R u1 Z405 1)⟩,⟨Z1717,(R (R (R Z5338 u29 29) u90 90) u93 93),Z1717,Z1717⟩,⟨(R (R Z2480 u44 44) u64 64),(R Z5956 u68 68),(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3505,(R (R Z6761 u68 68) u75 75),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z720 7),(R Z4855 u117 117),(R (R Z7592 u28 28) u83 83),(R u7 Z720 7)⟩,⟨Z1908,Z5437,Z1908,Z1908⟩,⟨Z2745,Z6138,Z2745,Z2745⟩,⟨Z3759,(R Z6868 u68 68),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4124 u84 84),Z7065,(R u65 Z25 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R Z5150 u84 84),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u121 Z2117 121),(R (R (R Z5583 u29 29) u93 93) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z6409 u28 28) u83 83),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4370 u29 29) u93 93),(R (R Z7197 u75 75) u80 80),(R u7 Z304 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5258,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2345,Z5737,Z2345,Z2345⟩,⟨Z3351,Z6650,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z477 78),(R Z4694 u117 117),(R (R Z7418 u80 80) u83 83),(R u78 Z477 78)⟩,⟨Z1756,(R Z5361 u90 90),Z1756,Z1756⟩,⟨(R u121 Z2547 121),(R (R Z5980 u68 68) u83 83),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3568,(R (R Z6785 u68 68) u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z817 1),(R Z5062 u84 84),(R Z7644 u28 28),(R u1 Z817 1)⟩,⟨Z1949,Z5486,Z1949,Z1949⟩,⟨(R u120 Z2857 120),(R (R Z6184 u75 75) u83 83),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3805,Z6896,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4182 u84 84),(R Z7099 u83 83),(R u1 Z41 1)⟩,⟨(R u71 Z1175 71),(R (R Z5189 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2166 108),Z5633,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3199 126),(R Z6446 u83 83),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4403 u29 29) u93 93),(R Z7233 u75 75),(R u71 Z324 71)⟩,⟨(R Z1602 u93 93),Z5290,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5775 u117 117),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3390,(R (R Z6718 u68 68) u83 83),Z3390,Z3390⟩⟩,⟨⟨(R u108 Z588 108),Z4778,(R Z7465 u80 80),(R u108 Z588 108)⟩,⟨(R Z1791 u43 43),(R Z5390 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2611 u118 118),(R Z6011 u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3651,(R (R Z6809 u68 68) u83 83),Z3651,Z3651⟩⟩,⟨⟨Z897,(R (R Z5081 u84 84) u90 90),(R Z7747 u28 28),Z897⟩,⟨(R u7 Z1981 7),(R (R Z5514 u29 29) u93 93),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2944 57),(R Z6232 u75 75),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3861,Z6923,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4228,(R Z7136 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1296,Z5212,Z1296,Z1296⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5668 u117 117),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3255,(R Z6550 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),Z4482,(R Z7273 u75 75),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u1 Z1666 1),(R Z5316 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2437,Z5846,Z2437,Z2437⟩,⟨Z3446,(R Z6740 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4820 u29 29) u93 93),(R Z7524 u28 28),(R u78 Z687 78)⟩,⟨(R u116 Z1850 116),(R (R Z5414 u90 90) u117 117),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2694 116),Z6080,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3703,(R (R Z6843 u28 28) u68 68),Z3703,Z3703⟩⟩,⟨⟨Z938,(R (R (R Z5103 u29 29) u84 84) u93 93),Z7798,Z938⟩,⟨(R u71 Z2019 71),(R (R Z5534 u29 29) u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),(R (R Z6300 u80 80) u83 83),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3883,(R (R Z6961 u28 28) u83 83),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4002,(R Z7039 u75 75),(R u1 Z12 1)⟩,⟨(R u24 Z1077 24),(R Z5130 u84 84),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨(R u120 Z2072 120),(R (R Z5566 u29 29) u93 93),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6366,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4306 u90 90),(R Z7180 u75 75),(R Z269 u14 14)⟩,⟨(R (R Z1392 u75 75) u83 83),Z5240,(R (R Z1392 u75 75) u83 83),(R (R Z1392 u75 75) u83 83)⟩,⟨Z2310,Z5711,Z2310,Z2310⟩,⟨Z3320,Z6611,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z430 65),(R Z4575 u117 117),Z7371,(R u65 Z430 65)⟩,⟨Z1726,(R Z5342 u90 90),Z1726,Z1726⟩,⟨(R u108 Z2486 108),(R Z5960 u68 68),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3522,(R (R Z6769 u28 28) u68 68),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z745 71),Z4878,(R Z7598 u83 83),(R u71 Z745 71)⟩,⟨(R Z1922 u117 117),Z5454,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u62 Z2789 62),Z6150,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3775,(R Z6875 u68 68),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4135 u29 29) u84 84) u93 93),(R Z7075 u80 80),(R u65 Z29 65)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z5156 u84 84),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5598,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6414 u83 83),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4379 u29 29) u93 93),(R Z7207 u75 75),(R u7 Z309 7)⟩,⟨Z1571,(R Z5264 u117 117),Z1571,Z1571⟩,⟨(R u62 Z2351 62),(R Z5748 u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3357,Z6662,Z3357,Z3357⟩⟩,⟨⟨Z496,(R Z4751 u84 84),(R (R Z7444 u28 28) u80 80),Z496⟩,⟨Z1760,(R Z5366 u90 90),Z1760,Z1760⟩,⟨Z2566,(R (R Z5991 u28 28) u68 68),Z2566,Z2566⟩,⟨Z3610,(R (R Z6790 u68 68) u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z847 65),(R Z5067 u84 84),(R Z7651 u28 28),(R u65 Z847 65)⟩,⟨Z1954,Z5492,Z1954,Z1954⟩,⟨(R Z2877 u117 117),(R Z6200 u75 75),(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3823,(R (R Z6902 u75 75) u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4190 u90 90),(R Z7104 u83 83),(R u1 Z45 1)⟩,⟨(R u24 Z1193 24),(R Z5195 u90 90),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2187,(R Z5643 u117 117),Z2187,Z2187⟩,⟨(R u126 Z3205 126),Z6468,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4414 u29 29) u93 93),(R (R Z7251 u28 28) u75 75),(R u71 Z328 71)⟩,⟨Z1606,Z5296,Z1606,Z1606⟩,⟨Z2401,Z5788,Z2401,Z2401⟩,⟨Z3418,(R Z6724 u68 68),Z3418,Z3418⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4787 u90 90),(R Z7471 u80 80),(R (R Z620 u14 14) u29 29)⟩,⟨Z1818,(R Z5395 u90 90),Z1818,Z1818⟩,⟨Z2631,(R Z6026 u68 68),Z2631,Z2631⟩,⟨Z3661,(R (R Z6813 u68 68) u83 83),Z3661,Z3661⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5086 u84 84) u90 90),(R Z7753 u28 28),(R Z913 u84 84)⟩,⟨(R u7 Z1990 7),(R (R Z5519 u29 29) u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2948 57),(R Z6254 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3866,Z6929,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z161,(R Z4240 u117 117),Z7145,Z161⟩,⟨(R (R Z1314 u28 28) u30 30),Z5220,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z5683 u117 117),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨Z3260,(R Z6566 u28 28),Z3260,Z3260⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),(R Z4498 u117 117),(R Z7291 u75 75),(R u24 (R u7 Z344 7) 24)⟩,⟨(R u1 Z1675 1),(R Z5322 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2441,(R Z5858 u117 117),Z2441,Z2441⟩,⟨Z3471,(R Z6745 u68 68),Z3471,Z3471⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z4825 u29 29) u93 93),(R Z7530 u28 28),(R (R u78 Z700 78) u80 80)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z5420 u29 29) u93 93),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6100,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3712,(R Z6850 u68 68),Z3712,Z3712⟩⟩,⟨⟨(R u24 Z971 24),(R (R (R Z5108 u29 29) u84 84) u93 93),Z7820,(R u24 Z971 24)⟩,⟨Z2024,(R (R (R Z5538 u29 29) u93 93) u117 117),Z2024,Z2024⟩,⟨Z2965,(R Z6318 u80 80),Z2965,Z2965⟩,⟨(R Z3903 u84 84),(R Z6972 u28 28),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4022,(R Z7045 u75 75),(R u1 Z16 1)⟩,⟨(R u24 Z1088 24),(R Z5138 u84 84),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2078,(R (R Z5571 u29 29) u93 93),Z2078,Z2078⟩,⟨(R u121 Z3057 121),Z6376,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4314 u29 29) u93 93),(R Z7185 u75 75),(R u78 Z287 78)⟩,⟨Z1439,Z5245,Z1439,Z1439⟩,⟨Z2319,Z5725,Z2319,Z2319⟩,⟨Z3324,Z6626,Z3324,Z3324⟩⟩,⟨⟨Z450,Z4630,(R (R Z7401 u28 28) u80 80),Z450⟩,⟨Z1735,(R Z5347 u90 90),Z1735,Z1735⟩,⟨(R Z2504 u80 80),(R Z5968 u68 68),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3546,(R Z6774 u68 68),Z3546,Z3546⟩⟩,⟨⟨Z775,Z4892,(R Z7607 u83 83),Z775⟩,⟨Z1927,Z5463,Z1927,Z1927⟩,⟨Z2836,Z6168,Z2836,Z2836⟩,⟨Z3782,(R Z6886 u80 80),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4144 u84 84),(R Z7081 u80 80),(R u65 Z33 65)⟩,⟨(R u7 Z1141 7),(R (R Z5174 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2141,Z5609,Z2141,Z2141⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6422 u83 83),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4384 u29 29) u93 93),(R (R (R Z7217 u28 28) u75 75) u83 83),(R u7 Z315 7)⟩,⟨Z1585,Z5270,Z1585,Z1585⟩,⟨(R u62 Z2362 62),Z5763,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3375,Z6688,Z3375,Z3375⟩⟩,⟨⟨(R Z518 u43 43),(R Z4762 u84 84),(R (R Z7448 u28 28) u80 80),(R Z518 u43 43)⟩,⟨Z1764,(R Z5371 u90 90),Z1764,Z1764⟩,⟨(R Z2582 u52 52),(R Z5998 u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3619,(R (R Z6796 u28 28) u68 68),Z3619,Z3619⟩⟩,⟨⟨Z864,(R Z5072 u84 84),(R Z7735 u28 28),Z864⟩,⟨Z1963,Z5498,Z1963,Z1963⟩,⟨(R u120 (R (R Z2928 u88 88) u118 118) 120),(R Z6208 u75 75),(R u120 (R (R Z2928 u88 88) u118 118) 120),(R u120 (R (R Z2928 u88 88) u118 118) 120)⟩,⟨Z3835,(R Z6909 u75 75),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4199 u29 29) u93 93),Z7111,(R u65 Z69 65)⟩,⟨(R (R u24 Z1207 24) u56 56),(R Z5200 u90 90),(R (R u24 Z1207 24) u56 56),(R (R u24 Z1207 24) u56 56)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z5649 u117 117),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3211,Z6476,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4419 u29 29) u93 93),(R Z7258 u75 75),(R u71 Z332 71)⟩,⟨Z1639,Z5302,Z1639,Z1639⟩,⟨(R Z2423 u43 43),Z5822,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3427,(R Z6730 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R u78 Z626 78),(R (R Z4799 u29 29) u93 93),(R (R Z7491 u28 28) u83 83),(R u78 Z626 78)⟩,⟨Z1831,(R (R Z5399 u90 90) u117 117),Z1831,Z1831⟩,⟨(R Z2635 u52 52),(R Z6044 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3670,(R Z6821 u68 68),Z3670,Z3670⟩⟩,⟨⟨Z919,(R Z5090 u84 84),(R Z7762 u28 28),Z919⟩,⟨(R u7 Z1996 7),(R (R Z5524 u29 29) u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2953 121),Z6264,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3875,(R (R Z6936 u28 28) u80 80),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z166,(R (R (R Z4258 u29 29) u90 90) u93 93),Z7151,Z166⟩,⟨Z1358,(R (R Z5224 u29 29) u93 93),Z1358,Z1358⟩,⟨(R u108 Z2280 108),(R Z5689 u117 117),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6576,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4516,(R Z7301 u80 80),(R u1 Z389 1)⟩,⟨(R u65 Z1695 65),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2451,Z5890,Z2451,Z2451⟩,⟨Z3488,(R (R Z6750 u68 68) u75 75),Z3488,Z3488⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4839,Z7558,(R (R u78 Z704 78) u80 80)⟩,⟨Z1885,(R (R Z5425 u29 29) u93 93),Z1885,Z1885⟩,⟨Z2722,(R Z6110 u80 80),Z2722,Z2722⟩,⟨Z3735,(R Z6856 u68 68),Z3735,Z3735⟩⟩,⟨⟨Z1023,(R (R (R Z5113 u29 29) u84 84) u93 93),Z1023,Z1023⟩,⟨Z2048,(R (R Z5544 u29 29) u93 93),Z2048,Z2048⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6328 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z3935,(R Z6994 u28 28),Z3935,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4034 u117 117),(R Z7050 u75 75),(R u65 Z20 65)⟩,⟨Z1108,(R (R Z5144 u84 84) u117 117),Z1108,Z1108⟩,⟨(R u57 Z2100 57),(R (R Z5576 u29 29) u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3071,Z6392,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z291 78),Z4330,(R (R Z7193 u75 75) u80 80),(R u78 Z291 78)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5251,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2336,Z5731,Z2336,Z2336⟩,⟨Z3333,Z6634,Z3333,Z3333⟩⟩,⟨⟨Z464,Z4668,(R (R (R Z7413 u28 28) u80 80) u83 83),Z464⟩,⟨Z1744,(R Z5353 u90 90),Z1744,Z1744⟩,⟨(R u57 Z2515 57),(R (R Z5972 u68 68) u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3551,(R (R (R Z6780 u68 68) u80 80) u83 83),Z3551,Z3551⟩⟩,⟨⟨(R Z782 u14 14),(R Z5058 u84 84),(R Z7622 u83 83),(R Z782 u14 14)⟩,⟨Z1936,(R Z5469 u117 117),Z1936,Z1936⟩,⟨Z2842,(R Z6178 u75 75),Z2842,Z2842⟩,⟨Z3787,Z6892,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4162 u84 84),Z7090,(R u1 Z37 1)⟩,⟨(R u7 Z1148 7),(R Z5181 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2160 u44 44),Z5615,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u62 Z3191 62),(R Z6430 u83 83),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4394 u29 29) u93 93),(R (R Z7222 u75 75) u83 83),(R u71 Z319 71)⟩,⟨Z1597,Z5276,Z1597,Z1597⟩,⟨(R u126 Z2382 126),Z5768,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3384,(R (R Z6714 u68 68) u75 75),Z3384,Z3384⟩⟩,⟨⟨Z548,(R Z4768 u90 90),(R Z7455 u80 80),Z548⟩,⟨(R Z1787 u43 43),(R Z5376 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R Z2586 u52 52),(R Z6006 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3644,(R Z6801 u68 68),Z3644,Z3644⟩⟩,⟨⟨Z877,(R (R Z5076 u84 84) u90 90),(R Z7741 u28 28),Z877⟩,⟨(R Z1974 u118 118),(R (R Z5509 u29 29) u93 93),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2940 57),(R Z6216 u75 75),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3854,(R Z6914 u75 75),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z88,Z4214,(R Z7130 u28 28),Z88⟩,⟨(R u57 Z1245 57),(R Z5206 u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z5661,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R Z3234 u64 64),(R Z6536 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4466,(R Z7265 u75 75),(R u7 Z336 7)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5309 u117 117),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨Z2431,Z5837,Z2431,Z2431⟩,⟨Z3437,(R Z6734 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4815 u29 29) u93 93),(R Z7496 u83 83),(R u78 Z683 78)⟩,⟨Z1845,(R Z5407 u90 90),Z1845,Z1845⟩,⟨(R u116 Z2645 116),Z6068,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3689,(R (R Z6839 u28 28) u68 68),Z3689,Z3689⟩⟩,⟨⟨Z928,(R Z5095 u84 84),Z7776,Z928⟩,⟨(R u71 Z2012 71),(R (R (R Z5528 u29 29) u93 93) u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),Z6284,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3879,(R Z6941 u80 80),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4271 u90 90),Z7157,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1364 u28 28),(R (R Z5229 u29 29) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2294 108),Z5696,(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R u126 Z3302 126),Z6592,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4530,(R Z7353 u28 28),(R u1 Z398 1)⟩,⟨(R u65 Z1704 65),(R (R (R Z5333 u29 29) u90 90) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2469,Z5923,Z2469,Z2469⟩,⟨Z3498,(R (R Z6756 u68 68) u75 75),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z713 7),Z4847,(R (R Z7588 u28 28) u83 83),(R u7 Z713 7)⟩,⟨Z1897,(R (R Z5430 u29 29) u93 93),Z1897,Z1897⟩,⟨Z2738,(R Z6120 u83 83),Z2738,Z2738⟩,⟨Z3750,(R Z6862 u68 68),Z3750,Z3750⟩⟩,⟨⟨(R Z1049 u29 29),(R Z5117 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2055 u56 56),(R (R Z5549 u29 29) u93 93),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3018,(R Z6340 u80 80),Z3018,Z3018⟩,⟨(R Z3978 u84 84),Z7002,(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3995 u29 29) u93 93),Z7024,(R u1 Z6 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5125 u84 84),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u120 Z2068 120),(R (R (R Z5562 u29 29) u93 93) u117 117),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z3031 57),(R Z6362 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4290 u90 90),Z7166,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1389 u83 83),Z5235,(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨Z2304,Z5707,Z2304,Z2304⟩,⟨Z3317,Z6606,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z418 65),Z4560,(R Z7361 u28 28),(R u65 Z418 65)⟩,⟨Z1720,(R (R (R Z5339 u29 29) u90 90) u93 93),Z1720,Z1720⟩,⟨(R u108 Z2481 108),(R Z5957 u68 68),(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3517,(R (R Z6763 u68 68) u75 75),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z722 7),Z4857,(R (R Z7594 u28 28) u83 83),(R u7 Z722 7)⟩,⟨Z1919,Z5448,Z1919,Z1919⟩,⟨(R u62 Z2777 62),Z6144,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3760,(R Z6869 u68 68),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4126 u84 84) u90 90),(R Z7070 u80 80),(R u65 Z26 65)⟩,⟨(R Z1127 u118 118),(R Z5151 u84 84),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u121 Z2119 121),(R (R Z5586 u29 29) u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R (R Z6410 u28 28) u83 83),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4371 u29 29) u93 93),(R (R Z7199 u75 75) u80 80),(R u7 Z305 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5260,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2346,(R Z5739 u117 117),Z2346,Z2346⟩,⟨Z3352,Z6652,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z479 78),Z4702,(R (R Z7424 u28 28) u80 80),(R u78 Z479 78)⟩,⟨Z1757,(R Z5362 u90 90),Z1757,Z1757⟩,⟨(R u121 Z2548 121),(R Z5984 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3570,(R (R Z6786 u68 68) u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z823 1),(R Z5063 u84 84),(R Z7646 u28 28),(R u1 Z823 1)⟩,⟨Z1950,Z5487,Z1950,Z1950⟩,⟨(R u120 Z2858 120),(R Z6187 u75 75),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3806,Z6898,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4184 u84 84),(R Z7100 u83 83),(R u1 Z42 1)⟩,⟨(R (R Z1177 u83 83) u88 88),(R Z5192 u84 84),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u108 Z2173 108),(R Z5634 u117 117),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u126 Z3200 126),(R Z6448 u83 83),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4404 u29 29) u93 93),(R (R Z7248 u28 28) u75 75),(R u71 Z325 71)⟩,⟨(R Z1603 u93 93),Z5291,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u126 Z2391 126),Z5777,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3412,(R Z6719 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R (R (R Z593 u68 68) u75 75) u80 80),Z4782,(R Z7467 u80 80),(R (R (R Z593 u68 68) u75 75) u80 80)⟩,⟨(R u107 Z1805 107),(R Z5391 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2613,(R Z6012 u68 68),Z2613,Z2613⟩,⟨Z3654,(R (R Z6810 u68 68) u83 83),Z3654,Z3654⟩⟩,⟨⟨Z909,(R (R Z5082 u84 84) u90 90),(R Z7748 u28 28),Z909⟩,⟨(R u7 Z1984 7),(R (R Z5515 u29 29) u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2945 57),(R Z6236 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3862,Z6925,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4230,Z7138,(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5215,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2273 107) 108),Z5670,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨Z3257,(R Z6551 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z341 7),Z4486,(R Z7275 u75 75),(R u7 Z341 7)⟩,⟨(R u1 Z1668 1),(R Z5317 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u107 Z2438 107),(R Z5848 u117 117),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3449,(R Z6741 u68 68),Z3449,Z3449⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4821 u29 29) u93 93),(R Z7525 u28 28),(R u78 Z695 78)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z5417 u90 90),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2695 116),Z6082,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3707,(R (R Z6845 u28 28) u68 68),Z3707,Z3707⟩⟩,⟨⟨Z940,(R (R (R Z5104 u29 29) u84 84) u93 93),Z7800,Z940⟩,⟨(R u71 Z2021 71),(R (R Z5535 u29 29) u93 93),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),(R Z6304 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3884,(R Z6963 u83 83),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4006,(R (R Z7040 u75 75) u83 83),(R u1 Z13 1)⟩,⟨(R u24 Z1079 24),(R Z5132 u84 84),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u120 Z2073 120),(R (R Z5567 u29 29) u93 93),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3048 121),Z6368,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z270,(R Z4308 u90 90),(R Z7181 u75 75),Z270⟩,⟨(R (R Z1393 u75 75) u83 83),Z5241,(R (R Z1393 u75 75) u83 83),(R (R Z1393 u75 75) u83 83)⟩,⟨Z2313,(R Z5713 u117 117),Z2313,Z2313⟩,⟨Z3321,Z6612,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z431 65),Z4586,Z7377,(R u65 Z431 65)⟩,⟨Z1729,(R Z5344 u90 90),Z1729,Z1729⟩,⟨Z2488,(R (R Z5962 u68 68) u75 75),Z2488,Z2488⟩,⟨Z3524,(R Z6771 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R u71 Z746 71),Z4881,(R Z7599 u83 83),(R u71 Z746 71)⟩,⟨(R Z1923 u117 117),Z5457,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u62 Z2790 62),Z6151,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3776,(R Z6882 u68 68),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4136 u29 29) u84 84) u93 93),(R Z7076 u80 80),(R u65 Z30 65)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z5165 u84 84),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨(R u121 Z2126 121),Z5602,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3124,(R Z6416 u83 83),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4380 u29 29) u93 93),(R Z7208 u75 75),(R u7 Z310 7)⟩,⟨Z1572,Z5266,Z1572,Z1572⟩,⟨(R u62 Z2354 62),(R Z5749 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3359,Z6664,Z3359,Z3359⟩⟩,⟨⟨Z499,(R (R Z4752 u84 84) u90 90),(R (R Z7445 u28 28) u80 80),Z499⟩,⟨Z1761,(R Z5367 u90 90),Z1761,Z1761⟩,⟨Z2570,(R (R Z5992 u28 28) u68 68),Z2570,Z2570⟩,⟨Z3613,(R (R Z6792 u68 68) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),(R Z5068 u84 84),Z7654,(R u65 Z854 65)⟩,⟨Z1955,Z5493,Z1955,Z1955⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6202 u75 75),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,⟨Z3824,(R Z6903 u75 75),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4192 u90 90),(R Z7106 u83 83),(R u65 Z66 65)⟩,⟨(R u24 Z1203 24),(R Z5196 u90 90),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5645,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u126 Z3206 126),Z6470,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4415 u29 29) u93 93),(R (R Z7252 u28 28) u75 75),(R u71 Z329 71)⟩,⟨(R u24 Z1614 24),Z5297,(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2404,Z5818,Z2404,Z2404⟩,⟨Z3422,(R Z6725 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R Z621 u14 14),(R Z4788 u90 90),(R Z7473 u80 80),(R Z621 u14 14)⟩,⟨Z1819,(R Z5396 u90 90),Z1819,Z1819⟩,⟨Z2632,(R Z6028 u68 68),Z2632,Z2632⟩,⟨Z3663,(R (R Z6815 u68 68) u83 83),Z3663,Z3663⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5087 u84 84) u90 90),(R Z7754 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R (R Z5520 u29 29) u93 93),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),(R Z6256 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3868,Z6931,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z162,Z4246,Z7146,Z162⟩,⟨Z1341,Z5221,Z1341,Z1341⟩,⟨(R u108 (R u107 Z2277 107) 108),Z5685,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨Z3261,(R Z6568 u28 28),Z3261,Z3261⟩⟩,⟨⟨(R u71 Z364 71),Z4506,(R (R Z7294 u80 80) u83 83),(R u71 Z364 71)⟩,⟨(R u65 Z1689 65),(R Z5325 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2443,(R Z5859 u117 117),Z2443,Z2443⟩,⟨Z3472,(R Z6747 u68 68),Z3472,Z3472⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4831,Z7533,(R (R u78 Z701 78) u80 80)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R (R Z5421 u29 29) u93 93),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6102 u75 75),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3713,(R Z6851 u68 68),Z3713,Z3713⟩⟩,⟨⟨Z973,(R (R (R Z5109 u29 29) u84 84) u93 93),Z7824,Z973⟩,⟨Z2030,(R (R Z5540 u29 29) u93 93),Z2030,Z2030⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6322 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z3915,Z6976,Z3915,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4023,(R Z7046 u75 75),(R u1 Z17 1)⟩,⟨(R u24 Z1089 24),(R Z5140 u84 84),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2083,(R (R Z5572 u29 29) u93 93),Z2083,Z2083⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6380,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4315 u29 29) u93 93),(R (R Z7188 u75 75) u80 80),(R u78 Z288 78)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5246,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨Z2320,Z5726,Z2320,Z2320⟩,⟨Z3325,Z6628,Z3325,Z3325⟩⟩,⟨⟨Z456,Z4647,(R Z7403 u80 80),Z456⟩,⟨Z1738,(R Z5350 u90 90),Z1738,Z1738⟩,⟨Z2507,(R (R Z5969 u68 68) u80 80),Z2507,Z2507⟩,⟨Z3547,(R Z6776 u68 68),Z3547,Z3547⟩⟩,⟨⟨Z777,Z4893,(R Z7609 u83 83),Z777⟩,⟨Z1928,Z5465,Z1928,Z1928⟩,⟨Z2837,(R Z6172 u75 75),Z2837,Z2837⟩,⟨Z3783,(R Z6888 u83 83),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4146 u84 84),(R Z7085 u28 28),(R u65 Z34 65)⟩,⟨(R u7 Z1143 7),(R Z5176 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2145,Z5610,Z2145,Z2145⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6424 u83 83),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4390 u29 29) u93 93),(R (R Z7219 u75 75) u83 83),(R u7 Z316 7)⟩,⟨Z1586,Z5271,Z1586,Z1586⟩,⟨(R u62 Z2365 62),(R Z5764 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3378,Z6706,Z3378,Z3378⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4764 u84 84) u117 117),(R (R Z7450 u28 28) u80 80),(R Z519 u43 43)⟩,⟨Z1765,(R Z5372 u90 90),Z1765,Z1765⟩,⟨(R Z2583 u52 52),(R Z6000 u68 68),(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3620,(R Z6797 u68 68),Z3620,Z3620⟩⟩,⟨⟨Z866,(R (R Z5073 u84 84) u90 90),(R Z7736 u28 28),Z866⟩,⟨Z1965,Z5502,Z1965,Z1965⟩,⟨(R u57 Z2936 57),(R Z6210 u75 75),(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3837,(R Z6910 u75 75),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4200 u29 29) u93 93),Z7112,(R u65 Z70 65)⟩,⟨Z1235,(R Z5201 u90 90),Z1235,Z1235⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5652,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3231,Z6484,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z333 71),Z4422,(R Z7259 u75 75),(R u71 Z333 71)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5305,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R Z2426 u43 43),Z5830,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3428,(R (R Z6731 u68 68) u75 75),Z3428,Z3428⟩⟩,⟨⟨(R u78 Z629 78),Z4805,(R Z7493 u83 83),(R u78 Z629 78)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5401 u90 90),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R Z2637 u52 52),(R Z6050 u83 83),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3672,(R Z6822 u68 68),Z3672,Z3672⟩⟩,⟨⟨Z922,(R Z5091 u84 84),(R Z7767 u28 28),Z922⟩,⟨(R u7 Z1997 7),(R (R Z5525 u29 29) u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2954 121),Z6268,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3876,(R Z6938 u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4259 u29 29) u90 90) u93 93),Z7152,Z194⟩,⟨Z1359,(R (R Z5225 u29 29) u93 93),Z1359,Z1359⟩,⟨(R u108 Z2281 108),Z5691,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u126 Z3293 126),Z6580,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4523,(R (R Z7322 u28 28) u83 83),(R u1 Z392 1)⟩,⟨(R u65 Z1698 65),(R (R (R Z5329 u29 29) u90 90) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2454,Z5898,Z2454,Z2454⟩,⟨Z3489,(R (R (R Z6751 u68 68) u75 75) u83 83),Z3489,Z3489⟩⟩,⟨⟨Z705,Z4841,(R (R Z7568 u28 28) u83 83),Z705⟩,⟨Z1888,(R (R Z5426 u29 29) u93 93),Z1888,Z1888⟩,⟨Z2725,(R Z6112 u80 80),Z2725,Z2725⟩,⟨Z3737,(R Z6857 u68 68),Z3737,Z3737⟩⟩,⟨⟨(R Z1044 u29 29),(R (R (R Z5114 u29 29) u84 84) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2052,(R (R Z5545 u29 29) u93 93),Z2052,Z2052⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6330 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z3943,(R Z6995 u28 28),Z3943,Z3943⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R Z7052 u75 75),(R u65 Z21 65)⟩,⟨Z1110,(R Z5146 u84 84),Z1110,Z1110⟩,⟨(R Z2105 u43 43),(R (R Z5579 u29 29) u93 93),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z6400,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u78 Z293 78),Z4347,(R (R Z7194 u75 75) u80 80),(R u78 Z293 78)⟩,⟨(R Z1445 u84 84),(R Z5254 u117 117),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2339,Z5732,Z2339,Z2339⟩,⟨Z3337,Z6636,Z3337,Z3337⟩⟩,⟨⟨(R Z466 u14 14),Z4670,(R (R Z7415 u80 80) u83 83),(R Z466 u14 14)⟩,⟨Z1746,(R Z5355 u90 90),Z1746,Z1746⟩,⟨(R u57 Z2518 57),(R Z5974 u68 68),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,(R (R Z6781 u68 68) u80 80),Z3563,Z3563⟩⟩,⟨⟨Z783,(R (R (R Z5059 u29 29) u84 84) u93 93),(R Z7624 u83 83),Z783⟩,⟨Z1937,Z5471,Z1937,Z1937⟩,⟨(R Z2848 u56 56),(R Z6179 u75 75),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3789,Z6893,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4166 u84 84),Z7092,(R u1 Z38 1)⟩,⟨(R u7 Z1149 7),(R Z5182 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2161,Z5625,Z2161,Z2161⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6432 u83 83),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4396 u29 29) u93 93),(R (R Z7224 u75 75) u83 83),(R u71 Z320 71)⟩,⟨Z1598,Z5285,Z1598,Z1598⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z5770 u117 117),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3385,(R Z6715 u68 68),Z3385,Z3385⟩⟩,⟨⟨Z551,(R (R Z4770 u29 29) u93 93),(R Z7461 u80 80),Z551⟩,⟨Z1788,(R Z5377 u90 90),Z1788,Z1788⟩,⟨(R u116 Z2589 116),(R Z6008 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3645,(R Z6803 u68 68),Z3645,Z3645⟩⟩,⟨⟨Z879,(R (R Z5077 u84 84) u90 90),(R Z7742 u28 28),Z879⟩,⟨(R Z1975 u118 118),(R (R Z5510 u29 29) u93 93),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2941 57),(R Z6222 u75 75),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3858,(R Z6916 u75 75),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4216,(R Z7131 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5207 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z5662,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R Z3235 u64 64),(R Z6538 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),Z4467,(R Z7267 u75 75),(R u24 (R u7 Z337 7) 24)⟩,⟨(R (R Z1658 u80 80) u88 88),Z5312,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u107 Z2433 107),(R Z5839 u117 117),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3441,(R (R Z6735 u68 68) u83 83),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4816 u29 29) u93 93),(R Z7502 u28 28),(R u78 Z684 78)⟩,⟨(R u108 Z1846 108),(R Z5410 u90 90),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2647 116),Z6070,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3690,(R (R Z6840 u28 28) u68 68),Z3690,Z3690⟩⟩,⟨⟨Z930,(R Z5096 u84 84),Z7777,Z930⟩,⟨(R u71 Z2013 71),(R (R Z5530 u29 29) u93 93),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2958 121),Z6292,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨Z3880,(R Z6946 u83 83),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4272 u90 90),Z7158,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1365 u28 28),(R (R Z5230 u29 29) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,Z5700,Z2295,Z2295⟩,⟨(R u126 Z3303 126),Z6599,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4539 u117 117),(R Z7355 u28 28),(R u1 Z401 1)⟩,⟨Z1706,(R (R (R Z5334 u29 29) u90 90) u93 93),Z1706,Z1706⟩,⟨(R (R Z2475 u44 44) u64 64),Z5930,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3500,(R (R Z6757 u68 68) u75 75),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z714 7),Z4848,(R (R Z7589 u28 28) u83 83),(R u7 Z714 7)⟩,⟨Z1898,Z5431,Z1898,Z1898⟩,⟨Z2740,Z6124,Z2740,Z2740⟩,⟨Z3756,(R Z6863 u68 68),Z3756,Z3756⟩⟩,⟨⟨Z1050,(R Z5119 u84 84),Z1050,Z1050⟩,⟨(R Z2056 u56 56),(R (R Z5550 u29 29) u93 93),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3019 57),(R Z6346 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z3979 u84 84),Z7003,(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3996 u29 29) u93 93),Z7026,(R u1 Z7 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5127 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2069,(R (R Z5564 u29 29) u93 93),Z2069,Z2069⟩,⟨(R u57 Z3033 57),(R Z6363 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z247,(R Z4291 u90 90),(R (R Z7175 u75 75) u83 83),Z247⟩,⟨(R Z1390 u75 75),Z5237,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2306,Z5709,Z2306,Z2306⟩,⟨Z3318,Z6609,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z421 65),Z4566,Z7364,(R u65 Z421 65)⟩,⟨Z1723,(R Z5340 u90 90),Z1723,Z1723⟩,⟨Z2482,(R Z5958 u68 68),Z2482,Z2482⟩,⟨Z3519,(R (R Z6764 u68 68) u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z723 7),Z4860,(R (R Z7596 u28 28) u83 83),(R u7 Z723 7)⟩,⟨(R Z1920 u117 117),Z5452,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2780 62),Z6148,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3762,(R Z6871 u68 68),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4130 u84 84),(R (R Z7072 u28 28) u80 80),(R u65 Z27 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R (R Z5153 u84 84) u117 117),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5592,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R (R Z6411 u28 28) u83 83),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4374 u29 29) u93 93),(R (R Z7202 u75 75) u83 83),(R u7 Z306 7)⟩,⟨Z1553,Z5261,Z1553,Z1553⟩,⟨Z2347,Z5741,Z2347,Z2347⟩,⟨Z3353,Z6654,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z484 78),Z4707,(R Z7427 u80 80),(R u78 Z484 78)⟩,⟨Z1758,(R Z5363 u90 90),Z1758,Z1758⟩,⟨(R Z2556 u117 117),(R (R Z5989 u28 28) u68 68),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3572,(R (R Z6787 u68 68) u80 80),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),(R Z5065 u84 84),(R Z7647 u28 28),(R u65 Z843 65)⟩,⟨Z1951,Z5488,Z1951,Z1951⟩,⟨(R u120 Z2859 120),(R Z6188 u75 75),(R u120 Z2859 120),(R u120 Z2859 120)⟩,⟨Z3818,Z6900,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4186 u84 84),(R Z7101 u83 83),(R u1 Z43 1)⟩,⟨(R u24 Z1184 24),(R Z5193 u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u108 Z2175 108),Z5636,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3202 126),Z6460,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4407 u29 29) u93 93) u117 117),(R (R Z7249 u28 28) u75 75),(R u71 Z326 71)⟩,⟨Z1604,Z5292,Z1604,Z1604⟩,⟨(R u126 (R u78 Z2393 78) 126),Z5778,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3413,(R (R Z6721 u28 28) u68 68),Z3413,Z3413⟩⟩,⟨⟨Z599,Z4783,(R Z7468 u80 80),Z599⟩,⟨(R u107 Z1808 107),(R Z5392 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2626,(R Z6018 u68 68),Z2626,Z2626⟩,⟨Z3656,(R (R Z6811 u68 68) u83 83),Z3656,Z3656⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R Z7749 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1986 7),(R (R Z5516 u29 29) u93 93),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2946 57),(R Z6244 u83 83),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3863,Z6926,Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z155,Z4234,Z7139,Z155⟩,⟨(R (R Z1311 u28 28) u30 30),Z5216,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5671,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3258,(R Z6552 u28 28),Z3258,Z3258⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),Z4490,(R Z7278 u75 75),(R u24 (R u7 Z342 7) 24)⟩,⟨(R u1 Z1672 1),(R Z5320 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u107 Z2439 107),(R Z5849 u117 117),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3469,(R Z6742 u68 68),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z696 78),(R (R (R Z4822 u29 29) u93 93) u117 117),(R Z7526 u28 28),(R u78 Z696 78)⟩,⟨(R u108 Z1855 108),(R (R Z5418 u29 29) u93 93),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6090,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3708,(R (R Z6847 u28 28) u68 68),Z3708,Z3708⟩⟩,⟨⟨Z942,(R (R (R Z5105 u29 29) u84 84) u93 93),Z7809,Z942⟩,⟨(R u71 Z2022 71),(R (R Z5536 u29 29) u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),(R (R Z6310 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3885,(R Z6964 u83 83),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4010,(R Z7041 u75 75),(R u1 Z14 1)⟩,⟨(R u24 Z1080 24),(R (R Z5134 u84 84) u117 117),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u120 Z2075 120),(R (R (R Z5568 u29 29) u93 93) u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3055 121),Z6370,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4310 u90 90),(R Z7182 u75 75),(R Z271 u14 14)⟩,⟨Z1426,Z5242,Z1426,Z1426⟩,⟨Z2316,Z5715,Z2316,Z2316⟩,⟨Z3322,Z6618,Z3322,Z3322⟩⟩,⟨⟨(R Z436 u75 75),Z4624,Z7383,(R Z436 u75 75)⟩,⟨Z1732,(R Z5345 u90 90),Z1732,Z1732⟩,⟨(R u108 Z2491 108),(R (R Z5964 u68 68) u75 75),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3528,(R Z6772 u68 68),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z751 71),Z4883,(R Z7605 u83 83),(R u71 Z751 71)⟩,⟨Z1924,(R Z5460 u117 117),Z1924,Z1924⟩,⟨(R u62 Z2792 62),Z6160,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3778,(R Z6884 u75 75),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4138 u84 84),(R Z7077 u80 80),(R u65 Z31 65)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R Z5170 u84 84),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨(R u121 Z2128 121),(R Z5604 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6418 u83 83),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4382 u29 29) u93 93),(R Z7210 u75 75),(R u7 Z311 7)⟩,⟨(R Z1577 u29 29),Z5267,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u62 Z2356 62),Z5752,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3372,Z6672,Z3372,Z3372⟩⟩,⟨⟨Z514,(R (R (R Z4754 u29 29) u84 84) u93 93),(R (R Z7446 u28 28) u80 80),Z514⟩,⟨Z1762,(R Z5368 u90 90),Z1762,Z1762⟩,⟨Z2579,(R Z5994 u68 68),Z2579,Z2579⟩,⟨Z3615,(R (R Z6793 u68 68) u83 83),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5069 u84 84) u117 117),(R Z7733 u28 28),(R u65 Z856 65)⟩,⟨Z1957,Z5494,Z1957,Z1957⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6204 u75 75),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,⟨Z3830,(R (R Z6904 u75 75) u83 83),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4196,(R Z7108 u28 28),(R u65 Z67 65)⟩,⟨(R (R u24 Z1205 24) u56 56),(R Z5197 u90 90),(R (R u24 Z1205 24) u56 56),(R (R u24 Z1205 24) u56 56)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z5646,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u126 Z3209 126),Z6472,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4416 u29 29) u93 93),(R (R Z7254 u28 28) u75 75),(R u71 Z330 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5299 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2411,(R Z5819 u117 117),Z2411,Z2411⟩,⟨Z3424,(R Z6726 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z4793 u90 90),(R Z7474 u80 80),(R (R Z623 u14 14) u29 29)⟩,⟨Z1822,(R Z5397 u90 90),Z1822,Z1822⟩,⟨Z2633,Z6030,Z2633,Z2633⟩,⟨Z3666,(R (R Z6817 u68 68) u83 83),Z3666,Z3666⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5088 u29 29) u84 84) u93 93),(R Z7756 u28 28),(R Z915 u90 90)⟩,⟨(R u7 Z1993 7),(R (R Z5521 u29 29) u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2951 121),Z6260,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3873,(R Z6932 u80 80),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z163,Z4248,Z7147,Z163⟩,⟨Z1352,(R (R Z5222 u29 29) u93 93),Z1352,Z1352⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5686,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3263,Z6572,Z3263,Z3263⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),Z4510,(R Z7299 u80 80),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨(R u65 Z1692 65),(R Z5326 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u107 Z2444 107),Z5868,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3473,(R (R Z6748 u68 68) u75 75),Z3473,Z3473⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4832,Z7541,(R (R u78 Z702 78) u80 80)⟩,⟨Z1871,(R (R Z5423 u29 29) u93 93),Z1871,Z1871⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6104 u75 75),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3715,(R Z6853 u68 68),Z3715,Z3715⟩⟩,⟨⟨(R u24 Z976 24),(R (R (R Z5110 u29 29) u84 84) u93 93),Z7834,(R u24 Z976 24)⟩,⟨Z2035,(R (R Z5541 u29 29) u93 93),Z2035,Z2035⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6324 u80 80),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z3919 u29 29) u93 93),(R Z6992 u28 28),(R (R Z3919 u29 29) u93 93),(R (R Z3919 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4026,(R Z7047 u75 75),(R u1 Z18 1)⟩,⟨(R Z1101 u30 30),(R Z5141 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2089 57),(R (R (R Z5573 u29 29) u93 93) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),Z6382,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z289,(R (R Z4316 u29 29) u93 93),(R (R (R Z7189 u75 75) u80 80) u83 83),Z289⟩,⟨(R (R Z1442 u84 84) u90 90),Z5247,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2330,(R Z5728 u117 117),Z2330,Z2330⟩,⟨Z3326,Z6630,Z3326,Z3326⟩⟩,⟨⟨(R Z461 u14 14),Z4654,(R Z7404 u80 80),(R Z461 u14 14)⟩,⟨Z1740,(R Z5351 u90 90),Z1740,Z1740⟩,⟨(R u57 Z2509 57),(R (R Z5970 u68 68) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3548,(R Z6778 u68 68),Z3548,Z3548⟩⟩,⟨⟨(R Z779 u14 14),Z4903,(R Z7611 u83 83),(R Z779 u14 14)⟩,⟨Z1931,Z5466,Z1931,Z1931⟩,⟨Z2838,(R (R Z6174 u75 75) u80 80),Z2838,Z2838⟩,⟨Z3784,Z6889,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z35,(R Z4150 u84 84),Z7088,Z35⟩,⟨(R u7 Z1145 7),(R Z5177 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2157 u44 44),Z5611,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6426 u83 83),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4391 u29 29) u93 93),(R (R Z7220 u75 75) u83 83),(R u7 Z317 7)⟩,⟨Z1588,(R Z5273 u117 117),Z1588,Z1588⟩,⟨(R u126 Z2377 126),Z5766,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,Z6708,Z3380,Z3380⟩⟩,⟨⟨Z546,(R Z4766 u84 84),(R (R Z7452 u28 28) u80 80),Z546⟩,⟨Z1768,(R Z5374 u90 90),Z1768,Z1768⟩,⟨(R Z2584 u52 52),(R Z6002 u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3633,(R Z6798 u68 68),Z3633,Z3633⟩⟩,⟨⟨Z873,(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),(R Z7738 u28 28),Z873⟩,⟨Z1968,(R Z5505 u117 117),Z1968,Z1968⟩,⟨(R u57 Z2938 57),(R Z6212 u75 75),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3839,(R Z6911 u75 75),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4206,(R Z7128 u28 28),(R u65 Z71 65)⟩,⟨(R u57 Z1239 57),(R Z5202 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2226 107),Z5657,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3232 u64 64),Z6492,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z334,Z4426,(R Z7260 u75 75),Z334⟩,⟨(R Z1655 u80 80),Z5306,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u107 Z2428 107),(R Z5833 u117 117),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3430,(R Z6732 u68 68),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z632 78),Z4806,(R Z7494 u83 83),(R u78 Z632 78)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5402 u90 90),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u116 Z2640 116),(R Z6052 u83 83),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3675,(R Z6823 u68 68),Z3675,Z3675⟩⟩,⟨⟨Z924,(R Z5092 u84 84),Z7770,Z924⟩,⟨(R u71 Z2007 71),(R (R Z5526 u29 29) u93 93),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z6272,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3877,(R Z6939 u80 80),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4266 u90 90),Z7153,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1361,(R (R Z5227 u29 29) u93 93),Z1361,Z1361⟩,⟨(R u108 Z2284 108),Z5692,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u126 Z3294 126),Z6582,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u1 Z395 1),Z4524,(R Z7326 u83 83),(R u1 Z395 1)⟩,⟨(R u65 Z1700 65),(R (R (R Z5330 u29 29) u90 90) u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2458,(R Z5902 u83 83),Z2458,Z2458⟩,⟨Z3491,(R (R Z6752 u68 68) u75 75),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z707 7),Z4842,(R Z7572 u83 83),(R u7 Z707 7)⟩,⟨Z1893,(R (R (R Z5427 u29 29) u93 93) u117 117),Z1893,Z1893⟩,⟨Z2729,Z6114,Z2729,Z2729⟩,⟨Z3738,(R Z6858 u68 68),Z3738,Z3738⟩⟩,⟨⟨Z1046,(R Z5115 u84 84),Z1046,Z1046⟩,⟨(R Z2053 u56 56),(R (R Z5546 u29 29) u93 93),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6332 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z3947,(R Z6996 u28 28),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4046,Z7062,(R u65 Z22 65)⟩,⟨Z1119,(R Z5147 u84 84),Z1119,Z1119⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5580 u29 29) u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6402 u83 83),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z296,Z4350,(R (R Z7195 u75 75) u80 80),Z296⟩,⟨(R (R Z1446 u84 84) u90 90),Z5256,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2342,(R Z5734 u117 117),Z2342,Z2342⟩,⟨Z3339,Z6642,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z467 78),(R Z4679 u117 117),(R (R Z7416 u80 80) u83 83),(R u78 Z467 78)⟩,⟨Z1750,(R Z5356 u90 90),Z1750,Z1750⟩,⟨(R u121 Z2541 121),(R Z5976 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3564,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3564,Z3564⟩⟩,⟨⟨Z811,(R Z5060 u84 84),(R Z7631 u83 83),Z811⟩,⟨Z1945,Z5472,Z1945,Z1945⟩,⟨(R Z2850 u56 56),(R Z6180 u75 75),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3801,Z6894,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4170 u84 84),(R Z7095 u83 83),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),(R (R Z5183 u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2162 u44 44),Z5630,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u126 Z3195 126),(R Z6438 u83 83),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4399 u29 29) u93 93),(R Z7230 u75 75),(R u71 Z321 71)⟩,⟨(R Z1600 u93 93),Z5286,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 Z2386 126),Z5772,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3386,(R (R Z6716 u68 68) u80 80),Z3386,Z3386⟩⟩,⟨⟨Z557,Z4772,(R Z7462 u80 80),Z557⟩,⟨(R Z1789 u43 43),(R Z5380 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u116 Z2590 116),(R Z6009 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3647,(R (R Z6806 u68 68) u83 83),Z3647,Z3647⟩⟩,⟨⟨Z882,(R (R Z5078 u84 84) u90 90),(R Z7743 u28 28),Z882⟩,⟨(R Z1976 u118 118),(R (R Z5511 u29 29) u93 93),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2942 57),(R Z6224 u75 75),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3859,(R Z6917 u80 80),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4224,(R Z7132 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1277 121),(R (R Z5208 u29 29) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2270 107) 108),Z5664,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨Z3246,(R Z6542 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u7 Z338 7),Z4470,(R Z7269 u75 75),(R u7 Z338 7)⟩,⟨Z1659,(R (R (R Z5313 u29 29) u90 90) u93 93),Z1659,Z1659⟩,⟨(R u107 Z2434 107),Z5842,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3443,(R (R Z6738 u28 28) u68 68),Z3443,Z3443⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4818 u29 29) u93 93),(R Z7522 u28 28),(R u78 Z685 78)⟩,⟨(R u116 Z1847 116),(R Z5411 u90 90),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2665 u83 83),Z6074,(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3691,(R (R Z6841 u28 28) u68 68),Z3691,Z3691⟩⟩,⟨⟨Z932,(R Z5100 u84 84),Z7782,Z932⟩,⟨(R u71 Z2016 71),(R (R Z5531 u29 29) u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2959 121),(R Z6294 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨Z3881,(R Z6949 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4282 u90 90),Z7160,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1368,(R (R (R Z5231 u29 29) u93 93) u117 117),Z1368,Z1368⟩,⟨Z2297,Z5701,Z2297,Z2297⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6600,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4540 u117 117),(R Z7356 u28 28),(R u1 Z402 1)⟩,⟨Z1712,(R (R (R Z5335 u29 29) u90 90) u93 93),Z1712,Z1712⟩,⟨(R (R Z2477 u44 44) u64 64),Z5942,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3501,(R (R Z6758 u68 68) u75 75),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z716 7),Z4849,(R (R Z7590 u28 28) u83 83),(R u7 Z716 7)⟩,⟨Z1899,Z5433,Z1899,Z1899⟩,⟨Z2741,Z6134,Z2741,Z2741⟩,⟨Z3757,(R Z6864 u68 68),Z3757,Z3757⟩⟩,⟨⟨(R Z1070 u93 93),(R Z5120 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u120 Z2059 120),(R (R Z5559 u29 29) u93 93),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3020 57),(R Z6348 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z3986 u90 90),Z7010,(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37413 ok37413)
