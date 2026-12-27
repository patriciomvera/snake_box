import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s40665 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567328546860) (lf 828743704423596040) (lf 57349)) (node (lf 30239321546787) (lf 100060390408232) (lf 7453376422963449479230) (lf 30239321546787)) (node (lf 112713566560397) (lf 864791188308705334) (lf 112713566560397) (lf 112713566560397)) (node (lf 1728691) (lf 1026943868799320160) (lf 1728691) (lf 1728691))) (node (node (lf 9740061023700435124228) (lf 9329164346) (lf 5534689831825006821388) (lf 9740061023700435124228)) (node (lf 12819226791) (lf 131949851967528) (lf 12819226791) (lf 12819226791)) (node (lf 119311441748167) (lf 123151745351738) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260685) (lf 1130525561656688652) (lf 3260685) (lf 3260685))) (node (node (lf 14161191059) (lf 8855211860285916020764) (lf 8191102047635353419796) (lf 14161191059)) (node (lf 32439015923739) (lf 8412679162496524402732) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913288357382577635406) (lf 8412634137495366893632) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3162439) (lf 134701180551200) (lf 3162439) (lf 3162439))) (node (node (lf 15944730714125) (lf 8486421093999130017820) (lf 909835981346619424) (lf 15944730714125)) (node (lf 55531042054213) (lf 112155286896692) (lf 55531042054213) (lf 55531042054213)) (node (lf 16644964580) (lf 131948912394312) (lf 16644964580) (lf 16644964580)) (node (lf 3441009) (lf 134703329247300) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1138821) (lf 116553870114827) (lf 7305604282303086018568) (lf 1138821)) (node (lf 22542605918217) (lf 963875879145439272) (lf 22542605918217) (lf 22542605918217)) (node (lf 16175079629) (lf 864791191127326774) (lf 16175079629) (lf 16175079629)) (node (lf 16712130791) (lf 1130485978969063432) (lf 16712130791) (lf 16712130791))) (node (node (lf 80999653353768227677749252) (lf 112157300195339) (lf 7231817308207136849932) (lf 80999653353768227677749252)) (node (lf 11215908652483279650832) (lf 819749694074175532) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 1777753) (lf 1117009263874179130) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 1103490770289606676) (lf 3293463) (lf 3293463))) (node (node (lf 14295408773) (lf 85770363109404) (lf 8781541973183208931348) (lf 14295408773)) (node (lf 35738356211759) (lf 8855473077860397006892) (lf 35738356211759) (lf 35738356211759)) (node (lf 1859683) (lf 9150548936441364922432) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 134706147213344) (lf 3490125) (lf 3490125))) (node (node (lf 12819095707) (lf 1008892084881145884) (lf 7969849213937586257956) (lf 12819095707)) (node (lf 1026937276964839556) (lf 112157300195380) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 69826572574827) (lf 8265105231896812109908) (lf 69826572574827) (lf 69826572574827)) (node (lf 3219847) (lf 1130525565012131902) (lf 3219847) (lf 3219847)))) (node (node (node (lf 872488965) (lf 8456142859) (lf 6272640657369000624136) (lf 872488965)) (node (lf 783720904639398026) (lf 954875276826345512) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916691) (lf 8486457137089800208438) (lf 14295916691) (lf 14295916691)) (node (lf 2007277) (lf 1130512367248523272) (lf 2007277) (lf 2007277))) (node (node (lf 647185) (lf 1035951068658057312) (lf 7453232280287582666764) (lf 647185)) (node (lf 1499191) (lf 1035922479140782124) (lf 1499191) (lf 1499191)) (node (lf 136904298930391) (lf 1035951066443415610) (lf 136904298930391) (lf 136904298930391)) (node (lf 3227943) (lf 138001058545686) (lf 3227943) (lf 3227943))) (node (node (lf 10134659209) (lf 963856087936090140) (lf 972878684648833046) (lf 10134659209)) (node (lf 1581121) (lf 1008906378532012084) (lf 1581121) (lf 1581121)) (node (lf 195719848296484) (lf 1035933475868033088) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490139) (lf 1130525563267301412) (lf 3490139) (lf 3490139))) (node (node (lf 3422855203) (lf 819749693805658152) (lf 7969849215037097885734) (lf 3422855203)) (node (lf 1035945575395639430) (lf 1035945568885194804) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110621361578709332299202606) (lf 1035944469642133588) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 85771235524636) (lf 1130525565549002822) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 13221601413) (lf 6040272907) (lf 1071957875511640072) (lf 13221601413)) (node (lf 1062944631225090188) (lf 7114276904) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307415701) (lf 105557948629050) (lf 119311307415701) (lf 119311307415701)) (node (lf 3285391) (lf 137998104789004) (lf 3285391) (lf 3285391))) (node (node (lf 139277) (lf 1026906483658653724) (lf 828747003763834900) (lf 139277)) (node (lf 135802505322647) (lf 954857684640268332) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305037) (lf 1117024657037197370) (lf 15101305037) (lf 15101305037)) (node (lf 3309873) (lf 1103472078994309146) (lf 3309873) (lf 3309873))) (node (node (lf 32437539397651) (lf 8486367050803601473564) (lf 7969903251635556663322) (lf 32437539397651)) (node (lf 13624713411) (lf 7114014772) (lf 13624713411) (lf 13624713411)) (node (lf 15504007335) (lf 1026938369496236104) (lf 15504007335) (lf 15504007335)) (node (lf 3359079) (lf 1130525563401519142) (lf 3359079) (lf 3359079))) (node (node (lf 29139809902627) (lf 3892740136) (lf 882809992917844030) (lf 29139809902627)) (node (lf 99740291233317385855918090) (lf 1117015860944044084) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 679987) (lf 1026938371241181270) (lf 679987) (lf 679987)) (node (lf 3892641799) (lf 5534653800828964536328) (lf 3892641799) (lf 3892641799))))) (node (node (node (node (lf 548869) (lf 864785690750451723) (lf 8191020976244990836744) (lf 548869)) (node (lf 88858040197222780681601030) (lf 4832313384) (lf 8781623061066245931070) (lf 88858040197222780681601030)) (node (lf 15906480325) (lf 100061598400566) (lf 15906480325) (lf 15906480325)) (node (lf 2007253) (lf 1080987063388291168) (lf 2007253) (lf 2007253))) (node (node (lf 79174032212100) (lf 918839882200645643) (lf 6124985642184786214924) (lf 79174032212100)) (node (lf 3154485289) (lf 94562832252972) (lf 3154485289) (lf 3154485289)) (node (lf 119311441649815) (lf 131948912115770) (lf 119311441649815) (lf 119311441649815)) (node (lf 3244303) (lf 1130488178797658132) (lf 3244303) (lf 3244303))) (node (node (lf 14161240211) (lf 864776894657495068) (lf 882806691967041556) (lf 14161240211)) (node (lf 483373) (lf 1035922479141044268) (lf 483373) (lf 483373)) (node (lf 15034212510) (lf 918839885556187200) (lf 15034212510) (lf 15034212510)) (node (lf 3293511) (lf 138000118136864) (lf 3293511) (lf 3293511))) (node (node (lf 2214830093) (lf 7896161312436369653788) (lf 828753601907441700) (lf 2214830093)) (node (lf 117111747289283) (lf 123151745351732) (lf 117111747289283) (lf 117111747289283)) (node (lf 1630363545429098538) (lf 136347898544200) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3391859) (lf 138002266783818) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1138823) (lf 6040223755) (lf 855758700152094728) (lf 1138823)) (node (lf 1400875) (lf 105560230330408) (lf 1400875) (lf 1400875)) (node (lf 16107962572) (lf 100061598515254) (lf 16107962572) (lf 16107962572)) (node (lf 16577781943) (lf 137997836353544) (lf 16577781943) (lf 16577781943))) (node (node (lf 112710479126669) (lf 1035944471588290644) (lf 101164465258508) (lf 112710479126669)) (node (lf 1466419) (lf 8486322023603420708908) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1035945568885194810) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244315) (lf 1130525562193559572) (lf 3244315) (lf 3244315))) (node (node (lf 1252030384766599174) (lf 7822239228152575868956) (lf 882787994900365334) (lf 1252030384766599174)) (node (lf 11732417495893935570990) (lf 1116987273641803820) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 7181492323) (lf 1080969471202115648) (lf 7181492323) (lf 7181492323)) (node (lf 3473749) (lf 1103475378200330276) (lf 3473749) (lf 3473749))) (node (node (lf 14966841503) (lf 8412724189696705167388) (lf 7969885242734605287460) (lf 14966841503)) (node (lf 56630151028807) (lf 963886874261880884) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129856897103) (lf 9150548947436481200212) (lf 62129856897103) (lf 62129856897103)) (node (lf 3408255) (lf 1103492972534120516) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1409392645) (lf 963870384875814966) (lf 7453232278088559411208) (lf 1409392645)) (node (lf 1417261) (lf 963886874261880872) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 9150548930943806783542) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 1130522262853320712) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187975) (lf 1117019160485757030) (lf 882806691430170636) (lf 1187975)) (node (lf 11437512784544503578646) (lf 94566456180780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101272277) (lf 123153758814266) (lf 15101272277) (lf 15101272277)) (node (lf 3408169) (lf 1103490770423824406) (lf 3408169) (lf 3408169))) (node (node (lf 14563860617) (lf 1035913683047759900) (lf 7969885235038023893014) (lf 14563860617)) (node (lf 532513) (lf 1080963973643681844) (lf 532513) (lf 532513)) (node (lf 15906676933) (lf 1080969472141819968) (lf 15906676933) (lf 15906676933)) (node (lf 3342687) (lf 134702523793446) (lf 3342687) (lf 3342687))) (node (node (lf 6644097059) (lf 918828887084204072) (lf 8781532975879558823974) (lf 6644097059)) (node (lf 48933166948361) (lf 117656200593460) (lf 48933166948361) (lf 48933166948361)) (node (lf 16108085422) (lf 1080980466318524500) (lf 16108085422) (lf 16108085422)) (node (lf 954848891969896476) (lf 1130522267282505802) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 1105927) (lf 126450682773511) (lf 7305793433487435923464) (lf 1105927)) (node (lf 385063) (lf 1035951066443415592) (lf 385063) (lf 385063)) (node (lf 9002984002601856041108) (lf 105559156588602) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3482023) (lf 1130494775330652172) (lf 3482023) (lf 3482023))) (node (node (lf 9731940489) (lf 6715389547731715719196) (lf 8191048004439824875540) (lf 9731940489)) (node (lf 9076626847213796245654) (lf 7822338316140471222316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832738461) (lf 954868679756546112) (lf 14832738461) (lf 14832738461)) (node (lf 3359031) (lf 138001058578458) (lf 3359031) (lf 3359031))) (node (node (lf 10404368996933625331722) (lf 864776898818342940) (lf 891802890870751264) (lf 10404368996933625331722)) (node (lf 14161600707) (lf 105557948629044) (lf 14161600707) (lf 14161600707)) (node (lf 16577781959) (lf 117656200593480) (lf 16577781959) (lf 16577781959)) (node (lf 3539303) (lf 138001058709546) (lf 3539303) (lf 3539303))) (node (node (lf 55528894341157) (lf 116553870114856) (lf 909834889216999492) (lf 55528894341157)) (node (lf 112163810721930) (lf 1117018059967332404) (lf 112163810721930) (lf 112163810721930)) (node (lf 2007267) (lf 1117015860944044122) (lf 2007267) (lf 2007267)) (node (lf 9328721960) (lf 6124949611188743929864) (lf 9328721960) (lf 9328721960))))) (node (node (node (node (lf 155659) (lf 94567060717612) (lf 6124994647185017716744) (lf 155659)) (node (lf 127005338427555) (lf 125351036928040) (lf 8781541999571487998020) (lf 127005338427555)) (node (lf 121509793800333) (lf 100062672142390) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147479) (lf 1035953267077333092) (lf 8121147479) (lf 8121147479))) (node (node (lf 352267) (lf 963875879145439243) (lf 7231790286609372577804) (lf 352267)) (node (lf 4362444841) (lf 94564040212524) (lf 4362444841) (lf 4362444841)) (node (lf 122609976533143) (lf 1008918473160097850) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178773) (lf 1130493676355878932) (lf 3178773) (lf 3178773))) (node (node (lf 46732801122309) (lf 963856087936040988) (lf 7305793440084505690132) (lf 46732801122309)) (node (lf 532509) (lf 94566456442924) (lf 532509) (lf 532509)) (node (lf 53332690018337) (lf 954868681233039424) (lf 53332690018337) (lf 53332690018337)) (node (lf 3490121) (lf 134703328296992) (lf 3490121) (lf 3490121))) (node (node (lf 121506572230797) (lf 8855392004271011168284) (lf 828755800930730020) (lf 121506572230797)) (node (lf 117111747289221) (lf 131948912115764) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177957) (lf 1117004865827717196) (lf 16175177957) (lf 16175177957)) (node (lf 3375481) (lf 134706147819630) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1204363) (lf 125351036878859) (lf 972852292208558088) (lf 1204363)) (node (lf 58827831894059) (lf 112155286896680) (lf 58827831894059) (lf 58827831894059)) (node (lf 1728595) (lf 100062672257078) (lf 1728595) (lf 1728595)) (node (lf 25233924214) (lf 1130494775062216712) (lf 25233924214) (lf 25233924214))) (node (node (lf 112711552835717) (lf 1008923973335646294) (lf 6125057699778824273932) (lf 112711552835717)) (node (lf 3691405347) (lf 864785690750566444) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769429) (lf 117656200593466) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211553) (lf 134700240994326) (lf 3211553) (lf 3211553))) (node (node (lf 12282159251) (lf 8412535038512355262492) (lf 7969732112650693017622) (lf 12282159251)) (node (lf 106115691372719) (lf 1116987274044571692) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007363) (lf 8855446067257749012544) (lf 15504007363) (lf 15504007363)) (node (lf 3424599) (lf 1130507971080994852) (lf 3424599) (lf 3424599))) (node (node (lf 1297071879269613584) (lf 1008892086894460956) (lf 828755801064947750) (lf 1297071879269613584)) (node (lf 98531217821732469624815622) (lf 1035944469373550644) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076833871) (lf 1008922871877861460) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539327) (lf 1130525565414785092) (lf 3539327) (lf 3539327)))) (node (node (node (lf 4630683653) (lf 9060286522) (lf 7305676339897124077576) (lf 4630683653)) (node (lf 3020201997) (lf 1035944469373550632) (lf 3020201997) (lf 3020201997)) (node (lf 1531272257522516036) (lf 1008906379203444790) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1720444884026638398) (lf 1130534357481406472) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1433739) (lf 85765396955164) (lf 7305793435686459179020) (lf 1433739)) (node (lf 105015777091751) (lf 864785692495446060) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909905995) (lf 125352782102586) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244331) (lf 1103500666028621846) (lf 3244331) (lf 3244331))) (node (node (lf 14564139157) (lf 85770363158556) (lf 891797393312579610) (lf 14564139157)) (node (lf 1581246) (lf 4832313396) (lf 1581246) (lf 1581246)) (node (lf 61029808365639) (lf 1008922871206674504) (lf 61029808365639) (lf 61029808365639)) (node (lf 3490145) (lf 1130511269750145062) (lf 3490145) (lf 3490145))) (node (node (lf 15235063971) (lf 1008900880973791272) (lf 8781541983078813581350) (lf 15235063971)) (node (lf 1477229061188648968) (lf 7114276916) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 24696987758) (lf 1117009264277127252) (lf 24696987758) (lf 24696987758)) (node (lf 1026906486007955484) (lf 1130534361910591562) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 581639) (lf 7114014731) (lf 8781532959386884407304) (lf 581639)) (node (lf 4228243499) (lf 1117018059967332392) (lf 4228243499) (lf 4228243499)) (node (lf 52232775721031) (lf 105560230330426) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178761) (lf 1130507969470382092) (lf 3178761) (lf 3178761))) (node (node (lf 1543675923) (lf 7527046286976412385308) (lf 972858889278324756) (lf 1543675923)) (node (lf 136902151184567) (lf 7896161321232462676012) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690001999) (lf 1026926274868215872) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162431) (lf 1103490770692259866) (lf 3162431) (lf 3162431))) (node (node (lf 711654513434574986) (lf 1008892084880998428) (lf 891803990382395424) (lf 711654513434574986)) (node (lf 8338874188302428700867) (lf 105559156588596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 123152416637000) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457387) (lf 1130514568553513002) (lf 3457387) (lf 3457387))) (node (node (lf 125905692565637) (lf 125351036878888) (lf 972886383511928902) (lf 125905692565637)) (node (lf 182524098199620) (lf 1117019159478976564) (lf 182524098199620) (lf 182524098199620)) (node (lf 2023651) (lf 126452293746778) (lf 2023651) (lf 2023651)) (node (lf 123154362794024) (lf 7453115184498247565320) (lf 123154362794024) (lf 123154362794024))))) (node (node (node (node (lf 548883) (lf 105557411659787) (lf 7453160220494521352200) (lf 548883)) (node (lf 1035927981061849222) (lf 136347495383080) (lf 8191264204709729747014) (lf 1035927981061849222)) (node (lf 7449731147) (lf 7896071254737473241142) (lf 7449731147) (lf 7449731147)) (node (lf 8523800631) (lf 1130480481410842632) (lf 8523800631) (lf 8523800631))) (node (node (lf 1400971) (lf 125353386082376) (lf 8191020978444014092300) (lf 1400971)) (node (lf 7583670289) (lf 94565113954348) (lf 7583670289) (lf 7583670289)) (node (lf 9076798002144061571222) (lf 963886874261880890) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162391) (lf 134702523645972) (lf 3162391) (lf 3162391))) (node (node (lf 14295408787) (lf 1035913683047710748) (lf 8781532965983954173972) (lf 14295408787)) (node (lf 1564735) (lf 8486529189186280128556) (lf 1564735) (lf 1564735)) (node (lf 15101321437) (lf 8265105220901695832128) (lf 15101321437) (lf 15101321437)) (node (lf 3293515) (lf 138002265882656) (lf 3293515) (lf 3293515))) (node (node (lf 120956816408716) (lf 8265105201110486532124) (lf 891813892295540772) (lf 120956816408716)) (node (lf 954875284410613892) (lf 963882476215304244) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676909) (lf 1026932873683042380) (lf 15906676909) (lf 15906676909)) (node (lf 3473785) (lf 1130512370872401982) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597587) (lf 136348502523956) (lf 7231862342004387381256) (lf 1597587)) (node (lf 90068884532267570048622602) (lf 126450682888232) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5704933395) (lf 9150503894947532996662) (lf 5704933395) (lf 5704933395)) (node (lf 16711884985) (lf 1130507969201946632) (lf 16711884985) (lf 16711884985))) (node (node (lf 7527046280383705464964) (lf 1080981567373705302) (lf 6272640659568023879692) (lf 7527046280383705464964)) (node (lf 100067571941522) (lf 963864884029112364) (lf 100067571941522) (lf 100067571941522)) (node (lf 12691900407449987498056) (lf 131948912263226) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3195173) (lf 1103473178237517846) (lf 3195173) (lf 3195173))) (node (node (lf 14429905047) (lf 864776894657544220) (lf 8191102048734865047574) (lf 14429905047)) (node (lf 105565935550622) (lf 918834384642424884) (lf 105565935550622) (lf 105565935550622)) (node (lf 55531981545509) (lf 1026926276613275712) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359067) (lf 1130512369127571492) (lf 3359067) (lf 3359067))) (node (node (lf 1297089473536073744) (lf 1116978477548781596) (lf 909828290939273254) (lf 1297089473536073744)) (node (lf 117661100425350) (lf 116556688949300) (lf 117661100425350) (lf 117661100425350)) (node (lf 69826438291535) (lf 8486529211176512684116) (lf 69826438291535) (lf 69826438291535)) (node (lf 116557292929035) (lf 1130514570432561222) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 11074084997) (lf 116553870163979) (lf 891813890416492552) (lf 11074084997)) (node (lf 130303739076749) (lf 1008923970718318632) (lf 130303739076749) (lf 130303739076749)) (node (lf 1531272257522401300) (lf 1026920777712959542) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3219847) (lf 1130485979237498892) (lf 3219847) (lf 3219847))) (node (node (lf 783713206245867654) (lf 918820090991149084) (lf 7231799298206673846292) (lf 783713206245867654)) (node (lf 135802102669463) (lf 864785693569187884) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558297154224275482) (lf 126452293746746) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178801) (lf 1103512760656707606) (lf 3178801) (lf 3178801))) (node (node (lf 118759605059732) (lf 7896071240443822080028) (lf 882806692369694746) (lf 118759605059732)) (node (lf 5033730115) (lf 6040272948) (lf 5033730115) (lf 5033730115)) (node (lf 13208400242012121219110) (lf 1117009263874179144) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424613) (lf 1130514568285077542) (lf 3424613) (lf 3424613))) (node (node (lf 12013887651) (lf 1080958476085461032) (lf 7969876238833885413418) (lf 12013887651)) (node (lf 58829979639883) (lf 1026943867054456884) (lf 58829979639883) (lf 58829979639883)) (node (lf 974931) (lf 117656200626262) (lf 974931) (lf 974931)) (node (lf 94567060045864) (lf 1130534362850115672) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 1630343) (lf 136347495383051) (lf 8781541966586139164680) (lf 1630343)) (node (lf 7449600047) (lf 126452293746728) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 112155286896698) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 1130512367516958732) (lf 3293449) (lf 3293449))) (node (node (lf 5570224147) (lf 8264916049926136627228) (lf 7969732111551181389844) (lf 5570224147)) (node (lf 4228341803) (lf 9150539918246993887276) (lf 4228341803) (lf 4228341803)) (node (lf 69825364451407) (lf 105561572573248) (lf 69825364451407) (lf 69825364451407)) (node (lf 3350935) (lf 1103500666297057306) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 85770363273244) (lf 108863999754272) (lf 1286173)) (node (lf 55531042021443) (lf 105560230330420) (lf 55531042021443) (lf 55531042021443)) (node (lf 16712081637) (lf 1117018059967332424) (lf 16712081637) (lf 16712081637)) (node (lf 3309935) (lf 1103512761998884906) (lf 3309935) (lf 3309935))) (node (node (lf 125355399856260) (lf 136347495333928) (lf 999917876880851032) (lf 125355399856260)) (node (lf 13758980293) (lf 8456585268) (lf 13758980293) (lf 13758980293)) (node (lf 2056403) (lf 131949851967578) (lf 2056403) (lf 2056403)) (node (lf 136348502523944) (lf 5534689829625983565832) (lf 136348502523944) (lf 136348502523944)))))) (node (node (node (node (node (lf 90117) (lf 94561892663307) (lf 7231790284410349322248) (lf 90117)) (node (lf 30239724216359) (lf 1026920777309929512) (lf 7969885257028256448574) (lf 30239724216359)) (node (lf 121509793849485) (lf 100060390441014) (lf 121509793849485) (lf 121509793849485)) (node (lf 9224480056518695862450) (lf 8855473106447699329120) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9740205138888510980100) (lf 105557948628999) (lf 5682263784414951669772) (lf 9740205138888510980100)) (node (lf 16040452263) (lf 819749693805723692) (lf 16040452263) (lf 16040452263)) (node (lf 122610110881991) (lf 125351037042746) (lf 122610110881991) (lf 122610110881991)) (node (lf 3293453) (lf 1130534357749841932) (lf 3293453) (lf 3293453))) (node (node (lf 10403111059) (lf 774704906270769180) (lf 8781397857995132813332) (lf 10403111059)) (node (lf 11584834533905444192282) (lf 9150548925446248644652) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123710025162911) (lf 8486421113790339317824) (lf 123710025162911) (lf 123710025162911)) (node (lf 3211591) (lf 137999715434528) (lf 3211591) (lf 3211591))) (node (node (lf 1946378261) (lf 918820093004709916) (lf 972886377069330464) (lf 1946378261)) (node (lf 55531042086981) (lf 116553870278708) (lf 55531042086981) (lf 55531042086981)) (node (lf 61030076801099) (lf 136347495776328) (lf 61030076801099) (lf 61030076801099)) (node (lf 3457393) (lf 134703463465030) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1204357) (lf 116557561364532) (lf 738665108095631368) (lf 1204357)) (node (lf 2751782921) (lf 105559156588584) (lf 2751782921) (lf 2751782921)) (node (lf 15101173905) (lf 8855301946572114755638) (lf 15101173905) (lf 15101173905)) (node (lf 16712130775) (lf 1103466580228128776) (lf 16712130775) (lf 16712130775))) (node (node (lf 81000833945388945089052676) (lf 963886874261880843) (lf 7305604284502109274124) (lf 81000833945388945089052676)) (node (lf 11216124825265393434640) (lf 7084369473998944649260) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 53332287348821) (lf 116556688949306) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326231) (lf 1130514567077117972) (lf 3326231) (lf 3326231))) (node (node (lf 117108525670533) (lf 819740897981153308) (lf 8191264177221939052564) (lf 117108525670533)) (node (lf 69823350956087) (lf 9150620983040286703660) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913040483) (lf 963875881829974080) (lf 6913040483) (lf 6913040483)) (node (lf 3375445) (lf 138004682096672) (lf 3375445) (lf 3375445))) (node (node (lf 14966579355) (lf 1035913683048022044) (lf 7305793448880598712356) (lf 14966579355)) (node (lf 1630279) (lf 1080976068271767604) (lf 1630279) (lf 1630279)) (node (lf 62129856929871) (lf 8412679184486756958292) (lf 62129856929871) (lf 62129856929871)) (node (lf 3416479) (lf 1130534361105285182) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1409359877) (lf 100064886734902) (lf 828753600028393480) (lf 1409359877)) (node (lf 95669055742090) (lf 1026932871938015272) (lf 95669055742090) (lf 95669055742090)) (node (lf 14430134467) (lf 954863183674900534) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 1103492968507588616) (lf 2007261) (lf 2007261))) (node (node (lf 647215) (lf 1117015861950873696) (lf 8191102043237306908684) (lf 647215)) (node (lf 30239992635415) (lf 94565114003500) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101272279) (lf 123152416636986) (lf 15101272279) (lf 15101272279)) (node (lf 3260711) (lf 1130507970141470742) (lf 3260711) (lf 3260711))) (node (node (lf 12416376981) (lf 85767947239452) (lf 999900282413105174) (lf 12416376981)) (node (lf 532543) (lf 1026920777309929524) (lf 532543) (lf 532543)) (node (lf 15369789637) (lf 1080969471202246720) (lf 15369789637) (lf 15369789637)) (node (lf 3211615) (lf 1130534359360454692) (lf 3211615) (lf 3211615))) (node (node (lf 6644080675) (lf 94561892663336) (lf 7305793449980110340134) (lf 6644080675)) (node (lf 48933166964805) (lf 117654858416180) (lf 48933166964805) (lf 48933166964805)) (node (lf 110621361574202983892762670) (lf 8855473099850629562452) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 85765799510027) (lf 1103512763877933126) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 11074183301) (lf 9328869434) (lf 7231979435594699227144) (lf 11074183301)) (node (lf 129753983254668) (lf 136347495645224) (lf 129753983254668) (lf 129753983254668)) (node (lf 121510330671253) (lf 918839882200645690) (lf 121510330671253) (lf 121510330671253)) (node (lf 3318163) (lf 1103472078054785036) (lf 3318163) (lf 3318163))) (node (node (lf 2214731785) (lf 85769020833820) (lf 7231817312605183361044) (lf 2214731785)) (node (lf 7010591510958326464662) (lf 1008900880974020652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 131949851967546) (lf 15101304989) (lf 15101304989)) (node (lf 3391797) (lf 1130493676758532122) (lf 3391797) (lf 3391797))) (node (node (lf 50031738724379) (lf 864776897476165660) (lf 747687700647411744) (lf 50031738724379)) (node (lf 14161584323) (lf 131948912001076) (lf 14161584323) (lf 14161584323)) (node (lf 16577847527) (lf 117654858416200) (lf 16577847527) (lf 16577847527)) (node (lf 3408231) (lf 1103512761730449446) (lf 3408231) (lf 3408231))) (node (node (lf 29140078370853) (lf 105557411659816) (lf 891817192172601406) (lf 29140078370853)) (node (lf 99740291233317385788735498) (lf 123153758814260) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1666396739890462770) (lf 1117010363385987158) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 3892641803) (lf 5682227753418909384712) (lf 3892641803) (lf 3892641803))))) (node (node (node (node (lf 155655) (lf 94564040146951) (lf 8781316786604770230280) (lf 155655)) (node (lf 88859811084653856798556166) (lf 117653516009512) (lf 7453376426261984362564) (lf 88859811084653856798556166)) (node (lf 13758931085) (lf 1008906378532044854) (lf 13758931085) (lf 13758931085)) (node (lf 2023543) (lf 1117015860944126048) (lf 2023543) (lf 2023543))) (node (node (lf 1138699) (lf 954868679756480519) (lf 6272559594774731063308) (lf 1138699)) (node (lf 4362461229) (lf 918828887084269612) (lf 4362461229) (lf 4362461229)) (node (lf 122609976631495) (lf 136347495497786) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260687) (lf 134700106776596) (lf 3260687) (lf 3260687))) (node (node (lf 7748434236364146507923) (lf 85766739230748) (lf 891813891221798932) (lf 7748434236364146507923)) (node (lf 483357) (lf 94565114265644) (lf 483357) (lf 483357)) (node (lf 123160269340830) (lf 7896161332227578953792) (lf 123160269340830) (lf 123160269340830)) (node (lf 3342663) (lf 16443179040) (lf 3342663) (lf 3342663))) (node (node (lf 1946329101) (lf 954848888949997596) (lf 7231871364596804927524) (lf 1946329101)) (node (lf 125907840311491) (lf 125351037042740) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630363545428901930) (lf 8265096220299510841420) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3424627) (lf 134704671424600) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1204359) (lf 9328869428) (lf 882780298318970888) (lf 1204359)) (node (lf 32438747504683) (lf 1080969471201902632) (lf 32438747504683) (lf 32438747504683)) (node (lf 15034056848) (lf 1008906378532159542) (lf 15034056848) (lf 15034056848)) (node (lf 16577650871) (lf 1103472077786349576) (lf 16577650871) (lf 16577650871))) (node (node (lf 112711552868493) (lf 116555346771979) (lf 882782497342226444) (lf 112711552868493)) (node (lf 3691421747) (lf 819749697295401004) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769431) (lf 117654858416186) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277083) (lf 1103512760522489876) (lf 3277083) (lf 3277083))) (node (node (lf 1252047976952643590) (lf 7896026204447548293148) (lf 891795194289324054) (lf 1252047976952643590)) (node (lf 11732696719620923932718) (lf 94566456573996) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 15504023779) (lf 1116998268757950528) (lf 15504023779) (lf 15504023779)) (node (lf 3490133) (lf 1130496975964553252) (lf 3490133) (lf 3490133))) (node (node (lf 999903581552459926) (lf 8486511165991677591580) (lf 8191246171619522560036) (lf 999903581552459926)) (node (lf 56630687899719) (lf 116554273030196) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574799) (lf 963886876946251860) (lf 69826572574799) (lf 69826572574799)) (node (lf 3441023) (lf 1103500669115629636) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2483134469) (lf 100064014286855) (lf 7969741112153366380552) (lf 2483134469)) (node (lf 3020251173) (lf 116554273030184) (lf 3020251173) (lf 3020251173)) (node (lf 48933972369429) (lf 963870384271835190) (lf 48933972369429) (lf 48933972369429)) (node (lf 1720444884563640414) (lf 1103503963624030216) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302673) (lf 136347495776263) (lf 891813890684928012) (lf 1302673)) (node (lf 11437512780695877238806) (lf 7527136367765052981292) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885013) (lf 1035953265466703930) (lf 16711885013) (lf 16711885013)) (node (lf 3457321) (lf 1130512368188047382) (lf 3457321) (lf 3457321))) (node (node (lf 14564139159) (lf 85769020981276) (lf 8191246163922941165590) (lf 14564139159)) (node (lf 12953567416) (lf 1116992771199516724) (lf 12953567416) (lf 12953567416)) (node (lf 15369543845) (lf 1117004865827602504) (lf 15369543845) (lf 15369543845)) (node (lf 3375457) (lf 138001058676774) (lf 3375457) (lf 3375457))) (node (node (lf 11208532131) (lf 954857684640038952) (lf 7453376409769309945894) (lf 11208532131)) (node (lf 1477229061188665412) (lf 123151745499188) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 131957436235950) (lf 1117009263874359380) (lf 131957436235950) (lf 131957436235950)) (node (lf 963856091224653852) (lf 1103503968053215306) (lf 963856091224653852) (lf 963856091224653852)))) (node (node (node (lf 73735) (lf 126450682773515) (lf 7453367386077380771848) (lf 73735)) (node (lf 516143) (lf 123152416636968) (lf 516143) (lf 516143)) (node (lf 9003002017000365523092) (lf 1008911876090232890) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 1103475376589717516) (lf 3514795) (lf 3514795))) (node (node (lf 1187981) (lf 774704901707366428) (lf 101165002129428) (lf 1187981)) (node (lf 9076653869361651826838) (lf 8265060173910305767468) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 963875879145504832) (lf 1826911) (lf 1826911)) (node (lf 3424567) (lf 1130507970409906202) (lf 3424567) (lf 3424567))) (node (node (lf 10404369013426366930954) (lf 918820090991411228) (lf 972867685371379744) (lf 10404369013426366930954)) (node (lf 15235342531) (lf 918839882200645684) (lf 15235342531) (lf 15235342531)) (node (lf 16577781927) (lf 123151745499208) (lf 16577781927) (lf 16577781927)) (node (lf 3359083) (lf 1130507971483648042) (lf 3359083) (lf 3359083))) (node (node (lf 88253503491431971867082756) (lf 117653515960360) (lf 999906881764573252) (lf 88253503491431971867082756)) (node (lf 13624688778) (lf 125352782102580) (lf 13624688778) (lf 13624688778)) (node (lf 2007251) (lf 125352782102618) (lf 2007251) (lf 2007251)) (node (lf 116557292929064) (lf 828739306377019400) (lf 116557292929064) (lf 116557292929064))))) (node (node (node (node (lf 286731) (lf 94567329153068) (lf 828744803935240200) (lf 286731)) (node (lf 127005875298467) (lf 126450682773544) (lf 7969903274725300846660) (lf 127005875298467)) (node (lf 8707854107422429315212) (lf 1080963973643714614) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8121147447) (lf 125352782151780) (lf 8121147447) (lf 8121147447))) (node (node (lf 614411) (lf 105561572507659) (lf 7305577262904345001996) (lf 614411)) (node (lf 3020234769) (lf 1008900880973856812) (lf 3020234769) (lf 3020234769)) (node (lf 135804116066455) (lf 112157300195386) (lf 135804116066455) (lf 135804116066455)) (node (lf 3195157) (lf 1103473178103300116) (lf 3195157) (lf 3195157))) (node (node (lf 10182836931262867980292) (lf 85767947190300) (lf 7453367392674450538516) (lf 10182836931262867980292)) (node (lf 434221) (lf 8412724198492798189612) (lf 434221) (lf 434221)) (node (lf 193520556818520) (lf 8855392024062220468288) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162443) (lf 138001863180320) (lf 3162443) (lf 3162443))) (node (node (lf 121506572181645) (lf 9150539909450900865052) (lf 7010528450110397169700) (lf 121506572181645)) (node (lf 125907840311429) (lf 136347495497780) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177933) (lf 8412724216084984234060) (lf 16175177933) (lf 16175177933)) (node (lf 3408249) (lf 138004682702958) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1335435) (lf 126450682724363) (lf 6125057697579801018376) (lf 1335435)) (node (lf 58827831861283) (lf 116553870278696) (lf 58827831861283) (lf 58827831861283)) (node (lf 5839167571) (lf 1116992771199664182) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161176) (lf 1130496974085505032) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 112711552966797) (lf 1008923973604081750) (lf 828752500785184780) (lf 112711552966797)) (node (lf 3691405331) (lf 94562832302124) (lf 3691405331) (lf 3691405331)) (node (lf 66526426865737) (lf 125351037190202) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244321) (lf 137998775877654) (lf 3244321) (lf 3244321))) (node (node (lf 14429642899) (lf 8486322014807327686684) (lf 828753600967917590) (lf 14429642899)) (node (lf 106115691372703) (lf 100059450884148) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007331) (lf 9150593972437638709312) (lf 15504007331) (lf 15504007331)) (node (lf 3178841) (lf 1103489671851704356) (lf 3178841) (lf 3178841))) (node (node (lf 1297089471455658000) (lf 1026906485403975708) (lf 855785095410728998) (lf 1297089471455658000)) (node (lf 98531217821735768226848774) (lf 116555346772020) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076833839) (lf 8855446078252865290324) (lf 61030076833839) (lf 61030076833839)) (node (lf 85770966892555) (lf 1103512763743715396) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 4630814725) (lf 4832313355) (lf 7453250292487068925960) (lf 4630814725)) (node (lf 368653) (lf 116555346772008) (lf 368653) (lf 368653)) (node (lf 1531272257522515988) (lf 9150593966940080570422) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162371) (lf 1103463281961631756) (lf 3162371) (lf 3162371))) (node (node (lf 1302663) (lf 85765799608348) (lf 7969876222341210996748) (lf 1302663)) (node (lf 105015777091735) (lf 8265006130714777223212) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 126450951569466) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260715) (lf 1130522263792844822) (lf 3260715) (lf 3260715))) (node (node (lf 14564139145) (lf 864776895194464284) (lf 972862187813208090) (lf 14564139145)) (node (lf 1581240) (lf 112155286782004) (lf 1581240) (lf 1581240)) (node (lf 61029808136231) (lf 1026937269984591944) (lf 61029808136231) (lf 61029808136231)) (node (lf 3514795) (lf 1103490771497566246) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 1026915279751708712) (lf 8191327237512327004198) (lf 11476983971)) (node (lf 1663051) (lf 131948912263220) (lf 1663051) (lf 1663051)) (node (lf 1974511) (lf 1026938369496268886) (lf 1974511) (lf 1974511)) (node (lf 1035913685262712860) (lf 1103503968992739416) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1122439) (lf 9329000506) (lf 7453376393276635529224) (lf 1122439)) (node (lf 7449468971) (lf 125352782102568) (lf 7449468971) (lf 7449468971)) (node (lf 52232775720983) (lf 1080969471201902650) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211529) (lf 1103489670241091596) (lf 3211529) (lf 3211529))) (node (node (lf 1812111379) (lf 7822194192156302082076) (lf 999880487445200916) (lf 1812111379)) (node (lf 16711622839) (lf 954857685043019820) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701911) (lf 1035933474257174592) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244351) (lf 1130512368456482842) (lf 3244351) (lf 3244351))) (node (node (lf 86871888846986) (lf 1035913683047874588) (lf 891806189405683744) (lf 86871888846986)) (node (lf 1613893) (lf 1008911876090232884) (lf 1613893) (lf 1613893)) (node (lf 16175128805) (lf 1080987063388209224) (lf 16175128805) (lf 16175128805)) (node (lf 3506539) (lf 1103500667370799146) (lf 3506539) (lf 3506539))) (node (node (lf 94569074278532) (lf 126450682724392) (lf 999907981276201030) (lf 94569074278532)) (node (lf 182524098199564) (lf 126452293746740) (lf 182524098199564) (lf 182524098199564)) (node (lf 2023635) (lf 131948912394330) (lf 2023635) (lf 2023635)) (node (lf 126452897726504) (lf 7969624018563054534664) (lf 126452897726504) (lf 126452897726504))))) (node (node (node (node (lf 548899) (lf 9060286516) (lf 8191029983444245594120) (lf 548899)) (node (lf 1035927981531652230) (lf 8456192040) (lf 8781560015069509140550) (lf 1035927981531652230)) (node (lf 6375989319) (lf 864791190053584950) (lf 6375989319) (lf 6375989319)) (node (lf 7986798679) (lf 1103463281693196296) (lf 7986798679) (lf 7986798679))) (node (node (lf 1663115) (lf 126452897726536) (lf 8781316788803793485836) (lf 1663115)) (node (lf 4362412049) (lf 1080958476085526572) (lf 4362412049) (lf 4362412049)) (node (lf 9076770979996205891734) (lf 1008922871206674490) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3211543) (lf 138001058529300) (lf 3211543) (lf 3211543))) (node (node (lf 117108525670547) (lf 85769020932124) (lf 7453376399873705295892) (lf 117108525670547)) (node (lf 35738356244535) (lf 9150611975841031946284) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321433) (lf 8412679173491640680512) (lf 15101321433) (lf 15101321433)) (node (lf 3342667) (lf 134704670638112) (lf 3342667) (lf 3342667))) (node (node (lf 990878240020267148) (lf 8412679153700431380508) (lf 972878685588357156) (lf 990878240020267148)) (node (lf 1026932878448541828) (lf 112156226453556) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906480301) (lf 9150621000632472748108) (lf 15906480301) (lf 15906480301)) (node (lf 3506553) (lf 1130514569895690302) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1597603) (lf 136347495333899) (lf 7305649318299359805448) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 7114129448) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107619411) (lf 918834387998048310) (lf 6107619411) (lf 6107619411)) (node (lf 1121531563521802424) (lf 1103489669972656136) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7527046286980976582794) (lf 1117010364392734806) (lf 828753600296828940) (lf 7527046286980976582794)) (node (lf 3557187621) (lf 94564040261676) (lf 3557187621) (lf 3557187621)) (node (lf 123709622509781) (lf 136347495645242) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227941) (lf 1130494776001740822) (lf 3227941) (lf 3227941))) (node (node (lf 100615985488019) (lf 85766739279900) (lf 855785094336987158) (lf 100615985488019)) (node (lf 105565935485086) (lf 954863182198259764) (lf 105565935485086) (lf 105565935485086)) (node (lf 195719848542276) (lf 1035933474525855808) (lf 195719848542276) (lf 195719848542276)) (node (lf 3391835) (lf 1130514568150859812) (lf 3391835) (lf 3391835))) (node (node (lf 1335331) (lf 85770363551772) (lf 972878685722574886) (lf 1335331)) (node (lf 126457193447558) (lf 117653784674356) (lf 126457193447558) (lf 126457193447558)) (node (lf 69826438291503) (lf 1026937270387376212) (lf 69826438291503) (lf 69826438291503)) (node (lf 123154362793995) (lf 1103500669249847366) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 13221568645) (lf 116557561364538) (lf 909828288926007304) (lf 13221568645)) (node (lf 95119165653132) (lf 1026938369496236072) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311307530437) (lf 1035927978309894198) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227907) (lf 1103466580496564236) (lf 3227907) (lf 3227907))) (node (node (lf 1187857) (lf 954848888546983964) (lf 8191029990041315360788) (lf 1187857)) (node (lf 105015642841239) (lf 8855301941074556616748) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224209946) (lf 131948912394298) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211569) (lf 1130534358420930582) (lf 3211569) (lf 3211569))) (node (node (lf 118759605059720) (lf 864776896402423836) (lf 891813891624452122) (lf 118759605059720)) (node (lf 5033746499) (lf 123151745237044) (lf 5033746499) (lf 5033746499)) (node (lf 13208400238163494748198) (lf 116556688949320) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3457381) (lf 1103500667102363686) (lf 3457381) (lf 3457381))) (node (node (lf 15235113123) (lf 1116987273641295912) (lf 7453376411968333201450) (lf 15235113123)) (node (lf 58829979607107) (lf 1035951066443415604) (lf 58829979607107) (lf 58829979607107)) (node (lf 974899) (lf 8412724221582542372950) (lf 974899) (lf 974899)) (node (lf 94560953106443) (lf 1103512765488545886) (lf 94560953106443) (lf 94560953106443)))) (node (node (node (lf 1122313) (lf 136348770959418) (lf 7969903241739952013320) (lf 1122313)) (node (lf 11745452199) (lf 131948912394280) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215151174) (lf 116553870278714) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 1130514566540247052) (lf 3178765) (lf 3178765))) (node (node (lf 10134659219) (lf 8412490002516081475612) (lf 828753600833699860) (lf 10134659219)) (node (lf 4228341787) (lf 954857687458938924) (lf 4228341787) (lf 4228341787)) (node (lf 12913153249393756520526) (lf 7822338327135587500096) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3547567) (lf 1130522264061280282) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236565) (lf 7822338307344378200092) (lf 891817184522125344) (lf 18143888236565)) (node (lf 46734412161093) (lf 1080969471201902644) (lf 46734412161093) (lf 46734412161093)) (node (lf 16108011748) (lf 126450951569480) (lf 16108011748) (lf 16108011748)) (node (lf 3342703) (lf 1130534359763107882) (lf 3342703) (lf 3342703))) (node (node (lf 1026915284114751620) (lf 8456142888) (lf 1071978769453793374) (lf 1026915284114751620)) (node (lf 14832738507) (lf 1117024657037197364) (lf 14832738507) (lf 14832738507)) (node (lf 2056371) (lf 136347898544218) (lf 2056371) (lf 2056371)) (node (lf 136347495235595) (lf 5682263782215928414216) (lf 136347495235595) (lf 136347495235595)))))) (node (node (node (node (node (lf 155653) (lf 94567328596012) (lf 7305577260705321746440) (lf 155653)) (node (lf 56628540153895) (lf 100064014286888) (lf 8191246185913173721150) (lf 56628540153895)) (node (lf 130305886871693) (lf 954863182198292534) (lf 130305886871693) (lf 130305886871693)) (node (lf 2040053) (lf 9150621011627589025888) (lf 2040053) (lf 2040053))) (node (node (lf 79791760605864921497911300) (lf 105557948629003) (lf 666609712812425228) (lf 79791760605864921497911300)) (node (lf 16040583343) (lf 94561892728876) (lf 16040583343) (lf 16040583343)) (node (lf 122610110881943) (lf 126450682888250) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162383) (lf 1103464382010146836) (lf 3162383) (lf 3162383))) (node (node (lf 12013723795) (lf 819740897712701468) (lf 7231889370199221420052) (lf 12013723795)) (node (lf 532539) (lf 963864886713696300) (lf 532539) (lf 532539)) (node (lf 15034212566) (lf 8855355995265201438784) (lf 15034212566) (lf 15034212566)) (node (lf 3227975) (lf 134701314785312) (lf 3227975) (lf 3227975))) (node (node (lf 18143888187405) (lf 9150503880653881835548) (lf 999907975236206624) (lf 18143888187405)) (node (lf 97926090784102505085681668) (lf 117653516124212) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076604459) (lf 8456585288) (lf 61030076604459) (lf 61030076604459)) (node (lf 3482023) (lf 138001998348358) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335429) (lf 117656804573236) (lf 747672307484590088) (lf 1335429)) (node (lf 2751766537) (lf 1026926274868150312) (lf 2751766537) (lf 2751766537)) (node (lf 16174915729) (lf 864791192469504054) (lf 16174915729) (lf 16174915729)) (node (lf 16712130743) (lf 1130488177992351752) (lf 16712130743) (lf 16712130743))) (node (node (lf 81000834017446539126980612) (lf 1008922873824018516) (lf 7969687071156861091852) (lf 81000834017446539126980612)) (node (lf 11216124835161132335120) (lf 7896026213243641315372) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 48934106603593) (lf 117653784674362) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162395) (lf 1103500665894404116) (lf 3162395) (lf 3162395))) (node (node (lf 954848892909928580) (lf 819740898920677404) (lf 8191327227616722354196) (lf 954848892909928580)) (node (lf 34638576148527) (lf 1035922480751755308) (lf 34638576148527) (lf 34638576148527)) (node (lf 7181475939) (lf 1026926274868363328) (lf 7181475939) (lf 7181475939)) (node (lf 3391829) (lf 1103473179177041956) (lf 3391829) (lf 3391829))) (node (node (lf 12819095703) (lf 1116978477548650524) (lf 7969876235535350530084) (lf 12819095703)) (node (lf 47833655337027) (lf 1117004865827602484) (lf 47833655337027) (lf 47833655337027)) (node (lf 62129856929839) (lf 963886875604074580) (lf 62129856929839) (lf 62129856929839)) (node (lf 3359103) (lf 1103490773510832196) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2483101701) (lf 864791188308672523) (lf 7231871349203642138632) (lf 2483101701)) (node (lf 94569476931722) (lf 112157300195368) (lf 94569476931722) (lf 94569476931722)) (node (lf 14430134419) (lf 9150539923744552026166) (lf 14430134419) (lf 14430134419)) (node (lf 1941725) (lf 1130514566271811592) (lf 1941725) (lf 1941725))) (node (node (lf 9961593105863934033926) (lf 1117015860944044043) (lf 828755799320117260) (lf 9961593105863934033926)) (node (lf 34638307581975) (lf 1080958476085575724) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885015) (lf 1080987063388209210) (lf 16711885015) (lf 16711885015)) (node (lf 3309863) (lf 1103489670912180246) (lf 3309863) (lf 3309863))) (node (node (lf 14563860629) (lf 1008892084880883740) (lf 7305793441184017317910) (lf 14563860629)) (node (lf 4362592289) (lf 1035927976698888244) (lf 4362592289) (lf 4362592289)) (node (lf 15369789605) (lf 1116998268758081600) (lf 15369789605) (lf 15369789605)) (node (lf 3277151) (lf 1103475378334548006) (lf 3277151) (lf 3277151))) (node (node (lf 2886000675) (lf 864785690750451752) (lf 7969876236634862157862) (lf 2886000675)) (node (lf 40136939708425) (lf 1080981565829988404) (lf 40136939708425) (lf 40136939708425)) (node (lf 16108085478) (lf 9150621005030519259220) (lf 16108085478) (lf 16108085478)) (node (lf 85771235573788) (lf 1130534361642156102) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 13221666949) (lf 123154631229498) (lf 7305766411889671651336) (lf 13221666949)) (node (lf 1433647) (lf 8456454184) (lf 1433647) (lf 1433647)) (node (lf 9003002018649834406084) (lf 954868679756480570) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3350935) (lf 1130493675819008012) (lf 3350935) (lf 3350935))) (node (node (lf 139273) (lf 85770363011100) (lf 7305604288900155785236) (lf 139273)) (node (lf 9076653869361651925158) (lf 1116987273641525292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832804045) (lf 136347898544186) (lf 14832804045) (lf 14832804045)) (node (lf 3473717) (lf 1130494776270176282) (lf 3473717) (lf 3473717))) (node (node (lf 50031738707987) (lf 8855301932278463594524) (lf 101166075904032) (lf 50031738707987)) (node (lf 15235326147) (lf 136347495383092) (lf 15235326147) (lf 15235326147)) (node (lf 16040911047) (lf 1080981565829988424) (lf 16040911047) (lf 16040911047)) (node (lf 3424615) (lf 1130534359494672422) (lf 3424615) (lf 3424615))) (node (node (lf 55528357437477) (lf 4832264232) (lf 1071961177267748926) (lf 55528357437477)) (node (lf 112163810721930) (lf 125351439925300) (lf 112163810721930) (lf 112163810721930)) (node (lf 2023669) (lf 1117010363788755030) (lf 2023669) (lf 2023669)) (node (lf 9328607272) (lf 630578716770140168) (lf 9328607272) (lf 9328607272))))) (node (node (node (node (lf 286727) (lf 94567328858156) (lf 5682272789415183171592) (lf 286727)) (node (lf 88859811120685952419553286) (lf 6040272936) (lf 7969885260326791331908) (lf 88859811120685952419553286)) (node (lf 14832738445) (lf 1026920777309962294) (lf 14832738445) (lf 14832738445)) (node (lf 8523817079) (lf 9150666047623862812768) (lf 8523817079) (lf 8523817079))) (node (node (lf 106507) (lf 954868679756480523) (lf 828743704692031500) (lf 106507)) (node (lf 4362461225) (lf 954857684640104492) (lf 4362461225) (lf 4362461225)) (node (lf 118211661586583) (lf 8456306746) (lf 118211661586583) (lf 118211661586583)) (node (lf 3293455) (lf 137998641659924) (lf 3293455) (lf 3293455))) (node (node (lf 1220629) (lf 918820090991247388) (lf 999900282278887444) (lf 1220629)) (node (lf 532533) (lf 1080958476085837868) (lf 532533) (lf 532533)) (node (lf 14967029918) (lf 8265096213702441074752) (lf 14967029918) (lf 14967029918)) (node (lf 3408201) (lf 16845832224) (lf 3408201) (lf 3408201))) (node (node (lf 86322065875085) (lf 8486457122796149047324) (lf 7305658340891777351716) (lf 86322065875085)) (node (lf 125908377182403) (lf 126450682888244) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630361895557480490) (lf 9150539935839179931724) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506547) (lf 134705074077790) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1335431) (lf 123154362794036) (lf 891787497707929608) (lf 1335431)) (node (lf 58827831877675) (lf 1116998268757737512) (lf 58827831877675) (lf 58827831877675)) (node (lf 16107798672) (lf 1026920777310076982) (lf 16107798672) (lf 16107798672)) (node (lf 2039929) (lf 1130493675550572552) (lf 2039929) (lf 2039929))) (node (node (lf 95118293049477) (lf 1117009264881107028) (lf 891789696731185164) (lf 95118293049477)) (node (lf 3959857203) (lf 8855256905078282829868) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882121) (lf 1080981565829988410) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293467) (lf 1130534358286712852) (lf 3293467) (lf 3293467))) (node (node (lf 1252047979033059334) (lf 819740900128636956) (lf 828752501456273430) (lf 1252047979033059334)) (node (lf 11732696719620923899950) (lf 9150666019036560490540) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 15369789635) (lf 105561572720704) (lf 15369789635) (lf 15369789635)) (node (lf 3359063) (lf 134702523777060) (lf 3359063) (lf 3359063))) (node (node (lf 53328528777233) (lf 1008892085552283676) (lf 8781541981979301953572) (lf 53328528777233)) (node (lf 98530627489893313900199942) (lf 1008922871206674484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826572574767) (lf 1117009263874228308) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473791) (lf 1130522266879852612) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4630618117) (lf 105557411708935) (lf 8781397851398063046664) (lf 4630618117)) (node (lf 368683) (lf 1008922871206674472) (lf 368683) (lf 368683)) (node (lf 46734814781461) (lf 100064014581814) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884563640382) (lf 1130525561388253192) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1433745) (lf 8456585223) (lf 909828289194442764) (lf 1433745)) (node (lf 101717107957927) (lf 7822284272944942678060) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711950553) (lf 125351439925306) (lf 16711950553) (lf 16711950553)) (node (lf 3162411) (lf 1103492969447112726) (lf 3162411) (lf 3162411))) (node (node (lf 12416360585) (lf 1080949679992553500) (lf 101165404782618) (lf 12416360585)) (node (lf 12953567416) (lf 100064014286900) (lf 12953567416) (lf 12953567416)) (node (lf 9003074083391570215076) (lf 112158642372680) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3408225) (lf 1130507971215212582) (lf 3408225) (lf 3408225))) (node (node (lf 11476967587) (lf 963864884028997672) (lf 7969885243834116915238) (lf 11476967587)) (node (lf 12101460469257547055112) (lf 125351037190196) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16040902830) (lf 116556689129556) (lf 16040902830) (lf 16040902830)) (node (lf 85770967400476) (lf 1130525565817438282) (lf 85770967400476) (lf 85770967400476)))) (node (node (node (lf 188423) (lf 7114014727) (lf 7969876220142187741192) (lf 188423)) (node (lf 909359) (lf 1035953265466703912) (lf 909359) (lf 909359)) (node (lf 9003002018649834291348) (lf 1026926274868150330) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3547567) (lf 1130496974353940492) (lf 3547567) (lf 3547567))) (node (node (lf 1187977) (lf 7084324429206577840156) (lf 882786895388737556) (lf 1187977)) (node (lf 9076653868811560468630) (lf 8412634126500250615852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034775) (lf 105559156654144) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522871) (lf 1103489671180615706) (lf 3522871) (lf 3522871))) (node (node (lf 10404369013426299748362) (lf 954848888547246108) (lf 101166210138144) (lf 10404369013426299748362)) (node (lf 14161633475) (lf 954868679756480564) (lf 14161633475) (lf 14161633475)) (node (lf 15503777959) (lf 136347495645256) (lf 15503777959) (lf 15503777959)) (node (lf 3391851) (lf 1130511270018580522) (lf 3391851) (lf 3391851))) (node (node (lf 88255274414894044026257412) (lf 6040223784) (lf 1071964475802632260) (lf 88255274414894044026257412)) (node (lf 1679437) (lf 126450951569460) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 126450951569498) (lf 2007219) (lf 2007219)) (node (lf 116553870016523) (lf 7231754255613330292744) (lf 116553870016523) (lf 116553870016523))))) (node (node (node (node (lf 548875) (lf 3892740107) (lf 7231799291609604079624) (lf 548875)) (node (lf 819750800901554310) (lf 7114014760) (lf 8191327254005001420868) (lf 819750800901554310)) (node (lf 5302214727) (lf 1116992771199549494) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 136347898544234) (lf 8523800679) (lf 8523800679))) (node (node (lf 1155211) (lf 112159246352456) (lf 7453151215494289850380) (lf 1155211)) (node (lf 7583670313) (lf 1026915279751774252) (lf 7583670313) (lf 7583670313)) (node (lf 9076798002144061571270) (lf 1117004865827602490) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3227925) (lf 1130494775867523092) (lf 3227925) (lf 3227925))) (node (node (lf 10182981046450943836164) (lf 1008892084880834588) (lf 7969876226739257507860) (lf 10182981046450943836164)) (node (lf 434205) (lf 9150593961442522431532) (lf 434205) (lf 434205)) (node (lf 1585320401457315872) (lf 9150539929242110165056) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195211) (lf 134703462531104) (lf 3195211) (lf 3195211))) (node (node (lf 86321998758028) (lf 954848891365916700) (lf 855785095276511268) (lf 86321998758028)) (node (lf 125908377182341) (lf 8456306740) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177901) (lf 9150593979034708475980) (lf 16175177901) (lf 16175177901)) (node (lf 3424633) (lf 1130511271360757822) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597579) (lf 9329000500) (lf 6272631650169745866760) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 117653516124200) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 100064014434358) (lf 6107603027) (lf 6107603027)) (node (lf 25233924184) (lf 134702523547656) (lf 25233924184) (lf 25233924184))) (node (node (lf 6346382602072256233604) (lf 1035945571099918422) (lf 7231862344203410636812) (lf 6346382602072256233604)) (node (lf 12282388643) (lf 918828887084318764) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 126450683035706) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277089) (lf 1103472078725873686) (lf 3277089) (lf 3277089))) (node (node (lf 12282224791) (lf 819740901202378780) (lf 7231871356900223533078) (lf 12282224791)) (node (lf 864796144030826654) (lf 864791188308672564) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1035953273856082082) (lf 1008911878103760960) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3227993) (lf 1130511269615927332) (lf 3227993) (lf 3227993))) (node (node (lf 1297089473536073756) (lf 1035913684658733084) (lf 882806693175001126) (lf 1297089473536073756)) (node (lf 98531217821735768159698950) (lf 1080980466318344244) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324303) (lf 9150593983432754987092) (lf 69826438324303) (lf 69826438324303)) (node (lf 9060024331) (lf 1130534361507938372) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 9463472261) (lf 112155286781963) (lf 855785093397463048) (lf 9463472261)) (node (lf 95119232770189) (lf 1117009263874179112) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544182333624451366932) (lf 1008906380545622070) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3187075) (lf 1130484879725854732) (lf 3187075) (lf 3187075))) (node (node (lf 1433735) (lf 864776894657396764) (lf 7453376395475658784780) (lf 1433735)) (node (lf 101717107859607) (lf 8412580083304722071596) (lf 101717107859607) (lf 101717107859607)) (node (lf 50033349713947) (lf 1080990361923141690) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309867) (lf 1103503964563554326) (lf 3309867) (lf 3309867))) (node (node (lf 101165137297544) (lf 7527136358968959959068) (lf 828753601236353050) (lf 101165137297544)) (node (lf 1597507) (lf 116553870164020) (lf 1597507) (lf 1597507)) (node (lf 65427854647335) (lf 116555346772040) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375461) (lf 1130512369261789222) (lf 3375461) (lf 3375461))) (node (node (lf 12013854883) (lf 1035922479140667432) (lf 891813892698193962) (lf 12013854883)) (node (lf 50033081294923) (lf 136347495645236) (lf 50033081294923) (lf 50033081294923)) (node (lf 1974509) (lf 1035945568885227606) (lf 1974509) (lf 1974509)) (node (lf 1116978478555529244) (lf 1130525566756962392) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 1237127) (lf 131948912001031) (lf 7969885227341442498568) (lf 1237127)) (node (lf 4228243495) (lf 126450951569448) (lf 4228243495) (lf 4228243495)) (node (lf 48934106488855) (lf 1116998268757737530) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227913) (lf 1130511268005314572) (lf 3227913) (lf 3227913))) (node (node (lf 1812127763) (lf 7895981168451274506268) (lf 828752501322055700) (lf 1812127763)) (node (lf 16711688377) (lf 8265096202707324796972) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701903) (lf 1080969471201968192) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277119) (lf 1103492969715548186) (lf 3277119) (lf 3277119))) (node (node (lf 85772310036618) (lf 85769021095964) (lf 104465953177632) (lf 85772310036618)) (node (lf 42336097181763) (lf 1026926274868150324) (lf 42336097181763) (lf 42336097181763)) (node (lf 16711999717) (lf 1117015860944044104) (lf 16711999717) (lf 16711999717)) (node (lf 3244399) (lf 1130522265135022122) (lf 3244399) (lf 3244399))) (node (node (lf 125355869642914) (lf 7113965608) (lf 1071965575314260038) (lf 125355869642914)) (node (lf 1495237412451287052) (lf 131948912394292) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023603) (lf 136347495776346) (lf 2023603) (lf 2023603)) (node (lf 126450682626059) (lf 8190984947447971807240) (lf 126450682626059) (lf 126450682626059))))) (node (node (node (node (lf 77978150488493595035746308) (lf 4832264203) (lf 693629111553441800) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 105557948629032) (lf 8191327255104513048646) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 8265006136212335362102) (lf 7449731143) (lf 7449731143)) (node (lf 7986798647) (lf 1130484879457419272) (lf 7986798647) (lf 7986798647))) (node (node (lf 1155085) (lf 954875280248963148) (lf 7231799293808627335180) (lf 1155085)) (node (lf 7583834153) (lf 1116987273641361452) (lf 7583834153) (lf 7583834153)) (node (lf 9076798002144061472918) (lf 116555346772026) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3227927) (lf 1130507970007253012) (lf 3227927) (lf 3227927))) (node (node (lf 10537312389) (lf 1080949679992504348) (lf 7969885233938512265236) (lf 10537312389)) (node (lf 35738356244527) (lf 1026915281496997932) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305049) (lf 963875880487796800) (lf 15101305049) (lf 15101305049)) (node (lf 3391821) (lf 134705073340448) (lf 3391821) (lf 3391821))) (node (node (lf 120956816359564) (lf 9150548916650155622428) (lf 999900283352629284) (lf 120956816359564)) (node (lf 1026937276495052932) (lf 1008918473160097844) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1957999) (lf 1117004865827848268) (lf 1957999) (lf 1957999)) (node (lf 3539321) (lf 1103500668712976446) (lf 3539321) (lf 3539321)))) (node (node (node (lf 7158066364012550996100) (lf 136348770959412) (lf 7453223270889304653832) (lf 7158066364012550996100)) (node (lf 96218878664867) (lf 136347495497768) (lf 96218878664867) (lf 96218878664867)) (node (lf 14430150867) (lf 8265096208204882935862) (lf 14430150867) (lf 14430150867)) (node (lf 2056429) (lf 1130511267736879112) (lf 2056429) (lf 2056429))) (node (node (lf 7527046286980775231620) (lf 9329000538) (lf 7231871351402665394188) (lf 7527046286980775231620)) (node (lf 3557072917) (lf 1008900880973905964) (lf 3557072917) (lf 3557072917)) (node (lf 136903762043093) (lf 8456454202) (lf 136903762043093) (lf 136903762043093)) (node (lf 3162407) (lf 1130496975025029142) (lf 3162407) (lf 3162407))) (node (node (lf 118209782145171) (lf 918820090991296540) (lf 882806692101259286) (lf 118209782145171)) (node (lf 864796144030826654) (lf 963870381587218484) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 195719848542244) (lf 8855473088855513284672) (lf 195719848542244) (lf 195719848542244)) (node (lf 3440987) (lf 1103500666968145956) (lf 3440987) (lf 3440987))) (node (node (lf 2617548835) (lf 1116978477951549468) (lf 999900283486847014) (lf 2617548835)) (node (lf 1035945575395639430) (lf 1008923970718318644) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110620845065368920025317422) (lf 9150611997831264501844) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 85770966990876) (lf 1130522267014070342) (lf 85770966990876) (lf 85770966990876)))) (node (node (node (lf 10000375941) (lf 117653516009483) (lf 972878683709308936) (lf 10000375941)) (node (lf 129753983303844) (lf 1035945568885194792) (lf 129753983303844) (lf 129753983303844)) (node (lf 117112149942421) (lf 100064014712886) (lf 117112149942421) (lf 117112149942421)) (node (lf 3252619) (lf 1130488178260787212) (lf 3252619) (lf 3252619))) (node (node (lf 1140957193) (lf 85767947091996) (lf 6051225691885624573972) (lf 1140957193)) (node (lf 100617327796375) (lf 9150449846254446313516) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558295504352788506) (lf 136347495776314) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3244337) (lf 134700509429786) (lf 3244337) (lf 3244337))) (node (node (lf 118759605043336) (lf 8265006121918684200988) (lf 972878684917268506) (lf 118759605043336)) (node (lf 5570617411) (lf 125351036928052) (lf 5570617411) (lf 5570617411)) (node (lf 16040911075) (lf 117653784674376) (lf 16040911075) (lf 16040911075)) (node (lf 3506533) (lf 1130522264866586662) (lf 3506533) (lf 3506533))) (node (node (lf 8338730055520019054755) (lf 94566456066088) (lf 8781541985277836836906) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 123152416636980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 9150593984532266614870) (lf 811091) (lf 811091)) (node (lf 94567328481320) (lf 1130534363252768862) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 40134925950981) (lf 9060728890) (lf 8191327221019652587528) (lf 40134925950981)) (node (lf 12819226795) (lf 136347495776296) (lf 12819226795) (lf 12819226795)) (node (lf 103367511432038939215151126) (lf 117653516124218) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 1103500665357533196) (lf 3195149) (lf 3195149))) (node (node (lf 10403094675) (lf 8486276978811053899804) (lf 7231871355800711905300) (lf 10403094675)) (node (lf 3959775259) (lf 963864884297777196) (lf 3959775259) (lf 3959775259)) (node (lf 12913288357932669026382) (lf 7896125303430559924288) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3178821) (lf 1130525562596212762) (lf 3178821) (lf 3178821))) (node (node (lf 18143888236557) (lf 7896125283639350624284) (lf 891820483057057824) (lf 18143888236557)) (node (lf 55530505183301) (lf 1116998268757737524) (lf 55530505183301) (lf 55530505183301)) (node (lf 16644882660) (lf 1080990361923141704) (lf 16644882660) (lf 16644882660)) (node (lf 3375473) (lf 134702926594110) (lf 3375473) (lf 3375473))) (node (node (lf 125355869642884) (lf 100059450884136) (lf 7305793463174249873470) (lf 125355869642884)) (node (lf 15906480331) (lf 131949851967540) (lf 15906480331) (lf 15906480331)) (node (lf 1859795) (lf 8486529217773582450784) (lf 1859795) (lf 1859795)) (node (lf 9060728872) (lf 666607513789169672) (lf 9060728872) (lf 9060728872)))))) (node (node (node (node (node (lf 286725) (lf 864785690750451719) (lf 7969660047360073564168) (lf 286725)) (node (lf 30239724199971) (lf 105557411708968) (lf 8781541996272953114686) (lf 30239724199971)) (node (lf 14832738501) (lf 963870381587251254) (lf 14832738501) (lf 14832738501)) (node (lf 2007269) (lf 1035951068054077536) (lf 2007269) (lf 2007269))) (node (node (lf 9740205152083120300038) (lf 918839882200645639) (lf 6051198665889813790732) (lf 9740205152083120300038)) (node (lf 1071961176664260774) (lf 864785690750517292) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415303) (lf 7114129466) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211535) (lf 1130485979774369812) (lf 3211535) (lf 3211535))) (node (node (lf 14161207443) (lf 85765799706652) (lf 855785094202769428) (lf 14161207443)) (node (lf 483381) (lf 1008900880974168108) (lf 483381) (lf 483381)) (node (lf 123160269340830) (lf 9150503900445091135552) (lf 123160269340830) (lf 123160269340830)) (node (lf 3260743) (lf 137999849668640) (lf 3260743) (lf 3260743))) (node (node (lf 2214830101) (lf 918820094346887196) (lf 1071965570347876384) (lf 2214830101)) (node (lf 97926681079912863791333380) (lf 6040387636) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098570) (lf 131949851967560) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359091) (lf 134703731900490) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597573) (lf 117653515960331) (lf 101164196823048) (lf 1597573)) (node (lf 1333088032240467976) (lf 1035933474257109032) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 16175079569) (lf 954863182198407222) (lf 16175079569) (lf 16175079569)) (node (lf 16577781975) (lf 134699301470216) (lf 16577781975) (lf 16577781975))) (node (node (lf 95118293082253) (lf 1026937272333533268) (lf 747674506507845644) (lf 95118293082253)) (node (lf 11216124835161132302352) (lf 8412535047308448284716) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 66526426882133) (lf 1008923970718318650) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 1130522263658627092) (lf 3195163) (lf 3195163))) (node (node (lf 1237015) (lf 7527091322972686172188) (lf 7231817313704694988822) (lf 1237015)) (node (lf 69823216705591) (lf 1080958476085968940) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778806339) (lf 105560230543424) (lf 6778806339) (lf 6778806339)) (node (lf 3424597) (lf 1130494776941264932) (lf 3424597) (lf 3424597))) (node (node (lf 14966579351) (lf 85770363420700) (lf 7453376408669798318116) (lf 14966579351)) (node (lf 47834058006599) (lf 112158642372660) (lf 47834058006599) (lf 47834058006599)) (node (lf 69826572574823) (lf 8855401042256591503444) (lf 69826572574823) (lf 69826572574823)) (node (lf 3383707) (lf 1130512371275055172) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 100064618414134) (lf 7305658325498614562824) (lf 4630585349)) (node (lf 95668988559498) (lf 1117004865827602472) (lf 95668988559498) (lf 95668988559498)) (node (lf 963886882651390098) (lf 954863185017077814) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 137455329968348) (lf 1103500665089097736) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1187979) (lf 1035953267681312868) (lf 855785093665898508) (lf 1187979)) (node (lf 11437512784544503578662) (lf 1116987273641410604) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930389) (lf 1117015860944044090) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326247) (lf 1130511268676403222) (lf 3326247) (lf 3326247))) (node (node (lf 12416376969) (lf 1026906483658801180) (lf 7453367393773962166294) (lf 12416376969)) (node (lf 4362592289) (lf 100062672109620) (lf 4362592289) (lf 4362592289)) (node (lf 125909316706469) (lf 105561572851776) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 1130496976098770982) (lf 3318163) (lf 3318163))) (node (node (lf 3422871587) (lf 94562832187432) (lf 8191237165519779430438) (lf 3422871587)) (node (lf 48933166964745) (lf 1117010363385823284) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957436235950) (lf 1035944470984310868) (lf 131957436235950) (lf 131957436235950)) (node (lf 864776894657298439) (lf 1103500669518282826) (lf 864776894657298439) (lf 864776894657298439)))) (node (node (node (lf 13221798021) (lf 125351036928011) (lf 7969849198544423469064) (lf 13221798021)) (node (lf 385067) (lf 1026943867054456872) (lf 385067) (lf 385067)) (node (lf 9003002018649834406036) (lf 963875879145439290) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3449251) (lf 1103473177566429196) (lf 3449251) (lf 3449251))) (node (node (lf 270353) (lf 774704901304713244) (lf 7969687075554907602964) (lf 270353)) (node (lf 9076653869361651925142) (lf 94566456295468) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832803997) (lf 918839882200711232) (lf 14832803997) (lf 14832803997)) (node (lf 3522869) (lf 1130496975293464602) (lf 3522869) (lf 3522869))) (node (node (lf 10404224881745549475850) (lf 9150449837458353291292) (lf 882795691481792544) (lf 10404224881745549475850)) (node (lf 13624729795) (lf 8456192052) (lf 13624729795) (lf 13624729795)) (node (lf 16040911015) (lf 1117010363385823304) (lf 16040911015) (lf 16040911015)) (node (lf 3457383) (lf 134702523826218) (lf 3457383) (lf 3457383))) (node (node (lf 55528894308389) (lf 112155286732840) (lf 891820490707484740) (lf 55528894308389)) (node (lf 13691871370) (lf 1080989262411497524) (lf 13691871370) (lf 13691871370)) (node (lf 2056437) (lf 1026943867054456922) (lf 2056437) (lf 2056437)) (node (lf 9060286504) (lf 6051162634893771505672) (lf 9060286504) (lf 9060286504))))) (node (node (node (node (lf 548871) (lf 1116987274648551468) (lf 675614713043927048) (lf 548871)) (node (lf 88859811120685952352403462) (lf 123151745237032) (lf 8191246189211708604484) (lf 88859811120685952352403462)) (node (lf 15906480269) (lf 1035927976698921014) (lf 15906480269) (lf 15906480269)) (node (lf 8121147495) (lf 1117015861346893920) (lf 8121147495) (lf 8121147495))) (node (node (lf 221195) (lf 963875882433953856) (lf 7010429357724455305228) (lf 221195)) (node (lf 7583686697) (lf 963864884029063212) (lf 7583686697) (lf 7583686697)) (node (lf 135804653068487) (lf 954875276826345530) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326223) (lf 1103472078591655956) (lf 3326223) (lf 3326223))) (node (node (lf 46732801187861) (lf 954848888547082268) (lf 1071957876316946452) (lf 46732801187861)) (node (lf 532525) (lf 1116987273641672748) (lf 532525) (lf 532525)) (node (lf 1843297) (lf 8412670166292385923136) (lf 1843297) (lf 1843297)) (node (lf 3457353) (lf 138001460477984) (lf 3457353) (lf 3457353))) (node (node (lf 121506572230805) (lf 954848890023739420) (lf 7969741127546529169444) (lf 121506572230805)) (node (lf 125908377247941) (lf 7114129460) (lf 125908377247941) (lf 125908377247941)) (node (lf 13355938164155175485482) (lf 9150548943038434689100) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3252619) (lf 138003608961118) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597575) (lf 123154631229492) (lf 909801896485847048) (lf 1597575)) (node (lf 32438747488291) (lf 105561572507688) (lf 32438747488291) (lf 32438747488291)) (node (lf 16107962512) (lf 1035927976699035702) (lf 16107962512) (lf 16107962512)) (node (lf 206716307161176) (lf 1103473177297993736) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 112710479093893) (lf 117656804606038) (lf 972854491231813644) (lf 112710479093893)) (node (lf 3959873587) (lf 819749698637578284) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 1117010363385823290) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178785) (lf 1130488178931875862) (lf 3178785) (lf 3178785))) (node (node (lf 10256777044238822162438) (lf 8264961085922410414108) (lf 7231862349700968775702) (lf 10256777044238822162438)) (node (lf 11732696719070832541742) (lf 1080958477025542188) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15369789603) (lf 8412724209487914467392) (lf 15369789603) (lf 15369789603)) (node (lf 3408215) (lf 138001058660388) (lf 3408215) (lf 3408215))) (node (node (lf 53330676293661) (lf 9150593952646429409308) (lf 8781623046772594769956) (lf 53330676293661)) (node (lf 98531217785703672605851654) (lf 1026937269984591924) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826438324327) (lf 8412724220483030745172) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506559) (lf 1103503967650562116) (lf 3506559) (lf 3506559)))) (node (node (node (lf 2483200005) (lf 105557411708939) (lf 828755799051681800) (lf 2483200005)) (node (lf 3020251149) (lf 1026937269984591912) (lf 3020251149) (lf 3020251149)) (node (lf 48933972254741) (lf 8412724203990356328502) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563509310) (lf 1103512759717183496) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1302667) (lf 774704900767809564) (lf 1071957875780075532) (lf 1302667)) (node (lf 101717107957911) (lf 7896071249239915102252) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454570708) (lf 1117018059967332410) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195179) (lf 1130514567211335702) (lf 3195179) (lf 3195179))) (node (node (lf 14563844233) (lf 1116978477548388380) (lf 882790193923620890) (lf 14563844233)) (node (lf 12953567416) (lf 105557411708980) (lf 12953567416) (lf 12953567416)) (node (lf 1892455) (lf 963886874261880904) (lf 1892455) (lf 1892455)) (node (lf 3440993) (lf 1103489671985922086) (lf 3440993) (lf 3440993))) (node (node (lf 12013838499) (lf 94564040146984) (lf 8191246172719034187814) (lf 12013838499)) (node (lf 1477229061188665352) (lf 126450683035700) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 1974385) (lf 1080980467258097748) (lf 1974385) (lf 1974385)) (node (lf 1008892087498440732) (lf 1103512764146368586) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 319495) (lf 9060565050) (lf 8191237149027105013768) (lf 319495)) (node (lf 3154468903) (lf 125351439925288) (lf 3154468903) (lf 3154468903)) (node (lf 1761367) (lf 1035933474257109050) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 134702523580428) (lf 3383707) (lf 3383707))) (node (node (lf 1204243) (lf 774704902646890524) (lf 891794094777696276) (lf 1204243)) (node (lf 12953526455) (lf 9150503889449974857772) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701915) (lf 1008911876090298432) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391803) (lf 1130511268944838682) (lf 3391803) (lf 3391803))) (node (node (lf 711654513434574986) (lf 85767947354140) (lf 882796790993436704) (lf 711654513434574986)) (node (lf 15235375299) (lf 963875879145439284) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 8456454216) (lf 131407143297191) (lf 131407143297191)) (node (lf 3441003) (lf 1130512369530224682) (lf 3441003) (lf 3441003))) (node (node (lf 125905692565667) (lf 123151745187880) (lf 909835988728627270) (lf 125905692565667)) (node (lf 42336231399437) (lf 1080990361923141684) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056439) (lf 1080990361923141722) (lf 2056439) (lf 2056439)) (node (lf 117656804573224) (lf 7305541231908302716936) (lf 117656804573224) (lf 117656804573224))))) (node (node (node (node (lf 286739) (lf 9328607284) (lf 7305586267904576503816) (lf 286739)) (node (lf 1035923583015338118) (lf 131948912001064) (lf 8781623064364780814404) (lf 1035923583015338118)) (node (lf 6375989323) (lf 864791188845625398) (lf 6375989323) (lf 6375989323)) (node (lf 8523800663) (lf 1103458883646619656) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269899) (lf 116553870278663) (lf 7969660049559096819724) (lf 1269899)) (node (lf 7583834157) (lf 1035922479140732972) (lf 7583834157) (lf 7583834157)) (node (lf 8191327264458147414166) (lf 112158642372666) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3277077) (lf 1130496974890811412) (lf 3277077) (lf 3277077))) (node (node (lf 10537312403) (lf 1026906483658752028) (lf 8191237155624174780436) (lf 10537312403)) (node (lf 368669) (lf 1008900882987483180) (lf 368669) (lf 368669)) (node (lf 193520556769312) (lf 954868682575216704) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260747) (lf 138001997414432) (lf 3260747) (lf 3260747))) (node (node (lf 120956816408724) (lf 963856088204754972) (lf 882806693040783396) (lf 120956816408724)) (node (lf 1026937276964839618) (lf 954875276826345524) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676941) (lf 9150611993433217990732) (lf 15906676941) (lf 15906676941)) (node (lf 3449251) (lf 1103490773108179006) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335443) (lf 131950724382772) (lf 828752500516749320) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 125351037042728) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933443) (lf 918834386655871030) (lf 5704933443) (lf 5704933443)) (node (lf 16712130777) (lf 138001058430984) (lf 16712130777) (lf 16712130777))) (node (node (lf 7526974222789667537028) (lf 1035945568885194763) (lf 7969732107153134878732) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 954857684640153644) (lf 12282388627) (lf 12282388627)) (node (lf 12691792317210438565960) (lf 7114276922) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293473) (lf 1130493676490096662) (lf 3293473) (lf 3293473))) (node (node (lf 14429708439) (lf 819740902544556060) (lf 7305658333195195957270) (lf 14429708439)) (node (lf 105565935550638) (lf 100060390408244) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876069) (lf 8486529200181396406336) (lf 1876069) (lf 1876069)) (node (lf 3277145) (lf 1103490771363348516) (lf 3277145) (lf 3277145))) (node (node (lf 10625756967207516209168) (lf 1080949679992946716) (lf 891813892429758502) (lf 10625756967207516209168)) (node (lf 127008023044291) (lf 1117009263874179124) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438324271) (lf 1008922873220038740) (lf 69826438324271) (lf 69826438324271)) (node (lf 112159246352395) (lf 1103492972668338246) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 10000343173) (lf 112159514787898) (lf 882806691161735176) (lf 10000343173)) (node (lf 130303739125925) (lf 116556688949288) (lf 130303739125925) (lf 130303739125925)) (node (lf 1531270608053633044) (lf 8486529194683838267446) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 1103464381473275916) (lf 3195139) (lf 3195139))) (node (node (lf 1433759) (lf 85766739132444) (lf 7969885229540465754124) (lf 1433759)) (node (lf 135802102669479) (lf 8486367059599694495788) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224275530) (lf 1117019159478976570) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3326251) (lf 1130525562327777302) (lf 3326251) (lf 3326251))) (node (node (lf 118757323341960) (lf 7822284264148849655836) (lf 855785094605422618) (lf 118757323341960)) (node (lf 4765294659) (lf 117653516009524) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219142) (lf 1080980466318344264) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391845) (lf 1103492970520854566) (lf 3391845) (lf 3391845))) (node (node (lf 15235080355) (lf 94565113888808) (lf 7305793452179133595690) (lf 15235080355)) (node (lf 58829979623499) (lf 8456454196) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 1117010363385856086) (lf 974947) (lf 974947)) (node (lf 94560953106439) (lf 1103512765085892696) (lf 94560953106439) (lf 94560953106439)))) (node (node (node (lf 1368199) (lf 131948912001035) (lf 8191246156226359771144) (lf 1368199)) (node (lf 7449468967) (lf 1080990361923141672) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470535) (lf 105561572507706) (lf 52232641470535) (lf 52232641470535)) (node (lf 3260681) (lf 1103490769752735756) (lf 3260681) (lf 3260681))) (node (node (lf 3422740499) (lf 774704903854850076) (lf 7231862348601457147924) (lf 3422740499)) (node (lf 136352328261814) (lf 8486457131592242069548) (lf 136352328261814) (lf 136352328261814)) (node (lf 69825364451415) (lf 1116998268757803072) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309887) (lf 1130514567479771162) (lf 3309887) (lf 3309887))) (node (node (lf 86871821664394) (lf 1116978477548503068) (lf 107764488110112) (lf 86871821664394)) (node (lf 46734143692867) (lf 1035933474257109044) (lf 46734143692867) (lf 46734143692867)) (node (lf 16712081639) (lf 123153758814280) (lf 16712081639) (lf 16712081639)) (node (lf 3285391) (lf 1130525563669954602) (lf 3285391) (lf 3285391))) (node (node (lf 1026915284114751620) (lf 131948911951912) (lf 972888582535184458) (lf 1026915284114751620)) (node (lf 182524098150412) (lf 136347495776308) (lf 182524098150412) (lf 182524098150412)) (node (lf 2056419) (lf 8456585306) (lf 2056419) (lf 2056419)) (node (lf 9329000488) (lf 8781280757807751200776) (lf 9329000488) (lf 9329000488))))) (node (node (node (node (lf 1106053) (lf 112159514787892) (lf 828747002958528520) (lf 1106053)) (node (lf 2751782949) (lf 954868679756480552) (lf 8781650087062056714310) (lf 2751782949)) (node (lf 7449862223) (lf 8486367065097252634678) (lf 7449862223) (lf 7449862223)) (node (lf 7986667575) (lf 1103464381204840456) (lf 7986667575) (lf 7986667575))) (node (node (lf 42334217805837) (lf 1026932874287022156) (lf 828747003226963980) (lf 42334217805837)) (node (lf 7583637521) (lf 94566456131628) (lf 7583637521) (lf 7583637521)) (node (lf 9076798001593970114710) (lf 1080980466318344250) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3277079) (lf 1103489670777962516) (lf 3277079) (lf 3277079))) (node (node (lf 14295474325) (lf 1116978477548339228) (lf 8191246162823429537812) (lf 14295474325)) (node (lf 69823350956091) (lf 1035922479409578028) (lf 69823350956091) (lf 69823350956091)) (node (lf 123709958095064) (lf 8855401031261475225664) (lf 123709958095064) (lf 123709958095064)) (node (lf 3457357) (lf 138003608223776) (lf 3457357) (lf 3457357))) (node (node (lf 10671579287) (lf 963856090620674076) (lf 1071957877390688292) (lf 10671579287)) (node (lf 8412670172895966150788) (lf 1026932871938015284) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856929895) (lf 1117004866230616140) (lf 62129856929895) (lf 62129856929895)) (node (lf 3187075) (lf 1130522266477199422) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 8456142855) (lf 7969732104954111623176) (lf 1089541)) (node (lf 783720904639398026) (lf 8456306728) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14295916739) (lf 8412670160794827784246) (lf 14295916739) (lf 14295916739)) (node (lf 2056413) (lf 1103490769484300296) (lf 2056413) (lf 2056413))) (node (node (lf 385041) (lf 1026943869403299936) (lf 7305658327697637818380) (lf 385041)) (node (lf 1387137825643986964) (lf 1026915279751823404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14564384981) (lf 1026943867054456890) (lf 14564384981) (lf 14564384981)) (node (lf 3211559) (lf 134702523662358) (lf 3211559) (lf 3211559))) (node (node (lf 7896026205551422750854) (lf 954848888547131420) (lf 891813891356016662) (lf 7896026205551422750854)) (node (lf 105015575691422) (lf 100061598367796) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603336999258325028) (lf 9150620994035402981440) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473755) (lf 1103503965503078436) (lf 3473755) (lf 3473755))) (node (node (lf 2885984291) (lf 94561490010152) (lf 1071957877524906022) (lf 2885984291)) (node (lf 126458200121478) (lf 1026938369496236084) (lf 126458200121478) (lf 126458200121478)) (node (lf 110621361578709332567638062) (lf 1026937271729553492) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 85765396856839) (lf 1103503967784779846) (lf 85765396856839) (lf 85765396856839)))) (node (node (node (lf 11074117765) (lf 117657073008698) (lf 999900281473581064) (lf 11074117765)) (node (lf 129753983303820) (lf 126450683035688) (lf 129753983303820) (lf 129753983303820)) (node (lf 121510599237829) (lf 1116992771602710582) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260675) (lf 134699569905676) (lf 3260675) (lf 3260675))) (node (node (lf 2214731789) (lf 1008892084880736284) (lf 6125012668180596998164) (lf 2214731789)) (node (lf 105015642742935) (lf 864785694911365164) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305045) (lf 8456585274) (lf 15101305045) (lf 15101305045)) (node (lf 3260721) (lf 137999044313114) (lf 3260721) (lf 3260721))) (node (node (lf 1269787) (lf 8412580074508629049372) (lf 7453376403172240179226) (lf 1269787)) (node (lf 13356277955) (lf 126450682773556) (lf 13356277955) (lf 13356277955)) (node (lf 15504007367) (lf 1008923970718318664) (lf 15504007367) (lf 15504007367)) (node (lf 3539301) (lf 1103503965637296166) (lf 3539301) (lf 3539301))) (node (node (lf 1351717) (lf 100059182432296) (lf 7969903260431649685546) (lf 1351717)) (node (lf 99740291179273090748661770) (lf 1080987063388209204) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 811059) (lf 9150611998930776129622) (lf 811059) (lf 811059)) (node (lf 100059182333963) (lf 5460866824533992112136) (lf 100059182333963) (lf 100059182333963)))) (node (node (node (lf 40134926016521) (lf 8456192011) (lf 8781623031379431981064) (lf 40134926016521)) (node (lf 16040452267) (lf 8456585256) (lf 16040452267) (lf 16040452267)) (node (lf 103367511405016791359471638) (lf 6040387642) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244301) (lf 1103503963892465676) (lf 3244301) (lf 3244301))) (node (node (lf 12013707411) (lf 774704904928591900) (lf 7305658332095684329492) (lf 12013707411)) (node (lf 34638576050203) (lf 8265105209906579554348) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357932668993614) (lf 8265060184905422045248) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3195205) (lf 1130534358689366042) (lf 3195205) (lf 3195205))) (node (node (lf 2214830107) (lf 918820091930968092) (lf 999906875724562464) (lf 2214830107)) (node (lf 42336097181701) (lf 105561572507700) (lf 42336097181701) (lf 42336097181701)) (node (lf 16644964582) (lf 126452293746760) (lf 16644964582) (lf 16644964582)) (node (lf 3408241) (lf 138001461477438) (lf 3408241) (lf 3408241))) (node (node (lf 1368103) (lf 864791188308672552) (lf 7969876249829001691198) (lf 1368103)) (node (lf 13758980237) (lf 136347898544180) (lf 13758980237) (lf 13758980237)) (node (lf 1859763) (lf 9150612004428334268512) (lf 1859763) (lf 1859763)) (node (lf 8456044555) (lf 6124985639985762959368) (lf 8456044555) (lf 8456044555)))))))
set_option maxRecDepth 524288 in
private def p40665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x39c03781b10d5e1acc32a865d0d0a1af433a80c50416021c040854f0752011c7e2924b1f692c1606680d1256a3dec118824b1e86093c741805f016a0a047b281c504ca035c16082d3160a3b6a973c06f04121af432a867101ca4b7c0028080960b017c0f9803725723bfc07a8b0525be053472852df80de088c0948209259f1a7c3bb86c2960b18fc0cb4afd82520204406c6990d271e7c33843398d6208ce3d0869284633e4c1198231067207d47a1821f1eca2bf4168833e846720341198b0495fb08c419c82811eca087c0fa8f42901b20342fc85ef019606a40d281a11fba3b6c77f80f5259e3f449348afca5a30fb41ee4afd9f8a127c23c8afca57b1e9c3c34b058bf217bc0d481a503423f7476d8eff09a63f449348fc5093e11e458252b581324b7a47ac3ff07cd1f7607780f52579194633186c4846718fc2fc85ef0196033c0d481a503423f7477f8f2309ee134c9668fd124d20f9c24f88f507fe0662118c5f90bde27744e792b5046206a40d08fdd1dfe13dc26989cd1fa249a424f423193ae270c3ee92df1ef608c41198339253214943eb87db139e277418c92d1066e0cec16082811eca0824360865d0d12194406292e581ce3c8a328d2c907b219442c392e38f524b663d1876ca5a30d044eb89c30fba4b7c7bd82310fae1f6c4e78f2301ce4b5c96483d925a23f747e8850908460f9a95ac9c30fba273c31f81a525b23bfc0b188cf032e4ad40a18352a5c31b1406286630d194ad695a8336a5bf09f412141f583ea00940fe52dd812e4b6296dc1c5041120462848fdc8ccf4ad476d43398cce204419c52d9820605da96bc2a125ab031436c92d38f3e1a12968c0e705421b6436f86550cc21a1435a80c525923f74284850f036e05e496681731dfd4b3e77f8f23259a4b24047863f09a623dc0b48199032e1aac02e80b90cc20fb438b83dd06b2102c7da52cd82f205ec0be8ead1d064b2e02e80b4a593106c20b8b239f8a49a47e8481181a6035419f43398672199c573831916460a047b2881113b648cc4ee48118446394440880889647199c19f81a9034a06847ee8b231ca22cb411182251eca1e0c7a14b2d8bf217bc4ee89cf09ee13bc4e689d11653130c24c4b239f263c8c77f8fdd0c7e054c0a68fd90a3e3ab40cb851102f623e2573c0cb019a0cfa409c077101f0a043c1c1cb04290ce619c86678cce204c31c8f928cdf01dc14081cb042d19a633487828ccf19bc5988b2910260c644078e5113b62b9c2b98b230a52185459687650cce1eac3264b2d84461562573c9db165a0a7456e82ef1f25203e4078811259119be40984a106322c0c337860f0c222c94582857315cd4b260448153258f032c0668b1786a60cea573cb2f15ce130c58b85d10f02199c3ca922e902318f42fb85e700b2016c2a6466f8632204c2508b0315ce2cac408862f0f221e6433786690ec21c3c9638b2f0ae6277459285290ab2088c728863d0bee179c1e880ed06e6022402c854ca58f204c25092c58c5e4b0e3ca86670f021742581c60d253a1932409c81325862c0c59452c38bde179c179863aa57f009c01d81f29607204c7ec8ae516622c0c59685731646185429492bf0f56199c3b28557078e0f0c7288fb52583016c92452bf96620c643264b0390262c3c59883190bf217bc2e8877d0cde1dac3d286510c9a13ac27b85d71606161c24c84d3034a04f495ed2b91dfd4aee0748088a573025c0bb4813863248cc5738b111592204c7ec863f0bf2179c25684b3160a2bec233928b023205d448181631dfd48ce3069232a56f0b447c952b585a63e4a959c60d0c610ce619b82f51f250cde19c80d7066d4ac614285cca55f12d493d466d8cda1bb2956c609097a18ea0ebc1d503ae180a054c4e901514aae22992a98e5618cc335c66b0f354a7694e87a4a54f04e417452a58c1e18ba951c10d02ad4a86306864ea53f1e4c371c7a30dc54a7633787910c654a6e30d83ab08f50bc6312860505e218ea94ccabf060e2a5294bc60d0c654a560e8803ca527186432752918f4e1ba2947c5130e4a1e8c3a6528d823e065a945c609087a12fc273811f08cd4a261868a94a50f10d4229478b8f16178a393c7970e4d1ce63d38738a50b1ce43d38790a507199c37582c8a50311ec391872d8f4e1cb2054c0a9033149fe2fb85e9248108fe13e823ea4fb192c2e887a50f4e1df293dc62f24f3144c93bc7950f2e1d3a93ac61906460b1a939c4a524e310cc228526f804600e41cc526d84a2434a935c36707c949a604d836707d5499e15192658d7a498e3cf86d88de31e7c378526180f20eec31383b8a4bf1c1c92ec7770d3d496e03c83bb24b3157c2b4860283a3073c0e88602a4af01e41dc525581360faa929c59b0c8d4946039808887cb026c1f2449d8bde12646554497893a17cc24b524f8a32191a926ce4509a63932922c09b06c24912925c07906be0eea924c07301da0222923c073077549161fc83e4a487166c2fc85eb248313a4323523f84fe090a91ec6310a7a48ee3c987578f461d5a91cc4e10c8d48de30085f3033e0684173523587ae1372919c6310c9a1e44918c7a70f4905c60848170a45f12d431a522d92ca0c2c639522b887e110401e52298b461694062522783a609ec10e522589da488e21d84d6a443488425584ad19dd488667584b51a31) (ReplayFast.packedGroup 6 0x91a9a0c27d048d4cfe248850c9e1b024412780e12651202e9348fc0801f003c98592b502c2202c7868f68a67b03bc07a92eb1dcd3c360b0800f10160a040488353066e0cec16082df03520684786533b9de649a477b533981ea4cba996ca7b045a285a98ec081000a04a2983c05924a14bce99680c48faf275c4ee87d70b6a4b5a79ac67d0f421b6a537c09b01b1202e98592b5050201dc168833f042a033c0d481a1007606ec0e583eb101601b49938a6f1e6a4c74125824f1cc93cd61368f191cf63bdc7e680e702fa107c9794a6f8c7e06647368f2b1dce3c247b88f7704a205f426988f69017069406792b514de3af2007c28100ee003c0e5880b0502058479a81a9034a06841a9833705824c1a99bd33301894cbe99780c4a66b1e3c34e531f9a92350c2d78d3ca60f025498393271e1928ae5148a2f0b4228aa786c26d1d823c34774806d01ea039c094931f26671a74998c78f0d114cbe330868a9e6b0a0479a809500ee0362996c68d054a1b8633186e0a65700241d7532984da0a8496b86d9001a01b403886551d7a3b2c3669269046e16147675327811e0244773400f8502025403b800f067e0b4479a80d89f1316bc54b42318f3e1a62007c00f0c7a0a0404a930704ba058406581a9034a0684118809104e63e2475b8ee31e063d04073841f25e64c9604a817902f602d402e8e90a5e701b4979532380da0114071932181024b4e06292d30ce13e260b08281012a4c1c0078231037e06840d281a90c7a097403b824b10163e2298fcec11f1e01b420f80c49f130254760806d263a23d47c4531b850201dc405c2d1042908c61408077042a0b447b4400f8c7a0a0404a930704ba058431f8025006e00ec975880b0cce032c0d480b9016a0fac0cb83ed02f2003c0d28230801f00dc97581bb0c7a0a04983825d012209cc98d806d263e003a355c7770d554c7e112824b263a3e240a68e44a63b09cc04884190b0a2c2c11b86cf0cb21a1c06280e71dbe134c78f400f9dc63c0c7a08f3b01ea039c007531b8c7a0a04983825d14de0cfc16882df1d8129be01b92eb007606a40d283eb1d6e3abc7678ed7049616142698b0a846308c475e480b8c7a0a0404a930704ba01dc0b0880b05a2084c9878a6f14263da279ac0cb162d29be987803b004a025431e85f70bce27d407580b9081602241dd8a3b0a9a3cd40f48a6e9e6b3cd471683c51e71284e1168a1b0b5e284a987c9d713ba16bc4ea480b806e4bac01d80250c7a0a0404a930704ba0cdc573833f068202e405a81a9034a0fb40bc83eb261e3af47598ed71d6e3abc767826d0122039c20f84d30496202c96b530f8c7a09740368231261e09cc0488f3b1e323f3412580e7083e4b5a987c58513ae0c2450a42319e123b9c7bb8f7101ce09b404780f5001f107c269800e82c318f4118930f012a0584408931785020974983c1d3048d4bc60f38dda902305847a1930f260e3d9440882211ca24b9e03992e580aa022295bc05524911986330869f025120460b08f431eca06f498780950462092431e825d04fa091c01b92eb1dfe023c40892e50fb9204613e930f012a091c0169307259203640d48fdc8fbb09a403780c525ae1a241a0865d066e1b04160820882c34c3c118824904aa3dec048826702c206a40d281a11fba3b6c77f8f23259201b407380c50d12197436088111eca1f7496b92db06820b0419b47dd81ce088c7288f93256e4bc20b0c1610ccf0a0419f833b05a20d4a0b0d30f04624b9c72880e504aa3dec7b281c500de4c5c3ee817925de3bfc02f9307012a02dc13380910492199c19b834105421b6432a840b07fe194c3668fb51fa208d4023835902c2007298cc6930d794b9e3ee817925de4b9c77f53178fba05e49778eff10223d941118e5125cf3e4c95bc14d1e4605ec756481180ee0a040e592b704291f7679180e726260a047b2806f25ce394498b82c11f260b4c0a98edb1fb21f7409486990caa1abc0d9850f0a22204298bd31305023d949738e5100de4c3c11880e704aa3dec1338091066e2c141a0814703623b6c35787dd0caa1a1434c80c502564b24237850d1fb94b9e987823104aa3dec98982811eca071413380910cce0cdc1a092e88ccf4c3c118822304aa3dec0e2826705824b9c33353158f3e1af2989c33f06764c461778352a61f4c2c118530d8f421a9a985c63d2613097c131809904fa4c0a983c2310c7a031c06680eb04be4c161319303839a091a980c79f0e014bfe06292fd8d4e1c5e3d08686801f05a435386ab0cb219843438717018a003c1ee423184623e4a97dc6af03654bc607a806d25e14be607392f783624bd606292d30d5d4bbe04b8172a59b4b340be80951d052c161a9833684634ad47bd823104963d0c1278e8300be02541338b051e464bb472892ef02f202d40658ae702e60b0416982d11dfe3b6c7b280f525bf071496f52ef80d6039c133809125de06a40d281a11fba3b6c77f92c925e703d406292f18d0a1a1c34486550cb2197435786a70d3a06cc0b484ed02554bbe1338091067e0cec16883411eca071497452ed80be025431f80e903e602d401b814d032e4bae0d092b8960b08c495a8f7b012218fc06680d101ae09941408f65038a092c1278f431d06017c05a8179160a0cdc1a08f2325d239440f9814d006e4ae40cb52e98446)) (q (ReplayFast.packedGroup 6 0xd4c9a3856f066e127c16093b91f0a3e3c76089dd139e13dc4e64ec188360a3414d8ec11dd211e407a9392a7732b7c5688acf09ee3e3a9d6c26704d23d1a9cac41b082e4e52976c1a505a60cfa7eac2251e4d2cb607e92ea8cb3270c18389be83fb196404582850c7e3a4433081a1034a06a42e685c925da065c08f8151023a147c0fe89cb13b62cb44e884b11fa907f60a6808b050a17340fe82250ace38c20fec2850b9217349d68f270ae607f29d6c28526e7159c2e652eda5da4cf6473930f860e23aa976c0cb019e4bb4965930f267a05f42b38f06a67b159c772530f8ace39a2965c0cb019e4b2a976c63f0bce17bc2fc8ea7016a4d7c05d806102ae11ac21084cf093e15bc7838ee502f63a52753cea725da39540bd8e5ca5db06140be8e889d4f3a3476f81811cc13a4617a82f3066d196632c87db850a1f5e2e985c88cc30cfc177833a8cbb2b0c1838a988cb31f6c111821f02c207fc95a930f0cc238cc32e86588cc31f6c10f930f0fae4eb40b0869304d201bc95a814d1d4e3cac75b8e9101220714078866126e53a9e95a8ea7012202349768e6c9d4f1f6c10f930f0fae0584349826900de4ad47538ebd267a04a434f87770d16031420c841d0fb93a9e02c81530bce18fc2fc814d08ce3a9c3ed821f261e1f5c9d681610d2609a403781c525da07f40f9819d006600dc0ba93730eee1a7c9d78ed31d0e152c763844f1cb2061447953af825203d40788e88a6e701bc34586c3018a16e41074ea78fb6087c98782230fae0584349806f256a18fc7598f091c523a9c7818091029a3a3407881290d324bb40f9879f1cc2067401980370cf601240ba80a103023b7a987c0db263e039c9838f028fb74eb40b0826903fe01bc2fb85ef261e275c3ed85710b4216d493492d526e6039c9dc47d7a75a058413481ff0bee17bc160833706824ebc98789d70fb61f5c2b8937301ce49a49dcc5851e314ebe160833706822b9c95a821f044608049d793b31c664c1c79553b384d201bc04893b30b4216ac9dbc237276b031438b86cea7670244134806f25e60a942da86d9046e4ec63cf86cca75f038498f80e71cc24bb478153ad95924e361838a9ea7134e349c48e6ca757107420c8073271639ec53fc0552575197620c841d26511966037816104da024406286890cba1b0434386590d9e07142fb85ef046e1614722932924d2154c2b88b25041e168416092f306820cda509c1a901b11f767b892691edd1956037826d018a1a2432e86c10d0a195436c81c5269a4b6c3ee854f0582284c19b8a7f0682169c15353a9813209f41218247049206ec3ee53a787ce4e2c1f693a58082028a9d1c1c50aa6083a9d0c06f25b608342a98f6ea73f1e3c360539d843e088c716538d84a2093c7954ea78c7e008c02a805900ae4bac9858e6103323c0c7468edf0302094410f88ce8d2706941698337067e0d0413e8693028e4c7a349d2dd264e1a4c78492dd1dce051c0a1814b1c663a5c7538df7270f1acc9a1c78f0ce91a4e96e9387028e050c71293431d121a4c6fb5387828e050c0a593430caa19c43578ea71c5237dc7464ea7836206e40bd850f1d4e14242888ea8a68701bc13686850d7a031420c841d2652088c9a685b10b7229fa994ce4524d239026fbc06f04464e1a045c16104da003c9cb8f0d011637dc0d292dd05a63b9419b8f070682051c0a18e311d2a01ac0bd92f69bef003c0458f0d1bed022e045808f01223b947a381a126853c360738f069bef3c340078ebb00da05849cb826d018a1a1434486550cba1abc34e93291e8e3c1c9c6806d025204ac160846f066e0d040dc850f0a0a3d8423c84ed09e63d546fb9269273316147ac5329813209f412182472616009401681cd1e4e08949944f0d801e3aec0b0939704da3c347a3809904fa090c123930b004a00b401b81cd1e0e4bac7938ee5011e4c8c994d2bb1c613c360078ebb271a01b40b0939704da02441148f0701ce031434286550d5e4e64160833715ce0d0478693291cd2092412580951e4e017c05a939b82f206c29ccc06d01224cbc9cbc419083a4e567ac92691ea94e4e03680c5266604ba9c6c0ef01ea4e329c8c46f08f214347b0538f81ca038447a8e18a71b4bac772538b813649a41f383ff1cf14c7e07380e51c5134ee69d931f0b4e351a9b9d2b526e54e261258e64a70f010c04053859eb2154c7dc53839e6a02929c0c7a10cf94b5696a82a2a6ff0b0496d537d9dca3bdc2a992691de54dee9188754a6f339e499f8e80a6ef14f495ec5e3257a1d529bac0eb00be02d29b9c0e71e11027e124809300de1a1c34486590cba1a9c38a86c1041a082c160801700362b9c19f816907ba03440bc83ed013e02ec7365371812201bc0e2934d046e4dbe35f936d8f421b3a998d3310d814dae037934ca6d316846f853679eb239149a680e524cd4d960be80c501464d8e342879f0cf54d86070825105454d7e04a805501694d7666c85a119a54d6e31f805500ae066a995c419083a3ee2332c70b018a199434746638d7a1b1432a86630ce21c2499553598cba4d5e34480c4a6ab031434286890caa1974338870526574cac04253538f1e1c129a8c06f00e23d529a7c1bb048d4d360e2820aa697154c9a4c35b076923d604a88f4a68f17ec2f782e916094d161ad847907694d0e95c827d006e) (q (ReplayFast.packedGroup 6 0xd441118347108a1e92626c07b263e088ca088c4d04ea2bf2a0ec0d7019e4b6c104934fa69e3c2257ec06b263a1d1c3628209002e001c57e531d80d619e4350931ca82f107c9645331a6620832626d41125ba06842fd85ef03fe0bb40d180cf00d64eec7878fa101c6020433886750cee1e7c3c787770d321acca0c8129025a313407784f3282d3026626831f1811506e78c92691e2d506635a869f019e01ac094812d01de13b4a0bc17502f206caa0ac7770de9503e067806b025206c4077940ea82350541119410a82b057c68e81a125ba01ac7598ec301c609d41a88223068e1e94427832711251e9696e8eb303423b0c1a381a31dae504c06b80c525ae1a14124879f277e1b6475e82a7045a173c3d28c76a827105c20d8ecf24d23b2aa08c1a100d60b149dd8f0f01c6020433886730f3e1e8434286990cfa09a4a06540f82f205d2a06c1a11e1e038c0d18fa100d6503474e80f1025611e47cc92691f36024c20b80c4a81b068478780e303463e84067806b277203f47388175011a05e4062841708364e9c7cd540b81ea024417f82c502ce4fc499a86a88e2f007406287170cad1b563a386d4a60702649815407a80e3bfaa04c3eb1e75501e17f8f7aa80b073412f470b8df21c2aa01c30712754d8e9b180c4a803017c12a81cd03e54ffe34380c4a5fb0bfc06292fd02cd4ff60718f06a7f703cc0788ee525ba3aea9fcc0990f614fde9c381b0a637072c98d53f580d60374050808327e74d0c33f53f181ea04a29f7c2ff04694fb65ca830719194fae65e830717ad4fa621d84ed09b14f9e2768e00a7cb10d422853e3812208d2376c6ed27c30c341828b60a7bf2fd41838cda8cd719ac06246ed8dda31c29eed2b901fa067298bc30719bd34762f3817300f64c5c68e82ef275f4ebc5b053bd86122d829d9c30715854ebe1828b78a62f05cc2f3807b1a3a0bbc774c307061a31c268ed2dd0bf617bc0aa8b2d05cd344603580e3036204a499a86b28bcf179c7448d11275e3892688d3d702e6179c7448d111dbe088c7748ee505de05440a182d11d5e3bac98b83471a393446160846f02723abc036812d0d321e7c33893af1c4a08941118ee91dc63b940a8806303963bec0fc8d110a96011c77753af829a3ba2341c6d50e8e1a0a98bc0771df611bc23a8ef325eb15b41df4d1181ca020c1e383c91de63bbc582c56d2495179e31f810d032e179c48d880f860e252a2f3cedf0c7e04340b98ee905de4f5c2f385f91d4e2c14233880f068e3bac16882d31dca055c10f80e916534c1c771480f901e2de2582c10d1dbe039c0b98ee905e60bbc16093d70296054c7578e2500da4ebc02182230d323b943cf82d10ce21abc7758083068e349c6a38d45037221be30684ef255d203e0878d108f63074c13d82468f4b4b740d185c91dae192476d46cb8f0a1b2a39dc02300aa06740ba46efa5ea06da335c7770d1505ce0b9926327a2127618c835086070bd41a741fd8cd61caa0b9c30303fa4f6477588731efe049c24e86ef02ee008c0b9886f0c7e1cec0ce92bb02ad1cee7bf8127196e337c39d8cc309de3e8428284c50f4a0bda39dc4cd0e760bda377c127196e337c2fc81a30dde3e8224eccb719be17e407e92b903463e8427b815109391e96093873b1efd07f6582830316c20cdc9eb887310de07f43d292dd0e7732dc66f85f905ea1cec66e47a5996e337c31f85e70bf23a240cb894b021e327423384c9097e4ef466141fd8c7a2cb477487a51dc6078c10f81fd262e3b923d2cb2d101e3b94111814d1c491cee95987910f4e1e9495084eb0ddf13dc2778cab093a130c661430386060c1c5a34303860a1bb41818b051efd0c0e18193df060a4f5c1a88ae70dde0cfc068827d050a022c100873b25d600dc01181f30492022c0b09307263e088c9d98e328e77058431f8edf1dce039c1118e2500b24ecc0a68249049e065c05a8e5c8ddf0d449ef81a1034a06a477e85ef0bf20c1c5e884f709de2f0c5948bdc8ddb0c1c5bc46e98f461cea181c30727be4f845fb830317a2186431f86ed0df61ec432784eb09ee13bc5e18bdd0982147a181c2af0dd21e9c3aa8bd10c324f5c31e82c9058e049c1028bed0aea2f945c793dd25261ea43d186ef0e760c0c184830b0452136454c891b04c21774059853b06fa2e829eecbd10bde17e49ee46e997a218642f785f90dd21e94164864f024e4f7627584f709de2f0c9ee8bdca7c31864157863d060e18c43c987a30dde0c0c184822904ba2a629efc30717f14f7626084988f2b1e5c3ca53db8d1a03129ecceeb25ba3b0a9dec50527791c963d18724a7af285418389f4a7ab0fac7cd53cd848e3daa931c341279e4f3466f46cd8d9a498c15053d395862cac18f8ad8a7a331c49e7d3cf06360c9c6a353cf98ba0c7c61053cd864630429e5c23b0da21b3c3c787a10d821b6c96d934d0646153c9e4c2a70b9e17129e3c61709e6193a9e2d38b1f354f0e7cd84191f454efe04b93bea783068419f53bf848a090c01b80d725714ef62778efca5bb067c96e53b9812e4ee29ddc0970082010c7388e9d277303f40c68174939f1e9c3d292a08cb3273c32c524d9dce161477b49cf939e003c0fe8f4b043e088c7978e37258e4c1a4e7c1fd050a273c58b4ec1a49a38924e7c28503fa4ad42f785f9034206940d485cd264e) (ReplayFast.packedGroup 6 0x4fee27684f314c93a560358221008a0202192ce95064a1c0274ac325024e15bc0d5831d01c601ac7728f4d01ea4fc49fd8d110d3a39a40bc817b0f1e3a5437992cb28323d1ca19c271189b0bfc1944325824e15bc0d58c4d1dca3d340bf8324a863035c2e685770b915066124806b04aa3c9c1358225008a0a840409411a6861b72192c56f1dca0c7407180d7019e01ac0d893bb0d6a0c9417f87771e8e1b7c1238243039a0924793822505414fee2b78ee5011e0c7407180d7019e01ac0be81b127761ad417f87771e8e1a041218249008202829ddc0f5011e4eec0b34c4d989a0d449fd4c4d858a504218ec341063a0b0419b8c4d058a4feca08d3cd274a15bc77580f5011e049c0d580e3019e01aca0880830ce21e7c3298699003a04ac1aa846f07d614147cd850f2831504606580cf007e01040238e7128223e52a0cc56f1dd6023c071806b010619c433a879f0f1e194c359801d03660d64a0c8f94a79b035c06781bb038a4f329d2c1270ade06ac9d28f95078a0f247cc8f9f285f120c9fec51b0a094e962b78eeb01ea023c09381ab01c6032c03593fd02561a643cf867b0d5e50640d9850f08560fb420593a51ce1506606580cf02f605f474e8e7100ba504620580b6a7fb034c23785050a363e7c23a94111f314fee2b782c1066e0b1477580f5024e06ac07180d300d605e49fe81b30d661e3c33a869d27f604ac23785050a363e7c23a83c91f323e54a08c35f07714ff631f856f03320b0419b82c51dd603d409381ab019601ac287850508de04ac34c879f0ce24feca088f9f09063e641e293fca823143c06583c927fb10ac2058f94a7f7038c0358223010d4eee35486a70f1e1e8434e86b1025606cc237850f0a0931361a0831d05820cdc071856f00d618fc7728f4d011e03d418d83231e9631340bc819702ce047c0a886a90d4e328c7ae878f0f421a74358812b094606ca626c56f1dca032c067895102f605f474a8e6900ba054405b8f5d08163d441e48c8c863b038c2b7806b063a1c04772808f27e21a6434f879f0eee19c43458c4d018a4eec7938045044a02029ddc0e30196033c035828d010200fc0208e69016a09549d64c4da72a3d840d483471e991e962a785cc863b0c74380c0e3044609a457e431d8c7e15bc0cc817901c6049c0358ee5011e03d49f8869f0d3a1ddc3c7868b0d52059c0b4831d11ea3d6218ec08f0bf617bc2698f6103520bb47a69263063a0f64062456f81ae033c0d081a30f4a3134380856f1e9a3d8478394111e8e4efc1238249006e00ec0ba83eb02f23d64049834728464ff40d88d110d6a4fec3bb8e950d024ee40508e688adf4fe4a1793bb281a15ba9ddc091011a024c7368e8d91ea3dc22b7d3f9034201ac2b78f6b1e12038c13580c5189a4fe478480e303423dac38094308adf503c3808c4d034201ac2b78005277604a413893368adf503ca178701189a068406b80d3019e01ac7468175006e00e407783eb02521a7c3bb868b0e0e03141388273042e3e6c7d1854f0ade4d147cc540f80f64c7a746c07b263e099c0bc942f00d60314746824f28653a363808c4d00d61a14344868b0f3e1e3c3bb86af0d3a04a409680f11d1a5064a0781b309e60c1465e4e8d9cc24ee4746543381ba50bc3808c4d0342034c03580a10cfe19f43c787a10d3a1a1c09680c508de11e413882731f323e8c2b783bea85f4fe43808c4d034606840358fa11e3e3ddc071809104e250bc06294318d0a1a243cf878f0d5e1a741a3940ea85f4fe40d18f770122033ca168fcd24d20fac7e0803906c205d47d88179008e0f1447a8e81049e4fd2a16c0d7082a10647e08fdd285315bc2e647018e02068c16087a51ec24fe47bb815f1a3a035c06980cf042a00ec42283eb1fba16147e647018f4a068406b80cf00d61c049fe8f4d1e0e4e54a088f47277e091c124803b039a0fac7938f5901260d1c135822525ad50463d29395189a06847a693fd02be347406b806b012209c406286890f1e1c14a088f590b0a3d942e6854f268a15947aa54238082010c73493b91d2950463d29395189a033c035926907d63d541aa836108f20eb41e28f508e031c04a06c41f108a4b22380d3f9189a0684a0887010e0a1c1c3cf878f0eee19ec344869f28463daca068273108a3e8aa11d4110e0a1e3c34493f900d650a478480e32846024c42280c5285709e47bd5429a8221c143c7868900d601ec0488271263e0312a13c347054d50969fc87831e555046a089423a7f20b0462681a303424b7406b80d3019e01ac2f785f9042a086c01b803b02ea0fac0bc8f191f363dc4071809104e20314342879f0d5e15b40d88fb9093e0c8c18d8479196150469fc82c1189a057c68e80d701a601aca0885850436153c2b693451edd1e0e06b80d30f0550461608c4d01ae034c035821b0a9e4d14422856d1f8931363d2815f1a3a068c0d092dd00d63aec7598ec31dae4fe407194131d7a024413880c50d121e3c38294110582508c76785851899508e06b80d3019e01ac93483eb1d9600ec1aa8361043a3b1c2a79421878a0ebaa0fc54f042d504696e81a31dae504c0d08ec30f4a3aec9fc8ebd04e23acc071806b0122031434587770dea0d1c1968649189b3b6c422c0d726e51e9696e81a1189a3b0c13a8eb301c650442fd85ef03fe0bb40af8d1d00d6)))) (q (q (ReplayFast.packedGroup 6 0x5f41a380f52776344419389688ceb01ac0228225010219d43c786dd0546509c1258f6a9ccb0c749fc856f019601aca1c81a728263adc7988ee31cca4c9479582ff2775504e18e80d701a6504aa1cc0d701a6504c7a054378d0a0312a10c8f51f3550361a382ff15614f3618e940d09d6173c2b7831d27f24c9c06b80d300d64cec00781ab2592031434587770dea4f3411292cd068e4bcc12494131e863b8c795864905fe0caaa09c1cb042e15cc0fa52cda59a3cc29e6c0c50d0a1e7c36c93f92452509c0e5821505aa3dfa99dc84506394b367bf82d50f054b26133826b1ed548a606292d50d0a1e7c36c94271ed6092c7984ec7a64e3b9c0e2943a9cf3105c20d933a863b035c3eb831c9127105c20d8f9b24d23e6218ec31d034a224c73ace7504ee09e47a64e759eca09d47d14893a81e0c740d292290ade035c067806b11263d9477f8f231f463f74964808f018a1a143cf86711cea3dec12381cd1d2a3d0a73ac56f1dfe023c03592c9018a1a1c3d086cf0d4e032c06782ff038a08d412492cd02ce05ac00284d31fa20f9c1f693651a7723d47414893a81e0c740d292290ade224c7b08fa11dfa34ec7bb82ff1cea106420e880b90163f3273acd3b1eee07142b78efd011e033c03580c50d0e1a243d0878f0d9e1c1411d85851f9a49a41f58fc106aa0d842a994211f6134ee2b78efd011e035c06980cf00d6091c01d81bb039a0fac7a08fcd04421064a1d854f0aa60eec7e04893a81e0c740d2806b083e0d4473a8893011e0314344878f0e0a39e469d8f071e9a3d643248ec6a74f0d1c6964d3ba74e088c69d53a7834a0d4406b80cf03764f3412386491e123dc4763c34709a634b269dc41f00d6023c062868b0eee1d14344878f0d821a143cf86d9034a0d44a1d82090aa60b049d38ec71a763c6426986dea74f153c20f80d701a6033c7cd8f991ed6134c1238243007609241e082a308de169c2804ec7868e34ee047841f1a75224e18e81a506a2107c2b780d7019e3b947758edf1dce19241118347048e224c0dd8d3a9ceb0c740d28351083e15bc0488e751dca3bac76f81c504460d1c69d4e7981ae033c03583d307d600ec1aa8361048e3db47a3934f0fb939d620f940f00d6023c062868b0eee1bd4344878f0d821c14342879f0cf60c740d280cf1d8e49a41f383eb07da0d541b088f5282650dc73a8e7902fa4e9aa1bc08f1ea239a4023817d014539d6047806b0aa64d341d7807d078a4d9473a541380d63c1c78b8f13269f154ca104ec79d8e4d3ca1c8f9aa69f192417f834506553b1e7638f0ea597161465b4ec79e320bfc2c284d3196d0c76914831d0ade035c067806b1d5e3aec76b808f2596504c7638ebd048e00ec0e68eb704424d3c76d8277286e034c2a7855307763b2a9a7c31d0ade3abc9148ed7019e035c7638ebd048e3aec0e68eb70442504c965808f00d617342a7934f04d250ee970820a9d8f0c749148ed728263aec965856f1d5e023c06b806b04de3b1c76d85cd0a9e088ca1bc20b0d8a1d1c34694369d8f0c7475d826f24523b5ca09856f1d5e3b1c767943989a6161417e8cb69d8f15bc757808f019e01ac93483eb1d960d541b085531d8e0f141d787050f1e1a24a1bc0c5269f038c7595229863a069c75d8223063a069c0d48ec31d660d1c18e81a71d764b2c0d48ec304ea17ec2f782ed00d648a410592cb0ade3abc0478eb301c63b0c035835127a24fec76d85b11a754b2e06b80cf037607141238ebca45301ac18e81a703523b0c2b78eaf1d763acc071808f04ea17ec2f782ed01ae1b1435e87470f3e1a3436c8351054e4f442e792290b923b6a604c24905410c7618e8c0925964d3aa0dc419083a506aa1ac2490485507606b85cd0b92153c2e79265a4ca08329a7c31d269e3c3aa0cc5851ed534ee13b806b01ca031434286890f3e1e3c36c86c1054e082c2e7859f0a9e34ea9fdc26901ae17342e4854f0b9e082c932d265054d4d3e18e94191e3e4fec604822304d215bc76f808f01ae033c03580e5283a3c8c2e685c90a9e173c15386dd0f1e1b04105934d269d507620f93a90caa3c229fdc31d0ade4fec76f541983523c3a9fdcc0904460c749fd834128323c3a3c4c7a30f12178aa0ccc09063a0cdc160826900d6507436287470d424fc29fdcc09063a4b2e2b792cb1dbd4ba650289fd863e27f2965c2c504ea01ac9f8869f0eee1b0c111941c9d531e3c60dc69d27e1302618e8f068dbf30242d4c31b064632f2192cc1b1a5a0c9c634431d864a0c742d48127268e1f6c04545a981c601ac75486b30d6a1e3c3bb86750d821a2c36f85a91df7088c04045a9844601040038003007e038c06b806b04d23bec15380c5041605e42e785a90b924ba2754c0e300d606c40bc8ea90d321a7c3cf87770ce21b6434586c30446020401f8003000e010477dc0cb01ae033c13482a1054e031410582490b9e16a405a85c91d053aa611180e3036205e40dc92cb0e020b0419b8353035215bc06580cf00d63bec07a817d1d5204ac36e93fb0f1e3a047a0867500be02dc040804708163ec277dcefd0a224fec77d812b01e2054474452cb81c615bc06b80cf00d6088474a86710cea1e7c3c786990d661b740dc81b11d5209a415082490496090c7734ea982f206a407a817b02fa04ac9fd8e811d5209a415082492595) (q (ReplayFast.packedGroup 6 0x3c62368c4f909a609f417d8f9a89f308bc2698fd1282e023c18e806b0da23dc4139887d1f360cfc16080e5018a1a1c344868b0f421e3c3bb86cf0d3a1b0437a944909f121f67b882ff0c92220443e943901b11b4611784d31fa2505c04780e50da14f2e7ac8f3b8446195227cc273063a3d6479d8f9b067e0b0427c4f3b9eb20714139808f05fe192411a830f06551b4603580990f62091c7ac802d007606ec0e682771e760884a1d854f07764e1227cc06b04464b6a117c08f063a01ac11784f92796026c934942507d63f047bb83611f62011c1e288f51d02037433e826505063d8412781c5044608d404293430da119f604d83eb005e19f42e453cb89f208bc047806b1f9a1f5c1328283050a09fc7b08fa11eee03940e2822328960f649e58cdea89701aca23943a849b17142e7824d25a9512616f93f1267513e604784d30fae03441328283050a09fc27c8f6b264a3e6c1f383f907d603941aa9359288f153ca21c5d30b8913e63eb827f0506099406884d3045e023ca21926907ce0fe41f58355281203942e9806b0b8a153c9ac8f55044613e29acc06b08364d64a22c06b0e0a1b041d783c51ea20714111820aa813134c047806b1d1a1f747a38f6d01ba010420d82232811510e13f828304ca01ac7b88f5901ca088c2e984f9838a17142a7820b28761b0427c878f19c61b443798235052e0caaa04c3c528120312a20c3c50add50fe111943aa5bf0c7419f82c10ace099c96f8f58a87b026c1f5802f0cf919d604c8247005a19d2a1ccf71063218f40758f1906a250ae73d825f283f093ca06467d813650f41f346758c7a0264a15422f82c605941178675283e0354142867d1f41507e76b831d283e3e8419f833b05820d046888f1ea83f0bfc33e8f77005a00a4123467582c6023c03586750fae0994142827f278a3dac44980dd0082093c9b180a0a5db092c32c467589a60bfca0f802d005200bc06a82470ce908be03a822f0cfa3e8414292ed1f1d19f618e863d05fe50e47bb422f80ea507c11787db264908be03a941f09a605940b1808f00d6106ca1f87db278a3e6c06e804101360f9c1f583ed06aa028c33f867d0f1e1e8432d8687003a08bc062543f80ea0c74a098f711ed6026c1f382850b9250f621280d8a83f0c7431e82ff283e4b34a1cc09904fe50ae1218247039a03640758262a84b026413f9421848e00ec1f5541f85fe106c269808f00d6504c7b88f091d1a026c1f380e300820fb41359364a82709fc3eb54098d124d0c042540788de04aa9e9cfdd08f23b6a6ecc5f90bde0e8c24f8f6b1d7a3ddc7bd84790c9237629e6c8f51d014f167d08e7109a65082746cf771cda134c746431da81e0c72995cf1726563caa9ddcec31d9e0cb46a453a58a1e10aa347c68f01894d5617f8585062e08e299dced709a63b3a99ccedb08323b3a1dcc46f07714cb63ee84191ef54cae0be938aa64b3e647d0926909a63e6a966c7dd09a63dda926c3ed07cd3e4e035812a9e2715cc0fc4ea99a3a39969268efe9a9316141f14d478c92134c4d34d4384e250aa60dc6890f1e1c141aa803b00d60f14a0f83ae94573bbc02383c501052116237878381ea04aa33ac3eb1ee10f6e2c2823b0472005c18b8166865b09c417f8019003605b41ed823a863b0c74422832c8adf01ac9aa432d865a0c740078f0f0f060c749fc800f25920cb42b7932700d63c8ca0d80c50d123b7c78483510f1e0bfc63b8c710e0a161433a4783863a0cb400783431e1d19d6a0d80cf00d616bc78c926907d63c5c1aa8361075e0f14789432d863a4fe406b80cf0c7a19d42e4800f06a24b2460d8a2b065a0d1c14e8fa31ed63dfc3c1803b03960fac12e8f9b0b0a275a3c1c31d0ade3bac9fc932701ae034c0358217042a15b416082d51f323b0c20e9338865b19d418e80d70b92003c1a88c1b14564fe4964856f0c7a1e0c1968eff1ef6503412e81cb063a4fe42b794071dfe035c069806b042a3e4c16082d506523b6c75486f2865b15bc18e93f9264e035c06980cf00d6350c96b8225065a0854a1293d10076072c2c29408865b15bc18e93f9264e01ac6a180c50d161ddc37a86850f3e1abc160832d065216842f38d2702c606c23c1c56f063a4fe4993806b1dd63e8c6a180c50f064b5a6a1c5a30b56351a515c0d70b920a5c14a8d4314563e8a6a1c295052e281c14a829701ae17242b7831d27f228aca034c1b863a035c33a85c9001e0d449fc856f183639946a48d2918e6350c1168f7b1dce3dac324816502c60c9c7bb81a71a223af2732d3f9068e0a449968f6a98370c749fc80d70cea172400792c906a215bc035863f0c7a39941a38c1b1dd602740be819904be2402732d32725e635246398d430b6a501c7d14c1b868e3e8c60d8419083a4f1260dc3470ade3bac18e93f9264e01ac96a80c50f0708943448f31259a1e3c3c18ec30d3a0b049f846758ade0c749fc932701ae034c035863d0b9e4f3499d800f06a24b2433a824904ba097c0e588f5042e08542b682c11e5603149798689068e1e3c7758c1b1cc93cae9958fc5082a3f42732cfa1034e3b0a33ac5cf0ade0c749fc932700d618fc33a94391cca069c04e804103323cac12793251dd63b0c9d2817d27e94c961a3940d27a64bcc56f85b51dfd3cae31f856f013a06640d3831d27f201ac7738f6b1d7a) (ReplayFast.packedGroup 6 0x1c0478c4343a6aa09e4117808f063a01ac06286890f1e1c1434e834327f23dc4a108f6f267e13e475e5421a7f20d6c2b7c31d00d61434284846f075a0f1c2b74343a6aa08bc9e29421045e09e4047806b018a1a243c7869d0686211618e806b1eaa4cfc75d84f9908a14321a1c09904f201ac06286850f3e1b6427c80d51e72088ca22824504920d0c15054458d121e3c360806b007606ec10594418a9e0eea79cc0990d0a1e7c36c8671044650f41248245039a3a5479c543d84f20a841a38f16a87307ac18682a0a84309e4047806b018a1a243c786c10d0a1e7c33883a328423d649c282230416001c0405421811e01ac06286890f1e1c1418e835b28121434284846f075a0f1c7aec51b1eb950261ad806b018a1a243c78705063a50229e2c279011e01ac06286890f1e1c1418e8f711e8e50847b7933f278a3af2a10c31d00d60d6ca04c553279b4d3c1da5355845e1bf418c831d0bf617bc7bd8fd101321ec47b293551e560f6499f82ed1db6498c07a82c51e4630440b18d10a6ab3dec04c87b11eca0c6473a808f063a01ac06286890f1e1c149aa8fc5267e3b6c9e2c50d01ea0b149acc46f27254d5618e835b26aa0f1c7ec851b0a114d5618e806b075a4d3e237850c8dfb1bf4992c28326e51bf618e826b0dfa493499f8f3b1e8e3af4970c223259b0b1457e524d9f62504c7b74fb1882a0fa237ec31d011e01ac06286890f1e1c1436086fd1e823dbc43e87a584fe1e927a0c50d08de023c99f8f3b1e8e0cbc75e4f3b84fe38262b285cc90fb01ac7aa8f6f013209fc12382230376082a37ec31d0a1a11bc284806b07d20d6c1da83ad0a9e0f1c2e6827f0adf146c7ba43e9a8263dc2197c0f5058a4e4a117c22f065e0fa42b785b78dfa023c2db46fd81ba4f322dbcfdd04e649a47e0841d013601ac06286850f3e19ec47a86d11d0115be117832f1fba0fa49348fc1083a026c0478f770f623d8413b85530ade0cbc2db456f81361ec47b086fd24d23f04111856e8dfb49a47e083c5248a3ec21f4c32f07d216de0718f1e87d308bc1978fdd1f9a10641f48fa10b6e003c7b045b7845e0cbc7ee85b71eee023c79d45b7811e0c7403580990f6209f47b08247067e09dc0dd81cd05823d0411092e104110fa6117832f1fba1064047806b04f2031434387a10d4e1b3c1f493f91eee161417f93550476005c0b343e9845e0cbc7ee8419011e01ac13c80c50d0e1e843678f6107d23ddc2c282ff038a08ea1f4c32f1ec208bc7ee8419011e01ac13c80c50d161ddc37a822307d2173c27c80cd085a0fb417d887d0832031434387a10e2a16842d383df003650ea27cc31d0ce90fa613c80c50d0a1e7c36c8343054d0cbe11784f90b6e0fa419786fd01ba003c9e246fd8b6e08bc27c83e9065e3e8c139809b282e023c03580c50d0a1e7c33d800f0da24f12197c08f05fe039404d83eb007609c4114941700d618f406286fd0d161a3432487770e8e1bd43bc832f065623d412f8ac91c120b0403b854f0431382614b85c099bf036c06c46fda82e09c403580c50d0a1e7c33d809b1a761b46127924d28910fa6072822f09f216dc1f486fd1f46026c1f5836106aa09949349417011e01ac06286890f1e1c1466f86d126b2154c6554cdf845e3e8c03593251e9a4d3c7ca46fd84520c6414343e981ca16dc11783e91f4609cc2f784f924d217dc2b89417011e01ac06286890f1e1b4437e8fa319be154c17e8cd899bf3d34655c08b1e951bf6139809b063a13bc922943d07ce0fac017835501b2511421185af0b4e3822368cfa31f323cec7aa43e9845e17bc27c92690bee15c42db808f063a0bfc1f4864919b2337c2cf943d19c50fa61f480dd1a750fa67b281c504e249a404d941700d6031434286870f3e1e8433886cf046a306c12783611d0610041f445b789f249a41179417011e0c742f785f90da23e8c37e93f9259a3dac140833f067650e416082df06823af424f8f0901ea11e4688939302c632ac2db8cb08dfb08bc3688fa309f2026ca0b808f0dfa5024132827d07d64c947a683610aa6039411194411f29502637e84f9013650827d1c1611f451bf61178f7b1e8e09dc27c809b07d60d84a0446d189f2026c1179417011e01ac31e86d104ca0f9c1f583ed0076009c1aa8361289a4fe49668f6d008e0f140728e8d018a0274342825f0f3e19ec37e80a5070e4e2429b81f6a89b1b4413280e5045e17bc27c92690bee15c404d83eb06c20f9ca0b808f02be01ac31f85f9018a1a143cf86711836192447a82fb19be33642cf8ce3084233242768cb1093e12540a281991d4e254260dc06b1eca3f147da8223008e0f1404246d189f2026c1179417011e01aca1c86d100ee4fe49668d43018a49147b68c1b07d550e604d831d01b603747468247005a0362368c22f063239d427c809b282e023c03580c50d0a1e7c33d86d1284250e2a24c041014950e6324822f0bde13e493485f70ae24b347a3855305f63362368c09b011e3dec1218247049200ec0e683e91e860fb41ff8045014a3a0a27cc4d3045e505c0478fd109f21b447b894391f360a0407293caa873134c3688f7109f209941178fd1282e023c03582ff0c920394062868b0eee1bd443ec34306551b4627c8265045e134c7e89417011e01ac13e8f9b0c920394062868b0eee1bd4368832b068e))) (q (ReplayFast.packedGroup 6 0x1a1c1e287a11eda1a9c38a85d3248a08bc2e483e9019a50661ee938787da10b22d4c1bb049216a29c1c27d0ce94dce21785cf0b82153c1df4cab844632aa9b4c46f09120cbc76d4009811e01ac06286870f421c54353808b007e0024002800700820f740b485a91d060fb40bc824901794d561218f6a8b53023c03580c50d121e3c360808b04464b5c2d48208a6731e243b1487d84fe3cec2e6854f10f94cce9b48dec9bf3023c03580c50d121e3c36086870f421a9c342879f0db219c40458f471ed6088c32a80850a9e001400385c502da08242e7831b054d37be6fc8df30b5e37ba408ce7504da2042965c2ff0c9232f23c1c46f00d63dbc24887831d793f067e08f771fba49a417f92cb1f9916de045808f1fba3ddc2db8fcd26630d6c6a4532b88f204aa7ded331018922f604c941911793e9e18e85090116057c31f8f2b11ea491428d81991f4e4cac7de83c912dd49960be8d468da7192427c8df1075635ba349c7030cfb1e8438a43e781360f9a32ac06b018a1a143cf8671010a001ca1d44f98c921402117c08b011e00641ad816d05fe0fa2045d40f011608bc196c28126e6003a117c08b27f219f41968f9924d213e496493c324c9022e33e822f063a1424287850d08de1b4c2ce933304da146c3499269267e4d1c045865528364ce407a87011f260b0434c83370f3e0d047c2c6af03711956047806b018a1a14344879f0f1e19c434e8f8504fa088c32a80811d7a00140954f85863a1982349c5ef0bf23d5424d86931f094cce369859d0cfa0cb47cc933324d24f0a369c32d1f461b4c989cfa3050a0c7498946d3845e0cb418e850d0a1219f4287846f011e3d347cc8f0f24d24cfc79d93ad1f363b0c7b5926507b203d40e28f930d321a7c3cf87770d5e1b4c0d9816304754cce73a92658cfa08bc18e850d08de0cb4047806b1f324cfc76180f518230314999812a95030c74035828506760cfc2e485cd06820b042e7854f0aca3d5411192648cfb08bc18e850d08de1424196808f00d619f49928fa3001e1074608826d078e031434286890f3e1e3c3388705010600241d6467d865a08bc047806b0cfa3e8c20e8a7b04da199233ec22f063a14241968f5d150210549aa83c70ade3044142867ca6ab3d745408415065a057c31f863d0fae0a1413f8f9b1ed623d4738825f03323c3c0be824f11dd3d7613287d6950308bc18e8509065a2a041e387db1823146c7cf4a81845e0c74286846f011e01ac06286850d121e7c3c786710e0a0eb41aa800906b6495404282231eb129ee20e83a3063a1434237850900d629ec1aa835b24aa4e142b783b294f7107418e850d08de142403583ad076a0f1c2a98f5c94ef29dc53d85af15010cb6a07832c86871614608432d86860bfc196935524d208a40af863f0c7a4e2c04e824f04be3c5c0cc817d11d54d56117832d06863eb604d83eb06c20c7428483e705fe08a418c863d11ea146c210825f06a20f546448ab3052e31821eac3c7078a3eb2196c22f063a01ac196850d0a1211bc28783db07aa3ee499f8ecf01ea04ac34c879f0d5e3c64931c347037113e6141942887ab08bc1a1832d07b60c74284850f05fe09c4047841907aa0f64649926309f24d5434c869f08421e7c3bb8f2319b61abc36981b9052e08e227cc28309f1498e18c831d0bf617bc9c1933f05da498c1a88c70a7070c6478b83511ea30d1c63844f9884217221edc31d0a12143c03583a3082a3cac2b787d71e320a0c7ac8223068e021c9c381b8865b0d0c138822f011e0c7403580c50d0e1a243d0878f0d4e1b3c34e832d1ea20f6c7dc933f09f23b3a7a8c32d068609c4047806b018a1a243c7869d045e4d549928f50a6ab0c74286846f00d61e0c2aa4f51845e0c74286846f068609c4047806b018a1a243c7869d108a071419785551a77510c3b6c06b0a9e50fa2aacfc5267e3b6a197c08f065d0cb61a18271011e01ac06286890f1e1c1434387a10d9e1a9c17f822f063a0cb41ed850d0a1211bc2b78555075915be1e3851b1f91155636786a7011e006400d8167062e08d21edc2ff04e2023c1ed432d8aaa0cb49928fd0865b0d0c138808f00d60314344878f0e0a1a1c3d086cf0d4e08bc18e832d1ea20a0c2868d3b0a1115561a18271011e01ac06286890f1e1b0434387a10d9e0bfc11784eb0ade3d640e2822304764d3429485870aaa1db43d187a90c96286a2b7c34304e2023c03580c50d121e3c38286870f421b3c3538229063208bc18e832d0ade1434143846f288e0ed27a8c34304e2023c03580c50d121e3c38286870f421b3c353822f065a15ba69dc46f075a146c1e38fd88adf0c74035850d0a1211bc1d683b5078e153c2e6851b1fb10d0e117808f06860f4c04d926907ce0fac1f6803b06c215bc79c87b1284a09141248d3b16463d547d38223008e4e2c9c1943c9a7749a420e8fb51a76306c02393f301493ce604d83eb06c20f4c18c815f0c7e1f747b683c511ea39b40cc8f0906a205f41a389528adf0c74286846f01360fac1b0835524d20c64035856f0f62509473a80c50d0a1a243cf878f0ce21c1460d8f511e723d527a8c06b075a0ed41e285531ea115be18e809b07d60d541e9806b0fba15bc382878f0d120314132867d1a850d0e117831d0dfa4d541a1841d1e561064996933f01321ec499c9397058a) (q (ReplayFast.packedGroup 6 0x1a2c35380c48dfb130c24d46d1812e0c740bb80ef25ba3b6c9e98f65058a4e4c353c0e31e4516de0048ea88b5302449c9422f9d7a3444784416b8bde17dc1d185711eee08bc0b543d580d63b6c1ea8f6487b7161475e43d5858a04a2117cf7b0aa63d1a0b5cf7b1e8e3af432482c518b5022e98086708013503c045831d0012030c0b583d502c2003c20e939727064cb4111822e87ab1f6c0b5c009011605ac1ea83db05fe32dc65e85b506a23c8c27ec34718d10f6e00483d5282e4f0c7d18fa124d210747d343d5a64a05ac00480c3063a01ac1ea83db11263d347d08f9904461434248846f1d8603d47c986990d3e1e7c3bb86710d8602049a680470a9e16a21edc3d502d6022c18e85fb0bde0bfc1ed8351064a31a41768347267e3c5a1edc3db011605ac17f8f61044628321edc009272a088c0b582ff011628321eac16b0012022c0af831d0c7e105420d83db1f423e6c2848f0f11ea491428d81991ce20f540be896e87b7002420d841501160bfc27e8fad07b513f6114863d1f9a23d412f8e81049e2aea192c6df064905ae004808b063a17ec2f7816b282e0f8420e8419265a02643d8880b1f4e0d44a0d9269267e0bb47cd84f9868e0c921f0cfa31ef602643d88f6506a23c8c1118347144505ae004809f1ed605ac3ee83d3082e1bf47bb416b9e723ec204fd4251e764932004c08b001205ac0b0800f1022027c655822f80d601ec2fb85ef141a299453085af045a16142d08a5f26ce49a42b8409f801205ac007881102c2022c047831d00d617dc2f793831e8e088c5328a610b5e168452f857107461f74062809f25a905ae3ed80098116023c18e806b00124fe496480c50d0e1e8435386cf0e2a08bc27c85b702d63e8c7cc92691f3622f42c28d4907c2006400d83ed02d208dc0bc8249049e39c407580ba82d74b2404782ff196e218c0b6816b002e03cc07a8179046a0924127824b271613f49dd92cb0b0a3f0499f8fb88b6f13e4117808f00d600249fc92c9018a1a1c3d087150d0a1e7c33d808b0b6e3e8c9988f9b013623d43688e708b6f13e4117808f00d600249fc92c9018a1a243c787050d0e1e8438a86cf0d4e022c18e82ff196e32f4431816d02d6006400b80f302f208d4124824f049613f496585af279a16da27ecead1d063d0c0318d3a89f308bc047806b00124fe496480c50d161ddc3a286890f1e1a747b58f6909fa3dbc27c86d380ee4bd227ccf7b011611bc3c184f91f8113f600493f91ed608bc964808b063a13f4346c6df06a20c9227ed3f9011e0b0416a8dd91d7a143407a9358845f4c94004c08b011e01ac1178e75018a1a1434386890f3e1e843c786710d4e1b3c38a86c10da6002427e8f991e9a3e8c93482231f364d346a4854f06b216a69258f9489fb022c73a808f05fe32dc0b68017046a093c9c584fd27323d9227ec08f01160bfc0b6800500d63bea004c6d3011e01ac1178e75018a1a2c3bb87450d0e1e8438a86850f3e19c4045831d00123e647a68f6b00f249a433a82231f36033427e924b1f2a011c1ac808507ba0f241f683bf1f3e10ac23784830a1e13ec7d044fd8132031434387a10e2a153ca1d81bb003609141ee824907da4b542e7842c80131b4c047806b045e39d4062868d0e8e1de434587770e8a1a243c7869d01160c740048f651eaa3d1c42280791ec219d427c864909fa0334237850f26e50026369808f00d608bc73a80c50d0a1e7c36c808b0446306c04c85a9181203542a7800914ca16bc2d38cb7063e0a9a004c223011e01ac06286850f3e19c45918fc50012492c0428fb507920efc9b48fd898371b4c117808b1ef61f741e993c51f8219241a893a71e11302604c80c50d0a1e7c36c8fbd28760b040dd86df181209122d4c0990b511b4e047806b045e39d406286890f1e1b0434387a10d9e1a9c342879f0ce20e8c3698c1b05fe3d347d182230aa64d3260dc5ef0bee15c4045808f196e32f4431816d02d632d400b80f302f216bc11a8ead1836092412780651d0634ee07580b48da717bc11785f7074615c473a808b011e01ac3698f4d1ed63e8c11180990aa637b4a1d8df10376168453dc24510fb092496a46d3811608bc2f785f7074615c4047806b1cea031434587770e8a1a243c7870510fa3d9453d86d31ec121f6045822f0bde17dc1d18571011e01ac73a80c50d121e3c36086850f3e1b6418e822310fa026433a80cd1a76173c96a82a704921b7c12282c10376082269dc5ef0bee0e8c2b8808b1a76154c9998dee9a77022c1d1808f00d6031434387a10e2a1a143cf8671183649147e8835b283121f61d18f7b2742154c65a83271be116a612385a9048508be047822f04ce21f47a681c51a7521f6047806b018a1a1c3d086cf0d4e022c17f8cbd10c605b40b5801702f208d4124824f04963c9c03580c50d121e3c36086850f3e1b6411192db0eda0c8c9e4422f845e21f47cc8f3b1ed521f6117808f00d609ac06286850d121e7c3c786d90d8221f43ee8f47044637e42e794271e1137e6047806b018a1a1c3d08715011617242e280cd0eda10b400d92d0845f08bc133808b011e01ac06286870f421a9c3678df91e9a0bfc431816d02d6005c0bc82350492093c1258f279cd24dd47934df98d121e3c360806b04460fa6a23934c845f022c047806b28263d747b580c51bf2) (ReplayFast.packedGroup 6 0x8be0b5831d0772025c0bb803726820f540b580091a3a01ac03d822f02c2107420c93970b62168c2da87dd0446286c1169366845f0f541dc8097063a05dc07792ef02f205ac96e82850b9a0cec19f8341058208bc540841525be3b3a1eac3b902d60f5413e83e10122024c7b843e1801234740b583b907aa09f4142816100d60314342879f0ce222f42c293ca87ab025c18e817701de00dc977817925ba05ac035833b067e091c1a082c1045e024406286850d121e7c3c786af0d3a06c40948eb2877305ac18c80091dee3b941dc841926250ee611180091dee024c0b5831d00d603149d486890b6e3b9c3c782850d824dfc19f416b80120c740b58eeb012e05dc01c93d5001205ac68e83b91e9a4fe47b58585264a3e8a1dcc16b00124f647758097063a05dc07e8e9d281e37dc338879f0d321a14134809301de01ac062812b082e11bc2868fa082d705ac1dc93f925924c94934809b00120c743d8809b063a0f541de8009063a01ac75793271dfe039420e80c50d121e3c382925506aa0d8477783c5075a11bc23c850d1df90f56004806b25ba4c9c77f80e5083a0314342879f0ce249541b08a2a877309ac0b5926900120ee47798f5501ca4b7453243b982d6026c18e83b9077b05dc01c83ea877309ac12683d3001201ac77f8ee526fa1074072822324aa0d8477783c50caa198c009820a849b49a4004831d00d6509492a803906c24ae47778ef31dca3b9c02383c501ca088c04286710f3e1af41f4416b849a0f549fc85b7012e0c740bb80fd01de00e4a0792dd1a8605ac035807b077a3ee47678f7101220ee4062941707c23f321dcc07700d61a243c7869d07710ef612683d527f216dc04b831d02ee03f40778039281e4b746a1816b00d601ec04983bd018a3cac20b84191fba0f86286848302ad0ef60048d1d27f20f6c03b806b0d121e3c34e83bd0b0a3dbc1dcc3b902550ef6344878f0d3a01dc0358fc5025611bc2b683bc87ab09340b58e750ade503c96e8a5f049a39d40b5856f25ba17ec2f782ed00123474346822907aa10641ec83e087ab4efc1248093012e0c740bb80ef25de05e4a0792dd00d6031434286890f3e1e3c33d86710d3a0f543539423014239a404082551fa91a9e049806b018a1a243c786c10d0a1e7c36c867b0492002468e822305464b5c2cf86df287608341eb8007037a0b140528eb704aa3962346c097063a05dc077803900564b7438a87828adf002477f85b71dee3bcc77280930832088c07280990012347403580c50d0a1a243cf878f0ce21b042b78eaf058a3ef4104859f037629ea2b7c22301ca00242b780fb1bee3a222b7c079013200240358e9501023b8c01f8047039a00f41af8eee82d709340b593f9281e16dc04b831d02ee03f46a183a31e5601ac34686a71ee23a8c0488043018a1a143cf8671010615bc28446a7812e0c740bb80ef25ba350c0048d1d00d6024c1ed80c50d121e3c34e94070a191a7e1a381b08d1b16dc04b831d02ee03bc96e83a31e56002468e806b0d1a024c06286890f1e1a741ed869f0b0a4f4c095469f80d64cac7bb43db87b63b6a346c06b1ee23b3c7e6809108f230420b5c24d1cea1a3418e85ef25ba0e8c2fc86fd049a39d4346809725ba503c18e817701de0e8c795806b0d4e0314344878f0d3a288c1268e750d1a4b7435385fb0bde0bb4a0783a31e5605ac9df82490d3d1a9e2fc85ef0746127c2fb857101263f447678fcd270a11e445b469f84460e8c2f785f70ae201ac36892d725aa154c9ae831b1f7905ae34692dd281e0e8c795806b141a05ac3538091038a4e14a1f468d874617bc2fb85711e56002477f8ef71dca154c049800904460394a048efd0c9229e2126d325108a093404b92dd063a503c0bb8b2304fe03bc135806b18121434237876d1e8e3aec7ac809102561a7c3bb868b0d1a03123b6c31d108a093404b92dd281e05dc015803904d61db411183bb18351db618e8c090a1a11bc422824d012e4b74a078177164609fc077826b00d6153c1118a61269a02440e286c50eda1d1c350868d1d9e32ae162812e8d1b17ec2f782ed001234741ec868c981321141268097063a05dc015803918123d542b283ba98132114126809725ba0c74a07817700562c8c13f803904d6088c5308c1b077630249668ece98374b347654c09838a0244035854f0eda4d3420b86c51dae1d1c162931c964709ac2e685651eaa29969708eca94c34b3475e424d84d6002418e8ef71de63b940728223049a143424892cd1d5d09360048ef31e763b9c0e28093044603940358efd1cf21db41264845a64a211496e940f04d61f5c13f8a0d14bf3d649708ece941b0d6c20a809304d6025c18e817701de4b7403580c50d0a1a1c344879f0f421e3c33886570d3a1b0445e8a0d14473aec9c8812a941b025c18e817701fa03bc96e806b038a00740218e8704460b1496d48bd812e0c740bb80fd1d2e37dc7a346fd8a1a1bf4284484580123bdc99280091dca088c3eb827f1dce071420a809304d60394a25480b8ace085a3d8c3eb1de600e40bb478380d63b6c7bd8f651f8a0b140e283d50d3e1ddc3619441041d1c5604b831d02ee03bc96e80091a3a01ac04984190b0a3d1c75e82c502521a7c3bb868b018a038c78446a7812e0c740bb80ef25ba01ac7bd8fdd07aa0244a0b869f0eee))))) (q (q (q (ReplayFast.packedGroup 6 0x159428682351de50d0e04f8eeb1dca09ac76f80e71dee024c0378efd1cf20314342879f0db2002471281ab284e173c1dc822f01320d0a1dcc06f0b92171413f854f1d8d06ae0048e2501da087c594409f813e3e6c04781ab27863dfc78780e71e9a01bc13480c50d0e1e843678fa3001238e403980ed077202247b5802106850ee613480091c7218fc0e28585046e09241278e7107724d7a1a1c0ed00e618f49838089004a0154131824483573dfc78780e71e9a09a403780091c7206ac07683bd260e3cc40de8343082a3e641ed85cf07d2033c06b85cd0a9e082c35e879f0db20a8c124824b26a90d0e0048e3901da4c1c79881bd077a039c134806f011e50ec3d2834287d3039c0048e390a12143499f850f08de3b0c07a812b0d321e7c35786d903660a8c0bc817d04924d7c73843db80de17242e280d70a9e143499f820b08de3b0c36280f50e8e1a8409543439ed6002471c80ed01ce09a4037808f018a0d0c073826900de002471c8073077a48a402c8088877b002471c8073043e022402c8f3086871a243c786c10d0a1e7c35780e70b9e0ef42e480d709f908d6237934883573c3c1a880091c72023c7d0841709a608d413f8675028e06aa11ac0e700de09a406286890f1e1b047b58343077a174c7b580091c7203b431e8cb91be608b411a8b0c877b09a403785cf053a17142a7934c86873dac0048e3901da18f46348d27045a2b4411ad30704b9027e04f826b011e17ec2f78351046a033c06b83431eb23f4478c806f068e039c2aa8fcd034e0bb476793d1058a300461282ff0b6a16847b8943525e50d0e11a80d7019e0d4404f85fb0bde0ef40d382ed0686090c2b7825507b63c1c7598f03058a087c97483e887b709242fd85ef05da0c94135808f068e039c9e883d907b616dc75d806d25e6168417d8c768b6f4f4403792f325ae168410f8c25058a3ada1edcf651e8601bc10f92d6868717ec2f782ed06a209ac1ed8f071e123c8c75982c506850f6e192808f068e039c9e883d907b601b4062868b0eee1bd42db85851e8e0b141f445b79eca3dec1628c4c846b0d4404f826b011e002411a8e451eb23f4478c806f068e039c2aa8fcd0b6e027428483e10d6a1ddc34593ab018916de78c80e7011e18fc73d819902fa25a44b185090b6a143c37745559e323f4404794170c9203146968c770d0a058c3cf832f8d5e06c211ac351013e00241de832f046a4adc71443e985f6300211ac26b011e0d1c07382351eca4e5c28483e10d6a1ddc34580c500da4d4499f8eba846b039c1a3808f00de0fa420c8235018913f61f0850887d301bc0738347011e1424286846f07c21acc35a878f0eee1a7434580c5082a155407a8caa87c3143c0dc432f89d609ac047863f03321424286850f08de0f847838f232836398403780e1018a0cbc3448eb30f1e4cfc382934b1e2d0f86047834701ce0f84734817d0f8e0fa21f0c08f00de0fa40be8e8308320cbc0628e590d124de43c7835b0aa61c141da43bd86a2027c1de92b7001239447148ec11c9a0d1c3248d2c877b0d4431f8199077a13f431f8199077a3c8c78f84d31a8e0f840a68ea689fb0d1c27e8e810b6305f417d8938877b00247288e29077a39322b7c0990c7a4c1412144fd8bf617bc2db416b801239447198e290b0a0bfc7a8409f82d6026413f8247039a06ec0168025013e032c04480091c6238a498f939d00de0d1c9fd409f8c7a026413f8243048e0734131802d049208a404f826b011e13f40048e311c524c7c9ce806f068e4b5a27ec0e901b105ae0b580d70fad05ae0b580091c8a01cc1a883eb9e3229fc7b8863d285505ae135808f06a205ac7a38f0705fe0d1c073884d18e231a41ec84d3018a3d8411ac6850a121e7c2878f8482d70d44135806f02d61424286850f08de08d407583eb05fe4b9c28d80091c52392498f834718e231a41eb83d918c60cbc2058e211c7a318499f83c31c810fae284851b0a1e14341a8826b1e123dd41a380e709fa0fac63883d707b2318c7a0840b1ede3db41e18c6089fb17ec2f7832502720bb21f5c08f0bf617bc0b181b70d6a1ddc34580c507b249349e7933f05d908d6237806f011e18fc31e825f03320fac17f81c509fa15bc730824f01c22b0c11a83d9276915be2b782ff09fa18fc0cc834701ce50346388939049e0f64753832f028239622b7c0091c52507c70c43eb811e39b4784817d01c20d1c1f4c1b712c6256c35a83d90cd5093634580c482d701bc1a8826b011e0fa41f585b105fe15bc2698f1f068e039c63883d9018a1a2c3bb86f5189a05ac126456f86a217ec2f7856e8b6f134c2b7c3e10ade0c922d8c09d06a217ec2f78f091d1a13e41f0856f828e0bb21f5c63f0c7a097c0cc83eb05fe13f42698f1f283e3a0227ecc6915760d1c1278e6087d739b47848f7702fa0d1c269895a87d300247198e291d820bfc27e43e18bf617bc172834d06490f56037940a877b499470c43b9829a065a1a1c2ff06850cb6016802501110c769b180a4849b134c99d82c51ec108be73285e682d7051c7c741618eee1a5a004c16b281e0cb4117809b063a0ef4117926902d6002403585f70bde3b94779822304d209340b08571083a154c76387f5275108be0b5822f063a199a117d40f063a08bc13283b9012e05dc01b824727590ee600482691dc9) (q (ReplayFast.packedGroup 6 0xd0419a47a181421e1e3c3867e8f3f4d0c043479781d6102c05c478f86be0e723c6c0a10d0608da27ec091049606fc27e4365822a1294095436386ca0d8c301478b810220343674787a68602023c2c7410a251e0e21a837b08a11dee31c857e85d70c1c08942e385c617d417544fd84ce13f218ec08d06391de6037943a8eef01bc7de477181be4d92331c0710cc51db604893ee8ed709aca13476780e24e8a3b2c41726891d8604693f48eb70234a24475984de4dc23a9c0091d811d4603181f2810b01ac042408180d60202041c06b0105021e035808682cf023c0b3420980de0822052c08d014908de048823682d3023c0b4416d811e05b21d8c07107610ebe03883ae8143023405043df81260f7a1d6c07107590ed603883b4876701c41d9420f80de083a105c06f04150836037820c825f01b4097412b80da04aa096c06d02590f7604983dc81470234051423b812208ea1f1c09307c508e604882388e931e5c3c547478f2e1d92398c7970e611bae3cb86ea8e8b1e5c3ac471d8f461c7232dc78f0cb51cd63c787348d771e3c35d46958f1e1a52389c79f286d194e3cf86528df71e7c38946e78df61b9a3a0c7530ea11cee3a987408e571d4c39547218ea61c82388c7530e211cde3c287708e3f1e143b3471b8f0a1c7a387c7850e1d1c563c2875a8cbf1e9c32f47058f4e1daa37fc7a70ec11be637c877a8dfb1be43a446f78e8e1de237ac7770e891bbe3bb87368d6b1ddc35a46578f42195a36fc7a10dfd1ae63d086b88bc71e342f1465f8f0e178a00ec65f0039196e32d801c8caf195c00e46538ca6007227cc0e300d613e2368c27d048d1b3e07a812980da04a2366c4e725191b1631192ac847f026411f46c180ce494235ec0ed085d02f604a80bc8173025405c421580ee085210ec0770439086603b8218842f01dc10b421b80ee086a123c099048d090604c824084870264121424581320912233c60908cd0eee03c83ba827f01d409f40b7812a02da05ac095016902ee04a80ba8a9b181c2a6446d8c1211b2234c60908d11196304846488d71824235463b8c0a18ea0b8c09702e105be04b816e82eb025c0ba43bf80f20efa353c00926511a961b392568d3b03b4983469980ee489a34bc0091ca11a360048e4c8d170024724468980123912343c0091c811a160048e3c8ceb0024719466b801238c2333c0091c5919560048e288b9b002471045c5801238722dbc0091c3116d60048e248b63002471c4555850a036227ec6cd046d13e69fb808087d7023c079817b02cd0fa60728df687b3165c32343c18b360972192c26b01ce0d1c150423580de0b149f8417780f20f020b9c7470ded031637c871a813f1e7c3524089818a0d0c04f823500e6022404f823500e6025c31f92ef02ee03f41ec416b811a0384128804b0141031604f815f001205ac9fc92c9018a4f6471c8f9b1e1e01b40a6809301ce3a7407881531f3e05cc0d18fa109f20faa0b9c09f00120c9471c40c582d601dc1a8809f25ba002431f85ef0bf203147228f191d9e05341a381531f9205cc0d18fcd0a3e126423985111a3105ce0048e45046a05ca062c16b27f24b2403b8351013e031411a814d07d20226065808889f3105ca1643e9813e0d449fc92c9018a0c9611a807702e718fc1ec92ee818b024c96e8009263e3884714806d068e05cc70e80f107d2068c7268417018a1a14344879f0f1e1abc34e81b9025204ac16084ed06490fa600492dd1c4201b404992ef02f206c435986b50f1e1ddc34e868b0256031423784170a1a39320b9c0091c6618f49dc8e1904be093c17c8ab082d7027c96e815f001205ac0b993d91c723e6c7a68f0f046a053404980e704d23a7407881531f3e0fa497781a31f42224c1f5c47318210fa631f80091c7201cc1ecd2bb033905ce04f800902e6391411a924882e7027c96e85fb0bde0bb41a8832504d6057c0b9816b01260f641f4815307d613f406580db09f2031227ec09f25ba17ec2f782ed06a20fa411a925089f34b740b5809725de05dc0bc80ef0d0a1a243cf878f0d5e1a7409482c51e0e3c3434f43eba5ba3acc0738347018a1a143cf86af037206c4769851102f23b5c0d192ee87d30c940af817307b2024c13592dd02d6025c0048e31263e388471482c5068e031434286890f3e1e3c357869d07b6387407e939b02e90f6e07881288687002471b423580ae025c31f873a845f079c91e416b80da01bc75d409f813e4fe40b59325045d06ae03b880a82d7027c9fc8077001218f40b58e391f363dac9928fa30b0a03b4044805700b201549ad825d27123a9c47f416b86a2027c9fc8077001205ac1f58e4482d7027c1a8816b046a0bfc0d58342877b072c0fc434381da01dc044423581da0d449fc80771e120d1c9728f090c7e06642d88e6c835718fc31e805700aa4d6c02d8ea70826250c4a583d7127905ae9fc932502d5027e04f8ee500de3bdc0498eeb04d6179c1a88edf068e039c1a18235045e3bfc04c8419018a1a143cf86d903564b5ca1382490b3e09140dd943a8773069c99f423581ce3bac1a38ee500de179c2fd85ef046a10541ec8ef309f206ac16082ed283a4cfa11ac0e700de024c06286890f1e1c1411a80e700de0d1c979824907723b9c04c923e877300247128073049e29fc72e42358b9e17242e280d70a9e) (ReplayFast.packedGroup 6 0x25404b86130332138c4318865086a12c49554f719ed21f1404a809703293dbe311863a9edb025404b814503293dae31184c50c753da618a8816949f06048574a4184f6074c10b480d901a04a2519c0610171076e5278a4106fa28ca0ecc1d903b6180a7b2c09104ce4f6a349c1cb042d0f8e20a835b076a1a4c1f1465380de06f43294f6188320d6c2a983b49ebb03d46084f598126105c3894f5581c2039c7f24f51834205ba7a1c6150c99273e4e78790913f48ec318489980ea3d0a44ac899112a0e0444f489987060dec44c4f4d8cd21e627a3c7270edd3d0e03c84969e8309a413691029e77134c1ee4683849e1a0a79cc24f1c491a0e050868327c53cc62c283de9e571aac34080a29017014440545bf8b0a16fa793c09904fa0362791c28104293c7e07880f5210530460368c109e2f019c2a581f89e0f019c01e4eff8a623bf63148602817b15342cb859901793bee13381bf049608da779c32d042d3b960cf8103027d3b6e24183be9daf4cdc0964335834209f419a474f8e9e144a39dc73b0f5e1cfc39b85a10b0e175c325460b89d202cc0ce45518aa23b5c18283071db63b94769830706160c1431286230c42182c2f98b7716de242459a8b7309c60c9c15784cd0a3e119c2758b6d252610cc5bc87a90a521e22772c6251dae0c14185830706123b6c31186210c1617942f78ed316ee2dbc4848b35150e13cc19393c70f5e1d0477286470b2a3bf2772c4e71dca2db276dced316fd3b5e76986211dae1894311860b0bca17bc78b8edb061e0c441868a85120e2d5c59983231de62d6c27993c70f5e1d04783864709ce3b945aa4ef39db60c341888907061e2a1478b86211dae182c2f285ef09c63b8c32384eb1e0d3b6e78b8b4f1de63b6c6354ef386262ac418a89390c46319c3108ed70c1617942f784f31dfe192c3d787411de6191c2ca8efb18e53bfe2d78c709de7139c6328ee58946144a76dcb4f06262ac418a89391e2e188476b85e50bde138c32385951e3d1546311860b021a3b6c77f8ed31e2e15447728315061a24e46338c73023e169c6328ef31e4631aa779cef309e61c8c918864a9e473b6c77f8ed31e2e1544772830d1e3f31cc2d383151272182c7718f1989d649f2772c5511dfe3b4c78b8edb021a1894311860b0bca17bc5ab8b3316c62d3c19185a7061e0c443268a85120e1ea408f872516aa3bcc2198b5b08ae138c323859b0b322d4c1c18b5c8aa33bfc7698f17021a189431185e50bde15445ab8b33169e0c8c1878311150a241c2ca811f0c8e2d542718ee516b5154677f8ed31e2e3b6c08686250c46182c2f285ef062a0c4c186893915623004633811f0b2a0aac63286470866138c6348c6b09da3bcc251872324621cb432f864b0aa211ea78bcc77061a2d9a787cb6706262b22786cb5b1e130c4c55e4f078b2a3bec5b14f038af210a277fcedb1da60c24183830b060a043431286230c1617942f78a87166a24245bf8b6f064e047c5b68ee516e6133427186470a3e16542758efd96f63bee2d3927c9def148c29e4ef38866128c2294ee588663b92777c5231dd71d5c29e4ee78a464dda76dc6211db60c1c1828ed316ed3b9625193c708a61c9c3d54ee3899a3b7e271851e9db7188476bcb5f061a31bc769c2f506a53b3e26f86469d97137c2324ec781fa05ba761c5a10c993b0617a863a87430d9c1dd4397872e009c1d04ebd8bee191a75dc0eb01711006030840106c20e6275bc4ef0a293ace3c992969d5f1c943ab853b0bba1142756c4330e4a1142754c6070c8d3a9e31582e69d4710f42344e9d89d6192a74bc43d08cd3a361c7854c8b1716842c54e898e4a13cc3a6c74d0a253a1e3158139097e126226dc4ef09b53a0e3c9863287b3181c1ec474f8e9a1d3c392879508a617643194e81824611aa73dc52f0a5a00f273cc4b108a604340ce4e71823e119a435c151032d20ce419830710d539b60e682409cd3024c04683f29ccb024c0488e589cc34fa439e87950c65397621380d89cb314942c64e51886a1372726c27d27813926037870926a61944722d3570026082a720c09308321c4a71ec02303e502a627480a901b202540cc4e3986be495a71bd3390ab129fe0d88a7f014138ce03080b69c63018c0fc4085875e022c04243db809201b406f8e2d07b608c433d4e2d830a0282714c60703f1389607083ef009a0c72710c4e30339387602383c5075e022c0414e1980aa02da6fcc19f020605ba6fbc59b082537ce0508a7f036537c602d92509bdf0b140944ded8a960e6a6ecc35f1a93124492b4d478a3a191a29ac5350c05350e2728d3b8c12191a693c4e70c8d34761b583690c051bd6048827125f913fe37a84fe996b09240fa4caba7e6028a626c23125f5309617f8166983716541304c098b264902594c1a90aa92c8e1ab83ac961b069403a8554950306cc0518a7fa7021ac253dc0a10226299634a867e94c34b3c1064365a6861a5499a836501051e36073818500921e3252fc4e508cd1e36127878c945701040404a2382564b3c107401da4ba0072506c5d50c8d22f60758193081a02da45bc2c105ed224e01d839a909b1814323412f88f204ba422c71325f5202e227811482c3058400e47f585824e4a3eec2590c8d1f5e27286468f8f0a1419e47b18a960e723d3c34105ed1e9620686468f47))) (q (ReplayFast.packedGroup 6 0x16042bf852b0a991fae3f592e502a244641e391131191485e13a92cc919303242179119078e0f14972882500ee00b498e88c92596485c98993258a9638c290bcfa1242d4c7603b802d0ae638c4989c7f9260b0894111918ea5970f1c1e2901d019201dc2a98f5b2596471288cd2e5104a446441cc4b5095e22b408f8839062a1f5288cc82500f201dc88c91cca5fb22a432352cb885622a496552e9a2262322972c82501924b9421592e9094212d425784a9115a22ec97dc4e51d2d4bd61ff9092a5d301dc03c90ff2233088c88c52e5a03a0f14882887ca2331fe4889d2790c694416017801f0c12181c1ce8e9e90fb0324215842f1f4201dc97290fd22320394111887d25d2444a43ec07721fa154c13b841d019210ac1f6842f0b9e0354034802d01260d6c3568585220a21f412052e987f62832973c04126411fae80e80c900f21fac8858e99085e10ac1e2910925cb101c50647eb80ea01cc0ad87eb104a133c230807725ca4ab41e292e0a5cb01cc03c8fa11f6a032421785cf0856034c95d850b23d54aee1f6807900ee01a41e28047236e45e413b80e3010219c433986791c824e0437091ef054e0ffc0d780a321951fae25084bf25360f1403b87eb25761ec4970c22323691ec6017801f0f614aee11192ba8fd720943a7c7f90e9e1faa91fd23f002a0ed294dc46f203a032403c8075227e45e421580e32536456c07a8f9324ba19dc95680810082011c865840b23cd4ab603c8077253e46da94dc8a9019210ac03c8f830e4547e62a59282a2a3023402080a30cfe19ec9a193350e260204101812894cb061453250a3a14645440c090aca14706140bd90a2a3a71834325518d858a09d476b514b8cca0ed28a1c45b099d1ce61ad83dc8e47034c015924102dd136621a84510e461ce426c817b05d60faa80ec0d300e614243464ffb9fc63ff47ef817d1ff53f8e7f18fe5030240727f1c18502f63f8a89cc02f003e164c2a4839a94cb028c5328114a0ff006c0038084a037148c29d48b988664a6a428c30710a1212645c8577109138762cc8646908f0aac42348c786ae387244dc2252319209644d8824916b01e4039907f0aa641d244dc0d30a11223e18c82ec908f148c77b861d25791fce2a9821f0fe5209644d884700ee474c412888f0446226c03c8847243a20948a185770fce0eac3f948479136209444788b500f201dc03a88c72272452c1e382f322861f9c42385772559231e41284751136223c46387f109521f9a463c07700f2088c8e7488f80f201d4039907d203611d483b4825916a0bd403a889b00f2125c447830d104922d644d88c71169450e064842e916b01d403c849700ee47e48f99143237a11d431d86210c4a212645a8849040a1fba463c0d31ede142a454c0c9085e164c215489b898a18e406980770a1646f444d80d30a1618e403c8fa123e6154c8fd489b8c72034c26584c50a160324017801f085e15dc2bc889b1152231c1ce838123d54b7e32792db8f0a1eba96ac01f005a165c2cd81faa5a31c9422c52cb880e191a95dc07700e6410c1129188a55b081444d529f80f201cc1119058a507007c01681f89f933f243a64fa181923e823ebc5930fad499601783fb07c949363158d1ca47f09a4724522984d21de2331c6630415489e1ab83c30759477e0de916184ee082a881c027005e00d401d922b08d121ee2b686928eb30d841f2471984da03849ab46f983ae0852356c3df0b7a1bdc38c429985fe093c3568167000a005c14c46ad8d5a1aac36a86810eda001c050468389a605b214cc2670d050a4e0498585038a0a4c3bc820b0eb21b1c14c86f90b790a4e14982370dae4db437c93ff053e16f2149c295052621ec2de50eb861a2d8a870c1991c4203f495c473f8e6e1cfa86ec077042e00cc06c50af887a18ac3014fdd887e0e6a7ecc5df057d3f561c08fd18a4a14ea7e6c37d0a751b9637287150a7a175c2ef8631253e0afa372c6e50f320afc2ed86308e7713bc39d85dd0bb2161c971864a8e7713bc39d84d69f9312bc7e2c3811d5d3f06390875c89af13bc26b47058a4a1d5438285869f7b167c29485869f73166c059825e9f6b47b483083c523e93ec682191b5078a46da3c0d1b1237216148df47458e8a1e0240bc10d057d2016265863a9003200440b88049f5b09448624fa783ca15027d0c5d3085d3e7e15c86029f3713047b74801861220027ccd2310c99178e2f18f958e5611427c7c5910c8d3e1687590e102fa42327bfc21f21b9200618388009ef702547bbc021013200cc0fc82609eeb025404c825f04b6166441148178626205a7b8c6130c613db626f84bb1d2d3da62e0887b8dee4f6a432c3272465216e0f288438a4a14f241ec0d1019e026c19f8088906b16640fc482f87ae135a415c645033115762ae86029047008401981f88f3b1e7431847c18c261f023e2d2830f551f0616486330f3b19b43ce402980521f1418583070f81207e27784d88153010404193f30eb500a641e8031019e3db409f928b0f8a034401480970152210c1838823103e20bc41584b1106a026c04c809707ae477c17e91609087025404b84e3033120f63e28031019e3db409f8095012e06540a18f6f060e20f23e2c031019e04fc7b487c51eda3dc40a188431ede21ea421cf690f8a00c40678f71021a04fc945885b1086) (q (ReplayFast.packedGroup 6 0x7260e487cf07b21e9c3a783c5078e22743f98519242922763d3874f07b2227270ec1c50ef122761e283c7113a273e8058faa913b0f1c1e2800901aa032403b8069005a191c46091c5141a20b40728269085a484c1f6859b081e105412090d3139e47623e3c26f26d51d3e3d383d900f21f1c3e781c9113a460c0718fbb00ee473428c80090e9e00b47f98e9523521d4470e8e309fe701d403c91492306038c03b91cd01aa034c33b86b503720d04380834705820cf49014fe787fe0f92460c0c9081244e421647c78f4e0f243e781c907b2227428c87c7001201e44608fa514192306004900b14191f1e3d383c90f9e07241ec889d0a321d3c03c88c122fa01e403a914501c63e9403b91c3019210b4004870104460b0416291fd0f8e0d040dc86470d66103c9a18a2b21a11f1e03c8077238609a47d280c9085a0fb400480d501a601a401687c72422191c416859b081e482c12090d10832475c4e7c041114d2306064842d0f9e07241ec87a7113a1464004900b0812191a3c3c2510f0e1d6a44ec009019201e490e8fbf0792483c460889c917f273c95947f3805e007c23187d989c20e623d3c3d900ea01cc0ad87cf03920f6445f874f0fb24104064842d0a32436c03c80730f4e1fcc7f990391fde0f0c7f647f3819210b403c807700e600bc00f802d20160e6c81c8fef1fd2174c99285731fee1fcc7f347a7a082032421685cf00f201dc03a807300d200bc00f802d011a40548239011204a0f0c2e9847501be4114826839b264a09b420e857920663b5c12882c10f4e4bca80ad041019210b480a90db201603242169139249d405603c80730ba6405483690690aa641c280ac5d3013a023403c807500e601a41348f5520da41a480a907108ea1074608883900320ed2836c073013a3d5403c802d07860134816906d1be609241288751207541b6069807900e600ac00f817902fa049481081711d954106064842d21b614640398e47141940e600f8ebb206b165432347d98f9e07241ec88bf21d21f647f9c07900e6391c71f83c31c751f6687983ed0a32436c06a807900e601a401687d920ea40c481f906d00a6191c416859b081e41ec1208ff3082a410406f903506391f6687984210a32436c81c924f00e601e481d8077208e0354016859b081e09047f79035043e1f6281cc07700e60f0c822902b207206f4323882d0b2e103c835857b1fda024c20a854f01be440610f9228a1e7436c00f802d25aa38a492750e98f9e07241ec88bf21b61024805924ea1b7034c03c80750bf217bc24d850ca08301dc039826904ce4102837c70f07a140d612782512069402e017801f0c12181c1ce48bf80f201cc83e9077078641bc45f88c1805e007c2038463073122fe039807920ee41f41e1906f0d1a392c064889d941a191c204842c87b31f3c0e4807307b2146c44e48b5809a229e127831c913b054482f4895a5da19d23f8c895113a0df445343d98f9e07243f883d8914b191c416c0c90baa0ff421647f1878a01e428d87f087b31f3c0e4851b07b11fc60a891f287b3147426483d902a247aa3f5c42d0b2e16021ecc009005e007c1ce83d907311f3e3a788251186402c3e784a10fd623041d5860f116218bc3c98725105a0f1425084bf0fe120b63e781c902a21d3c3f588c1201601dc03990430aa63e8483047f188b222923f5c74f0392402c3e787eb019201dc039882d208610bc2b987f1043e4a0c81b482d839205443e747eb819200bc00f87eb08c20e742b9842e8fd70f1403b87f102a24b823e7c7cf0e9e209446180c900ee01cc45284b3105a412c3f5906d070222d445f47eb8e9e209446188a509660dcc3f58634916b10bc7d08573116a2302416c74f104a230c45284b32016436c3d880771059436e1e28077203a4712805c74f104a230c0e4807900ee01cc3e788a50966402c83a901d2399402e412807900e60544267929b20b120b698287f08f9f1d3c0e4811f0f9e0c5441647eba5a21e4a0e4c07300f2072488f80750fd61d3c0e4807300f2401403b901d21fd07260e483c5201621f688280730b8a21f280ec2230fe1402e0e483c5078e402c88280730b8a01dc03a8069224a440486d911721e6448c204901d0e4643a2891c02f003e44662648398a03b03d407183ed07f2102c8919099082a05f48a8500b80e601d43f5c51b02ad07263f581c900ea01cc2618156839311bc0398f411ff9071e0e481c70cbd40263178fff8cbe1e423f5c073201201d40ab851b00e64024069850a8e9f034c039850f0fd61d3c8048ffd0a0e143c2378f4180ea01cc7fc80771ffe01e480280691f42402c7a080e7083a154c41c83b5002a006460848398e0e4d4c92e9357002204aa3a7c8390a1e1fac03c80730e9e41640a890749073143c41280d300f201d425084b5095222ec28484968e9f209441c88250fd61d3c064807700e640748219037085e3e84830855325d215cc941501d82a21d3c3f58073207e032421780772096209400f802d1f4207e445a857325d11d3e3f588250e9e20e4039902702a240c2456c02b003e139427481248f6b17f42f8849a8e9f1fac7d0874f02a201dc039904320c206f420e8553043e039c3da92288e9f1fac412901d0e9e12d425788ac8e9f01dc039904b043e1d3a388c7110f354076064842b09ca40744548d3a9193) (ReplayFast.packedGroup 6 0xf240498fbb099e174c2378fc308323fca3e6c0c9085e10ac1ec807900e61a1c0e480771ea61f3485f889d881a28323e6c07500f201dc89b80f11ea6032421583ed1152038c02180730d0e06144538a650cfe1a04224933506ca1ad47c991cd036611bc267882509da191c27487cc8f670f640e48f410d661ecc44e934301c6010c03c80730d0e01dc03a8e95226e3d4c07883651f6a473274ac0e300f201cc343810d00ea3a5477881571f6b14748034ef180f2007c0168e291e6d1ece1ec81c900861ac49c0810d00f201dc03a807300d2388477887b302ae128426484c3099a1f243e587d50866184431787990f221c3c39683cb08fe0dec1bb80f1114e195c0e390be9e83143c1ec80e303663bc60698179005601e40e4889d118705bc851489d82f605e406980c90056007c05b84e102de01e403986871de2401a1ecc07900e61a1c0e480751c7e405c07883d9113a41d4816812b266a1acc461851d1e82037c80a4f418a3a143c03980791c7e1a1c0d981852029230e039807900ea405c0e483d901e204ac35086e10d3601cc03c902d019210ac21785cf11863d0402480511fde102c8344f4187da4e04039807900ea405c0788077208e01a44538fef081641a41ff8f4120e641441ac88bc9e83032400f80b5049201dc03c8073208e3d0481d821f04d2039c15148a7830a229a7a0c0c9003e095405a48c380e601e471f8687181122f604881c50cad229e06f80a2913b01cc03a84a125451fae34a86a88fb300bc00f84df0fb11eee0c28a8087b30724039807900ea0f64816810d0f761fac0ab47ef8092037c53247eb839201cc03c851b20ee032421684e100ee411c71f868701ce401c3238fef0092229a3ddc1c900e601e41ec8e3f0d0e04343a7851d14190f66237807300f201d480b90591c7e1a1c06483d920ea10ac21786390fae133a3d3c5fd08d50f6623984a9095a209446141c980f201cc0e483d90f761fac3d387ef02a240123f7c07500e605447fc8ffd08f23d023d3c7eb019210bc3dd87a7039201e403b807500e601a400f83431c6a400482c90432026415c20d847906ae3e847da8553076a1c2c44e8feb117a28323f5c7bb07b2072403c80730fd61fbc8168639115e147480187f2913b023413480e10d1d1fbe3f587bb00e6409a3f5c7ef0f761e9c1ec81c900f201cc3f583431c6a416482b841b06ae147444e901d200e3faa80ec069011a037c134868e913b01cc03c905900ea404c23c841b01aa1c2c1da854f0aa6227483047eb8fde1eec3d383d90392400c28e87eb00f201cc834901d1fde013406f8687141a229c323501d80e601e43439006a02b3fbc803d0070c8d229e06a80c900f201cc034802d085a0fb42cd83fd048241cc8288417114d401e064840f207210b23f5c3d90a3a401c26687eaa00f072445783d90f76400c32348af89d6034c03c807500e600bc01585f90bde173492a92b9093e11e43a988aea00701cc0a88e1a913b174c2e5482d80ea01cc2e68e1f0a3a18e43f947ef8f760f6403b80732086147431c807300ee38bc33587f28f770f6403c80770fde1eec8db815121fd1fce3f586468f771fbc00483d900f220b43dd851d0fe63e0c32347f38a3a002403c81511d42191a3ddc7ef07b21eec3f9807902a243ba3f9c7ef00f245e23ddc0c9085e173c21587f3008e1fbc1ec81c900f201a4071889d255a3e8404091f5257619c420f82770f761c4a44ec0e3019210ac03c806902a222747d09121083e088c04086711eb21c4c88d808d25e93fde1628700939f189c24f482d87b220b431c87ea905b1fcc02387ef03920354064807900d200b42ea882d085a47bc8bc83ed0b36103c20b80e30482432c8ea88a784de229a3f5c0c90baa1faa43ec25101491fce3f787a707b201e48f3815122211dc613487708fdf0f140e4841b0f4e0f6403c807700e601a43f9847910fa46d43f78fa11f6a154c0728223247e3fca3f7c0770fde46d243ec1c907b21e9c1e287f300ee054487e887d0fdf130c3f7489989f61bf435147f380ea44f40a890d88f4f0f6400f802f0f4e0e6c2a48073073211842e2845f0fe51e9e3d383d902a201cc2e28898915b06f4104489d80ee01e413490fe83fb07f431a4899880e22623d3c7a700e60d0c44cc8c10fe7402c32347a787b200bc00f845f080e0e621ecc3d9005e00ac00f87a709c2138c26f8399113204943f946338c2218ca44cc02b003e049403c8073113240141e4911091330f1c1e190028f4f01d403987a702ad1fce03c8073200e44741e291148f4f0f6406488ad08550f661ec81c9113a1fcc00484eb1132032403c842f0f4e273c7dd8a0c939f13ac44c87a7019210bc00483c5139e28327f9c0e5044609a43898c110ce2001404048b18ce202023d3c3c70f4e0f1c03c807700ea11cc254901d226d1e9e03c807711621e9c2889170913b0f6403c81c909d6226403b8075113a47c48a091bb0fdf11e411187ee913b01e40e484eb113201dc03a83c7227e46dc94f84730fdd0f6603a807302b60724275889900ee01cc44e8ff307b211c445887a70a2240921ecc07900ea01cc1ec4ff380e6391c34592fc913b1fcc0e4484980f201cc34386468fe713ac28f47cf9e9a4aca3d3c0c9085e22c42e784b511760bcc424474f80ea01cc0ab43d9a02e40b423985111161)))) (q (q (ReplayFast.packedGroup 6 0x333a1d2c60d0749195e2b283ba84af152c03381f704ae351c32384070851177e06e87a089b3088c44d449f893e136447381e711f513660f181e5122d127e46788e103d223421bbc4e3206907262d3864d0f561bac3a382c70bbe1562064cfff0c6101a62a99160803f1d3c03a8073003e0ddc26c8069201e032421583c50f7a01d4203912880d3136400f83770392127c02183c50cae19843e587bb07da195c03a80730b9a01dc03486450e46101c1fd9135213a449c8a3808d0ee11f2e330840d0f7b0f1432b87bb80ea01cc2e692fc8cc30324215449f89b2032421581c9003e01d403986611fc2012404680772022387c26c85cd06ee01a41f688a9093e0fec3919019201a1dc620a8770893f01cc03a8e1f093d1e1e274819c8cc3007c26c807300ea387c2e680c90f0d194e0c2865289b3007c1bb81c909b20f1432b80430a3a143c03a80730b9a03243238fb5118244a484e80e30baa4e1c3dd465780ea402c76244d9803e20b43de449f8b9a191a226c4e508d50e9e2f585e5093d0e9694e864a838701243dd41c1837a440200fc74f03921ef41bb81c1089a195c0e18373003e0fb402484a101e201dc03983a5204a412406f84d8874b02740398069074a40bc7aa8269082a01a41d28049013a0234078807300564cbc1d382c5270240a405181791ea23f8a1d2c049011a03c406f83a5114d070e33080f101a601dc03981c31fe23f947f48093082a09a43dc846f08f23fd43e4c51b0a0d0e9633f9381266a0e9c09580c3074a04a2226c65708991ede24f84ce8caf00bc92a444d86ee1d3c0e087b7039203c406a807700e601a4016844d205e4124835835700a2039c13483a72702195c45e81bd20a640f4120824904aa38b47f847b981ce3042348c1f30a9911361bb835b082a1ef4330874f03821edc0e480c900e61ee43f8842b115210bc1f684130ffa190c27484e500a21c8c7f187c9089a0e043e886910fa6131441284790f951f4e0e0874f09420724078807700e601a426787d508de15cc31a812b0fa61e4434d860f2702195c45381c71fd11a460398fe300ee01a48128f5504d218e434847f18cc2147426484cd0fe21fca3fec07700e601a4822902b02523fb23f8c0730c82181c71d84130fe11ee620a80f100ee01cc3dc87fd0a363ed47258e271c5e11e4073826918211ff6064842b115210bc20688a51176039c3fe48bb80ee01cc50682691c5d22960398e270e451ff6064842b11521054608846f08f2209426786090e451ee63dc807700e6146c7da8e4b1c4e38bc711847901ce09a47ae47b9819201dc039842b1152103432386090c0a389c7178e23099e039c134846f1eb9198606a80d30cc202223dbc073005e024c3db92550d111ede3fe809300e61edc20683ff081e390c32347b7819201cc21587b709923ed43dc837b1c751ff6049808d00e6385c2db8ff124ca22921d3c69b074e4ffa3fcc2c106691a460788c110e2611bc3488f40874f0e9c09547d9830a1ec606f8a7e89a3497c1da41c18e9e0ddc0e483c50382134403b8009038645bc78880f101920fa433882310f6645fc28d87878856227421744d183820ddc1e281c900861d3c03b84d122de429c8fc801f01ba458c1f682250f0d007e064802f003e230a268c37703921d3c3de80f10c720fa4111867104621fe43d98def117e1ff20e0c377078a0724021874f019201a407181c10a3a10ac203840d1c8a3e820e0c377039201a472281c08387402c3ec41c181c60ddc1e281c9008600243a780f100ee299428d84c9098613340e081c30f663d7c3ec91c68387143c0718009019201dc00f93350d6606cc0bc80b7016a1084207840b1e9e1f7446441c18e9e146c28781c901e20ddc03b81c1217a471c0c28c4d0f6507063a7851b0a1e12840e480f106ee01dc034802f003e0e641f683f91ffa1ec43dd90c1218642c420a835b08f21ecc45d869b0d4618d433e86570e161e4c1ee81c303821d94268860f0f11299607180431ff2400c7d044d9914e299420a835b0cfe19ec34a9335013e1bec3d984d907b9400e064900b085e00245064ffd811a024c8604fa1819210ac1f6807700d242f47d0808d114e472433d841d04da1c4a7fcc0c9085e10ac004807708163d3c5064f419e820452722c0e301e20fa411182690ce24d0c11893151f260eac1d38e449e8311242674ef181420c3c0d8474f839204343a74e95830a05ec852420787fe02da094c049011a03c445380df0cfe19ec99a865b0e26081c09447d991820324205842b0fb2191a461d119085521261a18d468f6711e4095465384a202821ecc64709c610aa1bbc1c900f21ecc1ec80d300560ddc0bc88c303920f643d9807906ee05e403b917107d219e4370826904460394064801f016a092418882a086ef01e403a912b01e201dc8b883e90ce219cc119938101ca010c0348115089221248be837b06ee028c45e90ad22e650048b4865301261edc1ff9180909301e4017801f07320fb420580a321591f3618f88be8f7b0724086807500e605523d9c3d90392038c02180d3019201e401587b3085622a41f687cd1d2a3bc442484e902de428c11187bc9de3043403c80750c0e190c8058ec91f4a39dc0ce80f1030a29941c087d09d2b032421788a9085601e403a806908160ffc20688490c1218147648fa51f6e) (q (ReplayFast.packedGroup 6 0x6ca7c7c6071f1d4dd62d091d2a6e70f5c39d537189da448c912536ba5864a5a9b4c5a10ba14d9e08f819ca6cb10f425e8464a6c7169c2e8535f89ee192a9aec313061a2b4a26ec15f09b9440621e910098bb18343098c5ca6b7017405a51c7861a471a9acc5931099374e2778dd2a6ab0c8c9e3534d83d2079c4e85101897a4402976d2ed16f914ce31485330c054d2e0f481e713b54d2627b84ef1bb9293e2738a4ea67f17f42f9933ea68b079c4ea534186262b5a99fc2130ae14cee27b8ddaa67307944fd5337a47618ba999c6270c05299e0f18a668edf1dbc3a3855886df16441b753318c1a28c48eb532da4f24a5a995c89f1fa14b8e8eb92e3260949969328a989f2b0e047ea89099f2a1d72476c8ed121147160f481e7138924268e2890891db0c3418a88ec825301bc0945329862a23f2993c31511fd4c965bb830f152d4c76257838108a12b761868adca6270c3c58c46a980ce0e720b3c1670d521a5408953058b5e185432550098556402297ec3831d5d4bd60f2923ca3f347e4394845095bb0c4c56e52ed861e2a72974cb71061e2a42972d2e5061a0c4c56f52e5953e0c3c5bf52e188420f9a96ac6230c054b465468317121d451e8a3875ca597079c4ee52bb862e2412956c4f30c954aa637f8790a547148c307923ca53f0aac30e865ea53b12c45ed529b8e824a162798512a5070c4c56a5265861e2de291fc62b027212627c4cf89153d23b618988ec9213239c1878908a3f31c547e851f18c1e18c28ecc8f3121d0dbe01d802706dd475e29485af0b0d471618891c491e70c4c4794acd86262b328e3c31315b1471618b8a8687eb1c841fa436f86de0d84348517f873215328b0c05f016d454e1868914a2a30c545b9514981d602da8a3c72b08b13ace7578eb2a28b24341888b6aa283079c46a513f870649c289ec435019144e63138570a26f3d54895c315280544a6185890a9ba713cc6e94fa1a2523e82740c4e507223a02894c30d060e3182893c307190d44961838c72a2471ba43a65121860a2d7a88fcb5b060a2dca88ec307194131d61838c74a2370c1c63b5119861a445e1838c68a22b2d641828b70a2230aac15f510f861a343a73cc4b11cf218d2882c61906461932874c4a121d139e627487930e4a39e2064c5290c1e0322880c6230929163e29486150b1d43fe395875c8f2b1e543d550f389861252874c139092d35c625884b31ae135ce25884b31ae543861b9854c93230c544c850db8f2618c22c5c58b0c1a28c2860c7930c6941068609040a1b34b64869c77f0ba1430e31c9026a03318542d3864a9b930c544d94dc19b8237227facff5203137062d38dc0a1830c5418689689afb16842d78d7c9b8716842d78dc2a1630c544ca50af8b4216bc5f74d4f895612d46a7507b96e22db45b98b7d16fe135e21a84d70c1a41ea80bd017094a2ef2856c4450c05429e18a895ea14b13bc45f509d85ee055283fc02703f141ee9428630a0eb4aa422c40d5860e3372016c02d01aa091a838c06304c541b68368307061a3192836cb55060a2db2835c51724ee18d23a4c30516cd163e3a4858ea0a7167c6e3458f8a5216bc2c74d81870249ca407c80f1fc11f4e3e98d80a09b035401e50498b422c0a822c91d06222dea820c92106222dfa81ec393207307c42a65033a20e443c324910c8f2b1e5495947498e921dba76bc06d1dad206e00f881a931f0c544c7502f895e12c46bc4fe99ff23fa2815c30b121140a65ba8311122d407680e8315061a255a80ec90f06222db280cc91b06222de280bc4af09462e1280acb6306162472808c0fd0249359e25784b10946359a807ccc10b5e3322806d00b062a0c1c4a2500b96b6401e1858914a0073ffc49fc307062a24fa7ffc90f06162d52407c315101d3fe61868315060e24e27fac30d062a258a7f8c60d0c262d327f6cb5d0616245a7f4cfb51fcb0c4418289069fc712bc2588b929fc32d84185891a9f6b24241858b4e9f432da41828b509eab242c1858b508d5b10643564f4189c6438214cc26b053137b60338dec9be7037c6f9465381ce194a0e1c0df03851c6604687189d2b038c0d9478d84ce1e3223fc61108fd155604a855490fb012c43e48bd80de22f239dc5a10e7538b630490ae914b0124716476d84e21db23b5c0e70ed51d9e13987668ecb01c43b2476180821d820eac1d5114939160d185089c33068c0b748a78092229a70bc2f5100922be19192928eb703743ad47f582ea00e4977925503420222017c02d01aa091c01580d325724c9c03a80730b9a16d407a80790d0e00bc92a8689082a01dc3358269115e1a34286846f01124c7c3fa833e8f97068c3e54def85ea3daa6bdc5290b19333e2a9866294ff09fc06c4a65890638e2527c11f08d5213e1868307109d28c63b787950c6123860e582149187079c29e48c1906615d441848bb83ca089c77b87570d9122a601b802303f1229616682189137072c10c482d8c020ba205dc0eb01750c9612583248cc741fc3314825835214223fec063024911fe253843308fd1fce74a8a4f22a51fc626f84668fab1f4c6bf859f1b091f4e2d385a11af51f461c183811461177e02085de8f97042495c455580e603a42aa47bda59e04b23ddc1bd04ea08223d0c0e91c311dc60e681f68e9f068c76347238a6600f2330cbe9060e) (ReplayFast.packedGroup 6 0x2c2e1bd83f686e3417411191ba839f073c2c88607005a0dc4569805f16153a9e065850c961715342fb93fa96132c2c2d78b0885db052c1764d3f89c64fec1a1868b288a0bda569c4211d751a4609c8d151d4e14561408216839f2b4c69f869106e215cc2c88607039d135e28a84d720f5073e27483bb07fe3fcc19b8825039e43a46a741cf80be07cc0e78037256e0cdc3238343288a1a2a7f9c08914192b4e69f805f06e23aea568cad115a534fe2c8802d0a9a31a42fb8ea898d313a43b3c0eb08551a461b8802d0b221a4228ad4211a8a4b8c69f4371805a15cc95b85910c0e092405983710a2a138c9fd85f70a9a0f9412a8ff30d12022433a8697066e003c13383bb0b0a0b043358687038a1d9c9b782368773029c2154371805a15cc95b85910c0e14b42a6825518d214549fd86750686099c04885f909c600e495b82f70caa511428f85d311ea1a5c1b88689011210641df83b90b0a4bac23785cd0bce03d43dc54458bde21ac0a592eb25720bb406b869298d3164430385fb27f614525e7d39109de16bc5e74b7396e60c1c6328c6118d631a463893a318c5309e6138c2b096230caa21c629254e180aa20c31f1805403e66384f3195d28160788c1093ff281450d831b145d27f680789fd13fd50d6a1a903704464622a1fcb6d060e319289ec4b518f52cc65d6830719350cee06680cb06752c4631590ac95f72b245988b2b15f62c445928aaf055e44f2570cae309622b823e6c7cd07494a9e15a92a6805b00b43cbc0610f2d2b665728b15095e2be23e6cad90f9a50f656085af15854f361838abc95b34f3456c4ff39fe6191aa1dcb1509de2c3a016c54b00594a9e15b803ca01f0c8c1938a068fcf007c3f34ff3a5620222149c2770525116e0378ff2805b02cc3ac802c87b313cc6eb402d8b22097401680a700c24adc04a83d909ce047c22d84670992145605380b308550d1695983a5117e1e6c18f874119860d1428a445b823e48ac22d823d254e03621ecc0610166029c2c88607073200ec123827d01120f62610cc210b5e307a661d00f19850d161a288bea86f33742d78cd6a86b089410f9042a85b139c915803d0236119aa06d40d060a0c344f05427860e286aa06d40d13c55096645830717254e5ea139425272d4a9e953815ca85733dca14c30d1ae94a9e17b813502ad34ce88e8bb69a2b18ac95342e58c020b92603c31f0646301a22ac455188933de6b38cf71a2a12bc6994d679ace12cc2588ceea84f36246e884af1c1d509625984b11aed31d62598c7c96fb2df4186830516c92df663a8b7ca847328465d8c95198e4ea464554219a5613bc6994ca58866329288dd11b16fd507e37587aaa83b03fc080860298931834624541b89ce0672a0cc4e91bed505e95c819498ef0c1c6634b7396e62da45b88b6b16da13bc9d444d7860e31ac6348c6509ae31daa09c0d9014e3d026eec63125663772a07c30719c128661838a18a81b0c1c503540b966a0c9c5a747958f2a474aa04c30d1a15501e1918b02a7f7138c3234da5978a12b45c84d639b4a12cc2538d629b4b35542568da4a7ef33a42568d0a87fb0ff432353f58a4a3f322c6c22907a616329f8c0cd01960cf223ec61708f94fbe1eb8d8ea78b184c9955383a7064f129ecc38327b11c8e0868722a1a71d5c869526da4da4692624c6170c3231229f4c4cd1d814f661c08d4a9f4f0df47d3488f88460362391c09d033914c6298872288fb1cb4918843b09ee11f43278127111d4f561c4846aa5eb149497a4a31895628c291dc6fb0cf5402630990089f3318bc91d88428efb3e643be535da6ba2dca9e9c0af0f0d4ce67d389f49f9312bc7e452cba5960c4c99c52cba5962a7a9c1c30d27054f169e28b7aa7a30c345f553cf823e132c23353cd8b5e2b5a9e5c5250b112fce2cf8bf2a79312bc1c093e4a78b0c4c56d53c38a5218742cf93c1840a15629dfc143032d1cfe728873f0b0d4a261eb83f0a5074a249418b74a4cb0e045c051c7a38e4992566cacd16d94a26187928895972b2c1898b6aa77734740bb4fbda1fe1502730c509093128c63088e608c1f183c5188fbca7730dcc46453b58886180a9d5c2330e053a262578e8924e51d36257874ca7530dec25793a7a51e4f9280cc4f320313d362d0910485670dec93942b1a6c63d34952416185660ac40b08112a7430aac164474d886a0dec9d093e507ae1c949c8874ca74710d41eb84af27430dec38d539d80921ec238dc45107e21c6c394539b886a48d2976c02500760e6277ec6070a563bf240fc435103d2b462778ad095bb2b7497653998c3219329cbcdb7096a356a0e4c6190391115662984af186507f60fe84549fc70aac30982c69acf359c6864ddd8c1e2fca6d0cde9086a36d26bacd7517262f842578bb69aeb35d47f184b5170535d65c484b31759359e25a8ce89aa330f42598c2a9a9f35446b38d4f272d35466a88ddd1ae935466d08db5095a35426eec4a70966357a6bacd75094a37729cbcda9095235629cac60d0c26183c62d46918076009c2968690a5d30f5c974539197f213bc5e8538b89562e12891d3e909da448a9c4c30f15054e1e547830f16dd4e169c28bd709da2f229c2c4f309de2eea9c1ca9b061e2dea9bfc19d01d2055a0eec52f03b94df61a3916aa6f34954209537781d610ba19cc1150672))) (q (ReplayFast.packedGroup 6 0x204003820a9c2b023c7ae4e0b8eae1502702c4e3101d37a6266863a9b6301941cc47f189921fc26b8c4c90a3d35566b88d55096a36c26ebc4ef2525374605382628b93035c2e44da1812a026c2094d9f827a36261dd849a9a7f04f41744b11a54e2c42098c13105d103a607480b8984f37946c484a51ba10a66070829881a303448264adda61a19ca3e6c43508ad11566138454836b110495c411787ca0222016c02d036a045c3e681ef09d2164412f824701ae1d4208bc6070b2200b40da8d3f022e098c12f81cd15b934fe0168591036a098c12f81cd09c62b721ecd34907b237a264bc307170d045e9fd8e210332045c9758bcf87ce022258ac52f179d2c1e182832316652b7612f8acd869e091a0dbc1b71ae91f362c88262874b18ac9da41b7860e2baa0dac1b715ba1f340da84a1074a00b42c88607159a4fec01785f91d952b360da81b7160e2b32584c30515092b367d084b315992b969fb84a7096633aa568c9e5096a27ba55ed25102ad1f360db81b5074a00b49b3942a836b15cc0da84210f9917162e285b68f9b0f9c3038591036a06dc9fd87cd0bf602245778d3f06764c1a3e6c5910c0e4fec2fb854d162a4fea0dac1b5157910061838c9686df0e3421f846a836b15cc0da83a5005a1644200838f08260dbc9bc4401836e2b740db8401061e471c18993251b3e4cc2200c40115a21f32200c7cd08020c7c5818b0909de2b926cfd1c715960c4c9744cbd8c92465263bc62721592f3e2c88c7696e73eb48c84b15a582225236dc09b0db506d60da8abd836e4b9226bc323063e2a82200c401157906d658383a5005a06dc0da85730b22181c26b83d30826152c9608a0d112b022444a8666836b06dc0da4a07860e319a4e2ca0706122712583c30d060a0c3c5424ad386362d323a8d3dd033119661b783e4874b139c27183a5036e50aa1d2c4e3036e13a427381b58ae606d21a2c30d271106d69728b73036a2b741a28649074908b618c9232836f00b40db84e3033206745968350836f00b42c88607036e139c323874d0b22139c11645c5a56a19641278674845b181c32385f7005e17142a641b7805a1644303822d036e191c2e2874da6160d422e6c1cd048917160cc819d1d7a1d421d2c3a50b8906de01681b70b22097c1a8827d06a613a4177858f867e0ab6065842a836f06dc9cb8d750ae60ab21a7c0cd085506de27485730b1e0d3c18c81b68b1f13a417785cd15a6163a2e6c4e90e9a1732577c0371c7922f66eb93ef1bc508b601685910c0e08b432385f70a9a00be0178199033a025c75e80fd165a019404486db86c200f22e6c6db0b8b22f478643a5874a13bc2e285cd06122a42575caeb190212cc64d4aeb896244f245ed2970f261c941848af515d62b8c3c18b0687730f9429683610a9908b62748591005a098c2b9822d069e0c640db93971aea0ab666185c5077106de45e81b5836e0ab47058cc7162a06d45f042ad95ca2c0a0dbc1b7252e2c0c3c89231254213bc5e78313161108b60168aef272e35d42c8826309d215cc65e8cc2836b36846ca8e051bd208b415681b499870c4c9e64cbd9aea17140db4aef805a2bbc2c8826309d222f62c786350f261c9445e8cbb86124e322c7cdd10b1e383a577c2ef15dd31de012803b22fd1d36274874c95df1644016826309d215cc3a686db093a2bba3a6c74d036f06dc634cbd5060e32ea3a6c74d15dd2c3e078812a9023038c0d8458f9c2a36246cf93a31bf506d61eb858e805b00b495b85910c0e06d427386470bee204474683e70112199c273889515f63af494648118c0e16440da84e70c8e4a342fc84e7031a152c23541b7902213bc1849422836b00b40da81b709c631a257dc25d0da20d42577d233117e2b942e28bce95cb330c183830915252b4e9ca862f0f261c9445e830915f520465778b0f15f250ec572474d8b8a17341938309150517365aa8b5916a21d345a945c5860e0c4c200d43d157613bc3ca43b986262b620dbc5910ae60d0495b80950b9e05e430386470bee00bc1a186670a9a10040448655263e0ee40cb85b50286173407a85c50a1e06dc35886b7261a1b840b48753112a0924053825d054a2ca45208810912b4ad444a45c58bde17e40a8868b1a9e0f56925849a8773100404492eb1d7a49bc0598245112906d601692b70b2205e4303940107724fec1a186750ae61954287805f06820bbc0da889b0d6219ac2e98ad311ea4db413781c50d2e092434482378b0a08da1dcc54b280200b495b85910c0e15cc1dc8193031a191c1a186750bde17e42da817905de05449df889b0d1617343358d4f07aa398424c81a90b610ee601692b70b8a13a41dc81ce917b328c65e8c8d0f06325a36dcc7717c11716a00805f068216442e786070c8e1a141a186750b8a014482e81f3049202cc1f380890d12099c98d83590cd6065c98f92eb054a03bc45e86daa0bb065c75ec03b006e4bac1b6d25501110bb61b683e4839f017c75d402d839e139c01685910c0e3af417685fb0c8d3fce88d830d0e913af627385910c0e3af42a642ed839e139c016809500be0bb40f78ff3031a11ac220922b01a64ae2176c05f039e00b40f9803703963fcc27392b7031a4ae4235846d0342067c2f982ed02a93fce36681ce9aa317e432342ed85da0bda613cd51096a309a572d3a915c9) (q (ReplayFast.packedGroup 6 0x147c248948e8897112c22786070c0a313c62990db18a91156250810d009e055c0ae84550fda2edc304830718092ede304813928111fb63048ba902722cea22ac4a108aa179430286090bd61fb45d48bb7092a184c27586310f2248c45dc92a1064e2d523f6c7ed0c0a182488e47ed85561284086804f02ae049c30986310f224a4416483190c0a0574160913888ab397c250810d009e055c093815d0c0a182472d8ee102720bdc22a8db5175a30f430982ab0f3a127416444558c0e181430484551c4e3c7403585810afa174c2b68f211e0a107c13b80e507d2088c33887ed0e25115630286090a2211546ba82ab06a24e5c3e2c3190f893b8630286091a9d396e250810d009e055c0ae86430c0e18240d384911cb6524c772813f277e22a44c48f0102f63b82a49c6091752502617794089cbf397c3048ba9060e3262a47c1a700ea181c2f485e50c0a16042be8e5d0ba615c416a828122730d4417b4e5f8942043402781570c86147c0d3807502ba181c2f486050272124417b80290b0215f42e9835122720a0472e42a581c6020a027c04f089e397c227810d0c86181c32092b700b206749608f33054a39caa45c185093d397e9608f10809f128430385e50c0a17aca498e5b009e3c2c0a3849b256e15f42b68f051cbe077c304864104c6094410f89ca9cb7181c3048a491b46079c5d4404fa91e524c0ef810d0c86181c32092b7033a013c0a382a51cdd013e0868643256e067430386050afa16043048d4f03be12842f286410bd6126c24c856d009e395c152c18504c6127a027c5cf256e522c02780730c0a18240788b0f0d361a8411986e1022a396c0d681af030a068c67b8e6706a203b41348f270549524ea49869d1e5a051c75a80f1161e1a6c11992b71cc601240c2811480b3181c02c81f9039a07d432092b704bd52469808732a91f143ca47949129271a74780549181da4c1c95b92511e5a398c01f814701be061419c8eb4a91f128432180ed0a3e077c08686430c0e190495b9251033a098c011849f1c32396aa46c1e51519522e30386091b5e29340f38baca913019c0fc948780760e7286dc60d08ae436a045c08b25c552161ff80eb08594af695e853aa90709a41055481a702229a055c0ab04c551fe5a8890b02c62e1aa3ec40b1c6551ee291929ea8f30c3468c502f8c86140c28f4dff8c0a18246ba860715b207a46de902f1bfd51de32186070c1219040108035012a031c1ce9379085551d602d878ea8e7181c304878ea8e318246858b6f021e25629e0c61d2781167e2cf85d09a4f1824693546f89061a92a36ceaf1d05224e0128892a8d71664131546989ca0e3c2324b11962200f2759c37b1d65519e1e5913d27c9206e102881aa8cb18f412e8894a8c701ac0728267049950eea1082252875518621e862b0272126a8e9c4ef23a5517e30884ed24f55176264846c867303c419c40e980aa03a2a2dcabf150a079c4e1545986da0d84044545782863a5a743c43d1d0d50e67ea84b3266d4a067b684df097645360328464a13f49c42199280905f10ec4174d419a82453484f46dd8d7e4e7c35c86dd28715156273846aa8a7169c30a927ca29f190c0cb4d41830a427a172c5f305c9307e6a08c6f064e307a667c41d199d42ae13f82469dbb13942364e5ba1563b740c28e5aa15706040bd8e5ea14342840c0817b215542868508185229d42a68549092a1e3495c0139250a1cf124409f803924ad439684b90e702fa43c285cd0e302fa43b2854d0ef02fa439284fd0a902f6427a152c2a5054e092c10f90b8a29b06048a649db94e227e40f489da97d3078c0f28be8a8a351445a181e3154d51460f381e5150550860229420a89f088c71e43a980e20ea4389544d806a0e6aa25c0410141512607a812aa807500c485544783a238c269dc4df1a7551160ec8240a87b074c0d5543ba8220a82a15c62d0b01508e2b08602a8430894040541f8fea16d2a0cc475096d4fde0208082a7df032c21653dd9eda137c264815d0a3e055c23382ef034e4f3e083813ea797008c9e553cd860e2b1227ed08709fa422a9e5c03907354ed60d38508a75324bc46f820513554e8e0e9827b04294e3600a801b0ef14e2620f85128e8701b403782ca8c97165412e401d85961d0c036801c8b5716ac27a864a83f7019c0fd474382560b2a27dc4fb02d24c343a148658b4e21923a2c37d0ba21d1429d536386660d2a3d6c71f0f594366222849aa0f74acc3cc866926c51cde29287150e6e41ec29e422d8b4208b41a84587a1b2161a756c4a71d594a4e269915488af1d5c3928541057a115a3e2c6190f8a4a4a9b7c04301e605ec071816915ba020a9b3c473161d4cbe20d9226942703b40398a12a5d3026413d80d8a5c710541ad83aca51b03cc0b452798a223a5293ac1031c314796076851b0855471e07583ff231b02dc8bfc02707c944f6392870c8c6718cc27992789ce347942a991e290a3139c738481b855e0b1a00fc81b003e214288dd105283e49d2874c479237942b6821855320b141ee9e581df04520972756d2971d5a1e4a82ec5990f4e1532329c0490ca541360599418a07b139c9e74fe58b3640f2746c5971d1915560d485549f5b0c347f2487d81c221f2452c0df114937a631282f31bd13d76037918c9e1b01b4997483980da20e271ec6c30cee) (ReplayFast.packedGroup 6 0xcb472a8e5302b20b3416b84d11a3a52ba268c159212e420419682c1212611d49a6869b0d421a8c98681730e16134484c841b244d1346849832d05a20b048428ef303463c7c61281d32982134484d4c258346420c847908b05fe50cc6128a0b035e140c507432d81ae0854065832c9de73bcc8408f85297d3bcea5d8ef3297d52ee06b8215004a032c92894be9de73bcc2b3856d2136424c268c41d05824214268908f01ce52ea779c0cb01ae3bcaa61c41d213552fea5f9084a983035c0d5546f883a107c20c9093213251bc84a4f6585824e8c84582730122035c10a81cb210e009410d80cb24a23f7c991841d1ec952fe7ef88c7290d52f62b385c6a97709e420e94b908f242640d190831e3e023c78654b990723b5c0488015802a422c1da854f1481231e7ef80e301ae072c43d86932126153c2b3909b083a231c78b9090a96f4e8c048908aa95b0b0410a47798ef222c6389800711613d962b6909294c352547ef4a238ace11bc01d8177212611e423a9099212e06a43e44a13834a04fa268c28101da52b4960925114264244012909906ae085c23c854f09a204b22e1ca61025917062a7827b21160244141909b00da09940668f6501861c4c37b93530d5e288c2e085c30b9e161484a856d21260ed41ab948f0859288e06b86492132142c28792632109083e03682c514464d5c9c9939f002e083a511c0110026288a914c091038a0704914908704464c1c7ef543ba136491e20e84192126477e93490948527106414947a384b6092c11289c68e130d1c38986af27b605cc16082d5286642048418f0d10221b0e07794a88d7f099c12587a3287507ae237827701da1c2484981eb23be153c35cd441248d07ae03986bf0d864db435c925d025a04ac16280051e3e423c98381a11e4e421c0f5908aa3bf477ca5ad307210d1c2623780ed04ee154c20e87091ec2158c1da909521220d541fc805b07323db421547098e0e1c2492e8651025652ce00b820aa96303b4983821f210d52be2b683baa95b00840639250a9570f1c28d9096a95305e40b74a2d84d61c4a061c09104e24d5a03ac07501860b860a5908c80eb052409c8e551ca601d484782db05c24c64849841d29260a1484d40c382ba0b4c8478075a10a04e484b807501da3f7c0ae834705aa0bbc1799089044628b451084ad143901d609c813500ea0b0484b8e551ca63e147ef815d05aa0b6416790890186424c98ccd1d24ad030e06080c3078e105420e90952136026c06c827f2116071411182092632021a783d08d05aa42221b1c3631e0d529e03b8e551ca650840409087007e072c023803d06c64242a1ec26504ce09a4136908b211250f484d54938836524c84c5227a44e4b0484854a5843e158c2a987090ca2477aa51c2d5211952864709086a93f4eec849549d85a2423270ec0911c391dde1068777262a000c458549b843e088c843869d1fbd52662a9841d26a64e7c1d7801b00d1525e84b949582a64232a49c415212a026c509548f87f24242966d2cd2101521e1129086a8f34234a38c14702963f7c1e39096a883009c9244f85828e42322b1c55306ae10741da41eb837e092c0f5455d8ac615726a0c0a70339316e23388511d8d307e9f18309061e2d3a607cd411f092b7e60f8cd90636316a558cc1f06460c7c60744d789ae2a8c558832715bd135e26b8aaf06362b2260ecc1d064e31aaa04c30715694fce3158498a7c70c3418983071561464e133826b23254efe30383bca69b11d40965337804e0eea0f5d3e3060e07aa978c41f0e2502a606e80a8a29f0174092513980ca049288ec06128e516fe13985bea1cf304441c90e580320eb286dc31f0646302a854c32725bd428e19194409a4732c4625831b1a4540e64f191c514493f0617982e29ef71334262850483f70e7401d81fa9e3b0094a434f058b2a3dea770c0950132097a23dc4f308f5114e21984a708a53aa62cb8ea88fe71fcc8724ea989ca0e3c6d04c1b812a026460d4e5f9eea07ca72dc59b2481377e85190a89b6b44b416291889a4305f40d94c5388c20e7215cc03b00720ae23d3c4e5071e1e9c7464c4fa66e3f423a6c0b30b361d349204c3d823e182a60ac5991d5130162cc839520712c4e29781ef1d19299e2b6857c935f0e0c7e84455a7e61d6a225c6070c0a1602027c9ef17b2079454940298896115408684a1009e055c014860502722f1c3f6c4b3170900a6250810d009e055c0ae864300521fb428f81a721ce190ca47851e8fdb181422586091ae91e761118f0488971284086804f02ae0574602844b0f3a453a3e2d34d14ce2c4a3cec10325d61fb2225cc050896013c22a8605021e1e742588307129d1e7608784a1021a055c0ae879d055618140938643135e147c3f684eb0f8a26f23cec4a1021a055c155815d024e184c3ce82c906321fb2602c10d0942013c0ae815702720bbc602830d28e1301608684a1009e05741778157027211543028c0509620c346904c05821a1284027815d05de055c09c8455089e0af46024a59a5e22962602c643033a0274303860528f230142108580980b181c3028c051bbe12cc6b04c05976e0c3467e4bb787ee3f042a0444b88aa043c250810d009e055c0ae864308963b949df892a8fdb181489c444b8c0a112c25883071829112e08684a102ba055c01486430896)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa040819081046a424c23c81ab01de337c9c980c381224fe48454015a11e08d484980ef020642042e0812f0d461c2c99a84d1211211e403681ab03a64e4c06180148b83134484481d30582040c8408235212611e427580692106042401b8219042a273c2e04651806e024478f44d18206420411a909308f206ac07781d30ca2426c608803709a119460e98103210208d484984790356171e2a9949b0475134604890ab211508ee724938d0769042e0a98fde80d3040c840810b211208ec162908f058201a4069833e847701a40859089046a424c08190810476423c26894930ad73f7c380908489a3074c268455da1321f2484b423b80d2042c8448103210200ac01880d301b203b47ef8ff7210901a60e980692136042c8448103210208d48498039050a423c16284d1043b10547794069821642240819081011e08d484981ab0aa6107403481d30db208747ef82c50aba423a034ccdf046a424c20e810b2112040c840808f00da06ac9ed865129361b6403488b11fbd087611a856b2125042e0e9815f0476042c01b816d09a1042e11a9093020600ac018803701a6107420d909b21320a0c10e80d9056e042c2228ea6847700dc11d8281293a085211dc1d30a9e423c2b3823b046a424c84d856b883a13460819081011e0b7607781ab1e1908ee11a9093213610740819081011e01b40d580ef0072034c16081d327464ffc347908b261a1c2c17f9255212a0d6c34183b5269e426211ac4d12112040c84082dd1fbe08d42a781ab01de00e40e982231c7a497411d455d84fa422c0e982231c3913462b6823485bb040c01c82dd24ae49842229495093108ee095846f24ad08d601c83ba82db0b0410c4103835603bc01c81032106023c268855d21360a1413f8283211e422c84481d305fe01bc2b5816d21263d7484c9255212a1a0c20b92fe82db13442ae909b0506422411a806f0206420c142908f04fe422c17f81c503a6023c0d580ef211a051c7ef9471010e421433886770cf20d1c9d886f1013e1c4c35a86e1054e0cac0dc823b02da105439d4235844608d22b5c55d2136041c0828c248abb15748448037020a041c72a8e53211a0b5410c856b28451576a4d81d309a2040c841808f0072171c84c841f0daa3f7c36c90930aba074c06681c129691b660e9855303821b6236ac06f0206420c04781ab27b6194436a9093116201a236ac0390266495a2e3c0390b8e10746a490928b8f074c03781032106023c0d59357007235248499479293115762a783ba89a3134484780d3067e0b4c84644d18ed6041c0828e551ca6157401c876b19be040c841808f03561344844806f006200ac06980d90b8e4f6c36a80ef006e091c84581c50dea0c5c3b645c78b8e426420b8ef28b8f3d7484985c7082a42522e3c5c7084a0f927aec49102ed337e015803101a6337a3b5c02b0062034c66f876a9e3f091c845476ba136040c84184d1211201bc0d58039006e091c84581c505fe1dac11d85851de7495484a476b811e06ac9b6924727fd1346a518037042906ae3b58265006e08543b581ab213609e426841ab8ed6099401b81aa984b3954729855c918f0ad499f85328f7703bc0028f1f295213e236cc69d210d1a869229094846f09cc11b4073a92e4b0434e80ed05ba424c03980d321220d5c1e186d9212a026c06c908d287a42140739087028e420423a87bb083a426c141827f2112422c12d821f0d411eee41c83ac8db30b748499091078650f484280e7012610548468147210211d487346a18496271a16ed44107760b742b6908885bb495c24881eb0cae426a0f5d081296207aa11acf851fbd034e84280d3211209a407380d3211208d484c878b0d42023c0089083033e0684840908f0db20b1416e4235846a069c84042358346420c0d4908f01a64224162823505bb4b3c84780d321120b747ef869d210e087c3dd46a185ba3f7c069908900de093492e8f8521021a8484c81a90346423c11a90828d430b747ef80d321121b6478f81a1211e1a847ae46d985ba3f7c09586a188e6525a16ec0d3211201bc350908f034a06840d490852102420c78f909901c6023c36c909305ba231c92e8f9308de38e484882690446288e0239320918f1a8484781a92132068484280e30db2424c16e9083011e034c844806f049a034c3b5c26921111b66350908f0342420c04781a92132069484080d32112106c23c845a8d431a84840908501c6067c841808f034e426406990890196088c1a388c70372143c21780d3211209d403785cf0ba61dac84d92f10db1231e3509081210a038c0cf9083011e069c84c80d3211209d403786af0e261e2e20d82dd21251a8606990890446034c84480e5242d0cb60ec824685bb105c8ef41d381ce421209dc0e52841034e0e980d31fbe528c19640d381a6074c84280e3034a423c77980d7010219e4370813b042a4e8c0e5908b064a421a09dd4a303a5034e0e980d701a6033c72a8e53008a011c84390910396085c10a862905ba04ec1b144d1a93a423a0e9c1d3292a13420e9d0852102055c7ef8ef301c61a8484d94c10396074c843908b008a0204338867904621b843c58325211d1e2e0d08a231e3e04aa350cfdf28de1a8402288c7210d1a867798f6501c61a84040801110191a860358ef301c63d943c59321210609e40d0908e89a3) (ReplayFast.packedGroup 6 0x1a60858079212a024c04d8077211209a40e98079212a024c0398fdf00d601a404290930446153c9258a232121026e0348077211209a40398fdf0446074c035877880f3021484983a10a9e01dc0698085212601e4537909b04220a1c8478367013601a4844826903a6005472a8e530d4a4984237820f210212340ec803d007e0844847808521261a9403481d300ee4224134846f041e420424890990c9201cc7ef822300d61ffc9904211810a424c034807900ee42240e980d31e4e422c1d0854f245101a6a1d821d213201dc844826903a601cc7ef822304224b348478085212601e40348b28843b01dc844826903a601cc7ef822304224b348478085212601e4069841f082e426c84a828514dd08460429093002a034c03a813f09221e2c84c4085802a034c10e8085042211bc03a813e843b01dc84481d504d201cc7ef822303a600540698085042211bc09f82c10eed07562a981d48423087420a841b212a084484c421d80ee422413481d30b8e0752108c0731fbe08441e294ab291e10aa108c077211209a40398fdf0446074c66781d4810b02140eac10b213502160398fdf00ee422484082690446074c0698ccf083a171c1e3846f08f2157203bc07704f6422c141909b1caa394c04290930ada1b4c1dd83a106d642542c2821111360e940ea908c8423422c0398fdf210e096c11282fe810b0214350807704f6422c141909b0b0a0214140908f03a6087410884fd068e421210ec0731fbe0894843821183963c5a042c0731fbe42441e2808500ee09ec845821111361e8c843421180e63f7c03b827b21160a04847821d2109021603b82832136107413d908b012209940e980731fbe153c1088335212a4914848804706ae0f1416e8084866b426c845809100e63f7c2c2835b05ba28ec1e290911e2e421c12d82ff8496275a16ec54f083a074c0398fdf00d608948438f1721220f1433283ae80ef01dc0e980731fbe01ac0698e551ca629bc84a809305fe424c16e841506b608940859087211a426c34988e105aa0b3416b826d0a9e1584840860326ae4d4c1d783b50eca0f1c1e2846f2132425c84894ab0c72450a17fc07701a6036401a94ae85bb01dc06992e901b2422c085909b0b0a1fda11dc2670475040e216810324a508fe1fc842c83af075c10b423b84960a8a0b6d33724a104be136935680e701cc085909b1f0a03b4928802724ae52bc0974073a87a074c085909b1f0a42040399099083e424c9248479004a016c41c90910ac60d5c84483b50a9e05b4a5c421d84e208a404880e3058201dc035801501a60874112908d210e1c240e5823b05fe020c11f909100ce0b7217fc077002a00fc023909105bb1b6c5829095082a424a11dc347047508fe1e283c90f16424c84b90990ada3b6a11dc01501a619c433b86f10d6a50cc11ac8112952420a10ec2c103a60054069949d211e0d1c10e908d05aa0b5c1669081294e1eec406421da11e422c04b908305fe1f92106c0cd0d26421c33c86e1041a423c11a908105aa087211ac671041a423c0668693210e19e437082311caa394c10e82c105ae0b34096846f08ea527a10ec69921160c94842420d819a1a4c84380db01a60b4434c86bf211507ae11181d30f3d06ae1e383c92126492c848412f83d64222085c12f01da3f7c2e9908d03564224111826903a608742a785652126042c84b86390b02083433183c52122152c84381bd04164c543389420841b1e2c84c802b0469042e2a7812f01da3f7c2e981ab2112088c134908503a6042c0438e3d0ce219e435a93150dc208fc1068341068e0b0419b908e843b04bc0768fdf0ba642340d590890446421410e857f05ea0d2450e421d821615fc31c909683570334a5e412f81a606ac134812f211a074c2e9821d212e18e4217857f0a36153c2b2909921261e2c11d8479046b052c840421da11a04bc10e8fdf210a074c2e9810b010e19dc35a8234847f0a8418b81b0846b074c069842f0fd21f9c28780d9050a498c847421da492054c6f88027212e051c8488657210201cc8498497078611d451a412f81a604bca4d908883574224097c2830ace4372085c3c9078e4244849810986be195a081c42d09c210ba015d0851fbe00ac0818069806a026c84a84150cae424a015c02b01a601dc0349088820742147ef802b01a6040c84481091cba52f2084c0d30a11040e01580d300d31c047fb82c1067e423a015c283050a42247fb908e802b00e411a9093043a040c84081ab01de00ac00a86510f72421200ac02b002a422411a9093020642040d581d300d2426c2a9820f211e09f4845949b0f8e1b1c3858f610ac64254922909080d300ac00a9089020642040d580ef050a09fc847908b058a16a2015c1d30212040c8408015211200ac84682c1025e423c11a909308ea425c03681ab26ae4d0c16e80690446042a034c015211201a48418103210201b40d580371c3a422c11f833504920d0496b42dd840a0eac0438a60825f040c840801521120b14015410980720422015c039005604260498ef28057040c16e9080802b42140158015213209ec84580910356074c081908100da0a0484787130d5e03bc0698347182211bc1f08506805701a484181090072008c0158031006e39547298215042e1584a214015806e13448448015050252b42689089002a)) (q (ReplayFast.packedGroup 6 0x1bd637a931116f11bd626089f5053a2fd2378c4e31fc11b7625987828db3188476045e78bce246c18b86470b362a6235fc5232781130626086bf17ed130676984c11dc63fd236ac4c3092d1afe702880f17f2130428f84a1252e1e6438786bf0c5a2e3c0168be508422e841be8eb307a22ecc0048d3a8d7f2e3c26086450b22164c2ca8be517422a641be86bf0f261d5c99c46cf853a27d235fcbf90c1a18bc250851e8d43137c6b845e792361fd42f38b6102c62f42260cbd108422e845c786a117660dec35f84c117ee4f94395879b252e2fe2350c60908421a8436781a907ce022476746cf8a1a146c21e8851101d1afe35f8b8e8d8f2ecc945880e8d7f12842608bf7095a12cc5e18bb30d42137c30484c117ee10f45fc846525662fdc275879124624a8418c94590c8d130635f8f9b0c4613042bb86c71766137c21e936524961b26a2b849a8d8f13ac35f862317f215dc5f6857917ca148c6f493e9168e2de445787a90eae06ac36346bf971e1afc2bc8be48d7f2f0c35f86c788422e8235fc57717da0eac291861b1f9a1d5437f855b13ea08146f48b468d4712cc75946a18b2a1a669de8a9883f7019c0fd4693811a01ac06e92e68097087c0de825101c2012c36e46278c4e126a2acc5290b5e1562341c5a121a63f42332c77d0ba1198e27284648caf02449db465180ca314a2e3c52b2665170615c8d1c8b530b9c174828103ad15ae21e8e9708ca01941cd835f0286126a2b1c307158d157636482268a7b0abc3c44507860e2ada27ec3a3093513461798f6a891b12ac7cc43e183ea07e42ca940487670c1c50b43b1860e28421d7d40f17f50cd6644830717210c9621986112555001620c800485b30b640ed8a4285ff02741278b7285c32e0416ec3831705076e0ed82d906f628da16cc7d103b50b3e9bd8fd0818312dc399873526021acc1d680c103650a8620d851108e20eb4a4884b6850f0c6c1938cf8846b105c79d421d80d6088c1349320842301748a4420d80ba02da105cc07183108261ec8e0e83d707ac112821f204907ae811822322c505a602680df02fa3cac0b441d58eae1b8c7ec853c83a713949ac41ab870614ea097c3910899042e2cd826281a715b41d040c383464ae2057c5f30c020b9a04dd1d70a521dba043c5950b3610b203cc43d28d101d625f8e9680e716642a6406986e60f4c826402b894e44fa00dc30916b5005607580b48027139c057839108250046073812e800f06840ca400586b23cc2001d43d000601cc7ef8223000e4222001c00300e6004484a90850026424c00d90811fbe00ac84480050ce208c498a86a5074211bc2a794b31f25004600d908100e6106420b8010800b42140159089003642040398fdf00d2000c009909301b6020400a80052122492c71c854f08de513c92e8f92805700ac03480cd294201cc7ef802b00d2036c06680d3284219e4370807521160c9435f908e80eb00ac0018013212615b434c4007800601cc7ef8007290d00ae00182c10056422400d908100e615aa015c2c10026424c00d908100d2036c0398fdf000e421ca108671046204b423786d28027006c8408073083a106c008d09b00564262003c1cb00d2033410b887b0ace530c84940038022000c8448007293a01cc7ef8813290d001e00190890186006c840806901b601cc7ef806b264200140228f0d210e0b0403a4003a93601a406d80731fbe004c1a080030cee19e435a86e1210a0a8418b88108007526c03480db00e63f7c0408003000d004ea4d80110026001ea4d801b210201a406d80731fbe01ac38993572642116c338939f000e11bc043820b0756153c1df90928027006c840806901b601cc7ef8091011e422c84187f915f9004600880731fbe004c112822300f2421c0e59088802701a406d80731fbe006c840908f0026485c8444013802201cc7ef8013008a421c03ac1cb00d2033410a401380e63f7c035806901b6004c990401580e63f7c023807480270044847801b210201a406680910006004c8458015210e073403c80750ce24c5404288e121110216162820880f301a406680731fbe088c10a908880eb01a406d807301023f7a00ac0110036420484780731fbe089400a9089058a1f7a00ad4b70023423c03a808f21060044160801b210201cc7ef801501a642141a394a91a2101d6160806901b601cc7ef806b0e264d5c3579335003642040398fdf002a034c84286cf068e08d200dc0750036424c244909700f2422413480731fbe088c03480db013602140d586b50a9e38f204dc0731fbe01e484481eb0d66021603a801b2126124484c8489212e01a406d90850a2206e48468341068e423c16993f0803701e4844826900e63f7c111807508de02143389301262a51e40ea820b00360ec2042c0731fbe01e4844822300d2036ca3c808680f301d403480cd1caa394c09c80792126123424986f880f301d409c806901b603340398fdf00f219c4a1094a080f301d409c846f00d2036c06680731fbe4c0484694710296238484b9087044a5084106854f076610742b3909a80eb0054069813f1e0e01e484981d504d201cc7ef822300f2424c00a80d3027e01d403480db28f2198a03cc2e1002a034c09f8075058201a406d80731fbe3954729815d05aa0b6416790892776088c134854f0eed01de25584b11a15) (q (ReplayFast.packedGroup 6 0x17f43008ad29d6706840cb47cb89ce1bd408f84c90a3e1f2c0cb4ea7862a24924b8c31512e125664ac8315062e2a224acc90b062623ba00fc01f12b129fe00f8a7e874b007c1d24469803e11a2530c01f14c11d2e00f874a8fbf007c3ef4531803e14c2537c01f14dd0d8e00f83629d2f007ca214e7b803e39ea36dc01f0db539b600f942c911f007c4474e5d803e4a9a72ac01f2825394e00f8f269653007c59440d9803e036201ec01f0079392600f922a9c7b0f5c9094b9392ee0c545c949539c5e254c18a8b689c5f0c34188890a9c3b2e3418a89729c1b339c0158cea9c0b0c1c5c44dfb83ce2822484c5dd03551b1e1898ab28a770e0c36385d70bb2242429d4847a5fa3a0a26ec1e7108d066e059904d03360f4c26e4db39bf636ca700c30713c937ee1848307151136ce559831316a135e618391289ae324ec18a8b509adf166c05982609ad70c1c0c14d5d860e2e0a5c5c307171535266ac93d91af134861c18ce89a2308bc50443898712198a66fc3570709333e2758ede991312aca2f4c5f843e38ba0e4c2050391314e059810a989746648c48553233d3096112904a9203240418a8a9a983f0df45db45f584fa17d22d1c5a30ba13066273846c97f31c7c9e04bf7840a3f8a4d8c3d726611f162588a8c809f1f1402749a19342266427b89b0853305f414c4bd1a70a2f445e54bf5801e0db25f6ce0d1ae636ca588c24b21650f6e8ba913b07b6431a4b2c26704da47724b1c9bd134a13dc4ce495f87da00123f4c6110fd12566915846a874b0e945884957868e1ec2234c7df08d11236308848c8e2b04043fe456b8aee15aa29fc62505e614fc250863a8a7f13444ac880512ae10cc4a9853f12c21c542ba895f23f2258a38ac38117e914fe31282f309a2256440289570c76254c30d83ab17ee25942bc88d512be2fb41c083cd8a461ca438a870f0e3e14fc1e682210ab52fde6f4895d09a22564402895712a625a43e887af20312016179862510092fd62ba895e97db255c26289531b022562208c4111c652b7602f81f89023451418688108f7b0c2c183891e858b1df456e8b6082db52bc2b6803b02da033410b4085858a1ef40424a7f813229fa5f2c0cb085d2f7629181e70a7d2f465f184f717792f0e99d8e00976713bc2768d6895c712cc2588ae297430c54189930e971f07940f38a9e96f34b740ca4b618086038c0404b578122099c9ab4b478166166c9bc4afd894a49cc89e83ca95f7148c7e64ad3a63215c2364d4690bfa3a322b5c5790c4610f425e93650d921b142b5838907752b1e21e84bf08ca492c3c54a9990fa3cd49b04a61887a01d425f878b0fbe0d7c2324a43a146323251bc4b1250d28d6010944c9457466c10f91ba9447088c16c4a1d932a12cc4bc4a179482096a509c039004e04923dac3bb0f69275e4eb86b285db49ac176849a94232d9c4a8810f194527d6033854b0f1d275e99a9448939f49bc89c495581ba28aa48dc43d1d9523865698b669163037c0524899a4623d0a416c5ff0b51206e070831c90230c544aa480d97b2245c0d78b748d93188c36486c484e309d413891b08beb17d42f685fb0c020cb23ffd0150ff30c1c18a894c8fef041450947f58fea2d5c18589108feb0c5418389408fd3184c3068c4a8faf18243eb47e7995e0c1c5e3461f9892187c62f47e587b237ea3efc119024200f22acc6150ab11f46252929a810b09d404245bf883216fa3e3c61725591f0604894628e73105439c44c789be131a3ddc249183d1e8e27293d48b8b4c2c2e2479f81ba4fda3c5c4bf28c11e16238932e8efb05ec946477985de4d8a3bbc59504c51dbe21e928084af03aca3e41cd839a095a3b6c59515f50d9607883648ed7047ca0d429380de0a4a299c2b50a651d966ae8d6f09e635aa3a6c899161d1d2e03192948e77037c6904735849e512a13fc27f1cd91c2e2f9882c8e1319247b446f18502086a375c35f07351b1e1c184b128d90d261a4906a8307060c9d7464f897a15ac362463389e64b7a2f3c5951a4d0b1e37582c68983187c1d58523040a156a0c1c4c117ba179c5e186330956060c5fb463397f2060c5fb84c117ba179c3198bc28307179c5e18bf909822f74279818317ea193c5c745e78d8e179c2608bdd09621c2234cc61d1035179e38484c117ba18d43cd87412722144a0c1c35117a2060c5e186f109822f74276851303062f0c2608bdd06321d2c91893c717f1060e5c781830d8d0f862ca818b87c2098a0c1c7090e16060c5f28fc52181060e38581830f264a942b98bec830718b4385818b03062e820c5c7250e3a0dec1fb8459031600b448d41838dd21c9438585e717663f145f28bf909822f74016891b17a2207c0c192868bcf1a6430484e50e9a179a385c4c117ba12d4384cdef17ed1c060bc880e8de313045ee84a9171d193e2608bdd0c9e1ebc80c8bed0db215d42658be51f922eca327c4c117ba12a43c244c193ea1bc45fb864f17da18842608bf5053a4fa45bc464f89822fd432784eb28a62fe2263c4c708cd1bd626488508de32fe432784eb117e0c645b0831f06a22de2367c52b1d19193e378864f1786130c28f464f89822fd432786cf16f1193e37a8b4717f21bc428f84a1099a2e3c5fb89f506a2185c3178791252248c43cc870f0632193c5b082af0f820b1c23c8223079d) (ReplayFast.packedGroup 6 0x319431787930e4a211c2298cfc83374884309862d03360fcc0168d31258a168469a43f399de2d1c697419b89ce1824316819b005a0fcc1c785971aa2293a0cdc11f0b06066c5a3860b2505066e316819a8b07184c317879b0e821e4c3748583168e346c9428d388b0733ac6738cf909e620bc67643f38c2618bc3cd87410f3219a43c9871d02f20fcc4448887213634121f9c4e7023e184c0ce809d07ee0fcc1b983d7149e2dc42188d292012160c96248839106221467a909b8a2e17449c490998b4a4be25a3c6130c5e1e4c3ab84e70a4a4cac9fa8373149e10c421f87bb20122d1c5b5509796de0c4c56750958e460dcc7e8908ca1270c448a9495da2a22572840c2ab21013fe6189818292d34bdc28b4559840a15644b44fb59ff23ed208dc123023639ea848c34f0435423e1db857ca11b0c34814508b97d64d545ec508996aa211c5a9508797124fd45ce5085862a4502510d1c520720794543402b96de2dac0158b6c943f079c15e8a1f08a62882841cccd108e324a840c2af169d40968538b74858710cc30982c29adf40941868d6f1705316e7cc8525189e11fe0ef83730b190b0e29480c90756156c161847e8a5b14ac296453b896214ea30fc6110c3d1cd606e87348fef0684977402f8c7e00ba16dc2db0fed1e8e21f87a2809709a40254a2d80d64c82327c6230c9d0876072821c813716bc04d436580860d920edc3ed03b509d60738a2c841f09d41074ae1836a316a56ccae115b135be2928fd110864fd4a1c837303be16345cb41b78c5a06da2c6cd6f0b1a4132571cba316d62ce480a8ba695c32b8457184b515e93e56a1c85d91f292b4e2f98ad2a0d7009c058806526f136ae9598ccf0f31323e1c0837d191d2fb63168bec9ad3077c7cc4d5b9b5635a42538d5a9b5712b42598daaa0972ed41838c9e8a0f141c546830916a9141e189850699b333649a09324a04b443c5d75023a04644945bd5023860a43aa6bccd7918da0c1c5ba50199a36114c68750158b42501a7ecc11f25824f72483cfd9120e239a7fbc9ef096227a2483c309120d23ce18a88f29f8b12c42538bbc9ba70c547e288e89787374c5e14dfba2422dda637c307061a31ba56fc5951bf6192a558cab115bd3fd69898d3696bb0c4c1848b5c9c0f371c2588e06919f0c5418988ce9fc34a745d84f0f9e1e233c18988d09e1f0c5418b89be997732ec7874fdf9fbe0c241838a829fbf2a841898b32957f2afc584cb5d06122a52551c0cd01960cfc1a84345868a30041848aa28f774f8c3dd8b09150d1c2620f87089fb30c5c7e4c30b150911ee219847a9f8b0c4c95d4f859bf609727b4c59b1a853d967568f6195360c245b14f5d81d6095c05b846b02a2198a7a1c0eb22c13cee25f843d09ca0e243ef80749e6b2ab41848c129e63172419f4ef3a7ca2f4a480c9011de60c5c48e4f2b895a12cc6d14f279a1e12cc6784abf860e0c4c55f4f1f93a60c4c4f84e6d871a39b278bc05f00c6067236ac1390da9367e2228d9e9aa70e346a94f0d86264ca2779c31312013b6e54b830916bd3ab618993cc87670ecc4fb4d538a560e546a94bed896a2fb26ead2970f261c9475693e51ba91fc672487df0fe138161778333026a0b8a64dcc990956326a503ca0716dd01de03b8d19094e34326cfc62b1b3d37ee8b0825e88cf18ac21e846694bb13b470347b59d12297203cc4bf00f114b629687b49bcf109406c4d79860a0c345ae4cd9861a4c920fbc03b004e07da592cb2506123362057c0af03ad2f0e5e18de6848300ec1204d7182b2056c6b0c0572491270e6b083070626270a6b0c9e1061226fa6afc0cb0a15119e30486030c7e119a6aec91b0079354e3048e491d2d28be4fd830d145d3446272843f1c921f7c1c8846c99a3097456e825e95d735842538d5292374534233476f8c1a2baa25dc76f09760e6c48d4c9783520362646c30919a9321e1838cd082630adc0984c7f8666036263cc383265530ae0db94248e4712ec48d41b78336500c1858d710337066c39181b71856128408f88511db617e43eb4c2ba7da4a5c3c89231185631e49f68c83190e14943068d10985730ac3068c2915d713bc93d41b78e4606dc3918ef327da4a5c3c8923115d631e61938e051bae325a575cfa10e463bcc9f692970f2248c464083510632375c63f47238f963e840cd8ef327da1c8c1938b8b15d612845214aeb8c2610846ae8307108e2e02391cc83093a31ec57584e3252e1e4c38e8725084231e41c183f70e461162372c76509de13dc6af4539816613a40cc419ba84a44dc779819b1b6614e41838b9517221b94250811f182d1b961938f0c8a7336cc0cd8c8316a2323429c84a10dca305e76d80b3283514e6959879b0e8214e463f46e5821a37ec3724539982e1f2c640419ba84a066c6bc8307172a2e4459b83270a723c3682481828a7312845218d74833736cc6418c7b18062d446468619062a0aac959893b0f261e4463f86e9086a197c22b853906e60e0c0ea819b18f1333e2d08736833704340cd4c1789de144a575c4a115d63234521cccf117d066e274819a850f290c60b8a43050e3182521ca430636428c61a4f079a3a496a688cd1116a13bce59b830718053b8e21d947a9db7139c233846d087e0e6c030819c9d9f4bac1a846c7860e1b1a760d38b171138067008a0895a7)))) (q (q (ReplayFast.packedGroup 6 0x59c25f843d09ca11941b984210c2625748128953096a313a0b3cc5303be184c31887930eae210c6bc405382ce014c30992e5100e4e0a029c16711da014c0b3802b0986184c271851f09d61e243188791246222bc97247898c5a00b494586131596202494145218a5216bc9e042bd861a41147a6904082cf0af40b386130c621e449188ff31e9a408a0b3c5210b32184c15e86310f261ba4392802b00a618b40168789203a0c4418683051022244c0b384b31c5d212625992868a4300ac02982bd0c2618c43c988871092148418686130c621e449188885174e3d345d148858c2618c43c892310f261d5c4d788851e9a2f9a443c75725164252424c2bd00a600ac4248887203a204430986310f261d5c4d7908c910f184c318879124621e4c96c87570986138c28f84eb115e35bc4428d991faa3532442c6130c621e4c3ab89af27a121262ca805300561e2639187590f111efe8f885290b5e2fe43cc42bd90921efc309901d10222214812895309660dec31787930f321c9433493e5057a48b49b49040857b184c31787990e3e15cc15e831516e1221680e861318f121263df86130c5a212401686310f261c9444287ed1a12345c69686dd19f122166898cf51a0a1b7469448838cd24da2424c7bf0c2621246808cfb2872339a424c0530f7e00ac2618613072e20246878f2719e20dec1f38e3d1a492026995837d1a41201e31887ed8b424b0a3dfc05300561c8c1b9928b278a40942cc838d07ca1e2669d81ab866e0222029c1ab00a61e2484984b51c5d1e260d5805312ba12d44a9472d860e40aa0d5c05300564a2c0d5862d28511486182830d16a906ae029802b2516359a0b3d28727ca4e6c02880f302cd014e029830d0355014e3dd86130c5e1e6c3a087930e4a1c740298249005620444a9895d0a2e1cb480e837b0a421162396c4bf102218b417b8d7107ce37e48fb915d07ae05fc4ad45218a2e0fdc0c3939c80a7184c31787930e4a00ac02981fd27ca3e841bd8b6b060e318a0fed11716e1032660d8dd101b1014e945943e805714840fe8053005612b406485838b06129c3f644ad9d8212d42568bbc86f331ec2568c988693369c2568d5683fb00ac7d68053005618b401681fd2706405497241fd8056014c1bc83490e5a1484316802d0f12165c27086070166182c0cc810d1dca0bdc3df843303fa0dcc1f98d710d3a21223dfcbc5202a2f223c4cbb5202a2ee2396c3790c2600ac31887930e4a1cb4290878910220c4448882b312151e26188890e8e5b00ac02983790a42058430986310f261c94571872d202a2f245ca82b317711cb65e28bb505662e4237ac989131a0eac4b645e185662e1a278d2b704c50de60158053069203260648fac8693148401581ab860a0d245ad41618c5a00b2029c02b09e20de41868053177e129c5d740538c2618c43c992d90eae1494995923d1cca0dcc02981df0b06129c0d58b9902c216349c34583975212b45c145599f8a2ea42558bac8a7b3cac575437989e200ac1bc85212052184c318879325b214946278f991cca014c0b0c6130c621e4c3928791062240743df816112210de629e8d7882c310cc1bc845302c2197a29ec4f10c2600ac3188793061a3e640ef8c4f06e64b6429283050f7616348444077823e01da290c30d005513c63dd802b09e23eb425086130c621e44918811f0f9630641b9932b0a4113c601584f10f963eb2278c02b1f5a184c3188791246213c4290c30d21162efa278c6130c621e4c96c875718b60c348438bd124f50b0e7548b131a2251a215ec8d50ab225820cdc37307e500ae0158fb480ef138c0ce80ad0c161bd42648fdd183100ae01586130c621e4c03b80c903362b9415e82c287e7165c46442c389c6065c0ce80c915ca1eec772809d0e3a184c31685990c1635041f982c319d62c2c67e42c38e4a10cc93882c321c10fce983909c858714848408788857b184c31887930e4a1b8c086845320ea33ac5b7837b0626444467e8acf03be314a0cdd43f0193138c08f84c9032e3064772839526fe2af203bc6130c621e4c3748757005601dc064819b057a182c3dd42bd95ca1c941f9853c8337184c318879325b21c943ab810d2032114c2928fd110860e0c67e847f212d032601586130c621e4c3ab86e900ee343c30986310f261d5c4218725143e2db203bc4e30dea047c2648431033a065c60c815f06e63f44692923508163402015c19b00ee184c31787930e4a00ac6868d1919de0acc67f8453021a182c9ae402b8056184c0cd80770c5e1e6c3a0879125221e6433481790c5a0af4064802d058602cc73c85e108661d0c448909b1a3d0b0e317879b0e821e6433481792706168c2e889c50a2e16940738295100e20244b440c98c26066c03b862f0f3219a43cd874100560af40bc8a070c2618bc3c8872d0f321c7c3c987250866032415982c31a0615cc21440c98c2618bc3cd87410f3219a44418b690ae60aac0648cf2857b342c445888d02f218b428b851309e200b468990990ba100ae0cd802b057914f66878d1b19e20acc68043f38e4a1d5c1f98f951c190fce67d93f519d10af630980770c5e1e4c6868d191a5e10cc292853d18d500ae309819b005601dc3dd862f0f264b6462d80b31a1e346c2198e788057066c03b8d790c2618bc3c987250eae210c01582bd060e) (q (ReplayFast.packedGroup 6 0x5fc18b86130c5e1e4c18a879125221c942b98b15043219643bb92b711ba25b4261871b130225cc1bd8dd491bb236446b837b11b9196618988ef0cb20dec47847bf8c2618bc18a8791252223944da871b840a12747f1460f8ae612cc18a897311ae25d43df8a1c862f1ffc0bf831711d623dc18a8b3903060c544748b3f086a0f5c38d860f16891c6e29580730e362cda47bc935120a249c6e9892d086a0f5c47b860f126523de2958073124a1c6e1b984b30e3523ae47b8b3a862f0c5c18a817f11d6184c47e48eb862e184c3188793062a1e6438f872511d623644c18313278623c44c0852b00e625ac4bf8373188523ae18b8613060e0c4c18a81eb11d523f64bd81eb23b11fde18987f712b107ae31887930e3a07aa2b7c30712910c5e0c186130c621e64334856f12220c5c185862d11921664542456f91fa060c30986310f3219a42b78911a6d224822b7c3730c6205fc3c9872512222e04259856e922318c418b879306161c740f58a8491fb05fc30986310f261c745cb81eb11e523de18a892891d30c5c541465991e60c54189865890930c5418389228fab234418589e086bb106c1ae4659a7ca23da2b7cb9727ca2e6a1dcd2bb150505fe7f483b911d205fc2b785730cb20d4418c88fd0c2618c43c892911fc6081418a8e1d096a4ea232ccfe90cb215bc32593a30eee4adc474817f04920ee44b684bf06a21f5442483151256322449647d5863218d43c892910ae63f8c10287d5062a26023eac6350f224a4418c8fe3040a09f42b98fe90682244470e87f706e61f541234911862a4ea247ec849096a3a9a424c315125d1fde31a87990e1e1e4c38e884907a20fdc03e83150f6105fe4748659077205fc59c8b41166e48bc25a87930e3a07ac3bb864b256e4e8c59f896d191212fc59e417f8772196430986310f261c7496c817f19321fdc2b9864b171a08a45e5818307ae35ea3fbcc9903d71664316891482ff23a47f4865911fa15bc3bb864b256e4e8c4b69435097e05440f583510fee05fc4898c89122105fe0bf81871efe437a48ac263013a4ee41fb48fd8772402a474c8e911fa240618388d291fb0c54474c3b915a227bc4f6876f13f519661dc89150cb1239e63d88f08cb315bc32c8fe91e1e239c31a8791252215cc18a835111d223f418c8bf691cf3f2447346598626241a2b7c4290773137c32c8599182a17dc1dc807301120974573827d1c6615ba32cc4df1202132421386591be24944090846c8cb3240426f8659112a3e3a480c9010b9e10b4075946b17432e844834c9b8c5a15fa479c8f325a132665ce84b5170124564ac84b5193223e4189891499330c5c64c4b8d971a12d45ed4bcb979612d45c34c99862a2a4a63dc317062a2a2a63cd3e5134d31966fc815488ab11544aa4c5b84160a1c1d58ab098b3068c06c48dd91ba4f9446d47b782961eda62ac25d041a03341234c5197da2aba621c4b327c930de04c809504b5309625f8ea2983b05c46fc84989837136410f90469833341c6a283d71a5514d60e88534819316540644c0798b2310c628853b186d2fe68418c9c97db3dc495493c297a310d46524bb39b5237141d58d58975f1f946a44bada14242e400143498692129c2598d6496e3326c25384b1194d0c6e18d90db18392dbe6c18d4b07ae35b25b6c19d0172032c95c4b6988864b525aad43719c919365aa8dc31b810c6e6648d3506363152105c20b1a450b1e30c864d058e1eaa105c20b064e301c6334b559b9e414c6e64b47879e1c4431747e58fca36f41bd83811b2d1f961be83811b190f669f38dea84130f6410487e509da3792589d3950c610cb6196825a9617347424d409b8c32081404d4aeb9b5e0dec6c94ae986fa0e045744a4d86fa0e046c54a4b949a13bc5254ae38c3a08145714ae5921229f2571c3d701352b3e6ef8ffb078a42840018acf02fa438a567d0ed078a43ba565c6d128c92af601c839c94c70e0474447d58b2214bc2a647d38faa1f4a50fc4e508252626791835092db25b410f8223207d25b6612918e92d301941ce495b84d2256a3daca6914a21ed453c495d880e0e5a4adc0e504460a9e15394110101254e6b18de31b9612946c14765850a3cc2372c6e50eca2ecc6bb47058e0a210a448c0430082000a3eac7d51121242e07181b89213291c1eb8a62912335f46c3488d87023ef46c0488ba28e406a3e9c7d31b0922261bd8afc910f430c81847a79ae62fb46ab45319cf63974716436f8f4e3aa41c784e50b2e0dbc9bc805f003e2c4c00a44779dfe14c474b435d80e20d7423b914a910b08945164849896a145c93b922e80a7014c82e402b8056212459a8307180121261868789860a2cca396c4cf23750af62588516805700ac37641679212115a03cc5d10a2e4e2413692f880a707c400f402b8f7600ac3c486130e5a18c43c89231057900ae39680530056059c03c87890c2618c43c9830d0f2248c4392860b021a21245dc8f4d176921264428f4d172a21245eb488597a621245c847898e5a1e24316802d1f59204604c809504c1202695b90428f131eec0b3c0530e5a059c7d6472d8e5a184c3c48630900f12fc21e86628f13408c3f68ff288ff1494995847f10851cb63dd872d0c5a00b47da472d80a610843c4805302ce184c4ae872d204a40742588f99210a2d3a3c4c02b00a6) (ReplayFast.packedGroup 6 0x333c3ff890f25661e4c3ab880f1086077c5d088ef0a6e1ddc058840d036e3f5448e87d70bf23d741a9491d862a3ffa487c60d101e4cac1b98ba125661e64477859b199e243c491891d060e2532491c4e50fae17e42268465029e05441a1490fa566203c3c987570a6e06dc7ea893f121d248629b942a921b18b45798af515b21dba477c53711dd2416279899692030e0462148999dee22643aa48ef920223bc486490190d623be477831511de0c2c3af81df120248f429281829203184c59948ef8ebe077c48088490c2623ba480c9050c261d7c0ef88ef8c621e4c3ab854106fa06da468cc5504c51d7e03b8fe88e13153c2be46e793520c545ec453b97c62ee429d8ba68037330c00d46a38c0a2da2319c0391b3d187e237861e871310fc1c445db84f21c2224ec6170c6512361e28faa88030664596819c8707029c3b5433391de3fb216ec1670fa90afe18588d082cf0c5448040c9a5462c7a03bc33300e6032403b86a302ce321ca1381e7060e2374664848d251632c20b3c07701920ccc47c849c80ef1a8c0b3807300ee0b720b3c0c90666509c351849d01920ccc20081e7060e328c1c181670a821e4c3af86310dce176c15f8bb7021a027471048f988020c1c664853b19451a8e06483330b1f0c541838950893b03241998073190d115e18381e710863272064c0c90d450f8e72382251e79032616e864b07c60324988835104fa163a1f1c45706661274959879b0e821e6438787930e3a1d5c18a8307201a24f41f1893a893b23e419941678eae059a22bc33300e6115c35084eb093a22fa22bc8ef08ae243618388c3862a24f222bd2b30f261d5c18a8307127e234c461838308ad241e183894691fb079c70548f980e623be1838315128d233e3098c4686670ccc0398beb174e233c4778be30a762ee4366928b02be2f245188bd691df233c1998073174e060c5f587cb17720e0c99593111fe1233e19987bf92420c2c5b3466794d6291429d8a5286670ccc35145dda7ea26bc5c1433385ba177433380c90b2a374421540c98c961efc1a8827d06660322333d2b30f3219a4333818311de233c0c148efa5661e4c96c87570c9608a472c88ef173a2e6c64c876e91df4fd41eb8b8691cf2d7c1858918919f4da43ff46678cce1a8e039942a8ccf165432587770f421a8c69d93f90cce19ac10f87d48d474c4403986a310d724341858b528d473ffc35181b68bbb4c442ee485ba6d2060a2eec0730bba2f645a192b30f2248c41a883191bae2f322eec2dd00e617743df8be7045a060a3dfc4e30c960d441a983191c9a21ac52145dd80e63fb216eccbb12460b742ee831328121efc18992b30f361d043cc870f0f261c743ab885b13a20f8c4e3485b86264acc3c98757060e079c2a0837d15651efe3df831311ce233c18992b30f261d5c0f38541062a0df447745dd85ba4acc3c987571246177447c88fd10b6279a47ed2b30f361d043cc870f0f261c743ab88fd13de0f8c4f248fda5661e4c3ab885b90b6060a47cc8fd05b91776959879b0e821e6438787930e3a1d5c54588fd15262a241f1cafb07c50b769598793124601cc16e83130bba0c4c95987930eae0c1c0f38541156e0e0c55a42dd91f24acc3c982dd120d23e695987930eae2a2c54688f9137d248e039929900e62d7248ac31312270c245b343e3896a144c1be93f509de13cc1f883e3079524460f38a9a85bb079416e4907a5661e4c3ab8f1f0bba0c4c4f489e7135e060a2eec757139226fc4e581678706059a22bc5dd08ad0b763ab831305ba150247ec7bf17410b7616e9265172d0b767d382dc91f30e0c351854103ce2a2247bd2c1029a11b23dfc11f06a61efc9ee47c591ee013c3e284b11fee0c4c4e548f78a823bdc7f08e0725661e4c18981d5089e2bda3e2c04f03ca079c3e248f18c5a23da472ca4d15d5235e10d828106991efe074814d1c4105864ea831313e501ce478857300e623943e5842880e723c429587bf00e616640b0826300c2235c12e4379860e0de42538c7491ef35d41898ad88b5304f42d447bf8f7e1eea478c8e511d318b4016857e88d310f425f846891cb1efc7f444d989b2306c81d411b8bfa046ca2a482d8bfa17dc4164531872a0e34298412389ce048c0ce48dda62e060a1fbc3f70305235e31492ed07320d7c9fc90ab0ae1220e21e84bf0c5604e473047cfa58205523dfd31102c107ae7c7857e82ff1f3c9b4416182fe05843df81eb1fbd1fde6028e6c83d705840bf81eb0f7f16646e8842c8f6308b465d476d860e2dc238dc307157507ae0f5831303d61c6c0158307197608b4561471b82c24f340f543f786264eca0f5c6130306058431887990cd207ac5d19369174d07ae309816103d60fda32ccef317690fde0b08613030618c43cc8f65110632ea1dcca9106122d620b0c16102fd0c5e0c18ddd0f3232ec76d871f0a41006e00d8a9282ff0c5c0bf83b9162a3fa43b688f2877305fc18b8b151fd21db41dc83f71ba50ee61fb831702fe2c547f4876d07710fde7f4817f062e2c541fb876d120d183e12b877687ef05fc3078613062e3fa41a086590c5e1e4c3cd871d0e4a1d0418a871b11b2237c46b837b08b2145c1fb831302221ec238dcb1506821db4189831511de23e4478837b0fed196625984b112e1183e18b857302fe3fa430787bf1fd2))) (q (ReplayFast.packedGroup 6 0x173c9fc82191e46085433a854f0b62022406b828301220f4c1f3938f0d2e1a9c21080710a12176c34641b7804e49241a18027249200e401d81b70eca42ac2e485b1011219d495c85b5290a16dc14c8654836f009c92482870cd61a5c13b806f036e00ec14980890d121b4420c867528ca4c7c0e28585257e092432b42938bee17bc013803900760f4c93486db0d4e15c434283c30ef61a2a143c027249200e401d93f91e46085433a92c901120a0c9c783d30db60f9c34b86a70d0a0fb4038841d290a22d42db41b7804e492401d81b705263c8c2d88989050d0a4e14987650b620d4414342938cd617dc2f7803b0d2e1f4c2a7857107460d9c35380890da20a4c33a41b7836e009c9248039007624b46158577043219ac49d82fd185a28046188c35185e16bc30a8697286242ac95c8675043e16d41808ee70e0a135461442fd804e492401d82190cd624ec01c893d1afe0c9c2d886d125d619d417e85b4927b24ec1028a3b147e16bc1938fa3256216c249dcc0314120814642492d8af235b4016897702c624ea0dbc62d036e24b4016893b28fe06dc316802d225524ee2fb853b283d24b619a802b27da08b4463d127030522b60d48e52913316bc44c489583be01da34cc3270d3120065c2830718f91cde0f881ef0079167650c89f88a77164434e92c10a990f8e0388093082a4d5a0dac269043e22b2025c1bd0096087ca41401f8a7640e45ba81e315a9004e19f862900260cfc44a8537003e0f8c03b412380ce0184131401f8026047c44a8537182e128431a87930eae007c09183731001048e273846b036a065a00fc013023e0cfc44a928b024614dc60b84a10c6a1e4c3ab87991e0a139c3048eb307ce02242ce880106e611ac00f821315a516762ca859d0e6e1bb244ac53703ea01dc3dd48018a823f440ef818300ee0c340f38a288027004c29b88010b26349a400ce81084a49444009245149d200604485c5016607d444a4013887e10f430085f90b26139c304931924aa004c4638e491b4211743058800918f182419f85d3118d24a61869220924b416c82f84d3203d0f661ec8bc31bc123be30388ee9247047ca2e448f891e122c0e84259839e096492749118aca0efa487cd5b184d1ece0708b5687fb08c49808479083643943d943d997860f621fdc3fb07f924368e6821f235124164fe89fe91f30cdc04483d30b62316c35348f180462af2477c5972471237618789cc917f01ac03890589157107c20e91f2914346dc20d91bc84df01bc1374053908e139c08f805284df071413786568fe72eb43f983c31bbd227e2cc8a41042e03347c2488d89de24122d4c62b1cba16a401e48478b3214bc0f7854c8fe317f46028e488f8b13bc94792868baf07442eb465b8c56196a264c4df09921fc4724838d08c91ef6271811f071e51723d8c4df14c11ebe033803c8a871f443d7411b8a86046a3a8c4e90ea10e4e4d987b117d50e2e1c583931cb91ec60878dbe8d0748dc0da458783ce5232034c68300d2161a3bac4eb092d1db60f3888c8ed74d1454b43cd87560f346c047438e8624444ec474383ca07a44fb46679496295a057c6250c0a02bc171465b856e34fa317c381172d0b3e1678ec28c371ef45b28315129d158e2b18a9d06122d922b1c3130ac5178e219861b0bc517763528e390825175e0ec825c82c7058c6454015802a287a2decd8f0756366a2accfd1030514ee29b8a208a6742bc0c144578bae3baa1f1c6090ed61b3405681f91d7a1de40da8532824702b40914383804200d41ce8da0867f0274015431798de37ea100c1510c1503266698309163d02763eb809d019230f410042818812102c01793fa84030804064928b0fad08061a887d7013a13a4064811f032e3acc3f481b515c211ac2508373189e0fda0ccc2c90e9503263eb809d019202cc274819906a239347dc40c98fae027406482010b2649fa064c0c904030fdc3d88f6481930d4418c80c90b3a48cc65d40c98fae032404e859306a213a47598383023a14dc0fa8aa311e249444e182011e4600ec5fa864706a605441f1420186a605444b640c98fae027427483830b26032408e853703ea2a8c1a892b5067e0a14140925111e206dc18b85e50ae20e8c4e1845704022e3c30988dd1d05115e30692b30f261e643ab870f07960e04486845725ea060a18bc6470ea223d4a3240c9870614ec9ca862f0f261d5c06483171385032642181830626032218bc53728a2079c18b453b8a6e4e5444f87c4823b04749e945278eda1562246c48d1f750e0e490842101390b2601d907e813b14dc04e942a84071e6c3a087990cd21e4c38e8e6900f102763eb8537013a243c1c187cb085508064778b4c813b173c03b835103be0c6404e853b0a6e18349599233117e1e4c3c8841f0eae1b8c94888430cce060c60382ab1fc64444951923d0a821d0c16482030402014407885270b7a1dd499a865b26ce22ac42388a0813b24943eb8351063201dc0ef853709c63c5c1f0809d036e177446e87931ee2307c61d48dd8eae210c46e45dd8c1a4acc521879309421d5c491830703061774a1c8b968a7723e429d49258a6e243a491c60d0a6e2fe4647932a921f07d403b47d78fae3fa22c7c58f0f7d1f5e48787d70b1d247618a8936921f1f5c3df48ef86262aba3ebc80f17424acc3cc88ef0b36) (q (ReplayFast.packedGroup 6 0x11bc1b891b7023213140a2913322da022e821840b21760fe48dc808b082a0d6c06e8ffd07da12041da854f02d6255433883a904621bec7c9812d07be03dc07c861d0a5216cc71b416b82d615f2240d04301ba01041f680650e064e04051817902fa40448aa439988de0dc48db91bb070a410c150840b07f242ec13a91b8870b0194052925084a720041e3825286e3019408c8f491e961e3c1b8913901fe492c2958c77283a18846a7872c86e30464032878f06be0e642cb8f491e96490208cc119054302942154253a4a2410a08ccf4b04a604648db848105410c06128845485430e24331843d24ad04661298389237604648da8663087a0e1208cd16d04a646ec224840b07f242ec8dc835b0232050482183c704ea0a84237837084eb0f1c045411987f246e420a840b1ffa42ec038825323760fb4899847522da44cc0528119023e056c360918910fa19fc33d933504ea512418091b2890310246a1408b81161e7a129c3ed08c246d40a79043008e112405284bf22da038c1298fb124ae1a941df8911085e46e42b991bf01260b2420c943504da28b21c2d257236e0f0c400847508e244cc1b8c5b72379094e0718047010619c433982310dbe337c1c291b706aa006492b846f09123e4c89941f78492093c12891b10b9a46220ccc823033107369b7915483133d247a5864682d7152ca1a40db890e120478340c7830a313458740a9829244ca052c0db1e923d2c07580ed217645b4821808d008201ac06391bf014a04ec0418955231204241b885d3015246dc7d881f7039a4e048d8924504ce46e420a93fe8153031c8df80ed208603ac85d80a512aa174c02080db010604241b889110aca13142bf40a5818e46fc076904322da03ac85d80db019a19c43399343270202a408491bb04a643ec0c48e09208601ac020808d1f622284230806504ea1ecc8d991b1014a462443e816b07da05e40be926f06033d448aa40a58602152c1f68771049202920c4d043021246ec020851b03123ec403285d308520fb443e80a523120924127854b0ee246c20c4c109091e46ea084c3c9078e46d408491b6815303ac85d80ed2086031c8df8673270202a433b86b522da0fb42e984290a1e062474a427f9c324552054c0a910fa0924127918904fe46c2247c4831221094e339938104a62292245c3fd028a44ca063c0ed208603ac85d804101b6123c0638fb10106031c8db841d04da03b4821806b01d642ec04680db25a5031e24591bb018e46f428d84831abd031e13680ed208601ac07590bb008202348b680db083e4ffc38993810d5e28b406390fb030a229414881b0818f45b407590bb011a03b4821841f01b609b424591bb091e46d403587192686157c7d886a7018e3d247a58063028a44cc33a846f0902121c3dc81d101de00f41b386528ceb495c3528653a372389412492be8abf1e7c821448b891e46d413680ed208601ac07590bb008202348b680db07920a94338848b25e246f2245c0ed01d642ec8b6848f236a410c02083c9054a19c413680ed208601ac07590bb011a036c38980ed01d642ec8b686530ce64e0406580cd018e3d247a5841d083246dc8dc836724d60fb444788a71abe0e8493090fb0916157ca0e874a8ca719cc9c09343208601ac8c4865302d643ec0bc817d22aa03f438c8e19083e46f2247c26d01da410c03580eb21760104046916d01b6123c8db841d0cea46ec1e38751a5a60a9233ac48f236e107413680ed208601ac07590bb011a45b406d93ff27021a9c0fbc0670082152c33a81f70492029445283ed21f6118418046a7811a410c0209435145919d61cd865107da229c87d448f84da03b482180eb21760104046916d01b6031c7a48f4b06be38e4930846f091e29942448481237a44cc20f8a2d0f7250d407781d10f5d123e71c835f24c209b4076904301d642ec020808d22da3d247a586751bb244cc24784190d2f49148dc448f88de0d7c06d80c7145a1ee4a1a80ef091e1eba33ac0ed208645b48dd826d00d603ac85d808d01b6032c8de8511083e21140bc817d183a4552034c52500d10d36984834c8b6f069c285426f894a22e2130c00f11dd02f62e28088801f18fc1f68249001e4fe405e81ef0a96095436890ab1bee39d41e992690d3a1a9c9a886850b6e1a5c20e804d103502f62fd85f70bde17e42cc84d50816098a007c5f71fca091c2cc800f04c2102c05e400f8b32097c12488f50d3a022433a86550d121f6c0738697001e161420c826f0cd5091e30380b30a72396c3a88ebd01ae091c7dc470589be517236dcbcf0c8d17262e48cd68d17138c3bb8f1707c117261838bf08b6b185c2d0935e8ae3038c42241eb83d615f226ac6070a9a18f430143018a960e5a17ecdad1b220dec6b6429388e20a4a14cc4f325b61f1a149c3c30f0a1c1c37784b8850f1a0418988a4846b0d641f782352476028a141cb6d02e909de80982df208508568cf8251219d07160e289da83e73c5c0f941c5838a2fa49a58a9c838b29c45f48b1a836f009c01a803b249206dc2e782150cd601bc13b80890d120cdc57386d101260d0433a826928ca071416492bf04920a0c594868d263e105c9794283849219d434b82370a9615e436b8685005a03144af8ade84ef19ac2fb85ef07a649a435388f50ba6171434b85710b62154c1a88ab0842b) (ReplayFast.packedGroup 6 0x5f493491b682fb023c038841d0021046614280fb2365040692291b481ff0064250815881f7039c34f40f78a1e45b4046841b00e2006487d80a501be061442281b304ca1acc5379335033e44cc23c8b0e81eb006487d8049011a106c038850f030245b406f873b1be62114358824904ca4c341f5822b07ca09048d840db8f0a4eac405408b88e211e405491ba803303dc8db80190116036c07a80fb09be1c8c232843f24ad03ee07f913301f600648da808b2376050482183c902f903d607b91b701fe44cc00c91b5011646ec06d850f0cee1bbc080925708de050482183c90972006404580f501fe44cc06d80f7236e495c391849101f61ff43af84e10a3d040607b91b70032022c07a80db06d23b2c50940ff81ee46dc7a48f4b023200e407f810124b5046609380f7236e006404580f501b63d247a581192086015c09284df0e4611942f9860126310466045811882fb03d43cf914f217504b602382a481ef00648da808b237603d406d850f078604b422484df08ca040407b913308ea5064399823107fa512413f91bc81ef036c0968019011611248da91bb078603d428780a51bf245b48aa81412086011c07180830ce619dc36f86b519be1cec1f680f6825b03d40c690bb02fa04b4899417d811646ec00c91b5078611d4400808b024e05f405280f5031a42ec9ad859b0746036c7a48f4b249e125a0c6c08b237600648da83c3074603d406d850f031a44cc23a8801092e140c763916d03ee45520bec0a501ea083485d83a3011646ec06d850f031a44cc23a817d114245b40fb874f22a907de4eb873a831b022c8dd8019236a0f0c07a814120861e7c33893010f0a46f493a838682fb03d404591bb003246d41e180db0a1e11d4591870724ba1bbca2484b922aa1d7c07ec0fd0ff900660be91b7031a006434b418d84b205f60fb846301ea063489c401981ea02940fb84112176036c04591bb0a1e10541ad827520860504899847522da0eb406f80190e0e20e40be925d0d6a45549a681b91d8e0c840d091b284eb03d405281f7082242ec04591bb01b609d42388519237909668db808b23760f1c14941f783ee46dc04591bb2582410c1e3808b2582410c07a8257217607dc8db806523761e7c338867704621ad437782590892049407d80fd2266455423a944884b3022c8dd80f501b6143ca0c84b7226611c407d91bd1c320dc48aa41f7831a022c07a80db1c723e6c89c845d03ee1084a34858083ef01940528f4b0dd63e3c216418d86be040407f8f491e96496a045c0f501b63d247a5808b031a07dc8da806508c20d7c89c878f1b6203fc27085970bba0eec2958c7683ef036c0a79043031a42ec02080dd0a1e146c8b691bd03ee46e411a915504b2242c07a8ec703420d1c8d9425981ba01041f7806b0d661ac4357934327023d644aa8289116108d60be823483ef036c04584c30d49063605280db01ea3d247a5935b041a166c6a3408ba36e036c07a814f0a3645b48de818d236a11840a284cd226611e404589ce831b036c8b6851b237a053c82180e3236e0f140238083091619c207ac259236a07dc85d916d01b6138c0bc850f014a3d247a580f52086011c07181b30d664d0c04183c9141a46ec216840f1a8d03d60fb90bb031a455402e817901b602947a48f4b029e46ec0a0913301ea02e41bb842c81eb03d42878f491e960ffc20791b9249e46f42698473082e13ea12cc1f7217645b402e817901b60294205848104b20a4e960904284b3143c07181b30d661ad49a182590276462212cc79708163d247a5825504b246c445087c083ef45b41c2904303ee46d403280db1e923d2c14991bb08c2351c2048549072d0a4e06e81790a1e02941d48481236e0f1c3cf82930ced120671c8f9b0dd600b421643a9808203747a48f4b07da1024051924f0d0246f435a9278803306cc23a80190d5d0e160fb838523690e6613691be83ef036c02681790a1e45b40fb8df2870f455406d850f07921e7c33b86b506e31cec8b642938d6a06ca0c7c50f0d6a06cc8b6415b8f3e0374655412d81f6453a095c26501b100669808231075a0064095411980f6056a07bc20d2175036e8b6812d0526053c07b80db0232284c26281452266495c8db8fb1100211e47bd91bc82d70ffc85d412d8526053c82180e3025a064c7a48f4b02d504b60c780f7236a0a4c0a79043008e05e406d80a5217620ac09680a30cfe4d0c3cf8fb106e215dc21583a109d2104a0c7cf491e96063c0b5ca0d06e104b605283ed07de0ab41a78a6f2371036e14980f7236a0464267846f029e05148b690432266038c02380db010605ac3388231025a51241609155070e05e40c690bb03ee1d821c3c7d71725036e1b88293023245b40a784cf01ee02947a48f4b1f62120c2e9842b01b646f48df80ff083e09b4604904301c61ff48a786a7217505ae02380e308de029404186710ce608c436f8f93003205ac1c34371814a10ba149d1bb02320a4c6ba830d06a633da149c2931ede0e62149d1bd1ede18b48dd80f7236a45b42888371052615dc1df91b686e303dc8da86bd20860f24372425387ba05ae1f6842a81ef02940328371236e03dc0b591bb075246f42388252875305ac07b83998a16069c6b8416b82d61024203818882d7046407b84cf01f33c0c1cb40f7814a0e640a7842b0732))))) (q (q (q (ReplayFast.packedGroup 6 0x10e05191b9000a006487d80a500d6010c07180830ce204ac7ac40b9803243ec0bc818504ae42ea002d1bd0172028c8dc8005082a46dc20c91bf01b6124448840db80320562005c0e92175001600591bf017246ec00281092086036c96091b481b7002c8df80b9237600140849043237a0f0c8db92b7122242ec237849101ea44ca002c0052366028c8dc8093003243ec06d90430086038c135815a81b7002c8df8005236602e48de8019014a030409680db04e203ec53f412d817246f403891b700da44cc24891bb003243ec6ec9257236a440c227889681f7069c0ac40db800a46cc05191b901261c4c35780ff003243ec0c280fa801700148d980a32372024c00c90fb04f2002c8da80db2176012406f812d0526056e0358750825b006487d80db2176061406f800b236a00148d98279017246ec8de80a32372024c096904300d60f1c9ab91b706ca3764899412d81b642ec00c90fb01be002c8da8005236609e405c91bd014646e404981591bb246dc03893ff27021a7412c88a481b7002c8da91bd014a3d247a587970816021c927842a801700148d98279017246ec05191b90126006487d844f002e410c06d800b01fe03a61f787ee81b7028c8dc8093017246ec00291b304f2005c821801921f64adc85d80df07de0316a4093fe802f01ac1e480e325a604b2002c0b90032057400c90fb017246ec00b91b5089e46f405191b9014a00148df8555165242ec04b83ef0fde03cc8aa4005802e46f40d480a51ca6028c8dc91b10b0a46d400c90fb014a3d247a5869d231206fc77d878d0dae42ec062800507da10ac074842c802f0a4c8de81a9014a394c8d880b92376028c8dc8093003243ec0718017078e04248db91bf1c723764139846f140a44ca00bc01921f6010c8de81a9014a394c8d882a50ce64e0400b90bb030a1cd200bc673046619c49d8801921f6010c0d480a51ca646c405191b9012a1e5c12b8b29192e09240bc91bf0f02099411b8239002e0baa05cc0b9237a028c8dc942f236e10540388093003243ec052851b085610bc1f680db1f62174c8df80e704da4ffc9c088a701ff4adc85d40dba37a146c052842b085e101c7a48f4b141902e605c91bc8183037c0718809217502e69fe942f236e028c8dc801921f611bc24292e301fe44ca054c577099d028e0b580db217645b400c90fb030a03048da8051014602e41f680a920863ec40ad416ba2da036c85d801921f6037c05180a50d4a11bc244822b22661a6c06393810a1e05f4215411980da040603591330292410a06dc11901b503fe92f8b0e81d31e841bb80e881b745b4051926b0171030610680a381460d9c0c68fe72175028e0c690bb01460154052820701fe46f48dd91b7003243ec060915501e605e406d8100814703fc8de83d32086028c071916c81ff03fc0c6816a82331014201818881ff45fc3ac91b5031a42ec05280b702f245b400c90fb237603048aa80f310161a5408c81a701fd03060c690bb014a0ffc0608179231903060c690bb031e46f41ff91bb22da0f94288801921f60d541b08367236a46dc22783c308e203020c7c3ff03460f9401c92b8831b46ec00c90fb009245b406f8185031e46f40c69155248a46d422792dd22660ce42878e44831b45b40c791bd003243ec0c291bb01fe069c08c8695031904663598118831f006487d80492376037c0c28511150206cc1f692450d6646d49a9878524d646da051c0a32371037600c90fb033e07348b640a3814a028c2158f491e960fea051d043014a0374051823e81bb143c8dd801921f6010c8da83c9089e020c338867726021bbc3c284b7236e11bc35240a3a086028c8c480a50b9e10842e99435237e0394136813b0cf21b849b082a32176092451940a3814a3d247a5854b0146175412086468147152c033801901460e5c51a88931c92131c2c040a3803243ec1f6840b2176028c0c2916c8147037400c90fb0086028c0c7868084b309448c44241880e10ac26f83968457006487d846f091203da106c20d07f202e48b6420d87421a9400c80a507f208fc21585731eda0e5a0b4c7871bf1044e00c90fb030a0124052913301e203d423781130d2a04540b483ed114e070c33d84a30df6448c39c81f7a1e246da0b4d13301ea006487d8169236a0fbc0e1850f054105a62379133003238e40ac91b723ca43a2089c01921f6061406f80a50cfe1acc45381b307da4e9207ac01921f603c40c28049161e1a6c92e8233050e044a054c3ed003243ec1e983f907fe05f48da90bb0cfe1a049c0808d01be4cd435a80a922aa03d40a486a5226611bc58740a9803243ec25080f30e7605a49b89449015103d600c90fb01ea068c3e4846f090a03de587913281eb46dc038801921f602948de88a101164ffc58782652266067c53740b9a36e02947a48f4b01ea07dc82191e5085a10ac8de80f72176015405c83770f4107de00c90fb01c6083433b86b503ee05e40c291c721750836071801921f6010c03d8b6101063ec41b08ded286903d68db801921f603d4821804301c608343599343010649147d8420da36e03d482180e3003243ec8aa817b03ef02949d281b281eb455400c80a523ca10ac8de851d01ea42ec02a8197016d063600c90fb02f603cc8dd880b020105f600c90fb07da0ffc45390ba823302945378119237e) (q (ReplayFast.packedGroup 6 0x2dbc08989090b0a414452084d9208e152c0379069108a05e40264113812641dc6ce88cb1bea372c42284d306f62bf40bc902128ce22f46fc84a1092d02a607280e72059010605d80a925c2174c04680e5008102360468417083e486a046d2190832487a020c1130c0e1084041868700e64b8404680a90a1e02ec2a585d30082011c10e408d811a024c04790d522be3d0c0e781910fb9044e2878421017601cc2a580a925c2174c020854501061a1c08485730af2164430381151482226c4b2802d1e86044c16a82cd05ae180c38a8d4702ad0456023806b239645c48e8809304da39042b88a2d0d5e05e44858f430522389485f404180d6482c907917d2422024c20b80e704da39042b886af02f2242c7a1834721a247f48f38041263608748e140fd8d5e0c4448540a9a5c21084039808320e640b407380a90d0e15cc2bc851d03d501367a1804c8153020c81680bb20ee152c83481090842143c28f842709c64584026cfef009a02a411a900501fa4082089d0cb23de22fc8f991d523ce105c79c410981761a82080c31517a903fe4dc89a507ae2612041c69d0af2174c05d853b0be200b42c8857301e617f487992c12492015c3828023084201cc2e492b701fe054c0ba94250fe6020a07fc42100e6172405d817501fe303c4b191fa81f7461c1a392068177108428c83e7084e3e3c2c885790c0e17dc044802d0a7606a42e280fb017503fe5aa8307030616bc5ff40fb8db6394c7c240f7801e3052079c3bb249603ca07ad04f044a4642079c36b0a9903a665e919c81bf467c11290608107264c4ce89850106222206ec22320a9036e3da8a3881b3181c2e340c5a8a2277c4e081e9140503069658a73163a078c5f540bf893e013c0d7801e81730e246ae40698b4201a2043c0eb010d02962a1935481472d2410289f681333d845fe92b30f261c940518099176a2e44259865906f62e8c12387fe81472f9c811809fa622027204cc7ff17fa4acc3cd8741013e02645ef84ab2509027e9458bc4813302646d2928b0ffd026604c8bfd0c1a027c5f3902300ee35a40c1409f8ffe026403988371ec2137c78b81ef099102663ff809917f9005692a801481334acc3c992d90eae18340c1809917ce210c23f87428133091c7b240978b424daa045c2050009020e4ce83ab12ed010e08789a88017002c53b4035a15a418200cc9eb03ca2a3a00bd0f5044a4002005c5a70b4229d2002d16d002e00d404f91b5000a028c8dc801921f6002c02190bb01be0fbc45380a90cfe19ec27693351eb22c3c0804043802e00d404f8005014646e400c90fb011646dc06083e301064cd4021408b802e00d405191b9000a105c04980a51e923d2c04b8489045644cc92e806d017e0932041c035003243ec04f91b500a2028c8dc80c107c64d4c9a180828017002c00b8035014646e404f91b506b2006487d8051000a105c05c90bb018a46dc06083e301164d4c9a1867d07ba0dec041c08325c6026482140c5814646e420b801921f602947a48f4b012e11bc244822b22661a6c3a6867d0a1e094a05cc35907de229c91d83dc812f495c01380870f4a021c21593fb016d021e20780871d75022e01a80a32372001420b809300e203049ff400b803243ec04f91b500a2001405191b900164554079817b09a602e408a400b8182002c00b808b2266052404b40a987de070a04bc50f006a028c8dc8005082e024c821806b0ae205e46fc408b8016143c01a801921f6027c8da8051014646e40028417012603c419c8c1102f211bc23c91b724ae00e40ba400b814a002c21740439f62052404580f68017027c8da80a32372006487d800b033e0ab489980f101d242ec05f801921f603c403683ed006a028c8dc809f236a0d640028417012630449ff846f08f219f48db83dd24ae13b427b87a31b6d002e00b8035003243ec04f91b500a2028c8dc8005082e024c021800b012e42ec05f80c5208601ac9ab9343266a020c7d8822b01520efa062c09701fd02fe0718808812f005c01a809f236a028c8dc8005082e024c00c90fb01be0fbc08c80c4801746d405191b9003243ec052817102de113401180ef016e002a021c097017e005c01a801921f6027c8da8051014646e4002841701260294821806b01c628b402193571f624cd4115842b24ae413495f9434817f057c00b80a323724adc85d81490225005e01a80a32372027c8da8005082e024c00c90fb014a3d247a591bb002e410c05f9155012e036c0cf80d901ba0d3c35e889d02d103768dd809f236a028c8dc801921f6001405f91550126105c01a80172086036c6fc92b71c4102fe079817b09a6202c05cc7eb0ef900d605280b908de00d482181f70133022c002403580f602e4237809f1e923d2c01a8fb1077e15942b491bf263209e413991b30bea46c201ac09f00f602e42378265003246d400280a5013246dc92b803501b203740aa4099803243ec02880bf010619c41fe809881bb028c8dc819f2526037205cc0b9013344cc052826b04ce09b48d991b1237e026458640b9803243ec58780b9208603d407f40b9a4ba19dc99a86b3017e006487d80a516c202e4217850f051a06e205cc5d30731027e00c87cf2582027c96e9154813f410c071801921f601ac05c80a32372001420b809309a60b143be86ab013e0934357828d0361) (ReplayFast.packedGroup 6 0xadc2fd8531019e220a05cc43d09ca166c05c8ea91eed018630485fb08be008425e8461033a018432382b510690186131859b0321008615a812f00ca019c03081230042191425e819d032104be21e859b016241c40974021804e008421e891b0c8a048c23441cd82be3fa20e1c35f0f1506463af861a827b039413492670369036601180371e2500c601c8031006e1f7c0c8926f11e2070c09e8445056e00dc79780d88387008c01880370386003c5774191806e00c401c87df03be073409ec14d02a204f431590d9088a0adc01c803711e218cc0c88efc839b07340e740d981b21a420e7c13d0cb618ac58290d8839b0adc01b8031007211140118651029e181c1a180d90b51070e303838b0a8e0e920dfd1e3068e45e20dcc2471fd106ce74c8e9b0c8d06be624861f1bc9067e0e58adc82e311bc4d084f302e10336066842e82bf0bd40af4191a4d22b2c1b6410b872e0e74030810a8147028c5f7418f887a0f5475140b5816a0f0405b417b860e32a200cc17b00322efa0bdc1e702f50636155861d25221bfc94f82cb0ab610c409384fc831310242144181895212720bec3150add057e2a8863a81e72d0c0878930817703cc05d817d01e602ec0af86a103520d420bec50d0d4105d60db836c82bf03cc05d87cb1fd102ee05d815f094e41b20afc0bb02ea160a05dc0bb06a60bbc19f853c817702ec3fa80bb094e400a05dc0f3094201043168953121e0d2430685a1017503ce29380f3095603fa00ac38906de0e3c2cb8121002903ce079833f094205f407d8ddb11660c4c18a8aff1332057c428417d896a20020bdc1e31601057e220843f0e6e057a079c4a102f60bbc0c0817d09ce03cc4284181823e05f680684ab0fe905ee49484ac82eb0c1c1868c6682e313b44d3416ba0de1ca20b4c8430305058e2b6889a82bf1b24039415b864e4e620acc613274104562f88114825b02645fd4045808a2212095c4a7064904662218b0a822f054c47b41158bd220b2089c4e31fb2248a084c1b7022d04065c58c8281ff03ec07ec307011503ee04d8be101fa447c04e8bd9201a026c07d802d17bd03f6988911e8137447c07d8bdf13de2f8c5c480ff17b618546f78bbd0af22f6407e809b1c2e2e742f781d281ff03ec2bb8bde81f7060c5f185a101f62f6429280ff02022e7207fc01b17c603ec07f8bd881f7173c07d801a82031d145c440fd96620e045de90170799026e2918fcd0eaa1bfc04d84c1166220145a040fb8116401c123842881e71a0c0cb408b81f6022c6628b5b062a251400d824701e5022e04580fb16b60c54016894481f732fc5ad80fd0116331c80680fb021a182c78440fb99924acc3c980fb03a903fe034900c81fb03f40458cc681fb32fc6408c9106fa2d6c66492b30f261d5c07d854081e7173c214408b811603ca07dc1e7141d03de27280f681e72d6c1868c6a81ab079c777408b941e0bd46f780d50606329c2658c8116622d6c0798cc12622302c378808a81e715d43b68cbe81ab0bd450782f10db2302c660820511ae001205ece8d00e502ee78c8ede8137360487f8afa809b241c48b40418106203c0418421009a04242b9804106160c5404d8b5f0f2647c2019c0330042397a04dc71d20063d544358b5906f64a22041c5790059010602681090ae615e4210802d008225ec4c6898b13622652020c579005a10840268041021215cc05d80830e561e6c95989b5143a4a92041c08301360dec4bc896f136225ca04dc3a3130e25ac46c898109660eac952897d0f321c7c29086d5124d020e04d80bd010625fc621896a817b287463c409b92e6310c4d140838a5216bc041896f09664a94581879325b2162417c894281070f5c04d404d821215cc2bc84210b9201340168083137226144bb8993134a03fc1bd809ba3ae1dcc3909288810715e402684210ae604242e4808301aa1c0404d8dad14aa2b8c622409b817a0bf41bd83d7147a026c61940bd820216bc29483d723ae1cfc05e877303020fd206ac5790ae601041d181090176035436a8bb281ab15e42b985c9009a108405485af0a5203546b68b6f02c61cfa06ac5790ae601042e480bb07460eac36a87e6817b0f5c3e68f4723ad02a606a8182811b16bc29087ad2209020e08484210af236346c884350ae617240268d9d0b5e14a45238615174a020c61c8205055638da041c579084201042b98d4b0b7a0e8c05d86d4809b15e401689bd062a2ffa020c0410ae60e840848579010602ec21085910c0e109c1df80f30776151401d8039004e110c01680b7017a351c91f87fd02ae124c7cf40418176108402083e70ba60232020c5d3009a01ac04180a925c201042b98579017610842e780fb230246148c3809315ca09b4112822327b645a48b886f70cde29048bd91730c9216fa07dc04d25c201042b985790176108407d921915ca089411191ab239e47cc337889b05de48141a38c1881f70134035808301524b8408484210af201042b985c90a1e03ec90d826d01fa472c1118a550ff628f453e8a4706f62bf412685af09fd03f60358a4123b61f045ab86b52686242c09d8347234e19bc90040fb80d6143c0498ae5044a088c07e91ad23a247d4337889b05de03ec60c40fd84da390407e8570809b020c05492e1008204242b9857901761084287902d20ee41e4839826d0126))) (q (ReplayFast.packedGroup 6 0xc2007c0f701061664303800f113a0bbc1a640f780821664215835101d64c22041c35101ee09f49818082820724745a640838106211c07b80410b32181c3bb854d0bee227456640838106152c30740f78b32192c12f808301ee2a8c8b040f78b32097c303800f1139014e0bd8bc0801303dc004837901ee0c1c07b8053020615cc004824f0f261c943cd84e9048e165c303862d06261b1c2838ab908a649c465d810d06e61f441f981f30115040e07b830702060c349888c62820703dc1278793060e0024392830d02ca15cc0814165860e05941278793060e1c940c8931118c106461bd8bd108a1059612787990cd2328c9b48c9c8207327c65682b30669014e00480f7049e1e4c3928103060e230c801913706f6014a081c00901ee093c3c987250f360c1c5d0800f200644dc3fa88ef08a6022c3e88a1080a7400c89b92730fe900260298ba101ee0c1c02981030012137c04583150fea32244a14103849e1e4c3748ea910be21cc4318857105e13dc44040098a5602f40f7805303be03dc314824f0f261b8c3f881030bf60024127830701761e643658165044e07fc12783070f220c544a0894308fa25420b2c31511a5014e0b2852b017a00ce019854b00a5040e29586070c52354c081860282cb03dc2b9824f060e1e44918831303222ae45618ac50b6a32ea081c6010552205c23540f78ae6026407b810316fe0a744fd4103830615cc04c87ed049d03de137852b020602f40ef824f0f3219a436587930dd21e4413884df04ae305407b8183001208b45e4883f13f62e549f58b67174e184411385a308760f5c91a8269038e0a7c0b2871d07e20dd41bf823884af02ec12b8097030509c62568270837306e43dd42758a2e03ea081c1030c5a353c138c0fb049e1e6c3a093850a2603ea137c573013109ae3cc866910b5040e12787930e4a010408183190b0609bc04c8183209209aa137c1030b060c6430384e10b2e191c0208099001e060c82482568207040c0208099049e1e4491887930e4a09ac1388b9904de2e6a138c24f0f261c94081826b008202643c8923104e22ea45dd85830f062002138c26f0bc22eaa137c5b5030509ae5e48bb9174e0acc5ca425983064da47f9410380820264081826104ae096427b8a91052a27b212cc041013227ac14a8a8e84af244c54f410380820264303824f0f261ba412b8bc913f64fac91183d3052a022454f84230205095e0208099049e1e4491893750305094e25a8b30849f4c449598ff283e74fec0cb8ebd03e5023e0478570808b023c0224079811e01e2126c08f06b909060478844847f023c2ed421d811e0872008c08f002108f60478a2c803b023c00e4239811e1c5a0e0c08f038108de04787b8846b023c22d4233811e3b5a115c08f0d1d0846047824c841b023c9ff4207811e1c4a0fbc08f26ad07ae047932283c7023c96b40fd81fa3e2a068c0d1042d0776170837d0c5d074e0c883b8839f2f4c1838cb88333446488a419186261c6a06ac20501aa079c2ae413984a2093c79440fd80523a62024c1850bbe012418784f88143061433d86af1de1026e04780f1161e304434d933527021acc050828b0361024e9f78f40812302cc710408f8136023c95980fc811f02440478793032204e2047c7930dd2023c0498199060e026c316812d00821e4c18380fb0dd2023c049884109b620a20ccc87710fe010404584db10c102463c9809103234b64732819881230644048818283231e4c09c83070fc6064414a880283230c1c38e8191062a1f0a0c8c2471cd22152048c0fd0136024c048858a8137026c0c841c387fe1d9a0cccd6b10e106464278819060a205209cc867060e20c207ec19110fd026e04d8139099a057a04dc09b027203f4414830710c103f60af84cb1bde03f4183819881fb03f439e87310e4e209c40e8821087613b498e826f1181066607e873d0e621c9c42c885d10a610d4276931d04de219c2ba883281fb023c0498e51244a228a04dc8c501fa026a0c8c307108104e641d830710f104be5b5830516a5048e183830d18c5046648a83130492006c1848b5909de18349578b5081730cc463f405b9ed230543274031a80a098a010c031012a008421e878b097e3a1c02d83b7017218fc1b6882508ca4c2c20584ba81731e2c1db862b087a18240e8882311520d8c234405b8f16182456383bb0c7e4932018c031097e04e4010862b087a182475184650c8a18fc408825d023207643ef403180621e2c25f8139012a224c9e58a3506be1f7c01e805b02ad00c625f8139087a166c4038a5f0722204404a80210c5610f4230849b27e60d7c1dd839b00620db412e827d104a06a44474031887a18240188476812b008404a8e2d027212fc2964095897e18fc2fb8c05001e1664010843d08ce11943ac8089012a0b4c16893f3104a06a4770930b042239543fb823d03de077204ac343258e4942010c4d1004101860418fe8804317fc01080950b3230140308723056a4a2c3c580b90ae6227c4418e051fd102e62bf83b71dc2397204ad28b0129018601082b500c1025601082b7056a17ec315843d0c1212fc4038c2508ca066432288d080c313942cd8da11e75008615b82b50042018404a80b880c30ad40308f750f61018601082b5056e018405cc1c30079018609182b5056e018405c8a348247) (q (ReplayFast.packedGroup 6 0x1c4080823d0006012424a80e306e60e5c1fc840b07da10846a78fbb1f8e39f420d835b02820f641048119049e1d6c3c9867b0eae1bec7e883de81c712341e483c71f49012600186430a3e0122069c6070c120e5c7d586d314463d6a024c003047a04040ae80710c0e182402480e31f56034c36983d91eb60e04111866681a7112c03880030092174c0ae823d01a6181c302908e81c704042f286050c1217ac1e48d4f051a038c24c40d38202173c2f285eb24ae0eec24c854f0ada034c1e4828d01c7050c74f40d381ca01ac3028fab1eb63f5c023823f1f3a0b4c17b834112b5012600180710c0e18241cb840b24960d7c4b486a90216028400882851cfa3a940248f1a80233cf41468e8e80071824303801102ba17ac2f2860508960e5c21087b706be1aa4205924b0f1e00940858151048a04e40388891099e11bc0a580e507da028404084550ce2395c0018231161d02862b6828a8023057411e807108960044050842101a604041e28f150c0e1814304857d05b215b43ce40d38ba604041e2842101c6109c287806b01a63f0c136841f02a201140478ea11e6e05e40c291611ced034e3038605020218243f2804703ee107c20b8fcf01a6288c7b141f7843a097c13682671ec607dc7bc425f8a1e01ac303808f02f2097c3af41f78ada2902050c10100e2112c0ae823d0022190c30385e50c0a18242f587b7099e052c237815103ee02843f2834f085603ac0ce875f01c6011c303860910f60b640fa822304923a4c75c8e670fb203c40c2830d14f507de0358eb11d1603942e98b0f1e424cd4136841f03ed02860ae86050c120544267846f0bd617943db814b00e2112c11e80e301423a142e98eab04da107c0228233046a3a3c16081631d25028611e86050c12133c237815d029601c4225806b01422d84338934304622c3c2e982a51db102860ae85eb0bca181430487b7029601c430380a1044615f42b68eb881430fb43028609099e11bc0ae85eb0bca1edc03886430c822c3c34d93352702229c05084130446034c73340a187fe08f403880e300d6181c30282230142299c14540a18c0e50040cf8f451eae105c5ab40118c0e18143048f1100220fb421084cf029611bc0a88ec51d3e2c3c34d925d270219dc453813b07d239cc799819f1e9d004678880e50c0a182400884cf029610ac23781511d8a03ac74f8e7311222c3c11880a080230044138841724d63ea2138c01104e2174c7d9427f82a23a7a138c0e50c0e09b40228f3304bf0b24261925680233c440358fa50ba6106c7d98011266a052c762847902a22c3c74f423d82ba01c4225823d1daa097c0a58fd284bf040403886070c120f241e38faf1f7e0e5c20589f5160a0fb473f8f3f05160c0211ec1010c0e179430286090bd6049c11e8fd309320f241548d4e847b049c3038605047a088c2be8f5f0ada3efc1d382b2847b174c7ed826d01ca04042e7860504be3ebc02383c5047a0a4c7df841906823f2c1d086a501a6153c2378f5f116e170a12fc26d0c0e18241cb83f908163f2c12f8e7e82bb3c2c7c6827100e2112c30386090202057413f8421072e3e041e28f8309121b4c511800484ff0404072806b0c86181c30286090c82133c0a28489026e51dc0d98f83078a3e041cb83f907da09fc6f38f87114e09947ac867a82bb040403886070c123e2c1e483c71f023e0c032815c851b1814304828c854f1294014429381ca0a9a138c29300e2112c7c6846f1d7e174c7c8826d083e01ac07282070ce2084492e86430c8204ec58782351e5a06cc13880048567181c30286090202133c1e282a988420e5c7d7429380e2112c30286090526353c22580710526181430484cf1f150a4e1a986070c1210841cb81010bca17b43028f81078a2ebc7c186d305d200aa038c6430bca181430485eb052601c472384990a3e353a038ce4b05260aa470f86050c12133c1598e3f08f201c2159c6090896181426784210c0e0e5c71d8baf020212841d182b30fd22d1a154c2930552392a159c24f0e220f3a154c46f1c3e38d4036844b02a2389c70d8b0f266a174c72782a5883e0042038ce3f083601c422586070c0a182421083971c4e38ec1ab85d31c9e0044150d3530e120ed2149ce350c861814304814b0286391c28f8e1b051b00a42378d4e81e703cc61f428b851638ac1118f248517089462f40678c0e19040e58066827304e4731824b1cd50a260a18e34850f3a4c0258002850b0404304812f1bfd019e66881f48063019c30386090c8207d41648e29073e102c018427f9f02102c737427180c64efa137cce519c2168466e41418c0e1814104833f07b103f62378141091203f212fc4190d250196032878e84a71924060422f829e4adc60741019f423b4c08040e981d2467a080c101045e44da080d42502020cfc12787930eae2e546c28253108508be1178101284a0cfc12787930eae231c7e883730c1a1e6433492d91b6611fc0ee9369066a293c2fc85e6845f0404a1288c70a4a18341178e008203231ca128db302023e84007833502fe4fb2129c1e71c0104be25982528247048c097425796e60bfc588423981e208da0f9c8a900ed042e354810a838f10843af4191813a0cca0bdc09d157d05c6786891882cb05c44d0888d133d033e067850a81ef003c03040b7849e2c4a041c025016e) (ReplayFast.packedGroup 6 0x19404e804b1b92040402c806790de00ea02cc05900ca0274373406580960274643810100b201940f98071025e019a038cecf0d99019e0808059252e1e4c3928065013a01246c98b310dba00ea032c62d016604741f0858080b3064402c805d09c6012c04e8065021a38846a08197015a0d4418c8e4d24660c1c66685af010e10b4665825d01b24baa032c19100b24acc3c986e300ba012c04e8307181a2254888405d8006138c2cd80911cb602cc29c906b1d7a07e4131405980960274643404b80060274080942b009606440c18b0906ee1a2c0db92b7016600ec1f2868907ae2e7a025c0fb096a2fac024c76f007706647698049007607f2024c305061a2d6201dcc69013e00ea022c60d0c621e4491885ab0f361d0494887990cd21e4c37184b52222174495785170b5a1924279823902b100ee01d81d3008a012c1838048809731a49f5826b2565012663493eb008a08b465b4047a7020832022c00f039d00ee6598307179900c607381e280530e04080401183e207bc2cc8d3b107a1322001c44b0052000c0a6803b020200c42509249028e4adc01f80451cc6004475a8e8f1e02038428782a7030a0ce2022c0290006053432092b70c86067401d82630062181c30281c5038e0a12014c1010062000c0148f8307864b047c04029800603b408080291f021a74022944124ad01167968003006205b4002821f037a128430385e50bda181430486410bd611bc68a80fd1d7e126404283531efa06a4729825d1ece00ac1258b1b07022be2018c0030d3a03b400186430c0e190495b925104c6015c023815300623cf473e80451e35011e32082630c86181c79681b31cde3c2c022c19d291500c60018153006100ee02c8002807309a454c4031829a3a92014c0030c0e1824a3a40038006112c2e786070c0a040401880290792011c02281a70922376492b86d3007600e40138f4f1c5202ec09f82231e6627e453882c103d204f2023c0490062040401483c9089610840234045809200c408080290792128422586070c1210841cb85d31f66039402283bf0d4a495c369854f1f5200ec0ab8f4f1c6210640e08f32808b00c408080290792181c3048049089610841cb8ec50ba63ecc13680e50942179423782ed1f52106411a8233008a3d3c16081631e65012601886090c0a0404014828d0c0e35d41e4844b00920e5c2158e9f01d60c4c56c804b00b9012601881010052179425086090c0a353c2f58003078e012424d828d0792019474f840b249627d4582854f050e0042032c031020200a400183c700920f2422585d30bca128430486051a9e17ac24d846f1aea0c4c56c804b28e63b147d9826d00ba3c441ff80b300ca3ea2024c28d0c1218146a784911d42050c7c140298062112c0148e1f0092108414682891c3501260148e1f0062040400186070c0a18241cb8e3b07861f9471f8491017500a601881010896181c3028609024e012471d80291a9e108405d87e48053112c01884a1024e174c727826d00da179423780290a1e40bc2108e2705da039c7218419046e385412080ef2952388a014c0310052386c2258101024e012471d85d31c9e09b430386050c1235d409787e51c4e0c4c56c804b00ba0ffc0598e4300cb049420c80ef046d017630386410315012e320805d20e1012601884a10896181c2f286050c1217ac1cb84211a9e0a3424d80651c3500c60188e350062391c00186090c0a012c71f851b099e121470f844b0ba6393c20e826d08de054471382391c3500c63038609006201240258fab072e44741af924b07da39f435480a106023cf2025d42f0005012601880030896181c02483ed0842019c03883a107fe153c2b68e7d1eb6088c0258f3d03ea092422a4071800600c422580490842019c03884911da211bc2e98fd704da10941f680e50c0e18147e383590afa1064001844b0b9e153c2b686ad1eb616141078f73115a3e72038c44b0006108428240678c0a182424184ce809304040728003006201ac275844b0bca50bc0698f1b0ba611bc2488fd71da209b4024850f205e0bb47e384191c2a08dc04786c31df1012630386050c1201243f240318202000c27586070c0a1824018839701c6011c3f2851b0093444c47240478202181c304839701c6000c22586051f4a146c2e98f11099e3ecc237848504da107476282371f0203c413f40318202000c22585cf0c86181c30286090c820fb41c1803101c601241e2851b0ba6133c7e1848504da3b240238f37044a2a6473b83ff1f6e10640f58f14808f0f1422585d31f8609b4212804701c6000c2e786070c1201c4111806703ea22a47c18f5318b2325c12482010ffa067c5678f151f2e255c73b407181ca011c30380810cf21b8465a82a280cf088c0338f528093040407186090006112c3028fa50a3603942e984cf1f6611bc242826d083a3b1470a80491dd9019e13d806680933914001403187da181c3048049081639dc0188455049209440fd8f36806308940188f368093112c21080490896174c20580e507f2000c3028609099e1214237860711e213ac28488250186035c038810b0c0e1814320803104c6090c8c981c5009e4cb4060410b86b61054303860505420f8a038cfcf1d9a3bd4136841d1c290126001844b0bca17ac2108505276a126a001c44b0c0e179430286090bd6)))) (q (q (ReplayFast.packedGroup 6 0xc401585731ec900ae020802d009600ac02c80b70f220324592923100c232345904061852a1684560815b155100ae025802b0062091c0be88e6809700ac0208013006200b4025800f048e1ffc038880e8097016405b87990f221c7c9488077013201840258aad0d322cba04ccb2716562aac4328ac280ef01dc184829519b501de05b87990e3e018479a8309013900ae020800d00260d0401680590055012e5648521154100ae05b879b0e821e64334804b060e022c01584b1062a02ac03b8869013102ae6098875015501de3cc86690b3e01dc64940ab816e1e6c3a087990cd21c7c04c80ab00f24f7a055c59f013b1484671409980f23352025c62d016e1e64334804a80ef1e6433485d10406169c4664071a0f62fb40814061852a41ec628404180260bbc020404b825a060c2e8936917e501061a980128057412c32685d08027004c03080308027408c015824f0f3219a412c802b049e1e643348ff326d23ba2006c013001a163c006805d1fe5004e65d800d80620034020804b0026203a025c7f90131004e1168fe9001b00c4020800d00ba408c02e817f0dd9003600692b30f3219a4016829526d21972006c03100823ab404c4001835a4acc3cc86cb00260c5418583290de6505435d821100de01ac000800d03da089a018c04b2622004c6bc402d802601dc1d8807702ce0274038850f0c5a0404016812f076601c403b86350f321e6c3348741060e1f8450d83130ba2145c28984f50b5a0c34018409d82f201dc038862d0202004425a824f0f321e6c3348741060e1f8401683b3061a01e203bc0770c5a1f5401683b313f64acc3cc866926d24f5a03bc01313e101c6a06807101f6270c4f0805d057d01c6a0683071386059c02e808a802701c40ef80ab0dda0cfc12787930eae004c9fa810080e30cfc12787930eae004c2a0837d0201004e05c809d049e1e4c3ab801300ee077c42180708227024c2f340b98026048a055c01300ed01c66b58c92802701c41838071067e093c3c980b9021a07540f380130226008450580ab0172043419f8071049e1e4c29281d500761e44308843b024d02ae038833f049e1e4c05c810d0156075205cc33f049e1e4c03887570172079c08c80710172079c089844d142a149403881e7067e004c0108a0b086201c419f824f0f221844093c2bb0cbd02e6009833f049e1e4c0388113024e1d5c05c412789ca02cc0ce80b30b3604340ea81df04c504661b98fd11429044e19f824f0f261c94080803b120201c496c875700263274651860d08fe24fa05cc843101d02ae0f38a148113208c61b4071867e093c3c992d90eae004c2cd818302d2077c0898119024e192c3bb80ab045239641e9840d00e202e40444127867e060c009859b013236ac127818300261e4c3ab8fd106e605a40ef92d90a4a16343df4119867e093c3c9875702d2077c96c8183002614947e883730b1a3fa2089cf750027004c7fc865d00271eec04e824f0f261d5c29b884301821eec04e824f0f261d5c42181df124201dc00984210231004e01d87bb013a093c3c98757108624843c892310dd214dca2d830b093e044c07f830723a642944df8f8905f6004c40f8586822724843dd809d049e1e4c3ab884303be108403b40ad9bfa15e470140a786f60402049c05d0c7a18fc01d809318a60974988835106a6393441283e7032e05343a940938c7e01740bc834126220d444098401104a02cc12a83e701261954335868d0d124c7c9d6806f1eb20cba049c63f1e2e492202eced30226024c02e80a7175e4c4402540a78126044c02e83971da602b42c04093801e091c04980a7085902b6056868b256e1a1208fc4a5020100ce01981f8823b164c00e40e188de4b0495b80ed24a2465c85a8057028e038487b912f22ce10ac28780c6823715dc2144111a3d647a4269915881fb03f44e9410ba07a23b207ec30f144903de8d1825121a1000e00185d681df000c2e040e38006075a06cc0032069034e00185348187000c19640bd80064962056c00306ed0286001874a813f000c98c40978006511a048c0032889023e0018e5a810f000ca0e408580061be2040c00303b101ce00187dc80e3000c50640338006074200dc0030c0500564a8930512910046008801b009600cc161801480cf4ddc2ee40338096004400d836f02a20d4c015401d8006191a008c01b003a012c0198011174100ce02c84288037012c00e80330036139c00e811f1e2e065c57782828037012c08087bd048e32ec033801a803b012c039801d00e202f4754811a80e3012c039801d048e0164316810100e2066c09786350f26141c3cd87410f3219a4387872508a2176465d801b1eca4abc15e85d107960ac42d680e7049901c600180730b2e4fec2fc85ef0bee17ec14084d480cb4acc4678630803b012c039801d0d9e019200ec04b00e6040400e84b300b218b42cb88c906e618d43c9872527ca00ea022c315030e09d200ec101009601cc00e812f04c223ca00ec0590c5a00744c8812c803b012c08080590c5a01cc2cb88c906e6007404b90b1177100760c1898f18ba18c43c892910f321c3c3c9872500e612cc18a89b7126a26ec471831305564c9c13089ad24e2114422c8045087210dc08883d103c2088400e40659936016602580590c5a00b45d0405981ee012e19f8d7902f6) (q (ReplayFast.packedGroup 6 0x427a053c4ef014e4e9a052c05d0139026e8f6807f23e90256800807f2215024608c81e7002602da046c039053101269f8842e808b025402284ed0091020e1e8810080ff0f14080407d878e0402036c07d020101a603f810080c30f2408040578786040202ac3ab020100e62548100805712bc08040258a7e00aa009c013010604b2009c02d00760274055805d002500562e8927d08ae1dfa009c0fb00264dcc0368025048e048c00a402582324dcc0368061061601a400a401f81da4b0400380550aee1ae42e992490d3a009402b80a5003e1c1476e842a803f4b0400380550aee1ae42e9869d24920094052815f04324adc0808579003e00e4048808d02be41b404d829124da0e0469b409b96321dac1c091a4811b0234080409182be0eac486808d894a41b201cc1010b9e02341d58039095212944e58b3108420b6407b4039a35248348e690d703b600e2046ca6d13aa29441c084a524d9007e960800700aa15dc35c85d30d3a492401280a50af20244210801f02c215e416c815f01fa057c4e2901b0eaa48c418789cd138227747b588af028e1dd200fc579000e01542bb85d325821ae434e9249004a029404884210a1e057c10c8101003e50fc04d808d015a2ba418981dc811b36ec6df808d187d026e1488af6803f15e400380550aee174c96086b90d3a49240128057014a0244210815f043200fc95b8101018a3fd400f8b01154e2bb456a8b1d1ed608141bd8147239243f485e913522de2a5414d85b9021e026a00fc10125820d141028291003e34041bd918a818b108428792c1000e01542bb86b90ba61a749248025014a057c10c81010af20e0466c80ada492015c95b869d258202b40628a0705222a92062c0c501c102b603d820501aa001445d90fd217a051c543829b226a031c8b7409182be4924012821900ae4adc08086b92582024405680f1140e044c257829115fd044e1488af081e3057c080807b1ed6051c24b8509034606543f980f1095e4072078d11f135624bc06a89a8815b057c9248057256e040496080f11ed6051c24b8509034606543f988db095e237a048d2b702021a7435c92c1015a02444e68a4914b60e04936409182be492402b92b702021a749608f6b028e125c2848825034602440ca87f3093e4df446a40ada492015c95b81010d3a1ae496080ed1456051c05684970a1210ac0d183ed032a1fcc24f91a9235e45ac8c790f9234a44c485b841d06ae04a2056c053003246a48d78553231d029610c92b7020201ec25086390292132c26284cd0226001405280ad00a5029600280a5015b087c62540a58af2173c0938c57015a36e47088181014a0c641a58d36824f049c57b8dc718822cc40f28db50301049e6c0838102d5044e10c81010af2173c0028113024e29e45368a5114c629a2093c10118960eac86591e723ea09b40ed8a988227014c4e68a4914b608541c0855323cd03c646e8a0680ab165402a4091a41247fc8d091c1294a480a003c5d52492001c02ac69d09e1001e02b80550af207d431282c10aee174c35c8de905e6134431d8149000e035c132850b01e20304048903305c60d2c520801f04ae516c18f83da8123035c02b8055004607d418c827d04ae505c04840f1a33243d48969165233a106c0788479046d02460b7822f120605c424f88ff113223ea003c2f30c4a18ec0a48055004a07d410b8fc10e164d1c0488257162e015c02a81a1000e08bc99e4099a2f218e48c14093893603bc1dd4083815601c600780a880cb01942bb80a880cb01942bb800e80cb15dc055400f801e10841a8800f00ba16542138f8501061b42007c09d0126023c089800f013200ec080811900263f443ae87210e564a2403893c900c9048e18580608227044c04e4001800234ca08cc0010cc1040e000826e81ff000480740c9800206ba05dc001075d02e6000859c816f00040e240ab80022df2054c0010ac50276000861a813300045d7409580024d2203cc001195d01de0008bc680e300046c6406d80022e92032c0011b2901860008b6480b300045a5404b80023392024c0011bc901160008e0e8083000464a403180023282016c00117fd00ae0008966802b000448f4013800202a2008c99b021e368a006c00d16420a7456b400d85220a5469e40098522308a000c00d005600c400080110012025407f803b197621bc0804001806223a42c7803b002a0044127879b0e821e4491882c10056004c1a0800d006200b45d08249012a02ec07f90a523a63adc9c48279000100565d08011049e1e44918802b00260034018800f012a05943ca8533060e00544a54011802200ae0068045060e022c022802d0062003400980410056012c02c92b30f3219a49b4802d0062003400980410056011402c800f0f4e012202cc3070096003c1a08ce3062a0c1c3168101272e48bc14f828f0f321e443cd866925221d042d1851703621adc3578173040e0cac0368159109501160168031001a004c020802b009618b40078341025a03ec02c84b10c6a1e4c3cc879b0e4a19a43a09369107e2d343098101255e17442d185170b4a0a7c11582070dfa1abc0d88045025628dc2804059801a00c4015862d0026003c096804100962ee43f68064809735540078c5d0c621e6c3a087990cd2060c1a08307062a4f7c045886d00f100ae1fb8cbb02fe) (ReplayFast.packedGroup 6 0x1a741a181f50122128401983bd05ca0c6408c842b2486048c1c98043093a004200fc0b7012214dc16488a9088e001c29b82c9016e040434e8343012252240bb803300be004c0a281350036009c012801f05b6034a00fc1bf028e00a437a401b80be2de2009c2c910461a741a188a902aa001c08a81010142026438540078076008c00d8065000e02dc0448037000a3b940a281490216024400f81430a0a004c0ca8055221a010402c402385ba008c00380b701123b940a2814901e204e482a9157220e0b148ba4023816e022400d810b0a0a001c772814502920244032801f032a004e0e180130816005200fc489077d006e05b8089016e007c01a857b0206001c09b802302162f949e7813f020a006c2a29435076601f4029800b0272199201ac0b7000e042c01a8be5027d00d600f8343006a02dc0488023008a001c082810711e222a405e94350272008201ac0b70216033400381a501dd008e05b810b003e001c01180ff0ac20d0c01a8be5279d00d6042801b01ae041409f4023806e001a00fc007029202da006c00d0851001e00380790176002603280b708520024006d2b7029e1e1a004c343011e049a003c01f00f202ec00384290012270c0a1834302f209242f380d9072e0b6482b81550326177c86440098176007c00384290286424400482c901760d3c15683bb0ba603bc01a40098176007c00390912869001e003807909d2007c08e4007817601e400f83430012001c01180cd0436172c002808f027239c4006402387760efc1b582b90259002603c80bb003e0024066821a80130d0c047800501e20374090811b040a002200fc0b7017601e40a7801f01da2f949288023256e505a02dc091016d016605b84a111d621245a2805b16850156002808b016e128407e88eb01e600a4092805501f62cf402c8b4c80ab00a408788fd275224ac49b872f00aa185c23d4125968a043c49940fd840a239c18680fc8177042c05b402180424152006c00d13aa02ec14b83b2806b001406e80350241021e0438124816f044405b4035800a088c01a411d868604720a3d1e1068e45da046c08d11c2032207ec077021e03f2054c143028e10a2038c5930b2e15ea024c307015100260388008800f01c40244001800e000200fc01f000101d603a8000817f01c405f400d80e200320a3c0710371050e2bc8000828301c418b413d80e206aa09cc071120904de03888f8815f02bc000413380e20c6a097c071041504b63518000825701c46bc412980e2408a093c0710f7500960388024824701c4406412180e22ac208dc07109ad0466038833a822701c461041118aa20002086ce910001042e2668000820718dc00041018c4a000207fc621000103f6038896081f301c463140f780e2281a078c071066d03be038833c81c301c45bb40d580e22dea068c07113c5032e0388b74819301c45bf40c780e231c2062c0711451030e0388b34817701c451340b98c72000205bc63b000102d60388ad4815b01c456d40ab80e224e2054c0711801029e0388b4e814b01c4636409d80e231ca04cc0010396018c44d80d10c4a021a04bc2f300010256038940c8123132c000408d80e22c1ca05408b9ed60002044c4c50001020600084a10c720264443807f22ed01f60388a2e80f301c47f44077a0da01c6769800080cf0efc02e404380862cc2030c0130075009e011802702de0eec5d68ddf00fe3fea02ed199232e01fc81b405b8052222a029c6150c2e014a02cc61709e602b202bc02901063abc386401380260442025c5d5031101162ba8000806f086c10c80d7006e04fa020c20500b5002614a8008806300c4020906500c2480a020c05700fe419a018d1ff20c601f48fe402da0aa08948ca401581f20002009c92500fe0202007c4e7039a000605580a9014a0004001801300ee004c01680130002000c01d8045001e032418380fb00b200e485440138002000c038808b00f2012c081808c801f003c00985990151004e03880b9012202ec00981190002000c183804b01fe040c00a400f80e2003c2144013802602a2007c00f00e2000400184e500621b3c033869d05de00041c780030ef2142c01d804523e647ac03f905e806301c42c0400f8152003c2bf402b81ae142a000c0a90026027418380a901560174000810d0062182c020804b011600ac053803a800302a4183804b000202ac02e80890115024e277803a811300ac3e2803a805b0c1c0164077860e01da040d1f322b6134c8f74075872e37a420381890d7a0bcc1a1884c80cf019c214405b80a613dc52e403d812a4422010d1e100fe478a001d28b013a000c25e8ea30c4600840c781371eda492c2849100804312f400192fb1eda046a001c4bd02be0084049800309be016c19b81748007024c21e803d0c4612f401080750b2a15ac3628f050c7e118c001814308d203bc24d4075887a12f403a8081016e189a040c43d0c4612f4062849902be00f4049807501120edc3ef8121207a008419b836d012e020428480d7019602d406140c5897a02da03ac57b007b15d421e8623097a00f49b28075071a362405bc1431edd024e25e815f087a042a01ec43d207a188c25e815f0c8a18fc0498395071a152c231818f026623b440880030079024e25e86230d8a18fc21e8021184a050c0494021900a008405440ad80aa))) (q (ReplayFast.packedGroup 5 0x1d540098bdd0189005610280c48027000c0148076802300a4291811f0bc500363aa8ee30075002e2d3830d0256050c183809c8003045c0004009821a0002003c0b90001001604b8001816e042c00482dd000202dc00680450122001481380110ada0204a44822522c900160008007016e00340228089012200241a180650202002c0098005026201bc2148be50a1650d41f6905f059207d4a4487fd01ce09a492b824920ae400482c805108360c747f5840d00e5004e0068007016e00042b390610ada416420e88bf0ac2084c0228089001201942148be50a160fb4073826d041a4e040099037033e07d40fc8feb049200fc18e401387da02dc00380910686040405f887d1fd6102c0e180b1010e3194030400b8002001c05b800d008a02440048343020200442b0856d0016284c328808700c6089402e400b816e00340008045002215b40488155001600f4a4480168023088c002400b80d2000400380b7001a15b42b382df026a01ac0228089012201942858429085e0fb407580750136008400588ab04f2011c453400980120002006c00100ca02dc0068001008a0ccc02d807b016e128402b9002800302dc04480008017432403f90ca8003004400083bf0026050c21480cd17ca172c2858015001647d483083ed003201fc20591ec8017050c005807c8033433c10a8454802b050c05b80cd0b96001c214807107da22fc1a1809102021284a1a80df1482085c07188ab01ea06ec29784310c9a09cc2a6837307f2102c22882570e521c3c041806900da195c18e85852199004e00080b7077e22fc00880910af617542e9801312ba005478e838307da10942058019003650d406f8a41042e145450b88ab04ae0994016801f00d201b4112831d2165007e81b825320bd006e05b80010af602440098015084a17544ae83830032102c1f68f1d06e6174c2e783bf002201f406d801f003641847f585bb1531007e625851501d1006e00382c101ca04ec33886730cf24c549c086e1036a21f411d800514824312009c013012900660038001068600ac00d4013800e00040088067068650d452082250032004c82f802b019e006e2db8c97015d004e0088001000e15ec2e9806701be004ca1a8a41077e089407a801b20b207fc3248093004203ec52c847904ed006e05b80910182096c0e1807720b600a42c28e12803303ac6af825b20be030402784f30031004e11290568003001c05b81490202004c17385fb015e00040664013802602dc95b814f0f0e01e2009c11908550046054801f000e02dc164869d012252240bb8013028a00f4040801100be04d400d80270099004605b80070202) (q (ReplayFast.packedGroup 4 0x44400384311d3a1252009c07d09ba10d401d401180060aac008400380060252007c7572035000e00180130255000e0018749000a050c001800f053a2d22007c1430252000c1918045001d004e0098129053a000a009c0130e92000a009c005000200540018065002644143d487ab0eae1d1c35f8bb100521562001c0c9002e0064070800500ca000c06a401981960344005800501861afc3b4866d0d32029a00bc14301aa011407085cf0a9e001400c40038002025400b829d0186186403b8045000600a404682cf0305006604a8017011a003c5f78b4901462d8c00582af058d003e14e800e802f2ff414e80c8801f0344070829d0392030a001c9f1053a032a000c0050122000c000850f0096003c922813d0039000e088800f0002143c078800308ca11b42fc8601007635842828017025e00e4276907d242a01fc04f921c802f027c018400180020064099400181e2000c0038111001e0004232846d0bf2180404f8016800300640258007001e03c400085b1003900663e58078802f3584018401580ca002c0a040138f12030a006c30d0091002e2d7800b000a153c9f081128017002c2d7818280170c34005800d09ba0252006c007001610c400980770006003c07b846506e6003480d4013801616bc21980f70222001c2918015031a) (ReplayFast.packedGroup 3 0x8045000a0502000c003061a000409580770052001c0938009011e02cc305802f1ac21a12004c003062a0c1c0554007800e000c18380f8800f000409580770052000c04a81e70a821d743908307018e4a2401d4005801a00140038003060e0292002c005001601e4123800f182a0024084400f801601e4123814309c610a2006c30d0005002e65d89c3001600147ef400b80060c4c001800700160b0408d400b80160aac102911b03920c4c05a81430159001e00080770006001c002800c800f000c00880290026003c005861d0556148c3b187a90aae44141d180f7257a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40665 : (runProg 6 (evenMask 217) (s40665,get4 s40665 0) p40665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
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
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h15 h24 h28 h30 h64 h76 h80 h84 h88 h90 h93 h100 h103 h104 h109 h116 h117 h127 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s40665 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4192 u90 90),(R Z6738 u28 28),(R u1 Z3 1)⟩,⟨Z919,(R (R Z5090 u84 84) u100 100),Z7776,Z919⟩,⟨Z1957,(R Z5418 u93 93),Z1957,Z1957⟩,⟨(R u121 Z2963 121),(R Z5842 u127 127),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z162 u12 12),(R (R Z4420 u93 93) u127 127),Z6884,(R Z162 u12 12)⟩,⟨(R u71 Z1172 71),(R (R Z5191 u84 84) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2217,(R (R Z5525 u93 93) u100 100),Z2217,Z2217⟩,⟨Z3376,Z6092,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z422 65),Z4934,Z7104,(R u65 Z422 65)⟩,⟨Z1464,Z5279,Z1464,Z1464⟩,⟨(R Z2427 u15 15),Z5602,(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3642,(R Z6294 u80 80),Z3642,Z3642⟩⟩,⟨⟨Z657,Z5007,(R Z7468 u80 80),Z657⟩,⟨Z1726,(R (R Z5352 u90 90) u100 100),Z1726,Z1726⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),(R (R Z5702 u100 100) u117 117),(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,⟨Z3828,(R Z6538 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R Z4275 u90 90),Z6772,(R u65 Z20 65)⟩,⟨Z973,(R Z5118 u84 84),Z973,Z973⟩,⟨(R u104 Z2070 104),(R Z5439 u117 117),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z3046 121),Z5964,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z268,(R Z4539 u117 117),Z6924,Z268⟩,⟨(R u24 Z1203 24),(R Z5208 u93 93),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2242,(R Z5549 u93 93),Z2242,Z2242⟩,⟨Z3428,Z6142,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4951 u90 90) u127 127),Z7157,(R u76 Z481 76)⟩,⟨Z1558,Z5304,Z1558,Z1558⟩,⟨Z2507,Z5623,Z2507,Z2507⟩,⟨Z3677,(R Z6346 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z745 71),(R Z5029 u109 109),Z7535,(R u71 Z745 71)⟩,⟨(R Z1764 u100 100),(R (R Z5369 u90 90) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2827,Z5754,Z2827,Z2827⟩,⟨Z3868,Z6592,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4311 u90 90) u127 127),Z6806,(R u1 Z36 1)⟩,⟨(R Z1072 u117 117),(R Z5138 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2119 121),Z5468,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3204 126),Z6004,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4654,Z6965,(R u7 Z306 7)⟩,⟨Z1341,(R Z5230 u93 93),Z1341,Z1341⟩,⟨Z2274,(R Z5567 u93 93),Z2274,Z2274⟩,⟨Z3501,(R Z6196 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z574 76),(R Z4970 u93 93),(R Z7253 u28 28),(R u76 Z574 76)⟩,⟨Z1606,(R Z5320 u90 90),Z1606,Z1606⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5646 u127 127),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3739,Z6392,Z3739,Z3739⟩⟩,⟨⟨(R u1 Z819 1),(R Z5058 u84 84),Z7601,(R u1 Z819 1)⟩,⟨(R Z1817 u103 103),(R Z5385 u90 90),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2850,(R Z5779 u117 117),Z2850,Z2850⟩,⟨(R Z4060 u90 90),Z6644,(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4391 u93 93) u109 109),(R Z6847 u28 28),(R u65 Z68 65)⟩,⟨(R Z1127 u94 94),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2177,(R (R Z5509 u93 93) u100 100),Z2177,Z2177⟩,⟨Z3324,(R Z6044 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R Z4915 u84 84),(R Z7058 u28 28),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1386,(R Z5248 u100 100),Z1386,Z1386⟩,⟨(R u126 Z2388 126),(R Z5584 u93 93),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3550,Z6238,Z3550,Z3550⟩⟩,⟨⟨Z605,Z4986,Z7384,Z605⟩,⟨(R u65 Z1692 65),(R (R (R Z5336 u90 90) u93 93) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2643 116),(R Z5674 u100 100),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3784,Z6440,Z3784,Z3784⟩⟩,⟨⟨Z866,(R (R (R Z5074 u84 84) u90 90) u93 93),(R Z7733 u28 28),Z866⟩,⟨Z1895,(R Z5401 u90 90),Z1895,Z1895⟩,⟨(R u57 Z2947 57),(R Z5806 u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4133 u84 84) u93 93),Z6714,(R (R Z4133 u84 84) u93 93),(R (R Z4133 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4203,Z6745,(R u1 Z7 1)⟩,⟨Z938,(R (R (R Z5103 u84 84) u93 93) u100 100),Z7793,Z938⟩,⟨(R u104 Z1962 104),(R (R Z5423 u93 93) u109 109),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z5847 u117 117),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z4427,Z6888,(R (R Z190 u84 84) u100 100)⟩,⟨(R u24 Z1183 24),(R (R Z5196 u90 90) u100 100),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2224,(R (R Z5529 u93 93) u100 100),Z2224,Z2224⟩,⟨Z3385,Z6108,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z431 65),(R Z4939 u90 90),(R Z7129 u28 28),(R u65 Z431 65)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5287 u109 109),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R Z5607 u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3649,(R Z6304 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u30 Z666 30),Z5012,(R Z7491 u28 28),(R u30 Z666 30)⟩,⟨Z1743,(R (R Z5356 u90 90) u100 100),Z1743,Z1743⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z5707 u100 100) u127 127),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3835,(R Z6548 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4283 u90 90) u109 109),(R Z6784 u80 80),(R u65 Z24 65)⟩,⟨Z1023,(R (R Z5123 u84 84) u117 117),Z1023,Z1023⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R (R Z5446 u100 100) u109 109),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u121 Z3059 121),(R Z5972 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z288,Z4570,(R (R Z6936 u28 28) u80 80),Z288⟩,⟨Z1235,Z5217,Z1235,Z1235⟩,⟨Z2247,(R Z5554 u93 93),Z2247,Z2247⟩,⟨Z3445,Z6160,Z3445,Z3445⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),Z4956,(R Z7194 u80 80),(R (R Z514 u12 12) u15 15)⟩,⟨(R Z1574 u15 15),(R Z5308 u117 117),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u57 Z2518 57),(R Z5629 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3712,Z6354,Z3712,Z3712⟩⟩,⟨⟨(R u71 Z751 71),Z5036,Z7548,(R u71 Z751 71)⟩,⟨Z1771,(R Z5373 u90 90),Z1771,Z1771⟩,⟨Z2831,Z5759,Z2831,Z2831⟩,⟨Z3882,Z6606,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4334,Z6812,(R u1 Z40 1)⟩,⟨Z1076,(R Z5148 u84 84),Z1076,Z1076⟩,⟨Z2136,Z5479,Z2136,Z2136⟩,⟨Z3231,Z6016,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z319 71),Z4702,(R Z6993 u28 28),(R u71 Z319 71)⟩,⟨(R Z1364 u28 28),(R (R Z5234 u93 93) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u76 Z2281 76),(R (R Z5571 u93 93) u127 127),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3509,Z6206,Z3509,Z3509⟩⟩,⟨⟨(R u76 Z581 76),(R Z4974 u93 93),Z7274,(R u76 Z581 76)⟩,⟨(R u30 (R u24 Z1620 24) 30),(R Z5324 u90 90),(R u30 (R u24 Z1620 24) 30),(R u30 (R u24 Z1620 24) 30)⟩,⟨(R u116 Z2598 116),(R Z5651 u127 127),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3757,(R Z6410 u28 28),Z3757,Z3757⟩⟩,⟨⟨(R u1 Z827 1),(R Z5062 u84 84),Z7611,(R u1 Z827 1)⟩,⟨Z1833,(R (R Z5389 u90 90) u127 127),Z1833,Z1833⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z5783 u117 117),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,⟨Z4082,Z6660,Z4082,Z4082⟩⟩⟩,⟨⟨⟨Z88,(R Z4401 u93 93),Z6856,Z88⟩,⟨(R u24 (R u7 Z1135 7) 24),(R Z5173 u84 84),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨Z2186,(R (R Z5513 u93 93) u109 109),Z2186,Z2186⟩,⟨Z3335,Z6052,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z361 71),Z4922,Z7065,(R u71 Z361 71)⟩,⟨Z1391,Z5258,Z1391,Z1391⟩,⟨(R u126 Z2394 126),(R Z5588 u100 100),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3572,(R Z6256 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R Z621 u15 15),(R Z4990 u127 127),(R Z7404 u80 80),(R Z621 u15 15)⟩,⟨(R u65 Z1700 65),(R (R Z5340 u90 90) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2647 116),(R (R Z5679 u100 100) u127 127),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3792,(R Z6456 u28 28),Z3792,Z3792⟩⟩,⟨⟨Z882,(R (R Z5078 u84 84) u90 90),(R Z7742 u28 28),Z882⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5406 u90 90),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2951 121),(R Z5821 u109 109),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4144 u84 84) u100 100),Z6718,(R (R Z4144 u84 84) u100 100),(R (R Z4144 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4250 u127 127),Z6751,(R u1 Z12 1)⟩,⟨Z956,(R (R Z5109 u84 84) u93 93),Z7802,Z956⟩,⟨Z1968,(R (R Z5427 u93 93) u117 117),Z1968,Z1968⟩,⟨(R u57 Z3021 57),(R Z5856 u127 127),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4435,Z6893,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u24 Z1193 24),(R (R Z5200 u90 90) u109 109),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2233,(R Z5535 u93 93),Z2233,Z2233⟩,⟨Z3412,Z6116,Z3412,Z3412⟩⟩,⟨⟨Z460,(R Z4943 u90 90),Z7145,Z460⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5291 u109 109) u127 127),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2461,(R Z5613 u117 117),Z2461,Z2461⟩,⟨Z3658,(R Z6318 u80 80),Z3658,Z3658⟩⟩,⟨⟨Z687,Z5018,(R Z7502 u28 28),Z687⟩,⟨Z1756,(R (R Z5360 u90 90) u100 100),Z1756,Z1756⟩,⟨(R u126 Z2809 126),(R Z5730 u109 109),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3858,(R Z6566 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4291 u90 90),(R Z6789 u80 80),(R u65 Z28 65)⟩,⟨Z1038,(R (R Z5127 u84 84) u100 100),Z1038,Z1038⟩,⟨Z2083,(R (R Z5450 u100 100) u117 117),Z2083,Z2083⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z5980,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z292,Z4594,Z6946,Z292⟩,⟨(R u57 Z1250 57),(R Z5222 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2254,(R (R Z5558 u93 93) u127 127),Z2254,Z2254⟩,⟨Z3470,(R Z6174 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z522 76),Z4960,Z7211,(R u76 Z522 76)⟩,⟨Z1584,(R Z5312 u127 127),Z1584,Z1584⟩,⟨(R u121 Z2547 121),Z5635,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3719,Z6368,Z3719,Z3719⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R Z5041 u127 127),(R Z7568 u28 28),(R (R Z779 u12 12) u15 15)⟩,⟨Z1789,(R Z5377 u90 90),Z1789,Z1789⟩,⟨Z2837,(R Z5770 u117 117),Z2837,Z2837⟩,⟨Z3886,Z6620,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4374 u93 93) u100 100),Z6822,(R u1 Z44 1)⟩,⟨(R u24 Z1088 24),(R Z5152 u84 84),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5490 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6028,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4905 u84 84) u90 90),Z7009,(R u71 Z325 71)⟩,⟨Z1372,(R Z5239 u109 109),Z1372,Z1372⟩,⟨Z2306,(R (R Z5576 u93 93) u127 127),Z2306,Z2306⟩,⟨Z3521,Z6218,Z3521,Z3521⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z4978 u93 93) u127 127),(R Z7300 u80 80),(R u76 Z588 76)⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R Z5328 u90 90) u93 93) u100 100),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,⟨Z2625,(R Z5665 u100 100),Z2625,Z2625⟩,⟨Z3762,Z6420,Z3762,Z3762⟩⟩,⟨⟨(R u65 Z847 65),(R Z5066 u84 84),Z7617,(R u65 Z847 65)⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R (R Z5393 u90 90) u109 109) u117 117),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z5788 u127 127),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨Z4098,Z6672,Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4407 u93 93) u117 117),Z6862,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5181 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2194,(R (R Z5517 u93 93) u117 117),Z2194,Z2194⟩,⟨Z3351,Z6068,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z389 1),Z4926,(R Z7078 u80 80),(R u1 Z389 1)⟩,⟨Z1427,Z5268,Z1427,Z1427⟩,⟨Z2406,(R Z5592 u100 100),Z2406,Z2406⟩,⟨Z3606,Z6266,Z3606,Z3606⟩⟩,⟨⟨(R Z647 u109 109),(R Z4995 u100 100),(R Z7416 u80 80),(R Z647 u109 109)⟩,⟨Z1706,(R (R Z5344 u90 90) u109 109),Z1706,Z1706⟩,⟨Z2665,(R (R Z5689 u100 100) u117 117),Z2665,Z2665⟩,⟨Z3806,Z6472,Z3806,Z3806⟩⟩,⟨⟨Z909,(R (R Z5082 u84 84) u90 90),(R Z7750 u28 28),Z909⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5410 u90 90),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2955 121),(R (R Z5831 u109 109) u127 127),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4162 u84 84),Z6725,(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4263 u90 90),Z6758,(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R (R Z5113 u84 84) u93 93),Z7820,(R Z967 u84 84)⟩,⟨(R u7 Z1993 7),Z5434,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3031 57),Z5956,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4490 u100 100),Z6898,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u24 Z1198 24),(R (R Z5204 u90 90) u117 117),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2238,(R Z5542 u93 93),Z2238,Z2238⟩,⟨Z3422,(R Z6130 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z470 76),(R Z4947 u90 90),Z7151,(R u76 Z470 76)⟩,⟨Z1553,Z5298,Z1553,Z1553⟩,⟨(R u104 Z2482 104),Z5618,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3668,(R Z6328 u80 80),Z3668,Z3668⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5022,(R Z7524 u28 28),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1760 u100 100),(R Z5364 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2816 126),(R Z5742 u127 127),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3862,Z6576,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4306 u90 90),Z6798,(R u65 Z32 65)⟩,⟨Z1047,(R (R Z5133 u84 84) u100 100),Z1047,Z1047⟩,⟨(R u57 Z2093 57),Z5462,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u116 Z3117 116),Z5996,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z296,Z4610,Z6959,Z296⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5226 u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2267 u12 12),(R (R Z5563 u93 93) u109 109),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3489,Z6182,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z529 76),(R Z4966 u93 93),Z7224,(R u76 Z529 76)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5316 u90 90),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2570,(R Z5642 u127 127),Z2570,Z2570⟩,⟨Z3733,Z6376,Z3733,Z3733⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R Z5052 u117 117),(R Z7591 u28 28),(R (R Z783 u12 12) u15 15)⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R Z5381 u90 90) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2842,Z5774,Z2842,Z2842⟩,⟨Z3935,Z6632,Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4383 u93 93),(R Z6841 u28 28),(R u65 Z64 65)⟩,⟨Z1121,(R Z5158 u84 84),Z1121,Z1121⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5495 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3320,Z6036,Z3320,Z3320⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z4910 u84 84),Z7045,(R (R u71 Z333 71) u103 103)⟩,⟨Z1377,(R Z5243 u117 117),Z1377,Z1377⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5580 u93 93) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3545,Z6230,Z3545,Z3545⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4982,(R Z7354 u28 28),(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1666 1),(R (R (R Z5332 u90 90) u93 93) u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u52 52),(R Z5670 u100 100),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3778,Z6428,Z3778,Z3778⟩⟩,⟨⟨(R u65 Z854 65),(R Z5070 u84 84),Z7663,(R u65 Z854 65)⟩,⟨Z1885,(R Z5397 u90 90),Z1885,Z1885⟩,⟨(R u57 Z2940 57),(R (R Z5795 u109 109) u127 127),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4122 u84 84),Z6700,(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4415 u93 93),Z6868,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5186 u84 84) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,(R (R Z5521 u93 93) u100 100),Z2207,Z2207⟩,⟨Z3357,Z6076,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z402 1),Z4930,Z7091,(R u1 Z402 1)⟩,⟨(R u30 Z1449 30),Z5275,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2415,(R (R Z5597 u100 100) u127 127),Z2415,Z2415⟩,⟨Z3613,Z6278,Z3613,Z3613⟩⟩,⟨⟨Z652,(R (R Z5001 u100 100) u127 127),(R (R Z7446 u28 28) u80 80),Z652⟩,⟨Z1720,(R (R Z5348 u90 90) u117 117),Z1720,Z1720⟩,⟨(R u116 Z2703 116),(R Z5696 u100 100),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3824,Z6490,Z3824,Z3824⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5086 u84 84) u90 90),(R Z7763 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 Z1951 104),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2959 121),(R (R Z5836 u109 109) u127 127),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4182 u84 84),Z6731,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4199 u93 93),Z6740,(R u1 Z4 1)⟩,⟨Z922,(R Z5096 u84 84),Z7778,Z922⟩,⟨Z1959,(R (R Z5419 u93 93) u100 100),Z1959,Z1959⟩,⟨(R u121 Z2964 121),Z5844,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z163 u12 12),(R Z4421 u100 100),Z6885,(R Z163 u12 12)⟩,⟨(R u71 Z1174 71),(R Z5193 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2220,(R (R Z5526 u93 93) u100 100),Z2220,Z2220⟩,⟨Z3378,Z6100,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z424 65),(R Z4936 u127 127),Z7106,(R u65 Z424 65)⟩,⟨(R Z1473 u61 61),Z5283,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2434,Z5603,Z2434,Z2434⟩,⟨Z3644,(R Z6296 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u30 Z658 30),(R Z5008 u117 117),(R Z7470 u80 80),(R u30 Z658 30)⟩,⟨Z1729,(R (R Z5353 u90 90) u100 100),Z1729,Z1729⟩,⟨Z2731,(R (R Z5703 u100 100) u117 117),Z2731,Z2731⟩,⟨Z3829,(R Z6542 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4276 u90 90),(R Z6779 u80 80),(R u65 Z21 65)⟩,⟨(R u24 Z976 24),(R (R Z5119 u84 84) u109 109),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u104 Z2071 104),Z5440,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z3047 121),Z5966,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z269,Z4555,Z6925,Z269⟩,⟨(R u24 Z1205 24),Z5209,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2243,(R (R Z5550 u93 93) u127 127),Z2243,Z2243⟩,⟨Z3430,Z6148,Z3430,Z3430⟩⟩,⟨⟨Z484,(R Z4952 u93 93),Z7160,Z484⟩,⟨Z1560,Z5305,Z1560,Z1560⟩,⟨(R u57 Z2509 57),(R Z5624 u127 127),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3707,(R Z6348 u80 80),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z746 71),(R Z5031 u109 109),Z7539,(R u71 Z746 71)⟩,⟨Z1765,(R Z5370 u90 90),Z1765,Z1765⟩,⟨Z2828,Z5755,Z2828,Z2828⟩,⟨Z3875,Z6600,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4316 u93 93),(R Z6808 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5142 u84 84),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u121 Z2123 121),(R Z5469 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),Z6006,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4666,Z6968,(R u7 Z316 7)⟩,⟨Z1355,(R (R Z5231 u93 93) u117 117),Z1355,Z1355⟩,⟨(R u76 Z2275 76),(R (R Z5568 u93 93) u117 117),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3503,Z6200,Z3503,Z3503⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4971 u93 93) u109 109),(R Z7254 u28 28),(R u76 Z575 76)⟩,⟨(R u30 (R u24 Z1608 24) 30),(R Z5321 u90 90),(R u30 (R u24 Z1608 24) 30),(R u30 (R u24 Z1608 24) 30)⟩,⟨(R u116 Z2589 116),(R Z5647 u117 117),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3752,Z6400,Z3752,Z3752⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z5059 u84 84) u93 93),Z7605,(R u1 Z821 1)⟩,⟨Z1820,(R (R Z5386 u90 90) u117 117),Z1820,Z1820⟩,⟨Z2851,Z5780,Z2851,Z2851⟩,⟨(R Z4067 u93 93),Z6650,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4392 u93 93) u109 109),Z6848,(R u65 Z69 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5170 u84 84) u109 109),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2180,(R Z5510 u93 93),Z2180,Z2180⟩,⟨Z3326,Z6046,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4917 u84 84) u117 117),Z7060,(R u7 Z339 7)⟩,⟨Z1388,(R Z5251 u100 100),Z1388,Z1388⟩,⟨(R u126 Z2390 126),(R (R Z5585 u93 93) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3564,Z6240,Z3564,Z3564⟩⟩,⟨⟨Z609,(R Z4987 u117 117),(R Z7398 u80 80),Z609⟩,⟨(R u65 Z1694 65),(R (R Z5337 u90 90) u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2644 116),(R (R Z5676 u100 100) u117 117),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3786,Z6446,Z3786,Z3786⟩⟩,⟨⟨Z875,(R (R Z5075 u84 84) u90 90),(R Z7734 u28 28),Z875⟩,⟨Z1897,(R (R Z5402 u90 90) u127 127),Z1897,Z1897⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5812 u117 117),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R (R Z4135 u84 84) u93 93),Z6715,(R (R Z4135 u84 84) u93 93),(R (R Z4135 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4221 u109 109),Z6747,(R u1 Z9 1)⟩,⟨Z940,(R (R Z5106 u84 84) u93 93),Z7797,Z940⟩,⟨(R u104 Z1963 104),(R Z5424 u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3018,(R Z5848 u117 117),Z3018,Z3018⟩⟩,⟨⟨Z194,Z4429,Z6889,Z194⟩,⟨(R u24 Z1184 24),(R Z5197 u90 90),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2226,(R (R Z5530 u93 93) u100 100),Z2226,Z2226⟩,⟨Z3386,(R Z6110 u80 80),Z3386,Z3386⟩⟩,⟨⟨Z436,(R (R Z4940 u90 90) u100 100),(R Z7130 u28 28),Z436⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5288 u109 109) u117 117),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2452 u103 103) u127 127),Z5608,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3651,(R (R Z6310 u28 28) u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u30 Z669 30),(R Z5013 u109 109),Z7493,(R u30 Z669 30)⟩,⟨Z1744,(R (R Z5357 u90 90) u100 100),Z1744,Z1744⟩,⟨(R (R Z2743 u54 54) u61 61),Z5710,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3837,(R Z6554 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4284 u90 90) u109 109),(R Z6785 u80 80),(R u65 Z25 65)⟩,⟨Z1025,(R Z5124 u84 84),Z1025,Z1025⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z5447 u100 100),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u121 Z3060 121),Z5974,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z289,(R Z4575 u117 117),(R Z6938 u80 80),Z289⟩,⟨(R u57 Z1239 57),(R Z5218 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2248,(R (R Z5555 u93 93) u117 117),Z2248,Z2248⟩,⟨Z3446,Z6166,Z3446,Z3446⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),Z4957,(R Z7195 u80 80),(R (R Z515 u12 12) u15 15)⟩,⟨(R Z1577 u15 15),(R (R Z5309 u117 117) u127 127),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u121 Z2535 121),(R Z5630 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3713,Z6356,Z3713,Z3713⟩⟩,⟨⟨(R Z754 u80 80),Z5037,Z7549,(R Z754 u80 80)⟩,⟨Z1773,(R (R Z5374 u90 90) u109 109),Z1773,Z1773⟩,⟨Z2833,(R Z5760 u127 127),Z2833,Z2833⟩,⟨Z3883,Z6614,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4365 u127 127),Z6814,(R u1 Z41 1)⟩,⟨(R u24 Z1077 24),(R (R Z5149 u84 84) u109 109),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2140,(R Z5480 u127 127),Z2140,Z2140⟩,⟨(R (R Z3232 u61 61) u64 64),Z6018,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4713 u117 117),(R Z6994 u28 28),(R u71 Z320 71)⟩,⟨(R Z1365 u28 28),Z5236,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2284 76),(R Z5572 u93 93),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3512,Z6208,Z3512,Z3512⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z4975 u93 93) u117 117),Z7275,(R u76 Z582 76)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R Z5325 u90 90),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R u116 Z2602 116),(R Z5661 u100 100),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3758,(R Z6412 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u65 Z840 65),(R Z5063 u84 84),Z7612,(R u65 Z840 65)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5390 u90 90) u109 109),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z5784 u117 117),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,⟨Z4086,Z6662,Z4086,Z4086⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4403 u93 93),Z6857,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R (R Z5174 u84 84) u117 117),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2187,(R Z5514 u93 93),Z2187,Z2187⟩,⟨Z3337,Z6054,Z3337,Z3337⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4923 u93 93),(R (R Z7072 u28 28) u80 80),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1392,Z5261,Z1392,Z1392⟩,⟨Z2401,(R Z5589 u100 100),Z2401,Z2401⟩,⟨Z3575,Z6260,Z3575,Z3575⟩⟩,⟨⟨(R Z623 u15 15),(R Z4991 u100 100),(R Z7407 u80 80),(R Z623 u15 15)⟩,⟨(R u65 Z1701 65),(R Z5341 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2648 116),(R (R Z5680 u100 100) u109 109),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3801,Z6460,Z3801,Z3801⟩⟩,⟨⟨Z885,(R (R Z5079 u84 84) u90 90),(R Z7745 u28 28),Z885⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R Z5407 u90 90) u127 127),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2952 121),(R (R Z5827 u109 109) u127 127),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4150 u84 84),(R Z6721 u28 28),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4252 u127 127),(R Z6754 u28 28),(R u1 Z13 1)⟩,⟨Z958,(R (R Z5110 u84 84) u93 93),Z7804,Z958⟩,⟨Z1975,(R Z5428 u93 93),Z1975,Z1975⟩,⟨(R u57 Z3022 57),(R (R Z5859 u117 117) u127 127),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4467 u127 127),Z6894,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u24 Z1194 24),(R Z5201 u90 90),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2235,(R (R Z5538 u93 93) u117 117),Z2235,Z2235⟩,⟨Z3413,Z6118,Z3413,Z3413⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4944 u90 90) u109 109),Z7146,(R Z461 u12 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5292,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5614,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3661,(R Z6320 u80 80),Z3661,Z3661⟩⟩,⟨⟨Z696,Z5019,Z7503,Z696⟩,⟨Z1757,(R (R Z5361 u90 90) u100 100),Z1757,Z1757⟩,⟨(R u126 Z2812 126),Z5732,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3859,(R Z6568 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4295 u90 90),Z6793,(R u65 Z29 65)⟩,⟨Z1041,(R (R Z5128 u84 84) u100 100),Z1041,Z1041⟩,⟨(R u57 Z2086 57),(R Z5452 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z5984,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z293,Z4596,(R Z6949 u28 28),Z293⟩,⟨(R u57 Z1251 57),(R (R Z5223 u93 93) u100 100),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2256,(R (R Z5560 u93 93) u109 109),Z2256,Z2256⟩,⟨Z3471,(R Z6176 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u76 Z523 76),Z4961,(R Z7217 u28 28),(R u76 Z523 76)⟩,⟨Z1585,(R (R Z5313 u90 90) u93 93),Z1585,Z1585⟩,⟨(R u121 Z2548 121),Z5636,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3725,Z6370,Z3725,Z3725⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z5046 u127 127),(R Z7588 u28 28),(R (R Z780 u12 12) u15 15)⟩,⟨Z1790,(R (R Z5378 u90 90) u117 117),Z1790,Z1790⟩,⟨Z2838,Z5771,Z2838,Z2838⟩,⟨Z3899,Z6626,Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4375 u93 93) u100 100),Z6823,(R u1 Z45 1)⟩,⟨(R u30 (R u24 Z1090 24) 30),(R (R Z5153 u84 84) u117 117),(R u30 (R u24 Z1090 24) 30),(R u30 (R u24 Z1090 24) 30)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5492,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3317,Z6030,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4907 u84 84) u93 93),Z7012,(R u71 Z327 71)⟩,⟨Z1373,Z5240,Z1373,Z1373⟩,⟨Z2310,(R (R Z5577 u93 93) u117 117),Z2310,Z2310⟩,⟨Z3522,Z6220,Z3522,Z3522⟩⟩,⟨⟨(R u76 Z592 76),(R Z4979 u100 100),(R Z7303 u80 80),(R u76 Z592 76)⟩,⟨(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R (R Z5329 u90 90) u93 93),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128)⟩,⟨Z2632,(R Z5666 u100 100),Z2632,Z2632⟩,⟨Z3763,Z6422,Z3763,Z3763⟩⟩,⟨⟨(R u65 Z849 65),(R Z5067 u84 84),Z7627,(R u65 Z849 65)⟩,⟨Z1871,(R (R Z5394 u90 90) u109 109),Z1871,Z1871⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z5790 u109 109),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,⟨Z4102,Z6690,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4408 u93 93) u117 117),Z6863,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5182 u84 84) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2196,(R Z5518 u93 93),Z2196,Z2196⟩,⟨Z3352,Z6070,Z3352,Z3352⟩⟩,⟨⟨(R u1 Z392 1),Z4927,(R Z7079 u80 80),(R u1 Z392 1)⟩,⟨(R u76 Z1430 76),(R Z5269 u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2407,(R Z5593 u100 100),Z2407,Z2407⟩,⟨Z3609,Z6268,Z3609,Z3609⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R Z4997 u100 100),(R Z7427 u80 80),(R (R Z649 u93 93) u109 109)⟩,⟨Z1712,(R Z5345 u90 90),Z1712,Z1712⟩,⟨(R u116 Z2693 116),(R Z5690 u100 100),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3808,Z6478,Z3808,Z3808⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5083 u84 84) u90 90),(R Z7751 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R Z5411 u90 90) u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2956 121),(R (R Z5832 u109 109) u117 117),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4170 u84 84),Z6727,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4266 u90 90) u100 100),Z6761,(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R (R (R Z5114 u84 84) u93 93) u127 127),Z7822,(R Z968 u84 84)⟩,⟨(R u7 Z1995 7),(R Z5435 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3032 57),Z5958,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4494 u100 100),Z6900,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u24 Z1199 24),(R Z5205 u90 90),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2239,(R Z5544 u93 93),Z2239,Z2239⟩,⟨Z3424,(R Z6132 u28 28),Z3424,Z3424⟩⟩,⟨⟨Z473,(R (R Z4948 u90 90) u117 117),Z7152,Z473⟩,⟨Z1554,Z5301,Z1554,Z1554⟩,⟨(R u104 Z2485 104),Z5619,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3670,(R Z6334 u80 80),Z3670,Z3670⟩⟩,⟨⟨(R Z703 u94 94),Z5023,(R Z7527 u28 28),(R Z703 u94 94)⟩,⟨(R Z1761 u100 100),(R (R Z5365 u90 90) u109 109),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2818 126),Z5745,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3863,Z6580,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4307 u90 90),Z6799,(R u65 Z33 65)⟩,⟨Z1049,(R (R (R Z5134 u84 84) u100 100) u117 117),Z1049,Z1049⟩,⟨(R u57 Z2095 57),(R Z5463 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3120 u128 128),Z5998,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z297,Z4614,(R Z6961 u28 28),Z297⟩,⟨(R u30 Z1293 30),(R (R Z5227 u93 93) u109 109),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2269,(R (R Z5564 u93 93) u109 109),Z2269,Z2269⟩,⟨Z3491,Z6184,Z3491,Z3491⟩⟩,⟨⟨Z531,(R (R Z4967 u93 93) u100 100),(R Z7248 u28 28),Z531⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5317 u90 90),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5643 u117 117),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3735,Z6380,Z3735,Z3735⟩⟩,⟨⟨Z811,(R (R Z5053 u117 117) u127 127),(R Z7593 u28 28),Z811⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5382 u90 90) u109 109),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2843,(R Z5775 u117 117),Z2843,Z2843⟩,⟨Z3947,Z6638,Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4384 u93 93),(R Z6842 u28 28),(R u65 Z65 65)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5159 u84 84),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2164,(R Z5502 u127 127),Z2164,Z2164⟩,⟨Z3321,Z6038,Z3321,Z3321⟩⟩,⟨⟨Z334,(R Z4911 u84 84),Z7050,Z334⟩,⟨Z1379,Z5244,Z1379,Z1379⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z5581 u93 93) u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3546,Z6232,Z3546,Z3546⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z4983 u109 109),(R Z7355 u28 28),(R (R u76 Z597 76) u80 80)⟩,⟨(R u1 Z1672 1),(R (R Z5333 u90 90) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2637 u52 52),(R (R Z5671 u100 100) u127 127),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3780,Z6434,Z3780,Z3780⟩⟩,⟨⟨(R u65 Z856 65),(R Z5071 u84 84),Z7667,(R u65 Z856 65)⟩,⟨Z1888,(R Z5398 u90 90),Z1888,Z1888⟩,⟨(R u57 Z2941 57),Z5796,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4123 u84 84),Z6706,(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4416 u93 93),Z6870,Z141⟩,⟨(R u71 Z1167 71),(R (R Z5187 u84 84) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2210,(R (R Z5522 u93 93) u100 100),Z2210,Z2210⟩,⟨Z3372,Z6080,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z415 65),Z4931,(R Z7097 u28 28),(R u65 Z415 65)⟩,⟨(R u30 Z1450 30),(R Z5276 u127 127),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2423 u15 15),Z5598,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3620,Z6280,Z3620,Z3620⟩⟩,⟨⟨Z653,Z5002,(R Z7454 u80 80),Z653⟩,⟨Z1723,(R Z5349 u90 90),Z1723,Z1723⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),(R (R Z5698 u100 100) u117 117),(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,⟨Z3825,Z6492,Z3825,Z3825⟩⟩,⟨⟨(R Z915 u90 90),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z7767 u28 28),(R Z915 u90 90)⟩,⟨(R u104 Z1952 104),(R Z5415 u90 90),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z2960 121),(R (R Z5837 u109 109) u127 127),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4183 u84 84),Z6732,(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4200 u93 93),Z6741,(R u1 Z5 1)⟩,⟨Z926,(R (R Z5101 u84 84) u127 127),Z7779,Z926⟩,⟨Z1960,(R Z5421 u93 93),Z1960,Z1960⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5845,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z164,(R Z4423 u100 100),(R Z6886 u80 80),Z164⟩,⟨(R u71 Z1175 71),(R (R Z5194 u90 90) u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2222,(R (R Z5527 u93 93) u100 100),Z2222,Z2222⟩,⟨Z3382,Z6102,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z427 65),(R Z4937 u90 90),Z7110,(R u65 Z427 65)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5284 u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z5605,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3645,(R Z6298 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z663,Z5010,(R Z7471 u80 80),Z663⟩,⟨Z1734,(R (R Z5354 u90 90) u100 100),Z1734,Z1734⟩,⟨Z2735,(R (R (R Z5704 u100 100) u117 117) u127 127),Z2735,Z2735⟩,⟨Z3830,(R Z6544 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4278 u90 90),(R Z6780 u80 80),(R u65 Z22 65)⟩,⟨(R u24 Z982 24),(R Z5121 u84 84),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨(R u104 Z2072 104),(R Z5442 u127 127),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z3048 121),Z5968,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z270,Z4562,Z6928,Z270⟩,⟨(R u24 Z1206 24),Z5213,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2244,(R (R Z5551 u93 93) u109 109),Z2244,Z2244⟩,⟨Z3441,Z6154,Z3441,Z3441⟩⟩,⟨⟨(R Z491 u90 90),(R Z4954 u100 100),Z7167,(R Z491 u90 90)⟩,⟨Z1564,(R Z5306 u127 127),Z1564,Z1564⟩,⟨(R u57 Z2512 57),(R Z5626 u109 109),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3708,Z6350,Z3708,Z3708⟩⟩,⟨⟨(R u71 Z748 71),(R Z5034 u109 109),Z7542,(R u71 Z748 71)⟩,⟨Z1767,(R Z5371 u90 90),Z1767,Z1767⟩,⟨Z2829,(R Z5757 u117 117),Z2829,Z2829⟩,⟨Z3880,Z6602,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4319,Z6810,(R u1 Z38 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5144 u84 84) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2125 121),Z5471,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3207 126),Z6008,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z4667,(R Z6972 u28 28),(R (R u7 Z317 7) u15 15)⟩,⟨Z1358,(R Z5232 u93 93),Z1358,Z1358⟩,⟨(R u76 Z2278 76),(R Z5569 u93 93),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3505,Z6202,Z3505,Z3505⟩⟩,⟨⟨(R u76 Z576 76),(R Z4972 u93 93),Z7265,(R u76 Z576 76)⟩,⟨(R u30 Z1609 30),(R Z5322 u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u116 Z2590 116),(R Z5648 u117 117),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3754,Z6402,Z3754,Z3754⟩⟩,⟨⟨(R u1 Z823 1),(R Z5060 u84 84),Z7608,(R u1 Z823 1)⟩,⟨Z1822,(R Z5387 u90 90),Z1822,Z1822⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z5781,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨(R Z4068 u93 93),Z6652,(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4396 u93 93),Z6849,(R u65 Z70 65)⟩,⟨Z1129,(R (R (R Z5171 u84 84) u109 109) u127 127),Z1129,Z1129⟩,⟨Z2183,(R Z5511 u93 93),Z2183,Z2183⟩,⟨Z3328,Z6048,Z3328,Z3328⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R (R Z4920 u84 84) u127 127),Z7061,(R u24 (R u7 Z340 7) 24)⟩,⟨Z1389,(R Z5256 u100 100),Z1389,Z1389⟩,⟨(R u126 Z2391 126),(R (R Z5586 u93 93) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3568,Z6244,Z3568,Z3568⟩⟩,⟨⟨Z618,Z4988,(R (R Z7401 u28 28) u80 80),Z618⟩,⟨(R u65 Z1695 65),(R (R Z5338 u90 90) u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2645 116),(R Z5677 u100 100),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3787,Z6448,Z3787,Z3787⟩⟩,⟨⟨Z877,(R (R (R Z5076 u84 84) u90 90) u100 100),(R Z7740 u28 28),Z877⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R Z5404 u90 90) u117 117),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨(R u121 Z2949 121),(R Z5816 u127 127),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4136 u84 84) u93 93),(R Z6716 u80 80),(R (R Z4136 u84 84) u93 93),(R (R Z4136 u84 84) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4224 u109 109),Z6748,(R u1 Z10 1)⟩,⟨Z942,(R (R (R Z5107 u84 84) u93 93) u109 109),Z7799,Z942⟩,⟨(R u104 Z1965 104),(R Z5425 u93 93),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z3019 57),Z5850,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4431,(R Z6891 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u24 Z1187 24),(R Z5198 u90 90),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2230,(R (R (R Z5531 u93 93) u100 100) u127 127),Z2230,Z2230⟩,⟨Z3388,(R Z6112 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z440,(R Z4941 u90 90),(R Z7134 u28 28),Z440⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5289 u109 109),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z5610,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3653,(R (R Z6312 u28 28) u80 80),Z3653,Z3653⟩⟩,⟨⟨Z683,Z5016,Z7494,Z683⟩,⟨Z1746,(R (R Z5358 u90 90) u100 100),Z1746,Z1746⟩,⟨(R (R Z2744 u54 54) u61 61),Z5715,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3840,(R Z6558 u28 28),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4286 u90 90),(R Z6786 u80 80),(R u65 Z26 65)⟩,⟨Z1032,(R Z5125 u84 84),Z1032,Z1032⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z5448 u100 100),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨Z3071,Z5976,Z3071,Z3071⟩⟩,⟨⟨Z290,Z4582,(R Z6939 u80 80),Z290⟩,⟨(R u57 Z1242 57),Z5219,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2250,(R Z5556 u93 93),Z2250,Z2250⟩,⟨Z3447,Z6168,Z3447,Z3447⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z4958 u109 109),(R Z7205 u28 28),(R (R Z518 u12 12) u15 15)⟩,⟨(R Z1578 u15 15),Z5310,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u121 Z2541 121),(R (R Z5631 u109 109) u127 127),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3716,(R Z6362 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z773,(R Z5038 u117 117),Z7551,Z773⟩,⟨Z1787,(R Z5375 u90 90),Z1787,Z1787⟩,⟨Z2834,(R Z5766 u109 109),Z2834,Z2834⟩,⟨Z3884,Z6616,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4369 u93 93),Z6817,(R u1 Z42 1)⟩,⟨(R u30 (R u24 Z1078 24) 30),(R Z5150 u84 84),(R u30 (R u24 Z1078 24) 30),(R u30 (R u24 Z1078 24) 30)⟩,⟨Z2145,(R (R Z5487 u109 109) u127 127),Z2145,Z2145⟩,⟨(R (R Z3233 u61 61) u64 64),Z6020,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4717 u117 117) u127 127),(R Z6995 u28 28),(R u71 Z321 71)⟩,⟨Z1369,Z5237,Z1369,Z1369⟩,⟨(R u76 Z2287 76),(R (R Z5573 u93 93) u117 117),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3517,Z6210,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z586 76),(R Z4976 u93 93),(R (R Z7297 u28 28) u80 80),(R u76 Z586 76)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R Z5326 u90 90) u127 127),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨Z2611,(R (R Z5662 u100 100) u127 127),Z2611,Z2611⟩,⟨Z3759,Z6416,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z843 65),(R Z5064 u84 84),Z7614,(R u65 Z843 65)⟩,⟨(R Z1842 u52 52),(R (R Z5391 u90 90) u109 109),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R Z5785 u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨(R Z4090 u109 109),Z6664,(R Z4090 u109 109),(R Z4090 u109 109)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4405 u93 93) u117 117),Z6859,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z5178 u84 84),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2188,(R Z5515 u93 93),Z2188,Z2188⟩,⟨Z3339,Z6056,Z3339,Z3339⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4924,(R Z7074 u80 80),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1393,Z5262,Z1393,Z1393⟩,⟨Z2402,(R (R Z5590 u100 100) u109 109),Z2402,Z2402⟩,⟨Z3579,Z6262,Z3579,Z3579⟩⟩,⟨⟨(R Z625 u15 15),(R Z4992 u100 100),(R (R Z7413 u28 28) u80 80),(R Z625 u15 15)⟩,⟨(R u65 Z1703 65),(R Z5342 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2649 116),(R (R Z5685 u100 100) u109 109),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3803,Z6464,Z3803,Z3803⟩⟩,⟨⟨Z889,(R (R (R Z5080 u84 84) u90 90) u109 109),(R Z7747 u28 28),Z889⟩,⟨Z1924,(R (R Z5408 u90 90) u117 117),Z1924,Z1924⟩,⟨(R u121 Z2953 121),(R (R Z5828 u109 109) u117 117),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4151 u84 84),Z6723,(R Z4151 u84 84),(R Z4151 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4259 u90 90) u93 93),Z6756,(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R (R (R Z5111 u84 84) u93 93) u117 117),Z7812,(R Z964 u84 84)⟩,⟨(R u7 Z1990 7),(R Z5429 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),(R (R Z5871 u117 117) u127 127),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4470 u100 100),Z6895,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u24 Z1195 24),(R Z5202 u90 90),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2236,(R Z5540 u93 93),Z2236,Z2236⟩,⟨Z3415,Z6120,Z3415,Z3415⟩⟩,⟨⟨(R Z462 u12 12),(R Z4945 u90 90),Z7148,(R Z462 u12 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5296,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5615,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3663,(R Z6322 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5020 u127 127),(R Z7522 u28 28),(R (R Z699 u80 80) u94 94)⟩,⟨Z1758,(R (R (R Z5362 u90 90) u100 100) u127 127),Z1758,Z1758⟩,⟨(R u126 Z2813 126),Z5736,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3860,Z6572,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4300 u90 90) u117 117),Z6794,(R u65 Z30 65)⟩,⟨Z1044,(R (R Z5129 u84 84) u100 100),Z1044,Z1044⟩,⟨(R u57 Z2089 57),(R (R Z5453 u100 100) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5990 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z294,Z4602,Z6951,Z294⟩,⟨(R u121 Z1276 121),(R Z5224 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,(R (R Z5561 u93 93) u109 109),Z2259,Z2259⟩,⟨Z3472,Z6178,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z525 76),(R Z4962 u117 117),Z7219,(R u76 Z525 76)⟩,⟨(R Z1600 u93 93),(R Z5314 u90 90),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2556 u117 117),(R Z5637 u127 127),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3727,Z6372,Z3727,Z3727⟩⟩,⟨⟨(R (R Z781 u12 12) u15 15),(R Z5050 u127 127),(R Z7589 u28 28),(R (R Z781 u12 12) u15 15)⟩,⟨Z1791,(R Z5379 u90 90),Z1791,Z1791⟩,⟨Z2839,Z5772,Z2839,Z2839⟩,⟨(R Z3903 u84 84),Z6628,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4379 u93 93),(R Z6839 u28 28),(R u65 Z62 65)⟩,⟨Z1108,(R Z5155 u84 84),Z1108,Z1108⟩,⟨(R Z2160 u58 58),(R Z5493 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3318,Z6032,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z328 71),(R Z4908 u84 84),Z7016,(R u71 Z328 71)⟩,⟨Z1375,Z5241,Z1375,Z1375⟩,⟨Z2313,(R Z5578 u93 93),Z2313,Z2313⟩,⟨Z3524,Z6222,Z3524,Z3524⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4980,(R Z7322 u28 28),(R (R u76 Z593 76) u80 80)⟩,⟨Z1659,(R (R Z5330 u90 90) u93 93),Z1659,Z1659⟩,⟨Z2633,(R (R Z5668 u100 100) u117 117),Z2633,Z2633⟩,⟨Z3775,Z6424,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z851 65),(R Z5068 u84 84),(R Z7645 u28 28),(R u65 Z851 65)⟩,⟨Z1873,(R (R Z5395 u90 90) u109 109),Z1873,Z1873⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z5791 u109 109),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,⟨Z4114,Z6692,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4409 u93 93),Z6865,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5183 u84 84) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2198,(R Z5519 u93 93),Z2198,Z2198⟩,⟨Z3353,Z6072,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z398 1),Z4928,(R Z7085 u28 28),(R u1 Z398 1)⟩,⟨(R u76 Z1439 76),Z5270,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2409,(R Z5595 u100 100),Z2409,Z2409⟩,⟨Z3610,Z6270,Z3610,Z3610⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R (R Z4998 u100 100) u117 117),(R (R Z7444 u28 28) u80 80),(R (R Z650 u93 93) u109 109)⟩,⟨Z1713,(R Z5346 u90 90),Z1713,Z1713⟩,⟨(R u116 Z2694 116),(R Z5691 u100 100),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3821,Z6480,Z3821,Z3821⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z7753 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5412 u90 90) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),(R (R Z5833 u109 109) u117 117),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4171 u84 84),Z6728,(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4267 u90 90) u100 100),(R Z6764 u80 80),(R u1 Z18 1)⟩,⟨Z969,(R (R Z5115 u84 84) u100 100),Z7827,Z969⟩,⟨(R u7 Z1996 7),Z5436,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3033 57),Z5960,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z247,Z4514,Z6909,Z247⟩,⟨(R u24 Z1200 24),(R Z5206 u90 90),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2240,(R (R Z5547 u93 93) u117 117),Z2240,Z2240⟩,⟨Z3425,Z6136,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z477 76),(R Z4949 u90 90),Z7154,(R u76 Z477 76)⟩,⟨Z1555,(R Z5302 u127 127),Z1555,Z1555⟩,⟨(R u104 Z2491 104),(R Z5621 u117 117),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3672,(R Z6338 u80 80),Z3672,Z3672⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5027,(R Z7528 u28 28),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1762 u100 100),(R Z5366 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2825,(R Z5748 u117 117),Z2825,Z2825⟩,⟨Z3864,Z6586,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4308 u90 90),Z6800,(R u65 Z34 65)⟩,⟨Z1050,(R (R Z5136 u84 84) u100 100),Z1050,Z1050⟩,⟨(R u121 Z2112 121),Z5466,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3197 126),Z6000,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z298,(R (R Z4636 u109 109) u117 117),Z6963,Z298⟩,⟨(R u30 Z1305 30),(R Z5228 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2271,(R (R (R Z5565 u93 93) u109 109) u127 127),Z2271,Z2271⟩,⟨Z3498,Z6188,Z3498,Z3498⟩⟩,⟨⟨Z535,(R Z4968 u93 93),(R Z7249 u28 28),Z535⟩,⟨(R Z1604 u127 127),(R Z5318 u90 90),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z5644,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3737,Z6386,Z3737,Z3737⟩⟩,⟨⟨(R u1 Z814 1),(R Z5056 u127 127),(R Z7594 u28 28),(R u1 Z814 1)⟩,⟨(R Z1815 u100 100),(R Z5383 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2848,Z5777,Z2848,Z2848⟩,⟨(R Z4050 u84 84),Z6640,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4387 u93 93),(R Z6844 u28 28),(R u65 Z66 65)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5160 u84 84),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2171,(R (R Z5505 u117 117) u127 127),Z2171,Z2171⟩,⟨Z3322,Z6040,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4913 u84 84) u109 109),Z7054,(R u7 Z335 7)⟩,⟨Z1381,Z5245,Z1381,Z1381⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5582 u93 93) u117 117),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3547,(R Z6234 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4984,(R Z7358 u28 28),(R (R u76 Z598 76) u80 80)⟩,⟨(R u1 Z1674 1),(R (R Z5334 u90 90) u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2640 116),(R (R Z5672 u100 100) u109 109),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3782,Z6436,Z3782,Z3782⟩⟩,⟨⟨Z859,(R (R Z5072 u84 84) u127 127),Z7672,Z859⟩,⟨Z1893,(R (R Z5399 u90 90) u117 117),Z1893,Z1893⟩,⟨(R u57 Z2945 57),Z5800,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4124 u84 84),Z6708,(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4418 u93 93) u127 127),Z6878,Z157⟩,⟨(R u71 Z1169 71),(R (R Z5188 u84 84) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2212,(R (R Z5523 u93 93) u100 100),Z2212,Z2212⟩,⟨Z3373,Z6086,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z418 65),Z4932,Z7099,(R u65 Z418 65)⟩,⟨(R u30 Z1455 30),(R Z5277 u109 109),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨(R Z2425 u15 15),Z5599,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3632,Z6284,Z3632,Z3632⟩⟩,⟨⟨Z654,Z5003,(R Z7461 u80 80),Z654⟩,⟨Z1724,(R Z5350 u90 90),Z1724,Z1724⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),(R Z5699 u100 100),(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,⟨Z3826,(R Z6534 u28 28),Z3826,Z3826⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5088 u84 84) u93 93),Z7769,(R (R Z916 u84 84) u90 90)⟩,⟨(R u104 Z1953 104),(R (R Z5416 u90 90) u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2961 121),Z5838,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4186 u84 84) u127 127),(R Z6733 u80 80),(R (R Z4186 u84 84) u127 127),(R (R Z4186 u84 84) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4201,Z6744,(R u1 Z6 1)⟩,⟨Z928,(R (R Z5102 u84 84) u93 93),Z7781,Z928⟩,⟨(R u104 Z1961 104),(R Z5422 u93 93),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5846 u127 127),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z166 u12 12),Z4425,Z6887,(R Z166 u12 12)⟩,⟨(R Z1177 u88 88),(R Z5195 u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2223,(R (R (R Z5528 u93 93) u100 100) u117 117),Z2223,Z2223⟩,⟨Z3384,Z6104,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4938 u90 90) u93 93),(R Z7128 u28 28),(R u65 Z428 65)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5285 u109 109),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2449 u103 103) u109 109),Z5606,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3647,(R Z6300 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u30 Z664 30),(R Z5011 u127 127),(R Z7473 u80 80),(R u30 Z664 30)⟩,⟨Z1735,(R (R (R Z5355 u90 90) u100 100) u109 109),Z1735,Z1735⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z5706 u100 100) u127 127),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3833,(R Z6546 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4279 u90 90),(R (R Z6783 u28 28) u80 80),(R u65 Z23 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5122 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u104 Z2076 104),(R Z5444 u100 100),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z3058 121),(R Z5970 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z287,Z4566,(R Z6933 u80 80),Z287⟩,⟨(R u24 Z1207 24),Z5216,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2245,(R Z5552 u93 93),Z2245,Z2245⟩,⟨Z3443,Z6156,Z3443,Z3443⟩⟩,⟨⟨Z493,Z4955,Z7180,Z493⟩,⟨Z1566,(R Z5307 u117 117),Z1566,Z1566⟩,⟨(R u57 Z2515 57),(R (R Z5628 u109 109) u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3710,Z6352,Z3710,Z3710⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5035 u109 109) u127 127),Z7546,(R u71 Z749 71)⟩,⟨Z1770,(R (R Z5372 u90 90) u127 127),Z1770,Z1770⟩,⟨Z2830,Z5758,Z2830,Z2830⟩,⟨Z3881,Z6604,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4322 u100 100),Z6811,(R u1 Z39 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5146 u84 84),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2131 u109 109),(R Z5472 u127 127),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6014,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4674,(R Z6992 u28 28),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),(R Z5233 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2280,(R Z5570 u93 93),Z2280,Z2280⟩,⟨Z3506,Z6204,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z580 76),(R Z4973 u93 93),Z7266,(R u76 Z580 76)⟩,⟨(R u24 Z1614 24),(R (R Z5323 u90 90) u117 117),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨Z2596,(R (R Z5649 u117 117) u127 127),Z2596,Z2596⟩,⟨Z3756,Z6404,Z3756,Z3756⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5061 u84 84) u100 100),Z7609,(R u1 Z825 1)⟩,⟨Z1827,(R Z5388 u90 90),Z1827,Z1827⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z5782 u127 127),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,⟨Z4069,Z6658,Z4069,Z4069⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4399 u93 93),Z6852,(R u65 Z71 65)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z5172 u84 84),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨Z2185,(R Z5512 u93 93),Z2185,Z2185⟩,⟨Z3333,Z6050,Z3333,Z3333⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R Z4921 u90 90),Z7064,(R u24 (R u7 Z342 7) 24)⟩,⟨Z1390,(R (R Z5257 u100 100) u127 127),Z1390,Z1390⟩,⟨(R u126 Z2393 126),(R Z5587 u100 100),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3570,Z6248,Z3570,Z3570⟩⟩,⟨⟨(R Z620 u15 15),Z4989,(R Z7403 u80 80),(R Z620 u15 15)⟩,⟨(R u65 Z1698 65),(R (R (R Z5339 u90 90) u93 93) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2646 116),(R Z5678 u100 100),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3789,(R Z6454 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z879,(R (R Z5077 u84 84) u90 90),(R Z7741 u28 28),Z879⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z5405 u90 90),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨(R u121 Z2950 121),(R Z5817 u109 109),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R (R Z4142 u84 84) u100 100),Z6717,(R (R Z4142 u84 84) u100 100),(R (R Z4142 u84 84) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4246,(R Z6749 u80 80),(R u1 Z11 1)⟩,⟨Z943,(R (R Z5108 u84 84) u93 93),Z7800,Z943⟩,⟨(R u104 Z1966 104),(R Z5426 u93 93),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z3020 57),(R Z5852 u127 127),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4434,Z6892,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u24 Z1189 24),(R Z5199 u90 90),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2232,(R Z5532 u93 93),Z2232,Z2232⟩,⟨Z3390,Z6114,Z3390,Z3390⟩⟩,⟨⟨Z459,(R Z4942 u90 90),(R Z7136 u28 28),Z459⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5290 u109 109),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2454,Z5611,Z2454,Z2454⟩,⟨Z3656,(R Z6316 u80 80),Z3656,Z3656⟩⟩,⟨⟨Z685,(R Z5017 u117 117),Z7497,Z685⟩,⟨Z1755,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1755,Z1755⟩,⟨(R Z2745 u61 61),Z5723,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3854,(R Z6560 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4288 u90 90),(R Z6787 u80 80),(R u65 Z27 65)⟩,⟨Z1034,(R (R Z5126 u84 84) u127 127),Z1034,Z1034⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z5449 u100 100),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z5978,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z291,(R Z4590 u109 109),(R Z6942 u80 80),Z291⟩,⟨(R u57 Z1248 57),(R Z5221 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,(R Z5557 u93 93),Z2253,Z2253⟩,⟨Z3469,Z6172,Z3469,Z3469⟩⟩,⟨⟨(R Z519 u15 15),Z4959,Z7207,(R Z519 u15 15)⟩,⟨(R Z1579 u15 15),(R Z5311 u127 127),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u121 Z2542 121),Z5632,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3718,(R Z6364 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z774,Z5040,Z7563,Z774⟩,⟨Z1788,(R Z5376 u90 90),Z1788,Z1788⟩,⟨Z2836,Z5768,Z2836,Z2836⟩,⟨Z3885,Z6618,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4371 u93 93),(R Z6819 u28 28),(R u1 Z43 1)⟩,⟨(R u24 Z1079 24),(R Z5151 u84 84),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2151,Z5488,Z2151,Z2151⟩,⟨(R (R Z3234 u61 61) u64 64),Z6026,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4904 u84 84),(R Z7000 u28 28),(R u71 Z324 71)⟩,⟨Z1370,Z5238,Z1370,Z1370⟩,⟨(R Z2289 u100 100),(R Z5575 u93 93),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3519,Z6212,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z587 76),(R Z4977 u93 93),(R Z7299 u80 80),(R u76 Z587 76)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R Z5327 u90 90) u93 93),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2613,(R Z5663 u100 100),Z2613,Z2613⟩,⟨Z3760,Z6418,Z3760,Z3760⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5065 u84 84) u109 109),Z7615,(R u65 Z845 65)⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R Z5392 u90 90) u109 109),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2878,(R Z5787 u127 127),Z2878,Z2878⟩,⟨Z4094,Z6670,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4406 u93 93) u117 117),Z6860,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5179 u84 84) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2189,(R Z5516 u93 93),Z2189,Z2189⟩,⟨Z3341,(R Z6062 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z387,(R Z4925 u100 100),(R Z7075 u80 80),Z387⟩,⟨(R u76 Z1426 76),Z5266,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2404,(R Z5591 u100 100),Z2404,Z2404⟩,⟨Z3591,Z6264,Z3591,Z3591⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4994 u100 100) u109 109),(R Z7415 u80 80),(R Z646 u93 93)⟩,⟨(R u65 Z1704 65),(R Z5343 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R (R (R Z5686 u100 100) u109 109) u127 127),Z2658,Z2658⟩,⟨Z3805,Z6468,Z3805,Z3805⟩⟩,⟨⟨Z897,(R (R Z5081 u84 84) u90 90),(R Z7748 u28 28),Z897⟩,⟨Z1931,(R Z5409 u90 90),Z1931,Z1931⟩,⟨(R u121 Z2954 121),(R Z5829 u109 109),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4154 u84 84),Z6724,(R Z4154 u84 84),(R Z4154 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4260 u90 90) u93 93),Z6757,(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R (R Z5112 u84 84) u93 93),Z7814,(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),(R Z5431 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3030 57),Z5954,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4473 u100 100),Z6897,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u24 Z1197 24),(R Z5203 u90 90),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2237,(R (R Z5541 u93 93) u127 127),Z2237,Z2237⟩,⟨Z3417,Z6124,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z467 76),(R Z4946 u90 90),Z7149,(R u76 Z467 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5297 u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5616 u127 127),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3666,(R Z6324 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5021 u109 109),(R Z7523 u28 28),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1759 u100 100),(R Z5363 u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2815 126),Z5741,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3861,Z6574,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4304 u90 90),(R Z6796 u28 28),(R u65 Z31 65)⟩,⟨Z1046,(R (R Z5132 u84 84) u100 100),Z1046,Z1046⟩,⟨(R u57 Z2091 57),(R Z5460 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u116 Z3105 116),(R Z5992 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z295,Z4603,Z6955,Z295⟩,⟨(R u121 Z1277 121),(R Z5225 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2264 u12 12),(R (R (R Z5562 u93 93) u109 109) u117 117),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3473,Z6180,Z3473,Z3473⟩⟩,⟨⟨(R u76 Z526 76),(R Z4965 u127 127),Z7220,(R u76 Z526 76)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5315 u90 90) u100 100),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2560,Z5638,Z2560,Z2560⟩,⟨Z3729,Z6374,Z3729,Z3729⟩⟩,⟨⟨(R Z782 u15 15),(R Z5051 u117 117),(R Z7590 u28 28),(R Z782 u15 15)⟩,⟨Z1805,(R Z5380 u90 90),Z1805,Z1805⟩,⟨Z2840,(R Z5773 u127 127),Z2840,Z2840⟩,⟨Z3931,Z6630,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4380 u93 93),(R Z6840 u28 28),(R u65 Z63 65)⟩,⟨Z1109,(R (R Z5156 u84 84) u127 127),Z1109,Z1109⟩,⟨(R (R Z2161 u46 46) u58 58),Z5494,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3319,Z6034,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4909 u84 84) u100 100),Z7018,(R u71 Z330 71)⟩,⟨Z1376,Z5242,Z1376,Z1376⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5579 u93 93),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3525,Z6224,Z3525,Z3525⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4981,(R Z7353 u28 28),(R (R u76 Z594 76) u80 80)⟩,⟨(R u1 Z1663 1),(R (R Z5331 u90 90) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u52 52),(R Z5669 u100 100),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3776,Z6426,Z3776,Z3776⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5069 u84 84) u117 117),Z7660,(R u65 Z853 65)⟩,⟨Z1879,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1879,Z1879⟩,⟨(R u57 Z2939 57),(R Z5794 u109 109),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4121 u84 84),Z6698,(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4411 u93 93),Z6866,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5184 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2200,(R (R Z5520 u93 93) u127 127),Z2200,Z2200⟩,⟨Z3355,Z6074,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z401 1),(R Z4929 u109 109),Z7087,(R u1 Z401 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5272,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2413,(R Z5596 u100 100),Z2413,Z2413⟩,⟨Z3611,Z6272,Z3611,Z3611⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5000 u100 100),(R (R Z7445 u28 28) u80 80),(R (R Z651 u93 93) u109 109)⟩,⟨Z1714,(R Z5347 u90 90),Z1714,Z1714⟩,⟨(R u116 Z2697 116),(R (R Z5692 u100 100) u127 127),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3823,Z6484,Z3823,Z3823⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5085 u84 84) u90 90),(R Z7755 u28 28),(R Z913 u84 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5413 u90 90) u117 117),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2958 121),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z4176 u84 84) u117 117),Z6730,(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4272 u90 90),(R Z6769 u28 28),(R u65 Z19 65)⟩,⟨(R u24 Z971 24),(R Z5117 u84 84),Z7831,(R u24 Z971 24)⟩,⟨(R u7 Z1997 7),Z5438,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3034 57),Z5962,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z267,Z4530,(R Z6922 u28 28),Z267⟩,⟨(R u24 Z1201 24),(R (R Z5207 u90 90) u127 127),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2241,(R Z5548 u93 93),Z2241,Z2241⟩,⟨Z3427,Z6138,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z479 76),(R Z4950 u90 90),Z7155,(R u76 Z479 76)⟩,⟨Z1557,(R Z5303 u117 117),Z1557,Z1557⟩,⟨(R (R Z2503 u80 80) u128 128),Z5622,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3675,(R Z6340 u80 80),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z742 71),(R Z5028 u127 127),(R Z7530 u28 28),(R u71 Z742 71)⟩,⟨Z1763,(R Z5367 u90 90),Z1763,Z1763⟩,⟨Z2826,(R Z5752 u127 127),Z2826,Z2826⟩,⟨Z3866,Z6588,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4309 u90 90) u127 127),Z6802,Z35⟩,⟨(R Z1070 u93 93),(R (R (R Z5137 u84 84) u100 100) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2117 121),Z5467,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3198 126),Z6002,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4650,Z6964,(R u7 Z305 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5229 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u76 Z2272 76),(R Z5566 u93 93),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3500,(R Z6194 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z545,(R Z4969 u93 93),(R Z7250 u28 28),Z545⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5319 u90 90) u109 109),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5645,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3738,Z6390,Z3738,Z3738⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5057 u84 84) u90 90),(R Z7596 u28 28),(R u1 Z817 1)⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5384 u90 90),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2849,(R Z5778 u127 127),Z2849,Z2849⟩,⟨(R Z4057 u90 90),Z6642,(R Z4057 u90 90),(R Z4057 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4388 u93 93),(R Z6845 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5167 u84 84) u109 109),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2173,(R Z5508 u127 127),Z2173,Z2173⟩,⟨Z3323,(R Z6042 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z336 7),(R Z4914 u84 84),Z7055,(R u7 Z336 7)⟩,⟨Z1384,(R Z5246 u127 127),Z1384,Z1384⟩,⟨(R u126 Z2386 126),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3548,(R Z6236 u80 80),Z3548,Z3548⟩⟩,⟨⟨Z599,Z4985,Z7377,Z599⟩,⟨(R u65 Z1689 65),(R (R Z5335 u90 90) u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2642 116),(R Z5673 u100 100),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3783,Z6438,Z3783,Z3783⟩⟩,⟨⟨Z864,(R (R Z5073 u84 84) u90 90),Z7674,Z864⟩,⟨Z1894,(R Z5400 u90 90),Z1894,Z1894⟩,⟨(R u57 Z2946 57),Z5805,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4131 u84 84),Z6713,(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4419 u93 93) u127 127),Z6880,Z160⟩,⟨(R u71 Z1171 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2213,(R (R (R Z5524 u93 93) u100 100) u109 109),Z2213,Z2213⟩,⟨Z3375,Z6090,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z421 65),(R Z4933 u117 117),Z7100,(R u65 Z421 65)⟩,⟨Z1461,Z5278,Z1461,Z1461⟩,⟨(R Z2426 u15 15),Z5601,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3633,Z6292,Z3633,Z3633⟩⟩,⟨⟨(R u30 Z655 30),(R Z5004 u109 109),(R Z7465 u80 80),(R u30 Z655 30)⟩,⟨Z1725,(R (R Z5351 u90 90) u127 127),Z1725,Z1725⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),(R (R Z5701 u100 100) u127 127),(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,⟨Z3827,(R Z6536 u28 28),Z3827,Z3827⟩⟩,⟨⟨Z917,(R Z5089 u84 84),Z7772,Z917⟩,⟨(R u104 Z1954 104),(R (R Z5417 u90 90) u127 127),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2962 121),Z5841,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4187 u84 84) u127 127),Z6735,(R (R Z4187 u84 84) u127 127),(R (R Z4187 u84 84) u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40665 ok40665)
