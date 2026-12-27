import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s32267 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 117653515730955) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 1026920777309929512) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 137998105378828) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 7969741118750436147220) (lf 811091) (lf 811091))) (node (node (lf 109960827576454) (lf 136347495383047) (lf 109960827576454) (lf 109960827576454)) (node (lf 130303739076749) (lf 7822320301741961707564) (lf 130303739076749) (lf 130303739076749)) (node (lf 14295916691) (lf 1130496976098770982) (lf 14295916691) (lf 14295916691)) (node (lf 3252619) (lf 122058139975706) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 954863182198259736) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 954873077803057210) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136354006204616) (lf 5682227753418909384712) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309867) (lf 91266445000742) (lf 3309867) (lf 3309867))) (node (node (lf 10604470418) (lf 774704903854850076) (lf 10604470418) (lf 10604470418)) (node (lf 125907571875973) (lf 9150548947436481200212) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273252903) (lf 7969903241739952013320) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408225) (lf 999917878088761418) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1335431) (lf 1035913683047514123) (lf 1335431) (lf 1335431)) (node (lf 30239724199971) (lf 1026930672914726952) (lf 30239724199971) (lf 30239724199971)) (node (lf 130305886871693) (lf 1130534358286712852) (lf 130305886871693) (lf 130305886871693)) (node (lf 958549) (lf 8781587009179482718228) (lf 958549) (lf 958549))) (node (node (lf 112711552966797) (lf 1035945571099918422) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 954857686116761644) (lf 7449600047) (lf 7449600047)) (node (lf 990910679573217428) (lf 1130507971483648042) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3178765) (lf 972878685319921696) (lf 3178765) (lf 3178765))) (node (node (lf 14295408787) (lf 954873077803057176) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 1026938369496236090) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 7674521149379438624776) (lf 6241820749) (lf 6241820749)) (node (lf 3440955) (lf 972885277557686320) (lf 3440955) (lf 3440955))) (node (node (lf 121506840682645) (lf 963856087936090140) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821732469624815622) (lf 1117010363385987158) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 7453151215494289850380) (lf 66527500754985) (lf 66527500754985)) (lf 3359083))) (node (node (node (lf 4630814725) (lf 136348502523944) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 117653784674344) (lf 57727649128487) (lf 57727649128487)) (node (lf 7449731147) (lf 1130493676758532122) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 747680006213517334) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302663) (lf 918820090991050776) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 100061598400566) (lf 12282388643) (lf 12282388643)) (node (lf 1108004270019068054) (lf 16846143672) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3326229) (lf 7969741127546529169444) (lf 3326229) (lf 3326229))) (node (node (lf 118209782210711) (lf 117653784674328) (lf 118209782210711) (lf 118209782210711)) (node (lf 4765294659) (lf 7896161336625625464904) (lf 4765294659) (lf 4765294659)) (node (lf 193520221159456) (lf 6125057697579801018376) (lf 193520221159456) (lf 193520221159456)) (node (lf 3260743) (lf 130854232637510) (lf 3260743) (lf 3260743))) (node (node (lf 10805829783) (lf 918820093004709916) (lf 10805829783) (lf 10805829783)) (node (lf 44535120437257) (lf 1130488177992351752) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742797) (lf 7969732107153134878732) (lf 7315742797) (lf 7315742797)) (lf 3473785))) (node (node (node (lf 1122439) (lf 1026920777309929483) (lf 1122439) (lf 1122439)) (node (lf 95669055742114) (lf 7822239236948668891180) (lf 95669055742114) (lf 95669055742114)) (node (lf 114912858317001) (lf 1130496975696117792) (lf 114912858317001) (lf 114912858317001)) (node (lf 761917) (lf 122055857586198) (lf 761917) (lf 761917))) (node (node (lf 5436088337) (lf 126450682626072) (lf 5436088337) (lf 5436088337)) (node (lf 11437512784544503578646) (lf 9150503894947532996662) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426865737) (lf 16846143558) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178785) (lf 972868784883105830) (lf 3178785) (lf 3178785))) (node (node (lf 10330573015638421454868) (lf 819740897712603164) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 55530505150469) (lf 8486457149184428113996) (lf 55530505150469) (lf 55530505150469)) (node (lf 57731139018789) (lf 882806691161735176) (lf 57731139018789) (lf 57731139018789)) (node (lf 3424597) (lf 936856480001867844) (lf 3424597) (lf 3424597))) (node (node (lf 1335331) (lf 819749693805658152) (lf 1335331) (lf 1335331)) (node (lf 118760746287240) (lf 1130484879725854732) (lf 118760746287240) (lf 118760746287240)) (node (lf 7449927759) (lf 999910177346502668) (lf 7449927759) (lf 7449927759)) (lf 3473791)))) (node (node (node (node (lf 155659) (lf 126452897726488) (lf 155659) (lf 155659)) (node (lf 11611185315) (lf 109955995090984) (lf 11611185315) (lf 11611185315)) (node (lf 42336231399437) (lf 1130491477332590612) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 122058139926548) (lf 2023651) (lf 2023651))) (node (node (lf 352267) (lf 954873081225707592) (lf 352267) (lf 352267)) (node (lf 1062944631225090188) (lf 9150485875051465343020) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 46734814781461) (lf 1130511269750145062) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 936833390257684506) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 100062672109592) (lf 12013756563) (lf 12013756563)) (node (lf 16711622839) (lf 112156226453562) (lf 16711622839) (lf 16711622839)) (node (lf 1558296054712647706) (lf 7969624018563054534664) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 3522861) (lf 972868785957175334) (lf 3522861) (lf 3522861))) (node (node (lf 33537319477275) (lf 9150359765465805717532) (lf 33537319477275) (lf 33537319477275)) (node (lf 125908377182341) (lf 1026937270387376212) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 972852293282758664) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539297) (lf 122060287049816) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1597603) (lf 100064618266664) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 954875276826345512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886822541) (lf 1130494776001740822) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147479) (lf 828747003898052630) (lf 8121147479) (lf 8121147479))) (node (node (lf 918828892453732493) (lf 1117010364392734806) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819226791) (lf 9150548925446248644652) (lf 12819226791) (lf 12819226791)) (node (lf 1761367) (lf 138003608846378) (lf 1761367) (lf 1761367)) (node (lf 3293453) (lf 882793492593016864) (lf 3293453) (lf 3293453))) (node (node (lf 14295408773) (lf 1035937872303685656) (lf 14295408773) (lf 14295408773)) (node (lf 4228309023) (lf 125351037190202) (lf 4228309023) (lf 4228309023)) (node (lf 14832803997) (lf 5903651732698609958920) (lf 14832803997) (lf 14832803997)) (node (lf 3244351) (lf 122060286918704) (lf 3244351) (lf 3244351))) (node (node (lf 990879889489084564) (lf 85769020981276) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 44535120453701) (lf 126450951569498) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731139051561) (lf 666609717644263436) (lf 57731139051561) (lf 57731139051561)) (lf 3506539))) (node (node (node (lf 13221568645) (lf 918828891043889196) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 126450683035688) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040730831) (lf 138001058578458) (lf 16040730831) (lf 16040730831)) (node (lf 13872496543863466164312) (lf 882806692101259286) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695903) (lf 1026906483658555416) (lf 1695903) (lf 1695903)) (node (lf 12013838485) (lf 7527172402059630149686) (lf 12013838485) (lf 12013838485)) (node (lf 5973401685) (lf 1130514569895690302) (lf 5973401685) (lf 5973401685)) (node (lf 3277079) (lf 101166076002340) (lf 3277079) (lf 3277079))) (node (node (lf 963870386419851398) (lf 1117010363385823256) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 13624713411) (lf 954873079279550536) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 738665112659066888) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 122060287705176) (lf 3195211) (lf 3195211))) (node (node (lf 12819095707) (lf 8486457122796149047324) (lf 12819095707) (lf 12819095707)) (node (lf 57730333810761) (lf 1130496974085505032) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315497005) (lf 828755799320117260) (lf 7315497005) (lf 7315497005)) (lf 3219847))) (node (node (node (lf 40133852209157) (lf 100062672109579) (lf 40133852209157) (lf 40133852209157)) (node (lf 11678343330) (lf 819749697295401004) (lf 11678343330) (lf 11678343330)) (node (lf 114912724066449) (lf 1130514567882424352) (lf 114912724066449) (lf 114912724066449)) (node (lf 1941725) (lf 999917874599100438) (lf 1941725) (lf 1941725))) (node (node (lf 14026940557) (lf 94561892663320) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 9150539923744552026166) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973286937) (lf 122059347632202) (lf 5973286937) (lf 5973286937)) (node (lf 3178789) (lf 101166210400294) (lf 3178789) (lf 3178789))) (node (node (lf 32437539397651) (lf 954848888546983964) (lf 32437539397651) (lf 32437539397651)) (node (lf 97926681115941660810297348) (lf 1026932871938129996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076771388835266596) (lf 122058139828232) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3408215) (lf 7969930296323065118788) (lf 3408215) (lf 3408215))) (node (node (lf 3422904355) (lf 954857684640038952) (lf 3422904355) (lf 3422904355)) (node (lf 58829174317131) (lf 1130494775330652172) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040911023) (lf 7674521155976508391444) (lf 16040911023) (lf 16040911023)) (lf 2684551175)))) (node (node (node (node (lf 548883) (lf 136348502523928) (lf 548883) (lf 548883)) (node (lf 15369347237) (lf 6040272936) (lf 15369347237) (lf 15369347237)) (node (lf 100344237589254090412032012) (lf 137998641790996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056403) (lf 7674728321559367811092) (lf 2056403) (lf 2056403))) (node (node (lf 80999653353768227677749252) (lf 1035937872303685643) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 8412634126500250615852) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726246480931749908) (lf 1130522264866586662) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3547567) (lf 6125057710773940551712) (lf 3547567) (lf 3547567))) (node (node (lf 46730922074131) (lf 116553870163992) (lf 46730922074131) (lf 46730922074131)) (node (lf 34638576050203) (lf 1117004865827602490) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810525) (lf 7969660047360073564168) (lf 1810525) (lf 1810525)) (node (lf 3309873) (lf 972870983906361386) (lf 3309873) (lf 3309873))) (node (node (lf 85837127663781805736280076) (lf 7822239228152575868956) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412670170696942895236) (lf 1026938369496268886) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 130857387704486) (lf 6051198665889813790732) (lf 130857387704486) (lf 130857387704486)) (lf 3457381))) (node (node (node (lf 1409359877) (lf 109960223064104) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 112157300195368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8707854109071898132620) (lf 1130507970141470742) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974903) (lf 7010483406417541988374) (lf 974903) (lf 974903))) (node (node (lf 385055) (lf 136347495645195) (lf 385055) (lf 385055)) (node (lf 11215841098488869093392) (lf 1116987273641672748) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 119311441748119) (lf 138001460478000) (lf 119311441748119) (lf 119311441748119)) (node (lf 3244303) (lf 972865486348402720) (lf 3244303) (lf 3244303))) (node (node (lf 47832446984211) (lf 1026932871938015256) (lf 47832446984211) (lf 47832446984211)) (node (lf 105015575691422) (lf 1035953265466703930) (lf 105015575691422) (lf 105015575691422)) (node (lf 122609909481630) (lf 6125039683181291503624) (lf 122609909481630) (lf 122609909481630)) (node (lf 3547567) (lf 104465953521726) (lf 3547567) (lf 3547567))) (node (node (lf 1302559) (lf 900805693421453340) (lf 1302559) (lf 1302559)) (node (lf 48933703852103) (lf 1117018059967381604) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030211084363) (lf 7674521151578461880332) (lf 61030211084363) (lf 61030211084363)) (lf 3359091))) (node (node (node (lf 11074183301) (lf 900819990092513334) (lf 11074183301) (lf 11074183301)) (node (lf 58827026571307) (lf 125351439925288) (lf 58827026571307) (lf 58827026571307)) (node (lf 1071978771065200842) (lf 1130514567479771162) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 136905775325369) (lf 122058139942934) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1140957193) (lf 100059182333976) (lf 1140957193) (lf 1140957193)) (node (lf 101167016476820) (lf 8412616117599299239990) (lf 101167016476820) (lf 101167016476820)) (node (lf 5973401673) (lf 1130534361105285182) (lf 5973401673) (lf 5973401673)) (node (lf 3195163) (lf 101166076461092) (lf 3195163) (lf 3195163))) (node (node (lf 48929945346069) (lf 136347495645208) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235375299) (lf 1117002666804461640) (lf 15235375299) (lf 15235375299)) (node (lf 7181492323) (lf 7674593206973476683784) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 882809985267433534) (lf 3457357) (lf 3457357))) (node (node (lf 14966841503) (lf 9150548916650155622428) (lf 14966841503) (lf 14966841503)) (node (lf 99135754527527676485861384) (lf 1130511267736879112) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676941) (lf 76972793659404) (lf 15906676941) (lf 15906676941)) (lf 3441021))) (node (node (node (lf 79791760533807327459983364) (lf 112155286781959) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26941055131661) (lf 954857684640153644) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1130534359092019232) (lf 1728595) (lf 1728595)) (node (lf 210014640652350) (lf 720660607472500762) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 936836693155217544) (lf 963864884028997656) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 105015642841255) (lf 9150548930943806783542) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762043093) (lf 138003609157712) (lf 136903762043093) (lf 136903762043093)) (node (lf 3227943) (lf 122058140074022) (lf 3227943) (lf 3227943))) (node (node (lf 50031738707987) (lf 85769020833820) (lf 50031738707987) (lf 50031738707987)) (node (lf 117111747289283) (lf 1026932872340865100) (lf 117111747289283) (lf 117111747289283)) (node (lf 129757741859012) (lf 882780298453483528) (lf 129757741859012) (lf 129757741859012)) (node (lf 3359067) (lf 972891874627551302) (lf 3359067) (lf 3359067))) (node (node (lf 12013838499) (lf 1035922479140667432) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 138001058463756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1949932) (lf 7674539170375017906196) (lf 1949932) (lf 1949932)) (lf 94560952975371)))) (node (node (node (node (lf 1204357) (lf 900805696441352220) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 136347495383080) (lf 1368103) (lf 1368103)) (node (lf 114912724082885) (lf 1130514567077117972) (lf 114912724082885) (lf 114912724082885)) (node (lf 1728691) (lf 81370840350740) (lf 1728691) (lf 1728691))) (node (node (lf 112710479126669) (lf 1035944471588290644) (lf 112710479126669) (lf 112710479126669)) (node (lf 4228243499) (lf 7896161321232462676012) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237781) (lf 1130534359494672422) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227913) (lf 747685503771656224) (lf 3227913) (lf 3227913))) (node (node (lf 83418980732527781374738436) (lf 126450682773528) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11584834533905444192282) (lf 1035944469373550650) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6241869853) (lf 675614714117668872) (lf 6241869853) (lf 6241869853)) (node (lf 3424567) (lf 7969930282029413957674) (lf 3424567) (lf 3424567))) (node (node (lf 88521223397517) (lf 9150404801462079504412) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630151028807) (lf 8486529212276024311894) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 828743704692031500) (lf 66527500755045) (lf 66527500755045)) (lf 3424615))) (node (node (node (lf 2483134469) (lf 9060433960) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 1026937269984591912) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436465227) (lf 138003608682518) (lf 5436465227) (lf 5436465227)) (node (lf 16712130791) (lf 999887088273063958) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 85764591550488) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 1035922479409578028) (lf 3959873587) (lf 3959873587)) (node (lf 122609976631447) (lf 16846143536) (lf 122609976631447) (lf 122609976631447)) (node (lf 3178773) (lf 999917875270189088) (lf 3178773) (lf 3178773))) (node (node (lf 84023517546408279848181766) (lf 1026937269984591896) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12752191648) (lf 1117019159478976570) (lf 12752191648) (lf 12752191648)) (node (lf 122609909481630) (lf 720650711867850760) (lf 122609909481630) (lf 122609909481630)) (node (lf 3342661) (lf 114361557975110) (lf 3342661) (lf 3342661))) (node (node (lf 2080595991) (lf 7822338307344378200092) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964745) (lf 16846143605) (lf 48933166964745) (lf 48933166964745)) (node (lf 13355938164705535475754) (lf 720652910891106316) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3375481))) (node (node (node (lf 73735) (lf 963870384875814966) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 136347495776296) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436448841) (lf 137999044902938) (lf 5436448841) (lf 5436448841)) (node (lf 16711876792) (lf 7969876227838769135638) (lf 16711876792) (lf 16711876792))) (node (node (lf 2214731785) (lf 116553870016536) (lf 2214731785) (lf 2214731785)) (node (lf 34638307680295) (lf 7822338321638029361206) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426882073) (lf 138003609059396) (lf 66526426882073) (lf 66526426882073)) (node (lf 3375389) (lf 972867686445547556) (lf 3375389) (lf 3375389))) (node (node (lf 18143619751945) (lf 126450951569432) (lf 18143619751945) (lf 18143619751945)) (node (lf 46734412161093) (lf 9150620998433449492552) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 7969759126551875895304) (lf 15504007363) (lf 15504007363)) (node (lf 3244369) (lf 7674755366246876266558) (lf 3244369) (lf 3244369))) (node (node (lf 10625473221738958618640) (lf 1026906484061798428) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 119311039013001) (lf 1130522262853320712) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449960551) (lf 7969876222341210996748) (lf 7449960551) (lf 7449960551)) (lf 3359103))) (node (node (node (lf 79174032212100) (lf 6040272907) (lf 79174032212100) (lf 79174032212100)) (node (lf 90673421238057828838834188) (lf 1035922479140782124) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5839151123) (lf 1130507971080994852) (lf 5839151123) (lf 5839151123)) (node (lf 3187075) (lf 828755800259641370) (lf 3187075) (lf 3187075))) (node (node (lf 1812127763) (lf 1116987273641295896) (lf 1812127763) (lf 1812127763)) (node (lf 7010591510958326464662) (lf 1026920777712959542) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 119311374647496) (lf 16846143592) (lf 119311374647496) (lf 119311374647496)) (node (lf 3457321) (lf 7969876236634862157862) (lf 3457321) (lf 3457321))) (node (node (lf 87421711769747) (lf 7379472334386467536924) (lf 87421711769747) (lf 87421711769747)) (node (lf 125907840344261) (lf 1117004865827848268) (lf 125907840344261) (lf 125907840344261)) (node (lf 129757741613220) (lf 936823494653034504) (lf 129757741613220) (lf 129757741613220)) (node (lf 3490139) (lf 118754235842630) (lf 3490139) (lf 3490139))) (node (node (lf 15235080355) (lf 900819985864507432) (lf 15235080355) (lf 15235080355)) (node (lf 13826097355) (lf 1130517865075179532) (lf 13826097355) (lf 13826097355)) (node (lf 958563) (lf 7969714097152671875092) (lf 958563) (lf 958563)) (lf 109960223064088))))) (node (node (node (node (node (lf 155653) (lf 9060433944) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 1035927976698888232) (lf 55528357437477) (lf 55528357437477)) (node (lf 59928820162635) (lf 1130534357749841932) (lf 59928820162635) (lf 59928820162635)) (node (lf 679987) (lf 101165002440724) (lf 679987) (lf 679987))) (node (node (lf 109960827576452) (lf 136348502523962) (lf 109960827576452) (lf 109960827576452)) (node (lf 95119165653132) (lf 900814489514475564) (lf 95119165653132) (lf 95119165653132)) (node (lf 14430134467) (lf 137999849750566) (lf 14430134467) (lf 14430134467)) (node (lf 3260675) (lf 882790194058133530) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 963870381587218456) (lf 10403111059) (lf 10403111059)) (node (lf 9076653868811560468630) (lf 963880277192015930) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398212635) (lf 5903588682303826657288) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375405) (lf 7969930279830390702118) (lf 3375405) (lf 3375405))) (node (node (lf 1286173) (lf 8412490002516081475612) (lf 1286173) (lf 1286173)) (node (lf 125908377247941) (lf 1026937269984641108) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029808136231) (lf 7969930263337716285448) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440993) (lf 972888577166475338) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597575) (lf 1116978477548142603) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 1035937872303685672) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301381) (lf 1130488178931875862) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023543) (lf 999917874464882708) (lf 2023543) (lf 2023543))) (node (node (lf 774704907479523460) (lf 1035945568885194763) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11745452199) (lf 9150539918246993887276) (lf 11745452199) (lf 11745452199)) (node (lf 972894631594852500) (lf 138000118366250) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3195149) (lf 122058140024864) (lf 3195149) (lf 3195149))) (node (node (lf 10537312389) (lf 963880277192015896) (lf 10537312389) (lf 10537312389)) (node (lf 4228341815) (lf 1035945568885194810) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 7969669054559328321544) (lf 6241820701) (lf 6241820701)) (node (lf 3473723) (lf 114354578571312) (lf 3473723) (lf 3473723))) (node (node (lf 121506840682637) (lf 85767947239452) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768226848774) (lf 1035953265466703962) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273269289) (lf 7674512144379207122956) (lf 57731273269289) (lf 57731273269289)) (lf 3391851))) (node (node (node (lf 9463472261) (lf 819749693805658123) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 1026938369496236072) (lf 57727112241161) (lf 57727112241161)) (node (lf 7449731143) (lf 1130494776270176282) (lf 7449731143) (lf 7449731143)) (node (lf 16577650871) (lf 7969741119849947774998) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433735) (lf 954848888546885656) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 1026920777309962294) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568621101206) (lf 16845832296) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3162391) (lf 747687705076613156) (lf 3162391) (lf 3162391))) (node (node (lf 819742003734659206) (lf 1026938369496236056) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033730115) (lf 954873078205808712) (lf 5033730115) (lf 5033730115)) (node (lf 193519952724000) (lf 738665108900970504) (lf 193519952724000) (lf 193519952724000)) (node (lf 3293511) (lf 111063023288394) (lf 3293511) (lf 3293511))) (node (node (lf 12819112095) (lf 9150503880653881835548) (lf 12819112095) (lf 12819112095)) (node (lf 57730333745221) (lf 1130491476527284232) (lf 57730333745221) (lf 57730333745221)) (node (lf 7315742765) (lf 738667311682322444) (lf 7315742765) (lf 7315742765)) (lf 3506553))) (node (node (node (lf 1237127) (lf 1035927978913873974) (lf 1237127) (lf 1237127)) (node (lf 95669055742114) (lf 819749696221659180) (lf 95669055742114) (lf 95669055742114)) (node (lf 14027448525) (lf 137999447097376) (lf 14027448525) (lf 14027448525)) (node (lf 1711431637323710524) (lf 82470351978518) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 5436219409) (lf 7113867288) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 7896161326730020814902) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 48933972287513) (lf 138004682096710) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211553) (lf 91266444820518) (lf 3211553) (lf 3211553))) (node (node (lf 10330573015638421454856) (lf 85765799608348) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 55531042021381) (lf 954875278302806092) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076773038304280644) (lf 101164197134344) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490133) (lf 972885277557702724) (lf 3490133) (lf 3490133))) (node (node (lf 2617548835) (lf 94561892663336) (lf 2617548835) (lf 2617548835)) (node (lf 118761216090248) (lf 1130488178260787212) (lf 118761216090248) (lf 118761216090248)) (node (lf 7449927727) (lf 999917873928011788) (lf 7449927727) (lf 7449927727)) (lf 3506559)))) (node (node (node (node (lf 286731) (lf 126450682494987) (lf 286731) (lf 286731)) (node (lf 125905692565667) (lf 112155286781992) (lf 125905692565667) (lf 125905692565667)) (node (lf 59928820162629) (lf 1130493676355878932) (lf 59928820162629) (lf 59928820162629)) (node (lf 2023635) (lf 7969849205141493235732) (lf 2023635) (lf 2023635))) (node (node (lf 614411) (lf 963880280480464968) (lf 614411) (lf 614411)) (node (lf 129753983254668) (lf 7822338316140471222316) (lf 129753983254668) (lf 129753983254668)) (node (lf 48933972254741) (lf 137999849930790) (lf 48933972254741) (lf 48933972254741)) (node (lf 3350935) (lf 84669375234074) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 1116992771199516696) (lf 14161240211) (lf 14161240211)) (node (lf 2039993) (lf 1026932871938015290) (lf 2039993) (lf 2039993)) (node (lf 1558296054712582170) (lf 828743704423596040) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 3178801) (lf 122056931606566) (lf 3178801) (lf 3178801))) (node (node (lf 15944730714125) (lf 819740897981153308) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412670172896167502018) (lf 9150611997831264501844) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 135805726941351) (lf 5534689831825006821388) (lf 135805726941351) (lf 135805726941351)) (node (lf 3375461) (lf 130856782774376) (lf 3375461) (lf 3375461)))) (node (node (node (lf 873787397950718084) (lf 100059182333963) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875298467) (lf 112156226453544) (lf 127005875298467) (lf 127005875298467)) (node (lf 8707854109071898132676) (lf 1130496975025029142) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147447) (lf 7010456384819777716246) (lf 8121147447) (lf 8121147447))) (node (node (lf 918828892453707908) (lf 1117010363385823243) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040452263) (lf 1026915279752085548) (lf 16040452263) (lf 16040452263)) (node (lf 48934106488855) (lf 138000118644778) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326221) (lf 7969876233336327274528) (lf 3326221) (lf 3326221))) (node (node (lf 954848892909928580) (lf 109958276907032) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732412989545260630046) (lf 126450683035706) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14832738461) (lf 828747002958528520) (lf 14832738461) (lf 14832738461)) (node (lf 3277119) (lf 118754235842608) (lf 3277119) (lf 3277119))) (node (node (lf 990879889489084556) (lf 1116978477548388380) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 48933166964805) (lf 1117019159478976602) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500509225) (lf 8781316788803793485836) (lf 66527500509225) (lf 66527500509225)) (lf 3285391))) (node (node (node (lf 10000375941) (lf 1035922479140667403) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 7114276904) (lf 57727649128457) (lf 57727649128457)) (node (lf 14966972619) (lf 1130507970409906202) (lf 14966972619) (lf 14966972619)) (node (lf 1693419988264583272) (lf 101165136658454) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1695919) (lf 85769020735512) (lf 1695919) (lf 1695919)) (node (lf 12416491669) (lf 7822320307239519846454) (lf 12416491669) (lf 12416491669)) (node (lf 48934106603593) (lf 1130517868430622782) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293463) (lf 972867685371478052) (lf 3293463) (lf 3293463))) (node (node (lf 7896026205551422750854) (lf 125351037190168) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14161584323) (lf 9150539933640156676168) (lf 14161584323) (lf 14161584323)) (node (lf 7181475939) (lf 747672308155727880) (lf 7181475939) (lf 7181475939)) (node (lf 3244363) (lf 118759604682840) (lf 3244363) (lf 3244363))) (node (node (lf 14966579355) (lf 954848890023739420) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852041) (lf 137997836484616) (lf 48933703852041) (lf 48933703852041)) (node (lf 1941733) (lf 7969759128750899150860) (lf 1941733) (lf 1941733)) (lf 3375485))) (node (node (node (lf 40134926016521) (lf 1116992771199516679) (lf 40134926016521) (lf 40134926016521)) (node (lf 1417261) (lf 9150404810258172526636) (lf 1417261) (lf 1417261)) (node (lf 14027432081) (lf 1130517866417356832) (lf 14027432081) (lf 14027432081)) (node (lf 16779149532) (lf 972859989864153110) (lf 16779149532) (lf 16779149532))) (node (node (lf 10805715081) (lf 900814488306286616) (lf 10805715081) (lf 10805715081)) (node (lf 105015777091735) (lf 963870381855916086) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901657) (lf 138003609108554) (lf 8120901657) (lf 8120901657)) (node (lf 3227941) (lf 909828290939273254) (lf 3227941) (lf 3227941))) (node (node (lf 50031738724379) (lf 85767947091996) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926681115943860034904068) (lf 1035940071327088716) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 107598678076773038304034852) (lf 101164197412872) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3424599) (lf 936856481612562500) (lf 3424599) (lf 3424599))) (node (node (lf 6644129827) (lf 963864884028997672) (lf 6644129827) (lf 6644129827)) (node (lf 58829979623499) (lf 1130496974353940492) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407076245678) (lf 7969669061156398088212) (lf 131407076245678) (lf 131407076245678)) (lf 9060024344)))) (node (node (node (node (lf 548899) (lf 136347495104523) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 125351036928040) (lf 125905692565637) (lf 125905692565637)) (node (lf 100344827939109294114947084) (lf 138001058529300) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2056371) (lf 7969876226739257507860) (lf 2056371) (lf 2056371))) (node (node (lf 81000833945388945089052676) (lf 109960223342664) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 8486421102795223040044) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400518164) (lf 122056931713062) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3383707) (lf 738678303040503840) (lf 3383707) (lf 3383707))) (node (node (lf 46731190542357) (lf 117653516009496) (lf 46731190542357) (lf 46731190542357)) (node (lf 11584834534455804051498) (lf 963886874261880890) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 761947) (lf 999880490263674888) (lf 761947) (lf 761947)) (node (lf 3326257) (lf 93465468076074) (lf 3326257) (lf 3326257))) (node (node (lf 85837127663780156267462668) (lf 819740900128636956) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8412670172895966150788) (lf 1035945568885227606) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135255434215590) (lf 6124985642184786214924) (lf 135255434215590) (lf 135255434215590)) (lf 3506533))) (node (node (node (lf 2483101701) (lf 116557292929064) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 1117004865827602472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854107422429315212) (lf 137998776188950) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986798679) (lf 720658408449245206) (lf 7986798679) (lf 7986798679))) (node (node (lf 647199) (lf 1035953265466703883) (lf 647199) (lf 647199)) (node (lf 1369121227842879504) (lf 8486529189186280128556) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 135804653084887) (lf 16844898352) (lf 135804653084887) (lf 135804653084887)) (node (lf 3260687) (lf 7674755349754201849888) (lf 3260687) (lf 3260687))) (node (node (lf 84022336846697872777953286) (lf 112157300195352) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819308705) (lf 125351439925306) (lf 12819308705) (lf 12819308705)) (node (lf 14967029918) (lf 720650710391455752) (lf 14967029918) (lf 14967029918)) (node (lf 3178821) (lf 107764488126532) (lf 3178821) (lf 3178821))) (node (node (lf 2214846491) (lf 8412616103305648078876) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874311) (lf 1117019159479009382) (lf 57729796874311) (lf 57729796874311)) (node (lf 61030076604459) (lf 693631313126834188) (lf 61030076604459) (lf 61030076604459)) (lf 3424627))) (node (node (node (lf 13221666949) (lf 918834384642424843) (lf 13221666949) (lf 13221666949)) (node (lf 58826892337187) (lf 1117018059967332392) (lf 58826892337187) (lf 58826892337187)) (node (lf 1712209) (lf 1130517866014703642) (lf 1712209) (lf 1712209)) (node (lf 16712122584) (lf 101165136936982) (lf 16712122584) (lf 16712122584))) (node (node (lf 2214731789) (lf 3892641816) (lf 2214731789) (lf 2214731789)) (node (lf 11946721428) (lf 8486403093894271664182) (lf 11946721428) (lf 11946721428)) (node (lf 8120901719) (lf 138001863196740) (lf 8120901719) (lf 8120901719)) (node (lf 3244315) (lf 7969876235535350530084) (lf 3244315) (lf 3244315))) (node (node (lf 18143619768329) (lf 1035953265466703896) (lf 18143619768329) (lf 18143619768329)) (node (lf 1613893) (lf 8486529204579442917448) (lf 1613893) (lf 1613893)) (node (lf 15504023779) (lf 7969741112153366380552) (lf 15504023779) (lf 15504023779)) (node (lf 3490125) (lf 7969876249829001691198) (lf 3490125) (lf 3490125))) (node (node (lf 8191210140627843104918) (lf 1026906483659063324) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 119311039013061) (lf 137997836664840) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906676909) (lf 101164465569804) (lf 15906676909) (lf 15906676909)) (lf 3473789))) (node (node (node (lf 79791760605864921497911300) (lf 112155286781963) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926672416811) (lf 963864884029112364) (lf 59926672416811) (lf 59926672416811)) (node (lf 5839167571) (lf 1130494776941264932) (lf 5839167571) (lf 5839167571)) (node (lf 25636552766) (lf 7674566195271317061658) (lf 25636552766) (lf 25636552766))) (node (node (lf 1204243) (lf 94564040146968) (lf 1204243) (lf 1204243)) (node (lf 100617327796375) (lf 1026920777310224438) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043081) (lf 138002668781648) (lf 136903762043081) (lf 136903762043081)) (node (lf 3260711) (lf 101166210678822) (lf 3260711) (lf 3260711))) (node (node (lf 85231410240267290920763402) (lf 1116978477548240924) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125907840311491) (lf 9150611993433217990732) (lf 125907840311491) (lf 125907840311491)) (node (lf 129757741858980) (lf 7674728314962298044424) (lf 129757741858980) (lf 129757741858980)) (node (lf 3391835) (lf 122059749982278) (lf 3391835) (lf 3391835))) (node (node (lf 15235063971) (lf 94565113888808) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 1130507969470382092) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15973843152) (lf 7969687075554907602964) (lf 15973843152) (lf 15973843152)) (lf 100064618266648)))) (node (node (node (node (lf 1335429) (lf 954848891969896476) (lf 1335429) (lf 1335429)) (node (lf 30239321546787) (lf 918844280247222312) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912724082829) (lf 1130517865612050452) (lf 114912724082829) (lf 114912724082829)) (node (lf 1126035161941164210) (lf 7674755343157132083220) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 112711552868493) (lf 1035944469373550603) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449468971) (lf 954857685043019820) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 138000118186026) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 7674611234566125731872) (lf 3260681) (lf 3260681))) (node (node (lf 10182981044251920580612) (lf 7114014744) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 4094124077) (lf 116555346772026) (lf 4094124077) (lf 4094124077)) (node (lf 761941) (lf 828744803935240200) (lf 761941) (lf 761941)) (node (lf 3522871) (lf 104465953177648) (lf 3522871) (lf 3522871))) (node (node (lf 86322065875085) (lf 900805692213379100) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687899719) (lf 9150611998930776129622) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 7010429357724455305228) (lf 57731273498697) (lf 57731273498697)) (lf 3457383))) (node (node (node (lf 4630618117) (lf 6040125451) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 1035944469373550632) (lf 22542605918217) (lf 22542605918217)) (node (lf 5436465223) (lf 137998776467478) (lf 5436465223) (lf 5436465223)) (node (lf 16712130775) (lf 720658410730946582) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302673) (lf 774704900767711256) (lf 1302673) (lf 1302673)) (node (lf 1499315) (lf 9150620983040286703660) (lf 1499315) (lf 1499315)) (node (lf 1108007568621101266) (lf 16845176880) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3195157) (lf 972865487422292000) (lf 3195157) (lf 3195157))) (node (node (lf 84023517546408279781031942) (lf 1035944469373550616) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1556640) (lf 136347495776314) (lf 1556640) (lf 1556640)) (node (lf 5973352481) (lf 7969714090555602108424) (lf 5973352481) (lf 5973352481)) (node (lf 3162439) (lf 118759604551750) (lf 3162439) (lf 3162439))) (node (node (lf 4228112411) (lf 918820091930968092) (lf 4228112411) (lf 4228112411)) (node (lf 57729259986953) (lf 1130480481410842632) (lf 57729259986953) (lf 57729259986953)) (node (lf 13355929156955920744490) (lf 7674566187574735667212) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3408249))) (node (node (node (lf 188423) (lf 963870381587218443) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 819749694074175532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436448785) (lf 1130534358689366042) (lf 5436448785) (lf 5436448785)) (node (lf 958525) (lf 882787997316579350) (lf 958525) (lf 958525))) (node (node (lf 3288473609) (lf 117653515862040) (lf 3288473609) (lf 3288473609)) (node (lf 34638307581975) (lf 8412634131997808754742) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385289) (lf 1130534361507938372) (lf 5973385289) (lf 5973385289)) (node (lf 3391773) (lf 828755801064947750) (lf 3391773) (lf 3391773))) (node (node (lf 48930482233365) (lf 1117019159478976536) (lf 48930482233365) (lf 48930482233365)) (node (lf 55530505183301) (lf 1117002666804592712) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 101164196954120) (lf 15504007331) (lf 15504007331)) (node (lf 3342673) (lf 7969930293024530235454) (lf 3342673) (lf 3342673))) (node (node (lf 10805829789) (lf 9150611967044938924060) (lf 10805829789) (lf 10805829789)) (node (lf 118761216090308) (lf 138003608567816) (lf 118761216090308) (lf 118761216090308)) (node (lf 61030076833871) (lf 882782499758440460) (lf 61030076833871) (lf 61030076833871)) (lf 3383707))) (node (node (node (lf 900799099506311300) (lf 125351036928011) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90673421238059478307602444) (lf 94565114003500) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6107586579) (lf 138003608797220) (lf 6107586579) (lf 6107586579)) (node (lf 3195139) (lf 999892586099720218) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 100059450884120) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 9150611981338590085174) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006221012) (lf 138004683014254) (lf 136354006221012) (lf 136354006221012)) (node (lf 3162411) (lf 936839987327451174) (lf 3162411) (lf 3162411))) (node (node (lf 86871888846994) (lf 7527046286976412385308) (lf 86871888846994) (lf 86871888846994)) (node (lf 112713432342661) (lf 8412679184486756958292) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 972852292208869384) (lf 1892455) (lf 1892455)) (node (lf 3539291) (lf 14899019846) (lf 3539291) (lf 3539291))) (node (node (lf 12013887651) (lf 918834384642424872) (lf 12013887651) (lf 12013887651)) (node (lf 13691871426) (lf 1130522263121756172) (lf 13691871426) (lf 13691871426)) (node (lf 958547) (lf 999887088138846228) (lf 958547) (lf 958547)) (lf 112159246352408))))) (node (node (node (node (node (lf 286725) (lf 6039994379) (lf 286725) (lf 286725)) (node (lf 10773096719422698307588) (lf 100062672109608) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 44535388921869) (lf 1130485979774369812) (lf 44535388921869) (lf 44535388921869)) (node (lf 13651122103079349665842) (lf 936849887495585812) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 106507) (lf 136347495383051) (lf 106507) (lf 106507)) (node (lf 129753983303844) (lf 8486403088396713525292) (lf 129753983303844) (lf 129753983303844)) (node (lf 14430134419) (lf 138001058676774) (lf 14430134419) (lf 14430134419)) (node (lf 3285391) (lf 7969876230037792391194) (lf 3285391) (lf 3285391))) (node (node (lf 12013723795) (lf 100061598367768) (lf 12013723795) (lf 12013723795)) (node (lf 1515703) (lf 109957203165242) (lf 1515703) (lf 1515703)) (node (lf 50033349713947) (lf 828739306377019400) (lf 50033349713947) (lf 50033349713947)) (node (lf 3391789) (lf 999913477626265638) (lf 3391789) (lf 3391789))) (node (node (lf 18143888236565) (lf 8486276978811053899804) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289221) (lf 116555346821204) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214782563847118798886) (lf 936823496263729160) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490145) (lf 972891875701358672) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1335443) (lf 94560953106439) (lf 1335443) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 109958276907048) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 1130491477466808342) (lf 114912724033677) (lf 114912724033677)) (node (lf 991351) (lf 972858890352525332) (lf 991351) (lf 991351))) (node (node (lf 918820095555379332) (lf 117656804737110) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12819226795) (lf 963864884297777196) (lf 12819226795) (lf 12819226795)) (node (lf 990909030104334484) (lf 1130514568553513002) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3244301) (lf 7674701306558673305632) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670533) (lf 109957203165208) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228341807) (lf 117654858416186) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 999881589775319048) (lf 6241755165) (lf 6241755165)) (node (lf 3506491) (lf 6979895344) (lf 3506491) (lf 3506491))) (node (node (lf 121506572181645) (lf 1026906483658801180) (lf 121506572181645) (lf 121506572181645)) (node (lf 98531217821735768159698950) (lf 125351439925338) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 7969660049559096819724) (lf 66527500738633) (lf 66527500738633)) (lf 3441003))) (node (node (node (lf 10000343173) (lf 94561892663303) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 1035945568885194792) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027448523) (lf 1130496975293464602) (lf 14027448523) (lf 14027448523)) (node (lf 1117028512710705334) (lf 999890386807996438) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1695879) (lf 963856087935844376) (lf 1695879) (lf 1695879)) (node (lf 12416606373) (lf 100062672142390) (lf 12416606373) (lf 12416606373)) (node (lf 1108007568553951382) (lf 138004682702958) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211543) (lf 7969759141945038684196) (lf 3211543) (lf 3211543))) (node (node (lf 963857191810515078) (lf 1035945568885194776) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 6644342851) (lf 8412670170690432434248) (lf 6644342851) (lf 6644342851)) (node (lf 1585317652275527712) (lf 828752500516749320) (lf 1585317652275527712) (lf 1585317652275527712)) (node (lf 3342663) (lf 122059750834256) (lf 3342663) (lf 3342663))) (node (node (lf 14966595743) (lf 954848888949997596) (lf 14966595743) (lf 14966595743)) (node (lf 48933166948361) (lf 1130493675550572552) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693645) (lf 828753600296828940) (lf 7315693645) (lf 7315693645)) (lf 3539321))) (node (node (node (lf 1368199) (lf 1035927976698888203) (lf 1368199) (lf 1368199)) (node (lf 11678351531) (lf 8412535047308448284716) (lf 11678351531) (lf 11678351531)) (node (lf 14027448521) (lf 1130507970812559392) (lf 14027448521) (lf 14027448521)) (node (lf 2056429) (lf 7969930271034297679894) (lf 2056429) (lf 2056429))) (node (node (lf 9731940489) (lf 136347495235608) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 8486457137089800208438) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426865689) (lf 1130517869235929162) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244321) (lf 855785095410728998) (lf 3244321) (lf 3244321))) (node (node (lf 1269787) (lf 900805692213231644) (lf 1269787) (lf 1269787)) (node (lf 97926090784102505085681668) (lf 9150539935839179931724) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280612) (lf 936849886690279432) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3539285) (lf 107759119417412) (lf 3539285) (lf 3539285))) (node (node (lf 2885984291) (lf 900814488306286632) (lf 2885984291) (lf 2885984291)) (node (lf 972891882211803272) (lf 1130491476795719692) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 13503516619794991923246) (lf 972854492306014220) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 85770966892555)))) (node (node (node (node (lf 548875) (lf 9060565016) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 116553870164008) (lf 15369281699) (lf 15369281699)) (node (lf 44535388872717) (lf 1130494775867523092) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 882786895523250196) (lf 2023603) (lf 2023603))) (node (node (lf 1155085) (lf 1026930675263766600) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 7896125292435443646508) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 1130514568285077542) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3449251) (lf 999917874867535898) (lf 3449251) (lf 3449251))) (node (node (lf 7748434236364146507923) (lf 109955995090968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399003) (lf 1035940071326974010) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765561280206010400794) (lf 7010429355525432049672) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244337) (lf 1071978768245833766) (lf 3244337) (lf 3244337))) (node (node (lf 18143888187405) (lf 7379517370382741323804) (lf 18143888187405) (lf 18143888187405)) (node (lf 7822338331541218279556) (lf 9150621005030519259220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135255904018658) (lf 5682263784414951669772) (lf 135255904018658) (lf 135255904018658)) (lf 3391845))) (node (node (node (lf 1089541) (lf 9060171816) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 1026932871938015272) (lf 127005875364007) (lf 127005875364007)) (node (lf 8117504253868195217548) (lf 137998776008726) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 974951) (lf 7674539171474529533974) (lf 974951) (lf 974951))) (node (node (lf 253969) (lf 126450683035659) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 1035922479141044268) (lf 16040583343) (lf 16040583343)) (node (lf 12618104419557713788998) (lf 1130534359763107882) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162383) (lf 882793494874718240) (lf 3162383) (lf 3162383))) (node (node (lf 1237015) (lf 1117002666804314136) (lf 1237015) (lf 1237015)) (node (lf 12819292335) (lf 7114276922) (lf 12819292335) (lf 12819292335)) (node (lf 121510263619740) (lf 693629114103578632) (lf 121510263619740) (lf 121510263619740)) (node (lf 3309887) (lf 104465953243198) (lf 3309887) (lf 3309887))) (node (node (lf 990878240020267148) (lf 7527172387765978988572) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729259987013) (lf 136347495776346) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282128667113555558440) (lf 6051207673089068548108) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309935))) (node (node (node (lf 11074117765) (lf 1116987273641295883) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331929636) (lf 136347495645224) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 16040714443) (lf 1130511268944838682) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583256) (lf 936849887629803542) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 927837191354318982) (lf 1116978477548142616) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12349489316) (lf 7896107283534492270646) (lf 12349489316) (lf 12349489316)) (node (lf 66526426882133) (lf 138003609010238) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326231) (lf 90166933192740) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768341) (lf 126450683035672) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235326147) (lf 9150548940839411433544) (lf 15235326147) (lf 15235326147)) (node (lf 6778806339) (lf 828753600028393480) (lf 6778806339) (lf 6778806339)) (node (lf 3375437) (lf 14899675240) (lf 3375437) (lf 3375437))) (node (node (lf 12819095703) (lf 9150539909450900865052) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874249) (lf 138001058430984) (lf 57729796874249) (lf 57729796874249)) (node (lf 1941709) (lf 765688909446594572) (lf 1941709) (lf 1941709)) (lf 3391869))) (node (node (node (lf 40134926082057) (lf 1116992772206690358) (lf 40134926082057) (lf 40134926082057)) (node (lf 26941055131685) (lf 900814488306401324) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399313) (lf 138003608764448) (lf 14027399313) (lf 14027399313)) (node (lf 7986864191) (lf 122055857864726) (lf 7986864191) (lf 7986864191))) (node (node (lf 14026940553) (lf 918828887084204056) (lf 14026940553) (lf 14026940553)) (node (lf 101717107859607) (lf 8412679167994082541622) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526426767385) (lf 138002266128458) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162407) (lf 936849888703545382) (lf 3162407) (lf 3162407))) (node (node (lf 50029859659795) (lf 1026906483658653724) (lf 50029859659795) (lf 50029859659795)) (node (lf 117111478853827) (lf 112157300310092) (lf 117111478853827) (lf 117111478853827)) (node (lf 125909316706469) (lf 855758700689211400) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490135) (lf 999917877686108228) (lf 3490135) (lf 3490135))) (node (node (lf 11208532131) (lf 94564040146984) (lf 11208532131) (lf 11208532131)) (node (lf 58829979639883) (lf 137998104920076) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040960209) (lf 999881590580625428) (lf 16040960209) (lf 16040960209)) (lf 2684551179)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770966990876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15369281669) (lf 126450682773544) (lf 15369281669) (lf 15369281669)) (node (lf 100344827939107644646129676) (lf 1130507970007253012) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859795) (lf 882786897804951572) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017446539126980612) (lf 1117002667811340360) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 918828889097732140) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 138003608813606) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178761) (lf 747685502295261216) (lf 3178761) (lf 3178761))) (node (node (lf 46730922074117) (lf 6040272920) (lf 46730922074117) (lf 46730922074117)) (node (lf 11584834534455804051482) (lf 116554273030202) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6241869909) (lf 666607518621007880) (lf 6241869909) (lf 6241869909)) (node (lf 3359031) (lf 101166479114282) (lf 3359031) (lf 3359031))) (node (node (lf 85837127663781805736230924) (lf 8412535038512355262492) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8412670172896167501956) (lf 117654858448982) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135255904018598) (lf 6272559594774731063308) (lf 135255904018598) (lf 135255904018598)) (lf 3539301))) (node (node (node (lf 4630585349) (lf 117656804573224) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 963886874261880872) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854109071898083468) (lf 1130514567211335702) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986798647) (lf 7674566193072293806102) (lf 7986798647) (lf 7986798647))) (node (node (lf 647215) (lf 126450951569419) (lf 647215) (lf 647215)) (node (lf 1369121227842846736) (lf 1026915280154820652) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 122610110881943) (lf 138002265882672) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293455) (lf 7969930276531855818784) (lf 3293455) (lf 3293455))) (node (node (lf 84023517438318590189256710) (lf 1117004865827602456) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12752191648) (lf 1117018059967332410) (lf 12752191648) (lf 12752191648)) (node (lf 14966964382) (lf 828750301493461000) (lf 14966964382) (lf 14966964382)) (node (lf 3195205) (lf 122058945527876) (lf 3195205) (lf 3195205))) (node (node (lf 2214846487) (lf 8486403079600620503068) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453641) (lf 137998776573974) (lf 44535120453641) (lf 44535120453641)) (node (lf 58830516477995) (lf 7674539165976971395084) (lf 58830516477995) (lf 58830516477995)) (lf 3506547))) (node (node (node (lf 13221798021) (lf 954863185621057590) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 126450951569448) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465229) (lf 1130522264061280282) (lf 5436465229) (lf 5436465229)) (node (lf 16712122552) (lf 7674701301061115166742) (lf 16712122552) (lf 16712122552))) (node (node (lf 3288473613) (lf 109955994943512) (lf 3288473613) (lf 3288473613)) (node (lf 12349374612) (lf 900819988146356278) (lf 12349374612) (lf 12349374612)) (node (lf 5973401625) (lf 1130522266879852612) (lf 5973401625) (lf 5973401625)) (node (lf 3277083) (lf 7969903257133114802212) (lf 3277083) (lf 3277083))) (node (node (lf 48930482233367) (lf 125351439925272) (lf 48930482233367) (lf 48930482233367)) (node (lf 46734143692867) (lf 9150611991234194735176) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369789635) (lf 747672311913824264) (lf 15369789635) (lf 15369789635)) (node (lf 3178833) (lf 936853181466984510) (lf 3178833) (lf 3178833))) (node (node (lf 1318945) (lf 1035913683048022044) (lf 1318945) (lf 1318945)) (node (lf 114912455598217) (lf 1130514566271811592) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906480301) (lf 101164465848332) (lf 15906480301) (lf 15906480301)) (lf 3506557))) (node (node (node (lf 79791760605869319544422404) (lf 116557292929082) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 94564040261676) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107603027) (lf 137999715532836) (lf 6107603027) (lf 6107603027)) (node (lf 25636487230) (lf 7969714100451206758426) (lf 25636487230) (lf 25636487230))) (node (node (lf 1543675923) (lf 1026915279751708696) (lf 1543675923) (lf 1543675923)) (node (lf 105015642742935) (lf 1035927976699183158) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762026697) (lf 1130534362313244752) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309863) (lf 1071957877524906022) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897477251082) (lf 6715389547731715719196) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 125908377182403) (lf 1035940071595622476) (lf 125908377182403) (lf 125908377182403)) (node (lf 125909249589412) (lf 7969876220142187741192) (lf 125909249589412) (lf 125909249589412)) (node (lf 3440987) (lf 114356189265990) (lf 3440987) (lf 3440987))) (node (node (lf 11476983971) (lf 1116987273641295912) (lf 11476983971) (lf 11476983971)) (node (lf 113263389532354) (lf 137998105100300) (lf 113263389532354) (lf 113263389532354)) (node (lf 1949904) (lf 720657308937617428) (lf 1949904) (lf 1949904)) (lf 100059182202891)))) (node (node (node (node (lf 1597573) (lf 85770967400476) (lf 1597573) (lf 1597573)) (node (lf 56627600613411) (lf 954873077803057192) (lf 56627600613411) (lf 56627600613411)) (node (lf 130305886871749) (lf 122055723753492) (lf 130305886871749) (lf 130305886871749)) (node (lf 991349) (lf 7969930269934786052116) (lf 991349) (lf 991349))) (node (node (lf 95118293049477) (lf 1117009264881107028) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243495) (lf 8412670155297269645356) (lf 4228243495) (lf 4228243495)) (node (lf 121510330671253) (lf 101166479220778) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 87965628235808) (lf 3293449) (lf 3293449))) (node (node (lf 10537312403) (lf 136347495383064) (lf 10537312403) (lf 10537312403)) (node (lf 4094124061) (lf 1117009263874179130) (lf 4094124061) (lf 4094124061)) (node (lf 761933) (lf 7231799291609604079624) (lf 761933) (lf 761933)) (node (lf 3359035) (lf 118759604551728) (lf 3359035) (lf 3359035))) (node (node (lf 121506572230797) (lf 918820090991296540) (lf 121506572230797) (lf 121506572230797)) (node (lf 98530627489893313900199942) (lf 1035945569153761366) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273498665) (lf 7231790286609372577804) (lf 57731273498665) (lf 57731273498665)) (lf 3309929))) (node (node (node (lf 2483200005) (lf 126450682626059) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241189) (lf 116555346772008) (lf 57727112241189) (lf 57727112241189)) (node (lf 7449747535) (lf 1130534358420930582) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 7969732112650693017622) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433745) (lf 85765799510040) (lf 1433745) (lf 1433745)) (node (lf 1466531) (lf 1116987273641803820) (lf 1466531) (lf 1466531)) (node (lf 999917878962176150) (lf 138004682096688) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3227925) (lf 747687701318516772) (lf 3227925) (lf 3227925))) (node (node (lf 100615985488019) (lf 116555346771992) (lf 100615985488019) (lf 100615985488019)) (node (lf 1507488) (lf 8486421118188385828936) (lf 1507488) (lf 1507488)) (node (lf 193520221225040) (lf 999887087333539848) (lf 193520221225040) (lf 193520221225040)) (node (lf 3211591) (lf 14899675206) (lf 3211591) (lf 3211591))) (node (node (lf 4228112407) (lf 8412634117704157593628) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852101) (lf 1130484879457419272) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941613) (lf 7969714092754625363980) (lf 1941613) (lf 1941613)) (lf 3424633))) (node (node (node (lf 319495) (lf 100064618561590) (lf 319495) (lf 319495)) (node (lf 90068884532267570048622602) (lf 7379517379178834346028) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436416017) (lf 1130493677161185312) (lf 5436416017) (lf 5436416017)) (node (lf 893021) (lf 936831191234428950) (lf 893021) (lf 893021))) (node (node (lf 5435957257) (lf 6040125464) (lf 5435957257) (lf 5435957257)) (node (lf 65425170161703) (lf 8486421108292781178934) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120901717) (lf 138002265882694) (lf 8120901717) (lf 8120901717)) (node (lf 3490077) (lf 765703203097755686) (lf 3490077) (lf 3490077))) (node (node (lf 48929945329673) (lf 136347495776280) (lf 48929945329673) (lf 48929945329673)) (node (lf 55531042054213) (lf 954875277229064268) (lf 55531042054213) (lf 55531042054213)) (node (lf 1035953273856082082) (lf 972852292208689160) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3375445) (lf 999913479236878398) (lf 3375445) (lf 3375445))) (node (node (lf 10805813393) (lf 9150620974244193681436) (lf 10805813393) (lf 10805813393)) (node (lf 972891882211803272) (lf 137997836943368) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 7449960527) (lf 76972793839628) (lf 7449960527) (lf 7449960527)) (lf 3408255))) (node (node (node (lf 900799099506311300) (lf 126450682773515) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 1116987273641410604) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430150867) (lf 137999715991588) (lf 14430150867) (lf 14430150867)) (node (lf 3219847) (lf 765696606027989018) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 900819985864507416) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 9150620988537844842550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117012018962530504) (lf 138004682096744) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3195179) (lf 972868784883286054) (lf 3195179) (lf 3195179))) (node (node (lf 10604478619) (lf 7822194192156302082076) (lf 10604478619) (lf 10604478619)) (node (lf 125908377215173) (lf 8486466160781729382484) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616135) (lf 122054918062088) (lf 61029942616135) (lf 61029942616135)) (node (lf 3318163) (lf 130856782774342) (lf 3318163) (lf 3318163))) (node (node (lf 15235113123) (lf 954863182198259752) (lf 15235113123) (lf 15235113123)) (node (lf 13826089154) (lf 122055186882572) (lf 13826089154) (lf 13826089154)) (node (lf 974947) (lf 720657311219318804) (lf 974947) (lf 974947)) (lf 116557292929048))))) (node (node (node (node (node (lf 548869) (lf 125353386082328) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 1116992771199516712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928551710789) (lf 1130488178797658132) (lf 59928551710789) (lf 59928551710789)) (node (lf 2056439) (lf 972878684514615316) (lf 2056439) (lf 2056439))) (node (node (lf 221195) (lf 918844284206678088) (lf 221195) (lf 221195)) (node (lf 129753983303820) (lf 900814490588217388) (lf 129753983303820) (lf 129753983303820)) (node (lf 1744981) (lf 1130507971215212582) (lf 1744981) (lf 1744981)) (node (lf 3293443) (lf 882790196339834906) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 1026920777309929496) (lf 14161207443) (lf 14161207443)) (node (lf 16711622839) (lf 1117002666804314170) (lf 16711622839) (lf 16711622839)) (node (lf 1558296054712647754) (lf 630578719320277000) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 3457325) (lf 999917875672842278) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236557) (lf 774704904928591900) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311429) (lf 1117009263874228308) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214755541699262988326) (lf 999917873659576328) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3514795) (lf 122059750178896) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 94560953106443) (lf 1597587) (lf 1597587)) (node (lf 88859811120685952419553286) (lf 1117002666804314152) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121510062301325) (lf 1130493676490096662) (lf 121510062301325) (lf 121510062301325)) (node (lf 8121147495) (lf 5903651740395191353366) (lf 8121147495) (lf 8121147495))) (node (node (lf 918828891648401540) (lf 1117010363385823239) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040452267) (lf 8486466138791496826924) (lf 16040452267) (lf 16040452267)) (node (lf 990910679573102740) (lf 1130517867088445482) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3260685) (lf 999903581618815008) (lf 3260685) (lf 3260685))) (node (node (lf 14295474325) (lf 1026930672914726936) (lf 14295474325) (lf 14295474325)) (node (lf 4228341791) (lf 1117010363385823290) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 675614717875765256) (lf 14832804045) (lf 14832804045)) (node (lf 3522875) (lf 972891874627551280) (lf 3522875) (lf 3522875))) (node (node (lf 720662262378037388) (lf 1035913683047759900) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1646665) (lf 1117018059967332442) (lf 1646665) (lf 1646665)) (node (lf 66527500738601) (lf 999880490532110348) (lf 66527500738601) (lf 66527500738601)) (lf 3457387))) (node (node (node (lf 11074084997) (lf 900814492534374444) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 1117010363385823272) (lf 57727649128485) (lf 57727649128485)) (node (lf 14966989007) (lf 137999044444186) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 972859988790083606) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 85767946993688) (lf 1433759) (lf 1433759)) (node (lf 12416606357) (lf 1116992771199549494) (lf 12416606357) (lf 12416606357)) (node (lf 1777753) (lf 138001460543550) (lf 1777753) (lf 1777753)) (node (lf 3227927) (lf 765702103586127908) (lf 3227927) (lf 3227927))) (node (node (lf 963870385950048390) (lf 117654858416152) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 5033746499) (lf 8486457146985404858440) (lf 5033746499) (lf 5033746499)) (node (lf 1859683) (lf 7969732104954111623176) (lf 1859683) (lf 1859683)) (node (lf 3457353) (lf 114361558171728) (lf 3457353) (lf 3457353))) (node (node (lf 10671579287) (lf 8412670146501176623132) (lf 10671579287) (lf 10671579287)) (node (lf 57729259970569) (lf 1130494775062216712) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693613) (lf 747674508655378444) (lf 7315693613) (lf 7315693613)) (lf 3187075))) (node (node (node (lf 1122313) (lf 100064618692662) (lf 1122313) (lf 1122313)) (node (lf 11544125602) (lf 8486322023603420708908) (lf 11544125602) (lf 11544125602)) (node (lf 14027432137) (lf 137999447277600) (lf 14027432137) (lf 14027432137)) (node (lf 2056413) (lf 936831192845123606) (lf 2056413) (lf 2056413))) (node (node (lf 10805715085) (lf 819749693805658136) (lf 10805715085) (lf 10805715085)) (node (lf 101717107957911) (lf 954863183674900534) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901705) (lf 1130522267282505802) (lf 8120901705) (lf 8120901705)) (node (lf 3277089) (lf 882806693175001126) (lf 3277089) (lf 3277089))) (node (node (lf 50029859676187) (lf 918820090991149084) (lf 50029859676187) (lf 50029859676187)) (node (lf 97926681079912863791333380) (lf 9150548943038434689100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678058756990325784612) (lf 972878683709308936) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3359063) (lf 7969903274725300846660) (lf 3359063) (lf 3359063))) (node (node (lf 2886000675) (lf 918828887084204072) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1130493675819008012) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 828744804740546580) (lf 16040911055) (lf 16040911055)) (lf 85770966892568)))) (node (node (node (node (lf 286739) (lf 136347495104519) (lf 286739) (lf 286739)) (node (lf 11611185285) (lf 117653516009512) (lf 11611185285) (lf 11611185285)) (node (lf 100344827939109294114947140) (lf 1130496974890811412) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056419) (lf 7453367392674450538516) (lf 2056419) (lf 2056419))) (node (node (lf 42334217805837) (lf 1035937874518523976) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 918828888023990316) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632852) (lf 1130517866820010022) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3514795) (lf 972862188887408666) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 112155286781976) (lf 1220629) (lf 1220629)) (node (lf 33539064422427) (lf 112157300195386) (lf 33539064422427) (lf 33539064422427)) (node (lf 1558295504352788506) (lf 666607516339306504) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260721) (lf 101166478655530) (lf 3260721) (lf 3260721))) (node (node (lf 85837127663781805736280084) (lf 7527091322972686172188) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412634141899923931268) (lf 1117009263874359380) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720846502) (lf 5903624713299868942348) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424613))) (node (node (node (lf 872488965) (lf 3892641803) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 1035940071326973992) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707800064226900869260) (lf 138001058545686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974935) (lf 828750302432985110) (lf 974935) (lf 974935))) (node (node (lf 647185) (lf 136348502523994) (lf 647185) (lf 647185)) (node (lf 11215841098488869093392) (lf 94565114265644) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104419557713788950) (lf 16845832240) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3211535) (lf 936836688792567840) (lf 3211535) (lf 3211535))) (node (node (lf 47832447000599) (lf 954875276826345496) (lf 47832447000599) (lf 47832447000599)) (node (lf 12819292319) (lf 136347495645242) (lf 12819292319) (lf 12819292319)) (node (lf 14967029966) (lf 6051252706886319079432) (lf 14967029966) (lf 14967029966)) (node (lf 3350935) (lf 122058542874686) (lf 3350935) (lf 3350935))) (node (node (lf 990879889489035404) (lf 7822320292945868685340) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 40136939708425) (lf 9150621013826612281444) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807751456828358694338600) (lf 675616914617319436) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3482023))) (node (node (node (lf 13221601413) (lf 100059450884107) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 1035953265466703912) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 137999044624410) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988130267224) (lf 972878684648833046) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1187857) (lf 94560953106456) (lf 1187857) (lf 1187857)) (node (lf 12349489300) (lf 900819987072614454) (lf 12349489300) (lf 12349489300)) (node (lf 48934106603545) (lf 138001460822078) (lf 48934106603545) (lf 48934106603545)) (node (lf 3522841) (lf 972878685588357156) (lf 3522841) (lf 3522841))) (node (node (lf 13745439023113) (lf 7114276888) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 1026930672914874440) (lf 14161633475) (lf 14161633475)) (node (lf 6778806307) (lf 747672309632122888) (lf 6778806307) (lf 6778806307)) (node (lf 3440973) (lf 130854232637544) (lf 3440973) (lf 3440973))) (node (node (lf 14966579351) (lf 8486466129995403804700) (lf 14966579351) (lf 14966579351)) (node (lf 57730333745161) (lf 1130507969201946632) (lf 57730333745161) (lf 57730333745161)) (node (lf 1941677) (lf 972854491231944716) (lf 1941677) (lf 1941677)) (lf 3416479))) (node (node (node (lf 79790579942186610048679940) (lf 1116992771199516683) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538393350187) (lf 918828887084318764) (lf 33538393350187) (lf 33538393350187)) (node (lf 941365585509941392) (lf 137999447556128) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 25636552814) (lf 7010483408616565243930) (lf 25636552814) (lf 25636552814))) (node (node (lf 14027071633) (lf 954857684640038936) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669479) (lf 8486466144289054965814) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441764553) (lf 1130534361910591562) (lf 119311441764553) (lf 119311441764553)) (node (lf 3211559) (lf 972878685722574886) (lf 3211559) (lf 3211559))) (node (node (lf 50031738740763) (lf 1035913683047612444) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907571876035) (lf 1117004865827717196) (lf 125907571876035) (lf 125907571876035)) (node (lf 130307497435301) (lf 7969849198544423469064) (lf 130307497435301) (lf 130307497435301)) (node (lf 3539287) (lf 972885278631592004) (lf 3539287) (lf 3539287))) (node (node (lf 11476967587) (lf 1026915279751708712) (lf 11476967587) (lf 11476967587)) (node (lf 58829979607107) (lf 101164465954828) (lf 58829979607107) (lf 58829979607107)) (node (lf 15973843152) (lf 675621314945531924) (lf 15973843152) (lf 15973843152)) (lf 94560952975367)))) (node (node (node (node (lf 1106053) (lf 819740903148535836) (lf 1106053) (lf 1106053)) (node (lf 1026915284114751620) (lf 7114014760) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114897932) (lf 137998641971220) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1859763) (lf 936830091722801172) (lf 1859763) (lf 1859763))) (node (node (lf 95118293082253) (lf 1035940071326973963) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 9150503889449974857772) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237829) (lf 137999850209318) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211529) (lf 828753601639006240) (lf 3211529) (lf 3211529))) (node (node (lf 10182728842672787832836) (lf 125351036928024) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11584825526706189451290) (lf 1026937269984591930) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6241869901) (lf 6051207670890045292552) (lf 6241869901) (lf 6241869901)) (node (lf 3408183) (lf 7969876238833885413418) (lf 3408183) (lf 3408183))) (node (node (lf 88521223397525) (lf 8486322014807327686684) (lf 88521223397525) (lf 88521223397525)) (node (lf 47834058006599) (lf 1117010363385856086) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720846502) (lf 666609713886167052) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3359079))) (node (node (node (lf 1409392645) (lf 117653515862027) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 116554273030184) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 1130517865746268182) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 7969714098252183502870) (lf 7986667575) (lf 7986667575))) (node (node (lf 81605370723245044590002182) (lf 1117019159478976523) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 9150611975841031946284) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 138002668585008) (lf 135804250415255) (lf 135804250415255)) (node (lf 3326223) (lf 8781587015776552484896) (lf 3326223) (lf 3326223))) (node (node (lf 84023517546404981246148614) (lf 963886874261880856) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1556664) (lf 126450951569466) (lf 1556664) (lf 1556664)) (node (lf 122609909481630) (lf 7231844327605877866504) (lf 122609909481630) (lf 122609909481630)) (node (lf 3227973) (lf 107764488405060) (lf 3227973) (lf 3227973))) (node (node (lf 4228128799) (lf 9150485866255372320796) (lf 4228128799) (lf 4228128799)) (node (lf 57730333745223) (lf 138001460928574) (lf 57730333745223) (lf 57730333745223)) (node (lf 13355938164705535475786) (lf 7969687071156861091852) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3252619))) (node (node (node (lf 1105927) (lf 954863182198259723) (lf 1105927) (lf 1105927)) (node (lf 58827831894059) (lf 1117019159478976552) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465225) (lf 138003608715290) (lf 5436465225) (lf 5436465225)) (node (lf 136905708208312) (lf 882787995034877974) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 5435957261) (lf 112155286634520) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 9150485880549023481910) (lf 1499191) (lf 1499191)) (node (lf 48934106505241) (lf 122058944979012) (lf 48934106505241) (lf 48934106505241)) (node (lf 3293467) (lf 999917875538624548) (lf 3293467) (lf 3293467))) (node (node (lf 48929945346057) (lf 1117018059967332376) (lf 48929945346057) (lf 48929945346057)) (node (lf 55530505150531) (lf 1035937872572366920) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369789603) (lf 828755799051681800) (lf 15369789603) (lf 15369789603)) (node (lf 3211601) (lf 104460584534078) (lf 3211601) (lf 3211601))) (node (node (lf 2214830105) (lf 1116978477548650524) (lf 2214830105) (lf 2214830105)) (node (lf 119310502109321) (lf 1130517864806744072) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 882782497476739084) (lf 1957999) (lf 1957999)) (lf 3539325))) (node (node (node (lf 79791760605869320014209030) (lf 9060433978) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26941055082509) (lf 1026915279751823404) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107619411) (lf 138001058660388) (lf 6107619411) (lf 6107619411)) (node (lf 3162371) (lf 828753601236353050) (lf 3162371) (lf 3162371))) (node (node (lf 1812111379) (lf 94565113888792) (lf 1812111379) (lf 1812111379)) (node (lf 135801968320663) (lf 1116992771199811638) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117012018962530504) (lf 138003205652568) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3326247) (lf 882796791127900198) (lf 3326247) (lf 3326247))) (node (node (lf 85232590957989897410068490) (lf 774704901707366428) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 117111747322053) (lf 9150621000632472748108) (lf 117111747322053) (lf 117111747322053)) (node (lf 1062975421309026468) (lf 882780300735184904) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3473755) (lf 122060286918726) (lf 3473755) (lf 3473755))) (node (node (lf 12013854883) (lf 100059450884136) (lf 12013854883) (lf 12013854883)) (node (lf 113263389532354) (lf 1130514566540247052) (lf 113263389532354) (lf 113263389532354)) (node (lf 1933520) (lf 7674566191972782178324) (lf 1933520) (lf 1933520)) (lf 9060171800)))) (node (node (node (node (lf 1204359) (lf 1035913685262712860) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 963880277192015912) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713566560397) (lf 138003608666132) (lf 112713566560397) (lf 112713566560397)) (node (lf 958565) (lf 936830093333495828) (lf 958565) (lf 958565))) (node (node (lf 112710479093893) (lf 1117009263874179083) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468967) (lf 8486457131592242069548) (lf 7449468967) (lf 7449468967)) (node (lf 990910679573217476) (lf 138001058709546) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3326217) (lf 936836688792387616) (lf 3326217) (lf 3326217))) (node (node (lf 117108525670547) (lf 918844280247222296) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094009373) (lf 117653784674362) (lf 4094009373) (lf 4094009373)) (node (lf 761885) (lf 675614715594063880) (lf 761885) (lf 761885)) (node (lf 3391803) (lf 12348882992) (lf 3391803) (lf 3391803))) (node (node (lf 88521223348365) (lf 954848888547131420) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 9150621006130030886998) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500755017) (lf 666609715362562060) (lf 66527500755017) (lf 66527500755017)) (lf 3342697))) (node (node (node (lf 4630683653) (lf 9060565032) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 1117009263874179112) (lf 26940786663433) (lf 26940786663433)) (node (lf 5302214727) (lf 1130491477735243802) (lf 5302214727) (lf 5302214727)) (node (lf 16577781975) (lf 828753600967917590) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695889) (lf 900805692213133336) (lf 1695889) (lf 1695889)) (node (lf 1466515) (lf 900819985864540214) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571222) (lf 138001461477438) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3277077) (lf 828753601907441700) (lf 3277077) (lf 3277077))) (node (node (lf 118209782145171) (lf 1117009263874179096) (lf 118209782145171) (lf 118209782145171)) (node (lf 1597507) (lf 918844282260521032) (lf 1597507) (lf 1597507)) (node (lf 193520221224992) (lf 720650714149552136) (lf 193520221224992) (lf 193520221224992)) (node (lf 3227975) (lf 12348883014) (lf 3227975) (lf 3227975))) (node (node (lf 10805829787) (lf 8486421093999130017820) (lf 10805829787) (lf 10805829787)) (node (lf 57729796874309) (lf 1130485978969063432) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315742821) (lf 720652913172807692) (lf 7315742821) (lf 7315742821)) (lf 3449251))) (node (node (node (lf 581639) (lf 100061598367755) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 7527091331768779194412) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396576851988690042896) (lf 1130494776672829472) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 892989) (lf 972859988790263830) (lf 892989) (lf 892989))) (node (node (lf 3288604689) (lf 125351036780568) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 918834386655871030) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973385241) (lf 138002668585030) (lf 5973385241) (lf 5973385241)) (node (lf 3522845) (lf 101166210220070) (lf 3522845) (lf 3522845))) (node (node (lf 48930482233353) (lf 774704900767809564) (lf 48930482233353) (lf 48930482233353)) (node (lf 55531042086981) (lf 8412670172889455689804) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 74773770403848) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 999917877283455038) (lf 3391829) (lf 3391829))) (node (node (lf 88521290514576) (lf 1116978477548781596) (lf 88521290514576) (lf 88521290514576)) (node (lf 114362699776136) (lf 1130534357481406472) (lf 114362699776136) (lf 114362699776136)) (node (lf 7449960495) (lf 7969903243938975268876) (lf 7449960495) (lf 7449960495)) (lf 3441023))) (node (node (node (lf 109960357789828) (lf 9060565050) (lf 109960357789828) (lf 109960357789828)) (node (lf 130303739125901) (lf 7527172396562072010796) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916739) (lf 1130534359360454692) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 101165405093914) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 918834384642424856) (lf 12013707411) (lf 12013707411)) (node (lf 9076626847213796245654) (lf 1116992771199942710) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354006221000) (lf 5460866824533992112136) (lf 136354006221000) (lf 136354006221000)) (node (lf 3244331) (lf 122056931328038) (lf 3244331) (lf 3244331))) (node (node (lf 10470252690) (lf 7895981168451274506268) (lf 10470252690) (lf 10470252690)) (node (lf 117111478853765) (lf 963886875604074580) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 74773770584072) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375457) (lf 7969930299621600002122) (lf 3375457) (lf 3375457))) (node (node (lf 8338730055520019054755) (lf 100061598367784) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 138003608600588) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 828753600833699860) (lf 974931) (lf 974931)) (lf 117656804573208))))))
set_option maxRecDepth 524288 in
private def p32267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22422085b304b61bf433e86af016e037c6364c778552019419882e920ca01e463b8caf048a2f32836c2a920d60cc417482f5185d41ae0e881cd1871095e0b4861304ae41a617482cca0cb039c19e503f84aa176450a425780520aa481e8331019207441fe8665050a32a467585b313e631ec1368cb882d3199412b816901360aa4142903d83ea09a204dc16918fe427c04d8c99207a08ec81f503d82d231fc64c81e300ba095c1358665207a02b405881b1197a0a14152833120b70b5c853503da07a32f281fcbdf00863f0a81ec1691932095c1358665050a0a9413480252116316c043903d198a037c834503d854a09a4010809b086e41ac0664cc585221a1602e905e82d341ac84f8257197a09f4656828f011209ac342818302fa316c81f816905520cc417482f5067a30f402d81b920d905a66628169066631c20b4d09f04ae32f481e8bdf01b609f46568c9903ce017481f8685030605f462d804d01360294147808904d64194157905b0e1633d433c8425083619dc37d8cdb19de096401a834302d2005283ed07d0dd941b682d906d19e940fe84f8cbd009a026c81f8c99047e428a81fc065055207b481f822ea11306e40995085833205f2342c68520d140f684f804d00c242a2342c685018640f48558bdea07b427c12b827d195a1a141548c99018632f41479089213e095c65e823f04fa32b40f3828f05ae421481e50aba13e0134854c09b00f1429e1578fe3044542963e386ec8d0b075484f8257197a09f4656804d01360cf434290a39f862f7a850c7c90da1427e12b909d8cca426e143828b054a425204dc2570cca02f404d9099850e425e145909583de09a204dc257197a414c05f826b013603a407380e507f233d4638833d17be33bc83282e900b2022c64c8291047e416a849c44b0a6942463e3873aa11f1f24357425784ae3312846c6130c0e018c03282ff20a91a16835828f06620bac1748c3d1932054c342508b83920602844c68502b2054c6108c3d210f03ec0a14685847e037c83281d90dce1a1438782b4a10b017411186ed0cf21a5406d9065210a054c001806ea10b01740a9823f0266088c841c6c90f561bca840c13300de41fe361907d8f8e1a5212bc30504ae41bc656866720a641541998c71197a419406f826d04e231fc60182cb009a028c6108079030606a45ef81c90302056401880f30dc7076408b86e320f71f2435d4257a0d6331418290550662095c05e82a9193232f411f823917be31fc0238078a0f31f6c3d8507788360fe283ac6890de9095e12b906b83a233ea82cc04300f1209e3ee87a38f9e1e8a12bc2571989209607081d884af27cc4f1906f195a095c412882720d60ccc6388cbd01be417c21b9058a0e70bac0a150718dea02dc34486b4a0df0a94132506d9f7a33ea835d06520d331c41998cc4a0cf0f5c8255065836206cc0da8c5b20c230f2831c1e7044540f681e8c3ca0c3040c0c0505f855e02dc385905d8f8e1ab282dc0e3055e1c2c33c86ad016e10ec67150598a6a33ea82bc04b0145415606080c30661414e05d9051817a0cc2827c065055241360f6822ea097018403f504986161952823c065055207b411850458c4a19c47cc86489f7301247dc504381d601e27cec6251f3941067cc864aa07f0ba4662503d85d6331238dc3770a4e127a348c6910e3540ee0fb81f90c3502662958098a07313d4329468f891e1d8c326868f0f8540de28f81d70a7d40d6313859f0c911a4e3dc86930fb240ce3128672a00b401438e50318c7a40be1848654a05b075419e502b8c660e6c256502985760b3a813c63d0612195a812c5ff0ce5408e0f8802aa04314fc31084730f061d84247501f83de013410b501d8c6219ca80dc47d0a52406609384a0a02f1f6c38a5015819614da809c53d20231d7c3e78780a01f1874326500d825e0b82805c52b0f67173433547718f6618123b0c7bf0ec11b663b887db0db1402602882168e4b1de43c38724a00f1f6c3b850058fb61ee2346c68d0e320b82801c75d0ecf1f6c3b3409983ba02640d550018c6e13547ffc12f095d3ff63078fae9ff70a8c1314ff98c923fde29e8ff58f7a1efc3c14ff38ae219a424f4ff18032009c1c64fef9bb209dc7904fed854a098a7f5c1df1fd3070c19b4fe79fce360c1d98d7a9fcf0f246c283b71af13f961588fe38dda1f1c3854fe1817602fc29a4fdf817e03240ef43c987920ec46bf4fdd8e823f6e3d586c89fb3071429a4fd7818a00aa7eac6630f1e1efc3e841f183e207cc30d4fd397b63f4622583fc80f7018407783d900f53f3e22780cc9f9b182430a84be9f97111c7e4c1c50a613f1e0e081de9f8b03ac7e1c06100f13f06075806107ae01ea7dfc0fb0255130e39d87c70ea912f6261860b09793ede0e281de8a670d247db452f8a6603242974fbd838a3eee22385349f73018407683d500f53ede20c83f5888a0fd27dac215041a00aa7d9c62b09d619327d8c6111f5f14ac3354fad8a2e0fac2e08fab8a0e198c3b88fa98fb61f2a130c1f504c13e9e30e864b0aca3e963dd878d8f9e1e327d1c6630e0e1ebc3e94fa18a2e0fac2864f9f8a2614227cec64b1f3719c47ccc7b91f2f1f6c3ec4f958c2a182c2c9858d055608ba7c9c61d0c5619327c8c47f090200aa7c7c1f5054608da7c6c51308ee141a324c61d0c91) (ReplayFast.packedGroup 6 0x16647d3509fa13e0cf2830c1c720c1452e017803117e630548a4c0fd033605fa8a3c2b906460c5284fc0e7213d45160a9814f181242145f05143884a029a8a0c30b14b11aee35d87c90d2d44fe89482cea27b31142d98c50a27703ac19e513982de315a605cc0b067a330489bc6651f7a17da89ac449019944c61478291190144b62278534a1bb0d1c00a50d980b62f246558ca302a60eec03b4c0b981601fc86c912d226243741749133178e09141658c72a267011489550dd981601fc86c912d22620ab482a833103a23254117801b03da44ac86e8bdd048a31f2898c2ad225e0ccc33386070c2206a4898806505d2414c198822f03a2006c26280a318ba22ec4ba897f025e30e2898c667035230a462f8c43181a05340c288baa25f07341758330a25b01fc15681c9223d449e1228c72a1b3302c03f82ad0666233c89390d90392422c198906100320ba48958c2918be054c5e350d993da278c19986670352257c0b58c5d225a039486c5127981601fc46789ed13c60ab419986672252449c022804b225a06ac0b5895ea24f27b44f18c0b00fe0ab44679129225644b40b5912712bd44b61998c43178230fc174815306620734611512981fa422a893cc0b00fe043c46789ed0bae0c84303812713d2188428a8475224e123c3b187870fc619d2893c4c709ca194c4fa50dd848e092c1658bc4998b02ec82b4c5d98ba33145f0818517c533160c68187180d31766048c3f03162f92605d0dd224e43dc199906f0cce1844895801900860114023804918ba422c83981ab094a037c8948c0b215208e46624c0b981605346134cc5a0de33144af89e90226303a894c8cf047244a2895c0610cca01e407685f6a25323a4479804721ae31040b588baa1bb4374894907380c607348395129a0de437484590a921ee0ccc87c91272252331411f8c9717862efc5e0912b029a0b2c5de50c1a18217aa895c66711e623a40b588bb059606a2894cbc918c230ac11f8153119d3316156829100ba331421b85eb0af63f9486250dda1ee0ab419990f9224e0a4410c805d20de184c3088027225203240e681d10bd60ff42bd81c9215204341658c97195227b44f9905f07da4372894d0f7055a447a893d0f7055a06c488f5125a22206ba891cc69036a30d2890c06105d6414c03c511f860a0cc288ec1b118c206cc0da8c4520c230aa85ad0b500ba1acc37980b70bc208a237dc7c70df5446e33284530be5446602e82950cf302dc3568679222f1c2c15a5115854a09941358cc4a21702dc85c9062a1ff1edc37850f59856303c5e490c3829e04ca82cc0db01aa2eea64bc239047e2f1262ec6670032010c0238045211642745f281ab18ba302461f818b04ee08e44af4c918dca32263db86988d03017411f90f480ff095c03f81cd05d60cc40658535192901fe12b8c890d021994614807f036a442c62f4c89810e02246218c810392430a340c0cf01b62f1c030905880ff095c614805b02d2443414a80b70d621a04363873f00fe0ccc62f407f80b6443487f8153029a05545e38c0d19220184022807f07ae3f0c6458c89017602fc64b8341220e15f41d250ffa1fe016c09a84a90a5e3252889c5b3191944460728078a21f054c0ec510d8886322a885d0af1929442602d80b7217604ea82cc0db01aa2f1c82c8be8a1ff03cc07c90fea20f12a429c8c94a20b038c05b51038fb61c72880c0db01aa428c83b8bbaa1ff422c62150fd81920cc287dc3f917ea106c66f50f981be036c5e150f78cca17c287ac03100dd43ce309860703860ccc17f8330a1e332342c18cdca1df1f2435150ed85ae418a875cc430b06313a7d4c6050cc63ea43d850e9a1ca19ca873c61d206643963318fa90fb1438e2b290798c0a41e43c550e181d2013405150b9a1721bc286fc05d218943766468bd5218a036c7f250db809e029a86cc0430145435e3338043008a06b283bc44520ed42ae220844319b91a2e3a280b70d161ada344c6ed0dea19e434486950e8642aa86ac6b1016d434e05b86ad0d6219e434086950e7e42ae8558072a1a31edc39f50cf8dea1df43a150cd80ba017c64550cb889614e2864c1e104d1431e6368333198143160f38224a1870604152906b804a09a2657c2a504d12fc68428c628cfb110c659425784ae427483781690cfa327c0b482570cfa0cf4657816904ae19f415481c306620bd48358bf0a17f01bc0018132a0d730bc032906b0372016c06a82710536022485f80cd218310dc85950bf8cca03bc2f9506b8c2631240be8197059d32be0b482570cfa32ba5f3c04500f119f684e906f055201941748333066208bc06481b103a200a40f081ed07fa41ac65c805b195233ac33e826d04e22f9a85bd0b7016d42f63db86c6a1771b1c85cc7b70d6142de35990b59fb604ca661ccc31799095e154825703da0194118860f0c0e1632661c24b198542ce05b86b5056642c63448710a15f3ef42f950ad837230e2855c007073d42a604380891889428e07180db17ad427e0cf9056a0d31f1c361425784ae0aa4032861320d208ba836c05b006603640a9906580de417605b903da0ba1a5263bc2a900ca0ba41174257855240f40b4801b0052095c63b80bb019206c40e881c307fa32a40f0801b00ca41b402d8c7b20ca32e236ac7ab0da94196122826d0cfa01e45ea467d8536)) (q (ReplayFast.packedGroup 6 0xe828bbc43f19c145d60e582d70bb632548268c7b049233e28b9c5b319d545c6017803117d24524606516d80b200d41e38070a1930a84656504d818e03048264c7d848a092c63e4c75875e0e7a2edc1cb20c2176c61c4b25818e418c11190c91855176e0df80670bb6036487c8c628bb745c40b28325037e072c0d880c9018e0164592823f0476318c63a85db0f561b24373916e964b45c40df81cb036245b414e8b25210142fe063906304464324630508180b21b2c3be86f50446003c00290808d97016434e86cb217d42e685c8226a2df06c402c815302660764079916ea2e345c438ad0610e2945c616d916ca2df060c0bf516d8392072c666516b99620b6c61645db852e079c04486b30de602dc114857b0bb617ac67d46d3a17a1b4a847c015016e423c33d516981f60b3a84ac6b504b21c063be870098eb31d484a8c9aa2cf018c0e784b50289458e1fe8cb48e6f1edc39b516181f641ca3a2c72f0e891aee35d8116a2ab32440ec4c7783da31da8a0c05901a24502609c14f182545060488071227f3224352513381f204ca890c31104b14106289903d88ee1422326c08904b10936812824d0c9a1f02812c61d208132fe332828a8e3b10946784325864a0c1438e471f8f9e1c7a603c05901b206d40ec8133176b42f4372487f82fa199c0c080fd035e0234830887e8e3b1c7483083250c26181c89f82fc90ff4514602815918491c76192871d188e21fc5da8bc1047e312462182e906752ed65da9133180d21fe5da8c0710fe2f0462ac061008a410a620c75b0e5e1aaa43fc87f18b11aa6380877d0d5121fe5da8c070e3a092443f8c48976f08041694bb5821e21a4192490983ea0a8c13448698c260c14167486783aa0cea343c77d0d0d20fe32586f98cc61eec3e787cc8c9b1ebc37c4325864a1934191883e864b0c945da47d9816e40f40384325864a242441f864d10ce1c743ec8c07037e06040128c11183e08fc29a8c0d019608ba3ecc83f0c9a1f6419288670e3a053c4348c4704963162434d061037e06046168025047e30a411780cb0a6a30e2192cbb7107e1934193832510d22f0483081bf030242145df80f317762f6c29a852f179610dc25480d522112ede484864d107e03ac433861300f2011c1694bb5907e0c8419d4909907e1934484906101fa05fc0c0819703961f643b98c3917b62c960a98c6c90cf0c8c4334909907e0c8438e890917820184022807901d60cea484cc49188e091443fc2cb18811f6619189088ee702ec0608be68c9b21fc592864d18461dcc07d8143039e315a3b9cb250c9a308c333861118ae14bc25a84a118aa2c6c26f891a8c9b4184592864d01fa060438ac1cb187119365929061176a2b143188b2d0e3a199c3088bb70942131c65f8b3b0fb219343dd87b90f9e1f6c3b9871505c63e7e3018f9e8fb332fc59d84c7176a18c410c821f166e19343dc87db0fb2183c303866f0bae165a65fc4f10a5e30e25dbd06116362c948ad8b2d0a2a11d45da8ac50c620c2c48d8b3b09ca19343dd87cf0ee61422592c83f06422c9419d468f8c3a11d427285150d1d2c96562891b025e2edc5924c099fea14fa5dbc12d0c0e184489b84c4907f30245db887f107e409448d483f976e184c1698cbf224a305441f891a997f184c1698bb7123645548904bb7976e455465f50558c260b4a65fd1410662074462b4bb7997e44945db91610596305441f8908a08318943254bb7976e302262ec613227d2ede8b186310e3a0b2c1858c5d224a2edc6258c15107e257419d8cb1037e060400c8fc5179e092c820903298bb458c318833320aa455462e516580fe320a62ec2cb05721c7433391210352311c465831d18ba0c5402691110e422f043df823f0e320b7a8b1c71d0c260b4c8b091291882311c1238c58a2c3184c169871d189631e407e817f0302048c06080bb00f22f3c1248ccea2bb1f748abc7cf0ee520fe41f814f008e2f3a8aac1c922820cc2890cc4b180e0ccc61f814d02b2308c5e0804722414096087902518960ccc829915d187e054c5f38bc0a04b03f4894817f030244940cb81230176319403c8153179d30263099157197d20fe0a6814f18ca3f145e7471d8e3a302441f8c4b0666312241fcc0922aa1c740ea8a4b107e06fc0c0817d003203f40ee88e300f2144c812853f02ae05445de50258f021e143e787870ee61f8c8128f9e981345540968a170c26181c1908323140a302417e47bd8f7e1ef28aad15522b5457e35a80b6a2ab1c7450b8c09066644928a0c2ad21ed449662590611861302619191548e3b285c38e83210646281418283388e3b199c19d871d187e418489481c9211605f46128c09003206bc41f88e32222053c5e1471d91c61c7419d883f0cce456c8ae810f02b2056c8a082eb18462efc0e4908b02fa00648925141a2b6285c50282b90c620b8438a87170fb61f3c3dc871f062a196c3269140a2bb45740e6906105d6050c07d8c06a2bb308c8948c04a2b730bc8308c48a2b31db43c387e28ebf1f3c3af471d86761c743099157859e44a4624471da2b2455c38e9140a2b3285c41f831b063a27cc4b8909d012e027403c88e302a605345e0912917791c76312861d0e3a1f6c3dc864d02aa238a8abca17228e45561828a04a2a718bc339515183920cc28a7c26704ca00940638180a29b) (ReplayFast.packedGroup 6 0x442a838ccf10872021c88a8cb899a7021c03f8665062232a448482a704ca32ec1348c9519d607840f7829d18f600cc8388cf10892334a838c05901ba10e405b86af0f9219ec86e8ce0a09b11ac0664cd3819a330e074828a99770a9c1348029089a0ff263ec4490c1e181c48482a70e1d31d605b823b006619b63588c8900e501fe33681c500fe31be06d8cb88d6f2ffc83b8cf08cdb01fc06d80d918c50fbe35b80b683d3146418885b30a0a0fbc12e825f07e22ee4336831f03d131a624d850098770ffc1fc4be5876a053c038472b829e04d20f5c05902a604d20f4c1eb03d217247d4471d864a44f462d43f38b660fca2edc2992191074e16b822e826332243ac407f83a601fc65881d1197101fe03f890903a6326c0988c470192199c33283110bb617dc65d8cb3077610fc65c8cb5038a0fe483b8c6308ce06ac5f681871335176e0e985db19650fbe14c83110022004c0bb83ef04bd176e098807f121242a40e98c9b053206c402c80b70d621edc39f80c919760eec2ed839f067e0d1c8b145db8192031c2bd857d0bb5074e098807f121242a40d880c9018e074c39585eb0af630ec1498be5038a1c746708cf918cf092c1dd8c5e8e3b338433285f700fe242409880c9087e1c746548cf919d60c441dd83f920ee119c5ff828718e92f9661d82930192031c395866500fe17dc2f5857b03a604c448490a9036230fc6308c6f18ce0c4412583bb18be10fc63483f920ee119c1438be518eb09c45364c5f80b2434a61dc1d3217e31b40e990bf03863332617c68b07451cae0e9807f04ae1cac85f8ccc8e5701fc12b81d318be30bc19d81c503a601fc12b8909183e04c485481b100b202dc35686b30f8e1eac385872b0e3a32a4188832b05ae413461d8c7a98bf31c40e28cfa98770914618c26d055d30be8be8443038a3382603c153180d308e8558ce3087e33ba0e9c1d5026201fc48490a90362016433285f7186209ac61d828f04da09c4611886703a233e40e98bff18be41dc34a8ceb0f8e45dc613c6ad016d308e03f8c27039e31ec6118cc0984f054c0ac8c27180a0b2c6174c5f8176016403b916d00de0eec669802d22862fd261dc07f1212019c6548cab03a2073c1258c1f18560ad48bc90d89863199403f85f70262242485481b100b230c41439077187632a46558ca3194a0744125843f183e417a61dc66500fe17dc4848c31050e41dc0ea828f187607444334c3b80fe04c448490a9036201640e98ce119d610fc82f4c3183aa302c19d4c2385da413260fd06d052632820e9c07f0262019c63e8cc3209a0bb417481d2964b031c16e4729a15231140f386b480ff0324063807f05bb17ac30786070b2501fe03f81cd05ba0c0e181829f0542321a181cc99053a334216ec30319f61ca403f81cd060604c464a8ccd18ae0b746548311164a110c6704b2585ba32a40f3813118ae021c0d880c900b202dc35786b10f921edc37e873f04be16cc67583fd19c20cfc1a4858318ea336216ec13118ae021c0d880c9018e0164134802903c207bc1fe8c7b19d608ec22086b50b06338216cc2dd05b23ea2394c07f03820c0c06c8c6c80ff0c0c03f8c388d6b41c4112430380fe073c6148303048630ea181c07f039e30a435a81d118620a7406480c700b20c0c112857b0bd630f42c18c328d6b031c0f081e704d230aa181c05900fe073c0e88c310262308c61481c5184a0364181829d0dda1f1c38582b522d50c0e14e81b1018e2c9437686f10f8e1edc385872906560c44615826504d60abc616407f80fe1ad462f8303183e32e28bec44318cd0c0e03f86b518be0b6c09686130c0e0c84181917d22fe0a7402c80db2302307c8c18cfa983f307c8bf5183810e0a748c18ca9062227da8c1c1b10192031c1348265005209ac1fe905f088233aa8c0c0c9018e17ac2bd8fe3044d45fe098871ca2fb08fc63181c50e2145ee14880c9018e17ac2bd82251fc73f8c15a4c5f818e04b403f8c5f217f07140e88c64998b049c2524c5f999a43cc6364c1f85b60a740e280f90362016429784a902761b243d586f3217e090c637471d98ae071461f46b580fe317c0e28c9480ff219c35a81d50192031c307860719060cf403f870f8b2617aa35ac1d10d6a1b9c3d5870f0e2232e406c829105691ad60e886b50e2308fc65c46b5836203640a981d9030633140e881310176016462b8087030e307c38687110f6e1df465c8bff18f61a6435a8291009a02940378077016e00d422b871d19b133160a980d9026206c4063823b22f61a643db86e50e1a076460f8c4705220abc135826d04ca311260fc18303a206140c38cb917fe307c14882af04d633128bdc059047600cc037517999121c328bac42508dd45be254852e8bb717ac65e41318396176c0988c94a0db0a641478cb08e2b0b2c19c4131921204c438a81bf039607240d88059199a31b465480d901120a6483680b70d5a1ac43e387b70dc21b1c8b7506d9212072c65480890e2a06fc6368153019245dc67583fd19c2009c1a4843b02fe33646788183006a0ebc83b8bff22821cee1388cb882631c542ed81bf039607240d880c9018e030402c82d7192a3334636890901b2054c65480890532413463d803303ca45d4836806f0d2a1f1c39d867722ee33ac1fe8ce100520cfc1a48237002a33642bd8131075e))) (q (q (ReplayFast.packedGroup 6 0x112426185eb019a334c2bd80e9180209745fa4c7d8556242465384490bd615ec6518c6719551c3e8898c988a070ffc2374205840a31f46454205a2ee31cc04380590e1e0c0c05b86b10f6e1bc435787c90dfa1b4435687c70d2a460c86482050a060c446438505047e160c86245038c0e183c2cb816d010e2cb40bb81751656003c07b81830bb20964610850304d609c40298c0321c303a40514205a2ee1c3c639808700b20c0c05b918318fa320410290c799b23252102c0cb040931f68bb870f18e6021c02c8303016e1ab43e3870b218e460a387d1770e1e31ce0dd81b321b244ba387c70f18fa41b48c1816d010e016405b86af0f921b4437e9163190e0c440bb8175001e060c12c826b04e209b45f490e118e5458e35687c70e16431a63ed18322ee05b4647916319951c3e8c1917f089231f43878ca1037645aa8bfd18322ee323c6538ccb053a0a9c13281bb04d645fa0b8c2a502e1460e8bb8cb71972111c66c5163847e458a2dac23f0b6946061328ca0a2ff021c8bec059047e417a8bbc45319d945ae0438059016e1ab43e3870b1902431e11f82b481370c0c863809aa2cb032c134826503c209ac8535131a2620a5c64151638622284289ed0ad19c1337e66f8ce0a27314d46664c3b82da021c67d8ca9187633ac1f9c34707e544be0dd8ccca23718747ce50b9a17202da88cc7c90e91442e02c80b70d5a1f1c34a8073000a1ad2869c0b7217604d20b6c16d00fe434c29a50dd816e1ab435887c70f6e1a5439f8071000e0e72387c60f0c0e0a3438750d999963ef4632508da11a0332869c16d089e111c864c6650bdd431e14a829f19051ba60178347080a024c35287b70e7e1ba266fc44719bd318e6318fbd196d42b603f84370a6907a60dd808703d141c602680aa99f31f743374ce3888e113c67a46e980b21ba266dc07f2125336603f85348dd30ed48b7839c840b1ab43e386e904ca09a413581e103de31cc0198245040933461a38059016e1ac43db873f00fe160c63a83a5095214e4065844704d232dc0f0904c98f7111c29c4c6f80fe44b25dcc2db21011c4621f843b194a31f467246b785260a74641425f8cca0a9c0b885f683d303e416d910882db05b40f48ce104be1adc61d8ccd0e2206cc863471199f62ee414d8443010e01640f385830e221ad261dc6b7010e06ec61d46b781a2037435b4c3b99f60a6c670844300b202dc35687c70d4232e488d8cf120ee111437f8bfe855f0ffc22f425f82da33ec0f48ce10886021c6548909192a0a7c2c18c6f04be33340dd8909192a0abc670871118bd0abe67083af076a33642998cf083d331bc0b68cfb19d611040f48ccd04be32a42d982af1773095c64a42af82da33ec0438165197208fc88c9139142d097e03f805912120a948378c9504d20cc4135829f03c207bc16b8c7b0476088c37687c70e160abc65c41e982da33ec220808700b206ec15080b70d5e1f2436886fd0e922ee44848ca90b660c440f4825f001e05ca5dccc9502da33ec22080870376016465c823f054219e237fc271187609ca2dad165190914160b48cd08a07016464c8ce3197a336c11f8035075e01ca139c02f012905be11f911882db021c03f805902de05b422683f919760ff467083ff19520cfc1a48cd9006a0ebc1398cf120ee2ffc06884c3051a0aac65c8c9504e2079c11f825900e6322437f44c3889a4322139c08700b2037421d8273051a0aac1568cb9192a333411f81bb0cd909ce21d80dd0bd615ec22f84c3198105b6043805919d605b414682ab055a0a9c65c8c95199a32a406d81e7047e06ec670843f0d6a160467c416d82da1124675808700fe32e40b88cf9195209cc85681b300c631b416cc0ef019909ce14785eb0af6338412ec0db087e319a0b6cceb0a0614145dc816f010e016467880dd087205b414682ab055a0a9c65c8c95199a32a411f81e7037602dc35786b10f921edc37e86f120be097c831827304de16d416c416d99d633c421c80dd00fe01640b6825d195241c405881bb215a333419882d705ea32e464a8fe3847e3f8a838c5eb0af633ac8698ce118eb10e402c834718e9330602c8c75876a0e7a12eccf101ba05bc043807f00b21994484826504d23254135802103de033463d823b19720a2c148905f012e059c4b1416d99d633c405f8ce1068e0ed463a8ccd02da32a412e8cc121593f8e7f1906284bb0ed467580dd02de021c02c907108720972869cceb0872037404380590e7e1edc35880b720e30a3c65c416d80fe0cc416b8cf101ba021c02c890904d232540f081ef18f608ec01980730d2a1f1c33b801502da41c263acce1076a02fc21c80dd02de021c02c81bb18ea32a414c825d816e1ab435787c70f921d5437e845f07fe0fac200840504ba33645ff826b21b531d602c890904d232540f7829d18ea31ea5f6c0db01a22fb2336c66d016d42ae3e3875508bd413611f86b499db19942fb4cd380fe112465a8cd319da092c41680cc82e309a4010817099a70c84077833a998741341fc41718cca099413480cd03de330a0b7c16f02d605c485590d301860ab46698ccca1a730e403f90d3199a0cc416b8c07218d434e1888cd31952008413450c987f20ff42358023019942fe1368c0aa15705c40b7806319a633341568cc1a25e3302838ccf1010e10e48388ca9052e) (ReplayFast.packedGroup 6 0x2240f390f120992fc6065826918cd0b66611816d0cca316c63e8c5118860b640db85b5215e30fa16cc08b02da311c06d8cd118ad09760b6807f05b2097460b806519da0aac627817d0302033407e8bf0982f0b6439582d900fe14d464a825d0fb2418403f870f030203f435b8cb3047e2f8e6198be3182d301633280cd0bee2fc63338c0484bb0b6403f866704ba05f40c0801f01fa2fc467682ab019a301607780e9035d2fc616c825d20c21cac387807f030203f435b82dd054e19e465a8bed991a30d460c823f17c70b6c0a790808e5705b403f85350b691c3e03f80d901b62fc45f64679868e10fc04586b700fe060407e80f320c2016405b86ad0d5e1ac43e387c90f6e1a5433d86c70de2130c33c86d198523034883872a8cf301fc0c080fd01e6418402c81e7002a00c46088c05047e0b6c83144c380fe060407e90611936303c6158be31901097616c816d188e3144149808b098633b415585eb0af6316412e81b70b6a3ef461f44c382da311c03f853502da310c11f843f01160a4c06d80590b6a19e216cc16d00fe016406280cb086e112422786d10b6a0b648308181004a03cc07e82691836130c6598cdd1866305c045814f016e1ab435887c70f6e1a5436386810266074c64544c3819601fc16c8181004a09a460d80fd20c205b422785b50892031426182310af61c3a60dd06d183e326a387c70f19e6329c6728cb7011209725f2c6d100b2303c6158ca700622f92261c0cb00fe0b640c0802504d203f4079906102da113c2da84490da210dc02c86b71876022405b86ad0f8e1a5460d84c3196a323461a8be31831306e3688c8f186e306c65b8be3829e1a02261c4370d6e05b422785b508921b4403f82d90986101419d908517fd0b660b6844f0b6a11243688437017e032c02c8c4718a2314c62782930116130c16c83ff080210142bd8c4d17c6013c053826b21811bce66483fd08963332364c059187a32b464c81bd05b6318c36487ab0de6418c1218cfc97d701fc0c080fd01e641840b6832500b2022c22085b31902303c615814f05b604cc36487ab0d6602dc06c80d118c242145f54ccb995245cc67d4c7d82da1c7263ac089221131ce6158c0718c131c6065816d064a01fc2238ce30896314c67281810b6600941348ca698cf10dc0b6832500b230ec04480b70d621edc3638c630b66323461a8c031831318e02c8c3d1842300c64c4c3b886e032c02c80670cfa3204615808b05b602dc85d90f48fb305b4627470f876a037421b80cb00b20b6433e8c3518320224018814f0fb11146065807f0302009413480fd01e641840b6832508a2112c3878bf9837a30f461a8bf58b6630aa387c5db01ba10dc0b6832500b22fe45fa8089016e1ac43db86c70e1e01642c18c3d1842300e16d90c297f3037421b80cb00b20b646778c8d0cfa30d45fc8c1888a3032c03f8181004a09a42ed8027076a0374229843702da01642da845107f60ffc654808907d13006638908518052fe604481e705b6053c85a4bf5995a160c640474982da315a37fc58118b11b460b6807f01b2034406e8c6b17f24214629468ba1221a5233ec16d00fe3144652906b030116d60de8c3920c2315a261c08b076a01641f4c0b721561ab216cc05901161a2c63a425f855a1124199908c82db05b40b8c0dd01b603646318cb882db05b40b883e904be05a412b867d221a08fc368425f87d205c421b807f055a0cc416b825f19da0b6405a843719b232e40bb8c9487d305c40b685b507d233b42618311165a177438844c382e242b466643e98b6a05c403f8ced0dfe019415584c307d2331c21f8cc887d310dc03f84c302da0c446698b2d07d203342358b088dff1d246638ced0dfe05b42da83112306325411f8a108e9333b48c185b502e210dc03f913902e210fc0b68311215a093c3328ceb20ee0a1c5ff827114e916d60b885b519da1c44221913c8e2333ec37fcfbd067519f633e8cbc8b6b05c412fc07f02ea328c3888cdb195105d621b825e82e305b48c1817502e205a412b85b50da3183c3038a4b0bb2165c52443f380b208fc8b2417182ea01fc156833119da11240b882d980ca0ba416c833c82e305c46768449218d05c68c18171051e01fc0ba8205855a0cc416b817780b23f8a0b8c07f02ea0ab48c1917702ee11240b88535195105de03f833105ae0164653890920de09a4647826b03c208fc14890a682eb460c8bb816d010e016463982051212307c05b86af0f921b4437e8bf518020fcc6638cdf183e31cc0438311165a05dc0ba90c9001e03dc0c1825904d609c413690fb18fa16cc66e43f398022fd48bb8c73010e01648c182051212307c05b86af0f921d2435687c70d4205b461d8ccb0a0a0fcc6649077088a1bfc5f94c3b98022fd48bb8c73010e01648c182051212307c05b86b10f6e1cfc35787c90e921bf4368816d00fe0c44596817702ea004400780f703060964135827104da43246338c7d0bb230ec1d28c7f895214e263ecc21180631fc02890e098cf111c61d4c01840a24246518205121245dc6538ca117ea31cc04380592306307c05b86af0f921d2419d8fbd18752fd68bb8c73010e01648c182051212307c05b86af0f921bf436882ab18fa2fd466584490bd615ec6638c67199d2fd6155806502da021c03f831102ee003c12c827119da)) (q (ReplayFast.packedGroup 6 0x1fc5e480ef03be435c7e242578d6602da0b4c169067644b40b74205887244120b7c16f03a7010c7e2417180860184888416f8cce1994143843119520c445ff8cf1080a1cec537416d808e3f120b4d12d013502ce22380cc8163006c03c409b80fe2f6a041c049010501fe0e9809b00fe0aa419882e918ba074c12e809b83a601fc0b7809b20c2060401383fd0196112c19890f305ae05c204dc16f013602b405881d302da01fc6218c4701663114152833104d20b5c01483f307f902ce0b68c47188608fc0b78c4f013602cc05680b103a60c9402c860f0c0e08140b4859721d640fc4f890c5213a1a2483b83b518a5081604d80ad0162074c03f820482df074c03f816f03020094657816f00fe41840e9816d064a095c0b4867904be421484e8c0b060616cc1388bf6860701fc0c080f302fa060c0e9912920c2026c0568c0f098630ac018814f0d750b6608b87ab0d7d097e04d816d064a44742d9912284af074c03f9061055a0cc487982d718de05c603f818101e605f40c190611872301c636416f813602b405881d302da01fc02c8c43188e08fc0b7906f054a09a4135833103c2416a0b7c16d013602b405881d300fe31f41028c448137074c03f816f02e2026c2ed8256813705bc03f825f0302009c1fe80cb086e113404d830284bf05bc0e9816d00b2183c3038c43189e311c11f829105b205a42cb84430b061ca441e911482df05c40e9816f00fe0aa419882e912121144282817d04ae0cf40ee825f19d914160b68c45051e311a228c1d302de01fc154833105d2019402c845102fa060489480f3067a077406684370a0a02dc044808b0cf914160e9807f05520cc417482d700b21ac43db86c70a0a304c099450583a601fc154833105d205b48ad445183a605bc12ec07f05520cc4174816d189105be0b881d300fe05bc146833105ae0974830817d030243cc0c1802501e609a48988c7284bb05b46218291188d05be0b781d302da0c9412e85dd02d109760b7843704ba01fc0c0801f02fa074c89482ad180905be12e81d306060a940b78089011632920b7c16d064a074c12e8303054a0ab433c816900b202dc35687c70d2a130c2d9816f19190c0e03f818101e600940be818320c2074c02c833121e609a416b887f18e6022405b86ad0d621f1c3db86e10d8e07640998c2484bb05b46238c4304ba10dc66c8c5684bb08fc0b68c510116074c03f8059016e44543588c7d188a1edc15686f121da0cc20e9c16d00fe09746258181004e1bcc0b6825d224a312c03f818101fa30540a780f3003e0094387832501160c0c64389091942306c2d98505055611440e981b5199a44dc63241d380b2074c05b4451887e331a0e9c0590d621edc36381d302650c0e045816d04ba4494625807f030203f460a814f02fa060c387914b19621a0434b87c90d460c0c0da8ccd18ca43648428bf3080a024a181c25d196205b48928c4b00fe060407e8c15029e1c3c34086950f8e1b0c3568291011603cc02c80b7026a10dc2548539199909760b6807f04ba11444848c1b0bb60c0c84985b4860705b403f8303189e060401383fd08963382181c07f00b20c0c0c0870f004e0ff41fd8437088a112c1ff86c9016e022465446c98d5a1f1c3aa8cf1076a117a181c16d00fe016462390a918b6036c22180b70d621edc39f830307fa0cfc1a48c4d075e0e74254853918ad176e032844d0556330c676445184ba05b422885b508961caa228c6b702da01fc2288cb3189e322c06d9061030208fc07e8be288a3097435b82d900fe176c0c0802707fa1144222844b19e1176e35b82d902da016462d8c47188643ac22180db047e0c0c1fe8349189a0ebc885868900160892181c44b0e910b660b6807f00b2113465d83fd004e0d240c08c4d188e313c6218c45006a0ebc06d823f00e61a543e386ed0dfe431212ec16d064a0974181890918fa41845fc82d919ba0974181890918fa01fc0c080fd0e1e41840b683250cf2176c16c805901161b2438880b68d9305b419289090da21b242d98ca28d931ab43e3869500b23084018814f00de092c67e430385b209740b686650fb2418418181bd036e16d48578c248607097416c83030fb201fc0c080fd0e1e41843648bed19651b2612e830305b21f6436486e90e23110421c871119e91ba68a7826b011601fc0c080fd01e605f40c1870f20c2016405b86ad0d621f1c3db86a10d2a1b1c3748be522e230a46068091029e2fa4037827d224d2f960458c1e8dd301646168c111806320a364c07f030203f4079906117d61b2216cc25d02da0c9416c890918fa41843878bf918fa01fc0c080fd20c2176c611805917e21ba46528c3518320224018814f016e1ab43e3869500e20ed463885348dd301fc29a85db00b2022c05b86ad0f8e1b8434a816d064a4184368807f030203f40be8183088e31c45f286e90b6645140ec8c0097e305b466583248da32fd461e4679996a326c2d98cbc85b309740b6830305b219e42da872b08a231c233cc25d06060b6403f818101fa03cc01290610e1e2fc429a825d06060b64830870f00fe060401280f301fa2fc46118059182e02dc35887b70d8e1b4412e830305b2305c3878c230cf232e48a78c1f84d645f260bc08b19d519e616c90610e1e01fc0c0802501e603f45f88c2300b219e46548cfb196a) (ReplayFast.packedGroup 6 0x11f438d4bd786820e7235bc1cd00c61ada358c02f030e1ac25eac2ad1f9d2f4e35e86a497a30a4434c44cb99121af485e84cb00e12f3e2068092979b03b47e14281850219aa5e5c0e9034a109c0524bc985ae0cc25e3c029071d1bbe39883ef0d2a1d14377472f83e2085a377c073000e0e722d7c2910afe3f941124369844a1bbc37b87350e8a1cbc1b483a1099a16ba5e2c48b02312f0e25a8148964b2c940a14bc1808e3f0a5dfc581177b0d041cf4bbb88ce17da5dacfd50ad12c9608282ce90ff0de4422c5d10fb73ff42b846058eda18123ecd0690e551f5e0d986a70dce07623eac0e92285132e08c84cb02691f4e07781de8fa30d341a5861a8f9f01341408429014d1f36037907f0e551f2e0228fc28f931d543c2853c86030c040a247c781de11ba3dfd0b105691ede0a9872a8603190c17d42f985f2183418047b5a19e0e7a35ac05d0d691ec602e90b882ef0a440bb468980be1a223d7c089224107a614e81e88f5b02148a047ab8a523faa181c1b5060507ae0da81ea8f4f10ec6604273810a09ca1e4c3cb079101ce02c807280df0164037407580b201d2038c05900e101de02c80768acf187c2b345698c3e15a20b9c08702e5088e02e8222812b021404a425b8112096a1d0c05f07410e7e02f839e8123021404843f181160fc21cec05f07390e9602f83a48747017c1d1422980ba08a2112c05d0449089e02e82268277016c09d413580b604d209bc05b026d04e602d81388267016c0994093810a024a249c621092512463108490891f1884247464b8c3a192a327c61d0c9d1236310848c8ad7187c2b545638c3e158a2b2c61f0ac91e660318be68ee31efc3b8478f8f7e1e623b5c7bf0ed51c663df87188f0f1efc3c747498f9e1d22382c7cf0e091b6e3e786da8cff1edc33f46eb8f6e1baa35ec7b70d791cc63e38c268cef1f1c33b47278e621c9a384c7310e111b7e39886de8d9f1cc436747858f0e1e123bcc7870ef11db63c3876c8ec71e1c3b147538f0e1d4a36ec7870db91e863d787a68f371ebc3cd47518f5e1d423a3c7af0e8d1e463d787908d071f6c341479f8fb61e823cbc7db0f2d1cbe397879e8eb71cbc3ad47398e5e1ce23bec77d0f591e763be879c8dcf1eac373467b8f9219ea39ac7c90e69198e3eb86628eab1f5433147498f9a198a39fc7cb0cc51cee3e986628e5b1f4433146058f6a1812341c7b10c09005634180148cff19fc00a467b8cf6005233bc67700291ac606c80590d610cae18881bb05320caa395c0f900b64222356c1b30d5908be032822e846f019411b423380ca08ca118c065046108d603282348287018c0a1414980c605220a5c063029502060308080828f018c0a3414580c6051203ec06100f916d60dd85b48e5318e4329471d80923f02388c0651f1d1c3e03f8bde8e1701fc5ec470780fe2f5237fc07f17a51bf603f8bd08deb01fc5e546f380fe2f22378c07f178d1bb603f8bc48dd301fc5e146d180fe2efa364c07f17791b1e03f8bba8d8701fc5e046bf80fe2f3a35dc07f17b91ade15691348d671b940ec468183661a02358d15500dd1abe0e08063210d1ab604380f7030a05ca340c0db02b206148aa86808d471ebc38346998d321edc343c70d05691a1614982b48cfb036c34046798cd6174410b45db80c607040a1450589e618ec32944c3976a0762228c1bb00ba0b6c89943f38efa1cb21f6c46708550c9604280d504ee00e40484205802a1a1c37a407980f201fc19d81bf0302007c00c904317aa2f3c04581bf02fa065c0c1908520c201fc5e58bbf20b22eec5de829300b606f401b832501221a8c3e486af040a2f5c7de8bda864b01fc1358271229e2f22181c0f5029a04ca0b7c027072502c603f8bcc80f30cec0b780eb01620194309816d00f20b7602282d284bb01940e082ed028505be19d807f226e2f6a05bc1ed042d02c6058833b016e097438e807f02de2f0205bcc570163199405880b705ba42bc66642dd999a09760e2912c816f02c487b8cb118ca037c643829100ba01fc5e78ccd089e33b4076825d016e074c63c81e30a6a031c2f5857b044a1bb43e3870b056209ac136918084bf0a9c2f541d380c2074a12ec44f0c0e18441ec85350a5e073c26041d3808e01f205bc07f179e018411c807d008e31e2058c0b7067602c433290ae82df03ac030816d04ba01e2058cceb067605bc0e9866502d2030c05e809b02da0a2c058826684bb006c0218cbf04cd05be19d816f03a7074c04d416f867605bc1818ca882df01fc5e5825f02dd05a6332909704c902de0b480b7054e09720b4c665016e0a9c132826903de0a2c0b480e70042006c35b81bb010e05d40668449219a0b7488882a704d207bc132826b00fe2f1c8518c9720bd0b7603f9111179505a605b82a702d2097606482dc84b301748bd41698cca0a9c132826903de0a2c010801b04d61adc0dd808700fe05d412c844f019a03940b48bca84b31adc0dd8087197244440b4c07f178e43e464b8684816f02dc0648b24816f1adc0dd808700fe05a45ea8c8d194a01740f383110676074c6528cb517ee09c406a82590dfa1f2435780b719d63ef4672843b19b905a60b4833b1f7a097412f830303a63ef404d430386221adc0dd80870cca0a1c5ff827101aa29d44228a7b07da325405b81e72129097e7de8cb884bb)))) (q (q (q (ReplayFast.packedGroup 6 0x143c66081928bf30c848a9450f8612208464386df0f12131c658853e882b32c41848821010e02142fc865f082a131c40581d7206e064436d8780882b17e420a8527197a225a20ac50f082a22ca2fcccb10e9a1d5404580890bf231823a6c30919291046303866a86130c2445680870116144c28587750eee1d843d08411113611d4611874d116620f445b83950a0a194c4518609099215c41a9848c8e9b10540458087115a144c28587770f423262208c08b010e22b4289850b0eee1d441848529024e1042287c3950b960df424f84d78c2a15c220ac5bf116910461ca808b010a129c652835306ee22cc44b85c508290c26456883d116e021c04584c70a26142c3ba877922ae1dac3f187810a7e0754208889b09e2228c405847722a64004190886506120ce2208c4c70a26022c043850b22ae1e0429f87750ed620f445b847518ca1044451841d8c764122208c4c70c5e12bc0a6880a872b0e540878891010e022c04284110a22307c44d85270a52225c41088ad08b2142c3bb877b0ea21b7c209865f03251046208841d10961d3444d849f0c22108220ec87d08221d3444d849f083a184433585cb116510862e7866a883b127c28787770d46135a208c4110e9a226c1ca849d0842212c2ea841c8e9f1e1c3d2474d872a043c448851b09b631c2210c3950822108444d874f10fa1d323a7c5c311691d364488353072a043c310851b09b61c0e65f849288430e0c21088b30b8e135c381879f1931135e2e38085011230ca208c395112e104426b85251901138e2e585f689af225c2088cbd06a6022c04284150e9a1e7c26b83751869135e1ca8411093a014c1c785cb0839108618f8c80883b20f445b866b0c0e194a208c897072a0d4c08788910116021444d852119661d3c3b084e309250e5644884d70822107421085cb0baa0e2e1c5801d0729108620e889109ae226c26d8c1f010a10846648bfa8843224426b889b09b6307c669441d9122135c44d84db183e022c20e835d1166172c668889109ae226c60f84db082210741ae88b30b9630841ac8897010a2fec20d842098430efc67b866a8843022478c827d0af1107644884d71136104426d8c1f010a022466a8dd91e2e09fc33544119122135c44d84db0a36307c04580851096331c459835d0b8e107466a8f671bb219ac04580850842225c45a84590822322c610441d998e224426b889b09b6022c0428c2d199e01541ca841d0852377a616ccc71166224426b889b1096136c616808b010a370476a804f083e0e52663c89109ae226c26d8c1f0b96331c66c8ccb199e15c266cc60f0cd5333e44884d71136136c60f808500aa333c669841f17f72fec3354cd381163346673866a999f224426b889b09b6022c0428897071a11641a48ddf1efe333607480a69997022c0428dc11daa15e4664c04f083e0d241c64cc7907a22dc10086530c1215ca661c6170aed32fe3b1875489c7138c4054c1f810e022c65f8c1e9983044c4054cbf915a1dd43b084db0a2219a441e88b708ea12341a9835d116615c4304865289af021c0458085115a135c2888527112e116428587770ea2104c65ec5c11169135e456808b010a129c250847d0a1e228c8ab878109ae14bc289853d1f02378c22c841f112d135e26b880a987f144c29f483d997a1eec8128c3f107a22ca65ecc3f11661e8c45a85bf184132e63af878d0ac61804246450f810e022c238850f115932de2e5866a996b0844169487d863621f2639c087010a321c0c84c3f987e1eec8ab8c72983f307c4564c73810e022c6588c72996711642084cb18a2622b2656c383094930fe61f88910c4a139c8074c798c86131261fc625187e31e4312900f09ba134c44d88a319530df4653c47d094532961be84a699471cec3d085ba869718542b9857100aa0d2c1c64c9b88fa128241ec5a7107931e663c8c9b0a36226a64dc12719362082650c3830aed326e28f8c789933308445a4c959042323e18e887c991b1b743aa4c8b8f3e1d32643c1d7101531e663c84eb1015320e1be8ff29903049c4104c7998f222b263ec557005531e63128087011630a42854c738a1622b2638cc65115931be81b880a98db1d8c633c7c3201d3196043808b183e11d43ba8c638ec2123a630c5bb11693176312900e98b30d9c62bc7350ead314e1c18cc4824b04942524c4d8aae15540154c4b8f3e1cfa623c4530a79307e28a8c1e987f131c8074c3d840230ee09382d2984716f46114c398a2219aa37cc6f90c9130de0f78262986b22d44598c21811602246104c3384f230b6101883c98574104614cc250ee9309e0ea8338984b1ef48074c23811602242e588b3116a30862a585ba86330ae41918318983f11d42864c1b854a454260cc05d0e86434483a90d50016089260bc0e70199305602780a498270e7c34580729823071407780b2981f00d406d824b078e01ca606c035075e0e7c603c68b00e1301602180a4886717542194c0380aa085c014812707253006084817a97ff071c0a14bf981fa06fc0cb817a97ef085c15e82ce97eb0f640404bf383a214da5f8c55d0c352fb6294866a88a30b6c228908304452fae21381a301492fa683e822297cf0aec1664be5805e0f04206807117c744fc0494bdf839e050a5eec0191f852f6e293866a97b30c440dd817297ab07445ea471b89de) (ReplayFast.packedGroup 6 0x18469383b31a3d0c2618583090caa18e486288091e7a01947308ef09cdb172c2b8488f86ce1cd434b48638b8e3c6242cc51321d113ce1da83c11e650c2642c830908a60184818888f09e613d41ef83530616216426386550c4618e48628f3d1ef6218c730c5811e99218e43188991142146c239812f2005223e4478309061619548628f05076a3cf2447c06500c6214477f830b0caa18e4862888f1c8a39842c08e6c9dff04bc20e888a90b342d4184845300c23bfc85c90bb10b201948618f06a177216403090b91b0d42d642c830921723ac60308d87076a3dda72fc063076a397c0a98eb0a10711cc2464eff87c620c242cc06521a60c2c32b8cc7210642e431c87ff216a216485d84ab1dfd434e31e8307212d30361a08c0ca19f08e411d8d5ca19345e415850c780c611f426050c5818a030431d853686130c2c18450c384863e22860c73506c942ee03280631c8a38243f550b58fd642d43f9485980c601846c38d25095635f2184c3092172018c25e80651e923cf47288ef10956194c31c863d1142216410f8834a17303140608534a10703140608063210642ec0ab90b91ca142ee06280c11e9242e66638536a10703140608061198e14dc6b444b39ace055468d430989660c227c5c06300c2053468d4f878452420c09d481f9f5e207a259c0c5018214dc25990489c9b053c726430986160c227a2cf731e5f126433543099e5e018404d8309018a02e47a2846f1ee62f6a7bec1531d453dce06280b90b9a11ba797c309083a13e2782c0611ad134f603180611a4a3c1469e430986160c22782c14d1a2538261218e6c86133cbc06080c509e614dc7bd83091c163df47828f730bda0cf4030809b018202e403181df0cd606846b48e51029e38227bec0c1018a14dc03188631c0222827bdc06506163bc2786cf731e163bfc2be8f0c9ee73dcc7bd857f1ef93dce2c085831f153c160328f871ee616047824f2f818a030c060830b06121fcc32a863b0a6e0cc479783230fed357e11c8d5ea11b423480050b5843e2022857c4230cd542b633585290a560e32855c0650776090c77d50a9a12a201a801c4af20061232853c23f04763b22851c5d30422330c166509780ca018c15d82fea12b0194815c5530b2518163198605205542363b3877e800f1a6c3a083b5073a001c038508985221ad2344c689044907fe30a861903fd41de14f8224a0cf010c83b47af8092419a380c7370e951b5e05f80bd0bd51a9e1a483f68c9b40ec1174173862209c435381730006003c32646a78dae1b5438086a70f5e0014048464d851e1932843c1b901f204ea842c3510c354206029838f0726126c1f1507d837a04ea83bc0e500f91dde3d08776a0db1eec3c68562a0c711f482dc6430c3540fe2e2903ea09b011482550438a96158a81fc35b0b4a158a244c601091215a220ac51b0829403618f900ca04319a40d581a90096029a80cc5530ae1103e20787538ea61e4a806c5c9011e1cec3a884169ffb190c25d4fe5857e04841694fe38a26141a7e7c5d501420a1a7e0c36f070200aa0b7c01902dd3ea602780aa9f3b353477383af1dd116162ec85849f1f3b6c77585b31de93e0630e84e70a3e33ca7bfc5230226336a7b3c51b0c42376278cc2030ad53c5e31d865499b3170466c4ed58a92187c7d446b183661ac2705c6390ca938060978e509bbf186416748b7916e14fa6ecc2b90646323a218c52b086136f62eb86709b6b1d24686c7bb0c9d33f63318727228d33ee334828699ef18fc2604cf58c3a0c8c7ce4cf3984a1cb2678c54b0ac933be198833a99d71cb4673c7bd18b933961f5850699c7137c670c475091d337e66f815705b6380266fcd0d02ae382a66ec6372019336e23984cf091d33662a5825519ab0fac2dd47238f421c8a669c2551897312c2dc4c8f8636323a668c61705a5332e3158cca999f1c7c38b468d8d1a1f7a665c2e1201e1f1634887c4998f18ec32b4cc1831a06146da4cbf8ee21f7a631cc630e5932f665f848c8df3187437c4cb3831636f2658c2a303ea08c2652c3c7049215845104c99a0fe04ca64aca3914520d6c50e4c8f8b86095439f9103062507ee0fd81fd0c35321e8ab87810a7d32060f68230888311041a38583074931ce2c183a298e3092c7794c6f839205ea630c62d0ce130d60e180cc98673e943254c2d80c612f2613c47d2031308e2a58568984310142008d9c980f301c1ce4c1fa2ba14225fdc0ef01ce368a5e2c02f080a024a326c2710c991aa61e583c11cb1193604886a90c9904c6098845e916f1e143aa48b5807e2f12459c2a5019922b6154822e914703d407c8d8c9137016c86946d381ea062c0dc81730da604d244bc055005522462ac887d8c82186a432c4430afa0e7a425c3231f263e64339483d8a5602840d748219f2e19ba3d4c661082a1ea4405c321184d1ea633084c920411e960ea853e8f2f15242b2478988e61324247474d8f2e1e2a20ac4730829196e32f865b0a92438a36dc53f0a1f1e143f144158992454c24783958ec21f7a184c63d0ca9064e1848821191e064c1ca87a883271d340c9839599621b7428741939962105444d862103261d343aa4193882a226c32f81930db61b7c3c483950612208441e88b70a0a228c2648c6e8db732c4287c30918e620820c9c65f19620c244108087010a)) (q (ReplayFast.packedGroup 6 0x8840994095818a02e48ba406b812a01ac3f5409584360eec04a859500ca3bcc33e8f1e812b086c1dd83b50b2a00c41d380c5018602e4032806300ae008434b90ef09e63bcc7298f4701ea11bc1ff8419084a3d0c6ea8347012a19ec13582631e29086e6be821b09e635f42ca80630436392c0a780651dd200c41d380c5018202e400f8f3f079a090c79c846f07fe10946e980d100de1a5c87780930306062c0bd8e7e84370e9c2ca8d7d0436018437f84ad0996053c19984cb00ca1db47808f751e4a3d5c14880dd047e2ee23b6c065079a42ac77d8f231eaa0a4406d8bb88997018c26544ad818a030405c8f7303be3ebc237445d9e8a0f041e38f748437086c74e85951afa086c08780651d3208fc69c87ea8437086c22e84ac899739741e68e62895b35f42ca8159074e019403184571df6397479180f50cfa1a5483481eb09a23dc407a815900621a5434b906920f607ac08c84a9090e42ea22ec21b0b2a030400f8183030a11740bd8e8888bb16540c18d7d079a117400f80c102f511760c28e8a86ab18a4256876d18cd086e10d81b51afa165403180651c82056406c8031074e031405c846f07fe398c1e382431cae01bc21286971b5e43bc85a421b9afa16540ac80d900620e9c06280c10172007c2378f7307fe132c4068f3b0a4e14ac211817b08ba1f9440d87d7078e0d5410d86a5216a377210dc15901b200c40318057191201bc73190bd01ea0c0c10d867e8faf375c74187d72169203606280b9074e3dcc23784271e75132e06280b9074e11bc6be859500ca132c6e384251dee0f1c78044cb80c6019472080f5018a02e423783ff02b20364018818d216a20343528487217a132c0f58efd095242ee18484f6a16b063485a467b8112079c33d50b581a6024a6bec061018a030429a8d7ca153102404950358ae2400e30a84a49ef3149c23e84a49ac301846b04d639ae635dc1d48d849ac335846b14f6580ca3d8e31f85929ae70ecc6b94d1d9a3a0eb46934f619f6214ac2524f5184ee02527a2cf61079a3d9279ec5cb20313cee03086ff0cd5353e06280b91a9d3cde314900e9e67036c11f82910e62226c34a800300dd3cbe1db83c31ae1343e062802307fa0ccc03c43cf80c23aa47f38eb1076236121e2c3c51ec60f3c7b243c5878a343a78cc3af07760ee47b74ea987723aa2758c0611fce3622754c3b507763e12738c1e70d690a5e14b90de977306f45dc4e5f8d264092719cd7f075635da70fc2392111386685f86f299c314546704e038046005c1c885d1071935866b583ad1ac1208632488210f71344e6ba83ad1b11343e1e38f788797343c1e583cd1ef1343e7b883cf1ee91a0e32486830f71165603085951a1e42e46894db38e8243447ed90d5001204d2687cd0f1a060c242ca8457074e01847018d791b6635ea687c3091a1d35ce1d68d729c2b152c2df85648c47204480790350c9e188c40485a52151380e2ca8e029c1b154c2b94e03874e380c7b980c5017211bc681866b0a4e38326afc6150c1213026aacd5f1aa9383600f80171f5e04aa701c45700c2380c7f38d849c07018422b83a7061231a46b983ad1b0937d62a485629b730a745dc4d6d8c7e431a683cf730cd516562ca8457074e340c06280b91a0e35b41e783c71b723d8c6a78f709b73340c1848c691ec236ce7a285009adb0e9c1848d0f1eea3dcc68183091ef23cbc2804d0788ae0e9c6818309018a02e41d783bb0772341c7b78f6b08de3dcc5ed85009a9f11bc7b990ae9a0f0ee418483a70b2a31a41dd80c50172115c6838f848b2b115c1d380c5017216541d783bb1c3e3854683c46f1ee6108c78c459588ae0e9c68180c50172385c70c846f1ee60f1c8578e0c8b231654304859097a7149c64d4567836a362a279c4f3078e0ebc79f44f39e660eec79b4457874e0c240308f3d08ae358c1e584f31e76159c6348e028acf3cf403084571ac6018c725814f07963cec1d383090ace13fa406c18d17a5117622e8e71031636e222ec18d030a36ca22bc4571a0e0f2c1d38309018a030427f85371d61115e68383c107963cf422b845d074e0c2403184a9101a353c6b68e5f18d2395c0a98ea89adb340c06080b900ca018c011801703be065c0d08333196e19ac2e6838f1cae3bdc7a881e91d05353e4068d07079a3cf40318d4f029e398a6a7cf3d1a0e0f3470c4d3980c638cc0a78df4901b341c2b3c3c1079a0f2c79e8459074e0c2440887fb0c9e1eec3e087b90f1a1e6c7cb8567101a201a656c47d0a4e32b2406cf791eca0e0c28045678ace20244068d2d8bae347e312866e8acf189c2a485870ace08ec3f5480d80ca18fc2cb85470ac616fc4064d078612341c687c4e709d22042683cf3d00c235ec0328d4f00c6347c22b845d074e0c2406080b909fe12a48018d3903be0ccc6b681bd05b60a740f48d2d0332065c6838d0f010a03d48845003874e0c2479e80611af614040318d1f08b235fc1df8d7118d2343c0a688110ff616941c188069ef7175405084349e7b0ed41d983b1074e0c240308d890a0201841d983b1076a36241d48d77092e0e9c7828f199a0619aa782c023002e17342e5838e9a5314a46624d03818a03040308535013534066808d03031634a2680c18d030a34025e9c09317a6046277fc0611ac60ecc6b54c13802600146094e6180c6) (ReplayFast.packedGroup 6 0x3bec3c94f478a92189c8a64c7d8b863e021c3c5790ae60e1c63e4cbd8c820bfa3b2c6211979058609787650d9e05827a2c4670bdd3d0e2298f3b8bae17ca79cc34f21093c662df8f189e4b15442ec85b69b7b36f42f74f238f0e1db25b8cb710b8e171454a4b71956a17245b84f198b8617045484f1588e2123a782cfa304f126e628d851f0a3a26e2780c04d01492d964e6852516c93bfe07480a49dfb3e943274efb8ec6124a77bc4451ba53ac62648b9a9d5318fc2c64e9d87b601241f14e999faa1592726c0bd017e3932527c5ab0b3e293a4d9c16b13653a2e31790e89d13143c29e492789ce13ac4934e838a7e3fd432441258a4e0e14092489580462252449c023112539fe39283169ceb03240a14d618c523582733c025004e09a406583fc9cc7031c0648e4c974717645d1446988d20332730c48300553976315864a9cb717f43244e578ec61e4a0fec1fd03de15ca726c26900520ff2614c62509ba30a46eb4e4b8c2a182425d4e4986f24062720c7850a89387e3dd864a9c07154c7014c8d991a0652701c6390b19359626f8d649bbb134c2738b409baf11d47f143cb890a186a1e4c3cb079131e6242813f18f137562318dd3889a17ca6e3c4dd092536de7fa864e8ee31a4c80747218e420ae43b8437b86f610d23f0c7a10fc219c26d7c7490f7640926bec54b1af9360626d84dd16a935f63128fa69ae71eec324481980462062444c0231111328e30f8ca29adb136c26e84c91699359626d84c91245358e2698936994716fc2a58ca29ac3134c6794173852605ca6a8c5252019212e318884a823700fc08d421b8b32086a003c0dd000d353e07182b488a30a7422845af848216ba0bbc0db02ed1db62df876c8e8f114c3a34d3980723d4269bc3bb1ae50f1678c83c499c714546714c73888631ca5e7c0d7179d3486289850a9a0317345dd4be581ae2f92342c0df0d091eb601787ac8a83144c2a0489983ee2262632c1cb2125316e2958f7a98a305647c54c4f83820512611c5bf18451e2628d878897ff040c5ff4c458a2a31925f5c0e717d50c0e02d830284e70344139407f80fe3f4a621c087011631446278089188a24246218cbb18b6183c3038d009a3b05fc013817d01920ff40e480789a2718747d94bcb80962f2a687c5830d11341e22782a7019934062c18597032532ce264848c98cf07b41174c1389de127a602c59d0406171c3cb411b8916046a5dcd0dd00020034603489985ca08ca410c1ed0465207e0a98db89037036c344480d8c320bfa403c34107411f9607480a88d13304c34447d7889e074429a476d86be308a04ac095196639d23a3c3b508b91bae32085530b190f2e1e58fe687930f2c6c283c91b110f2e75483ca86bb0d7c1ae8a1a8d43078c14e82228cf70394602462392f6260c1af897c8b2b156c01545438c4a2082281c1f51ff5132e02083bf0ac20d9a17bc0fb05ce050a0a5c5910b1a0bdc31f814a88af17142b1421b8c4e1524836864a840f17147d3406b8b0641da011c0630046086c1d3806b075e0ed41dd820708ae399c03180610da2341a22bc06308ae108c72d445780c6399a103c3a707760ed403180c5017211bc733406b80460e9c06280b900c60184103846f00d5081e011806300c2086c1d384571a423dcc10384231a39081e03080630da219aa035ce611a41015e35286eb040d008e10d806b075e0ed41dd80231ed616540118057021e0e9c06280b9099611bc7bc8622895b149c252406b8b2a086c03580230a06053425644f383320292256c543074e01846b18453095a13cc1d68d368a07008c02b8595074e132c281862386121402281c10f018202e4030801f002e11f425285290a4e077c3f3817b014a3402265c30909fd0f4628a84750919008e22b83a700ae01ac10d859507a2132c782814f074e008c24b85430cd5008e2a18023002e0e441c68e030a06154c84a8f650ca213f22a1c0611a1e1ba2281c06500c213cc28185811aa212b469845039132044c40f44f380c236142568d3e89970c241e8845700ae131c31187c30f0a150a1e8c45706a6015c263859501ea043c1d3814d036a0c2427f85011022188c25484870f8204d43a386c520f6132c65688070b4a0f44018811a899716540a68057098e0c2431187c30f0a115c3fd851d0a790f3e3378f99201d0e6635d866a872f078c70f4221836a037c44d40c3875e3daa04ac18d030a36da02bc057044216540a783091021015e1d380c501720e5c23783ff043608841dc8595029e0eec1da806500ae193c3e187851e323c2429980951f06379421f83470186150a1cbc3cf043508862ca822102a20c2427388108443165407a821b00c208842658d3b036a13cc21d8399072e10fc6c188090ffe04d46c08d6d0d8a14cc3fe90ef1aea0d6401f87fb216a106c68444f3844201842ca84cb1a7601946a9821b074e031405c80571d6236241d68d750a6602546c08d09068e140c06144cb84360f3c030870b074e12b2110c0610436344c0308595029a34ec38583a7018202e4011801703be42b41d38f0480d7165403580610162086c1d380630442346c1d783b51c92353c72642218b2a01ac0a78d6100c201ac2ca814f074e02c46a78d6500d616540a78efe80d7018403590b91ad1030e01b808501ea06d485a80d30d4a1a8485e867f0e62))) (q (q (ReplayFast.packedGroup 6 0x122c48848998a56029c05e80bb067a447c19d419d9c32068c2e58e0d20ce06940ce82d305aa186430682bf057622642808bdf1ada14bc7468e229a7734ec69181591c6d34ee0a6814f1a751a067558ef91aea3c8470986811d093a367948d871d1a3ae43408f06a3970a14657833a9c33172c833866b0c1e02c43768577199201e419986f51c3206a48b086070c2231a438584c11ad938666648079211603247f880a104ce386212dc5b304b547262e582110faa17da064c029004a060484580c9238f0ff403c51c585fe0bec0e68144a273416c8da91389e3b359c78e823f1ddd1d5e08b907b0ead3d7605d8f5ca32b18bc8ca51c3855208c28e0c2ad0bd5463636b85f49b6b18746da505b8576416a180c30105f135ee1d68d7a9ef346347bc8b86a37f3bdc1fc51bd9596137456b51af8bee46bc2f850a79f6a46b485351bb8c82468c30d51b98b96084470650a7823a0b3a51dc4dd147509ee2e4827a9ab7356c6a290a71d7d46de17f81070c3546d632183caa36715cc30b85550aae0b4c8d8c11d005546b615e82bf005545061ba9140a3470b048d647d5809e1f5225bc4b70962186a8ccd1991bb9356e8d18d5aa35f112423751ad858600aa8d5c44708dd46a62f585f49063008c41851a7855608c2490c4dd09d624827cdc6251f350f3e31283ce9e6701747995141824e469286bc38d0aaa15ca6eed0d7228237728d2cfe505a60af401551a3848a08e46a651a1824e0b520fec1fd04d135ae6b58f1f047e3bca0bcc179034d467e32184850586186a8cec5291f2200ac08f84a09acb08441454431814210c249bcd65126d356e76f90a71ab52ee602f8bb881ff03fc080861aa32318948c8519ba3363b7c1218d5a886714ac21944db820a130222cc45909b53a2e28b8e8aa33709041258d4c89b70d6426d8f6896ff2dfc26684e5128d46668cc84e109ca23aa8ccca8109da23ba49ec4dd169213b449e4a999532133427288f095332a6426c88ee96ff2dfc26c893ca32f2a8c55484cf11f12f7e2608bdf09753a761f18e9d1f85211e01188468b77093c2dd51958c5a2e7a2ddc3e70b7516de2a585b69b7b18943ee8dbc9fff11dc7ff4e579cae0f427f7cfef1da54486890873ea32718bc8ac866ea32318bc3188af0a31f0d6c2d48862a31b11d423b8b809f4314a425047778eee3e828c5c4d309d6250a8c4c4d316f5358630e8d609ceb449c73a51878b6e1ddc28551858c7e186c2cac5590b290fb62e6837707d94036806802aa30718ac7a8518186e212928bfc47d19361294277917d80aa0e3c8bdc029042d45668ac84aea2ef180c284514fa29e41027a8c54b0b7e3d428bac0e107d145ce3af8f728ee318943b84efd9dfa159251bc51b146d339e8a98ce70fbd33c62df8cf09857134c615494189a613ac4a0517189de326a31bc4770c6d45ae02a872e9ea3169c7a851658b9a10d28b1c4830ab23f4a8aec4831121456e2e385bf15793e968ae901c9e47187c7914f398b8e16fc5504cf18c923e9467846378c6e04bc79c515588ee3ce679c85089caf395c6114c1f8c5e11dc60f8672a2a30534257514f82ca06a236dc6db0ce5453628984d5190e3e322b4c3530ad13e2e28d8f8a8fc31f848a5c54b0b71424e28d851317053ce684984ae88d3113479c83fc88c3118423451458eee16da791cf230e592dc678c8b70a15711dc855904096830d4c736464d8556193249bc937168213544904f9b9f36403a8a1c7630f8631728a0c4e9169530ae3148c2aa27b0324237513989063ed289bc44f0a614236846853ca267424c7c65131829a14fa7b9c7810fba3dca893c44b07f14496241861aa24711141fc5121a00e142249bc4d109d224da88ec123042a0b4a88ac6550cb218ec27c51138eea1d841e84f738c5e3dca888d0e1009e06b2886c4772001442e1c08574a20f07b42c94cf98e9233e2882c44b07ed43ee2a98ea8a1eb0aac11746778cee1ccc1b350f38aa615d2878c6410b2543b62e58e0ca1d7172c2bc4b5d8a362d727fbcff7201d438e87185c90b822a82871cb630b862a2a870c1a9035a039c0534b5d8a3a144c5ae487d8aa621f286fc3eb1851437623a8508947728ec2cf85a11439435e26f8ddc94772d1c2d58a3a9bbb24b426d893e8ff3008c3fc4d6d9ada377486b4dc78a36371a86cc513170d435e5c084d1169533ce30e8cf2a1a7070c0d44cc58a52172c2b886151989431e47c84d5155143164a884d5172d248e27584d309ce248a7aec0bf0a613a9e7ae853b1d4d39d61fc8e750989430e86185c10b862a5a861cabd0b922de285fc1dd067539262e88e48a177134c2a150b982ca143285ac3510ae12e1628d8513170942b628f851d138142ae3ba876b200142561a483faa1271dac3ba50858a3a144c5b645f99f2e17e283bc5d70be127664ec85c7130d41b6289851d16dd4036320855b0c353fee289851f13ad3fd622c853c9fcf30248074fe386a612927eac5a713f533ae30e8cea9fa718fc30d4fb38b7e170c4c14fa38a3e14744e14f998a3a147c4de4f8b8a262a6a7c1c5cf0be52716289851f13893e067fb864e986716fc6199042904f3c944138f709ef7171c3a44f7988e62e5a3bec77d0e853dce3378f430a793dc62ec862d0cdd3dae23a87649eaf0d7c65c4f5184063e9a77dc0e701451e763ce87428f27) (ReplayFast.packedGroup 6 0x3c7e06880729da30a9c1344ec99d923b4478f82391de53b267648247047a3b7a764cec904823afa6fcc527094d37ce1ad84568a73073c29c47b59b4a37cc0c38df880af36746c98d9f0886078c1a083ab0f6900e601c827700ae34e291ac2cb067948a601992289c87092c03b4dfb847e390a259c4b302be054c7274d199a32057c0a98e469a3348d468c4d179a2e057c6fd523582aa357268bcd4702aa345a919c23504620bbc81d5231805e0242917c0f902691a9e22586a6a45b06d40a98c90a4570a3c1594e2b836e38aa914c24500dd489e1a3843f073d48960178070a447023c47c521d80324872910c2b90629487e0e78148a43b009c1c7521b81120a3c136905e8d571ce43554bf581da2fd27ddc5d30ae13d7e0e78fba9d4f3a9c7af521983ea0a8c117521798ce011c90ac0bd1f85484e0a481470176006403e5211816e483e15d830500a20b3a906cc19073e1df600680130d6917963be85e4a41710f429e520980b6017417151438b9e0a12853c0fb028d40be15582349e7707340a44ce78872117a548c51f116d2a362698ce6909321244f38a8d1e7640bc54b85a70b562a4453f90ed1e7a08541a9836f06fa46b48538a8b12f6148c167810f11da13948a18492a05f3cec7058a8c9e772a344f3902f14be0c2c54b85a70b562a4453f8f3d06fa0d4c54588ed09ca344c3dd875f07a22a3a546c9e7205e297c54985a10b46167454b8a7f15220c2c2828a8d0b96195432c8609098e13d47368a8b11da0f4c239812f1e76464a817d02f20622a5a817c9e70b42169c5498a9121da19044f39209151a40bc54b85a70b562a4453f8f3d06a60df4545851b23ad48264f382bb109240c48fb8305152e01442d38a910aa644e4903c0b1240b44ec7e152038ab2164a900c127205132fe65f8672897f186430684be91df13ac26e88eea3ff2a8c26f88f8a32f2a648cb44358a4e10d28fecf91093d47ee1528330a3f3121426051f7860a40a28fac31d0e9147ce30e831d0a4a36ba8edc30517cd15962a587910f42476c2b24fd19fa212ea8f8c0551c311c963928508a3af13348eb8c5c9e7f160c2bf8f3e90370a4440d468d8c621a3480e51ef81c6117a336c0590cd9132e20084caa3db0a8c06651eb887e0d1c1ce4e3d81d2111420d80a5003a0fda6fdc1531c7937b606d80728e6f1cdc1b34d3d80c634f48f58dfb02a637b28f5c14f02b238e28f4c62f0d1a454a8f3d07504513df628e874888f303d423c84ae9ca339447be8d68a3cb0c843b851e382d641028f0c2b905bd324606c81d9192201c28efc37d1cd93f9e28d84dd1fcd34fe0a7814d1a7d477603280630c2e182417f416381ba03840b151dba16e08041278284a3b3173c2f851d78f7647563af9082a12f190484b51d3860a0be28e8c5cb239f0df480c46a183f609a2102c1e3040a1a826a7c2951a9d452e0a691ce8867028421945b78b7e16da85bc5bf22950fb629383ec938b146c4e250438b7e410a650c5d1194134e606a8d388417174c1054c4f81f6313a6d9c05b216d337e0a78cde885f016c6d9442d885e19a421647b58b061ed403551cf836a21a2603c3c1006a01c2003c153000e0ed47ed81eb0022000c6034f7b8c3e3dea287c53d0a1e19ca8e6c0531fe204aa8e4c04500f946fe029838ca26b03bc89a51af840215aa703ce071ace053c72746938d26193a04bc097051535ee1e28d751af636227bbcf891eee0eec6c35199a34646d28cac60b0c1a0432072c0e5014d45062aa83750ae105ce06a8172a1af435c2bc4f6b8a2a3daa89ec625232944962c5861aa23f0e248a04d618a3a3582105c557041615ca889c9090b1e17a413450cd837e060282cc64322493ec676c8d8904763c22788c215214d3bde8898dd69d8b0aec4484c0b8dea302c3634e8d86ea11fc2524dcf8b92170c5874dcb8a26147458443cb8c7e0f2a6e0cdc11e22373c13a8eca9b83370413682771b9537066e082711d89398e12a83129c6f172c6294deb8092412a65dc0bb2279314e8d786d70be11c5602a85708e1f172c2b9419d833a172c6f585290cd61c54135828b213a0a1c109820b00f224241348cbb1cce412c7318ef7219a0a3438781810dea1afc37f85350886310c82c85b521651c562e585290cd6184438a81dd01021b1c37a8c0b00f2314c8df4c0ba0de302c13886f2979f00ec5e747158cd6183c71b87150aed37ae0ce85cb1bd63a3433582110e2a14040b6870b0dea1b1c8cc82710de63c1e0f782668e2b06ac0d791290e293a3674681dd0a56172c8d74e8d8a5637ac0ce85cb067a0cec1658305034e072419880bd01960ab47464eb98a6a3ff2746c46f0be53a162eb83ce9bd706742e5828b1bd619ac30785771c6e077428080810e161b1c376919904ee1bd271bcd03035606bc06480fd2252014c03c8e19869200aa6f5cd3b0b96383436b852b235d34ee2e585f0927b34ec6fc8d1102a637aa434c0f502690676434819c91330ab419848698b9614a4093866b0c22184c252911d05a60e0c1088ccd0bed067683385cb033a0134108889903ba067c0d18501014e19ac3858fb10c0e184c4348d6d059e130419985db00f2009c77b83fc91330834108804d0b96226433586e904ce1bcc280870b1bba466449e82551c3202c2711c4dd122138662e5866b0596472436486fd02b6)) (q (ReplayFast.packedGroup 6 0x365c1238bc11b211b2e6d48cff0496365a1dbc0c7046236a405d83b7100e369c0e781d1038a362c3658d8e900f36a47e187af008e43cc93088de876f367c06382311b5236941db822f05ae15ec05d92bb1b4e073c0e28d8b1b1e1b2c25581391f861b340248745100e367295dc1d11b4d4ae66c88249849236a295bd29902a64ad66c581cf1b4d4a862218d9ea5331ad46c7529185ae07de06381f7045d1efe6d486cb99fe03646cd81b1018e365c149824b04c20b5c3df86ca84c333fc6cd829301b2319c6c890c904d609b41308d94a51b48640448d949f8b0b5c117479d9f8633fa226c4a90042369c2278bd503a23f2495280f086d30a3c6cb425da4323652116c3691b3e00b46d48061089a36949488da31f7236741a08d9902da3f14930801b003209746c584ab251a08b48d3879d1b5508b611690f3182212f4521528d9f8a006c6d48369089a36949488da31f7205b4930802d243208cc87984ca86d336a40b692991b2100b66c98d971b3e36a4120844d1b4a4a446d18fb91b3a0d041db8581052203ac7e1816d005a364493081e306d111366d48bf502da368c6c88d9f089a4a449464f878196031c95a4229837a016c16d8f8721aa442487f800f04513e1e004800b1f0d30be254857b074e367c02f8c2ea53706d40db8d8b05ea366a618c0891b3e017c6d480cf186233fc07680eb1b46363c6cb843b051e09b4123905f1b4e4a8494d4c319b3e36a4067803307760924039869d2162365c1478c30a56b14dc6d352b382a6050c6c54711a1220ba43888d9f0af64ac61d192af877636a2956cd9918ee3642955c18302f54aa60db82930e614a9e044829921a94a962248536912f1f4444b52a381c60ea43ac8ce6a54306c40da81b31b16363425a810302894a7e8b38da4a53b073c0a2529b8a76369294ac5811b51315e0758bfb19fe4a3c1228033252d07de0f681f705a5132e6ca8d911b2e0a0c136824713dd11361a0928f08764a542b08d9701c616b42c08d9305564a6c2268da119ce315c265529b81d6018435a80cca533091c6cb529781ba01ca2d6c5ad073d4a566d5929387d2365a948c0eb08a6131c94883db01014a460248fc4a51f0ed41d883a919fe4a366d2871d1b3921961768d988f3b15f46ce9261075a21942d6c79d0b590ba61748d989ce30224738468781da1a1c1d381d28d0f1a1c06f816d1b1d1a1e14f928b25121a1a945c2411b514a262c1844321a243fc1cf801300d5353e071829f047e0ed468746b5838a369a2d7c57f04821ad4044800b1b2a16bc152826b04c91ad6148805d0d6a417c0f081e704d63fb46ca4bff97fe3662389cda907d30a54071843b00be0ecc3898d4f049609041238cff1b32364c6c8816d18ee363c6cd81b72516219419f800d068e4a241f4528b8e26353c1238d91049633fc6cc816d1b1e09046c98c771b3606dc0718295056609ac21d805f21a2435404485031b291c4e1d9843b0e1a1c4c868875b10ca47bc19f834725130ffc6d091051b4d4a1e0e68149096a36941db8da897ff2ffc6c785db020636340dd83331b352ffe0d98bff1b194a162c1834108860e92810c5cd204137766ee892189ce2482941c2cd20524a06028812aa3ff11f42624ea18496091476c4e2f9f36233269acea11a6a055c717510f81b2443a708c8ef23fd10ae295842a98433084708527fa4fe386c2048da2a4ff10342008da0a4fb137c5c741f9805207e43878392a4f70d044324139836a12ac09c527980aa0e4a673c40119cd49de26e8a1ca4eb0724086519b973e169c5224ebd838206fc0864c419882117a6b5c89b085e00441ce4d459ad6090c11e8d449ad73afc1248d4c9a97466c6b54d49839605f26a1c5c90e9135066a48d4b1d7a35046a48d4b1d7a350a8e4c0ed2391352e6a48247049208f46a54d4184823502939c30b0cb149c62e28a7e872b0e541e8526f876a0ea46bb526d8a4614945b0526b88fa3f4a3dac473099a123a04ac0950f6949a62758ceaa28b0fac2e091450a0d3d162e68f44a4cf0c2c70552658baa3eba931c60d0c2e163222ec3bb08b93af6121824b04923af2930cd910ac236721c3c5d1070d497e30682cc8ad311c43008569247149762e88570a007149c1c190031941496e2e085250e912f4618f851f0e9119f606d823f17a219f209bc0f5026d1a2e34591eaa4b317644ae5079a0f2158a92bc68b00e949568488732a4a7109460a4d81837a21a2603c0dd180d2c0e1918b02968b36045a2493b89d624ea928c46d0bed44d62f49134a49f17a42f851878b820fac28b9186a49b40bc2f84e539de6394c16d8f3089b7136c5ef524b8552413c11781f7059949261018e14a36f0bec17f81cd236e418c0a24cb9997235ca5e3c01b178d491e02580aaa48b0af416652438ba615ca8f0c3c11e4146662938383093d3b8e8cc802a9d870c8c31585a11aaa1f148124d55843e47826a4cec31aaa3522761cec3047e08ec7664ec39d86091477150c9a45209148644ff98c523fe28acc62f22b219ca8fec4730c5e454c26491588e0314a48fe436786860fc4380836681cb010c0724ccd809a3332920d1c7069201e291fc32305720c4a91ec47719c948ee2e88578a47314a42524c1388fa304a91bc2a722693cb679685811dc939f604480871cf9343e2218d0e911f00d41a18409111e) (q (ReplayFast.packedGroup 6 0x32623becd9f252636a2344c44f1f9114e62258fc887e7369c0f4807d1b16007c0168da31822111c6c780cd036a03b467f815318fe367c03e8d8b053203cc44d8bb901160ebc1cbcda10a6636720f4c01f005a033c0f480cd088e368a195c025011244920dfcda5037e412a130cc190efa0e92083cf5d019901ae0358dab005a44b46d3406b820e364c03e8d8b0372021c6cf82990b06110c0358d970e560e5c1958cff05b61a246cd406b84c2367c22181071b26160c03e8d8b0372021c02d829922be0fbc83a87450656365c945839700d633fc0098005074a04bc832432b9b3e110c03e8d8b03720a6404381071b26160c6f64261803e00b494c4107820e08de3958d96820f05941308237004a0fcc15182a91b2a366c083832a87e7098445142379b3e01f400f8025005a10dc2218dab1b4e0aac11b80cd058604342428f5c84c3009413082a905d208ba130c2611b510cae03e8d8b010e06e414c805b22be0fcc195426182ca367c03e8d8b003e00b43ce82ab255e14e421b843b019a368c5fd8c3101da363c34a8d9719fe41a43db815305ae098229cc07d02ca1e7415592af1b1606e4043805b053200b412b8fdb0a72421c6d384a9226d1e768ca92630b1a18540864689854a365c6ca872b047e39c2081c1031b3916be11f8451000a088a29cc0251f891136884810785ae08ca082ccff0207303c6d4407d9b3e01f40828dab0556364c08182a71b2a079c14c8019017a365c08392950449041e11f879c820701f40828dab0556364c02e81031b1a365c395844d0196021c14c802721fe4af486a41059b2e367c29c8d930e5616bc67f86891b32040c6c68105020e0a6401282ed17fe08ca344c24b1b5116be03e80bd17b914e694585391b4d0e5e3958583072e364438986871b4514e6950805d0e5611340818d8d010e0a648af90b10a72366c2d78cff045a1a146c745af889a01740818d8d010e0a6486a802d1b3e160c94487b107720b5c5e18da48a731cac2d78da8889b01f406580bd0206363414c801f015a06cc0dd8da71b1e366c5ea822d055236ac67f8d971b2608fc6cf8d0f0772369425a853880fb367c3448dab0f4e007c016807d019a033c6398d9b089a364c0818d8d010e0a642c1844320d6363c0d98bc8a0d7033c1168bfb251e343c67f468980fa31cc6cd8027238215ec6cf92bb0f4e007c016807d019a033c6398d9b089a364c0818d8d053210fc6d3906b0366363c1168bfb251e1a2467f506b810e1ec490682d7250d2f265e487b08f4f113462f8d9280fb11346c98c5f1b3e4a446d1844d1b2641ac6ca880703ce006403585830dee1d1403e8da7068e112c6d0407d886e02fc1cf87a719fe0e9c03e4c7398e61f3463992af020636342268d93004a4ad42bd8d9f1b524adc89281bb0532009c73892bd887e4aee1fe8da0a56f09046cb52b58bd631ca957c01f005a033c0f480cd0892368a639c01f005a31cc94cc0cf03d203346d19291888e369a892c2691b2931ce6d581031b1a06ec2268d9300ba021c14c92a121aa434489284a91b3e4a146398d9d074e37ac9578cfea24b369c9508d9f243e11346c9858302063634043829903760b5c6f6c7b118bf4a2c6cb444d90ca11325ffcbe1177e36ac221857b010e36a41dd8bff18bd30c66d18bfb01da363c6cb8cff02a60eec72148a3804a08c2226c025045d0a66451828d004a08bc45182991b560a84226413b986204ea14cc7cd053130c67ee91ea8533228c146801f004a00b406682691b2a0a646cd8c31255932661188bbf8b124492451cd93103f0a446cb48079b561f362278da68d970ccc6c746b5805a05122d6c4430b060e7a228c23f1bd910be06c815f00e1096e14d825a876f10bc1ce429d81da0202113c3cd1b5107de1218da883d3037407086ca805b00b46cf40af87522f5a016d2b5015e368c21d81f71b2601740d8802d1b4a1ad46c780e11b4e07440e58d9b1b1a228c14e82db010e43546d990d102a633fc1db81bf874e0f5c6d48bbf1b3900b60578da3087607dc6c984ab044e363c01681bf038633fc6c68d9b01ba07a2113c0af0a76368a057cd971b5202bc67f822d1b1e07dc6c981b104820a4406f8451074e0f641ea8da51b3e36742c08341241a089c37b8da70e8a073c1d084ab1b1511460578cff076f02ec04040af9b5207dc6c98243015e03646c781c1037e070c6c58d8d1b360b6c95b83b708a23f6c002869b0b5902be05781f71b26090c0d88d9f0b020eec906829d2576366a057c1f71b26090c0578da703ee364c0d881cf03a207146c587cd1b35089e05a81f71b2616041138da7039e07446c582db1b351f3640f8d8e8f7f19a42fb472b81be036c365cd8f045a33fa2d6c0750776367a1dbc1c1037e362c3958d8c83ef0edc43281f6889b0ba46cd43b79b161b2c05d80c7089a08c41db857b1b3e16b495e8cfe8b5b36a46c5822d1f8602046c7804700920e9c0aa8d9d24c236945fa83411b4610ec2d6444d8176006c7e192991b1633fc36580d902a61f346d583b703da3644019806f0d2a41a43df81b10392113445181348f9b33fc0a980d903624a8494887cd0002000c6d982951b2d1f360a986cb252203640d887cd00de002464c47cda56e016436581b101b24a443e690651b1a0a840e48d9a8d97201c36552bd82a64a62403c0bb1b52) (ReplayFast.packedGroup 6 0x4cc6338d9282670b6c1114105816602f402b8cff047e08bc6c941038166033c02b8cff003e00b411b806f17f6052a078c009020e362c6cd805719fe09140788d9305b620aa078d28d0013041c6c58d9b037a02cc06780b900ae33fc00f82d703d2364c0818089011600246ca8da103ea04146ce91f11b2203c45fd8d8f1b2e054c09940f1803e02246ca81f50116368405980b923e23644004800105ae041c6c5805708a6365c07881e70d2a41a483e84a90a72369a0f3c05719fe0914039c0b3019e089c0394133826641fc91441059b2e040c0448d950166033c02b8cff020a1a748588da90496079c158410580ae0412081c2d7020e362c0de80b3019e015c67f80590e62435434a86e1217a08a40fb81031b2d08a60838d8b037a02cc02b8cff003e00b45fd8d8f0f6e3634955910e83ef041c6c581bd00ae33fc05980cf0172007c5f08d971b320b9417781eb1b2200cc12282270cd907ae0f6889683d3041c6c58d9b037a02cc067805719fe07a40fb8db883d30b5c0838d8b1b3606f405980cf00ae33fc0a98d8f17f6365c11f8d9f076a07ac000800b17d21142083cd9f1b2e08f46c9829100ae33fc11f81e90952041c34a9091214a08a494a822500260e82114c1e900ae33fc1dc8da5096a369a083c01f005a050c02b8cff1b2e08f46c9823f03d202cc06780b9003e2f843218da7097212d46d283b9020e01cc6c88035045207c444b8d9c847b007c0168865028502ce0598d9e846f00d41e09296845b06d46c74229803e00b40a182e71b3108866af8f648167365c0598d9300ae33fc11f8da90b020eec40d806b80d6369a0f5c0590e62435433686ef0d2a43fc0028077025e088a059c0b3019600b429a8da6816707ac6d18065005a02cc6d341eb80ca365c0168da9019a367c1f4880683cf09ac281414ba566363a084d03b0461015e6cb814b00ae36ac030802d02120aac110414b829615ec6cf80571b5636a4030801f17c202f40768d971b4610ec1d981eb1b26162c0f382471b2236640238c6703da0b940158bbf112e0cfc1a78d9d073e368486892a283cf03b46d1822903ce362a114c14b00ae36ac0768da31b2e033c2bd8d9f1b5208b46c78da704520a4c3eb8d9a845306d41d9843b00be445c8488731001a0e7a0f5cd9f1b5203b46d183b30876365c067814b0af608b46c792b7052208a20a5cd9f1b5208b46c781eb1b2616040a580cf01da4adc6cb8da3052210ec1d9822983ce159c906414b83d6365c084cd9300ae36ac030802d0296033422481091b45052e6d482411b3e160402b8dab045a363c15382ad1b2a366c0a5829684431f34066404980923f0a0f5c0571b5608b46c782ab205e32c48d38c812536365400d8d911f8602246cf805f1b52033c0768d971b460a3c13682470876417a0a5d0ff0e1a1a1202bcda900ae15f46cf40579b521df46d18fb917ea36940a58d9303d6364411e805683d71df46d18d9f0296364c3438d968297052c0c98d9f088636a43be8da31f7236741d68341073e1d1402f822d1b1e32c46ca829b03d64a6c11b83ee83d732c46ca8da91042365c1418d91048e09b44f8414b9b3e110c6d4877d1b463ee46ce83ad06820e7c868805f0bae08b46c78061003e00b42c881eb008e07b401585590b1a052c3208d8b2432413c0da8d971b2a366c39592a683d7175c2c881eb0efa368c7dc80ed00c200b4879822108ca47b2110cda90efa368c7dc9261099507ae3be829d1b4507a600f86b483cf08b46c7801f0a764a7c6d341bf88760ea45de41099b3e1c4c40341078066033c124807280fb0f4c237406b886e00b429a401f9b3e01ac6c6801f087e369c6328da0803f01f46c5829901e6007c0168da7020e079c0f58dab0656113c06681091b462fec0768d8f1b2e33fc0a98220821304240df8d8e8213367c0848d93251e365c0f4822d19fe4a5440d41e98212364c0df8d8f045a07dc67f41bf83ce0cac6d381e9020e04246c98d9f00fa362c02d829901e600640da80071136435467f815521a206fa0f5cd971b3e04246c985831b4e079c0f4810700fa362c14c801f251609840da8d8f045a304467f8d4f1b45079e08381091b26367c03e8d8b053208dc0f38dab0b0608a46cd82a51b2e36549458713052e368c37b874508824a141cb41e7820e04246c9807d1b160a6407982ad054e366c6ca81bd05b631d2083cda7005a12a4083901503d1041e6cf807d1b1612a40848d931b4e007c08381b51b1e08b43448cff1b56079c6088da31a9e365a0f3c0cb1f91041e0848d931b3e07ac6cd8107054a0ab46cb8d951b5602240f3858325164222083c4a9020e04246c981eb1b36367c94a8c5f0212364c03e8d8b00b60a640128e711b2a3fb4135905f1b2d07ae6cf807d1b1612a40848d9305b63e1c1959295053204246f68d92820f369c00f802d0116368422581068213369c0168109019631fc0f58d8f045a33fc1f9857b00fa362c02d81091b2e1cac14c82a31b2a02241548d9b037a435486892b11b3d07ae08483f31b4e0a8c6ca80890532365c395807d1b16016c1548d9b037a435485e80cb01e600640168c7f03d63e1c67f8c2f20950fce6d381090546365404482991b2e1cac03e8d8b0552366c0de80cb01e600940168c7f089904261f981090efa36aa084c06b1b1a042c084802517c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4342ca4cd18a3e2672630cf9718c1332e6fe8d3f1c75330e7e183e099730f4c6af4cb18a8a40446e346a18c1a184c30c86a083f7185c30686130c3207ec8894ca98646454a64dc32320391d4e2e28752800b03bc00245858c5a1612113c4eb044d32660e892a48273055409c466f8c5e19ba1d9c3b324dd325628b923c990f06d48874c7581b6390a639c43d23dd05ce0dd817298e308fc63840af887602ba130c63f04c109f613e901e98c7149c8c04c0ba13a302a62fc0d12449315e0178f1e986f18fc9014c3589de32a2218c19f086130c61ec91c8985f03a49294c198b9e472a607c5cf05151f862df87e0981317147914bff80ce337a5fdc62f1ffd25064a090c497d3145486e4a4f8b4a293a5f0c5cd1ba92f260738c1489e7039c2794bc380a2408a5dec1b9245d2ede138923097470a9c61b4b41875a49ea406c60b101926c623285e70be924ee5db856a925f14741af84dd19711a1e2758db7206d141e27386870f021e0c3c687bd1cb640fa203c7551ed61de42038506914714f4283865388a60f9c215447188e218545a0848c89e318ec27886529137173c5f647198e320b7a432c6351aa920ae2e59250903f0c8c874481b825e1eda403cc091e6d1f660f78ed08f9b14a460947b58c72380c8158e0d0556319a359d041031230fa23cc4730c52137428d900f1fce1eec3dc87c30ebe1d9c3c287b5210612bc23c853d007e06d40a6811701c21af435947b786460ae48f442d985b2095a3d8c37f09451e9e15c8cdc8f3b1884631477d8a3205ac89047538a423d5a395c63f08fa12ea391c61d1b5d001622480048e270c7c396471187063cf22c2c5510b091c360db86928e0717245e846f7898203ec5ef42e3843e04bc171410985fa0bfc15481088caf3a5c71f81531a990d3618582cd0c1a195a17bc5490531050e23e8c9b093e014c1c78027069a0d2425d84c1039e41cc0a182f700f2418a377c2bb22711b2e1918a7c8d6b10ec22f46ab80760d9435580928d3313ac62e468989a63cda0d5c1ab225206ba343c51d1fe91a1616582fe800f10ec00342c3896a487a160c61705860b047e08e6c8cdb0de491d45b9a0661f7438f915722ee0c522d7c31f063a29f229cc6210e050d761ae85391459159e00d8025025514e664a835d06b22882284c123023a16521aec35d192902a607380a887fb0ff421644078802101c3e4450380a201340d6410182023982189c5b90e460c4a265c2bb1d8a403225cc5c106b6166c20b87532085115e6268fba88a308448d2444d9b7e1024756444180963bfa218c0e7081f012c05243f38b8216941ad854b081e37ca0a5c6690296330c16943efa35a471c30d43e98b92171455543a196de1724558439b8a26321c284423b87360e84699823b1d290e8612282391a610e6e7498d2f047e3a421cbc5cf20410e160128019042d0da6023904a869f0c74679432b989a15d2174c35107f50b9e29387b285632e8c5d242a58b9e17da151d1ad05a50a76668857485330d7c22b4297870a12b2147c55322150a0e90791da84db083c09182d284c315642c6425d85ca08ac63b9241236a225a124c523136108f6275823c848f137449d4003800637446e1826d1b9908f626a84df170108de113893f09922522116c1cb219508a670382291bce057468d422982ae0544685422789ba358a112c92f09ba24d2111c60b0c320bf20fbc0c7046107d603281ea83d312cc69a41e788fa46620a5c375071212748d24133857e047465a4119863e172404785251e09041e1bb8df8820b0df425186151cd9040e2e9857681e31af408c40b586460ae4059c12f09b2332a039c25505720c8c18d831280d718343058127247201a61698353235d015e27f84a080673ee42fb402d841e04a4169401f8a364362005c5d50861002630b860905f500161568c348007000c78982751d99000e13b82711d8d000600182d7000a364c000836904b9000e0838d8b00ae33fc0018d8f02a602cc067801f005a365c6cf8da90776390c0c086950fb23632002c81f0001000e0008d970526366c1478d95052a36ac1488d93016a015c67f80030d2a1c4425486891b4d000e0598d971b3e00041498d9b0522364c62b92ac800301ac00480011b26000c174805719fe413c95c40038012041c6c5805719fe00140838d8b000608b40598003020e362c0dc8d8d0012007c0ee8c6e800700046c9800b020e362c05980cf00ae33fc02c9065000600cc6d98d9105ae040a005c01f005a021c0c08d8c8003002402b8cff020e362c00080059b32054c365400198be02cc0678d970d32317c05980cf00ae33fc037800b00020012005c0b3020e362c0da8d8f17f6033c02b8cff00ee4a3c6cf40059b2e317c0838d8b0166033c02b8cff00b21cc486a90651e661a5487f800500ee08941cd8d9e8013365c004805719fe002c122823f020a36440f68d92801702cc067805719fe01640838d8b1b3606f400590d521fe42f439886e10d2a03c46c982db1b7216bc114806900e503c6004805719fe03c40198d91020707b405980bd045d03c600481071b16366c0de805719fe016405980cf00161cc434a80bd003e00b483292b31b1e2fec63381e71b21002e0048d9b020e362c05980bd0172007c044808b0002002c6ca8da101e236440f791f11b3a04140818695214a) (ReplayFast.packedGroup 6 0x30b427784150c99088620a80210a22088412284eb0d321eec3e1875f0f0a14fc0ea84eb018a030429a8d3d0b46126411d45a3821e168c6878855109621d22d1c85d109621da122c0c501821ffc29a8c2d098e168a110c0211012189401085110f4a203419c83210ee2091426385a10441203606080b903aa077c7f385290ff91e9627586990ee21f0c19087850f4a0ce2404c511018a030403180610a6e1ffc27586990f861e143d28e50882b340c0328063060a203417c91dd212e416c190841511521ffc2758808882b0304062830523ba340c0318065101a416c29b82f9064247dc0878021017201844418811082a14a40ef8e509107018c182806505f20c8454648099142168482285d91149105644e84151151129e25382d28fef049c61d861924711fce0938c3b0c321282010c06500c2350400b8d03196d005e68180170042108410b474f86a60f743a3c4531fed1b8e681806500c60c14406905a8d9b043c8fb445b88b6423a326c89d10da18c469e810f115e338c3ae8f970ce616de19188828b471fcc42587f6848b397c408423b80ca018c030893d059608ec68c82451a2d166e69182db1add130e03180610986348a110c2211011162e0d0833c8b1316746fa44cf899e420a261c06500c637ec72344a78c321292110c063044111a60938222848b019403082450472354a221c0a10baa0a2a056c0ad00e10ede2e2892e876701841f143a3824e377c91c4303848a354a179c31b063a262212ec25d05e62ebc2d48b5885e7168c2ce8b5484bb289c529859b14ad030e12e8d8501863dd2178c6170c1a184c30c85930c9a498a177c05517ed0b9618d831d12f10aae065833084bb1d1c1d98d7e847b296c18f898a846f17441c185272069088e29484a683d7182430584f5190506f62ab81ed0ae5061e821874f0b6d033e0678368801b35ac00683b68273190c2608d5f0c22186409c41738c3e18845c541519f22129209cd0591dc5042e11e8236819f033c90b82f31b1e011c7e180bd190207b403082cf01f63654015912b22b9033e90b9031242e05cc17280471f8602f464080ed03da01848958187019e011c7e180ed00c2485c05e8c8102e60b9409c81ed22560f6c0a8810b03d504e690b817305ca011c7e180bd190203b406781ed00c204e48958bbf07b63e440de81eb8056457427d41bd819e011c7e180ed017a320409c83db03da0184895921702e60b945df8f91059606ec8cf84fa8377185466e418b8cca24241434173a42e011c7e180bd190203b406781ed00c204e489583db05762efc7c882cf020213ea0aac23d044904e60238fc301da17d2067c04700c23ee490b8fc3017a320432082bb225607ac0aa921705760b3c0238fc3017a320415580cf0272485c03080bf017605b41eb8c77031605cc298418b9c7214ec73441879f2205465df85f48273011c7e180bd19023ee40a883d702da485c0238fc3017a02ec05f806105763204320912b03d604e40c3919f1f720b3c63b85311d4d061e90b80471f8602f464086411f7201840f5815581fe05462c485f48273011c0f68fc3017a09a490b80471f8602fc1909241017a32043208061057607ac1eb8171025a04e42c4813b81fe47da09cc64124c61bac2c682fd03d602dc30a82cb19f6128414385d502dd033e09c83d71f720e9c023816d242e3f0c0b882d7019e05441558155030e06ec09d8303029a330426141738c8233dc6af825d044504ee0dd80f51ce63ad47578e9f1b763a940c584ab02e604ec74d8e4d1d65061e0238fc318ee44ea0aace2d1cca36c471a81b302b61b8a0a8c16d02e2069c90b82d71f7207b402380611be237dc000818702a237a46c78e0482a306cc70b8e1d025a03e425581550276231470d8cf7090a386209cc3d71f720e9c15581511bd2387470b84ab037a15ec0b692171bee0b5c09c86cd0e8a47ac1d18e1b088611a471041bd83da011c6cb415185e20aac1eb8fb9008e01840b692171f8605c46358e351d6a3abc6dd8e9f05ae0aec81480bd019e016c0a884ab010a31dc1778c81026e3a940f590bd037a0a4c08590d5177e110c75b42f19f72011c030921705e20c847e180bd017e320492086410bea162415d8d9a85e3485c16b82ab07ae3ee41d38d9908d20bc472a8f551eb63d6407a81b51b210bc60f691a70b12162c023806105e244ac6cdc61b021607aa6cccfb90be90aae0f68d8f20520b3c11788210556498a371c18501ee034c01b86e288d30d24023806103da3ee48d382ab0b16319c67691a308d1365e90a82309b2b03ec3b981449b2709a41434d91895604ea6c7c2ed242d06ee0dd81b9036a06f473741bb9b1e06cc0dd8e309b1f38ac713483f8c3a20fa6c6c1c91801362e6c589730b3225ba6c5c59d0b4e27726b1cf4f1e7e3bca5b2cb650a4614844e146238a46188a6aac31f14e1353e0e083388f27422c0d343af875e1e4a69ac4a912461354496479397ae00d492b42138ba6084c1058fc0853314841af8793053134ce491894909d22d322c7c6170b1d34c66988b730b922ada698c5c70b8a2a5a697d15b156e170c5d8460589a211dc30243158e3e455c7cf831499bf337c3dd4d1b931e17144ca4d0f89ba3382685c9b50b422592109c571189a084c2bc47258e4a48822dcc16b0a3216e267fc18b02e5337e3af8ce099bb)) (q (ReplayFast.packedGroup 6 0x169c46d4a57865e0cb45114a5383ba06a240bc02d102d1ec630d8667094106ee30a87b1037528d626187fc9447119423680cc936b47543ee49b389ba26bc2d39188935f134c51a49ad803205bc661498b841e0b4c0258c0e92f30b3c4449282925f0aec17591690289249e28482ce912b04a444a492592c6169c4d2490d8b4a284a47eccf7028244b2459c64711662d142d39276916716ac2d284e1147122be31285131fed22a633485f0914b185487848a19012129244ec0fd02fd201e2898806912f0c149004895824200aa449c4d9099a24e2446c22b21e1222e28e851b16bd222607d82fe90bb134c1e7410182023f4a420c483100520ce07e812a905b26d418f8a848ad3151456b8b070ad226dc5a88315863a0c8c80e816b062a1f722b4c54516aa2b5c5838b51105a2d2c5ad854b0b7e049c15c861f064618c4289901d191e1f7465f8a890f1a173c5f685690c2630f2416c2b906462d4430f863108ea32fc2a58b5a8ee3070c2dcd05103bd15163b888330a8a20b442085b909d624922dcc3230b712106275890c905b1dc4419882d0a8b31743dd87c30e3e1e14444885d06460c747cd92210bae05ac42089250a3e075c2a248678642219a444c84b133516e618e85b89107175c2c84877863e3dea419c88310651dc63b888770a52131c6138922910713ac47e48779066212c42e883395a22afc62e87b91f2e1eec31288331a3e21b47fb85d7110629723b8cddd0ee2212c43b48879f2e326a2a2c86d0a8a2a0c441c4531f0521de3b8885d90ba0cec1908c5d0f7221d67cb901c90bb31743e1878503aa30fc58245658b7e15923b8c77106420cec0ea885c90db0c6c7bd485da37a31743e18785187e2b3a3b8d1bd0ee12156097868c90a305ac28c8cfc847714ac11d484193662d3a114c229108226ba423c63121d1210629185191685143612a850c8eef05ac23b87768a1b0fac23b816b1cfe143241cc0550985201e2698806906b16845a947778eee3362419c513159d18de0b58636906311f4401482d936e13ac45f4829924e2d5240ec51f0a3a26b240cc4a5094e120423f820f041200aa0d6c52909421204032c0650359205e10484c2902b144c7fc4811858a0bba0e4c1c921a505462b382d2802f005c0a8480d802e341a09cc017027106ee00b81ba9013005c5e14213802e084a002c0170009114600b84508657005c19542c1802e0b02151c0170545115e00b84568203005c0804595802e1652401c0172309142600b85088297005c0a543ef802e0fba265c01709951ffe00b88968ffb005c8dd47fb802e3132380c0170e011fe600b91348fd7005c91b47e7802e46ca3d2c0171e211bbe00b86ee8eff005c8ce474f802e46b2371c017223d1b6e00b91a48d13005c8d14461802e11821c3c017070d193600b8fc08bf3005c45945b7802e305a2d1c017182114de00b8bd48a63005c7da40cd802e0332015c0170055130e00b8f908967005c7ca44158c52133461243b3863633ca184c5c724e10a261758f3a84931d4c6b942458c5633ca11dc0a1086606b41f390b88453145412442218baa028414441898636398a0c3c5a70b32288a062c3eb030d03063a98d0c817334d46994065a19a06ba031c017024646c2030c0fb0289005e184801680470d041b2402188e61e7200bc02110620084420801708a6008c18288290c56008403085131071018601088410fd613ac7fb40238042005c4208453018202e403180610fd613ac01183e103d208a4259835303be043c09388330a3632c2011c0211082005c3f584eb018202e41e9802309de0e8c41a81df03120cd42fc877e8047005c01088410fd613ac229883309f6146c03288290c56344c3e187850a8a31443478838802f008c1d980c5004600842638017060a20a47c987b91f2e08ec27782208477031426380210476005c18288291f261eec3af835310660f4441c4017804608ec1a984c7018a008400b84ef00ca1fac41988290a363e4c3dd87c30ebe1e142498c510a7d005e011823b09f6125c1be849b002e0b5211dc02300c20f7a110c835195220b20c4c7eb074640dc40a4065860a0192062c021108101968ee86e2804720c4010c021112a062401080c511121394011806510a2146c2808f930f861e1403180610a7e075411d84b2818b0624011802100ca214430e8d031a261eec1108847018a19ac5ed8529110e1c0c40c42218b9e0624011802100ca214468987c30f0a13ac6818bed206e2062062c0230042019442888470046172c4469183112501960c480210046019444584d9018a030427f8537060a3d22032c02103120884031847d0c86130426391e500c601948e9422180ca018c44491d309ca47920c4c7f9004300842888221048a134c31486890f761f0c8ab8785082a130c29385290ff61f9c4018c2b1f1a30fc7fb818908063582261c415048a088434487bb0ebe18a426984a90042144403087fd09f61d3c8414415848a088420a86890f861e1426984a9004214c42d184fb10ba04bc26145a38a5240dc40e45318d121f0c3c287b90ece134c23b9037200211e440b852910a9091611084a9082a0314060806500c60184408886d025e14c46928e091c89088620a822110da18c445480210a2203140608535185a131c12281d50b6e1b6a122c2211022031406085351152) (ReplayFast.packedGroup 6 0x191c0ce8553027613b440e862b10fa33cc172841490fb131c05c863f0f6113b6323819d0c3a13b2389c71314fe170454347138b86172459f44ed94ba2634564887d1aa1139e09e8bbe88bb0dd415e8894827b04f48dc84e6877f117469b8d71077e35e2074c0e91e01139e09e85a50b56237c56884ed17a91386605833a827b139c27081fd0b96154c5ad8647033a04f426b833a89ef28144f0896111a2075c2e18a9089c3139c2d285ab15a23e4c8028712882b29b4172831f133507f645990ed1e7a172c09d861d09c210540fe8acb09ee2a045a48b011e0e0ae41918255191e1bcc61c4415a37222ca0fec921027622cc2e590ed041a24342708f3d06a6191c0ce81fd2056181c33585110b22175c4fe84148a1b0ae428649fda3ae2c0c7cd441595aa29742e1841483fb04ec45985cb21da08344868f3d09ee154c31f81fd186e0bc429884850c361bc412086f489c322cc8dc84e10b5622cc8768f3d02763c1c30e84f713fa28f44f48a0d0646095415c86f3191e144465b44e18b5613840fe490da49e08ba0fec8b31e7a191c0ce85cb121a476415285e9185e07f4143490d91663cf41a9813b121a22cc79e83530c8e06744e28a51142e25c418a8a4a94a318ac5288acd19e6170c4af831513d92b3618e831b12bd29464f189631422170c18f8f6a921b28144f089f70b860c6c7b589fe8e2727bc52880731219105630e8acb14ba2b344c68523082a1c4a459c8b30276191c2a28bc315a216ac5bd8bd5a3b2175c7cd832314252f0e09d86470b4a15125dfc13b0c8e1512568c13b140216ac5684b7b8276191c2a285ab0b4a24345bd8a3914a23d9c4f74b7b827627e42d28a008adb03ec94e44958ada12521b9c37324b92d8607f812a96b70e0c92e4b3d8a3a439433749af8aaa11fc7f949698b8633ca46aca290a4a25a2450c52112cd21262e98d64839b15542c640098c12185c3078615021203ec0a280c7039a00222f3c4dd135d114644a8450899f00641c482c1099d15c650d85a116790d2e5ab85c315090b068a085710c2a183c30488a083eb1d2492d85c31091047e08f9238837b32e42fa413b8bce172c46a81f50c8e179c09d85cb10560a0c18291f723b608341a581bd09f60b0452bc64d0ff615c2160c0fb1d3a295c17c41bda3b60834182828310560b042e58643037a0cdc7e1864d14ae0f7a5accb4f0a3614742d08a2896ab1d7c3a4849321c52c4e8d385f08dd7091c2d0823189ba13ac46c40098aae08c400441f58c8e179c09d85cb2032474487689b106de14c40fa810b1d0a1baa0fac1f50dd631e43eb9240946b134c5894a1f819e40aa50ed18d014506f618291f701f606f2497c9850b9226fa24ac4950c3523f678082868277179c2e5813b11ab45048ed91f7024214c209dc305027521f622984e2827b3f7c3e384e28277179c323819d027604f443e85cb066e0cbc47e892e90fb172c2168e6d05763fc494144d7864241dc7cd442d8c2e10b2267c5790ae60e243fd42f581f60b4a0f3c1e70b4216ac49441e791aa167c470413d860a179c43e8a350276079c323819d16aa0dcc09e91f701f614c209ec5e716aa0dcc6f583530b96135c1c3813d066e0c8419682f50456356c6de83c9143a287c46a875f0452133a5aac5cb0ae2155c1a58009065e051407d91f689af0e0c26b9198946b04ec0f3892310fa179c18285cb05060aec82581bd0e1618243358e6d0846138a216c6090379079e43e86470bce079c6ee85cb085a04fc51a83690e162d4e29885550ddd10b62e58d5f1cda15cc6f5870b0ddd0ff61fe8dd3085928d62bc8373070d23f6321830505764a0c09f81bc90fb191c2f385cb0a0245041c182370ae216362ab889489ef3ee427144cb867a0e368ec82a5000a0cda0dec2ff037a0bf21a5d1c3066d08ae2358463019906f60de91c28277191c09d85e683eb154c377413b9e7a43b402a85530c82172c0fa813b2282164c11580cf146a14bc04d413b82763cf487680550c82172c1a58ff109ee35b481580cf0e16132a09dcf3d21da01542a9864107060dcc27b8d6d0b2608ac067802b0e1604ea130c2a5084632da0facf3d21da01542a986410b9616340fa8261228211f43fe9241065e2a242fb80ed01d2302a130c641071a0d2c280826111fa12ea0facf3d21da0e0c2808ddd03ea0da438541f59e7a43b402a83730d12154c320887d233e07d44524893912613745bd40e59f5203941f24b518a4226fa5a7c51b0a3a2d825a2c4eb09a6251249cc4dd12712b3e1b6877e95230c7c5484abf8b8a3df2527ca4f0b32169c27588e0949f13ac4a94a499442222a3dec029003a085a33ac52516bd179e55f8321149e175c2f3818714ae0a942f38a4912a619d43ef87bd0d31292630e85990b4e2b3c50a89f11492189418d885892a7237c2d089529687290c2d08b98959f16642d385c713e1293e52785e7030e295c2fa4a4fa3b20c148ed91f7159e0ce49088643145f313c17c4a218b32169c504c51d145d20d612385a10b3213ac46f4187949e061c5278835144124364868a08959f0aec18291db24220bea2f3c5e7065e2afe18283368bcf2b3c55f91d90ff20c1419e458d8bce1632583c5d70bce17a47cd80cd064242fa582c92f05fd2b3e1528abfa3b60a0c1c292110b2a43c2544d24f01992a0e27584d31286))) (q (q (ReplayFast.packedGroup 6 0xcc0fe810123b107f6019813d02760bc42e791d9054a17a4233898b014a42620fac82d03e903963138382806704f401981fd01ca047e2e5852923be0df42678615023e1fea072c1fd01ca1894375900f0f723e5c6968d3a8ae3170c5ba44b38c2e0af415f82618c9a39b20fec13d0ae2098426381fd006604ec3894261806615c4072813d1a020984294813d09ee0c8c15c84b312a602d45a18599824e45c2259c61d0b32169c51089f1191e2952130c62516e209842598cf28b1b11d4672457181ca189409e88351a022dc45248c5d19e61ee4130901709ee0c6c15c832305be3e6c2bf89f10b4e2aca27bc4f71426166450a44f78b4e168459841f58cea271a082d26d139104062f591c1018e1dca019c03301ca04f408084c7149e172c8ef91410b1a0412080c101027a00cc8ef85570c1e172c8a080e50c4a340465b851103ea403c3dd87b90ece225461a84f7116616845668570916722cc4c2831d14f122ce18f831b134d13de09d861d09ee168456e8a670e06265a080c8b30c4a040480748b3827a039468088d50c4a07d23f2c4dd15c907d667587e50b4222840fa8a310b9227ca450c9670b8225c243ac04d143917be2758938806700cc07286ea83933f7c8e04033827a07242f785cb006614b433547e5925e167c0fa8b748ee7077c19d40338b96183c73680330c1e1c2c73683d309c517be0e489b916e218948078ceb02031ee4130810110e9072609e85cd08ce3a142f7410184c20c8c492831f1165039609d813d01ca04040e484c703fa1c4e09389210446436c0d64711824e0e8c16784db86fe0db43a741c98c4a23f409e80e502024744294812722e22dc40e48cf309b6372a0e4cc5d0f721d9c3dd915704c2072418d85710b4e2ccc5858b21192a2ca22b8c8d3141e2fec50844db896618ac80787bb0e3e48fc8428255039112ce28e8570820323f45ae8100848b186426d41f9859a0b54091874e80c7018c169417980c61d3c167410191fa039409e813b124204042e589b11e7a43b4544836f21b6076c106853100c605e2080c0e511fa04f409d8647124212cc122810109f63a720e4c84b1165040609d813d01ca18fc38885f70cca19a408082cb0bea2c1c0ed81c90675040609d82f105a604042848b071d51040631f82d30a12048c3b981010b2607e41ef44b38276131c4d984b30c7e0e144504245848a0984315874689af2a2426b85ab83b60cea130c261063616aa122c13b01ca248447e8b71027a18743a487bb121a1c4c3f28244924302f405d81dd19dd243609d846d0e2618ac80784c7136618fc48689ad1141243609d846d096718fc4d68bdf0c2a12cc2c9801b03f2330a47ecd010279151628f8544908f490465b40e5827a039442391d11a0223567cc85a71107147428f8966908f2714072482d8a4614844de471185e20b34167838500a202dc2ca859281cb039409e91d11c9243b479e83810b9604ec106890d058204f441586471f86042c27d870b0dbb14b465b41e783ce29942df8a6883cf170c2e38af883770b3446a82ce81cb03940f380e5037616e449489248b733ecc4ec41e7924a2b3418d85a7130506ee09d89610b4e2652072c8fd0b7204f44168d0116e2079c315813b0c3a1d2467987dd098e039436e838505960b14388833b1fbe176c1fc8079098e05fc0dd926b15051c46190904f110619c236ecfe50e2204a4163810f16e218743aa86dd0e921eec3158cf30e7e211c4b4833b03aa3154490819492d30c8487348478c3a211a490d1030c3a2484047923f04aa21445b645b9866e0cf40e1813b0b71211e4598323108d24a619190e69243248404786c710622a0a490cd13121d20b641688fd863e0c7445948d5870a4a02459c9e30b4e29da416c13d105a34045b84151857a0542416c1e70c5604ec416838519e6131c4d9863f11432f7c30a887da20e12ca416c13b19e6131c4d9863f05e20b4c37b85670965207626389b30c7e357c2c947e5898e3a720f3c1e704c2170c18f861d0e921eec389c13b0e26169c34c89068e2749a4468471182760bc416945ab827627dc2d38ac28ae304ec7ea8ada800b22a419b85f7000a0cf22a2c51d131d13b679c8a9d0b862e2220ac41515b214944c844158a4614844c7434b91aa148c45042c18c7e40aa130c13b14ca169c4f041fd88ce0ddc1ed40e58fca03920f3c13b15f2169c502413d827a191c2768545058204f4130861d1a1607f42b8834b0b42279438187bb1a26079a1a5c13d0a8a07f416085711a16098430e8a850e061eec6898928858304ec09e82610a8a1054160834b0c4e168411489e51a161c4c51d831f12d10d2e1148ad3069620b45a3862b09ba33ca2a2c13d04c2151432384ec84c3173c0c382110416490c875860f0c2e155465a8053112a098486b43838c5218ac57742c18a4e17341c1823721d60484160459f8b92170455c45458b3e16ac09e854513e20c7c4b745458a8a18ac09e87108a8b167c2d5813d0a891c4e09e8a250b422d5a0fac61d201e07d43dd47118b3e16ac52a89f118fa25ba2a2c13b140513b60ce818689cf23f41424415827a061a0fec13b13f21684569413d8276191c09e81fd23721512073c0e7050d0b9629481271d1a1fcc25084810a6107f60fe84e71e7a0e24876820d0986172c8a088950e9e04f4388871306a6) (ReplayFast.packedGroup 6 0x35b427e8569051208a453f91db0ad213f46b6870b06620e2c2e690ae866308a453f84fd1ada35ea0f4c9e113fa233a0b0c1df045d01b611491db02a222b453f8d6d09fa306413381610ad201b40f482898bee17341c5835d0b5107a61148a7f09fa35b40f481511832058419d828904ce1c2c52a838b06621eca52ac22914fe13f46b691db02a230645368161845229fc27e8d6d0e16476c2e585790e1e32dc30b85550a220b4c8df90a708460f2445f816100663aec6c481531cd516a67b78f69079a35d2036cfb10b5200cc59a8bb1156e255c12a806d1ab107a60a88c1923b622b453f8a551ab607a47a5803311c929fe185925f0ca922b6456833a86070c0c8678d47047e3b2a181cee106063b02302c8e511c2234c46d88e311a2237430e855105721812198cc2f084637048e682d3127a363404a88ba84d329fc3e9422986d213e49398331060a08a42718a1c84530cc416282cb045209a427c92731ada1c2c5418a85042a39b43e986151d7a1fea542c22904d213e49398d6d0e160cc45418d7b060a15a2541c05514ba0e3665b87d3084632ea198c26909f249cc1988a830b960e32541c3310bed0e360dd82bb14390cc61148fe90fa509a611482a50412083c1c6830b09fa35b4385842117d6077c1348cfa850f18340dd4229a46a0cf418584fd1ada0cec144893d050e0cc41e48228866348d419e830b09fa35b419d8289127a0a1c19882291af601545418a5c845308a445f4a838b9617c415684490bd50cc619d9235067a0c2c27e8d6d18ee0a2449e82870e1647dc198866b0bda1642198c4fd1ada144445488bf055a0cc465d84231af50a1e19d870b054a082410785cf084232bc14384271dfd2a066578331050e29fe2138cba943b0f242b448bf925a00cc45f492b800223ac148806e91d7478479348bf925622fc475892d063e287253ccead1d0e376c3588d7694db35ec2b4427584ea354a15ac05103e2186c4048555042d09d677c83c11e05036e75f8dc504ea3b6a037c0db047e0ad48bc806e94cf039437c48c19182389252ed17b072126ce18e87729187413c19b48c1829e26ca00ec027003a04aa41ac10f058e20d2340c34f063e23a21acc0950d0222fc46183591181077e05e80c703bd29563be82bb14750efe15d864105f60cbc15d864116090006018802f0001030e1df80c290fb0f14719460b8c2a182c43e425d89360dc412e44d189d213444a44a51a09a0da416a4a4fa09a0da46f582d30c32128a2acc6170ab2156c524c895059d26de0978a4682c324dc5a689b7169624b456b81d71efe044c0b040cb819643f2155c1d105562fca51dc2cd059e01447df456386fa0a3c8e790f30cd20b2c2b147a988e61ea43ce4a3586be1242512c51d0a262daa4bec97d0a4a2a2a510ca210a4a145c4c04a2192f6146454749c999a2149428b89a28ac7083400b445b8a3627221abc35708b512463c6875f0ac6180424844cd899a092211dcce107a2043c11d42218a9630cc1108e14943b170c6da4a0f8b8229ba1c4ce8d094e0e2436d42a384120a8a1c3c3730a620e1a12ec25d059d23b62e185c111d923c626988f0918b134c462429784220df414b4a058aa649aa4fec12f13d527c62808bde93b30e8c1ba84328b0b087c2c242efa342049c17783a29397147c6da49c98a3a2d8a4e3cb3304922c3a350c6a105a5091630682448fcf174c2b986170fcd26ee2e185c114bd08861008353044126ce7358149214e484c0e08e251b12056475d47e7a23a1f9a4d8c5c317a1115e22b8ca08b4b373c53d4457839a400a228c51313750a5e7f284570206185c016420b8ba6450410585790712114212ec619052d030626e80c0830f061c12e45078b4a141a4d6c0d1176d20562698814800f0364003438786e60e1a371c6e319891fce29487f286e715541b941738c3a05ca451c5131145081602e82049353037c95449a78a2e45123d2c0db219116ee2908c0888671e940fc4221844216ec219499f933e0c746aa499f933e0c6c4be4997932e0c7c18d89a893370c744ba499794f60c744c34995946a13342728912932322f426c89a08b1f18fc2c749538c320b1c4a9498d82163d2a4c5c7d1130b014c1c949838c7e11f42778bde92df1fdc26d8c3a92d308041658fe30ad52586289851f13a5254e6318297857a225414b874e92730c8c3d3492f82021c8a494c8d313ee28448868a0e924b0f845e683da921b2b344b1831f13c524060b6833c84770d4c11d48fd91fa269418f8a7691fb0c6c18e89828d5b338461f86ad17d1235647a831b122d20d678a861a8b3314a42cc482d8a3e232240ec51b0a3a28a23bfc2c121ea43ea3bec1491e76353a3b9c4770ef91cae277872a851f0854147471389ba13ac4804105820a49b45a846eb8dd6272c29089c08dd7148c2928b6283fb25b42928a2c827b0c744284101827a00cc0fe81010a52049c40c837f06da1b6c104877f0ceb0f4c15245a189de329a26bc37d21d507f647e81fc899f119c15241fd80660a940fe8033027a114c2328b5923b218948e086eb201e0cec3e181d51c8107f6019813d099e00cc1528033237204042e7813d027611b48ec8a890bd2076c0fe833b0d6e207426b4101827a040423682a500650406019813d0202133e23282a487073b4414341fda43208bc10482848203)) (q (ReplayFast.packedGroup 6 0xc1406182d30c320af40818501029605240ef8fdf0f8e05840bd83531792303c1318d41181e03120bdc7bf0949052618580c3020614040a4814b82960e220a4c0c305a60c1415e81611a82030c169861302060c2c280824b092e19ac2de833b098e0af40bd818708423ea40a4417b867601b4061830b0206140418282d3057a05840bd40c5818a04044b98a07149a0c5450c424b8616040c28080c305a61864117c4a5060a08bc19d417b85a60afc839817a845f19a42fb88a9197622620bdc60d0b1e1f5c8ff4103860a01b406182d30c1a0afc30c81030676176c26041038c1a186483984c081870c2c182806d058e030c19981df1fbe1f1c081850102523f94014847d02f500a611782350052471c418417ba35218fc61b859507dd040e0618fdf0f8e10c418286af03be0ccc18581031bba05448e68161060605ec42482631b8227a44f3845913c905ee181835d1ea6396477c82db13f227ec50385071401040e0618fdf0f8e077c199806d08fa3f9409481030ff6050c24e88468287127c3348576820704a47f2806d058e46a431f88310cce050a061c3050676030c829840e81870c2c081850102523f9424c806d08fa31a419d82c7181619ac401817b053a061c6a085bd0676303c1958c0f01863504229824b1172237c47188e111ae233c292808f0971092e6a0824b20de000a125c95f13de279c4f989f50a4a075c22683f282933fb4486800312be272c4fa410386764584185830500da05246ee8151239a0584181825d009602ac135824b06ba357c081424b9cb235d477c8f2104963aaa12ec30b1bba0c0c8e6916100da09741ae8d5f0ae9097672c8d751df23c847558fef04973b4c14881530f490526094814901561104152414982523f94036847d06764584163830b060a302c40181491abe1c3a0bdc2a9246505260c3833b181611f48b08c0f0292127c3358bc70b7a058425e8d4106560f248d580bd04c6000c4af88cf0d0e27d20a4c1870cd2127492685f71a8232ec0bd8149049620a4184832a849713a446f88d706b629e20a4cd891cd63aec6f28e8f02a61ac2036c14900da4134825808120ce00640ee87930675072673286a91a4506a60f4838b178e049c3f98839094100262a98008829301b40e484ff061605244ec91148293052403681c909fe13e40f4830b024e468412e82cf22fa184c21040c9824e14a40d482e706e220f406482170db5072693981c883d314a4295838a8393052403681c9033a07a409387f3118212820f4c06d033a05246b6838b0e161eca0e4c14900da14a4295819d071505260a4806d09fe0c2c1d184f8829301b40a49273074635b426581c9033a35ec2b492731ada48441df834c839301b49398149074635b40ce91db14d905260369273033a0c140e482cb044605220e4c30500da49cc0ce87f7029335b4536406d80da0724185814909fe293a0a4c1c9061613fc1ba81e900aa0724165806d02921284308847f05ce32dc1c74149839207a4165806d06ea0c2c18285110a4e15e41088fa902920f2405c85ed04960a220a4c06d06ea07240f4830506160b2c2938579042202e42888cbb02921f4c49e85ed817214bc7bb88be8af302e490e917d028e476415285d7089230bc65d87c702f624f419d8095064238ba062c5f51a82000c2eb89e713da27bc06289f283d301b40e483051fca051c1ba830b09fe02e438582e70af2181465b866b08423ea40b08a1d0bda16440c381e882c30584456460580da07241ba830b017213fc38582e7060a3f940a38669093a052c1698569079215a405c84ff19760bc43e9924d030e24f47d886048b5334fc693437583920dd4165830b060a01b427f84a30c2a39b430587a686eb072418580b903920c2c27f81c900da0dd41858d7b0a5e13fc2d48f6d1dae32946c348c18c2211fc02a82e7071d1f1684a8079213a414c78044d1932e33c447e437589a20dd22bcc2e7003600a45e386db093a32da27ec8e5136e281a268c5cb0aae15da1bac5cb0aee185c2aa83748657286c4f28a2712ca149413bc31f0e4507a66f28f2b1db2362473582771d4207a2125c52f1b0e378c1258a1b13ca023c4b2424b84963ca214ec29d02520caa1bac89505a5072652881c8869b061c7a54331866235320e4c06d0392476c16682d50c260b9c1ba849b08ba0d342b483c90f8a0cf21bac1c9059a01b48ed86170c320dd41a6849f017219a42bb8a6c86eb29fc27f42299ff623e45588a6b14fa2aa431b8988839301b40e484ff01721c2c17384cb045201548be820d06ea15e2114c06d039213fc05c84cb09fa13440948f3d016e0efc53641c99c1601b432a860705ce23041148337039217d2460c2290f8b3f7c3e344d189fa1e9c094820d135e15e205cc4d101711e9e93981870b5213446bd45a9817216062978f888af31d3c52444d19246134227ecddf09450ed66ba8d09081a360a0abceef02ae38fa1c6c38d0afe16047a0438d9dd215f477a40eb86d202048ed80bd017603ac67743319dd20ed4776428991823622114c30b067901b6114806d20ce303c0a891db14a24134040830b05a602ec07584fd1ada3004133833b012a370419088bb131225d44bf8977006618ac32487c50f4d01b6036822914fe13f46b6870b0512172c271838d0af10a2611491db02a229fc03681611a82) (q (ReplayFast.packedGroup 6 0x8141ac838901ca0b8c3c58e15180a466c59c89dd15fa18dc5d542e3a02e0e2c57b8bab165e2e5c15c863505c50e2e3cf876707163364570910d16cd0e2e563910d164d039659d8ba115fe277c31b8bac80672dc4072803309a2299a1c4ca4d148e281c4b98637143109d67d182751f31015e1068215002e130c1be805685df01941779110870f3f944c14375971e148c4ef4371972e04bc4a8435d93ba14945bb435b8c3e2ed21accb7317622cd44ed8afb174e2adc2868b9a869b137c5c54335974e2e6c4ab90ab15f50cae27d898c861317f4117430395e6478c57642f38c4e18ac3f242ef809e09a216dc61d09ca11d434142b5a4160f3a14ec3e916d10a262e6846706ee10d213dc51f119909d67a38a2484df0db444a4103820616a468a426980ca029c05d818084c71cec29c87650f22122212ec6310ce21c643ef424b849617142e38a8a84972a742e48b5e847f171c2e2897b14de297c18a8a8e8473185c30c845d028508be30f8e98840b2574466894912a224744ab89350eee23e20f4c4751da906be7af83dc82c313ec2978f4881d728bc19a40c996660c6c55a406d84de3b72020c95b09be2e32000c0eb00da01040648001240206bc8188160835f010406481af206206720d7c001019201048fb81af0b1610820d7c0c9008247dc08e806d0c860aec14191db000206bc66380b7056a072625882fe835f0104036864305060aec0648001240247dc08e91db1bba140405b82b5114a0d32020c0c9000201b40208613059e049c78b81618a020582020c0c900020104210833d066e068c67d81db23f505ee0fc8209041e05e2020c0c9000201b40208f1703390106064800100da06bc0e4817b059e048c52e8f17008105ee00081af0c1a18641c281c902f601b20e4c0c900020bba0d7c0c9000201b48d082d5059a047430c860d02f719544f840c9800202c4064414985e616bc4d5413d93b62e9c59a813d15f5049626886f8819303240008f1700d90326000806d024a140423e80c923b647dc14182bb0c86418c0f88121093215643fd855d08421ef2092c001066e0cf40e18fdf00da03248ed91f705060aec0928fbf08fa3ae2092c64305fe07b409c40c980020cdc3b8833c812b06cc0da86c320c21b42000c149012a0004185806d02c21404093861124720dc4092860f0c0e0c2c0ce80c9066601e45f083ee82c3406c6ee870a82930254182806d0c22181c0a480790196414c2378cec812b00048058001012a0c2c0ce4095800202540f4838b243a049c182842122220584866833a82c30ccc0d7892121b502560008095061601b4280847d1a51052673a802707f503167af8e4a8187084430b924281530914169409586160c14062856880df0c7c047827a805326f44e0897b1386460c4c7400186160c140368029059602a4000860f1a3a1b0c37a86c90d7601bc19980790d7e02541088cad24ba3c1c66486f319fe1b1a04ac6ff0d7619942b483ad0bee14cc37e406f82021bd468e86c30dd20cec0c2904f12e609043784001815200a4165830b00da02540008215041a0844656867903be1404271822b0846168c0e08fcd24b9000604a8333015200a4165830b060a17342fb866b05ce077c235842304d214046ee8c670b463f1c2b48f890202052400083c71cb2384c7908ef91ea6053c149806e812b02a401482cb058a01b404a85d1070e121406141499a2235746a9824111ca28fc08989728187030c19d4095812a0cea081cccb02b2054c6f7409581520c2c04a82e70a01025601480a905960b140368095090a0e142ea80c38bee17c42358463055a1adc93a80cc812b0c2c054806d00520b2c5e98ddd061617342fb866b08a6109c839817f127a025406140c59af60f14797887c815300a4165830b060a03140818fdf0f8e138c7ef87c703be377428082a50151040e18580c50a02377401482cb060a040c4108e37030e3aec6c48e251e563c240ac867c82070c2c06285011bba1c2c01482c500da040c10a820d0aa603e2081c30b018a14046ee870b00520b2c18281030676082415291d90b9e10842f48a80820741c41c2838b1bba140419d904f20e624f46378358818b03147ef87c709c600a40628fdf0f8e0b2c03682a50f7e45fa062c02900da0b140628211042a02ac2708a051c6d031601482cb00da031408185cf18a5040e8bf866918a503160368029058a0c1431f80c5243a45f45e387c50ffd031601482cb00da11f411740a98716319c19983850f7a02a42ed83f7020615a413a80c5047e23aa081cd53076a34442cd898f11fe044c56c40c5839209d4081892b17fe053c06289fa82070ed42cd89fa81f30f2c420802a818b49fc6108e0e8187233445788c680530c2c061802908ae14046ee870b0ba20c2c22b8501060a01b407c80c50aed03e630a86170c121bdc16940c58b9a19ac21185f680530c2c061802905a6254c2808305057e184c03685cd0cd6031419d81df0bb612fc2d185f6818b140483984bf0fae22a2014c02900a6031409580270721031601480c3018a0ccc7ef924105cd00a6182830b005201062808ddd14d900a616380c3060a01b47f28129018a0ccc0ef8fdf0d5e00a41738bf90d861bf48e386ed0dea1b4435f86f1188603e419f804104720b6c10240c581860cec173809ba1ee1f5c04d40c38616) (ReplayFast.packedGroup 6 0x4141258a9d05e6054618d8b16820b030c4458625020a0bcc81287c10f3611fc0a8831b15861614064415194ca3b0c53b4105a04a1f0c3c287bb0ebe00041d380c31e32054414e8ce1007e197415a88af1852102c1b34029820a00a20b7c6470005054632487bb0ebe092c1e8829d0b8e0e2a084c13f0211051e2ec855119a5050e2168572827b112412f40e593d2172451440c381ca04f40618020827b00841698001181e20ac336840e81cb018c3874021804243aa031c6170aaa155c0314021804200041c0836f0e9e0b4c08e87fb0e1d00868ed8647000619b400040038006008407241058b8a171c4f340e5820203940828143047a04f481287bb0f1a051c4cf815114de1d4c27288e882a30c7c431835f1339051e81287bb0f1a00041c388b3180a25dc34388e8828718945b8883f1392151409ec3231cbd041631288fd1f322dc441f40e5921a039408080b281cb000432e8511069607f46098353070e086c50440b38c4a409441f87bb00523dec2e289e68043000c010813d01660404312864b0f7603940a181470e4610547618104828f08f476188b282871d7c00090e3096643ac1698353021e371a072c6250202192c3e0879b0f76000c010813d0166187407289b90e9208f44cb8585116504f6000863f0aa63834178828f0cca2d8416940e58b4a373c50740b38696243408080010c4a187432587230f7612cc87590e305a60d4c0878b5509ca1292010c00108fa0df47f28c3509de0e1c0a182390c12077a001c021000634c40a480b30c3e08a2059cfa30eaa1e1405989ab123a2c9c055c4d5206d00a64f785c91459000e010800316e2189405580e50052465c7a88b7e805300a44dc8cf28053169c4cf8249005103965b8834b121a040441f40ab91fa07d44498cea80673b0c52f400380660bc40014033800600840008619057a136c15f8147046602ac163862500660394330823d11fa24344598f47043e0f1c1018e3f075a04bc7618a7281cb189413a883f19e6462c2d383be806708fc8c580328157189425384a30a22131c0198ceb11fa2434459900f1e8e1ee43e182030ece1e141da40338c4a08fc80783f30f76212c8ab83028043000c25980008007000c01980e516ca052400c80ab05a6043c07d80210e1e183c36e40e58066000c00c82d301ca05bc00084fb12490396080810f0c4a1c3c3078cb721d614441a9810b0c921eec3af8493133e438c21340339fca000e01982d3000603945b28149248e043c0a390ed004334c409e810b02e6198c010869102a100860108539071e2e6a0a8c93f170224e457440e580060b4c0198625021e04ac000828f02020394375834b03ea30cc7a8862312f90396080864b0f762dc441f899f11fa243451a802880070b4c0a3924701ca000c0a48d31016604f656389ab123a2cd45938a7d162228640978203011e36b2059cfa30166276c4eb899913a2270c30f83231d1502ce8c880b30c3e1cfc80b813d15e21dcc57b413d85720c8c428837105c102ce09e8afb174e17ec191816b0e49000e16980e5248e04045b886250c961ee43b38003047a23f44868997005205447a891f305720c8c45d80b312fd000e32587bb0e3e20fc2a28a21139248fc127800282a305444c8831f11d2136453941518cc20544340831f14ea2fec5394151917a26845fd89a281cb00cc0008563059900ce0a88033077e039410284d5128204964e88b27062a2bc2019cb7104ea00cc3128391020219243dc87c30ece1e1409283a282a30b4c32281df0002054427d812b0c9a01141f041df82521fec000837d0aee199430d82a9098607fc132906f03bd115e09385291876115c25fc385097b1134032804d04d112e63e88488894b23b4471427591063e6413a82031441118623083e2893f31541f143c5878a431a220c7d1088112764a883eb12690efe1df88e509aa291a24ac9731466023c4fa448983e22fc2226c50321c10a8e093881906fe0db4151802a8177049c29480570766019422680bb0302294a226c0a721b6113223fcab306362cc2235c4eb1c4511766028e10889b01343fb43b3870a3f921c8c101077e19243dd87b922ae1d9c494839113e6279c4f683eb08990e461c883b28207418408140578002049c371852905ca13bc02b445989ee27dc509862b076d115e37189d905ca33141628494889b27ac7c689ec876f28341db8a0a85e736d4179883e8883261493c82d2847b08f418d899a886b087c595438f871e2e02213c61d0e5a1be43b085ff0c5218ac2478ae2805300a418f831d14dd0496080812504060ed2060c10115f22b9c0608ade884704044e38b1a87ef08cc410924487e72c844d289171652075c40343ef89d623121e7ceb117150f2648b8753121d0d6627584d312250c0e68d830315850cd662a833c85c708341304229866a2e9c59a816b13b500ce114835905c6080c01940e581ca0f1e8c58203078b13ac47843bf89d6134c46d43b58a7e33cc1d681d7130225d4886897e875b1a0445d43a3820223f47cc8db4855308d415481de8723144c28e8a2a871f0d7c5b3438b951e092454d435982923e641ac42e382920b8c4fa43898bce291c2648a3e84c31fec13042e3949a25cc28c8a4d14b225cc5238a071432143451941df83be0cea072cb7123163d1c5a2403396e209d401981490452))))) (q (q (q (ReplayFast.packedGroup 6 0x1de40ea914e821304245bb91db02fa08445d785c50c3e0c140008b3913ba0c7419b82d1065e0cb45118f830bae0b2459e8b9e82fb47dc087830502120d745bb8b3913ba0c7455d9247011e2fbc04785c90cc61b7c816819482130c1419b832d065e03042e6822b060e17cc59c8bb3157609544ee86d70a6e04240be8e7a860f0cbc196822b054904260b58baa8183242415d91f7060a476c0f780c1195e190c0754061860e18f4000841d1c16042403042699d1219ba0bfc26902fd077619d81dd0199108e783870e882f0c8c42a441589be0c22205c21101850a3e2ec85bf051d0fd6191886486270c8c18943f38b823c921e4c0b923be042a1e3c6cb14d50ed62e583b4876f0c8c48e43b587ea14cc85a43ad9cda15541fa83de87471004673834318b10e6602f808b087e4352177c13b00d5088e2948fa1044612041774391824e47dc035424f86f20672046c5c506be1db410082a523b2450c60784530bae093c04690b71916105a1c7c4c90a3611cc33791930fba1f8c3af87852262336a1c5c203140d0e1e47c825512390e0e2ce85490b0d0dee31f86f686e30ea435a43678a5220621b1c4c309450bfe3d5833c805740a4028820d00561bba09cc6430576476c141800105a204e412382ff05f60b24265832d0e5e026625890610132262c492409981323f0c23041398c8611f40f88138821313d4813402b8c2a183c2aa86430d12042401540e781ce139a1a5d01319c10c2661f901119c10c0e2e58bba85fb11d47b587c91f560d4c32942f986a6228a16ec35306b5081e320820685a3132c90841a18c8647dc15d82fb05920b4419e85cf033e068484e866a85a3091c00082bb0c860bec1968a2305fe476c48091f70506085c0f982d118060b74605819f06790b7615d84b707b90b4629585cd07310b2615d864305fe0bec8ed890123ee00041418a3b08fa1c6c265872f248e302a063c61f157d002e62d800b06a60f9c77b40618576031c814806104122f9a163c513146d0a063c490110155098e316862f148907de31788b7101643a20a2c61f04c5031e15d828103ee0b441c291c5208e320417e80c702890a0615d8be72052048c08e80b7238907de2b3806180c2470c44491c480c30bf417d81f700c1091e197814105f1091646b835f11b108fe47c81d7131108a689e8672844b26d4337420f8a3e08fa103ccbd01f647120d7d255004506b63099264827313bc23e82bb059a01441378ffd1fc204e47e181ae818332bc48482fa81772b3c380409f8a56027c1bd406b8202000400a864700d6131c0608529024e25bc11484a1035a02ec3088280818301ac26386470182000c100810b044a1c4c2e2862b1e8e3e9c16382470a8e0824107824501f244ac35d40c1800211ac389820719e901ae000801501821c44093896f0402189432487bb0f721e347cb8e15045201ac2de85c502de2db2035c201058a049c294856b12d201ac1a986111032115a114c5cd06ee3d82060c55f002a08a400182010c4a33c4060884b084508a629587b3124208a435d42c78c8e384481287bb16ba21b423542bf966e0c6c55c42258c8e13ac11242b582d62fa200ac101002907d62ea846703e90aa64a780ab1729092e2678000802b000481287b91f2e005468f82078bae3d120fec31d14e903a66878be9030a30fa00ac01501d2000a00ac10103fa000c100855f16e2081c1258014840f000c1008d7d215907f608081fd055103a62e78209054a4764074838283fb173c00182090b8a080431290251e8e081c3dc854b1f2e07f415291d901d217a46c941fd975207f44ac42a9800617141008625040e152c85689970e45092e00182010c4a092c7d3831f0a962a52147c79718c21e2a13ac6290999099666f864e849718944e089671ea225ea11fc51d08a108f615d8244847308443f3420b8422082a0f5c1eb207108a67e180470c260b7210dc61f20f10816317881e83ff0b2440841fd89d605ba0facf830bae1592001c1010005077e26984eb128d000e00191d9181e450c2eb82a722360c8419d84310d4105be68f8f43115d054622988ae820b175c67a40b387d61c1a054c1d703290056184883e8007476c0808001020a0054001881d0186189405980a906360eda00ac00302a200540a886251ea2116c81287bb02a218947a8886d1635005610190250f761e34431835f06c6146c0b786250b8e3e9c2a7854d0c0240943e187850f76455c3af80c310da123c43888730792044400a86d50d5a2c220b7c64709ca08920a8c6471c220544530884b14e105463238e110c4a092452f884b14dd000e061888b03be000c12581510e45000e0ef80c30bde222c0b7800316e21c8c18d8b0a8007060c81287bb0ebe000c06185c90e460c6c49081f508f22c820fac63f05e20b3416987cb0a121aec41a41df818617bc532884b14ed02a6061802913ce27a481287bb0c4a0d7c12485210922131c54c810f015104164b7816e80070414323800112de000a082c1010c4a041411880c303be207481287bb03ea21b422c41f593ce09244f441df8186207405989ef06361162082d0250f761e340618647020a17bc22e8246820b40943dd810503be1e340fa8a9f16322d3c43641f5980a29847618a7083bf40943dd87530f1a077c5a78a9310da2c320efcc05006629ba082c0c31116) (ReplayFast.packedGroup 6 0x8413f8045015e004c03380531dce001c01d802308ce0eb412288de808b019c6a5403b807601140d78eee808b008401d879900a6131c1f080ae807738fc77580531dce02bc1d38ef300ea3bbc01d804b008a01446e28d4d1d7e356c2b0888e80eb014c7738007002630c46a68ee9087e01d46a583ae80eb001c0578c311a9a016c0298ee7074e12a4778844700ea060c03b8fc91d2d01de01a922c80eb001c0578ee9087e014c7738c311a9a00d4779808b074e008403a86952122489c1c68c991dca3edc74b89a91dbd00ee71f803b09563ba201dce3f1dd6014c77380af074e004c77491eb0e7a1d048778fdb177a39dc03b8183032e066c74b8dc50076034c8544077802602bc1d38ee923d61d047ed8bbd1cee008c41940759a9a004c6a5807480a7001c05783a70046004c02983d307aa3bbc6a68ee900ee38fc25580811dd605648f58dc50e8230bc7ed819b02b902066a68ee91dde38fc25580a7010101de0038053004601dc20c808186920ed41c94077815e001c77483d51a9a0e9c0098eeb00ee071c04c819b010104d62238c7e8133071c0098c2f010337140ac84a918f63bc203bcc850042008c057800700ee3a5c73b81b31dd23bac21f83d51a9a03641d380131de2111c0e780cd051a31fc5dc407781f6014c0e08fbf0d5e313c32182bb17ce0c045a987d110120cb404c4007800e3bbc0578eed0a76127c74b402fa12241a41ce8011026900766a68013191201da003ceed004200bc13f80071d2e020477380af029e00746e2414f8026301c34f875b01c20e9c22d8ee8803b008c00e80131dce301c34e90b101c2008402590570e9e09ac85182cd04fa3b6c9158ede8103004c0038ee7004232140c18be51b8a066c0d2814e800f3a5c00380811c7e06be07d847e810302bc1eb8d4d01c20e9c00980810d3601de6a580768103060c3738c86800f02bc77483d71a9a014c74b8023025603ec71f800709520b9a017ceed015e0e9c01081af1dce0f5c0408eed1a9a03740098183033e37140178c5f0d2e43bc0498bc507fe3bac1a48433210106be0d78c551a9906be01080810026060c0cf81ae815f008c88a80ae835f2f946e2414f872e19aa057c0af00461402057ceef004637746638eef004624da053c013084a10646e282731dd5008e0118000809302bc01d840d035d008e011814f07c6008c0a7804907b5008e0a78eed090e008424d8ee7014e0ffc011827f8f963532011c27f002600d460386970e6a008c774427f87523ba2053c49b1dce053c77684870026029c1d38ee906820c941dc8d4d006a09fc60343b980421f2a192c49b1dce0e9c010840d1b8a10c4025840f1d2e060c0cd8e77064a3f0c6a643258366004c01a8c90814f3ba424d8ee70932053c77683a9014d09fe8608696814f004c0108c85123e10346e2804b0842029a0a7c00104fe053c77582e7074e3b9c1a184870952304c5e58dc5007610241b28733212247ac77442e78a5e3bc20a7c14f224509fe299827f1de60f546a683a71dd23bac778916f002647ac3a2869f18ea3b7a13fc14f0042126c23784491de619642c8838d02020102139c3b902b105765de8e7682b70ee425581598d16317a0a7cc8505cd004e0ac8e9700263bb47de8ef08027056474b80211fd6004c0ac8e97033e37fc0ad8d4d029e057471f8eef1de212d429741ef9a9a0374642866b00421f3c2148ebf21b609fc76f8d5b24363b6a0adc171002501260108048802700840098ee7009235340ad83cd1de5056e0ad81831b8a00840098ee7009235340178edf03de3afc6ad8325227e4a5a0f7c15b0306371401080131dce01246a68edf00aa09cc775834908ae1a5c87789ad03de3b6a139c15b0306371401080131dce01246a6802f080a10e401c41ef83de05e20adc1591d2e0084040cfb71de100e606b8c410125004e0108013074e0f040408d4c8027004c6a68edf1b8a116420686a50eb209cc69c8c7304d609c475f8ef517463b6a009cdc5081a00ec24080471d7e3bcc2b08edf1d9234e401c86a500261cda0acc02102b235340ad8e3f029a1f2c6ff448180423f0a0afc40d0d55056e0ac8d4d0042057c6ff815b1dde2f7423fd1671de1057e0ac8d4d00421e620acc06703aa057c77781591de111863d78eee88bf14ec776445d8a763a5a22dc43b081a117a0acce9702b2353222ccc8908af31c462b445187723ba2216c7d71dc9109e0db81b51de23b9471f84b519310eee6328e768673353477482c787763bca0acc65702b212d42b68dfe80433f84778401f867209ac28882c723b6109c216801f00d60084849442d861619ac30982cc884f17345ae42c796ba173416344158616104432a42c7858e424c4e28b5d00020de43ed42c78a220b1c00f830b0cd60e5648080b0858f0b1c19c86251ea22e121aed09b066d0ce67c5824b16b90cd609d8e5e860f110c3ec8fce8593183c1644095812a1ba2164c2110e1d01060208b388453075c20a41098a26143a020c2291756042457e82b900020c8c80e87e30f0a1f743af895b10aa1a345cf8599171a0104671814d187d08ae318832310b108a64ee810915fa0c545d54139872a4072084c22b171a1b344ad8bab19c61d747cb8041061207548ed810923ee04741828335067202c4190822916a604e2115c897021105f62898755116e)) (q (ReplayFast.packedGroup 6 0x470201dc00f1d2e0714010880d1db6001c6ff80f5030600ec73b8bd9085900ee0c1800f1d2e001c6ff81991b8a3b7c01b80d5012500e6774800d1dd60d1c21f8e3f003a00c41d2802f0d8a44641f885d91de900be0068eeb1dd238fc00e803123d60e9c1a3843f0046001c6ff80f500be022c0098021026e2ef46c082d71de239dc77281d31d7e00f401783f10e9619fc0f28c1b1db500be0108537001a00ba018c0071bfe00347758347087e004c010873d0e8244647ed83f1026e2ef46c082d71de239dc7728537005f306c7c740239c7e3ba40068eeb000e37fc0098d4d0062008c19c803923d5008e6a6801d001e3a5c2548ef1038a008c63d83308047001c6ff8031001a3bac774843f0026008c77680dd026201c2011c00f1f963a5a00ec0071bfe38fc0068eeb1dd210fc0078e9700260ffc00e8eed00463b9c2048dc5005e35347ce8ef1038a04d401f8bd700731d043a28fdb0d3e02b4434402f800e37fc07a800d1dd610fc0078e970026010c33d84f300f6060c73b8eef03720eac25588b5005e1ae2011ce3f003a3bb41ff8ee90042008c6e280391a9a0f5404c4039801a3bac009803902b63bba01cc3d3014d008e71f801d1dda003c74b8c85185e1f540d18420803b0ffc0068eeb001e3a5c20284011b8a3b9c0278bc909e6068c73b801d01c63b7a00ec1b91dd2003c74b800d1dd6007485e8399051a3bc40e285b7089e3bd414a8ede803b06e40038dff001a3bac774843f00be003c74b801310d212ac777871d03dd003e0068eeb001e10fc774400f803a3bbc00784511a9a00e401180af1b8900e600e8eef001e11446a6803b003a3bbc025800f801e3b940db801d1dde0034775808b000e37fc01c8d4d0062036406b80528073003c7728039008a035c0078ee5036e0034775808b0042457c39890b10dc201646e2804300ce060c051826b05663b7a033c1b7001a3bac04587310dc2004c0404059836e001c6ff8013031a0202029c05920ba10ba022c05f1dd100e606f8ede801f3bc4010800f0a6e3bd2007c00f1de207440108053088e17e476d829b001a3bac2d98ee71de63ba45a0857d0bc9003e0298045003a3bbc22880d9000e37fc0188ef103a2008402984470bf20074777842f0d2e43bc0078dc5031a024401c80da801f1a5c83d86950df6001c6ff803103a2008422385f91db6003477580130faa30bc29b826b03063bd412d800f022d014e00e845f1ddd0076778801d0001008e0038dff031a004200ecee9001a3bac0038dff074e007401184a9096a47ac03a8e3e803b0e9c0068eeb1dd20d1c21f805f000e37fc009802107a60f5c7768d4d1de603840188071003a1a54848839f071a14dc77281b7254e3b6c40681cb039e39dc71f81852459008e1d3800d1dd63ba421f805f0116001c6ff801300423b9c011844707b2353477980d9181a45b41c68695084e1cc414680cd0396073c73b8e3f030a01da011cee7001a3bac776840101c23ba477980231cee072c1b8875921a206fc89b838c80473bb407080071bfe004c011818501ee00fc3ab4023801a3bac2008370801b00346e280831d2e001c6ff818d0022019c773803f00a6004c03e83ff17ea35347ce8022815f0e9c833400d9dd2020c74b80d108363bb40038dff00ce3b9c009800d1cee021c07b81b3030a034c77880af00420a3406681d11dca035e1498ede81a710ec02f80e1007e0b62006cef1015e034420d8eed00ce3b9c1d4843b01063a5c0708053002600840e580cd051a08b425484b51c7e06d400640d187f202be2258ef080eb3f748a5406780a603440578dc480a73bc426580071bfe3bbc0338dc5224e107c773848b007e106c77683bd07fe01d473b80f70026008402980a3030622d4360873906d6157c5fb800700ce3714893841f1dce00846ff80751cee03dc1ff841b1dda014c051818300263bbc45a803f077a122c360873906ca0cfc0fc4053800e37fc77780130086014a03ac0751dda3bbc0338dc51de235240cc845c80eb019c6e28ef10836072c88280270301019e77883bb01063a5c0038dff031a004403386bd00e9019e372806681073bc42258fd88073004402280130f5a3b7c13582711e0e3b6a008ceed01ae001c6ff80370026020c77780391dce0ef42458bcf02be1a9400880f08073020c7778eed000e37fc01b8ee9076210ec069803881073ba477680071bfe00dc21d80831dce10341d480388107046c01083d70105046e77680071bfe00dc0098d4d17ca3b9c198802301a70ffc2028eeb0d4e3bc2068c021083e30541a4817b21b502be1a480af074e0f5c1e98ee91a9a3bb406e801d0eb2034a057c0af1dda111420c807d0f8e3a5a057c0af01a23532057c0d7015e3ba40038dff006e0d2400980710d3e1d6c069c43b1de20abc88240d18042020a057c4531dd20ec42308330814f008404cd1ab1de101f6222802100fa02646a6407d9dd2001c6ff80a70d2a1a6c84886e700fa060c0c68e3d1b8901f6009807d1dce3bcc5a08ef5084e020203ec445004201f2053c0d9000e37fc0188ee900260b1c038409987b211ba03ac0071bfe061407b80131dde22d403a40679dbe06cc00980668103019c76f40758a663b9a033c0df03b1014e6a68c070d2e41ec08d404b87863bca022cfb91a9900ee7dc8ee68047317c0688be2800f) (ReplayFast.packedGroup 6 0x3868ab85130c4a18742a18f810d263a0c2ef85dd01c20c9c39886e1104a47d40b585b10a1503c6323861d098e0f14000871b11da47d480d88ba807f170c08086250c3a1e343af915701e2245428987490002011c1d3924911aa047c23589111f02099474183d11bae038401f83a281e3170c323861d06361d2400f851300ae0e444a540e3918e26c447940df84120a2a023c0df01e22394071804711be01ac07bd00b060a0a0c90340df81e2239406f804711be235c06387bb01eb02bc03540f1a092038c06f804711be187c303863b0c7a402c46d88d111ae171428e820511a5038e02388df01ea038c023830b0caa132c14340e3800203c4071830b11c903c602388df01e203d600a88e481e3002432c40e3808e005446f40df808e237c32f800101be236400480e311ca03d481287bb0f1a01a445c831d11a501a64b7871108d2049c162806881c7000406f88d9001249ca06fc047090e03c407a88e501be0c2c32a86070c1a402c26581ba81bf038c02388df000203c407a88e50a0a236c24382450cc2173c24380df099245ca07ac04705de237a078c4870cc2197c02388df01e2239431280f511ae091413a824911b6131c81287bb0f1a1244087823d127503d607a80e381c6233a07ac0f111ca011c46f806b015e1eec3d1878d0c4a197c469831d1172088447140f1890e197c02388df083a0184933830b11b62344470826308e61524469831b063a0ae446788b90cb6086c1008245035a0b32023c005008d03b60f58000808f011c07683bf0002020c61a40ed91ca31743dd804711ca187420580571172233c4d888e2808f23940238231003e239446b80ed0816233a076c8e50b9233ac071c31b11a5011e0718001008e0de423388db001e0f92071c4fb0a020de4233800f07bd011e47284a9077e1fb43f483a701c6007c02383ff1c92238408086290c921f0c3c2853f21761c342f185e122ea14f2023c8e501c618a425483bf008e0d4c63680de808f239406188d70952038c27d8629077e040432487bb0ebe037c1f08171008e37947e1840d08da3e12071c00906fa040446e881508a60f6a06fc8d9003e11cc65940058b960c2c002841481bb145c2c640498752012206dc1130451036629482a281af156c44640d588aa0d5a069c48309810016334800481a3085417140cf89d60d32062c1571a9900ae18d802a815f04ec81240ad83921cba053c5f1027a17da01dc75f22ae00ea051c5c119a902662ce8c050e9a1612049c323183d02468ed83052052000406082831202047478782e31aae02dc638408187ee010a03dcb27123a04bc563404f809e29aa03bd1332219002627a84ef00122524263807700f614a408f812712ae0d9c30f895111f2171c0be831b123901ee00484f500f6020447c85c312b9020603d84f500120a5c4ab85bf12b901ee00484f5119a13bc4a48081052e255c30f807b12a1020600484f504f6233427789490c5e131c47c831f0102020c4ab861f116e219c8744083824204a417184d6810313d400488cd09de25244a8852f00f6187c4ab91df09ae08dc174907100b201c46f0407b9366247203bc4f500120d4c1bb849b06fa0f4c26d893512ae14742e28077119a0a9416988f912ba080418f854b06b501de1e982a512de0df41bb849b06fe125c1c2817f08990026080807700f613bc0044077898e193c3dd807709de020446489171286455c8f1894a8103225c03dc07709de131c03d89431206172c8ef862b0c1e138c32484530f861e14040407b80ee131c31486490f861e1403d85cb23be183c2718453010319ac288853c80f718a432487b91f2e241c654891680ef01ac44b807707da0f9c263864f0f861e143dd915709de01ec040894711963e3415440818c9e07d43e0407b8c9e1eec3c6807b00fb385410091da80f7232c47b851f10ed01de26384ef0722193c3e187850f76455c3c68003040238544a389331196031c359894e80eb4864827828480e312744ae40678e2a15ca031c5c30e45016649a92231199014e1c68d62809f0e2c57d404b8c7e260c27791f8808b040435d4043843e001a004c00123ee0c1400491de807b0d4c215403b88ea08ea01cc5ad0b06479c3a1403187ee001a017c30523ee0cf40cf835c805715442ec8020803b0c1400e832a8047172c81887b48043170c12a82b90625007601082c10026003c00e40218042154c00981ed0efe003c05886ee8043004c0078821003b02c40154013a1d61c3c87685cb070200740098143027e1fea009c01d00261c3c2ab90ed21d6003c6a091a705da06f200ec00f00261c3c2ab90ed04663502009c0c30a0a004c4fa90eb0cea003c875870f07c6031465c40138cda030c2828a3309ae28fc29086210e1e296487680410a8e004c18f806312e5004e2ec8a330b82312c12a8a18801f003c875870f07020f5c30b8d5f05ea1fea008cf2d1e61003e06782c1008e3f0c076918c801b25745c7811313bd001e0068011001e3a5c0e080071649004600391f6801b3ba40078e97004238fc011800d09563bc47778fb7030605c46e28bf5002100367788ee9001a3bac1a3843f1c7e007401883a5005e1b1487790a10af6008c0078e970042071401c880d1db600ec01e8ee50026352473b4013801e3a5c0038dff00260c443698dc50086132c77d403d889e))) (q (q (ReplayFast.packedGroup 6 0x21c47c80010046011c015804121da4744100893f12ba18847b383870232242c04888cc8057000404380851e0e257401d802311f20c6c03889350b920e1c2a8802b0bb2312c48583051939021601d84d724b20212043c07100020844415823921d6305460740718002008c4a8830312ae187c0438071022e24fc47c847512ba03dc18d854b070e242c3188721247d021e000830312a22334043871b0116242c04491da81170c54011408985760c1432182d112f1021e4a88023119a05ac28c831d129240f43bd8727228e242c18291f7113a14bc7404085927e43ac00983531292042c112403b84f601c400f400b8076002c3c08c4680e3049c0388085000101c60008057005a01c2042c009020d00b64b78711058a00b203bc55f00e323e402c831b0045016601f8047126a14744ab895d0a9616fc30f880f0e761cfc3c887510f42401c03b893f010a23e4101918f06b624b41a98361001211a44a88071119a01647d680a31a42104c23d825104a6059c06a408592ae257449a8077127e16fc30f851d0e7e401c0538949192a254203bc51d0b7e187c39d8791008e16ec101808d11f100b60168c3b041202ea01fc077010e00fc0808089010a3974430403f810e01dc07e803f0d321fd201fc08700ee344c03b8647007e201419180ea8113021c07a8076810f022c3dd871f00ee02140358861027e21ea042c087010a022418291f7018237248a48e7881fb03f403b408b80ee1eec04580fd82760004141840b23b647dc106826101fa3c1c73e408b80ee102c8ab871f0e0a021c04581411a4221e20a0c0770002030c1008141027e210a0a0c087010a022418d831704f20ae42e48d0110a504fe0438089063104862648f7281d7021c0458fa51a41024e7838267057a0b4a03bc0931026024c4588513010e022c04280011a421dec36f8077115603ac44f804b0b322134411831f03ae0642075c0931162021c0458d210ef21f8c3ba87610a2611d426f848f021e47dc4378c9b110901de04988b1010e022c69091570f021dd43b584d508ee01dc317914d015612bc4378823029a0c149008c45113d024e93984c700020c2c20e926720620fdc27a819301d6007c04981210c6604fc41d804310bd04fe043808b08ee01dc1cd915510ae05346224093810e201440080930fe9048642d8043106d03ae4178043109d02e62978f4c80a340a4818804105a203ac1908334807304840358897007201ac05787bb0f1a04ec09080b90b8e09ac2af861d000608047a3856b06a600048fb83050576484409f8051040d04fe4598f7d137d00e6035813b05ae189409080b90b8e09ac2af813f23b600048fb830505060aec1009211042e0e9c38d8f471f4e081c00381e107de273c300854d10ba00e41aa413f80d6225c090c06b04d6157c8ed91f7060a0804908810f057604ec090801f0b8e189405787231f4e3d1c3dd831b0c021d7c4ca848f040e2c62090c01f0b8e09ac2af806b0276190c8ed91f705060804908810f042e07cc0908f47063611ac3278efd0f7618043af848f0b262c62090c13b003e171c39140b983060052012c4c7004a0064090836306fa02e2077c18f0db240f2069c5ab03b9029e000804b854a16640698c2f181e034c2cc8c2f00aa03bc8b880a700963d7c39540a78cd2029c67d40ef841209bc069cc130b42034c27782cb246a240417f80ef07b9034e60986690f9a1c6c2d084ef051619ec5e583dc80ab11f432182bb02b2476c000871b09de01441b680d30c1e1ec41fd80790282190c823868500aa190c09f414180aa190c67b813f827e056c175920481a7476c15d815900020144321847d03e213bc25c8cf7027e01541b68fd70e56050429a405189de190c23e8c130b42199c02881f102be122425d80d31fc23d7c5e083dc82bf13bc23e8cf70e56224409f81411fae14d20aec18706d21aea0adc15b06923f420adc0b120e601e20acc2bb196a0aec16481cd20c5055e49a895d230e25420a7c38106de1a242a980d701f1050e5c384df12a102fe03585ee817b02f405f846d235101a60a184c70202191c113806903be462c172840b07de0f142e1827680d3077c2df8227098e0404491814f204a1eec3c68068829f16fc0a181010e460fbc18e83588287191c289894080730a7c01c413d94ca01ac535411b89aa4232071c001074e3242011c023023600fc07186390c7618f4328891911f6011c10f83f71e160aac1618e52826f0c0c00041319e8a000208dd273007d02ee00480ba8047008c01f8047000207ac00489170b3a1ca448c40238262244408d89170992007c48d80010606243c2e08023123217644138225080209a2011c023007d04c601f841d1225046e023859d123200fc31c80e3a09200fa070c2bb060a476c320838505a2471201fc91d1236046c2df85c10262038c01f81010496038209ac24f108904c6476840b1261046e071878d0202046c70a820123b601aa08dc0e3007e0404070811b01c6455c080861d081624c4812851d0f721d247cb891712960fac819830d1a41046e071861d0816045c464882d23ea245a08bc00108ce03c61838f8281c718940808e1e807f18742e180f106361d24289826b01c609ac01f40f18c3a26c4135803f1179038647988e901c21eec3ee80af1936239a070c5130fde1fc407080f111dd) (ReplayFast.packedGroup 6 0x34bc00a831b05f9015e6988b73019e2e2c0b98ab7002a011418d8b34808b11d428d840680872bfc1918b3a8077047c0004037948e01ac521403188ce00c40b8828880630ddc1ef402d809611f439740218b9e05bc00ac001002a141400a8005005a0054030830b24ce0fdc018802115d629040218050806300549338047120a03f44a640218a5e00844ff8af50b3a3d32010c52f004100b6297894b17220054030830b15e600863be8e00802b00b4018802100d615ec05787bb0f1a04ec8ed8201007600bc00a4031804200b403580bb004200b4035855f0506476c10b81f30062190414191db016e164a018c021005a00e4556402d805a00dc0108101204a1eec018861d002a067443f8045155e42145b6831b1a8501160188015004206740618f071056172c0c1804513da015c2598215041a2a6c5e080f908f21aec5318aa51d8601dc556404584aa018c6558c38806f00b40108101204a1f043cd8031002a060c5968a11033a20ac02b84b301862c5488e820d01a22f0423c811d0d762c7c8fb807715821614595403188160082016cb29004200540398ba480430084836802d15622cbc18d8031174e2934101802116de171430f873b0f221a8c5d682551946308c2048278805b00b401b8041149a005402281fb228501162e7826d012e450c7e189091a8100b605d8af700622e9c0108b6f005a2e1c1af8201008a1e2c6118bac808b221c597402d965e00540538b97008a2bdc15c8001082e00b2022c897002900de5978a4d00422dbc0188ba70b8a00542ce803704021e5c3c5901707ea2bdc44b8a4d165e00845b78031174e17142ce803704021e5c3c5901707ea2bdc2a48b8723ee043c0a18298806f293401b878b202e0fd48ed8af6806f00c45d38a4d0b3a00845b7801505ee00044b78b868063005411c802120da172c55883a1002a2cbc18d80310082154c79e90ed0846019c0ce805706de2e1c5d6862104aa3d9c3aa8af70ec6190450f86f301aa1ff41e4847080632ac4597831b004241b41d0801500ae2e1c31081471759008600a8021026a2e9a010cb2f00622bdc00a8bad0a96045c558831b0042175c09840318abe173400a852b0cd610440188ab10142303c078909d08ce118c183818b00f2471c01b815c806300542958bad0b9a19ac597825501820c1464f401581be000400a8031061649cc27a81bb0c1a4122018c0150616132a00ac00101be00540188ba713ae187c7fd804516de1714063873b0f021e4407f80d7170e02345d640ff802a01145b780df174e187c52689d71562080c08c8b2f04aa2eb206bc04b01ae2e5a06fc0ff0416000400280ff042200544eb8b870026008c06f8b9681ff000400a800513ae005c5c38621156203dc5b78703011e14b47fd85cb02422e5c009800f20e21b1c33540f78b9619b42338e4906f20dcc43a83fc802b0054022c5cd1776000200ac20f002a00c449740158002005407b86250006085410682610cba191c4158bc1008a14b40418c35004a1d1c2714045808a32da00ac40b017600545798b29064600045468b9100962e0c26e884a806303fc082831d1422041c59780610062499c21a8ac0820f041418e80ff002a2ca2082c0ff13a6041400a89d6820b25ac07f80610062499c4c9821f13a903fe07f840b0422041418e8a7f13ad041653f8b2e81ff03fc0fe898081ff0c6c18f89a281fb087c018406382020c6c03140f98002030c068811d23ed01ce07c807d00e62aac07e802f15e503f608086250c961ee480b82b9064633d416f85d7056208642c8402f8b9e00ba039cb690b820404312864b0f761c7c18d80730e462bcc44b888a81f301f408086250c961eec38f800108ce173407c809f10fe03f412a807315e6402c18280c1240a1bca07ec0f1155503e6000846700fa040407c85c306062aac05d8f83020a2bca07cc1010c4a192c3dd8001060618744e9896123e901f603586250202192c3dd878d00f903de14e83e90b8e2a3a07ac017000103ce44983ce81d70d7c0a2400b89be002a06fc1130501035e0558022817311d417c83d0814b23d42e189548037139c768801b014a037a00cc001003208448a14019a3b20a942248213003220ac2e98133054e340405281690cd614b48e785ea80a302e40288a45206200c4185824300e214bc6b440b980a20c2c05c4051808201445cc80d70002251408f81010d0e273a06bc04116fa137462e87bb0ebe035c8fb810f19c22e4a06bcaef173a01045be80511732102c5538f6716450146020806b0abe0c1402891da81ab053c80c40bb860a132a01fc03f0ced02b601f8256814700fc8594091807e417a045cb79152e095458840898aa639b41b783810d1219042a980d717ce287c058856f14ae03fc16740878c860aec05b80ac810b45ac169407781f2154c10b4071920229fa02cc9db062a2cd201dce1517522abc6028a4a80630c2c9338030806f0d442cb402b9406291409788550c06456200bc08306fa047c14b855f074e30d42978ffb0296083410a84c3002e12b43349071239e010431691df04c20ba40798b13218600ac78685d7029233e2015c03f17fa30746498cd719d2125401b805d043a0d0c2048676804701c4015895700ee00ac4ab80710046132c4ae830523b2152c48585d700b218c41db87e1061e055a015c071126a)) (q (ReplayFast.packedGroup 6 0x29e0018494814b000c11f40a380063de2050c0030291027e00184fc813b000c698409b8006430a04bc0031f4502560018b808123000c578408f80062c9a046c00315c1020e0018a968103000c4b9407d8006270a03cc003131101ce0018ae880df000c551406d80062c42035c00314f901a60018ac680cf000c58e4065800629aa031c0031355017e0018a18808b000c519404380062aa201fc003148d00ee00189f48073000c4e8403780062662017c003147d009e00189cc801b000c00680190016009c4ef802d11362e3c9328b7906be00540178aff0086008c26f8138804f000c59d8015001a0c5405d8afe801b000c55e8b3b0636000401389df004600dc00b8b8f06ea0034310813716f2430c04781d7191900de001802713be29640008b3b157a002c1018037008230143c58795202e1c241fa8aff23b60a0c8fb8305018202dc1c2812b213e2404003803116f2023c0378dc902ee341201bc027006e476c14191f7060a0aec32080b7070a16540959207236d00de0018aff004e277c59d83150029009e0018023004e04dc86180030002008c0138017171e2af459d831b24fa2de431080450029009e0018a5900022af459d831b001634bc30f8203004e2de40198b8f007625ba019c51d09be03aa013c003000200c42e68015170a2e3c93e82fc803b009c06887bc8013090c6b340038006002400080c306fa0054415808317821684034815107bd0026001801d0012191c061802900d2040427d858080531dfc0f682c080130024001840b004b000443f80648013007400181010012030c100882100323c1c81287b91f2e009401480330bb2347a019c01f0c4a04040198dcf158a0bcc10f806d049900ce080831b107e17247618ade805304040148a691d8629ea014d0250f821e6c01b8029006500de2c28a5a805340943dd87a3002a0fac1f94025804a2a7c55c80811525009600f8101004a0bcc18d82bf1632020458640258b3e15c200ec0030202191c00e80008007000401b80250052000c01c810100622dc47cc8722806f00a4001803911f9009600180250052007c01c810111fa1c8a012c029000616e42768025002900a62e780030002008668091d924a2006a001c003005e017405f8c5d0f723e5c01040038072040400083a7006e000c2de865d16e200a40f380a51f5e0ffc0188467013e18ac15c84eb1f26005430984ed05b61eec3dc868f022a044423a875f202e043c246920905a60d1410b81e1007d000e01b89210002040402f80030b9a119c04f900b1f861aea02fc037124200043238039020200245e0803b003e17bc3918c5d019223543e0879b00be1aec8058063059614244618f630655018e0008037007624845e087bd070a040493c84bf00c60f7c66681a703b61fe44544063a19a040a02fc0390c8e017c18d813d1d862aca02fcac30b0a2cc201dc3850a52049c01884bc806f225c3238039020200242f791db060a484448081a109f63c72014cb330b8629da012c4dd18ba1f0c3c287bb22ae1d7c07440098012017c205803b121a0004018803b1106040406186470e4640943e1808301a21e1461a8025008e40dc450400980be00e45098009007225b40008031145a14743128647008e13ac34c834f0f8600a43c280bb009602ac01b4009800200c401c8a1300ce16640048a43016a225c500405f8072007c035805f12da284c51c806309ba189480787c30f0a1eec8ab875f0b9a01ca031c4dd0c4a403c3dc8f9700c633ac010802880c7189480787b91f2e00e418d802113dd017e02f8a0d09ba31743e187850f76455c3af806b00c601e45058081142d017e03580630816017c18d89e900fa279c4f98081a1be005203ec4dd18ba1f0c3c287bb22ae1d7c03cc5d100e702e400a405f8186083402f840b0002007c039892f01ca034426e802702f2005461488af0806212c18289bb146101ce43f800080c7102c00f896312be018c4b8406b8072060c035890d063a102c509406b8306007c01c806b14262834000840b09ba33ac4f185c901ee282a035c06b09ba31743dd9157056a0052035c01f007228e420589e900c628f2032c0f70001017e10a80c280bb00b444d403980d602ec01c806b0abe000403e813b14f6017455088970062261c5b891f31529017603591f7021e189403e80150d1e23da02dc5291876049c25f405980b621ac45387b7110100b60168665051605c40168665050a2424145809d088609ac37a80b10dda1bc402e8291192e078c02c809521f243dc048825902e9016619984f300f21b0c1fc9127220244bc21b8090805b00b402bc66702da0cec0b881aa805b02c404d86bf00f21bfc02f826b0dea0a4c880802d07f2449c21b85b5014500b633380a11f9e399c16580648017008c59a80150016276c0b580810002016406d8afb1716190c8fb830523b60a0c016889d1891002e00a8001010216645c58515166a015c005807281032cd45cd808115f647dc1828283004602344ed889701e60582046c10f002a060c28c831d02d6227474080ef1eba15b47e18e2902a634aa040cb3505720c8c5cd8855004501de16b8081008101ce5c5801517622dcc06e87790fc6326c0178afa80cf049c23487f31f42088c0d484db102d015e5c5805713b6018606d801480af015c0678b8b0a3605cc55b85cd166a) (q (ReplayFast.packedGroup 6 0x402c93c8d691e6a00d47518e5101c5001e001800b001a08d4003800100121414007800d00220024023805109aa00aa008c00b0af608d4029800b0af608d400480110af6002c06585ea8017000c19b82ad24961074933800b008e014c50a8a0310360142005c3372496002c6a5400f9e62090478d400d9c16000a005c0710005002619083368007000c02480010062005c005861f0012476c18292010402011400c80e1013a48440508041000e18b42a4800d0afe33e2006c0a1008a08ba004c0190002000c00780130142005c018809d0016187c011800d0011004e0018017006225bc06c8711058a016a007c0030002005c00c83b2801b011400180490eaa1e1405580b50029002600180490071000e0128003001a002416a810f001e00bc1c4805d007d003e006810b000200648ed82cd0966002c00680230efa13ec7278ecf00f6013c101881b00850026001800d0002006400788c3003a004c0048433096628ec01184fb120203147278d671e96090c04f40098006004c006801f003200940b98009007600fc0fb831b00bd0026001800f1186001c009800d09f62404004832a80270034085400f801a042c006801f00320094009806f005e0254007817303ee0c6c0334013a3ee043c006801f0032009402e8043011e0c6c051879c801f000400691f70b960834068808901f62c4c01184fb12020cac00480c4801b00340008019001e476c8fb82830576484432189012012091c17d80b103e60cb40438f63144602f474e400f80260b3400784c70479004e006800b0032007c00080250f7a006c05081bb056e0bc40ff874f0082004c026862d07fe119c00a916503d2009a00dc9010162230c805801305e2249c7b140138032008c006800b0402004c012807700e6019401980688027006401d805f0636006a007c00d0016008c16682d50c260bc408783f7001e248480581231f86004c03a802e802701042a482d5021e01dc6a2807305320232007c00f00ee01cc0308036801f00bc0308080801b00040078303002602c465b84b301a20b3c08e852c8007000c1828073005e00640378001003e0084033802d063600f4096802902e6376400640298966004c06882cb00521214086804102ca0fd46679146807b0ae431882e10e2e1c7c0c4800c80430c140398023012a206c03340038c42008c18280190a3601640898003004201e40064021801a008c26f8059021e000400c80210b9a402c2338303002a415402b800b0402007403f803d1cad008600c8059021e024c0008021002a415402b8063003a01fc059808a8043006428d862100020094010800b096600540258041104e18b42ec83eb19f201b418d80828043016408780190a361884182855f0042080402782d3056e0bc402085d900d637641918055007500860118019060a0094042804100d601f40578021007501ae034806b0132017a042c55f060a0064490802309be01640878001004a18fc17882d308822f041ef8453010a01f4036835f1cae0052042c0af00ca18c4084801480fb146c3108dd900670c6c019808c80c7415402b86f280070c148c8802300b2137c28d862100320094001806300ca01a4048831b08e61d2445b876922a1018e3108019004a018c021808f063608ac00a406389be146c239838f103604bc8fe900105420ca408d87690ede1dac21e875f22ae1b3c3c18163015a1b543568014807300dc01c881b00c5016601184df00b20c2400a4079806e01e46ec806280b3075400a80190046137c28d8305004a11d402c8ce30f3a114c3ae80a1200e24845f48165072e17da03ac0150082338c3ae8f971ee2003202ac21f04b90096012801901350096012800b0b7e0032012c0190049012e8b190ed0aa60f2c29840498002005c024807500920154178804b05a60e144c1404989e2012c277901b014213c4277901b008a002c020861f0062012c04e8055010a080402786630e5a1d5436f87870f1e1e14024858909de406c025803109e2025c26d807d05a5025e277901b009600c42788ca700fb008c087807c809313c4277901b008a18b40258031090e12a41a98ca700460054087807d0406087c03c80a507061504024819480fb011403e8080810b13c401184ef2036011400580410a9200c4025809d05ba13c4277901b008a002c02085490c3e00c4025809d194e043c331822f0dbe16746c5807d814e02a203ac4ef00aa11f41bd405580aa03b405b80558c86015423e80750252476c39782cb072901d6321805508fa0aec00091710b42199c042401783d6005a02ec51b0f51016628a834a808b025c02c801e805b01cc191806680431674147401980020064006401b808a00bc2e28032803334048ec80190b9e17dc2e7846523820cec00d825f01cd006e016866b0b56068c3f58cfa80330064005854b0b9e006c15291d91a02494422984650bae17a4066802100ba16ac19086b70fae01f431f84c50c2a01d42c9407d802a007c8c880a3134e055428740218b9e008200dc5cf24a247642f482a508ca0334680832f01a6006a013c07d0a4e01cc013831500cd01f603e808d062a01b202cc0310001000e001805880ef000c03b400b8006002a05bc00301e902d600181248117000c04540178006005a011c0030045013e001804e80f7000c03d40af80060f1a020c0030081) (ReplayFast.packedGroup 1 0x60c2c00190310006002c0008007000a141470586590caa3cec27a86070c1a032c5f98a7f017a132c48080cd003a06ec0d881c30306)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32267 : (runProg 6 (evenMask 217) (s32267,get4 s32267 0) p32267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3981 := (m.poolC true [11, 21] [2] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [57] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 46] [57] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h47 h48 h63 h64 h69 h76 h84 h88 h90 h93 h94 h96 h99 h109 h112 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32267 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4015 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R Z5096 u84 84),Z864,Z864⟩,⟨Z1925,(R Z6096 u116 116),Z1925,Z1925⟩,⟨(R u57 Z2945 57),Z7103,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4413 u93 93),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1121,Z5248,Z1121,Z1121⟩,⟨(R u121 Z2119 121),Z6404,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3322,(R (R Z7359 u28 28) u47 47),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R Z4803 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1392,(R Z5522 u93 93),Z1392,Z1392⟩,⟨(R (R Z2294 u76 76) u112 112),Z6715,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3524,(R (R Z7616 u99 99) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z4929 u109 109),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z1754,Z5759,Z1754,Z1754⟩,⟨Z2623,Z6870,Z2623,Z2623⟩,⟨Z3759,(R Z7837 u47 47),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4103,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z928,(R Z5132 u84 84),Z928,Z928⟩,⟨Z1960,Z6168,Z1960,Z1960⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7166,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z293,Z4602,Z293,Z293⟩,⟨(R u7 Z1149 7),(R Z5273 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2185 u122 122),Z6460,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3372,(R Z7449 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u90 Z476 90),(R Z4839 u76 76),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1553,(R Z5553 u93 93),Z1553,Z1553⟩,⟨(R u62 Z2365 62),Z6759,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3593,(R Z7708 u88 88),Z3593,Z3593⟩⟩,⟨⟨Z691,(R Z4970 u93 93),Z691,Z691⟩,⟨Z1789,(R Z5812 u117 117),Z1789,Z1789⟩,⟨Z2675,Z6895,Z2675,Z2675⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4182 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z977,(R (R Z5157 u84 84) u109 109),Z977,Z977⟩,⟨(R u7 Z1993 7),Z6240,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R Z7220 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4740 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R (R Z5423 u93 93) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2239 u99 99),(R (R Z6560 u28 28) u47 47),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3420,Z7497,Z3420,Z3420⟩⟩,⟨⟨Z538,(R (R Z4868 u76 76) u109 109),Z538,Z538⟩,⟨(R u1 Z1663 1),Z5663,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u48 (R Z2478 u47 47) 48) u64 64),Z6793,(R (R u48 (R Z2478 u47 47) 48) u64 64),(R (R u48 (R Z2478 u47 47) 48) u64 64)⟩,⟨Z3647,(R (R Z7753 u28 28) u99 99),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z736 71),(R Z5008 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1831,Z5968,Z1831,Z1831⟩,⟨(R u62 Z2780 62),Z6955,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4347,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1070 u69 69) u93 93),Z5212,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨Z2057,Z6304,Z2057,Z2057⟩,⟨(R u62 Z3193 62),(R (R Z7275 u47 47) u99 99),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4763 u76 76) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1364 u28 28),Z5462,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2256,(R (R Z6644 u47 47) u99 99),Z2256,Z2256⟩,⟨Z3469,(R Z7584 u88 88),Z3469,Z3469⟩⟩,⟨⟨(R Z569 u28 28),(R Z4906 u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1731,Z5712,Z1731,Z1731⟩,⟨Z2576,(R Z6840 u28 28),Z2576,Z2576⟩,⟨Z3710,(R Z7798 u99 99),Z3710,Z3710⟩⟩,⟨⟨Z811,(R Z5058 u84 84),Z811,Z811⟩,⟨(R (R Z1868 u99 99) u116 116),Z6032,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u63 Z2842 63),(R Z7024 u47 47),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4030 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 Z895 90),(R (R Z5103 u84 84) u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1931,Z6112,Z1931,Z1931⟩,⟨(R u121 Z2955 121),(R (R Z7134 u28 28) u47 47),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4474,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),Z5256,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2145,Z6420,Z2145,Z2145⟩,⟨Z3326,(R Z7378 u99 99),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4809 u76 76) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1427 96),(R (R Z5534 u93 93) u109 109),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R Z2318 u47 47) u61 61),Z6727,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨Z3534,(R Z7628 u116 116),Z3534,Z3534⟩⟩,⟨⟨Z655,Z4935,Z655,Z655⟩,⟨Z1758,(R Z5775 u117 117),Z1758,Z1758⟩,⟨Z2652,(R Z6879 u116 116),Z2652,Z2652⟩,⟨Z3764,(R (R Z7849 u47 47) u116 116),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4130 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R Z5138 u84 84),Z943,Z943⟩,⟨Z1969,Z6184,Z1969,Z1969⟩,⟨(R u57 Z3021 57),(R Z7178 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z297 u69 69),Z4614,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1172 71),Z5283,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2189,(R Z6484 u47 47),Z2189,Z2189⟩,⟨Z3378,(R Z7461 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u90 Z486 90),(R Z4844 u76 76),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u63 Z1572 63),(R (R Z5560 u93 93) u109 109),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u126 Z2393 126),Z6764,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3609,(R (R Z7727 u47 47) u88 88),Z3609,Z3609⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4975 u93 93) u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1819,(R (R Z5828 u109 109) u117 117),Z1819,Z1819⟩,⟨Z2682,(R Z6899 u116 116),Z2682,Z2682⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4210,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R (R Z5167 u84 84) u109 109),Z986,Z986⟩,⟨(R u71 Z2013 71),(R Z6256 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3092 u64 64),(R Z7249 u28 28),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4745 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1322 90),Z5443,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u48 Z2243 48),Z6580,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3427,(R (R Z7512 u28 28) u88 88),Z3427,Z3427⟩⟩,⟨⟨(R Z544 u76 76),(R Z4874 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u65 Z1692 65),(R Z5668 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R Z6804 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R (R Z7763 u28 28) u47 47),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z745 71),Z5016,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1835,Z5984,Z1835,Z1835⟩,⟨(R u62 Z2792 62),(R Z6972 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3868⟩⟩,⟨⟨⟨Z156,(R Z4355 u117 117),Z156,Z156⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5218 u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨Z2069,Z6328,Z2069,Z2069⟩,⟨(R u126 Z3207 126),(R Z7287 u47 47),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4770 u76 76) u93 93),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1372,Z5471,Z1372,Z1372⟩,⟨(R u48 Z2260 48),(R Z6661 u47 47),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3488,(R (R Z7590 u28 28) u99 99),Z3488,Z3488⟩⟩,⟨⟨Z605,(R Z4911 u84 84),Z605,Z605⟩,⟨Z1736,(R Z5726 u109 109),Z1736,Z1736⟩,⟨Z2585,(R (R Z6845 u28 28) u47 47),Z2585,Z2585⟩,⟨Z3718,Z7808,Z3718,Z3718⟩⟩,⟨⟨(R u1 Z828 1),(R Z5063 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1874,Z6052,Z1874,Z1874⟩,⟨(R u120 Z2858 120),Z7048,(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z3977 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4042 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u90 Z908 90),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1946,(R Z6128 u88 88),Z1946,Z1946⟩,⟨(R u121 Z2959 121),Z7147,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z268,Z4495,Z268,Z268⟩,⟨(R u7 Z1135 7),Z5262,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2161,Z6436,Z2161,Z2161⟩,⟨Z3339,Z7398,Z3339,Z3339⟩⟩,⟨⟨Z444,(R (R Z4816 u76 76) u93 93),Z444,Z444⟩,⟨Z1461,(R Z5540 u93 93),Z1461,Z1461⟩,⟨Z2348,Z6744,Z2348,Z2348⟩,⟨Z3550,(R Z7639 u88 88),Z3550,Z3550⟩⟩,⟨⟨Z676,Z4956,Z676,Z676⟩,⟨Z1762,(R Z5790 u109 109),Z1762,Z1762⟩,⟨(R (R Z2662 u99 99) u116 116),Z6887,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4142 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R Z5144 u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1974,Z6200,Z1974,Z1974⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7193,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4643 u109 109),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1205 u56 56),(R Z5290 u109 109),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2219,(R Z6500 u88 88),Z2219,Z2219⟩,⟨Z3385,(R Z7470 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z509,(R Z4853 u76 76),Z509,Z509⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5572 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2449 u109 109) u112 112),Z6780,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3620,(R (R Z7739 u28 28) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z705,(R Z4994 u109 109),Z705,Z705⟩,⟨Z1823,(R Z5858 u117 117),Z1823,Z1823⟩,⟨Z2722,Z6912,Z2722,Z2722⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4322,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1027,(R (R Z5179 u84 84) u117 117),Z1027,Z1027⟩,⟨(R Z2024 u99 99),Z6272,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨Z3107,(R (R Z7254 u28 28) u47 47),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4753 u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5448,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u48 Z2247 48),Z6600,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3443,(R (R Z7529 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z550,(R (R Z4881 u76 76) u109 109),Z550,Z550⟩,⟨(R u65 Z1704 65),(R Z5685 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2518 57),Z6813,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,(R Z7769 u99 99),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z751 71),Z5027,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1844,Z6000,Z1844,Z1844⟩,⟨(R u126 Z2815 126),(R (R Z6990 u88 88) u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3876⟩⟩,⟨⟨⟨Z163,(R Z4377 u93 93),Z163,Z163⟩,⟨Z1079,(R Z5225 u93 93),Z1079,Z1079⟩,⟨Z2083,Z6348,Z2083,Z2083⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7300 u99 99),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z386 u88 88),(R Z4775 u76 76),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨Z1378,Z5479,Z1378,Z1378⟩,⟨Z2271,(R Z6680 u47 47),Z2271,Z2271⟩,⟨Z3501,(R (R Z7594 u28 28) u47 47),Z3501,Z3501⟩⟩,⟨⟨Z618,(R (R Z4917 u84 84) u117 117),Z618,Z618⟩,⟨Z1743,(R Z5739 u117 117),Z1743,Z1743⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6856 u99 99),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3733,(R Z7823 u99 99),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z845 65),(R Z5068 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,(R Z6064 u28 28),Z1894,Z1894⟩,⟨(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),Z7063,(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2926 u88 88) u116 116) 120) u128 128)⟩,(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4074,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5113 u84 84) u93 93),Z917,Z917⟩,⟨Z1951,Z6148,Z1951,Z1951⟩,⟨(R u121 Z2963 121),(R (R Z7156 u99 99) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z288,Z4570,Z288,Z288⟩,⟨(R u7 Z1143 7),Z5268,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2175,Z6448,Z2175,Z2175⟩,⟨Z3353,(R Z7416 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z462,(R (R Z4821 u76 76) u93 93),Z462,Z462⟩,⟨(R Z1473 u61 61),(R Z5546 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u62 Z2358 62),(R Z6753 u88 88),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3575,Z7678,Z3575,Z3575⟩⟩,⟨⟨Z680,Z4964,Z680,Z680⟩,⟨Z1771,Z5802,Z1771,Z1771⟩,⟨Z2668,(R Z6891 u28 28),Z2668,Z2668⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4158 u84 84) u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,(R Z5151 u84 84),Z971,Z971⟩,⟨(R u7 Z1981 7),(R Z6224 u47 47),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3046 121),(R Z7199 u47 47),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4733 u76 76) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R Z5303 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2228,(R (R Z6524 u47 47) u88 88),Z2228,Z2228⟩,⟨Z3412,(R Z7483 u47 47),Z3412,Z3412⟩⟩,⟨⟨Z518,(R Z4862 u76 76),Z518,Z518⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),(R Z5579 u93 93),(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6786 u99 99),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3641,(R (R Z7749 u28 28) u99 99),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z716 7),Z5002,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1827,(R Z5942 u47 47),Z1827,Z1827⟩,⟨(R Z2741 u61 61),(R Z6939 u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4334,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R (R Z5188 u84 84) u117 117),Z1044,Z1044⟩,⟨(R u48 Z2041 48),(R Z6288 u116 116),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7268,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4758 u76 76) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1352,Z5454,Z1352,Z1352⟩,⟨Z2252,(R Z6620 u47 47),Z2252,Z2252⟩,⟨Z3451,(R Z7562 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z557,(R (R Z4894 u76 76) u117 117),Z557,Z557⟩,⟨Z1723,Z5700,Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z6825,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3691,Z7782,Z3691,Z3691⟩⟩,⟨⟨(R Z779 u32 32),(R Z5043 u117 117),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1862,Z6016,Z1862,Z1862⟩,⟨(R u63 Z2836 63),Z7012,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3880⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4391 u93 93) u109 109),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1101,(R Z5230 u93 93),Z1101,Z1101⟩,⟨(R u57 Z2099 57),Z6368,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3318,(R Z7333 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z398 1),(R Z4782 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1388,(R Z5495 u117 117),Z1388,Z1388⟩,⟨(R (R Z2290 u76 76) u112 112),(R (R Z6704 u47 47) u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z3512,Z7608,Z3512,Z3512⟩⟩,⟨⟨Z626,Z4925,Z626,Z626⟩,⟨Z1750,(R Z5748 u117 117),Z1750,Z1750⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6864 u99 99),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3739,(R (R Z7828 u99 99) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z853 65),(R Z5090 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z6084,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2935 57),Z7078,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R Z4002 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4018 u76 76) u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,(R Z5097 u84 84),Z877,Z877⟩,⟨Z1927,Z6100,Z1927,Z1927⟩,⟨(R u57 Z2947 57),(R (R Z7130 u28 28) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4414 u93 93),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5250 u109 109),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u121 Z2123 121),(R Z6408 u88 88),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3323,(R Z7370 u99 99),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),(R Z4804 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1393,(R Z5523 u93 93),Z1393,Z1393⟩,⟨Z2304,Z6716,Z2304,Z2304⟩,⟨Z3527,Z7623,Z3527,Z3527⟩⟩,⟨⟨Z652,Z4931,Z652,Z652⟩,⟨Z1755,(R Z5762 u109 109),Z1755,Z1755⟩,⟨Z2632,Z6874,Z2632,Z2632⟩,⟨Z3760,(R Z7838 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4115,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z938,(R Z5133 u84 84),Z938,Z938⟩,⟨Z1961,Z6172,Z1961,Z1961⟩,⟨Z3018,(R Z7167 u47 47),Z3018,Z3018⟩⟩,⟨⟨(R Z294 u69 69),Z4603,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1167 71),Z5275,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2186 u122 122),(R Z6468 u99 99),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3373,(R (R Z7450 u28 28) u47 47),Z3373,Z3373⟩⟩,⟨⟨(R u90 Z483 90),(R Z4840 u76 76),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 Z1566 63),(R Z5554 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2367 62),Z6760,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3594,(R (R Z7713 u88 88) u99 99),Z3594,Z3594⟩⟩,⟨⟨Z693,(R (R Z4971 u93 93) u109 109),Z693,Z693⟩,⟨Z1790,(R Z5823 u109 109),Z1790,Z1790⟩,⟨Z2676,Z6896,Z2676,Z2676⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4195,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,(R Z5159 u84 84),Z980,Z980⟩,⟨(R u7 Z1996 7),Z6244,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3060 121),Z7223,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4741 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R Z5425 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2240 u99 99),(R (R Z6564 u28 28) u116 116),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3422,(R Z7499 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z540 u76 76),(R Z4870 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u1 Z1666 1),(R Z5664 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u48 (R Z2479 u47 47) 48) u64 64),(R Z6795 u88 88),(R (R u48 (R Z2479 u47 47) 48) u64 64),(R (R u48 (R Z2479 u47 47) 48) u64 64)⟩,⟨Z3649,(R (R Z7757 u28 28) u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u71 Z739 71),Z5010,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1832,Z5972,Z1832,Z1832⟩,⟨(R u62 Z2781 62),(R Z6957 u116 116),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3863⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4350,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5214 u109 109),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u120 Z2059 120),(R Z6308 u88 88),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z7276 u99 99) u116 116),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),Z5464,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2257,(R Z6652 u99 99),Z2257,Z2257⟩,⟨Z3470,(R (R Z7586 u88 88) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R Z571 u28 28),(R (R Z4907 u84 84) u93 93),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1732,(R Z5713 u117 117),Z1732,Z1732⟩,⟨Z2581,(R (R Z6841 u28 28) u99 99),Z2581,Z2581⟩,⟨Z3713,(R Z7799 u99 99),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5059 u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1869 u99 99) u116 116),Z6040,(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,⟨(R u63 Z2843 63),(R Z7031 u47 47),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4031 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z897,(R (R Z5104 u84 84) u93 93),Z897,Z897⟩,⟨Z1936,Z6116,Z1936,Z1936⟩,⟨(R u121 Z2956 121),Z7141,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4478,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1128 u88 88) u94 94),Z5258,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2151,(R Z6424 u99 99),Z2151,Z2151⟩,⟨Z3328,(R (R Z7381 u99 99) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z431 65),(R Z4811 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5536 u93 93),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R (R Z2319 u47 47) u61 61),(R Z6738 u28 28),(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨Z3545,(R (R Z7630 u47 47) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z657,(R Z4952 u93 93),Z657,Z657⟩,⟨Z1759,Z5777,Z1759,Z1759⟩,⟨Z2657,Z6884,Z2657,Z2657⟩,⟨Z3775,(R (R Z7852 u47 47) u116 116),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4131 u84 84),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z958,(R (R Z5140 u84 84) u109 109),Z958,Z958⟩,⟨Z1971,Z6188,Z1971,Z1971⟩,⟨(R u57 Z3022 57),Z7179,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z298 u69 69),Z4615,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1174 71),(R Z5286 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2198,(R Z6488 u116 116),Z2198,Z2198⟩,⟨Z3380,Z7464,Z3380,Z3380⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4845 u76 76) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1574 u32 32),(R (R Z5561 u93 93) u109 109),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u126 Z2394 126),(R Z6769 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3610,(R (R Z7728 u88 88) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R Z702 u94 94),(R Z4977 u93 93),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1820,(R Z5830 u109 109),Z1820,Z1820⟩,⟨Z2686,Z6900,Z2686,Z2686⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4235,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,(R (R (R Z5168 u84 84) u109 109) u117 117),Z989,Z989⟩,⟨(R u71 Z2018 71),Z6260,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7250 u28 28) u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4747 u76 76) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1328 90),Z5444,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2244,Z6584,Z2244,Z2244⟩,⟨Z3428,(R Z7518 u88 88),Z3428,Z3428⟩⟩,⟨⟨Z545,(R (R Z4877 u76 76) u109 109),Z545,Z545⟩,⟨(R u65 Z1694 65),Z5670,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2512 57),(R Z6807 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3665,(R (R Z7764 u28 28) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u71 Z746 71),(R Z5017 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1836,(R Z5988 u88 88),Z1836,Z1836⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6978,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3873⟩⟩,⟨⟨⟨Z160,Z4361,Z160,Z160⟩,⟨Z1076,Z5220,Z1076,Z1076⟩,⟨(R u120 Z2072 120),Z6332,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R Z7288 u116 116),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4772 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1373,(R Z5473 u109 109),Z1373,Z1373⟩,⟨(R u48 Z2261 48),(R Z6664 u47 47),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3491,(R Z7591 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z609,(R (R Z4913 u84 84) u109 109),Z609,Z609⟩,⟨Z1738,(R Z5727 u109 109),Z1738,Z1738⟩,⟨Z2586,(R (R Z6846 u28 28) u116 116),Z2586,Z2586⟩,⟨Z3719,(R Z7810 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R u1 Z830 1),(R Z5064 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1879,Z6056,Z1879,Z1879⟩,⟨(R (R Z2877 u117 117) u127 127),Z7049,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R (R Z3978 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4043 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R (R Z5109 u84 84) u93 93),Z909,Z909⟩,⟨Z1948,(R Z6132 u28 28),Z1948,Z1948⟩,⟨(R u121 Z2960 121),Z7148,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z269,(R Z4498 u117 117),Z269,Z269⟩,⟨(R u7 Z1137 7),Z5263,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2162,(R Z6437 u47 47),Z2162,Z2162⟩,⟨Z3341,(R Z7400 u88 88),Z3341,Z3341⟩⟩,⟨⟨Z453,(R (R Z4817 u76 76) u93 93),Z453,Z453⟩,⟨(R Z1469 u61 61),(R Z5542 u93 93),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u62 (R u48 Z2351 48) 62),(R Z6745 u47 47),(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,⟨Z3551,(R (R Z7641 u88 88) u116 116),Z3551,Z3551⟩⟩,⟨⟨Z677,(R Z4958 u109 109),Z677,Z677⟩,⟨Z1763,(R Z5791 u109 109),Z1763,Z1763⟩,⟨(R (R Z2663 u99 99) u116 116),Z6888,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4150 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R Z5146 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1975,(R Z6208 u99 99),Z1975,Z1975⟩,⟨(R u57 Z3032 57),(R Z7195 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4675,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1206 u32 32) u56 56),Z5298,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2221,(R (R Z6508 u88 88) u99 99),Z2221,Z2221⟩,⟨Z3386,Z7474,Z3386,Z3386⟩⟩,⟨⟨Z514,(R (R Z4855 u76 76) u117 117),Z514,Z514⟩,⟨(R u96 Z1638 96),(R (R Z5573 u93 93) u117 117),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R (R Z2450 u109 109) u112 112) u127 127),(R Z6782 u88 88),(R (R (R Z2450 u109 109) u112 112) u127 127),(R (R (R Z2450 u109 109) u112 112) u127 127)⟩,⟨Z3632,(R (R Z7741 u28 28) u99 99),Z3632,Z3632⟩⟩,⟨⟨(R u7 Z707 7),Z4996,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1824,(R Z5864 u117 117),Z1824,Z1824⟩,⟨Z2735,(R Z6925 u99 99),Z2735,Z2735⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4327,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1030,(R Z5181 u84 84),Z1030,Z1030⟩,⟨Z2030,Z6276,Z2030,Z2030⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z7255 u28 28) u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4754 u76 76) u84 84) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5449,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u48 Z2248 48),(R Z6604 u99 99),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3445,Z7542,Z3445,Z3445⟩⟩,⟨⟨Z551,(R Z4889 u76 76),Z551,Z551⟩,⟨Z1712,Z5693,Z1712,Z1712⟩,⟨(R u121 Z2535 121),Z6814,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3677,Z7772,Z3677,Z3677⟩⟩,⟨⟨Z754,(R Z5030 u109 109),Z754,Z754⟩,⟨Z1855,(R Z6004 u99 99),Z1855,Z1855⟩,⟨(R u126 Z2816 126),(R (R Z6994 u28 28) u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3877⟩⟩,⟨⟨⟨Z164,(R Z4379 u93 93),Z164,Z164⟩,⟨Z1080,(R Z5226 u93 93),Z1080,Z1080⟩,⟨(R u57 Z2086 57),Z6352,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),Z7302,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4776 u76 76) u109 109),Z387,Z387⟩,⟨Z1381,(R Z5482 u109 109),Z1381,Z1381⟩,⟨Z2276,(R Z6684 u116 116),Z2276,Z2276⟩,⟨Z3503,(R (R Z7595 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z620,(R Z4919 u84 84),Z620,Z620⟩,⟨Z1744,Z5741,Z1744,Z1744⟩,⟨(R (R Z2608 u116 116) u122 122),Z6858,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3735,(R (R Z7824 u47 47) u99 99),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5069 u84 84) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z6068,Z1897,Z1897⟩,⟨(R (R u120 (R Z2928 u88 88) 120) u128 128),Z7064,(R (R u120 (R Z2928 u88 88) 120) u128 128),(R (R u120 (R Z2928 u88 88) 120) u128 128)⟩,(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4082,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z919,(R Z5127 u84 84),Z919,Z919⟩,⟨Z1954,Z6152,Z1954,Z1954⟩,⟨(R (R u121 Z2964 121) u122 122),Z7158,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z289,Z4571,Z289,Z289⟩,⟨(R u7 Z1145 7),(R Z5269 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,(R Z6452 u88 88),Z2177,Z2177⟩,⟨Z3355,Z7429,Z3355,Z3355⟩⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4822 u76 76) u93 93) u117 117),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u62 Z1509 62),(R (R Z5547 u93 93) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z6754 u28 28),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,⟨Z3579,(R (R Z7688 u28 28) u88 88),Z3579,Z3579⟩⟩,⟨⟨Z683,(R Z4967 u93 93),Z683,Z683⟩,⟨Z1773,Z5805,Z1773,Z1773⟩,⟨Z2669,Z6892,Z2669,Z2669⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4159 u84 84) u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z973,(R Z5152 u84 84),Z973,Z973⟩,⟨(R u7 Z1984 7),(R Z6228 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3047 121),(R Z7200 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4734 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5305,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R Z2236 u99 99),(R (R Z6528 u88 88) u116 116),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3413,(R Z7484 u116 116),Z3413,Z3413⟩⟩,⟨⟨Z519,(R Z4863 u76 76),Z519,Z519⟩,⟨(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),(R (R Z5582 u93 93) u117 117),(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u88 88) u94 94) 96) u128 128)⟩,⟨(R u48 Z2472 48),Z6789,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3642,(R (R Z7750 u28 28) u99 99),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z719 7),(R Z5004 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1828,Z5956,Z1828,Z1828⟩,⟨(R Z2744 u61 61),Z6941,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4335,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R Z5208 u93 93),Z1046,Z1046⟩,⟨(R u48 Z2045 48),Z6292,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u62 Z3190 62),(R Z7270 u116 116),(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4759 u76 76) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1358,Z5458,Z1358,Z1358⟩,⟨(R u48 Z2253 48),Z6628,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3452,(R Z7568 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z559,(R Z4896 u76 76),Z559,Z559⟩,⟨Z1724,(R Z5703 u117 117),Z1724,Z1724⟩,⟨(R u121 Z2548 121),(R (R Z6829 u28 28) u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3696,Z7787,Z3696,Z3696⟩⟩,⟨⟨(R u96 Z787 96),Z5045,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R (R Z1865 u99 99) u116 116),(R Z6020 u47 47),(R (R Z1865 u99 99) u116 116),(R (R Z1865 u99 99) u116 116)⟩,⟨Z2837,(R Z7014 u116 116),Z2837,Z2837⟩,Z3881⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4399 u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1102,(R (R Z5231 u93 93) u117 117),Z1102,Z1102⟩,⟨(R u57 Z2102 57),(R Z6392 u47 47),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3319,(R Z7340 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4799 u76 76) u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1389,Z5497,Z1389,Z1389⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z6708 u47 47),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3517,(R Z7613 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z4926,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1751,Z5755,Z1751,Z1751⟩,⟨Z2613,(R Z6865 u99 99),Z2613,Z2613⟩,⟨Z3741,(R (R (R Z7830 u47 47) u99 99) u116 116),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z854 65),(R Z5091 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6088,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2936 57),(R Z7079 u47 47),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z4006 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4019 u76 76) u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z885 u26 26),(R (R Z5098 u84 84) u117 117),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1928,Z6104,Z1928,Z1928⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7132 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4415 u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1124 u88 88) u94 94),Z5253,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u121 Z2125 121),(R Z6412 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3324,Z7373,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4805 u76 76) u109 109),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 (R u90 Z1421 90) 96),(R (R Z5524 u93 93) u109 109),(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2313,(R Z6721 u28 28),Z2313,Z2313⟩,⟨Z3528,(R Z7624 u47 47),Z3528,Z3528⟩⟩,⟨⟨Z653,Z4932,Z653,Z653⟩,⟨Z1756,(R (R Z5764 u109 109) u117 117),Z1756,Z1756⟩,⟨Z2635,(R Z6876 u116 116),Z2635,Z2635⟩,⟨Z3762,(R Z7844 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4121 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z940,(R (R Z5134 u84 84) u117 117),Z940,Z940⟩,⟨Z1963,Z6176,Z1963,Z1963⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7168 u116 116),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4606 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1169 71),(R Z5277 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2187 u122 122),Z6472,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3375,Z7456,Z3375,Z3375⟩⟩,⟨⟨Z484,(R (R Z4841 u76 76) u109 109),Z484,Z484⟩,⟨(R u63 Z1568 63),(R (R Z5555 u93 93) u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u62 Z2368 62),(R Z6761 u47 47),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3595,(R (R (R Z7716 u88 88) u99 99) u116 116),Z3595,Z3595⟩⟩,⟨⟨Z696,(R Z4973 u93 93),Z696,Z696⟩,⟨Z1791,(R (R Z5824 u109 109) u117 117),Z1791,Z1791⟩,⟨Z2680,Z6897,Z2680,Z2680⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4197 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,(R Z5160 u84 84),Z982,Z982⟩,⟨(R u71 Z2007 71),Z6248,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3069 u127 127),(R Z7224 u47 47),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4742 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u90 Z1316 90),(R (R Z5427 u93 93) u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2241 u99 99),(R Z6568 u28 28),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3424,Z7508,Z3424,Z3424⟩⟩,⟨⟨(R Z541 u76 76),(R Z4871 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u1 Z1669 1),Z5666,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R u48 Z2480 48) u64 64),(R Z6796 u28 28),(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,⟨Z3651,(R (R Z7760 u28 28) u47 47),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z740 71),(R Z5013 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1833,Z5976,Z1833,Z1833⟩,⟨(R u62 Z2789 62),(R Z6961 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3864⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4351,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z5216,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R u120 Z2062 120),Z6316,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 Z3197 126),Z7283,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4766 u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,Z5468,Z1369,Z1369⟩,⟨Z2258,Z6656,Z2258,Z2258⟩,⟨Z3471,(R Z7588 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z599,(R Z4909 u84 84),Z599,Z599⟩,⟨Z1734,Z5715,Z1734,Z1734⟩,⟨Z2582,(R Z6843 u28 28),Z2582,Z2582⟩,⟨Z3715,(R (R Z7801 u99 99) u116 116),Z3715,Z3715⟩⟩,⟨⟨(R u1 Z817 1),(R Z5061 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1870 u116 116),Z6044,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2848 u56 56),(R Z7032 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4034 u76 76) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z899 90),(R (R Z5105 u84 84) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1937,Z6120,Z1937,Z1937⟩,⟨(R u121 Z2957 121),(R Z7145 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z247,Z4490,Z247,Z247⟩,⟨Z1129,Z5259,Z1129,Z1129⟩,⟨Z2157,Z6428,Z2157,Z2157⟩,⟨Z3333,(R Z7392 u47 47),Z3333,Z3333⟩⟩,⟨⟨Z436,(R (R Z4814 u76 76) u93 93),Z436,Z436⟩,⟨Z1450,(R Z5537 u93 93),Z1450,Z1450⟩,⟨(R Z2320 u61 61),Z6739,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3547,(R Z7631 u47 47),Z3547,Z3547⟩⟩,⟨⟨Z663,Z4954,Z663,Z663⟩,⟨Z1760,Z5781,Z1760,Z1760⟩,⟨(R (R Z2660 u99 99) u116 116),Z6885,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3776⟩⟩,⟨⟨⟨Z35,(R (R Z4134 u84 84) u93 93),Z35,Z35⟩,⟨Z961,(R Z5142 u84 84),Z961,Z961⟩,⟨Z1972,(R Z6192 u88 88),Z1972,Z1972⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7183,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4631 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),(R Z5287 u109 109),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2210 u47 47),Z6492,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3382,(R Z7466 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z493,(R Z4847 u76 76),Z493,Z493⟩,⟨(R u96 Z1584 96),(R (R (R Z5562 u93 93) u109 109) u117 117),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2396 u109 109) u112 112),(R Z6772 u99 99),(R (R Z2396 u109 109) u112 112),(R (R Z2396 u109 109) u112 112)⟩,⟨Z3611,(R (R Z7734 u28 28) u99 99),Z3611,Z3611⟩⟩,⟨⟨(R Z703 u94 94),Z4991,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1821,(R (R Z5833 u109 109) u117 117),Z1821,Z1821⟩,⟨(R Z2689 u56 56),Z6903,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4247,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z992 u28 28),(R (R Z5170 u84 84) u109 109),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u71 Z2019 71),Z6264,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7252 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4749 u76 76),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5445,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2245,(R Z6592 u47 47),Z2245,Z2245⟩,⟨Z3430,(R (R Z7520 u88 88) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z547,(R (R Z4878 u76 76) u109 109),Z547,Z547⟩,⟨(R u65 Z1695 65),Z5678,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2515 57),(R Z6808 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3671,(R (R (R Z7766 u28 28) u47 47) u116 116),Z3671,Z3671⟩⟩,⟨⟨(R u71 Z748 71),Z5019,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1837,(R Z5992 u28 28),Z1837,Z1837⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6980 u116 116),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,Z3874⟩⟩,⟨⟨⟨Z161,Z4362,Z161,Z161⟩,⟨Z1077,(R Z5223 u93 93),Z1077,Z1077⟩,⟨(R u120 Z2075 120),(R Z6340 u47 47),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u63 Z3229 63),(R (R Z7290 u47 47) u116 116),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4773 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1375,Z5475,Z1375,Z1375⟩,⟨Z2262,(R Z6668 u116 116),Z2262,Z2262⟩,⟨Z3498,(R Z7592 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z612,(R Z4915 u84 84),Z612,Z612⟩,⟨Z1740,(R (R Z5728 u109 109) u117 117),Z1740,Z1740⟩,⟨Z2596,(R Z6849 u99 99),Z2596,Z2596⟩,⟨Z3722,(R Z7812 u47 47),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5065 u84 84) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1885,(R Z6060 u88 88),Z1885,Z1885⟩,⟨(R u120 Z2907 120),(R Z7050 u47 47),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R (R Z3979 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4050 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u90 Z910 90),(R (R Z5110 u84 84) u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1949,Z6136,Z1949,Z1949⟩,⟨(R u121 Z2961 121),(R Z7150 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z270,Z4506,Z270,Z270⟩,⟨(R u7 Z1139 7),(R Z5264 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,(R Z6440 u47 47),Z2164,Z2164⟩,⟨Z3351,(R Z7412 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z455,(R (R (R Z4818 u76 76) u93 93) u109 109),Z455,Z455⟩,⟨(R Z1470 u61 61),(R (R Z5543 u93 93) u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u62 Z2354 62),(R Z6746 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3572,(R (R Z7650 u28 28) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z678,Z4960,Z678,Z678⟩,⟨Z1764,(R (R Z5792 u109 109) u117 117),Z1764,Z1764⟩,⟨(R (R Z2664 u99 99) u116 116),Z6889,(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4154 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R Z5148 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1976,Z6212,Z1976,Z1976⟩,⟨(R u57 Z3033 57),Z7197,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4695 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5299 u117 117),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2222,(R Z6512 u88 88),Z2222,Z2222⟩,⟨Z3388,Z7479,Z3388,Z3388⟩⟩,⟨⟨Z515,(R Z4857 u76 76),Z515,Z515⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),(R Z5575 u93 93),(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨(R (R (R Z2451 u109 109) u112 112) u127 127),(R Z6783 u28 28),(R (R (R Z2451 u109 109) u112 112) u127 127),(R (R (R Z2451 u109 109) u112 112) u127 127)⟩,⟨Z3633,(R (R Z7745 u28 28) u47 47),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z710 7),Z4997,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1825,Z5886,Z1825,Z1825⟩,⟨Z2738,Z6927,Z2738,Z2738⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4330,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1032,(R (R Z5183 u84 84) u117 117),Z1032,Z1032⟩,⟨(R u48 Z2032 48),Z6280,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7260,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4756 u76 76) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5450 u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u48 Z2249 48),Z6616,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3446,Z7553,Z3446,Z3446⟩⟩,⟨⟨Z553,(R (R Z4890 u76 76) u117 117),Z553,Z553⟩,⟨Z1714,Z5696,Z1714,Z1714⟩,⟨(R u121 Z2541 121),(R Z6816 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3689,(R Z7777 u99 99),Z3689,Z3689⟩⟩,⟨⟨Z758,(R Z5031 u109 109),Z758,Z758⟩,⟨Z1857,Z6008,Z1857,Z1857⟩,⟨(R u126 Z2818 126),(R (R Z6999 u28 28) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3878⟩⟩,⟨⟨⟨Z165,(R Z4382 u93 93),Z165,Z165⟩,⟨Z1082,(R (R Z5227 u93 93) u109 109),Z1082,Z1082⟩,⟨(R u57 Z2089 57),(R Z6360 u88 88),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z7303,(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4778 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1384,(R Z5483 u109 109),Z1384,Z1384⟩,⟨Z2282,Z6688,Z2282,Z2282⟩,⟨Z3505,(R Z7596 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z623,Z4922,Z623,Z623⟩,⟨Z1746,(R Z5743 u117 117),Z1746,Z1746⟩,⟨(R (R Z2610 u116 116) u122 122),Z6859,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3737,(R (R Z7825 u99 99) u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z849 65),(R Z5071 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z6076 u99 99),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),(R Z7075 u99 99),(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u88 88) u116 116) 120) u128 128)⟩,(R Z3991 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4090 u109 109),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z921,(R Z5128 u84 84),Z921,Z921⟩,⟨Z1956,(R Z6157 u47 47),Z1956,Z1956⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7163,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z290,Z4582,Z290,Z290⟩,⟨(R u7 Z1146 7),Z5271,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2180,(R Z6453 u28 28),Z2180,Z2180⟩,⟨Z3357,(R (R Z7437 u88 88) u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4824 u76 76) u93 93),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1510 62),(R Z5549 u93 93),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6756,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,⟨Z3589,(R (R Z7693 u28 28) u88 88),Z3589,Z3589⟩⟩,⟨⟨Z687,(R Z4968 u93 93),Z687,Z687⟩,⟨Z1787,(R Z5807 u117 117),Z1787,Z1787⟩,⟨Z2670,Z6893,Z2670,Z2670⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4171 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z974,(R (R Z5153 u84 84) u117 117),Z974,Z974⟩,⟨(R u7 Z1987 7),Z6232,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),Z7211,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4737 u76 76) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5308 u117 117),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2237 u99 99),(R Z6532 u88 88),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3415,(R Z7490 u88 88),Z3415,Z3415⟩⟩,⟨⟨Z531,(R (R Z4864 u76 76) u117 117),Z531,Z531⟩,⟨(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),Z5658,(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u88 88) u94 94) 96) u128 128)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R Z6790 u47 47),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,⟨Z3644,(R (R (R Z7751 u28 28) u47 47) u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z722 7),Z5006,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1829,Z5960,Z1829,Z1829⟩,⟨Z2772,Z6942,Z2772,Z2772⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4338 u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,Z5210,Z1047,Z1047⟩,⟨(R u48 Z2048 48),Z6296,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u62 Z3191 62),(R Z7273 u99 99),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4760 u76 76) u84 84) u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1359,Z5459,Z1359,Z1359⟩,⟨(R u48 Z2254 48),(R Z6632 u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3456,(R Z7576 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z561,(R (R Z4899 u76 76) u117 117),Z561,Z561⟩,⟨Z1726,(R Z5709 u109 109),Z1726,Z1726⟩,⟨(R Z2556 u117 117),(R Z6835 u88 88),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3707,(R Z7788 u47 47),Z3707,Z3707⟩⟩,⟨⟨(R u96 Z798 96),Z5049,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R Z1866 u99 99),(R Z6024 u116 116),(R Z1866 u99 99),(R Z1866 u99 99)⟩,⟨(R u63 Z2839 63),(R (R Z7020 u99 99) u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3882⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4403 u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1108,(R Z5233 u93 93),Z1108,Z1108⟩,⟨(R u121 Z2112 121),(R Z6396 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3320,(R Z7341 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z418 65),(R Z4801 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1390,Z5501,Z1390,Z1390⟩,⟨(R Z2292 u76 76),(R Z6712 u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z3519,(R Z7614 u99 99),Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),Z4927,(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨Z1752,Z5756,Z1752,Z1752⟩,⟨Z2619,(R (R Z6866 u47 47) u99 99),Z2619,Z2619⟩,⟨Z3756,(R (R Z7831 u47 47) u99 99),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z856 65),(R Z5092 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z6089 u47 47),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2939 57),(R Z7080 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4010 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4026 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z887,(R Z5100 u84 84),Z887,Z887⟩,⟨Z1930,Z6108,Z1930,Z1930⟩,⟨(R u121 Z2954 121),(R Z7133 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4470,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5254 u117 117),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2136,Z6416,Z2136,Z2136⟩,⟨Z3325,(R Z7375 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z428 65),(R Z4807 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u90 Z1424 90),(R Z5530 u93 93),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R (R Z2316 u47 47) u61 61),(R Z6724 u99 99),(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨Z3531,(R Z7627 u47 47),Z3531,Z3531⟩⟩,⟨⟨Z654,(R Z4933 u117 117),Z654,Z654⟩,⟨Z1757,(R Z5766 u109 109),Z1757,Z1757⟩,⟨Z2637,(R Z6878 u47 47),Z2637,Z2637⟩,⟨Z3763,(R (R Z7846 u47 47) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4123 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z942,(R Z5136 u84 84),Z942,Z942⟩,⟨Z1965,Z6180,Z1965,Z1965⟩,⟨(R u57 Z3020 57),Z7173,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z296 u69 69),Z4613,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1171 71),Z5280,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2188 u122 122),Z6476,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3376,(R Z7458 u47 47),Z3376,Z3376⟩⟩,⟨⟨(R u90 Z485 90),(R Z4843 u76 76),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u63 Z1569 63),(R Z5557 u93 93),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u126 Z2391 126),(R Z6762 u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3596,(R Z7723 u88 88),Z3596,Z3596⟩⟩,⟨⟨(R Z699 u94 94),(R Z4974 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1818,(R Z5826 u109 109),Z1818,Z1818⟩,⟨Z2681,(R Z6898 u47 47),Z2681,Z2681⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4206,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,(R Z5163 u84 84),Z983,Z983⟩,⟨(R u71 Z2012 71),(R Z6252 u88 88),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,(R Z7244 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4743 u76 76) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1317 90),(R Z5429 u93 93),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2242,(R Z6576 u99 99),Z2242,Z2242⟩,⟨Z3425,(R Z7510 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4872 u76 76) u117 117),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u1 Z1672 1),Z5667,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2507,Z6802,Z2507,Z2507⟩,⟨Z3656,(R (R Z7761 u28 28) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z742 71),Z5015,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1834,Z5980,Z1834,Z1834⟩,⟨(R u62 Z2790 62),(R Z6964 u99 99),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3866⟩⟩,⟨⟨⟨Z141,(R Z4354 u117 117),Z141,Z141⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5217,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u120 Z2068 120),(R Z6324 u99 99),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u126 Z3198 126),(R Z7285 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4769 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1370,(R Z5469 u117 117),Z1370,Z1370⟩,⟨(R u48 Z2259 48),Z6660,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3472,(R Z7589 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z603,(R Z4910 u84 84),Z603,Z603⟩,⟨Z1735,Z5723,Z1735,Z1735⟩,⟨Z2584,(R Z6844 u28 28),Z2584,Z2584⟩,⟨Z3716,Z7804,Z3716,Z3716⟩⟩,⟨⟨(R u1 Z823 1),(R Z5062 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,Z6048,Z1871,Z1871⟩,⟨(R u120 Z2857 120),(R Z7043 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z3974 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4041 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u90 Z907 90),(R (R Z5106 u84 84) u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1945,Z6124,Z1945,Z1945⟩,⟨(R u121 Z2958 121),Z7146,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z267,Z4494,Z267,Z267⟩,⟨(R u7 Z1132 7),(R Z5260 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2159,Z6432,Z2159,Z2159⟩,⟨Z3337,(R Z7393 u116 116),Z3337,Z3337⟩⟩,⟨⟨Z440,(R (R Z4815 u76 76) u93 93),Z440,Z440⟩,⟨Z1455,(R (R Z5538 u93 93) u117 117),Z1455,Z1455⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6741 u99 99),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨Z3548,(R (R Z7633 u28 28) u88 88),Z3548,Z3548⟩⟩,⟨⟨Z675,Z4955,Z675,Z675⟩,⟨Z1761,(R Z5784 u117 117),Z1761,Z1761⟩,⟨(R Z2661 u116 116),Z6886,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4135 u84 84) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R Z5143 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1973,(R Z6196 u28 28),Z1973,Z1973⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7192 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4642 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1203 u32 32),(R (R Z5288 u109 109) u117 117),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2212 u47 47),(R (R Z6496 u28 28) u88 88),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3384,(R Z7469 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z503,(R Z4849 u76 76),Z503,Z503⟩,⟨(R u96 Z1585 96),(R (R Z5564 u93 93) u109 109),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R (R (R Z2448 u109 109) u112 112) u127 127),Z6779,(R (R (R Z2448 u109 109) u112 112) u127 127),(R (R (R Z2448 u109 109) u112 112) u127 127)⟩,⟨Z3613,(R (R Z7738 u28 28) u47 47),Z3613,Z3613⟩⟩,⟨⟨(R Z704 u94 94),Z4992,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1822,Z5855,Z1822,Z1822⟩,⟨Z2690,(R Z6910 u99 99),Z2690,Z2690⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4315 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5178 u84 84),Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R Z6268 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7253 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z334,(R (R Z4751 u76 76) u84 84),Z334,Z334⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5446 u109 109),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2246,(R Z6596 u116 116),Z2246,Z2246⟩,⟨Z3439,(R Z7527 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z548,(R (R (R Z4879 u76 76) u109 109) u117 117),Z548,Z548⟩,⟨(R u65 Z1703 65),(R Z5681 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2516 57),(R Z6811 u99 99),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3674,(R (R Z7768 u28 28) u116 116),Z3674,Z3674⟩⟩,⟨⟨(R u71 Z749 71),Z5024,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1838,Z5996,Z1838,Z1838⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6988 u88 88),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z3875⟩⟩,⟨⟨⟨Z162,Z4363,Z162,Z162⟩,⟨Z1078,(R Z5224 u93 93),Z1078,Z1078⟩,⟨(R Z2078 u112 112),(R Z6344 u116 116),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),Z7298,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4774 u76 76),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1376,Z5476,Z1376,Z1376⟩,⟨Z2270,Z6672,Z2270,Z2270⟩,⟨Z3500,(R Z7593 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z615,(R Z4916 u84 84),Z615,Z615⟩,⟨Z1741,(R Z5730 u109 109),Z1741,Z1741⟩,⟨Z2605,Z6852,Z2605,Z2605⟩,⟨Z3724,(R Z7813 u116 116),Z3724,Z3724⟩⟩,⟨⟨(R u65 Z843 65),(R Z5067 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1888,(R Z6061 u28 28),Z1888,Z1888⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z7051 u116 116),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩,(R Z3981 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4062,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z913 u84 84),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1950,(R Z6144 u99 99),Z1950,Z1950⟩,⟨(R u121 Z2962 121),(R Z7153 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z287,Z4535,Z287,Z287⟩,⟨(R u7 Z1141 7),Z5266,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2173,(R Z6444 u116 116),Z2173,Z2173⟩,⟨Z3352,(R Z7413 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4820 u76 76) u93 93),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1472 u61 61),(R Z5545 u93 93),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u62 Z2356 62),Z6750,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3574,Z7663,Z3574,Z3574⟩⟩,⟨⟨Z679,Z4961,Z679,Z679⟩,⟨Z1770,(R Z5794 u109 109),Z1770,Z1770⟩,⟨(R Z2665 u99 99),(R Z6890 u88 88),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4155 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R (R Z5149 u84 84) u109 109),Z969,Z969⟩,⟨Z1977,Z6216,Z1977,Z1977⟩,⟨(R u57 Z3034 57),Z7198,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4703,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,Z5301,Z1235,Z1235⟩,⟨Z2225,(R Z6516 u88 88),Z2225,Z2225⟩,⟨Z3390,Z7482,Z3390,Z3390⟩⟩,⟨⟨Z517,(R Z4859 u76 76),Z517,Z517⟩,⟨(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),(R (R Z5577 u93 93) u117 117),(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128),(R (R u96 (R (R Z1654 u88 88) u94 94) 96) u128 128)⟩,⟨(R (R Z2452 u112 112) u127 127),Z6785,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,⟨Z3635,(R (R Z7746 u28 28) u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z713 7),Z5000,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1826,Z5918,Z1826,Z1826⟩,⟨(R Z2740 u61 61),Z6928,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3854⟩⟩,⟨⟨⟨Z88,Z4331,Z88,Z88⟩,⟨Z1038,(R Z5185 u84 84),Z1038,Z1038⟩,⟨(R u48 Z2035 48),(R Z6284 u47 47),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7265 u99 99),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4757 u76 76) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,Z5452,Z1341,Z1341⟩,⟨Z2251,(R Z6617 u47 47),Z2251,Z2251⟩,⟨Z3447,(R Z7561 u47 47),Z3447,Z3447⟩⟩,⟨⟨Z555,(R Z4892 u76 76),Z555,Z555⟩,⟨Z1718,(R Z5698 u117 117),Z1718,Z1718⟩,⟨(R u121 Z2542 121),(R Z6819 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3690,(R (R Z7780 u99 99) u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u48 Z771 48),(R Z5034 u109 109),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1859,Z6012,Z1859,Z1859⟩,⟨Z2825,(R Z7009 u99 99),Z2825,Z2825⟩,Z3879⟩⟩,⟨⟨⟨Z166,(R (R Z4390 u93 93) u109 109),Z166,Z166⟩,⟨Z1088,(R Z5229 u93 93),Z1088,Z1088⟩,⟨(R u57 Z2095 57),(R Z6364 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3317,(R Z7322 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4780 u76 76) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1387,(R Z5486 u109 109),Z1387,Z1387⟩,⟨(R Z2289 u112 112),(R Z6696 u116 116),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3506,(R Z7605 u99 99),Z3506,Z3506⟩⟩,⟨⟨Z625,(R Z4923 u93 93),Z625,Z625⟩,⟨Z1749,Z5745,Z1749,Z1749⟩,⟨(R Z2611 u122 122),(R Z6861 u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3738,(R (R Z7827 u47 47) u99 99),Z3738,Z3738⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5088 u84 84) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6080,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),Z7077,(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u88 88) u116 116) 120) u128 128)⟩,(R (R Z3994 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4102,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,(R Z5129 u84 84),Z926,Z926⟩,⟨Z1957,(R Z6160 u47 47),Z1957,Z1957⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7165 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z291,Z4583,Z291,Z291⟩,⟨(R u7 Z1148 7),Z5272,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2183 u122 122),(R Z6456 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3359,(R Z7439 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z473,(R Z4838 u76 76),Z473,Z473⟩,⟨(R u62 Z1520 62),(R (R Z5551 u93 93) u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z6757 u99 99),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,⟨Z3591,(R (R (R Z7695 u28 28) u88 88) u116 116),Z3591,Z3591⟩⟩,⟨⟨Z689,(R Z4969 u93 93),Z689,Z689⟩,⟨Z1788,Z5809,Z1788,Z1788⟩,⟨Z2674,(R Z6894 u99 99),Z2674,Z2674⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4174 u84 84) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,(R Z5155 u84 84),Z976,Z976⟩,⟨(R u7 Z1990 7),Z6236,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3058 121),(R Z7217 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4739 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5419 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2238,(R Z6536 u28 28),Z2238,Z2238⟩,⟨Z3417,(R Z7491 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z535,(R Z4866 u76 76),Z535,Z535⟩,⟨Z1659,(R Z5659 u117 117),Z1659,Z1659⟩,⟨(R (R u48 (R Z2477 u47 47) 48) u64 64),(R Z6791 u116 116),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u48 (R Z2477 u47 47) 48) u64 64)⟩,⟨Z3645,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z733 71),Z5007,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1830,Z5964,Z1830,Z1830⟩,⟨(R u62 Z2777 62),(R Z6944 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4339 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z5211,Z1049,Z1049⟩,⟨(R Z2053 u56 56),Z6300,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 Z3192 62),(R Z7274 u99 99),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4762 u76 76) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),(R Z5460 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 Z2255 48),(R Z6636 u99 99),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3458,(R (R Z7578 u28 28) u88 88),Z3458,Z3458⟩⟩,⟨⟨Z564,(R Z4904 u84 84),Z564,Z564⟩,⟨Z1729,Z5711,Z1729,Z1729⟩,⟨Z2560,(R (R Z6837 u88 88) u116 116),Z2560,Z2560⟩,⟨Z3708,(R Z7791 u47 47),Z3708,Z3708⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5052 u117 117),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R (R Z1867 u99 99) u116 116),Z6028,(R (R Z1867 u99 99) u116 116),(R (R Z1867 u99 99) u116 116)⟩,⟨(R u63 Z2840 63),Z7023,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4406 u93 93) u117 117),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1112,Z5247,Z1112,Z1112⟩,⟨(R u121 Z2117 121),Z6400,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,(R (R Z7355 u28 28) u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R Z4802 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1391,(R Z5504 u117 117),Z1391,Z1391⟩,⟨(R (R Z2293 u76 76) u112 112),Z6713,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z3521,(R (R Z7615 u47 47) u99 99),Z3521,Z3521⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),Z4928,(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨Z1753,(R Z5757 u117 117),Z1753,Z1753⟩,⟨Z2620,(R (R Z6867 u99 99) u116 116),Z2620,Z2620⟩,⟨Z3758,Z7833,Z3758,Z3758⟩⟩,⟨⟨Z859,(R (R Z5094 u84 84) u109 109),Z859,Z859⟩,⟨Z1924,(R Z6092 u47 47),Z1924,Z1924⟩,⟨(R u57 Z2940 57),(R Z7097 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4014 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32267 ok32267)
