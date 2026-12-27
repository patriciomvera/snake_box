import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32870 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3416479) (lf 882806693846089776) (lf 90117)) (node (lf 1333088032240467976) (lf 119857237278810) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6107619411) (lf 1026926274868215872) (lf 6107619411) (lf 6107619411)) (node (lf 141303419363561) (lf 138004279984176) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1155211) (lf 94567060275244) (lf 1071978769856446558) (lf 1155211)) (node (lf 35737416572945) (lf 1008923970718318632) (lf 35737416572945) (lf 35737416572945)) (node (lf 66526963769429) (lf 1080989262411497544) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153058410315186392) (lf 104465953783816) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 14295408787) (lf 123154362794056) (lf 14295408787) (lf 14295408787)) (node (lf 1581241) (lf 8265105209906579554348) (lf 1581241) (lf 1581241)) (node (lf 1008928926440472734) (lf 9150666044325327929434) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227927) (lf 12349243412) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 1026915283510263852) (lf 2080595991) (lf 2080595991)) (node (lf 125357547602052) (lf 1008906379203444790) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870068535266394310) (lf 1130496975293464602) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440973) (lf 127556502716448) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597575) (lf 10469310475) (lf 130853695766576) (lf 1597575)) (node (lf 26941055131685) (lf 94561892663336) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972254741) (lf 8486466149786613104704) (lf 48933972254741) (lf 48933972254741)) (node (lf 974931) (lf 138003206357080) (lf 974931) (lf 974931))) (node (node (lf 647215) (lf 100060390408203) (lf 122060286967896) (lf 647215)) (node (lf 1080961229026328720) (lf 1080990361923141672) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 51133398212635) (lf 8486484175180238897236) (lf 51133398212635) (lf 51133398212635)) (node (lf 140754267504860) (lf 15570370568) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10256777044239291965446) (lf 981902375571374166) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105565935550622) (lf 1080958476085968940) (lf 105565935550622) (lf 105565935550622)) (node (lf 140752589668568) (lf 137997837049864) (lf 140752589668568) (lf 140752589668568)) (node (lf 3227943) (lf 999881586956828694) (lf 3227943) (lf 3227943))) (node (node (lf 2617548835) (lf 105563585773626) (lf 2617548835) (lf 2617548835)) (node (lf 963883583311200390) (lf 1035933474257109050) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13355938164705535475786) (lf 138001997414432) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3490139) (lf 104465954013220) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630814725) (lf 123155772432480) (lf 972886383511928902) (lf 4630814725)) (node (lf 130304007577765) (lf 4832313384) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775721031) (lf 8855464081656258527296) (lf 52232775721031) (lf 52232775721031)) (node (lf 1126035161941164210) (lf 16846274670) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7600842271574581133446) (lf 123151745237003) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12416491669) (lf 963864884029112364) (lf 12416491669) (lf 12416491669)) (node (lf 9224371956382669815962) (lf 9150666041026793046100) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227907) (lf 855777397084340236) (lf 3227907) (lf 3227907))) (node (node (lf 14564139145) (lf 1117015861950873696) (lf 14564139145) (lf 14564139145)) (node (lf 140750441873584) (lf 8412580088802280210486) (lf 140750441873584) (lf 140750441873584)) (node (lf 107598678076771388835266596) (lf 1130525561388253192) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3260721) (lf 122055857782806) (lf 3260721) (lf 3260721))) (node (node (lf 55528088969221) (lf 1026926278626541632) (lf 55528088969221) (lf 55528088969221)) (node (lf 99740291233317385788735498) (lf 1026937269984591930) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177957) (lf 138001058676774) (lf 16175177957) (lf 16175177957)) (node (lf 3424615) (lf 12349390886) (lf 3424615) (lf 3424615)))) (node (node (node (lf 581639) (lf 9328721960) (lf 130857454469230) (lf 581639)) (node (lf 12819243183) (lf 117653516124200) (lf 12819243183) (lf 12819243183)) (node (lf 135804653068439) (lf 1026938369496236104) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130775) (lf 7969732104954111623176) (lf 16712130775) (lf 16712130775))) (node (node (lf 5570256915) (lf 954868679756480519) (lf 5570256915) (lf 5570256915)) (node (lf 105015642841255) (lf 8855301941074556616748) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332690034775) (lf 1080981565830152278) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178765) (lf 107761535320076) (lf 3178765) (lf 3178765))) (node (node (lf 8043492070650799079562) (lf 100066027552808) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8338874188302428700867) (lf 8412670160794827784246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219142) (lf 137998775877654) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3440961) (lf 765703198936973344) (lf 3440961) (lf 3440961))) (node (node (lf 88858040197222780681601030) (lf 1008922875233304660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5302214727) (lf 1035951066443415610) (lf 5302214727) (lf 5302214727)) (node (lf 7449927759) (lf 1130522265135022122) (lf 7449927759) (lf 7449927759)) (node (lf 3359091) (lf 7305703380186586021930) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286731) (lf 3539325) (lf 999900284157935664) (lf 286731)) (node (lf 58827831877675) (lf 1035951070067343456) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 1116998268757803072) (lf 14295916739) (lf 14295916739)) (node (lf 141303419314353) (lf 138002266783818) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1155085) (lf 981879282806915083) (lf 118760409858116) (lf 1155085)) (node (lf 91882494582086001678942224) (lf 1117010363385823272) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 136903762043093) (lf 1117019159478976584) (lf 136903762043093) (lf 136903762043093)) (node (lf 1153058409375531192) (lf 127555697967112) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10537312389) (lf 9060565064) (lf 10537312389) (lf 10537312389)) (node (lf 1414163272303001642) (lf 8265123224305089069100) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 53332690051105) (lf 8855473106447699329120) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162395) (lf 127556100718612) (lf 3162395) (lf 3162395))) (node (node (lf 12819095707) (lf 1116987276057837612) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 8855464076158700388406) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 1130511268944838682) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375445) (lf 1900576) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335443) (lf 100066028249142) (lf 108864403341382) (lf 1335443)) (node (lf 33538124898317) (lf 981879282806915112) (lf 33538124898317) (lf 33538124898317)) (node (lf 102762974726248130400518164) (lf 8265123235300205346880) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 679987) (lf 138004682752110) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 100062672109579) (lf 15973810286) (lf 1302673)) (node (lf 1466419) (lf 1117024657037197352) (lf 1466419) (lf 1466419)) (node (lf 12765570287955624935450) (lf 8412724220483030745172) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 25636487262) (lf 855768600991186956) (lf 25636487262) (lf 25636487262))) (node (node (lf 14429905047) (lf 1035945571368353878) (lf 14429905047) (lf 14429905047)) (node (lf 1581121) (lf 100060390441014) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 1130488177992351752) (lf 7181475939) (lf 7181475939)) (node (lf 3424553) (lf 8781415873493153955862) (lf 3424553) (lf 3424553))) (node (node (lf 3422904355) (lf 119857237147706) (lf 3422904355) (lf 3422904355)) (node (lf 8486466157489704943750) (lf 116553870278714) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13355938164155175485482) (lf 1130494776941264932) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3408225) (lf 107763145932836) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221568645) (lf 10470121578) (lf 13557497930) (lf 13221568645)) (node (lf 1062946280693907596) (lf 7114014760) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 65427317907479) (lf 1116998268758081600) (lf 65427317907479) (lf 65427317907479)) (node (lf 2023543) (lf 81372987424776) (lf 2023543) (lf 2023543))) (node (node (lf 3288473613) (lf 126450682773515) (lf 3288473613) (lf 3288473613)) (node (lf 11946721428) (lf 1035922479140782124) (lf 11946721428) (lf 11946721428)) (node (lf 761947) (lf 9150566962934502342742) (lf 761947) (lf 761947)) (node (lf 3318163) (lf 96766418878476) (lf 3318163) (lf 3318163))) (node (node (lf 972878684649324680) (lf 1117018059967332363) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5033746499) (lf 954863182198407222) (lf 5033746499) (lf 5033746499)) (node (lf 125909316706469) (lf 1130494775330652172) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408183) (lf 747682203089240090) (lf 3408183) (lf 3408183))) (node (node (lf 125905692565667) (lf 1116998271174115392) (lf 125905692565667) (lf 125905692565667)) (node (lf 119860392116362) (lf 1008923970718318650) (lf 119860392116362) (lf 119860392116362)) (node (lf 62129856929895) (lf 1130514568285077542) (lf 62129856929895) (lf 62129856929895)) (node (lf 3441003) (lf 882809991709884454) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1630343) (lf 126450682626059) (lf 13289111622) (lf 1630343)) (node (lf 16040452267) (lf 126450682888232) (lf 16040452267) (lf 16040452267)) (node (lf 9076798002144061571222) (lf 1117010363385823304) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 7305658325498614562824) (lf 16577650871) (lf 16577650871))) (node (node (lf 14161191059) (lf 1008911876090232843) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 1008900880974020652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690001951) (lf 8486511200076538052698) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162383) (lf 122055186694156) (lf 3162383) (lf 3162383))) (node (node (lf 86322065875085) (lf 116558702215208) (lf 86322065875085) (lf 86322065875085)) (node (lf 6778560579) (lf 8043744286519220420662) (lf 6778560579) (lf 6778560579)) (node (lf 128108608643271) (lf 1130500273559961622) (lf 128108608643271) (lf 128108608643271)) (node (lf 3162439) (lf 999890383049900064) (lf 3162439) (lf 3162439))) (node (node (lf 88859811120685952352403462) (lf 1080980469271363668) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 1035953265466703930) (lf 7449731143) (lf 7449731143)) (node (lf 131957436235982) (lf 101166881873968) (lf 131957436235982) (lf 131957436235982)) (node (lf 3252619) (lf 12349423658) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441023) (lf 12752126000) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 125354795417700) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 8412670166292385923136) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837104) (lf 130854232694894) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 95118293049477) (lf 1035922479140667403) (lf 111063962566726) (lf 95118293049477)) (node (lf 132503030849709) (lf 119853881704488) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711885015) (lf 8265105231896812109908) (lf 16711885015) (lf 16711885015)) (node (lf 761917) (lf 107761266884616) (lf 761917) (lf 761917))) (node (node (lf 14295408773) (lf 136347495497739) (lf 14295408773) (lf 14295408773)) (node (lf 1414162721943142426) (lf 9150566939844758159404) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1585320401457315872) (lf 9150666047623862812768) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3178785) (lf 122055723565076) (lf 3178785) (lf 3178785))) (node (node (lf 14966841503) (lf 954863187030343734) (lf 14966841503) (lf 14966841503)) (node (lf 56630687899719) (lf 1116992771199942710) (lf 56630687899719) (lf 56630687899719)) (node (lf 136905372803303) (lf 1130525562596212762) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490133) (lf 7305658340891777351716) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1089541) (lf 105563586388032) (lf 122058542874718) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 1116987273641295912) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 119311307415701) (lf 8855419045659984740416) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023635) (lf 1130525565549002822) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 9060286522) (lf 1433739) (lf 1433739)) (node (lf 1499315) (lf 8043600165833586163756) (lf 1499315) (lf 1499315)) (node (lf 121510733439179) (lf 9150593983432754987092) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248952545) (lf 9395503116) (lf 17248952545) (lf 17248952545))) (node (node (lf 12416376981) (lf 1008926172627337306) (lf 12416376981) (lf 12416376981)) (node (lf 175926222913568) (lf 1026920777309962294) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504023779) (lf 1130496974085505032) (lf 15504023779) (lf 15504023779)) (node (lf 3244331) (lf 12349259798) (lf 3244331) (lf 3244331))) (node (node (lf 15235063971) (lf 10469851194) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 125351037042746) (lf 48933166948361) (lf 48933166948361)) (node (lf 893035) (lf 138001058660388) (lf 893035) (lf 893035)) (node (lf 3375461) (lf 828755801064947750) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074183301) (lf 136349911933048) (lf 14899675230) (lf 11074183301)) (node (lf 3288719403) (lf 954868679756480552) (lf 3288719403) (lf 3288719403)) (node (lf 122610110881991) (lf 1008922871206674504) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147447) (lf 82472499068936) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731940489) (lf 131948912001035) (lf 9731940489) (lf 9731940489)) (node (lf 65424633159703) (lf 864785691287486508) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305051) (lf 8855446079352376918102) (lf 15101305051) (lf 15101305051)) (node (lf 3514795) (lf 12349177868) (lf 3514795) (lf 3514795))) (node (node (lf 50031738740763) (lf 1117019160485757030) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 1026920777310076982) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 138001461116940) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391803) (lf 104465953931290) (lf 3391803) (lf 3391803))) (node (node (lf 125905692565637) (lf 123155772080200) (lf 125905692565637) (lf 125905692565637)) (node (lf 6241689613) (lf 1080981565829988410) (lf 6241689613) (lf 6241689613)) (node (lf 7584211047) (lf 1130534359494672422) (lf 7584211047) (lf 7584211047)) (node (lf 3342703) (lf 108862791794726) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9740205138888510980100) (lf 136348502523944) (lf 972888582937837642) (lf 9740205138888510980100)) (node (lf 1450033) (lf 963886874261880872) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 1117012562409111624) (lf 1777753) (lf 1777753)) (node (lf 1693419988264583256) (lf 8781397851398063046664) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013756563) (lf 105560230330379) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1080958476085690412) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376087583) (lf 8486529214475047567450) (lf 6376087583) (lf 6376087583)) (node (lf 3293455) (lf 9932374036) (lf 3293455) (lf 3293455))) (node (node (lf 120956816408724) (lf 136349911810088) (lf 120956816408724) (lf 120956816408724)) (node (lf 55531042054213) (lf 963870382929657910) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805324288199) (lf 1130512368188047382) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342663) (lf 11811553312) (lf 3342663) (lf 3342663))) (node (node (lf 1035923583015338118) (lf 1026938373254447190) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 1117019159478976570) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 882802291840155696) (lf 1974385) (lf 1974385)) (node (lf 3449251) (lf 909831589742592042) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 9060024331) (lf 108863462883376) (lf 1335429)) (node (lf 95669055742090) (lf 1080990364876013670) (lf 95669055742090) (lf 95669055742090)) (node (lf 1744981) (lf 9150539929242110165056) (lf 1744981) (lf 1744981)) (node (lf 958563) (lf 111063426048074) (lf 958563) (lf 958563))) (node (node (lf 774704907479523466) (lf 100064886734902) (lf 130855172161606) (lf 774704907479523466)) (node (lf 132503030833297) (lf 1117015860944044072) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711950553) (lf 8855401042256591503444) (lf 16711950553) (lf 16711950553)) (node (lf 2056413) (lf 1044943974328483848) (lf 2056413) (lf 2056413))) (node (node (lf 14295408773) (lf 1035944469373550603) (lf 14295408773) (lf 14295408773)) (node (lf 106115691372719) (lf 9150593961442522431532) (lf 106115691372719) (lf 106115691372719)) (node (lf 1153045214564942040) (lf 9150666049822886068324) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293473) (lf 6125012669280108625942) (lf 3293473) (lf 3293473))) (node (node (lf 1297089471455674384) (lf 1026920781068402742) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 98531217821735768226848774) (lf 963875879145439290) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136355549880550) (lf 138000118136864) (lf 136355549880550) (lf 136355549880550)) (node (lf 3359067) (lf 828759099465662500) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4630585349) (lf 116558702215179) (lf 972885284000301124) (lf 4630585349)) (node (lf 97318390292645) (lf 100062672109608) (lf 97318390292645) (lf 97318390292645)) (node (lf 972894631594852500) (lf 1008911876761583680) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 2056371) (lf 1130525565817438282) (lf 2056371) (lf 2056371))) (node (node (lf 1695879) (lf 117653516009483) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 8855256905078282829868) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675210) (lf 1035944469642133588) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162371) (lf 7231871351402665394188) (lf 3162371) (lf 3162371))) (node (node (lf 14564139159) (lf 1035951066443415563) (lf 14564139159) (lf 14564139159)) (node (lf 106115624272048) (lf 7822284278442500816950) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007331) (lf 1130512367248523272) (lf 15504007331) (lf 15504007331)) (node (lf 3391789) (lf 127556100734998) (lf 3391789) (lf 3391789))) (node (node (lf 12013887651) (lf 954868684588482624) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061188648968) (lf 136347495497786) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 7584194605) (lf 138004279885860) (lf 7584194605) (lf 7584194605)) (node (lf 3506533) (lf 7305703377987562766374) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1105927) (lf 94560953106443) (lf 127557845844056) (lf 1105927)) (node (lf 7449468971) (lf 105560230330408) (lf 7449468971) (lf 7449468971)) (node (lf 119311441649815) (lf 1080980466318344264) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798679) (lf 9127067656) (lf 7986798679) (lf 7986798679))) (node (node (lf 1543675923) (lf 105557948628999) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 8265006130714777223212) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101304989) (lf 9150611998930776129622) (lf 15101304989) (lf 15101304989)) (node (lf 3211529) (lf 891817189219811340) (lf 3211529) (lf 3211529))) (node (node (lf 87421711769747) (lf 136347495776263) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161600707) (lf 1116992771199664182) (lf 14161600707) (lf 14161600707)) (node (lf 1062975421309026468) (lf 1130488178797658132) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522875) (lf 107762474844186) (lf 3522875) (lf 3522875))) (node (node (lf 30239321546787) (lf 131951865233480) (lf 30239321546787) (lf 30239321546787)) (node (lf 1495254456089526284) (lf 119853881704506) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7449960551) (lf 1130511270018580522) (lf 7449960551) (lf 7449960551)) (node (lf 3457393) (lf 15570616358) (lf 3457393) (lf 3457393)))) (node (node (node (lf 106507) (lf 94561892663307) (lf 1900734) (lf 106507)) (node (lf 35737416622121) (lf 116555346772008) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287348809) (lf 1080987063388209224) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905775456473) (lf 828759097586614280) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 151734014066692) (lf 116557561364552) (lf 151734014066692) (lf 151734014066692)) (node (lf 16711622839) (lf 954857686116761644) (lf 16711622839) (lf 16711622839)) (node (lf 123710025162911) (lf 8855473103149164445786) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277077) (lf 8781415872393642328084) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 94568469561388) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 981884781439172662) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 1130534358420930582) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457353) (lf 111063425695776) (lf 3457353) (lf 3457353))) (node (node (lf 22542605918217) (lf 1117010365802020950) (lf 22542605918217) (lf 22542605918217)) (node (lf 1071978770998051014) (lf 954868679756546112) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1657386792662171696) (lf 1130514568956166192) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3187075) (lf 111062083518506) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3441021) (lf 891813893100847152) (lf 155653)) (node (lf 1333091880732508168) (lf 1080983767806247002) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 102157552558725185994768402) (lf 1035933474257174592) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 132507192074417) (lf 1130534360165761072) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1269899) (lf 94567328710700) (lf 130857454518382) (lf 1269899)) (node (lf 62126769446953) (lf 1035945568885194792) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526426865737) (lf 1117018059967332424) (lf 66526426865737) (lf 66526426865737)) (node (lf 1153058410315186360) (lf 12349145096) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10537312403) (lf 123154631229512) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 8486466138791496826924) (lf 16711688377) (lf 16711688377)) (node (lf 1004422578034032798) (lf 1026943867457142880) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277079) (lf 882809990501924884) (lf 3277079) (lf 3277079))) (node (node (lf 6375596059) (lf 1035922482765021228) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276495052932) (lf 8855446061760190873654) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266394278) (lf 1130500273828397082) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3457357) (lf 13288128544) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1204363) (lf 94568469331979) (lf 8781623053369664536624) (lf 1204363)) (node (lf 26941055131661) (lf 864785690750451752) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726248130400632900) (lf 963875880487796800) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974899) (lf 122058542325854) (lf 974899) (lf 974899))) (node (node (lf 81605370723245044590002182) (lf 963870381587218443) (lf 15571026008) (lf 81605370723245044590002182)) (node (lf 8855301943827497320592) (lf 1117019159478976552) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232909840411) (lf 981901274113589332) (lf 52232909840411) (lf 52232909840411)) (node (lf 210014640652382) (lf 130851011411976) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 84023517546408279781031942) (lf 1008923973335646294) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105565935485086) (lf 1116987273641803820) (lf 105565935485086) (lf 105565935485086)) (node (lf 140752589652184) (lf 16845881461) (lf 140752589652184) (lf 140752589652184)) (node (lf 3260711) (lf 90170020102166) (lf 3260711) (lf 3260711))) (node (node (lf 2885984291) (lf 10469572666) (lf 2885984291) (lf 2885984291)) (node (lf 1035941177349128326) (lf 105560230330426) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355938164705535475754) (lf 138002265882656) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3539291) (lf 12349374500) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9463472261) (lf 125354795368459) (lf 999907981276201030) (lf 9463472261)) (node (lf 130303739076749) (lf 119852807700520) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232775720983) (lf 9150611986836148224064) (lf 52232775720983) (lf 52232775720983)) (node (lf 991349) (lf 1130534363252768862) (lf 991349) (lf 991349))) (node (node (lf 1187857) (lf 123154631229498) (lf 1187857) (lf 1187857)) (node (lf 12349489316) (lf 981879282807029804) (lf 12349489316) (lf 12349489316)) (node (lf 1810525) (lf 8412697199984778100822) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 7453250294686092181516) (lf 3252619) (lf 3252619))) (node (node (lf 101165137297544) (lf 1117015860944044043) (lf 101165137297544) (lf 101165137297544)) (node (lf 1597507) (lf 8486367065097252634678) (lf 1597507) (lf 1597507)) (node (lf 13134604257418382180388) (lf 1130534357481406472) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3309873) (lf 15570485270) (lf 3309873) (lf 3309873))) (node (node (lf 88255274378863047984037892) (lf 1035933477881299008) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 120410416439491) (lf 116555346772026) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175177901) (lf 138001461329958) (lf 16175177901) (lf 16175177901)) (node (lf 3457383) (lf 972878685722574886) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1122439) (lf 117656804573224) (lf 13154893892) (lf 1122439)) (node (lf 16040468655) (lf 119852807815208) (lf 16040468655) (lf 16040468655)) (node (lf 135804116066455) (lf 1035945568885194824) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130743) (lf 6272640657369000624136) (lf 16712130743) (lf 16712130743))) (node (node (lf 10134659219) (lf 954868679756480523) (lf 10134659219) (lf 10134659219)) (node (lf 105015642841239) (lf 9150449846254446313516) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338139) (lf 1117010363385987158) (lf 6510338139) (lf 6510338139)) (node (lf 3195149) (lf 1044942875085275148) (lf 3195149) (lf 3195149))) (node (node (lf 981871590655615114) (lf 10469457960) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1613893) (lf 954863183674900534) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 1130493676490096662) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473729) (lf 101166210138144) (lf 3473729) (lf 3473729))) (node (node (lf 88859811084653856798556166) (lf 1026937273742819412) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6375989323) (lf 123152416636986) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 1130525563669954602) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3391859) (lf 96768432144426) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548875) (lf 3359103) (lf 127555698294832) (lf 548875)) (node (lf 58827831894059) (lf 123155772162144) (lf 58827831894059) (lf 58827831894059)) (node (lf 14295916691) (lf 7896161332227578953792) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011731837160) (lf 1507445) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9887652990688889487364) (lf 981879286095626284) (lf 122058944790596) (lf 9887652990688889487364)) (node (lf 91882494649641645491191824) (lf 1008926169741606952) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14564384981) (lf 131948912394312) (lf 14564384981) (lf 14564384981)) (node (lf 2056411) (lf 1071957875511640072) (lf 2056411) (lf 2056411))) (node (node (lf 1286293) (lf 9329000520) (lf 1286293) (lf 1286293)) (node (lf 1414163272303001626) (lf 8486484153190006341676) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 53332690018337) (lf 9150621011627589025888) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195163) (lf 107762072190996) (lf 3195163) (lf 3195163))) (node (node (lf 14966579355) (lf 100066027585590) (lf 14966579355) (lf 14966579355)) (node (lf 47833655337027) (lf 9150611981338590085174) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870067985174806694) (lf 1130512368456482842) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3391829) (lf 15972810784) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597587) (lf 10469457931) (lf 111063426596938) (lf 1597587)) (node (lf 26941055082509) (lf 1035922479140667432) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307530437) (lf 8412697187890150195264) (lf 119311307530437) (lf 119311307530437)) (node (lf 13651122103079349665842) (lf 13154295876) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1433745) (lf 1116992772206690358) (lf 1433745) (lf 1433745)) (node (lf 3959873587) (lf 819749694074175532) (lf 3959873587) (lf 3959873587)) (node (lf 12765561280206010400794) (lf 8486511196778003169364) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 17249018097) (lf 7453178237092054122508) (lf 17249018097) (lf 17249018097))) (node (node (lf 118209782145171) (lf 1117010364392734806) (lf 118209782145171) (lf 118209782145171)) (node (lf 35738221944865) (lf 954863182198292534) (lf 35738221944865) (lf 35738221944865)) (node (lf 6778806339) (lf 137997836353544) (lf 6778806339) (lf 6778806339)) (node (lf 3457321) (lf 828759098526138390) (lf 3457321) (lf 3457321))) (node (node (lf 11208532131) (lf 123155772080186) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 117653516124218) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 1130496975964553252) (lf 1941613) (lf 1941613)) (node (lf 3440993) (lf 108862657576996) (lf 3440993) (lf 3440993)))) (node (node (node (lf 10000375941) (lf 131951865233419) (lf 999910180299456586) (lf 10000375941)) (node (lf 1062944631225090188) (lf 131948912001064) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151174) (lf 9150666030031676768320) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 991351) (lf 5682272789415183171592) (lf 991351) (lf 991351))) (node (node (lf 2214731785) (lf 126453166161978) (lf 2214731785) (lf 2214731785)) (node (lf 12349374612) (lf 94565114003500) (lf 12349374612) (lf 12349374612)) (node (lf 6510321749) (lf 8412724221582542372950) (lf 6510321749) (lf 6510321749)) (node (lf 3326211) (lf 8781442889593360089100) (lf 3326211) (lf 3326211))) (node (node (lf 118759605059720) (lf 1117018061242564708) (lf 118759605059720) (lf 118759605059720)) (node (lf 5570617411) (lf 963870381587365942) (lf 5570617411) (lf 5570617411)) (node (lf 130307766132933) (lf 1130496974353940492) (lf 130307766132933) (lf 130307766132933)) (node (lf 3424567) (lf 10335027226) (lf 3424567) (lf 3424567))) (node (node (lf 15369281699) (lf 116558702215240) (lf 15369281699) (lf 15369281699)) (node (lf 981897982089117834) (lf 1026938369496236090) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211051) (lf 16845684774) (lf 7584211051) (lf 7584211051)) (node (lf 3457387) (lf 12752044070) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1122313) (lf 7113867271) (lf 972886383914582086) (lf 1122313)) (node (lf 12819226791) (lf 7114129448) (lf 12819226791) (lf 12819226791)) (node (lf 9076770979996205891734) (lf 1008926169741606984) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2039929) (lf 7453232278088559411208) (lf 2039929) (lf 2039929))) (node (node (lf 10403111059) (lf 1026926274868150283) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 1026915279751938092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510338079) (lf 1008926170412744794) (lf 6510338079) (lf 6510338079)) (node (lf 3211535) (lf 15570403340) (lf 3211535) (lf 3211535))) (node (node (lf 121506572230797) (lf 119857237147688) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042021443) (lf 8265105215404137693238) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108608643239) (lf 138001058545686) (lf 128108608643239) (lf 128108608643239)) (node (lf 3227975) (lf 1071947978161569824) (lf 3227975) (lf 3227975))) (node (node (lf 127005875298467) (lf 1117009266290393172) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 125351439925306) (lf 7449862223) (lf 7449862223)) (node (lf 131957436235950) (lf 138001058758704) (lf 131957436235950) (lf 131957436235950)) (node (lf 3375481) (lf 999900283755282474) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1106053) (lf 3473791) (lf 972881984928546864) (lf 1106053)) (node (lf 90068884532267569981440010) (lf 1080989265364385892) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569923) (lf 8486457142587358347328) (lf 14698569923) (lf 14698569923)) (node (lf 1153054011731804336) (lf 138004682702958) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 6346382602072256233604) (lf 94567328989228) (lf 118760544075846) (lf 6346382602072256233604)) (node (lf 132504104607919) (lf 1080983764853276712) (lf 132504104607919) (lf 132504104607919)) (node (lf 136904298930389) (lf 8412679184486756958292) (lf 136904298930389) (lf 136904298930389)) (node (lf 1711431637323710524) (lf 1044942874816839688) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1745045) (lf 136348770959432) (lf 1745045) (lf 1745045)) (node (lf 4362575931) (lf 8412724198492798189612) (lf 4362575931) (lf 4362575931)) (node (lf 1585320401323098144) (lf 9150621013826612281444) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3211553) (lf 15570468884) (lf 3211553) (lf 3211553))) (node (node (lf 999903581552459926) (lf 963870386285101110) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98530627489893313900199942) (lf 9150666024534118629430) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803301) (lf 138004279803930) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359063) (lf 91270471270436) (lf 3359063) (lf 3359063)))) (node (node (node (lf 872488965) (lf 10470088776) (lf 15570813112) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 100060390408232) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510330671253) (lf 9150566950839874437184) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023603) (lf 138004280164422) (lf 2023603) (lf 2023603))) (node (node (lf 1695883) (lf 4832313355) (lf 1695883) (lf 1695883)) (node (lf 1466531) (lf 8264961094718503436332) (lf 1466531) (lf 1466531)) (node (lf 122610245066907) (lf 1026937270387376212) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248952513) (lf 90169349013516) (lf 17248952513) (lf 17248952513))) (node (node (lf 14563860629) (lf 1035947767908483083) (lf 14563860629) (lf 14563860629)) (node (lf 106115691389105) (lf 100062672142390) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 1130500272620437512) (lf 15369789635) (lf 15369789635)) (node (lf 3260715) (lf 972878684648833046) (lf 3260715) (lf 3260715))) (node (node (lf 11476983971) (lf 131951865233466) (lf 11476983971) (lf 11476983971)) (node (lf 1477229061188665412) (lf 126450682888250) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 7315742765) (lf 138001461313572) (lf 7315742765) (lf 7315742765)) (node (lf 3391845) (lf 8781415882289246978086) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221666949) (lf 136349911810059) (lf 1900728) (lf 13221666949)) (node (lf 3288719399) (lf 963875879145439272) (lf 3288719399) (lf 3288719399)) (node (lf 135804653084887) (lf 1026937269984591944) (lf 135804653084887) (lf 135804653084887)) (node (lf 974951) (lf 693629111553441800) (lf 974951) (lf 974951))) (node (node (lf 11879456909) (lf 131950724382778) (lf 11879456909) (lf 11879456909)) (node (lf 1396180759362289702) (lf 7822284272944942678060) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14832853205) (lf 9150593984532266614870) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 972878683977744396) (lf 3547567) (lf 3547567))) (node (node (lf 50031738707987) (lf 1117019159478976523) (lf 50031738707987) (lf 50031738707987)) (node (lf 14161584323) (lf 1035927976699035702) (lf 14161584323) (lf 14161584323)) (node (lf 1062977070778040516) (lf 1130514566540247052) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3440955) (lf 909828290133966874) (lf 3440955) (lf 3440955))) (node (node (lf 15369281669) (lf 125354795368520) (lf 15369281669) (lf 15369281669)) (node (lf 7315431437) (lf 1117010363385823290) (lf 7315431437) (lf 7315431437)) (node (lf 62129856897103) (lf 1130500274902138922) (lf 62129856897103) (lf 62129856897103)) (node (lf 3375473) (lf 1044943976341749798) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79791760605864921497911300) (lf 136347495235595) (lf 999910180702109770) (lf 79791760605864921497911300)) (node (lf 26941189365801) (lf 981901273039798312) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332287348821) (lf 1026943867054456904) (lf 53332287348821) (lf 53332287348821)) (node (lf 206716307144792) (lf 828755799051681800) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14161240211) (lf 1080969471201902603) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 1116987273641525292) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 105784551419033653416149022) (lf 1026940568922259546) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178773) (lf 90169885884436) (lf 3178773) (lf 3178773))) (node (node (lf 120956816408716) (lf 819749700650844204) (lf 120956816408716) (lf 120956816408716)) (node (lf 46734143692805) (lf 9150548930943806783542) (lf 46734143692805) (lf 46734143692805)) (node (lf 128108608413863) (lf 1130514567211335702) (lf 128108608413863) (lf 128108608413863)) (node (lf 3375433) (lf 1071953475719790624) (lf 3375433) (lf 3375433))) (node (node (lf 1035927981061849222) (lf 1035945572509204566) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 131948912394298) (lf 14966972615) (lf 14966972615)) (node (lf 62129856946225) (lf 1130511270421233712) (lf 62129856946225) (lf 62129856946225)) (node (lf 3473785) (lf 972881984525893674) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597573) (lf 105562176487435) (lf 8781541988576371720240) (lf 1597573)) (node (lf 94569476931722) (lf 1117019161895043174) (lf 94569476931722) (lf 94569476931722)) (node (lf 51132995625029) (lf 8043744292016778559552) (lf 51132995625029) (lf 51132995625029)) (node (lf 958547) (lf 138002266832970) (lf 958547) (lf 958547))) (node (node (lf 774704907278172292) (lf 864791188308672523) (lf 118760812511306) (lf 774704907278172292)) (node (lf 132504104607889) (lf 1080989262411497512) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867454570708) (lf 9150548947436481200212) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2105581) (lf 111059801817096) (lf 2105581) (lf 2105581))) (node (node (lf 1237015) (lf 1117009264881107028) (lf 1237015) (lf 1237015)) (node (lf 106115691372703) (lf 1026915280154820652) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709958095064) (lf 1117019159479009382) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195173) (lf 84672461881366) (lf 3195173) (lf 3195173))) (node (node (lf 10625756967207516225552) (lf 100066027978806) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768159698950) (lf 981890277923356730) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355549880548) (lf 138000520839200) (lf 136355549880548) (lf 136355549880548)) (node (lf 3391835) (lf 7305703376888051138596) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1409392645) (lf 116558702665812) (lf 127556503666756) (lf 1409392645)) (node (lf 97318390292621) (lf 1080963973643681832) (lf 97318390292621) (lf 97318390292621)) (node (lf 990909030104334484) (lf 8855446067257749012544) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1859795) (lf 1130534361910591562) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 119852807700491) (lf 1433759) (lf 1433759)) (node (lf 12416606373) (lf 9150404810258172526636) (lf 12416606373) (lf 12416606373)) (node (lf 9224371956933029675162) (lf 9150621005030519259220) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3187075) (lf 91268860657676) (lf 3187075) (lf 3187075))) (node (node (lf 12416360585) (lf 123152416636939) (lf 12416360585) (lf 12416360585)) (node (lf 1153027620231119024) (lf 7896071254737473241142) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1876069) (lf 1130514566271811592) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 107762206408726) (lf 3457325) (lf 3457325))) (node (node (lf 15235113123) (lf 963875883843240000) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 963886874261880890) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 1130534359360454692) (lf 893029) (lf 893029)) (node (lf 3539301) (lf 96768163708966) (lf 3539301) (lf 3539301)))) (node (node (node (lf 73735) (lf 3892641803) (lf 1071975470918910040) (lf 73735)) (node (lf 7449468967) (lf 1080969471201902632) (lf 7449468967) (lf 7449468967)) (node (lf 118211661586583) (lf 1117009263874179144) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 828752500516749320) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812111379) (lf 105562176553024) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 8412580083304722071596) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832803997) (lf 1035945569153761366) (lf 14832803997) (lf 14832803997)) (node (lf 3227913) (lf 909831587729326092) (lf 3227913) (lf 3227913))) (node (node (lf 120407194837147) (lf 136348770959466) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235342531) (lf 7896161326730020814902) (lf 15235342531) (lf 15235342531)) (node (lf 1062977070777794724) (lf 1130496974890811412) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3350935) (lf 1044942876024799258) (lf 3350935) (lf 3350935))) (node (node (lf 30239724216359) (lf 136349911810120) (lf 30239724216359) (lf 30239724216359)) (node (lf 12249124504285399777292) (lf 1080983764853276730) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 61030076833871) (lf 1130512369530224682) (lf 61030076833871) (lf 61030076833871)) (node (lf 3482023) (lf 130853024677926) (lf 3482023) (lf 3482023)))) (node (node (node (lf 221195) (lf 94567328596012) (lf 15973466222) (lf 221195)) (node (lf 35737416605737) (lf 1080980466318344232) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769431) (lf 1117015860944044104) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956185305) (lf 7305703361494888349704) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1243039678052057092) (lf 117656804573256) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953526455) (lf 8855392013067104190508) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926708973774) (lf 9150621008329054142554) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293461) (lf 96766955749396) (lf 3293461) (lf 3293461))) (node (node (lf 2214846491) (lf 954857689472204844) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 8855419040162426601526) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805726941383) (lf 137999044313114) (lf 135805726941383) (lf 135805726941383)) (node (lf 3195211) (lf 1556512) (lf 3195211) (lf 3195211))) (node (node (lf 26940786663433) (lf 1008926173768187994) (lf 26940786663433) (lf 26940786663433)) (node (lf 1728595) (lf 963875879145504832) (lf 1728595) (lf 1728595)) (node (lf 202317723697200) (lf 16845766704) (lf 202317723697200) (lf 202317723697200)) (node (lf 3219847) (lf 130853293113386) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 286725) (lf 3473789) (lf 12349472816) (lf 286725)) (node (lf 1333091880732491784) (lf 1117012564825276506) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14430150867) (lf 105560230395968) (lf 14430150867) (lf 14430150867)) (node (lf 141303419363505) (lf 16845881528) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1400971) (lf 954857688331354156) (lf 108864805060676) (lf 1400971)) (node (lf 62126769446929) (lf 117654858416168) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526963769417) (lf 126450951569480) (lf 66526963769417) (lf 66526963769417)) (node (lf 1153058410315055288) (lf 972878683709308936) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 117108525670547) (lf 125353386082376) (lf 117108525670547) (lf 117108525670547)) (node (lf 2039993) (lf 963864885371519020) (lf 2039993) (lf 2039993)) (node (lf 1843297) (lf 8855464099248444571744) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 909831588266197012) (lf 3293463) (lf 3293463))) (node (node (lf 6375596055) (lf 94568469839916) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276495052932) (lf 9150593966940080570422) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8781695141208057757862) (lf 138001058578458) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3490125) (lf 14496235552) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1335435) (lf 94568470110252) (lf 1071984266475061296) (lf 1335435)) (node (lf 59926672416811) (lf 94562832187432) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762974726248130400632852) (lf 8855401031261475225664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 811091) (lf 138003609010270) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 981884780365135883) (lf 130856380121176) (lf 1187979)) (node (lf 1080969475564880016) (lf 131948912394280) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 12765570287955625001034) (lf 8855419056655101018196) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 25636552814) (lf 82472767504396) (lf 25636552814) (lf 25636552814))) (node (node (lf 14429642899) (lf 1008923970718318603) (lf 14429642899) (lf 14429642899)) (node (lf 864796144030826654) (lf 9150666019036560490540) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1859683) (lf 1130480481410842632) (lf 1859683) (lf 1859683)) (node (lf 3309863) (lf 91269531746326) (lf 3309863) (lf 3309863))) (node (node (lf 6644080675) (lf 116558702215226) (lf 6644080675) (lf 6644080675)) (node (lf 1035945575395639430) (lf 1080969471201902650) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13355938164705535279146) (lf 2056224) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 3211615) (lf 127555698196516) (lf 3211615) (lf 3211615)))) (node (node (node (lf 10000343173) (lf 126454307012619) (lf 127556637884486) (lf 10000343173)) (node (lf 792728653582860428) (lf 123151745237032) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106488855) (lf 9150620994035402981440) (lf 48934106488855) (lf 48934106488855)) (node (lf 958565) (lf 828739306377019400) (lf 958565) (lf 958565))) (node (node (lf 1140957193) (lf 125351036928011) (lf 1140957193) (lf 1140957193)) (node (lf 12349489300) (lf 1008900880973905964) (lf 12349489300) (lf 12349489300)) (node (lf 6510321755) (lf 8486484176279750525014) (lf 6510321755) (lf 6510321755)) (node (lf 3260675) (lf 8781415867995595816972) (lf 3260675) (lf 3260675))) (node (node (lf 118757323341960) (lf 1035953265466703883) (lf 118757323341960) (lf 118757323341960)) (node (lf 4765294659) (lf 864791191127326774) (lf 4765294659) (lf 4765294659)) (node (lf 128108474425541) (lf 1130488178260787212) (lf 128108474425541) (lf 128108474425541)) (node (lf 3326257) (lf 130851950936086) (lf 3326257) (lf 3326257))) (node (node (lf 10773348921001831055364) (lf 105563586117696) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 113263322349706) (lf 1080980466318344250) (lf 113263322349706) (lf 113263322349706)) (node (lf 15906676909) (lf 1130511269750145062) (lf 15906676909) (lf 15906676909)) (node (lf 3359083) (lf 127555698212902) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1237127) (lf 123154362794024) (lf 127556503715908) (lf 1237127)) (node (lf 11745452199) (lf 123151745351720) (lf 11745452199) (lf 11745452199)) (node (lf 9076798002144061571270) (lf 117654858416200) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 828753600028393480) (lf 16577781975) (lf 16577781975))) (node (node (lf 10403094675) (lf 963875879145439243) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 954857684640268332) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690001999) (lf 9150666042126304673878) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244301) (lf 108861046964236) (lf 3244301) (lf 3244301))) (node (node (lf 981870491076804746) (lf 105563585773608) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 46734143692867) (lf 8855392018564662329398) (lf 46734143692867) (lf 46734143692867)) (node (lf 13208400238163494748198) (lf 1130494776001740822) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522881) (lf 891803990382395424) (lf 3522881) (lf 3522881))) (node (node (lf 88859811120682653817520134) (lf 1035944472997576788) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 7449731147) (lf 1080987063388209210) (lf 7449731147) (lf 7449731147)) (node (lf 132507192058063) (lf 138004279935018) (lf 132507192058063) (lf 132507192058063)) (node (lf 3424627) (lf 7969786166841337839658) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 1071957878195994672) (lf 286739)) (node (lf 58827831861283) (lf 1080987066341130336) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698602707) (lf 8043735284817523802176) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464107210014896) (lf 2056376) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 86321394720901) (lf 1008900880973791243) (lf 15570862148) (lf 86321394720901)) (node (lf 91882494649641645491159056) (lf 1026940568519524392) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 136904298930391) (lf 136347495776328) (lf 136904298930391) (lf 136904298930391)) (node (lf 893021) (lf 12751798280) (lf 893021) (lf 893021))) (node (node (lf 14295474325) (lf 131950455947336) (lf 14295474325) (lf 14295474325)) (node (lf 1414163272302936090) (lf 981879283881033772) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 53332555800609) (lf 1080987063388291168) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244315) (lf 108861583835156) (lf 3244315) (lf 3244315))) (node (node (lf 12819095703) (lf 864791194482769974) (lf 12819095703) (lf 12819095703)) (node (lf 56629748359235) (lf 9150620988537844842550) (lf 56629748359235) (lf 56629748359235)) (node (lf 132506789404901) (lf 1130514567479771162) (lf 132506789404901) (lf 132506789404901)) (node (lf 3424597) (lf 828753601907441700) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1597603) (lf 10470121530) (lf 1556664) (lf 1597603)) (node (lf 33538393350157) (lf 94565113888808) (lf 33538393350157) (lf 33538393350157)) (node (lf 117112149942421) (lf 8486484164185122619456) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056439) (lf 1130514570432561222) (lf 2056439) (lf 2056439))) (node (node (lf 1695889) (lf 1116992771199516683) (lf 1695889) (lf 1695889)) (node (lf 3691405331) (lf 7084369473998944649260) (lf 3691405331) (lf 3691405331)) (node (lf 12765570287405265141786) (lf 1008922871877861460) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 17249018081) (lf 747674506507845644) (lf 17249018081) (lf 17249018081))) (node (node (lf 7896026205551422750854) (lf 1117010363385823243) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926223011888) (lf 981884780365168694) (lf 175926223011888) (lf 175926223011888)) (node (lf 7181492323) (lf 1130493675550572552) (lf 7181492323) (lf 7181492323)) (node (lf 3522857) (lf 96767089967126) (lf 3522857) (lf 3522857))) (node (node (lf 11476967587) (lf 125354795368506) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 119852807815226) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584194667) (lf 792723702222815268) (lf 7584194667) (lf 7584194667)) (node (lf 3490145) (lf 118758262374436) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074117765) (lf 131951865454704) (lf 127556906319946) (lf 11074117765)) (node (lf 1062946280693858444) (lf 136347495383080) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511405016791359471638) (lf 963886874261880904) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147495) (lf 675614713043927048) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 7114014731) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 1080958476085575724) (lf 1499191) (lf 1499191)) (node (lf 794717) (lf 8486511197877514797142) (lf 794717) (lf 794717)) (node (lf 3449251) (lf 104465953816588) (lf 3449251) (lf 3449251))) (node (node (lf 118759605043336) (lf 126450951569419) (lf 118759605043336) (lf 118759605043336)) (node (lf 6644359235) (lf 981884780365283382) (lf 6644359235) (lf 6644359235)) (node (lf 130307766132901) (lf 792710508083281932) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522871) (lf 91269800181786) (lf 3522871) (lf 3522871))) (node (node (lf 11611185285) (lf 117658213859400) (lf 11611185285) (lf 11611185285)) (node (lf 5033730061) (lf 1035945568885194810) (lf 5033730061) (lf 5033730061)) (node (lf 62129856929871) (lf 1130525563401519142) (lf 62129856929871) (lf 62129856929871)) (node (lf 3539307) (lf 1071961176059789350) (lf 3539307) (lf 3539307)))) (node (node (node (lf 40134926016521) (lf 7113867275) (lf 127556637933638) (lf 40134926016521)) (node (lf 16040452263) (lf 131948912115752) (lf 16040452263) (lf 16040452263)) (node (lf 9076798002144061472918) (lf 1035947767908483144) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693419988264583256) (lf 91268592222216) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013723795) (lf 1035933474257109003) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 1035922479140896812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087639) (lf 8855446081551400173658) (lf 6376087639) (lf 6376087639)) (node (lf 3244303) (lf 130851279847436) (lf 3244303) (lf 3244303))) (node (node (lf 121506572181645) (lf 10469851176) (lf 121506572181645) (lf 121506572181645)) (node (lf 5704851525) (lf 8412679167994082541622) (lf 5704851525) (lf 5704851525)) (node (lf 131407277777095) (lf 138001461198870) (lf 131407277777095) (lf 131407277777095)) (node (lf 3260743) (lf 792726996127137824) (lf 3260743) (lf 3260743))) (node (node (lf 127005875364007) (lf 981902376980660310) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 1080989262411497530) (lf 13893198023) (lf 13893198023)) (node (lf 131957436039342) (lf 104465416757296) (lf 131957436039342) (lf 131957436039342)) (node (lf 3408249) (lf 127555698245674) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1138821) (lf 3506559) (lf 127556100948016) (lf 1138821)) (node (lf 783720904639398026) (lf 1117018062383415396) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698569875) (lf 954868681233039424) (lf 14698569875) (lf 14698569875)) (node (lf 1153054011597586608) (lf 138001864179780) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 702640716170477700) (lf 1116987273641295883) (lf 122059079008326) (lf 702640716170477700)) (node (lf 106114751766673) (lf 1117012562409111592) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272277) (lf 8486466160781729382484) (lf 15101272277) (lf 15101272277)) (node (lf 2105595) (lf 108860778528776) (lf 2105595) (lf 2105595))) (node (node (lf 10537312389) (lf 963886877550231636) (lf 10537312389) (lf 10537312389)) (node (lf 4094124077) (lf 1008900881645305900) (lf 4094124077) (lf 4094124077)) (node (lf 123710025212121) (lf 1080989262411546724) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244321) (lf 130851816718356) (lf 3244321) (lf 3244321))) (node (node (lf 53330676293649) (lf 981884784794615862) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217785703672605851654) (lf 105557948629050) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957033582820) (lf 1130534358689366042) (lf 131957033582820) (lf 131957033582820)) (node (lf 3408215) (lf 7969741127546529169444) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409359877) (lf 10470121544) (lf 130854635896942) (lf 1409359877)) (node (lf 90673421238057828838834188) (lf 981884780365135912) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 990910679573217476) (lf 8412724209487914467392) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 2056419) (lf 1130534361642156102) (lf 2056419) (lf 2056419))) (node (node (lf 1302663) (lf 116553870163979) (lf 1302663) (lf 1302663)) (node (lf 1466515) (lf 8412535047308448284716) (lf 1466515) (lf 1466515)) (node (lf 122610245001371) (lf 8855464092651374805076) (lf 122610245001371) (lf 122610245001371)) (node (lf 17248821441) (lf 828753600296828940) (lf 17248821441) (lf 17248821441))) (node (node (lf 12416376969) (lf 119853881704459) (lf 12416376969) (lf 12416376969)) (node (lf 141300197744817) (lf 1116992771199549494) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789603) (lf 138001058430984) (lf 15369789603) (lf 15369789603)) (node (lf 3326251) (lf 999900282413105174) (lf 3326251) (lf 3326251))) (node (node (lf 12013854883) (lf 136349911810106) (lf 12013854883) (lf 12013854883)) (node (lf 12101460469257547055112) (lf 7114129466) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 7584194661) (lf 1130514568150859812) (lf 7584194661) (lf 7584194661)) (node (lf 3424613) (lf 828759099599880230) (lf 3424613) (lf 3424613)))) (node (node (node (lf 13221798021) (lf 136349911965816) (lf 15973417070) (lf 13221798021)) (node (lf 7449485359) (lf 981890277923356712) (lf 7449485359) (lf 7449485359)) (node (lf 122610110881943) (lf 1035944469373550664) (lf 122610110881943) (lf 122610110881943)) (node (lf 974935) (lf 84671522357256) (lf 974935) (lf 974935))) (node (node (lf 11879456905) (lf 136347495383051) (lf 11879456905) (lf 11879456905)) (node (lf 1396180759362289686) (lf 7896071249239915102252) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 14832853149) (lf 8486529212276024311894) (lf 14832853149) (lf 14832853149)) (node (lf 3383707) (lf 127555697999884) (lf 3383707) (lf 3383707))) (node (node (lf 10404224882845061103626) (lf 1117019160754192486) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 15235326147) (lf 100062672257078) (lf 15235326147) (lf 15235326147)) (node (lf 1062977070778040484) (lf 16845471756) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3473723) (lf 12349292570) (lf 3473723) (lf 3473723))) (node (node (lf 1026915284114751620) (lf 126454307012680) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1495254456089526340) (lf 1008926169741606970) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 7584211023) (lf 138001058709546) (lf 7584211023) (lf 7584211023)) (node (lf 3408241) (lf 118758396592166) (lf 3408241) (lf 3408241)))) (node (node (node (lf 79174032212100) (lf 136348770959400) (lf 14497071192) (lf 79174032212100)) (node (lf 35737416622125) (lf 1008922871206674472) (lf 35737416622125) (lf 35737416622125)) (node (lf 48934106603593) (lf 1035951066443415624) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303956300009) (lf 93467615510536) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 7748434236364146507923) (lf 1116998268757737483) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526455) (lf 7896161321232462676012) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195735) (lf 8855464095949909688410) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195157) (lf 91269397528596) (lf 3195157) (lf 3195157))) (node (node (lf 990878240020267148) (lf 94568469446700) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6778691653) (lf 8265123229802647207990) (lf 6778691653) (lf 6778691653)) (node (lf 131407143526599) (lf 16845553686) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408201) (lf 12752191520) (lf 3408201) (lf 3408201))) (node (node (lf 1035927981531652230) (lf 117658214023254) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 136347495776314) (lf 16040714439) (lf 16040714439)) (node (lf 202317723713644) (lf 1130512369932877872) (lf 202317723713644) (lf 202317723713644)) (node (lf 3506553) (lf 108863060230186) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204359) (lf 126452897726475) (lf 118759067680816) (lf 1204359)) (node (lf 95668988559498) (lf 136349911810154) (lf 95668988559498) (lf 95668988559498)) (node (lf 51133264076869) (lf 8265105220901695832128) (lf 51133264076869) (lf 51133264076869)) (node (lf 958515) (lf 1556597) (lf 958515) (lf 958515))) (node (node (lf 139275) (lf 100060390408199) (lf 122059347443786) (lf 139275)) (node (lf 864788446912544912) (lf 1117018059967332392) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1794139) (lf 8265123246295321624660) (lf 1794139) (lf 1794139)) (node (lf 2105565) (lf 118756383326216) (lf 2105565) (lf 2105565))) (node (node (lf 10256632915856606773254) (lf 1117009263874179083) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864796144030826654) (lf 9150611975841031946284) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564942040) (lf 9150666050922397696102) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309861) (lf 747680004065984534) (lf 3309861) (lf 3309861))) (node (node (lf 10625756967207516225552) (lf 1080963976596946998) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 127008023044291) (lf 1008911876090232890) (lf 127008023044291) (lf 127008023044291)) (node (lf 61030211084331) (lf 16845832224) (lf 61030211084331) (lf 61030211084331)) (node (lf 3440987) (lf 96768029491236) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2483134469) (lf 119857237549146) (lf 1071964475802632260) (lf 2483134469)) (node (lf 95119232770189) (lf 1116992771199516712) (lf 95119232770189) (lf 95119232770189)) (node (lf 990910679573102740) (lf 9150593972437638709312) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1859763) (lf 16846143582) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 119856096297018) (lf 1695903) (lf 1695903)) (node (lf 12416606357) (lf 94562832302124) (lf 12416606357) (lf 12416606357)) (node (lf 9224371956933029609626) (lf 1080980466318524500) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 6494019602851450667020) (lf 3195139) (lf 3195139))) (node (node (lf 14563844233) (lf 1080987063388209163) (lf 14563844233) (lf 14563844233)) (node (lf 140750441922744) (lf 8043645207327418089526) (lf 140750441922744) (lf 140750441922744)) (node (lf 13134604257418382426180) (lf 16845438984) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3522861) (lf 108861718052886) (lf 3522861) (lf 3522861))) (node (node (lf 1351717) (lf 981890282352754752) (lf 1351717) (lf 1351717)) (node (lf 6107553867) (lf 981901273039798330) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 1130496976098770982) (lf 7315693613) (lf 7315693613)) (node (lf 3359079) (lf 7969786164642314584102) (lf 3359079) (lf 3359079)))) (node (node (node (lf 188423) (lf 9328607272) (lf 127558248497246) (lf 188423)) (node (lf 11879702699) (lf 1116998268757737512) (lf 11879702699) (lf 11879702699)) (node (lf 135804653068487) (lf 981902372551442504) (lf 135804653068487) (lf 135804653068487)) (node (lf 7986667575) (lf 7305649318299359805448) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812127763) (lf 105557948629003) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 8486367059599694495788) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008927827197329564) (lf 8855473100950141190230) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3260681) (lf 12751831052) (lf 3260681) (lf 3260681))) (node (node (lf 120407060603027) (lf 1117024657037197323) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 8043735279319965663286) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 138001461182484) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 108861986488346) (lf 3375425) (lf 3375425))) (node (node (lf 56628540153895) (lf 963886878959517780) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495254456089477132) (lf 1117012562409111610) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 7449960527) (lf 1130514568553513002) (lf 7449960527) (lf 7449960527)) (node (lf 3506545) (lf 828759099868315690) (lf 3506545) (lf 3506545)))) (node (node (node (lf 352267) (lf 864785690750451719) (lf 127557845893208) (lf 352267)) (node (lf 62125695672361) (lf 1117009263874179112) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526426882121) (lf 1035953265466703944) (lf 66526426882121) (lf 66526426882121)) (node (lf 141303956185273) (lf 96766150443016) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 151738241949700) (lf 117657073008712) (lf 151738241949700) (lf 151738241949700)) (node (lf 136902151184567) (lf 9150539918246993887276) (lf 136902151184567) (lf 136902151184567)) (node (lf 1008928926708973726) (lf 1080983764853407834) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162391) (lf 8781442893991406600212) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 963864888726962220) (lf 2214846487) (lf 2214846487)) (node (lf 125358554259650) (lf 9150566945342316298294) (lf 125358554259650) (lf 125358554259650)) (node (lf 131407143297191) (lf 1130493676758532122) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375437) (lf 15570812960) (lf 3375437) (lf 3375437))) (node (node (lf 26940786647049) (lf 1026940572277702746) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839167571) (lf 981890277923422272) (lf 5839167571) (lf 5839167571)) (node (lf 132507192107241) (lf 1130525564072607792) (lf 132507192107241) (lf 132507192107241)) (node (lf 3375485) (lf 8781623050071129653290) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 972878686393663536) (lf 548869)) (node (lf 1400875) (lf 1026943870812586080) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 1080969471201968192) (lf 14698586323) (lf 14698586323)) (node (lf 132507057856689) (lf 138001998348358) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1663115) (lf 963864884028997643) (lf 111063828348996) (lf 1663115)) (node (lf 91880723694654925561987088) (lf 1080981565829988392) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 123709622509781) (lf 1080990361923141704) (lf 123709622509781) (lf 123709622509781)) (node (lf 1121531562716496056) (lf 999900281473581064) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14295408787) (lf 126450682888203) (lf 14295408787) (lf 14295408787)) (node (lf 16711688377) (lf 8855401020266358947884) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051161) (lf 9150612004428334268512) (lf 53332690051161) (lf 53332690051161)) (node (lf 3326231) (lf 12751896596) (lf 3326231) (lf 3326231))) (node (node (lf 10671579287) (lf 1080958479038808108) (lf 10671579287) (lf 10671579287)) (node (lf 125358554259588) (lf 1026920777712959542) (lf 125358554259588) (lf 125358554259588)) (node (lf 9076843046387410583718) (lf 138001461231642) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342675) (lf 14898937888) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1597579) (lf 100066027552779) (lf 107764891713604) (lf 1597579)) (node (lf 24741897609229) (lf 963864884028997672) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726246480931749908) (lf 9150548936441364922432) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 811059) (lf 16846225598) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 1008906378532012043) (lf 130856782774366) (lf 1187975)) (node (lf 1080969475564863632) (lf 136347495776296) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12765570287955625000986) (lf 9150566961834990714964) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 25636552798) (lf 6272586616372495335436) (lf 25636552798) (lf 25636552798))) (node (node (lf 14429708439) (lf 1035945568885194763) (lf 14429708439) (lf 14429708439)) (node (lf 105015575691422) (lf 864791188308705334) (lf 105015575691422) (lf 105015575691422)) (node (lf 6913040483) (lf 1130485978969063432) (lf 6913040483) (lf 6913040483)) (node (lf 3408169) (lf 6494019608349008805910) (lf 3408169) (lf 3408169))) (node (node (lf 2886000675) (lf 117658213859386) (lf 2886000675) (lf 2886000675)) (node (lf 1035945575865442438) (lf 1116998268757737530) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13355929156955920744490) (lf 138003608223776) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3318163) (lf 972881984123240484) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 10469851147) (lf 1071965575314260038) (lf 11074084997)) (node (lf 1062946280693907620) (lf 126450682773544) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232641372183) (lf 1080969471202246720) (lf 52232641372183) (lf 52232641372183)) (node (lf 958549) (lf 76974940848136) (lf 958549) (lf 958549))) (node (node (lf 2214731789) (lf 125353654517818) (lf 2214731789) (lf 2214731789)) (node (lf 101167016476820) (lf 1026915279751823404) (lf 101167016476820) (lf 101167016476820)) (node (lf 6241869909) (lf 981902373625217110) (lf 6241869909) (lf 6241869909)) (node (lf 3285391) (lf 828759097855049740) (lf 3285391) (lf 3285391))) (node (node (lf 118759605059732) (lf 1117018060974129252) (lf 118759605059732) (lf 118759605059732)) (node (lf 5570601027) (lf 9150449851752004452406) (lf 5570601027) (lf 5570601027)) (node (lf 128108474425509) (lf 1130493675819008012) (lf 128108474425509) (lf 128108474425509)) (node (lf 3359031) (lf 1044953870872805398) (lf 3359031) (lf 3359031))) (node (node (lf 11611185315) (lf 1080969474155085888) (lf 11611185315) (lf 11611185315)) (node (lf 119860593516682) (lf 1117009263874179130) (lf 119860593516682) (lf 119860593516682)) (node (lf 1957999) (lf 1130512369261789222) (lf 1957999) (lf 1957999)) (node (lf 3391851) (lf 1071957877524906022) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1368199) (lf 126452897726504) (lf 1071964476205285444) (lf 1368199)) (node (lf 12819226795) (lf 125351037042728) (lf 12819226795) (lf 12819226795)) (node (lf 8191327264458147414166) (lf 1080981565829988424) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 855775197792616456) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013707411) (lf 981890277923356683) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 963864884029227052) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338135) (lf 8412724223781565628506) (lf 6510338135) (lf 6510338135)) (node (lf 3260685) (lf 118756651761676) (lf 3260685) (lf 3260685))) (node (node (lf 981871590588432522) (lf 10469572648) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530236715075) (lf 9150539923744552026166) (lf 55530236715075) (lf 55530236715075)) (node (lf 13208400242012120989734) (lf 1130496975025029142) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3547567) (lf 11140382752) (lf 3547567) (lf 3547567))) (node (node (lf 88859811120685952419553286) (lf 116558702395476) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6375989319) (lf 1117015860944044090) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058031) (lf 1130534359763107882) (lf 132507192058031) (lf 132507192058031)) (node (lf 3506547) (lf 104465954062378) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 548883) (lf 3408255) (lf 909831590145245232) (lf 548883)) (node (lf 90067113590792198824411146) (lf 1117015863360159840) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134467) (lf 8265096213702441074752) (lf 14430134467) (lf 14430134467)) (node (lf 1085498367919587504) (lf 138003608961118) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 95118293082253) (lf 1008900883859898412) (lf 130855037943876) (lf 95118293082253)) (node (lf 106114751783085) (lf 1035947767908483112) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101272279) (lf 1117024657037197384) (lf 15101272279) (lf 15101272279)) (node (lf 892989) (lf 127556100620296) (lf 892989) (lf 892989))) (node (node (lf 1220741) (lf 136348502523976) (lf 1220741) (lf 1220741)) (node (lf 11584825526706189451290) (lf 8855419034664868462636) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1585320401457348696) (lf 1117015860944126048) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3277083) (lf 118757188632596) (lf 3277083) (lf 3277083))) (node (node (lf 14966579351) (lf 100066027700278) (lf 14966579351) (lf 14966579351)) (node (lf 47834058006599) (lf 1080963973644107830) (lf 47834058006599) (lf 47834058006599)) (node (lf 136904835916005) (lf 16845586458) (lf 136904835916005) (lf 136904835916005)) (node (lf 3473749) (lf 855775199671664676) (lf 3473749) (lf 3473749)))) (node (node (node (lf 7158066364012550996100) (lf 105563585773579) (lf 118760007991384) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 1080958476085461032) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 121510599237829) (lf 981890278997311552) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023651) (lf 16845946950) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 105557411708939) (lf 1302667) (lf 1302667)) (node (lf 3959840787) (lf 819749695013699628) (lf 3959840787) (lf 3959840787)) (node (lf 122610379350219) (lf 8855446078252865290324) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249018049) (lf 101164465258508) (lf 17249018049) (lf 17249018049))) (node (node (lf 10134659209) (lf 1008926169741606923) (lf 10134659209) (lf 10134659209)) (node (lf 175926223011872) (lf 1008906378532044854) (lf 175926223011872) (lf 175926223011872)) (node (lf 6913024035) (lf 1130494775062216712) (lf 6913024035) (lf 6913024035)) (node (lf 3195179) (lf 8781442895090918227990) (lf 3195179) (lf 3195179))) (node (node (lf 12013838499) (lf 126454307012666) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964745) (lf 123151745351738) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315742821) (lf 1130500274499485732) (lf 7315742821) (lf 7315742821)) (node (lf 3514795) (lf 15570599972) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 136349911810055) (lf 14497022040) (lf 13221601413)) (node (lf 1433647) (lf 105557948629032) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 981901273039798344) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147479) (lf 7305586267904576503816) (lf 8121147479) (lf 8121147479))) (node (node (lf 3288604689) (lf 9329000506) (lf 3288604689) (lf 3288604689)) (node (lf 30239992635415) (lf 1116987273641410604) (lf 30239992635415) (lf 30239992635415)) (node (lf 761941) (lf 1008923971389489238) (lf 761941) (lf 761941)) (node (lf 3482023) (lf 909828289194442764) (lf 3482023) (lf 3482023))) (node (node (lf 1269787) (lf 1080990361923141643) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1008906378532159542) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1130500272888872972) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 93468823470106) (lf 3359035) (lf 3359035))) (node (node (lf 15369347237) (lf 119857237147720) (lf 15369347237) (lf 15369347237)) (node (lf 7315480589) (lf 117654858416186) (lf 7315480589) (lf 7315480589)) (node (lf 62129856929839) (lf 138004279902246) (lf 62129856929839) (lf 62129856929839)) (node (lf 3285391) (lf 107763280150566) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061023700435124228) (lf 9329000488) (lf 13557547082) (lf 9740061023700435124228)) (node (lf 16040583343) (lf 136347495497768) (lf 16040583343) (lf 16040583343)) (node (lf 9076798001593970114710) (lf 119853881704520) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 206716307161204) (lf 7969741112153366380552) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14161207443) (lf 105560230330375) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 94565114118188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376087631) (lf 9150593986731289870426) (lf 6376087631) (lf 6376087631)) (node (lf 3260687) (lf 82473304375316) (lf 3260687) (lf 3260687))) (node (node (lf 86321998758028) (lf 131951865233448) (lf 86321998758028) (lf 86321998758028)) (node (lf 6778593349) (lf 8486466144289054965814) (lf 6778593349) (lf 6778593349)) (node (lf 131407277777063) (lf 1130511268676403222) (lf 131407277777063) (lf 131407277777063)) (node (lf 3293511) (lf 1071950177184858144) (lf 3293511) (lf 3293511))) (node (node (lf 819750800901554310) (lf 1008923974744932438) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 1117018059967332410) (lf 14966972619) (lf 14966972619)) (node (lf 131407076245678) (lf 138001461411888) (lf 131407076245678) (lf 131407076245678)) (node (lf 3424633) (lf 1071957877793341482) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204357) (lf 3539327) (lf 107763951239216) (lf 1204357)) (node (lf 783720904639398026) (lf 126454307045478) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 8043744303020015894674) (lf 8855392024062220468288) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974965) (lf 138001998397510) (lf 974965) (lf 974965))) (node (node (lf 774698310208405636) (lf 1116987274916986924) (lf 15570878534) (lf 774698310208405636)) (node (lf 132504104607917) (lf 1080987063388209192) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711885013) (lf 963886875604074580) (lf 16711885013) (lf 16711885013)) (node (lf 2056429) (lf 7969885227341442498568) (lf 2056429) (lf 2056429))) (node (node (lf 14295474325) (lf 981901273039798283) (lf 14295474325) (lf 14295474325)) (node (lf 4362575917) (lf 8855446056262632734764) (lf 4362575917) (lf 4362575917)) (node (lf 141302345490649) (lf 1117018059967381604) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277089) (lf 1044953870738587668) (lf 3277089) (lf 3277089))) (node (node (lf 1297071879269629968) (lf 1008906382558887990) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 98531217821732469624815622) (lf 954868679756480570) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355080093924) (lf 137999849668640) (lf 136355080093924) (lf 136355080093924)) (node (lf 3490135) (lf 8781415881189735350308) (lf 3490135) (lf 3490135)))) (node (node (node (lf 2483101701) (lf 116558702215175) (lf 13154844740) (lf 2483101701)) (node (lf 90673421238059478307602444) (lf 1026920777309929512) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 990910679573217428) (lf 8486511185782886891584) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 2056403) (lf 16845979722) (lf 2056403) (lf 2056403))) (node (node (lf 1433735) (lf 116557561364538) (lf 1433735) (lf 1433735)) (node (lf 12282388643) (lf 819749697295401004) (lf 12282388643) (lf 12282388643)) (node (lf 120410684874907) (lf 9150611997831264501844) (lf 120410684874907) (lf 120410684874907)) (node (lf 1157561459784024256) (lf 855775198061051916) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14563860617) (lf 1117012562409111563) (lf 14563860617) (lf 14563860617)) (node (lf 141300197695665) (lf 864791188845625398) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 138001461084168) (lf 15504007363) (lf 15504007363)) (node (lf 3375405) (lf 12751912982) (lf 3375405) (lf 3375405))) (node (node (lf 15235080355) (lf 105563585839168) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061188665352) (lf 131948912115770) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 925805) (lf 1130525563267301412) (lf 925805) (lf 925805)) (node (lf 3457381) (lf 855780697364103206) (lf 3457381) (lf 3457381)))) (node (node (node (lf 7231862348606289805445) (lf 94560953106439) (lf 999917876880851032) (lf 7231862348606289805445)) (node (lf 3154468903) (lf 1008911876090232872) (lf 3154468903) (lf 3154468903)) (node (lf 135804250415303) (lf 116555346772040) (lf 135804250415303) (lf 135804250415303)) (node (lf 974903) (lf 891787497707929608) (lf 974903) (lf 974903))) (node (node (lf 1204243) (lf 136348770959418) (lf 1204243) (lf 1204243)) (node (lf 11437512780695877238806) (lf 8043645201829859950636) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305045) (lf 1026938369899003990) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 1071957875780075532) (lf 3178761) (lf 3178761))) (node (node (lf 10404368998033136959498) (lf 131948912394251) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624729795) (lf 1080963973643829302) (lf 13624729795) (lf 13624729795)) (node (lf 1044961022799544484) (lf 1130525561656688652) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3506491) (lf 909831588668850202) (lf 3506491) (lf 3506491))) (node (node (lf 1368103) (lf 10469851208) (lf 1368103) (lf 1368103)) (node (lf 1495245658788495372) (lf 1035947767908483130) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 7584210991) (lf 138001461362730) (lf 7584210991) (lf 7584210991)) (node (lf 3441009) (lf 122056931524646) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1138699) (lf 819749699509993516) (lf 14899724382) (lf 1138699)) (node (lf 62125695688749) (lf 1026937269984591912) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526426882133) (lf 123152416637000) (lf 66526426882133) (lf 66526426882133)) (node (lf 141303956299961) (lf 8781415865796572561416) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1220629) (lf 1116998270033264704) (lf 1220629) (lf 1220629)) (node (lf 1515703) (lf 8265096202707324796972) (lf 1515703) (lf 1515703)) (node (lf 123710025162959) (lf 9150612001129799385178) (lf 123710025162959) (lf 123710025162959)) (node (lf 3227925) (lf 6494019607249497178132) (lf 3227925) (lf 3227925))) (node (node (lf 120956816359564) (lf 864785696924631084) (lf 120956816359564) (lf 120956816359564)) (node (lf 55531042021381) (lf 8412697182392592056374) (lf 55531042021381) (lf 55531042021381)) (node (lf 131407143526567) (lf 1130525562327777302) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424585) (lf 1507360) (lf 3424585) (lf 3424585))) (node (node (lf 26940786663461) (lf 1080981568782991446) (lf 26940786663461) (lf 26940786663461)) (node (lf 16040845519) (lf 1117024657037197370) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792662171696) (lf 909823889604427824) (lf 1657386792662171696) (lf 1657386792662171696)) (node (lf 3539321) (lf 8781541985277836836906) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335431) (lf 131950455947275) (lf 15570698288) (lf 1335431)) (node (lf 1417261) (lf 1117024659453182064) (lf 1417261) (lf 1417261)) (node (lf 51133264076821) (lf 8412679173491640680512) (lf 51133264076821) (lf 51133264076821)) (node (lf 974947) (lf 2056382) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 100064618414134) (lf 130855440597066) (lf 385055)) (node (lf 1080969475564880044) (lf 126450951569448) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 51133398278171) (lf 8412697198885266473044) (lf 51133398278171) (lf 51133398278171)) (node (lf 1941725) (lf 122054918258696) (lf 1941725) (lf 1941725))) (node (node (lf 10256777031044682629126) (lf 1117009265149542484) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105565935550638) (lf 9150620983040286703660) (lf 105565935550638) (lf 105565935550638)) (node (lf 140752589668572) (lf 1117024657037197418) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162407) (lf 10066591766) (lf 3162407) (lf 3162407))) (node (node (lf 1335331) (lf 1116992773615976502) (lf 1335331) (lf 1335331)) (node (lf 127008023109831) (lf 1026926274868150330) (lf 127008023109831) (lf 127008023109831)) (node (lf 61030076604459) (lf 16845881376) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473755) (lf 7969786163542802956324) (lf 3473755) (lf 3473755)))) (node (node (node (lf 4630683653) (lf 123155772399712) (lf 13289062470) (lf 4630683653)) (node (lf 97318390243469) (lf 105557411708968) (lf 97318390243469) (lf 97318390243469)) (node (lf 1761367) (lf 1026926275271098432) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 2056424) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 123151745236999) (lf 1695919) (lf 1695919)) (node (lf 12013838485) (lf 954857684640153644) (lf 12013838485) (lf 12013838485)) (node (lf 9224362949183415074970) (lf 1117009263874359380) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3219847) (lf 828755799320117260) (lf 3219847) (lf 3219847))) (node (node (lf 14564139157) (lf 1117015860944044039) (lf 14564139157) (lf 14564139157)) (node (lf 140750441922736) (lf 8265006136212335362102) (lf 140750441922736) (lf 140750441922736)) (node (lf 13134604257418382426148) (lf 1130522262853320712) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3178801) (lf 118757322850326) (lf 3178801) (lf 3178801))) (node (node (lf 55528357437477) (lf 1008911880117026880) (lf 55528357437477) (lf 55528357437477)) (node (lf 7181393995) (lf 1008922871206674490) (lf 7181393995) (lf 7181393995)) (node (lf 892973) (lf 1130500274633703462) (lf 892973) (lf 892973)) (node (lf 3408231) (lf 104465954029606) (lf 3408231) (lf 3408231)))) (node (node (node (lf 319495) (lf 9060286504) (lf 1071978769453793374) (lf 319495)) (node (lf 11879702695) (lf 116553870278696) (lf 11879702695) (lf 11879702695)) (node (lf 122609976533143) (lf 1008923970718318664) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130791) (lf 90169080578056) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570224147) (lf 105562444988480) (lf 5570224147) (lf 5570224147)) (node (lf 101717107859607) (lf 864785693569187884) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826911) (lf 9150621006130030886998) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 1071961174314958860) (lf 3293449) (lf 3293449))) (node (node (lf 711654513434574986) (lf 94568469332008) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 15235375299) (lf 8265096208204882935862) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 1130488178931875862) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408193) (lf 11006148640) (lf 3408193) (lf 3408193))) (node (node (lf 56628003266595) (lf 981901277469032532) (lf 56628003266595) (lf 56628003266595)) (node (lf 1695823) (lf 1026943867054456890) (lf 1695823) (lf 1695823)) (node (lf 7449960495) (lf 16845717546) (lf 7449960495) (lf 7449960495)) (node (lf 3539313) (lf 855780697632538666) (lf 3539313) (lf 3539313)))) (node (node (node (lf 614411) (lf 864785690750451723) (lf 127558248546398) (lf 614411)) (node (lf 62126769446957) (lf 981902372551442472) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287332425) (lf 125351439925320) (lf 53332287332425) (lf 53332287332425)) (node (lf 136904835801273) (lf 7969786148149640167432) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1220755) (lf 119855827861576) (lf 1220755) (lf 1220755)) (node (lf 16711622839) (lf 8043744281021662281772) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926708908190) (lf 1117012562409242714) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 104465953882132) (lf 3211543) (lf 3211543))) (node (node (lf 6375612447) (lf 981879287236476972) (lf 6375612447) (lf 6375612447)) (node (lf 116561454579844) (lf 8412724203990356328502) (lf 116561454579844) (lf 116561454579844)) (node (lf 135805189808295) (lf 1130494776270176282) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391821) (lf 13153894432) (lf 3391821) (lf 3391821))) (node (node (lf 1333091880732508196) (lf 1035947771532460122) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6107603027) (lf 1008911876090298432) (lf 6107603027) (lf 6107603027)) (node (lf 132507192107185) (lf 127555160940592) (lf 132507192107185) (lf 132507192107185)) (node (lf 3391869) (lf 104465954111536) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p32870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ca8fbc0a3072a1bb48fac7e90ed547ce0d381e2a3e31a2c1e351ef8d2a18e431682ef06820c7a8f6d16504ce00a410e51e784ce08728c2c68b07ca0fa46fc91131be9351e2cf834909460f023a1c08323091afe3a191c5231e466c35f8d471ba9476606b80dd235636026a3d19b0e861afc135869500fa351c1a0831f06460b341728179032206248ec51d381ba1b1a552caa50412292a6b4c06f000604726b1c04721c9351e8cd87431bd61afe8e2918f04d6019c34c868b05b60c9c0f780af017a05e40c88189005a067c0d581730796358c35f8d831a9e36bc6e98dfd1bf2128c113897e8d7f01748ef8d6923a61afc11082231a8d474e12a8da31b1a38e406783eb235d35a634c81730d16352c6d58d811bba378c11584a312fd358e0c680af231e358c6b3474384d6019c8e981ab1ad209ac8cd86950e8605e40c8818d03120d0418f82cd23cd47ae8f180a28d8f1b1c05151e98fd21c028f3c08123a2477c8ec8deaa3cb29642e58a5aa3b309546b58d9d1b0a017406e80cf023a47648f1c7010fd21bb2363c6c70ddd1d0e135869522d11b263648742800f001c1ca51e18b3e35ca8efc07b00fa36028eec0cd1a7947563fc86fca3a7474c13580670c7247540f751af80ba46ba8edc447024547666b58e0f00ba0fac05151d784d6019c6b4c2db03dd1c3e3e7870e8d7f096403e868b07ca167c58682110e5e1afc37580a3019e35ec2518da69ac700a48d5802d0d1602f40c8818d079635a46b18d5f1ae635dc110859f09462c328e9c63923a6475616d82c2945728b42ec8a2aa3a7006434b826b010247441239177012d47460d9821ca39f0ccc16d831e8d8f1b1c381811ca39b094c02f80a323061bb419486c3063e1c8416681e0a3970ca4166831e850f0a1c88681e0a3931fe438f51c78ff61c2a8e2c697049209340428267238706b410e47698ff21da28e0c7fb0dd546fe3888198a35b037402e91aca37b033c8dc516b8d2a45aa8ddc32301820ca41ef91b9832e028c8bfd17f0e2146de34581638106058a8dac6390c5a019403382ef22f546ce054829ca3631aec36b806ea35f037405191ad8dd21bac37686bb0d7e1b0c388870b0e0206640ab84e1023d46ae0c49164a353017c0fd811d03c21c0c3e78722a34f047403791a58dfa1fe436b51a386020c7a8d0c19701f2467e389919d8ff61bd28cdd19b0602384a8cdc31f05ee384a8c7c085231d46663648724a32f0c4c3495195901e464e40087c6a3231c9405186c90de146163459184a31f099c10c518d8dca462e36186f701f146260419184a30f069c0f0518581d6059a8c1c2872303028c39f917f8ff21ba28bec68b07ce0f8c71a91131c7545ee05a80b7064d45e62478468a2ef02a40558326a2eb019c1359173835607ba8b8c2f90d0545be033826b035607c28b6c8130fb317dc367c6cf0fb145ae05580d522d30d0419151678c96430635290c10cd90c86034834f0641459634591638106059a861c64b21850c8631b862d07460e941f98468863f0c8405d831ea2c309bc2f7915f817a0c8a3a6c48522411b4e369874ca2bb122434241b5836a06dc32046d18da21fd28adc75d065d456609482eea2af192c353512da25a1d3a366c7ef0d9a1d84196444b8cb20e44225515585620b128a9c66305f21a128a8c6630d5e0bf4342512b8d5644aa8a7d0f9005d1b5636a875ca29b1014244913aa297195c3535149865e0b548a3c75d0e8f20343a35145860a0b128a1c50f0f1620043d45141821a05c289fc405091644f626d913b821a10da89cc0bf064944de1808113058944d6330849122671abc898c3030d091f963f2862a8f1b1fc43c6512f8f421ebc3ab4799901a1e62896c80d0fd544ae2c88680a2531b343a582d4a24f112c3c48793901a1e4a892c29b052603022fec5fd0d41448e35185f5101620343e951218cda447e28787ab8fde1fc43d5511d8cae0b4a88dc64708ea0ff42115119802e00ac1bf5117810a06b488ac267042d444e04383ed06ae0f2a344c6ad0d11444635686b10b35443e144910d8e3e1fe439f510b815202b427f510980d20e8c33283a0a20f1db4882c7cf0e05440e1d191018ad215c432050ff816602e401750fd8c8a150c87dc6930f6a1fc440150f9835e06c432044678cca119c03483ed074543de03483ed074143d6305861504c643ce1fb80c0a1e303a420b50ef8c5e18ec23450ed8d5e1a22875c65f0d0d43a61a98355057e1902873c06301aa01d2872c06300e9438e3168469179d11b6236863108cd438634a86990a45437e69d84a31a8113f6034834f074513ee27e80bd09f5437620784110c7e436416150db8d260cb43ff88010ebd43660e981cb005d435e26483bf0b621294349879921ab20343fe50d384d2086210ac1b304294346321866f0a7e433e3f687b390021eca866c2310d261cec3ed8804a19718fc318818703120bb2864c4c9077e12aa863c4c5094d431607480f302e1430e33786a521831fac85fc80d101542f635682ff217712643424cd1a17632bc23b8cd0a17711ec2408c98a173190c3288670938f271c18989b2a16f1024205802ea16b0aac1898308a16716dc26683d4a16342c423d847d17fd42c65fd8485183942be8578b4b090a2daa857c47b08fa2d3a856cc27187a11e460450ab83ba07fa336c6430cd9) (ReplayFast.packedGroup 6 0x95c0d3807d0dde1c8c05181e90aba176c2f7917d1c85499e13091b4a38747a438651c18022028c8e086bc9b5f36bc6e9808523850b7616e82f2a4cb098c2f74239835a08e2931c3cb1bf149863ad87709ba3093c069925f1b7a09646e18dd10666180c152525f810208ec10c525d8c0617b292dc6eb01454966131860a9ab31bd407c41658d16356408e808301ae059292bc08521c54956069829c8473021411c821aa437486c0cb51d78356475a929c0dd02390abe03382aea4a306241308322841f01f4107524f915207fc39587f29153190c454524d86260cb2925c697049a092c924c25d043906a60d4923b00d60bdc923c7430c7218b40a1922d05d94916407875190021d42921c05b019605f40cb811d23d21c52920c26b064548fe6be923d81a608fc14e523b83520bdc6c251978102465a901c69902e228728cbc0d3047e480a8bcc86f0ec1456e0de82c8a1c706cc132821c9abb097c0f74d238cde202e34987ed10021ffa395c7db0e551fbe098833c8da31b443c842af84be45ca0d4c1a9055d0bce199831e83531a2c0d48bd90c6e468c4368d2302360c145fa88a90fd62034405915709be13b42718bcf21c6123c5f141a983521fbc1798b449153192c33747ef83520bcc18f8e0510da046c6918657060a31243f784df22ae456c40547ef8d1630bc31686371c4a13b42718c2322f230e203bc0771b7d1e6e18082c28e9f203c224c8010f350bce18082af8c72112470241a986520c4c18f886d1a46046c70281a905560c2c3a78759101a1d9c3f58817055e0c14179467185060cb2179d14b0d1633fc316863709be13b42718ce322f2343a157c6510cdd06a63458b7911520bcc194831f10da046c69183130c5a18dc6ae8b910c96465c185830d03520abc91d87610eca1fc43b387ef102e19c48ab847109be13b42348b70a4770174196832f04f609e40be8211023a47468f48730a32f192c194831f1a461d3c8adc80d0fd619ba6aec32914b30c7c1828e04945728843a7880d22b521be3f887ee90db361c3a18d6c8f171d0c6c245f390021e2a179c2f3234617ca435c10b058917ce31c8449858a48b46c242f38d2a0bcc138844914b20c0419e44499b0e1d0c52486390c5a0c4c2248a21147221ac176444994920c4c36a42f39b3e361c6918a490d162a4434a833f1bde29641958e0505e6087c8b48dd7044a21ac3a7880d0ffa465a179cdef1c0a0cac0678d870e8635b40be868b152221b434b8a2d05e6375c12482511456357406c886b0eb217cc3b38817089121ae5248a2105ee28e2224c6a50d52195c22484ef02450bce6c38743149221bc31c862d040e0c343ac8767102e17cc71486a504d2195c8e882f3147117ce3ac8767102e1e8c3a7880d0ffa1a2c54885f307d60f943538621095917ce12a8d2314921a2c548886d10d646042f991978992465a91cc21d1bad48de1998d848dab0cb436a874ea46b195427386a6a467485c70d51db9c360f947145169810645a28dac189064d45a610d8219005202ec8b24743830e1d0a515c0830d1603940b4816494430aac1854859901a202c8ab46f58dea1fec36c4857a31e09c434586390c6a18b48d1916923361afc12a91b5144228a4516885910ae28ac2e585dd0b16444c8ed9233246248b4162523382a247748c052319b02167c6c651db8c7245ac6b182c2a36b09c48b486bf234646d46e081f703f636c469a91db22d702a48b551db808e01d28b4d1a304e21a5413791db22d1437e86f8d28a3df05442788d90a3b709bc8d1918f04e21a2c31686950c6e02f40bc8189031a06442f791df068247bc2be831f08de0b348ed8e071c1e48c451484ed144d48c61f38279050235ac6c2844701ba048a8edc68b15ae2b542768e0ea3b309441298dbc9bb701746f18ddb23b206148ed521f87ce0f8c90f522f831a0b7419351ff81a247fa916c0e5235548ae18382ff063d48966d1817d1ae5484e91283269abf484c6af817b1ac148a60bc8d9902f605f46c087431acd356608e80dd01b235622f0c05f0dde1c8c05185e103d1489e10880a323821cba8d1c2f72345489617a83228d871a2c6ee91131bb51aee02f825501461bb436187210dd21aec39f91f3230e0b3418f83290ba20a328e6c08504ce086410e821f033e4732911c1a70abe07a2910c7e90e41486e38a92118fd21b6a8f6c05f03f6484203bd19b04aa1afc910922300ee47b40c6874305ba35fc18f8d97065205ec09a8d2f00b646e28f6c6bf00ee488c6b2921b02fa365a03bc07700f601f46bf8dbd031247b2911c0cf1b2d486e35f8d6500ba466c910825501461ba437686bb0d861c443808d9724360174345811d023e0b3421f831f0652067428284fb09ce3732910c68b07ca0fa490fcdc92226371a091c05d0146478c091521b81ae037490d521d901a1d3a90dd1ab1afd486605e8326a42f1a2c90ac087078d484e0be81811af5484601a806e9c5b37242af8e2c8dc71fec3715181a3020a22907c2cd230d48363458d7f1b1a157c8898d8aa1ab18ac34990d50fc1482e90386a6a413190c8ab92078d2643544055205a17e1ec2901c04d0125480602f91f2a21f372469d91f3019a443a8ffc0810086024a8fec699008601140ba51fb87ca0fa471651f98d8601ce37680a2800f028c37486ed0d761b0c36b876b000e)) (q (ReplayFast.packedGroup 6 0x1a5c6a286109b3f47ec71a83e11c751bf637e8e249b2300146bed2571bad354637480a29a8b1a5434b80051ad21852436cdb31c0a0b7c8b947e3a4ee375a002cdbb031a00146e14741a3be36040d38db08db746c437442899c0215b46fa40058fc602f405d82890bde15746dd818d0e8200140bc805b10da367c6c88e2500f6032c6a28db103f61b6a6a2c68b07c60f9c70d91131c2d1f8e1448dbb031a1f8c12986db9bde1b6c71347e39b7606346e142899b76063414486df9c52096c6e142899b7606347148dbb031a1d047128dd11b76063436f87e31a8a370c05d8d51051207ec0fc8dae9aa306346c8428987d605e402d807b01461ba43fc873f031a36c405d80af1bae37bc10c821f0ba20a226a2cdbb031a49ac6c347e39b76063493587e31b0d1b7e1f58dd124d605e405e80af00b61a2c36f81a91afe35148ef8d812462028c2cf911307961bb49068d8b06860d443f48d890ed649ba6a2d26b02f202f405d80b5015e016c10e925f047200b40cf8d451afa01e40fc8db10aba157c1d18d8a8dbf0fac6e8817900b601ec05187e30dd21fe43708dbb031a01ec05d80af1bae086492f821f0dbe35423f1c3eb1ba205e402d807b01461bac3fd877b0e1636ec0c680bd015e1a2c1e387e29bcb157c93747e380f60fac0bc8e1b0946167c3f14dd19b7606346e7c0cb1b3d36ee0028d749b6346440f147e38782003c0ab4741800a064437ec18f1ad91b6e05e80bb24b9079e0f3910d0519174e0c88d9e83cb045c21d403190021f8c31540059b4a387c0188dcb0322032c9358179017a02bc02d868b03ca1bf46d88dbb0e2a1c5c3f487cf0d821b6c38087210dde1d04002806f03f6076c0ec8d831bfa01ec06e80a300220f8c1a19262800b032c0bc80bd00b60004001811f000a07ec0ed8dfd01460f8c90b8df8800b10fc05e80bb016a016c0028daf1bfa095c8f984470aba0e9c6fa4005800a00040658179017a02ec02d8253051a028c0f185f10ba617b47204dbb819605e40cb4db1819605e490d8db88dfb07941668191019649ac0bc80bd016a016c1798d851c1e01ec06e8dbb1b6200dc0d08db90dae1fe435c86fd0022047c1a1843f088e0e847034dbba4d6361403d80cb02f202f4057805b047237548d6825701460f8c8f88e0883cb49ac0bc85e11b56360c6c2833303c936e602d81f9006e01ba6d5c0dd24851c8e06e807b0e460552018c3291a9e00c26d4c05b00e2364e36d87e90e2a06626c8c0bb015e067c0d392389a9f0b346a4c31f1c3d1c8e345870d0e161fa43fd87010e26047c382c199087e141427d40318652032c9358179015202ec02d8d9103ca35fc03d92530dfa1c0c3fc87cf0dc21b5c37785db014600c46d4803700de07f46e78dbf1b820a746e8821f01163522018c0cb015202bc02d870500de00c40198d49232e024c6df823d23b11c169358d7f00f60ca406580a9017609e46df9197053a352410f86df8066022a2edd21f24f507969358179017a02a405d80af0d1617842ed8d83035207946be8239054a364c3018d95078e48c20f2c0cb24d605e405e80bb00b607e40d087050dbe096c3d38d950e4a07922edc1790bc236ac065805b00f6494c37e87030ff21f3c36b86ef0e46176c6a79185006607e403745e1819607ec12987048bb7016c0bc92530e061f3c39186fd0ff21b5c3708dab019602f405d85db0bc21c14037825b000a00dc6dd81e583ca15742f745e1819602a405d805b03f20a74152821f247a178412d8dbb0c06379411c8db8a47b01ec05d80af033e001410e808b1a95178603d81790e4602f405d81e90aba17bc2f08dbb9bce08e46dd45db80b605e492987030f9e1ccc39186ef00f6032c05e80a90176069c12b80a303d2157414e85ef043e084493485db032238a26d5c0cb02f202a405d805b247e01ec92986fd0e061fe43e786d70dde1c8c399927f03f607e48c2925f053a0a9491e821f1b5636e40d382570c06084405181e90bb636ea8c2c179017a02ec6d781a704ae028c0f491850aba17bc7014d91865249ac34c817324fa48fc03d869924d605cc02d8179247e494c37e87f90dae1c0c3e7872324fe07e40fd87010fd21c3406e8d9102ae128c9408dfd032237ba940c0bb247a36dc0c88db2a4ff032c0bc80bd0176016c382806f04a6095c12d8005006e36bc0f2925f0aba17bc6f3523f819649ac0bc80bb247e1c1412982571b06497c6c0523fa4d602ec0fd81f9247d3646065926b02f2016c345927f0f9e1c0c38b9253024206646c6843f0a0a444c27d8d8b088e364293fc0cb0dba4a0493f523fa47e360a940c7230d3249ac0b980bd015e1a2c1e38037000a02ec6da928303f64a02941c0cb02f202f405d805b0e0a079412d855d1c3617bc8cd527f8d3249ac0b980bb00b601bc0fd81f924fe36d4940d23d1bf149fe05e80af23e149f69358179017a02bc02d868b1afe01ec06e92530e021fa4386815724fa0f1c6e4527d894649ee6e681911b8549e603e8ddea4ef09446f7527585ee0bb2939c2c1067949c605e80bb07c20f947188e430afb15f42f7521f8d16487a8b9c0bb016a45ca937c3ad0729469e2ae81f09ad302f405d856f0bdd1c1602d86df0f4e1c940f0800d000a469a36fc05b0dbe1c146b4517d87d645f2936c0cb1b4949ae0c48e1ea2ff028c8bf819ca4d3) (ReplayFast.packedGroup 6 0x1c1606680c51bbe37ec92f8d548db7087401683c88ba7128c109917d030601ec71d85d30db6377470d826b04c21c143b646db8ba6128c39145d38426128c71d86db1bba09648be818300f6016c2e980a30e0b032c6d145d38426128c71d86db1bba09640c1800500b61bb43f487010e42386c1938323059a1c142e98dc88db7084c2518e3b22fa060c03d87e30db61c2a3f1c0cd018a37e492f8d528edb37246fc872f83f61aea391c2671c351c2e02d808521c608746e4801f005a067c0d6825b1b6a07e46d8855d074638b2382c05b230e07ec70483331bf11b6e0598213094638ec8be818300f6016c871821d1b9206b412d8db5014607e401b86da8dfb0fc490b4213842638f2375c17b1b4d1b0e1998e0e8ba70b9492985d28afb016c1f391f900b61dac3908395075a37146f981a703f6078a003c3ad000d0e4e0028327059a1a5434b86151bf215bc1288dc9034e46a2109c4a30d16084c90a8e3684270fc471b41538442215a006c08504d20874016868b07e20f2a002c00d019a032c0028d9b02a6473c6ce41539b9e0036002926b017a02ec3458393001a362c889857d22e50036006839324d6001492b91df02f202f405d805b0d161bf40c8818f02a61b0c10991130e0a1c2c3fd86eb23b6028a382c15701ba35b237ec00524ae1bf436180bb017a0e4c0a9919b04b21f8c8e78dd48dfb1b0c00287e307261c14006926b24ae477c0bc805b01461bf48e7818d233649ac002925723be05e402d80a30dd61fec3bd800d0d161c8c39791130eda003c06e8e3f1ae51db639787230d16444c935800524ae477c0bc805b01461bb43f487010dd61fec3bd800d1ad6460421f876d1c7e38223b6c0bd016a0d0c1d0472f8726381a391c00524ae375237ec6eb0ff61dec38591df02f21a2c0ab800f1bae385c71491131c7e386a2e9cd77094635ca006c393000a02f405d868b0ba606440a9800d0426444c2be91da842706441c98e1682a735f412c8e170afa38a2006c5d3031e06441c9926b000a495c8ef8179017a02ec02d868b01461bac3fd870b0e5e385c889857d0e46054c0aa800d01ba084c8f08d7882a7174c37687e90e021ba43fc87110322137c0bc868b02a61bf2391c1911b21174e1c9926b000a495c8ef817900b6174c382872303261db48cd825901461ba437687f90fd21c443808aa51aee38046d34aa5800a495c1c985d324d61c8c0c9876d2336096438291df02f21a2c2518aa52226368c8d78d72954b0e4c935800524ae477c0bc8da1235e35c23b6c7e3000a49ac0c991cf072602f405d857d1c0d1c8e1c9818d0bbd1c1605e80bb0d161c148be8e3124e22a92382c57d1c5d1b0e1c98005017a02ec6b4857d1c65177e3458e171c4a444c2518e1a8ba71b0c2518de2872749ac002925723be05e402d8daf1b760e4c6ca8d811b12096405143939b5e001492b868b0e0a0e4c5ec85d30322375c7148cc70b3e386a2e9c3931a8e36ec6d7926b000a495c8ef817900b6177c6a280a287271c146a3817900b60e4c0c885d30e4635b21c9cd471b7636bc935800524ae477c0bc805b0326466c6b780a304b20e4c06e8d668e0b351c6dd8daf24d6001492b91df02f2016c3828d4501461db42efc3890d1618b431b846f0326177c8cd4d459a8e1f8c935800524ae477c0bc86eb0ff61c2c0ab80dd1a8a35b2382cd471b7636bc935800524ae477c0bc805b02a61c1405183930edb06446eb82591c510e4e002925724d605e405e80af00b61a2c0c9919b04b2359c6f18447094646046ee870307961f3c1a183510eda0e4c1d68dd88e0b05e434586e90dda1fe43f487110e0235bc26f81910dfb174c37e8705230135be37687e90e021ba43fc87111a8e1f8c002926b02f2016c0c991cf1b3a35bc700c1972396494a6b7cd471b76001405e80bb016a02bc3458d77094635cc1e58e0106a235ba6a3cdbb1b5e49ac002925723be05e402d811b031a1bf46eb8e2904b2028c37587fb0ef6331c6a38e1a998f49ac002925723be36ec0bc805b1b5e38a46eb8259014602f405d80b5015e1a2c1e58e0106a238522efc2591ace378c22385df198d36266dd8daf000a49ac05e80bb016a02bc3459173079638041a88d88a303016c08f4d57817a02a4057868b078e02546a984a31aad45ce002925724d644360d492311b2938fe2cf83c09c6b02a405780949c031bb43f4876b068600b402d83ad234e0e526e8c2cd03dd36ee6d783e91b67466c7144daf800a35a471f4d87a39e383a6a2d1cf1ad51f8e00287e31bde1afc6b48e00800f016c0034aa5a22638e2436c44702451f8e0029257017a02ec057868b0d2a1a5c6a285ed0d7e0cfc3f18aa51b5e21b41418e291bae38147138d87005a06ac1e582471c36167c5164d87800a49ac6c3925723be05e405d80b500b607c40f78573059a0b7c70b8d6d07d2474a436cd45000a02f405d85ed0d7e1a5419f8aa51b5e495c3f1926b000a495c8ef817900b6361c71485d5014621b48c14daf817a02ec2f6827f04fa47947144aa58d2a001405e80bb1a8a17b435f833f24ae36bc5528ba5188e08246eb4aa5a4ae09ec5528dd69b5f001492b80bd017635142f686bf0fc602f47148daf07ca48ca6d7d26b1b0e001492b91df02f2016c8c080a310db07f43768db310da1fa48b98d6d0e020b349294d458d2a))) (q (q (ReplayFast.packedGroup 6 0x1434587250dd2059c01583cb017e0f7c1f886df0af91ba60f387250d16444c70f800700b618d43168d7f1b16360c0fd82530e16466c2c583e90abe1d0443491cc83cf387c0f382db800a09ac19382db0d86001470f832700d6491a361c0071b1d17763458083000a059c06b80291c3e09ac19382e5059a0c8c194925700ce016c0cf8287015a0f7c03e91bb01461c7c6b0428d84d60c9c16d80071b09079e70f86390c5a079c14687430de20e4e928926706660bba146c0cb000e35ea0f3ce1f000a1a2c31c862d03ce093c191832706520b3414680830e86059c177802901ae0ccc10e8771050d0a3670f8005049e0c8c0038d7f04a648dc6c141e79c3e0014345828d0106059c01491e70d86387c00381a903ce17748cd41e78d860f7c345828d010600140b380d71c3e1d0c392826f0bde17b4191832706520b3414381e707c20e4c6b946c3851a387c2be82670d8601f403f8ddc8d87001c0d487251c3e0a342be826704de1c148cd805b01461ba43fc86d70d86167c3978dc88afb1a2c041800502ce035c01487431c3e016c1918327043a0ca4166828700fa028c37486ed0ff21fa43888701032e04746b0428d8e4a387c0038d831b1a35fc14683e50af90a360fd80071b1a01fc70f800500b6028c8e686ed051a36043f4826f0e42483c19347259c3e001c00286390c5a0984191832706661e2c177471f80b61bb43f487011ba20472385c007000a0fc43f1802b22ca363a382cdf91ba6167c70146f1819603346cd46c38d16020c002816701ca374c6ad91ed1b79177e1df8a62833f1a64345819e851b001c88642879ace490c6cc419f810646dc0b3801d01ca0304069817680ef1da436b4007800e032c0668d9b00ee001c06586c280ef373c003c0070e160f1c70f4007800e1a2c72083e50bbe444c71b40078e16001c3828e1f050e466c35f86df033e01dc02d806b0d1618d43168a4315221764104859f0b962a3c88791130b15067e70f87051bbe099c0cf42879c3e1c14385800504de0c9c1438251051a0b3403d8dcb05ca0e246ba876d0ed603740c0886c851b1c141438251000a387c1378327059a0c8c194807b00b607ec8c387250e3e1e9c3fc86f10e7e028c14681830be21dac2f642879c3e09bc382819f800a0c9c16683230652016c6ef808521c6463c10e8dcb043e067c0fd8253050d1c163858705234637aa03bc1fb00ed1c163858dee8dbf1b7c382919a8ee3476412b8dbe8edb0fd4717476b87ee38f23a2c297012d1c8e2cf8dd48e17387c13080050e151bae32190c28d8700141308323066636722efc68b07be48546cf41e18ff61dea0a8c2990181001e93681510d16001c00286eb09fe140c34c869503c238ba2becdb3078f09bc00283230d2a484c1a042898146478c08f41e7800a016c34a869704de0c8c19385ed0bde0ca416685f10c2a15742b682891b8e07ec0f341518dd60f1c0a885df07131a5434b86c282a30f1c1c486eb000e01ec02d86350c5a15f46d9858b07d21c8c382876b0fd21bb4051817b02a2366c6cb855f03f6291a2bec3c70dd61d142be83e1242e38da3a2cdcb04a637ea2bec3c7000e1a2c00286eb0a0610fc02d8e1f04de0c8c2f685ef065217c42ae8a9f1b9637ec1cd81fb0ee20a343ad8744878f15f41c486eb000e01ec02d83c71b660fa43b687230ed61fa437680a302f63692391c723153f0d0c1a48e370fc71a2c3e3c08707951db612d8dca8e470fa434580050a0610fc02d839b0abe372a375c0070dd6001c1fb8db307e618d431686950d2e387c3918dfb0c221afc6e5858b0abe07ec54f85cb15411c8e00280bf1c3e1c2e19183331c191c1612a825b1b7d1bae1f98e2e878f18d431683c68d8709b42f685ef0ade185235dc7c71002174e40786a2878f098c2f685ef0c06161a109c08707de0f1a0f0c4510a45001e3458213000e1aec8898e3103c21c2c71286eb1c861b0c12c83e900f6016c0d385d30abe1c8c6d841e18426001c721868b0d76444c71883e91bc61c140f08e248e0b001c6f180cd0e0a09746fe472383f637f235dc0070d761c2e0658da68db7097492f46bb8426001c7218e3907ca38940f08de30b3e1aec361cdcd1b0e1afa35dc213000e390c0f08de300f6053c2e98dfd03f61aec8f78a488ba7001413086c30645078603d800500b6021487182671b9a0874193825b033e06b41668db703f2078439287a70de21bac05140078426001c2e985df8d7e387a2e9c0070afb387c8e78e0c800f1b6c00380cd1c3e09846fd40078426174c00386db1b66021c34580bf07960d441a1824f222645f40c1807b00b6028c37687e90ed6177c130870b0afa157c03b45df842636cc02d85df1b86379470a46dba4da1b6a03bc0771b811c2e6d98e171b8e1cbc6fa46db842645f403d8183000e36cc12c805b01461bb43f487210d16174c8898e2f04b2001402d8dcb1c3e069c2af8327059a07a2003c005000e495c6eb826b064e0c8c16682e50652359c6d58d98800f084c6d985d3010e45f40c1807b0d161c2c36d80bf049e099c12e83cb0bbe370c6f783510abe03340fd80071c291b6e38585d30d16021c36d470b8d16174c889821322fa060c03d805b1bce36f46eb825b0e161c148fc87228e17174c043868b0e151c8e3808005064e0b346ed8d67245e3752385c0bf078d) (ReplayFast.packedGroup 6 0x25fe267869290db09bc879445f87e6117c1d347ff8ffe03e2434c0ab01520c8a406c2430d41202690e873a900f0bd41934805869e0dfa401c02d0701200687c81d48fff475437947fd8ece46fa3fdc11f2386055a3fcc2cd02451fc6166831c8f6f116c3db47e987ea13f23f3c0d11ac51f962da873e8fc309bc19147db809a025a3e8d0fb0a811e162a783828c571e1431546e78de603e208ec0dd02f61b9437391e90e2e04740cb82cd06520c723e7d18d01151f2e3498765065d0d561aa83530c811f160268243012d1f0e137832485e31d043c5850e85d30ba431982f08f83060c8d747bd80be36c23dbc0692205119e23384688f6b018491147afa16242b2374c17d0dd11eb60be91808bc305f42f047a7800a437a037c05b00dd01c602d80708a8319142a0415580f60552108c07d0421055e03d8156872f01841cb439580c20e52045c07901150e6e030839a873301841cc41e980be07a20f1c05f03c5047e02e811e82430174090411d80ba0472214c6470851109e3238426884b191c21243c180fe0f02337c6430cdd19ce32186728847191c21145438c8a150a29ec6450a7914fe322853e8f431fc43f247978fe21f023bbc7f10eed1d2e3f8874a8e531fc439447918fe21ed239fc8010e7d1dfe400877e8e73200439c46c18fd21b0237bc7e90ded1d9e3fc8d508d731fe435c47658ece1d923acc7670eb11cf63b3873c8e5b1d9c396478b8f5e1eb23c3c7af0f411e163d787968f071ebc3c8477b8f5e1e123bcc7db0f951dc63ed87c28edb1f6c3c1476b8fb61de23b4c7db0f6d1b2e40686ca8eb720343e24745901a1ef2201c75b08051d0e3ad87d08e3b1e9c38e47178f9e1c5a35ec7fb0d791c6e3fd871a8d2720243494741900e1a4a39fc7ff0d251cee3fe86928e5f2014349472590061a4a315c7e70c551b2e3f0862a88071e1c20140118d960042362c6c500211b0636080108d7b1af400846b98d720042179c0cb00b60bca391c4db22811c860338d5c8e3f136c8a6470b8cc24572384c0852229026e040809a812f020404b41ef80ce07ba1e2c08707890f2604383c883e7019c0f941f180ce07c20fac06703e90876042821c842f021410b4219810a086210ac0850429086e042821a89771a2c25d44bd8d1612f225fc68b097d12e634584b8874701a41d1412d80ca04b204ac0810129024e04080928133020404c4161810605820afc08302bd130634584c0874b01a41d243a780d20e9a1d0c0690741001e1dd80068e0b021492447038cbe44aa380c35721ed1bf602390e68df300146a146f1800a3502377c0051a7d1bb60028d3a8db7001469c46bf800a34ca2edc0051a6115f60028d2e8943001469643cf800a34aa1e5c0051a4d0f1e0028d24875300146944393800a3482179d21b00dd0b7635b86a0850f1f6c39d420b819a47b20f3c6610d01059602180d121c9028e040828680eb153c1c0403d80d20ea2003ce1f0c7218b400387430725001e70f80a322ee45ec1308327000e463c0579249003201fc0bc818d032208e436d821f00ea001401e8d26800f028c0038e1f05e61b0c021917b22ee01d2003c1652476387c13080a305e61a6434581731402387c1938191000d059670f80a305e61b0c0b281e70086387c1308327017a02bc18f91770e8a17b20f3c7232335059670f80a305e6361405186991c3e05cc0b282f304c20c9c05e831f0d1637542cf919b0bda0a5c4d4820912fd059670f8261064e0644179800681470594316863901460bbc31c81a9825e0b120b2c6c301470b3470f82610d321a2c1998323015e0644051923b02ca1b6c9248173003248ac4e289b11402287418984a30942355c1e7920882cb0b340518e1f04c20ccc19180a9015e1a6406b8165008604ec1e341659c3e0984199832301520a7491d819104e21a6434586970c6e05cc12580472456050409d9203086e190c4f389c51362280426383131aae0f3c86d40a38dda387c13083330646064416e8d5f0d7e01fc34c80a304721b6c8c78173043e00f409d81650e021fa43868d8f00fe03741df8156807b00146948d2b21be34b469280dd007a031c04581570dc21fe438440a39c3e09841998323015202d406b80a31bbe082c2be80748147387c130833306460b7406b86ed032201fc37881a9014636920d4ce1f04c20ccc19186990352079a051c0bd1abe1afc34c8173079604ec0b287030f9e1bbc93485db01451bc634c868b0d2a36046cc8de30946050409d851d1bc205c428589fa8ddb387c16e8d748dd3036408e46c3800a34d235fc05d00be35922eec1ab03a915f634591fd13520efc4d843cb818e35521e3c17101290b6e04290d2851b09a42f74287843e025a0f3c0431c6906a609d817082cf001469b40d7800a34f2003c4a31c1d001670f82db1c3e00143458007010e1b0c0b3802b079602fc1f78323064e0ca416680d6800f387c002868b0d86020c0b3802923ce1b0c3a18e1f03ce001c8cd419f8f9e1be2003c19f000e06a4914859f2449079e70f8725078d035e3458083000a059c06b8743033e079c92181851b4d079e6b0817f1aed067e70f81e724da15f40cf86fd0d7d067e70f81e724da15f4002826b064e0b9416683230652495c043868b051a059c2ee819f01ae0fc4143825923350a360028e1f24da0a342bec1e7010e)) (q (ReplayFast.packedGroup 6 0xc228a3c1b90376190289dc1ab03e144ae02f81a10d71445606e8288a21f142c74f510d81a608ec04b51038ca61a9287bc3f5074d43ce2da8df890b321643f550e78a524342871c54321bf433c33750d3862e0cba861c40f08ba0d6c320474380ca1d0a856c4d9090e101489d509b8a521502773c05514c5202e32190b9062e202a721c31704fe436a720c5f71c7f1b3c3f94e3d8e9e129a3a1c06908d91cd63a187349c77098414e4e3984c20c9271bc08504ce030237ac26b03dd10861d8842100e21bd407d40f181e2458a71ac6bd0db10a2602e82889c6701540174e318a6e38b633386409c5302b405585ec9c4b061c075812c9c370fcc1d34dc187da370270bc17d23d6048270ac787102a1e7c3bc85cb0b42187c35142a781a6025a14fc2a701560a7a6d0cda12171383e13083269c0f1a446fa84e70f12380e85f86a29c0312643444dfd89ae148a6fdd16d0d4937e6293853e9beb0ff423984249be742fc91a4def8e8a1ec26e2c6911aef0ff46bb4d878f1620526bbc473246a10946b5c78d1021254e24c894f89b214724a6c30506792516182886a92731abc350493389ae1a8248cc4d7086923b633185930d561a0a448c40d09750396072815e908b172c35243d7908a0f5c44889331aee254c4768499127123b6238807b00fe131427184a908921ea2448c10b112123262038434912335dc4a98891119224e42658919092e377a464c8911aee254c6f78dc4912313543458d7712a623244a786ab0d4216ac2e185c11ad622444a287791b0e191439748c989aa1a2c47688c90d4123b6476894c9bdf124c6ef494d8b5635ba476c07f00fa1df43ad894c919335dc4a9807b00fa1abc47685b71ade1df490e88c91bcf0c4c1864dc186ae0e8a1ebcdc107ad36f632384cf0e5d241e35586a0870f170430a437d86fa006c1c343d79bce241c6de891907ae24e423f80791bde1e747734def920e36f448c83d7127211fc03f909a9bcf241c6de891906da241c6de891907ae24e423f90889bcb1cbc6f1c6cf0bf51e76027878186a20dfa1ebc9071b7a24641eb8d7712a601ec03f86ad0f3a3594499868b0f021a826e6c63d0ab1249e3c187408f03241c6de891907ae01fc03d879d1aca24cc2678d7712a61ab403c85ab06da0f6c3c0878d2236249c6d7c4f50a3935f635686a08f3b35dc4a986ad1b7a24641eb879d12661a2c3cf87791afa378c4a74d7d9aee254c3568d7c8f3b1e7c3bc8d7712a61e741b18371128a36bc6e68de38f3e1de403f807d129b16944a6479d898e1e743c68d7712a6446c49386611af30c1434243d789860f5c6bc88449bc3198489843d7898601fc03c879f0eda0db41eb4dcd929e164c2a9862f0d0136f603d807f00f2377c4998dbd0986135c49c84a90f3e1db46e683d89b7b377c4998437080a36f449387870caa13b440a86a69bbf134c20384369aef35dc6eec7ed115135de6bb8945232625346b6c5af1ad9376e2f987b30a7a18942114dd5899e0dd41ed4dbd80f601fc1fd8407080a24cc49384ad89da12b22d2c5ad0b4936de203843a9aef22a43f691931b5e1d446bb86911b6d36be03f807d0b5617046de894e9aef22a43f684491b5e24e46bb877f10de3704321807f00f2373439283db06c6375435086b511da0c4c4644dd9839e0b226eac07b00fe18dc345843b1266359448c4daf91521fb4224877f1b8236bc48c8dd506da241a6ebc301059537566e088a90fda1dfc2248daf1232132c03f807907ad36be03d807f00f213346d784a91266134c21d836307ad374e094866908dd374633482ec9b9f101421c4dcd8b6225326e5c72f0ef2169a6e4c63b0aaa154c02a835306fd371e20284369b8b133c48c4dc38cd204a41764dc1821621126dbcdb7119136fe437866e9b7b25342d2c5cb0b4936ee35886a09b6f01ec03e830c9b6b1ad419e4db38eb61df26d8c5f309ce1ea63d4850e8953138c2544daf80f601fc1fd8407095624ca6d5c7830fea19b26d3c78d0849368e325866d1b431fac85f86a69b3f099c1914d9d8fda19b26cdc6b30d4136662db83d89b2f14d4299802e9b231d6c39d4d8f880e12e20a8c29102a135962638d649b1345e41974d87862a23226c2c1bd1b07045c1644d7d8d4235ae2d58d6a9af709fc1194d7780f601fc26184d109ae35da6bcc07b00fe136c26a8d779266359448c4d75827e05c26b9c80b0cd935c60d682169adf01fc03c83d89adb01fc03e8d689ad701fc03e85c1128a25346b4c5290b4d359e15583109acb0ffc2554d6184ce46d2004c0730012078a6afc34f07412a7e0cb8a9f0115357602780948dc300ec02e80c701161ba48ea86e09ab713640bb407780720eb41ca807700e1355e0c380eb02bd1486290869d0a353556078815e9aa703546a8c04921c9351e20684d109ea12e222ac12d08aa05326a2c1d505660b126a1c1910a0115ee84e83e7212115d62ba857b0c81350604081749a7f136c3504d3d86b60d643204d3b86aa0dfa69cc3370d4134de1ff84a49a6b02a418e44e189c20662699c0d3154934c615882c29a5f0a84696c6b3067934ae032818d018134a630486a09a4f451c1964d2584c60a72690c04301292a960268aa4998f012c04a415582aa462c3864aa5847e025a436c19110d92a86071812c953f1b8c3894a6386aa0e0a523c03305e5) (q (ReplayFast.packedGroup 6 0x181c2cd85c5054100de9378589027e16249379281075e4a1433987f50fee1e2c3b285110a1e1a441608067250600da179c5270a7900de065806700ca3cfc7ea8fad02fa00dc0d0806f05e61b5c19491c9065a019c7ea80651e7e094c2f081e3059a1f0a942d281075e162493782e900ce0b0443892839f5a07e47ea52818b120ba493f848508fe044c48d527f80d2424a2c4d27f1e2516162c4862f0b0949fe0348f0d0042004c1d683af1e160e040338ef505d2153c77981f9223f21c433984cd223d49f60be8f48a4df3c040328063029649bc174849b086249ee0349277a07e49c61d69036a4df019c0108013091649bc1d68fc11eee40dc82980cb07061e1429d8fa3038b00dc0e247858042004c3c2400b80160e6a937c069207d07160d081f91b721b6438d81c4a4db192c3515269887e1402933c48b0a01498e01080130b820e020f2c4db03c944560c09114a4bf0084009837ea4bb134c35051ef8b7a47ba225c3fd0895494e14b8340a493018c0328142a2f702e405a8500a0a305f43b35043898a482a1bbc3770d790bf633182fd10513ee62e286a09f270ff42114077868a01da7c8cf9103fa3ee279ac06700c639b47c981fd1f7523ee79a847308fe23ea79ac90108ea248a73fc1f703f239fa3e1c0b500d2424c2af90750f864292743c06900ca101423542e9860a0ba403190511d0e0ba4828806500d211b482b90431e6a0ebc22288faa0a302e405a806900ca140427f8661081a11aa174c2e90cfe02e405a84910a024142174c30505d202d405c84910a0202dc8bd8325206145ee174917b0d5e0cf2174c0b7016a019c03282e90cc620a41915247a296490e196923f8eca205a91ec4db06fd48ee26a86a0a473019c0318ea11fb207e47d7523783f607e47cc52338b8a073c918cdcd058548be29885868f5335dc3d4462b8cb218ac225514983024522915c4d502ed48a64f8847b140d489687f83a2a4470fd41d1521f8ae644ea90dc0ad015617ba90bc3510f8d12ce2599162a41f06d40f7461386be1902307c60f0d36184a906c2cd064e3a323fdc18101ba1fea904c72f0ef216823cfc7790f3d481e0a7830aa40701940318144a3fb10148fdc6690c813b1e2dd8ec6a3f310241c051f386e2478e294853ca337136428f4ed585ee4552763c36f0a79231e2d684e3118e189431086bb8d76168270ad19b04de17aa463c4e30b5a38544634d778b6a132c23f83711bb5234e2658d768f0315542a980550f01233e397876d07b9232e15a81070591231e26284e3094922de2de8317037e09ec11b4899892a377a447d03d1d160eb4823487b8bb2158a42ec7910fad20b632f88298d5e1a0a412c363087108a6412882911ae223c18088990ca219bc416864310f6233c3f6873f11a621ec05880a50102021442e82a104fa3b1c1148fdc905b22dc41688c2917b0964144488f8602209441488d70c86226443d88cf111e22f446191db116e1fb439f8081010a3fb41148ed4917b2094416d18d105922de26584c5116e420445e488f8602209443d88990162005401281ef10ba3f040ee88cb0b1a231c0ea81bf016202bc1938fa0904b2094414888f0102020c8f188549117132c323888a911f20944148301111d247e3c887529227155431e82c2911f247c0138015111e244a8f7c1bf0a85291e0bd8a46a317197c3414d238c7e0b12447c37f06da40da41ec48d230920a635791ee904b462c41288289077193c23b8d72904b20948c5883b210220f44478651062a190c2648d22a3e31fb4337483b904a462c41d51ef860202c405783270679478685f86a4907720ec1558643099e47828f6c625059603dc21351eb8f06108a8f3c5c10d4147868a68848911f16cc424488b85564532442c73f10ef1fb4339482590ee478444288250ca246344478481099619b43f685f311154786040808323c2136c41251e1a3c220928dad1b50d25222e040808302e605bc26a80f7230e222a449c5b1112546fe04080850b8a46fa8e6c081010a0a5c8e651e58102020c8f1c4db23c3045c0ba51db8ca219ba467c5b3119d469e26b84871b8d12f605980af010e020c8d38501097947663218d22a3a714a429f51cf877e12928c3c3ff08494206043808309a642028bec3bf0b4d420620384be908321048c59187004602bc096908122fa2152840c30710a921068c3918b004602bc09680b1063a21041828854909b164c340484190aa02cc05880af0922461434e86ad0d56469c27f85ed107a2104426884909c6172c84051cd8b860922187c5b304120c3c2d187790ea91f663ec872ea3971cbc3b4853ca387092405880a5054946fe0e7824a9b2314b42d982091b22168a8c3d18b230e046c414865105560b548d7866ea377481c352514d862a45328dbc63d05911fbe34e87eea36319448d85129a25220428dac759144146c616a866d235f1b4c3fb51ad8dfa0d028d4c4e3094d469e0438083081a12fa8c8c69f02e541c61df9070a31b020404184d902e5462e0408083021605ba368c6d10849461e416810b105a0204041816ea30b198434247a18f4220428c1c0b1014a0a826d3cda70e49249e4938422a303190c6b9517d8cc212443578684836709940d981f0a2f3097c89d5173809e025a53bca7706de297a8aec5b30bb21cfc4079102a29b16cc104873b243a) (ReplayFast.packedGroup 6 0xeb4010801300060cdc7bf40038df6146c37d8eef023a0eb4846867f00ce3f3c0be80cb098600dc01a80d901720164010800309aa136c3e3849b210e10fc03f83e106921eb414486ff0e0e1af493081df0735000e37d8eef023a0eb4846867f1c56019c7e7817d019611c40538059002602547708079107e214433987f50f16143c1f384470006003c83190171cae423a066c3ad017202d4010801d019a13446c984d90a2a05843e3908b1eb2421c22384a30ff5033624c84950a0a0eb400280cd05a2497c74b908c85a300d40338f71203e405c7dd80cb02fa1e147ce81f905a1033624a83ad019a218e138806703f63f6479a87851f9d033624a83ad019a497c84640cd819a00d403786d9233a1b5c2478495075a036403380591f52250440c88631f9e3dfc1c7825320a13ea6066803500de1b5c8e491d501b2019c92f83ad1f9e3dfc7d482530f5a06841c881e29f373bd442c4f858d5a148a7aec4df10b13cfe1978f138ec21c7643788a88df700dc07b920282bf029c01080130702025c0af853b043e1bec38e81c29e17417c825859f1fd53bd60c28447023d3a6636c919d02bf0084009815f06fd25060af878485d308ac045411d823a0ba23f8c0a70026025a174c0691f0504760348065023a0ba40be8f3c85d33a6401b80cb006a01a403380651fa23cf480c80d9041607ec12986d705a2475428287ad1282424c40c82e882bf106407d411d82be3a6401b8069207e1fc4034811d1eba01a405b80a7053a0a942e1909700d2018c36d80b5003a34a426a916282bf3a6401b80f700d20194031814302be3d7408e87f1866641a208ec06500d23cf401a80b7016a016408e86d723aa1fc4374411d80ca01a479e80671fa2032c05b80b5014e36e47d5829d047e087c772808b023a41a2779c67f1d2d057e00e80b502bd0ba60be80d9019600d402c86d70db21b748ea8767233a1c5c3d680fb033210fc20c850509ca0ba424d4eef806e03dc92447f18fe241a2724c1f91f3534e605b80a71a720a726c9c0210026135c1bf4941888611e423e82e91281248e0318e58838b018c7504037806e018c0e28e82924301a403386650b0d22ae03280631ca1071601b81c5027e22aa2f0c4df017202d4034806500c6008400e86370c5a1a2c1e587e322ca11bc22387a712410b466c9806e806f0b4401b892300d23c321a6c5310aa500de01b927a85a30eb401b81c500d20d347854037838a0084009837f08623c4c0e2802100260dfc21883810bc200dc031854f0916392403380651dde3bd4779844705a13c3e36787650bee1a3c1964e978a2234a669c8d292419178603485e11e19395e1998603241917862f08923827e071248ac209216923ee2e885608e87174488145e18042004c1bf81c50862492228dc02100260cde217837e860f193c33641c5838a00dc26f874300d20c1c72b8521066e1784849806900ca23ec1d890851e7a10cc2218914866f137c290874300c60cdc47d83af08820eac48a84331d210cde26f874300ce019474b8fd51e7e0b042238fad05a307e443141c5806e018c0e282d11d3a3a6426f874300c6110428d833712453a6603480631d290b4626f874300d2019478782d124fe3cf480c84431d313c3e26f874300ce01941d78fd51e7e3c3c80e4003819a07ec129876705121b5c001806e9e1f111c74cc1fb10c5395e03488ab1e1a0ebc78743378a1639620e2c06500c607140a5430780d24a0481f83af209d071603481c5066e4834304909700c61f0c75041c59e2201a435081c5241a498c3039097060e1f0e1d790a2860f3a6474b41c580c60ccc3e18e571d2e0c1c28881c49d2f018c74e4e57875e41d23e1c069212e0c1c28845e189be1d0c034806500c6395c74b910f1c9e110c49141c5875e3a8201bc1c50f864a147c283ad075e00dc9339088806f4a1401b87c30bc11ef60d387bc8bc317842914f85838a00dc3e192850bc201a493f83b125064212438c2572401178635a86b10bc221c4034920d203121c635886b5075e483480e45e180ce21c41d78fd50d6a02dc05a80651f0a3cfc2f082cd064a41d2438c2d103f61ab443852858f8600dc0e2806900c63a540318e9d2502018c03383ab1cda3a441608e5f25061ad435886ad241a39f40fb887190e2216642c88a8a507499c291528180c63a0a74cc06900c63a641d58e92a4ef170c350526f80c63c4435f52678042004c219837ea41b02dc05382a482a7054c2ed4f118172019c03180210fc6001e00386ec8f873c4403187c3038947d674d83cd1c8d461e26391869e230714788836300d20d32788c037038a04fc24a925f206d00de0e28037021620fa701c58b0b8e459a1a6c13f24ed0d2e3368e030fd50b4603480671fa107160348f0d1e2622ac01b81c51e220eb41d78f0b1e1e02e405a82d11de6499c3c242d180ce3bd40fc8864838b22ac1d683af00ce00840098ef51e163c3c77880cb092a1e141c18ef30a760712091c021002612541bf400f8abe096c03991f50736003c1a6834b02460b44167866d0d961faa455c0631c9100de0318505006e392428288aa9d0f14a42d7853e925714c42aa491b8c7618bc23548ab806e0ba405b80b500c649bc74e848508fe11e448d892b1d0e19a490688aaa4df018c3e1c13f1d0516262cd85990a621562288c0b7014e))))) (q (q (q (ReplayFast.packedGroup 6 0x1eac3394561872215822d4c52d0bb216a2550c37122352a7e1d0858a92a30ba46454947816e00ba4a0c5cb22cd248e23f847318c923ee6c490b8918f07747e641a1852e0682455c0550499224e39f8ddc90cf017470b486588fe12044ed486388fe120464148518c96476241fc47f0902323241ec2831bc920ce32590d0903f000c419481d88f2325a40dc47f090211cc63448198ca6077402c47ff8b5a16bc50947fb8bb22f823fcc5cb0dd51f1692286a48f87347c2da8d168f6b11ec6b947ad8cae368222ac18f08a91e1632988fa861f0c5418747678caa381a1c7c5af071d0d2e327834a8e37172c46347118b5e47ca378c03b011512b620084ac8953131425446dd8b6e35ba36dc2590f691786359925284a716bc84d4205899637d20b1c4911bc1003603d868b00fe36348898d8b00fa360492b8d7f001a365431a862d0db9019e345926b02c5007600f80b7043a007405a916523be019403183cb0752037403486db00421a2c05c87c70dda0f8493780670afa094c2f086f10a0610fc0c08e1f23ba1fe4193418b8316081201bc56b006d1bee356883c8de716fc449426582163b5210ac26504291ba631284aa8dc700b41e246dd8abe162c1eb46d9835607ba119c73904651b5e0df85bd1bf11b1612f81f48d7b06ac0f9467f8b6a14f22f5c5fb1c7e19ca2f4c63f05dd15b606c80350f5a46940384397868a0e5a28dcaa1029914461fb819109fd12ce4d283131371113618989ba885f4134830859f1fd90e3e1ba909a871b16dc2d885bb1a290e2e57c85b919790d2e23b83fd08990cde26b843685f719a433383a485d317442e58c8485a3199c298858085133a843e19096841721742fb420581e612ca0f1c0d11a41077e4c0837512f5076e20384ba83b319041aa81c58a7200ba0e1c64b069506863598610833f15b491141979f2207ec72441238d56047618286828147136403ac6b124ed01be2f480bf0bd501662e886a510221d2c3cb82d30c4e158a01bc62f0c6a18ec0da825f03e1004e2dd853c80071bec001801300ca3c7a009c0031dde047401b806f019600d403280630796029c0338021002601647928f4306fe0e0433f842f0a76153c74b8f231e5a07e40d08db90db21b8c38d82e90386028c752406f80c6000c0328e5080b3019445583ad1e75003e26383ff084500263668672800700dc08e8eef0df6000c004806f001e018c72c851b00b239f47798ea080b3018c74d83e100fe019c73680d904a6016421f84471d3e048c8bd406f817200841e2405982fa033c144400f816e02d49098e1e80130474001806f00c6003c73e82531dde248c067817d006e036402c8009032e01d4031807d00f6206c73a8e550d660bec6b0833e832f02dc05a806306520c8c7464009823a000c031800f1cfa3bbc01b800900de094c49180cf12460c040be80d900b2206c03ac075032d00260318003023a02e405b800907d217b4751400980c6000c007811d1cfa1bec7778037124601bc12980cf038a19fc0be80d900c60164748803f033e01d40cc85050011067e40f82831031002606c82890ece10fc379800880eb1c5438891e90ece0e3c08f400f80061bec777803700c6248c0e2817d0cfe144403a800f241a162410f8329047e391c0afc03b019b031c54f407580c6000c748811d00c6000c01b8eef0df607143018ea307d201bc2af867f1e2209c406c83451d2e03342c6815f00ea111c77a9107073501d600186fb08e2018c74f851500ea447c432415f80c6004c03e80791cea44347234075806e0474001805900ea0dbc4a340cd823a000c01b8eef0df601bc0e2867f00c609c402c855f103a219c4a88e9100eb03641a2803f11521fcc395820503421b148828f9a80df019c0318e6c801f02dc05382a080131af407d4003823a0eb401b8035000a1bec77780d9017202d403380cd0006077c065800f00123f647e7867f00ea01bc74b8fbb1e6a218c4a0848b0de6475477a85011fad01d61d68067033e3f3a004c0cb075a001402c800900ea057c33f81d9033e3a5c80b41d9800a36e4168419f806a036474c415f875a00d406c908d2472057c7d7407580b2002400280a700ea1f1480f823f1a7100260be80cb01b2082c0fd82530dae48448ea91c90f5a0e441c7800880eb05f406583ad000a036402c867f00ea3a5c80b820b03f6094c36b9211103201cc8ea838f0f59003e1d68035000a0364033800f03b23b8475d8eeb128219fc0cf86dd1d2e082c76441d9875a019c0ec8fd900ea3f3a0ecc079019600d406c805903c601bc3ff817d019600d406c86e90f5a076c0ec838b071e4702007c0cb006a03640338059071a0cdc7ec800f1f5d0e3606580b9016a019c75d8eb31b721b5c8ea8ef50f5a49a477443378cfe032c01a800501b20cdc1c6806f0dae1b648ea919d0f5a03ec21f86bd8832126a1c6ce971e690cde33f80cb006a001406c8059001e078c10582d19d2e3e720f1c03501b23562007c079001d077e1d6803501b2019c02c8f7f1ece3e240ef8eb100f2031403a8f5f001f06840078db9071638d203ac021002601d20efc0671ece00d400280a703be3d7c4a087c5033e34a436e820b1ee1077e0338f67006a07e40afc1a102bd003e0d081f900f203146dc86d723aa4724895811f071a027c0f14003806e047477786fb019a) (ReplayFast.packedGroup 6 0x140a984c4c9099e329a64dc3ff0802326a983c4cf19514c1626d8436a21f0c5c887530388f6324a3dac6430f694c060448176a5ff138c32b914b101e482c224861b218d4bf65af84c716e94bee359912506814be63328641038b14dc0e252f78a7200ba97ac6511fad4bce01681d483b319940ec4fd78a5216bc7eb4af588f6120457a52a186c610f2867c31725411b9e2d790ce8d731ae437352f18e721d7a977c40f0a6e45ea976c40f1c61474e2de85af164546a626584e323521d3c8a546d18da219ca77ac6451de9433e33690cf23a54b9e3d985f323a64b9c21250ab8b4e0e3a396c7bb0e5a42aa8f0d1e10fa54ba617c92e89f53172c7d4420b8b5e0a0c10591d2a5d709ec53a47a988fe1ea27afc6ab0cc60be47af52e9822e0b12973c0f722b54b9602885dca4bf136c92f52e3850617da970c1bd058515061b18540a5bf043424b8436a4cf138c93352dd8bb22b7296dc5290b4543ee87d91e2a5874b0c2fd52d9a5860cb26c0cd771b014b5e296865b0b92158e0ee8562a5ab04c40b8479f8f3e1682969c02d082d4b4624487029deb3bd439252cf86aa0e02779c5b11de54b361ba9086a59703dc2388424a59309b490752c7815a1402962c10b05914b0e3678762a583103c86c45eb850617aa3eec7dd0a1d4afe1418ad0a57b09fc13e8a54a5770c0443552b984fa17da95bc40f0c814ad62e58e40a5670be48aa52b1822a4abe0e982c89b6311fc6d8911aa55b0db423f9143a286003a0b1c6af08e611fc0b18c668fbb1e2c3ee52ab850628a2954c5cb1bc14a9e3298c62a54b09fc2fb52a38e8a1f4a950c27b248d4a7e34d8340a53b172c32b86a28ba71cfc2e9529b87de0f1294cc36d2235083e0a781708347068c3608731041d155e2988556a52f170475952958b82156a64ec4cf19391db61ff83bf08fe0db421183d50eda1e3a949c36d1fd54a461b6800ea51f16fc2d88af8a51b0ffc864528b8b9617d2944c019005a0dfa64ec4cd09923272716c5311c5931462668c50a3530ffc8d44b158b6216fc58a438b871616b42d98afa80b3195c02c5285970a11fc5ac52838996131c6774c919922303a669c27b065932462428bf8989b2d7c2418b4e9037324440d8c4d2505146e265851a992332449428cd2a50f13146534c91992232c423e8c50a50b11dc2418c5e99a731ec23a8cd2a507326c23c8c5aa50314b42e485a2a0ef029c0174d41a0ee142c7bd40838106350293fc17701a2051293dc6510c9e2cea8cfc0bf015a0a8210bc25d042d03ee07d919f033149be1a883c48e370efc38d520989b64822590c5b1164133f667e85b3161d484e90985b30b5a2c92935c5b10b7e2c8a934c58f0d0d2ae62d985ad1571499e2738c1aa4cb17044835243a4861a92931c5350a624892720ce411151497e202848908690fd62c3858307ea0e820e1c4e708f6070a92cc4c916e9482624b9208a473172c2d0861f0d49484e68f85b916451e161c88784964316dc2df8b20a41b13145005209821a10f2901c5c70c19480650885bd130947ce13d924ea3d713242668cee8a73199c29c8640a39318ec31891c8a3d313342648c28a3bf44fc63051d5937a13144df51c983d6162a8d2c36321154676867866ca32b1704298858d0aa545ee3328640a2cb16bc2d989809fab16bc7ea4d29899a283a283cd290a1a141c897c32f247e452a694d0b911f61fac2848d28a2571334503511f899a26fa889c4d3080e0154028843aa21f09ec86d510d8bb23c448ca91029e4b170479241a18b86068286fc6cd0cdd426e2e382710c21422e2d790df23c5421e3dc91e2a0bf0ff4828c3710e221ee68f587b8a09b0ff4664504b83de162a7f6c7910ec13fae1ff89269fb30dd46ed4fd7837e43427eac5b315b53f3627386a29f77149c32690d08ac314b42ec85609e6b171c79a4fafa4b218527d4d2431bc13e7693286149f371e2c7c44f91890227427c4c4e70a1d3dc633382ee83cf12440f3484d8cc21aac42649278c8e249a7afc5910d053d6624190b89e8719343374f3584e2183a309c35d0c253cb67888b1e9e4b1aac2c9860a8b0b163475985850c1e0b441574f2388ee12046654f118a5a17642d04ef58f220e3a779c5bb0b7e2c6a777c37f0ab13bae26784cd13c13b8602680949d9309c41234ebb83ee0cb243bcddb10ed3ace298858d0aa90fc61f886109d4719942c04e9f86ae0fb41e24e9b88ee27ba480c00312013a6687d853e9d2f09bc3084e758a5216bc9044e578cbe162a72ac65509da482a192c0bd06493946242847d199d3926001890e91b7000c46d47b58c9e1ed271ac0290056087405f87c69b2b02ec05e8d949c57099c70bc1890645381e2da88849beb49143534d698b5e35a23adc75b0fa5378632b86a49b7319942324da18a5a193401891f08dd344bc6b245a78f061ee2255c6e90c32186c2d3879f09551ba639d8dcb0f321ba20ddc1bb035a15526cac21d005a1f1a38ec71d1021364e240848318f1363631d862f08c9362e2e891669ac3163c2988d60869b163c1a64d818faa17d26bfc6530ba21a8a6b7d0f30bee07dc2b14d618cbe16026acc5cb0bb2321a684c5cb0bb23422626c47b090a3132208c4110c8134e62768ccc9a5342fc8a54d218b5e30d268acdab0851146e2408428816f146c0a5401f803e02dc10e47ab8a26)) (q (ReplayFast.packedGroup 6 0x20423885e709b60de4218842b22e6029c05480ad01a6183c30a85c70d2a49bc0b8814f02b200bc9a9815d0c8238b43248665218247ac6b98c270d4630ca6b9d333062a1a947ed880f04121d447d3492181721704759804f0102404c4908d73020b0de48b980a7039604120dcd0d926a606e26b9d013124202e42c6804f02ca0dfc1a7828915d22b445728aef15e62af43238481099616c432583131ae5404e05c85310b1a1704759804f010211c42f384db06f210c4215892122e6029c05480ad01a6183c30a85c70d2a49bc0b8814f02b200bc9a9815d0c8238b432490c115c62b3c58c926b162247ac55d831325fd056601481af22c607640ac90129243248405c4faf8cce23fc32049218b82073c75945e7817214c42c685c11d66126c3328921047e034c14e85e704be160a490c0b909361994298858d12421704759804f0102072c132831f0c1e387c2f381ef0b0e0d3c22793530c81364630a8faf24a906e608182c4817302e410f804f054e02e410f804f03723642366c3170d9a0cb43af875d0e721d4485f8237268216cc9aa8fa794422e42366c3170d9a19b26c8d35d0c1d30de91b8c18981b191c8ae41b98172087c02782a70b8206e426c86b124a218420dcc0b9043e153c0dc804f01024d5a0dcc0b90372303461e8c19174e3114624864709960c542ec8d90981b1e742a7810b04ca0b2442c863f09be4cbc3758b43186e138c6068b9b111630ba146c6572252452a0dcc0b903720a34132831f202209ec53e8a99147a29344458aa6851b153c027828d08e2206c08582c910b218fc31982b3056a137c232834f24490a362a7804f010222a43fb8765062e042c9a4826505920c7c42c863f0c66137c7d38cd3093604e4146846f268b0d3c9a95237968e30f45d3888b189124064808e5b246e3e32809c407265d08be13d822e9fe712145d44fa7a0263e9c1108ff281df0bbc07786408173013c05c82a726894d7e3348410a68b4d1405c860f009e4d7690d8096a6b7155431e85330a6a0b249acc103005d4d1605c804f0102153c9a2879d26af45cc053933ca68b153c05c804f01021704440933d26894d4e15982b5005d4d160279173015602a490d83230c221a749a2837f22320d4c99791631c794d1626f92dd90b22c8c58f85d920f54b56321888491ff0adc47f52518c02056c350505d95e62c6423f8afc95932b242ec8aca9cf34b7456f41b98172086c0dc854f258936863218da09ccb10349974e499632138c58849019cca39e20acc4fb080e056247fc2b9005d02e60e780b8851b000c42f423b84da07c20add1611c3d056627d84d5097e056c28083f70c1d02e6027808102b21e741a8926f01724b520c9c4cd0a250566027828d011e02042e0823b048e0a440c984db06f2043489f92510d4218242aa863b0a6a10dc6dd83a51c92137c1fc932f02b2000c47f84e31201056601780c102b205c2724c3a520ba2164724505d805e417427d815d097d41761fc905d018205646ba52519c3e49440b841938b8208ec123829104e2013c146816506fe00b429981f10aaa18240038dbb0d4205ac0b684d50986013c1bf8353069e0084047816501024d1426f83f90182064c0a28d2b024e4d4a9a2c265170b2e1442c9326970b21645c2933f0626491a61bcc390bb230da11dc04f0102007c11d80bf043a00b496a837ea48b0c4c3539245061908ee00f804f010208ec99ec37925ab04344634fdba68a4cca463c8cb05920acc017423b836608ec027828d02ca17041bf9119005a0d3c1a9821d0176099c70f8dbb0c221a7496a84bf265e053c0b484df0a02114c1aa88c704ca21646248b4714ba31142ec81dd1fb52d0e5a285d916854cee5d185d91741231e154821d04ce081c13288c710b24d541888759102e452c99d86a6918f06cc103871d267a2cd452688c717e1114e229846102891fee3fd8be2a6ab2fd42ec8bf0a5ab458c27f810b059635d496a846d26a7206c83a476d8b621db2732c1fd03ee39929a8c117059548f62738858851b170414682470c0618142aa86350a6648f4350428d8b8209a4146821d017a00b40dd8d9f1c3e0dfc3008d3ea69f3a2480581fb1f89041626d90b7005e041421b4dbb89b236ea993cc9d264e30f29a6c1cf04994d2e5e3836d1771456633491588327126c09381931ba60c7a9a4c10b05954d1e31f82ea9ba7374c24d534586261f141865285a50a2d9a9a1cc911812306423f8c3c99233244241848117fd4d066f086a52677194c5c65327a6764c9a7dac305059539e67da92371cf14cf6189933ca67f2f1c5ee8be7255a2ee299ec309248a1aa299dcc3309c630f2999d33317b92e165be8b6716b24ab45c253398e9620426bec4d91af9039e07380e90c812dce3258b72a66f136c0bb5335a2c605ba999c6a317a54cc634e8170a65f135425c532d85fe0baa995c2ab223b077488e53298506491a993cc3318324ab46045325882a12ea991c5b71bc94c862db84cf21b549b60e785588e3b1c7493651a5a34a10f298fd31d090611dc632531d98ae11f464b531b97f211f460553199c4a051298bc5291d8d4c5671281709103000c4404d35815634d2989c34f0749168629485a0a6231324652530f87fe0ff460d530d89be148271ec10b02e12dce32a865716e51a8e32a84ed080238f4351530b815a) (ReplayFast.packedGroup 6 0x2fc38940b988a602e436484d909b61354261869d003a17040a993430336185438c854f20ba49ac0858265062e05bc18f86bd250a053c07992ff17ce342c68782ab0a5a1764187419b8b821a8a0a9c5c1017210ac22986c909b2136c26a84c3003a0ccc9359327189a054c0cd827b100e37fc2a787fa900f136c26c84d50986443c99347fb9a9a37dc1e68df08d47163430a43338b8202e48b3869d0665114e05c86c9003a1704759845309b613649a184d509861c6482e926b1b221a8a38cc8a90fee1d9432186eb10b22b242858b150ff60c4c449445389aa136426d84c308a64c9c9358c4d02a6066c13d86a3862e0cb486d875f0c8e18746d68d4d0ea22f1c113830888a71a7437583338b8e1842115cfff1d9a08ac7d0428b80aa154a079cc7119f62a546538b7d06da07747e440b989aa1b2400e80eb017221ac08582b5266902e636480eb100e135426d84d909861a6434e801d0b820aec160816f22c644648ca87a70c16151c13280eb22c6446437e81bd0fe209c415780b881d702ec8d940b9829e00ac07580f30792051432084710936115c3248453170a0a2c05c8333110a1a8c0638f7a8667313472484e306651a8e38c86ea81734c9c35180b90ce6493c0ee87ed17422b743a884b4900f00743648857053a02a44034857803a02ec403c10b09aa05bc07882c88fe321a471d47a7a43634923cec31724851c668318fcb1d1a01dc8344713815a0a722edd18f10ae088c2ed46c98d6600742e083cb0d921a843598712835b06b410d471382e605dc91692728dbf082486646c989aa1acc00e92bb02160c0415a816f067a15ee0c49162894333241df8ce2879f0d4401743cb86024d221d4c3a9175e120c5df43a989023fca199cbdd19fe329c4458b7c864300640168eee804329d40ee8caa803b0084359801d0b82136c08b86a10c6e18e421d92b10592153c0e7809701a6185200ec021003a073c02686b301021fc404b80ab015202b406992fb100e0cfa00ec021003a05b46eb428b87c615ea0ecc2670439066e5888afd1c9235ca0a9ca7d03b22a9a00ec5c11d661acc1948165010217c43508635003a1b0c25085590f3a387c19986bf079e47747118171075204c40bd83cb01ba0c84282819b0e261c648e386c902ae1e9c0a9821f011e091c145886d03661b7a0a9d18f02a50c863168637027e1bbc40d832108d5388e70f9119235502d601491ab1c3d029e1ae87c6804302042e08021014e136c08b843b087a18ec31f84070812102c2ac82c521b235d405a9162989b2c6418b8e22820b313424281049ba7374c3664e23993a31ec6588cef0b7e4a4a117c317045d374e9af92c09ae74ab45794c9b862e334a61bc36d07b9035e742900703f63f0a053c1650b82029c06b8dba9737063c0a2441781524c2a074c41701d20b1255bc12922b237442c2c26b03e10d860b4814c814f0d842c280210b82029c61b804d0396020422a9077012d248613785ee8c1f0fcc1d140a7993601340de83610b0a00848ca81650102170404b80a7015202b4069886924360e8c27f86111c3e183c34e854721b24d4c08190c502e219040a780eb1b8235cc490932708da216455b8b9d09c62e6a6e0c47108da206a6b9c0890c9213fc64e8265110a40446b98e491b2309ec53e8aa703b22a626b9d26b193a388c90592dd062a4cfa64dc0210b8230de2ac863d25892b2655990d315912ace189832e86c3161401091950b8214cc2ac855319361a2c26a86a10c02006c04b88690826135434581bd02ca02241b0847110364d0c3668c3724d64a14085814d24fe05c415d814f0c821184231932f1a820eec5598be6986f135445488590fda137c3a884bb029e1bac6a08c4d0ff62d0e1898a208d9b0ac48fd43618036025c434841306c2099461b84d5115221643f684df0ea212ec0a786eb1cf22d0c99d84b5862a28821b0c41309aa006c0de81650112025c05480ad1c7a053c13286cd24d60d8499783bb1b8212d455993552696419a559c31314421d541438779156635cc7964ab38bce323225acb91221a2e321b0c4130d16140425a836108a2430c15d902e8d9b192c45488590fda1fdc3a887650dd61b34348832f0a121fec510830d170208245594d73841208d261bcc3715c5326e2c285c10042465464d4ab791521fb43a88dd3021621640b886a3029e1bac51083151cf1221645488590dd61fb43fb87510eca1b34348832f0a121fec51092fc8d9b190c55b83170d9a221466985b3044a0c345244ab78c862b241898a21061a22142ce8ab69937006c01580970152034c90d91630c221a7471e492189360512351cb3d09c62cfa2f3d0631d1a0eb483445858b0a18f40e792c488ab135422a45858b8200849364455882a057422a929b097d115626a932f09760f140ae90fe8863326c8268ca680ef157c03b442b8d3a13541f8c3f12429076654a876d14dd056652f88d314c904165a48b4f09022d6205cca5709c62952010c5c101723acc2c680210d62073c6c8402181721704759804f0102248410f8159020a013c1bf879d02b2248410f80b90b1a1704759804f02ca0204010802b069e0d4c2c291730bca02a406988690c2a387c34e81d910361404997916302e20b0481741d98cca11ac0ec846505760afc158845482b3248410f80b90a6216342e08eb3009e))) (q (q (ReplayFast.packedGroup 6 0xd029bfc3fd06ea133c2115287839a04641645283a5064a1c658537d8c7a18bc175537b8d3a05da9bcc18902dd472602783ce83df02ac0f7510788f61204605510585761cd22bfd179055e16347874579836a07c229cc5790afe190215bc2b7239214e21cac3e90abe0e52844c18b1f551b5618986d487331c1c93083989f8b441c0904e9d888e0e62719c18d02591cd61aa8e328bc7096410887350bc51ef603e87bc870b023c0bb41b7a1120eb474e4109805a06dc08483848e2f05f422281208e1f036436344e1830244143878717023e13840ab4fa59f4a3f140fc8e88846b16fc11a53778626268a9bad24d14814a9e32a92a6a2e3198c8b84d6b862e25e2257cd6b001d0fbe25783eea2f710148bd537387fa11dc212512da17244b485a49338d6224ca498c4c9099a24c23cfc3bf0b621e7c25245d38c8e174a9b8c68b09a21a8273ac6451ce94dbe319863d0b01390e2dc8e42a6db082446b536b816202bc1914e71a37e0a7218ec0b1015e08a418e4e639cc6167c7385369804e00541c05367881a13029b2c5cb20ed4d8e31982c28a830fec312854125b54d862e18906a2734d8435b85010cc644e29b0c6610d6d4d7e8ce8fca99d713342648ceaa6bb092c9abc0d3012948369068a0aa6ab16b48c0534b8d3e182a8e6c3751f95438e8e68228880716d48714011880600429a3c527239543ee2d790fa9b1319446c453418b76233a99fc1650289394663b8e511a1d4cf642292051d0d158e32d85628c1b07d4362860c91db0be44764ec9862642d419682071d914cee18990da9fd709c47f5533581ce00ba42bc31510ad36766ed8d9c9f5719042c581b52669397e72f83af1f55200e00c8802a66b09ac17081eea667012c04d532785660b0a992c5c5039e24aa98dc5c50aa917962f2802ea35f194498d91af115121de1b684cf0b7621da053c40d014d4c6e0ee90c09e4306040bd81831e41393e02d805d00c2393a726c18102f6393292ec68b24b94c2e01d80c70b7e022a07dc0d902fa03ea97fc4d109b20582068c04301a14bf6388848323394bee8d384d7090e4ba60298434a24f3e4c1fe9126a5bf0aac18452dd87ee4a6a96dc4db08754b0631893468deb06ac17286f48dab1b5485a50cda19a17ea95bc2c106814a6e13785eca533037408f43ef87de485a949d1470e114a16335859aa4e7125428e526f806601c2936c01724d90b7e17282df06713a9e03e807b1d4d49b60158380a4ab274427189ce9a83350483a43ed8a62163c2aa403d87da0d5c01e4f0f8bba0bd615882f500a20b123a1c5d10e860a0c4098f0f102d00de01b91790ab149461f5850e85af017402f82d6a4971a6c12352378b86091a0fac26d03e948b6094814a891b1ab42464ac9a6a600bc07f82c48da30ff423b86d0897f0bdc1588ac9156d0d7e31d84bb097e0d7c94d47a18f421a9a903c68b09aa241a8e3c63f0c6611a23d2c1171bbd13ce2798157238e1e928fdc36f10bb17d442e8012a3c70ac497451dd8ee2204a879c743240a43ca8d9c2f522a946ae17a8d309fd714a43b487791fd614fa8ccc055079d2ade17b8ab6a17b11dc85e8672a31f16ec68b5149836a07ca210c0350841076e26981da9b0316d46c0456783ba159a3bac5f30ee945068cc81e8a2530aac9035115899a143a06fc0df01b21092869c3ad2119433671f866ea18b0aa436550c185560b4a7f5cfeb037a081c12350bd8fda17cc7c94d6f8ba21d0c29385b5101e204440987b30f2e1b3c6b7507784fa16e4720504da17e1d0a809c2832499401e8a3821c929b1abc4a6448d8cc212322d0c5af0b413fce26d92de9fd716bc96d4fdb8d6a466a7e5c5af23c5254e35689528de3031c37846dd899a1b723fdc4d10ff5066e26a819a989b171462648c989a623227e4c66321791b1e02e86c69f8705ec8a447c180f61f027d3c07b22293e762878d870d4d3cb6322873e9d9b053c8a04eb389921c92246c48d0d0128e62f58a389d47133c94c4e85822638ea73cc05306fd39260de85429c77125419b4d899b1219ba711cf9d0c1537fe2d885b71a3d37de126824b051e08726f8c4e3229536c605d80bd0bd936b62658db08bcb23fc9af439f873e179475140d181a2025a6c8c53306f2154a6b9c34f0aa531462ad85550a660dfa4a3c4c71fd50c3e60185d918090a4605889468377137c28e410583220c8a05cc4cf18a1007e0829284803b00742e080b9039e092c8df8291061e06ec00f854586f64cf2187c4db0b8202e40e7801d061e0a442a2810915b935362d887b5899a1ed267dc4070816458a626c535039215520ddc5c104960a4462681bb15b931362e0824b010a09342a286090212492c3504ba18a6a0422148c5c1049609342ac82910a6a08725c2c669256d2b76125824d05220872178c4e705e106e60e981b8959306ac8ac489386da2fea442c2b11c61215e1048230900f4c6c23b848317f51fee27a88908bb743940a243c78d7e176c1e34719821a2262186c207029e0c32110c22106591c4e1bc840908751b2626684c917a9188e31186a688231994208430f861e14cc2aa4321899e133465841098b820c8202bc10900ad0f3e04383ce817302e400e8453821605da215c4cb0a250cce26f8890853b0294058829c861f15542ad863d25620dfa0cdc15d2649054e12e821881e7) (ReplayFast.packedGroup 6 0x5f4725423d8312355211cd40721dd07be241848115d106be0f790e48333018c022933481f329dc81d40c9899e272a045c4cf13d501960238d4480773c043ed808b1aae3d5406d807b00ca455416582c5108206bc15a80c9200a465c11c82af1da23fa47e0803b034e017c07c8199047a3a0c35c8343005e015481b8345207e1b0409684590842413a360c0bb0152063469780ea8d73036c03d86b8847b0b2c06486fd200906660638f7681f300ec032821f039a4d4c1a186c10dca1bc47bb40c9858a0b2c045915510821f6c6ab8f5500ca3c0481680c9039a45d49a98fc10686066407c80cf1eed06663ed8f0100763b44a078ee081f3017c10f80db00f603e4768823d1fd2069c35c40f981b61f3a064c2c5011640b4319863f05963c043ed8d571eaa036c70680f925263b447f4803b0192088c3e740f98fb60134a07809281173c047988f770fb60b2c162863f0c66022c76887e70285022e0be80d91c1600ec06380f923421bdc19486e50e2a022c9858199043e2684266940d21b505be915816e8fb740b416282b5059615ec3ed8aa48af705bc0bb84d50af52a968aa831e8fb7503c55283410d661abc3ed9411839e166c829540f815602a48aa8327205948ae9158186a81b0364064803b1c1a03e437b86e50116088c7f492932059474e15891550c8210b45314775a3a62c742d98d16876711d488d87750765502e2db873a9d8f149c76352ada76e162a863c4e32559349e693932a8c53191487d430b8ea211241858629218d5016a0287eca81316c465e46238f461e1c3ac88150c453a5e19182611d2d501e307891a9233101448c54058be6461a311c62324c5500e2668a0ca80342fc8814467881a119a9ffc9b9099626fa9fecc130bb2305297dc35f0ab14b363a891289a43348461c4467897210344488d5708cd4abe31986390c7e401a076c0ed1c653e262668f8882230dbc9af41018202044401752a58b724a927ecc5bb1fb121ee329887a9f3711d47cd4e9d87ce3a727e6c6551f99215e2d98856802f00a400b4fef8d5e3fba4a7c6b5129d4976359925ca4df046495751c5808e17721e3d1c5078d4626062926e9b1f134c6c74ea780f23a9a41dc40525f5061e0c391888573191c41d40ef857203ba56ec5c315b948e62d792cc9deb16ec77a50878b5a48e2777c5c11ddd11562d79086802f005c22a5337821a4cda956c4cb2559498e189830a9b3313346cc4c6b8a66498a3b6c4c70ed9317662e84e718d5453e028914ea533060494c5085809e0d441c04e95831238da19ac3350d4117a631885e8836f3a540db83af07563a4274ad093210a0ec474a451989ae124c3568518a78f18bc31e863527550c0e3578302a71b456c2a14d9d899a0dd42408d9c8f57044c9c6470b899a16ec39f432b86561eaa244c489278e1c2a7cec4e71f391a0633084890d014fee2e18d3ea7f319741c8852727ef07742b253f583e245e429a8554a7e7139c90553f18cbe3584917892b04da1b629f7c64f0902132c8904f9b89963e6a0f3c6ab03cd4fb62db85f48f53132c3d445678cba0e442b34de3a2960a0c6f188129b4f191c6d353eb8caa493491f86a6a7d31ad426c8522a7cf04340a65291892a44f27ecc4cf1fb144c62dc8850a227120c9484fef8cbe44c22b1c5270ac53f4e0ee8fd290ef120c43b48018d16101c889880085fb163c17e4ed79fde3b5c111900ca7cb4f9468e85d91a3d4f962e585d11a354f8e332846aa7c316bc2de8adea7bf0bdc564810f22a921ee296887aa7bb19143238c52a3c347842fa485d8ba22172913c07d244d4f6e24393d989ea14829ebc59327a915e617682ef04d615e29eac5c10aa94f4e13082a10152383a9e8c2f91a614f3e182934912f10c0e18193cd858618cc34253cb829e1c8a9e4cdf30f114f1e2028dc7086a014c1c0834f026211aa6e9c2b11ba54f1618f8ffea787042c0a653c1855600c29dfc1bd1a614ef625f91aaa5cb4b9469853bba5aa19cc6d187f70a121d9455953b9892246129bed37d0b054dfe239937ea68b0dd41b78c588c0b133c905451188a6135426c85108bff18142ff86a083eb15bc0fa4975934225dc189897493430c5c18a89a080d301a49a253b79a7a0e8253bca77276e0db45334103822a040c0e253b786ea29da9dac3cd20dd48169028fca82eb01440268174a76713dc29052538d620c0492952f78562221497b53b18d561c2a92ec5c324b94ebe6cb81cf27114eb60e788c6a75734f41d253a98552456a9d3c1cf08671a7c2198dcd9b9a0b229d2c415082643629d1c5bf162146768ce8542a74312048c0539f8052005c0ea539d952214a4546539ba6a60b229ccc37500254abe31f92ae85eb0bd48d5539585620bdc08782c69b87073408a82c883d70ac417b8dc2825304a4247915903d64e5c9ca840f073a11aa9cbc2f71a614e5617b939500a2011c0a45395805e03fc76a515985620bdc8ac5393856214c46e99296a72346ac434538f86c648ca96cd2d90bed26a618989a899d333142738ce890bb16d4293885c8f7b095c3de538d8916371a219c37906f610cc463538b856a040c6ec52818b5a4a029c4c5c50ab14e1e2e585ad0be94e162768da29b7f36fc3b0444385aa110c8a5538384120aac18a83089c9318cc318811725b60b241b18e48a70311dc9bf5331a662)) (q (ReplayFast.packedGroup 6 0x30e0618e869c5f454c96592b29b6f1b3c2da8feb0bed1eee1418a668187030c3dd4da5837a4f4222ac3fd08a936761ba84cf062643ea6a2c02925a534be18a831315a1348e2db85bb19010a8e06982a29603316c1ba8c8295eb122c6ef49a184fe2892492c28325b1246e1ba8bf89227000c08a9358921f19b471f93ec875b0eb47e7490d87fa369a484c1cf0b8a244a482c3011b69236e35a83408a03137c4a7400380061402458cdf30fd5127e24f82c8913f045c6c1863f25b5220608b8d830c7e10da433c1f71cf9217e42f82c880070c04001485f8c7e0cda40fc4d31b6d1f1e0a78b42893f18fc21d4011893e0042110c317044242d239ec11704e91c5e2d891d88007140417b850100061c5c182890e8e2f000c44f87170006217c46d888104f60c5c32890de8e2f000c38b889f0ca2236c2e1866f0fda1fdc3d987510eca1cf476488b08e7b000c0de81cf120a3a1c48447178006243446d8003113e217c8ed82830fee1d9492688b08e1f19448ec4709a27a18fc6c147078cda1bd67ec87ec8dc317146be46c78b7636722e6c5bb268d15de08b8d2325b51406924810b103d11ae2d792e6888b16b42e485f4888307f4737442d822622621f4cea121a6425a1f2c6fd02850e6e31e86330c7218fc2c392c926dd0d260898dd7226e18fc21b830106910e5e02a8d4487130c544bc43498d3a0d0437e814c84cf099c9574343817e0c9a170c301022600ea13bc5cd0be909d626d843c84e7039c216914e84472bd4580847715ed07be02290e4835f4e548724199893604de40d9058824306fc061c73d10ad02860f7905c813f33dc2718d0680c74ce48a5405d87d60f9484e400b808e06ac87281af015644ec0058667014a018c76a82b105ee04bc72993df22d634f2005c1ab008e06bc87280ab2276048404f804721ca06ac00581af015644ec02e856f236604f4851409f808e43944348e5280bb1bf402390e5015a002c1c480ab227615dc2b781ab035e11c433380a500c60ac417b8d550bca190487580a0801706ac02381af21ca02ac89d8667014a1bf40b28063134215ac04f82730332048402e86670aba0b34061800b1e3e3dfc7588f8b1b4a11141a283ab00f20fa474e8f191f4e3e1c75590891e95002e052847108d6199c2ae82cd018602b40548223026e14048708275088a1c5c383926104ee0fa4005886684ef423c1d5839684eb15747a28ea51e7601e41d58b8502f63cdc8448f1a826f11c4290813708820f9c62f89250756219c79d4223859a14142858501026f3d048538ee9088a0fa403c886680bb018c02381ab035e4394052819908e2048423580ad01523e0c02e85050a16140484a405d808e439484c8e2f00c602ac89d80a5035606bc4d0819908e215ac02e83e5212204dc834405d808e43940908f3d1f0605f40b28ee500f2017404f80c30ff9066613a8199008e06ac0d782cd0dfa059480c8ee521263e0c09e8f0d0dc2087c11182151fe909d602381ab035e0bdc0b2809f033209d476882771b4a011c87280ab2276018c05281ab035e268406182cd0cce15ac04f819904ea01e413b8ef11f1603641f486c7030a3aac7c382e11aaa179420b427780f206ac02381af059a439406186fd02fa09dc8108efb07d21c3a13bc0790356011c0d782cd21ca030c0b2827707d20e6c10f8223042a3fea13bc17d0d8e03647804275827604f482742738a9e177476a82c11a5e474a0ccc3430242011c0d581af1daa04ec799409f8dfa027c92b8fc4826f06ac02381af21ca02ac89d86670dea475c1708199028d028685b891b1035027e02390e5015644ec03180a5035606bc4d0813704e6085404f80a084e7018c02381ab21ca02ac89d80a5035e268409b91c50a9e465437e811b1ca61c2404f827304b209547f14273859a05941a487c7027a46cc810827504e609dc52d47c7a04609447fe470983561c221cdd0a51f163bb409e86e11e290d0e02381ab035e04f476a413780c6011c87280ab227602940d581af1342495c10f8047035606bc16686fd02ca027c1a480a181420d0c09a813720b50d261a4825904aa3db475e8fe50dc204f477b4349869209447fe8ec51ede04f43708ef88693408c7658f73027a1b8477e43438dfa02841a1409f808e4394055913b0ad606ac0d786670aba02b405286fd00c6027c050812106873ca41288f2e8243011c0d58e4b035d028637e825904aa3c9c37a8fde813f028404f82cd088a0484383926107360d0c1a488ff1aaa1f1c84f82591ff13f167e2901b04b23f827e2c25104aa3fda74ec185088e3f1474e4eab82fa3dea1aec07900fe3aaa0ccc0870c820d740cc51f7940a13b44fc491b882e14821cbd099072e423a235c66908d6246c31b863f0bc9468613d8283164943be3228647196d41ae85b843a9e63133c1ba9340970b0d1478c45e5970a179278cc06107d247da729c6671c9910e608084389c9b0ac493a4e4b825e3b52706c2490d36148a6aac68b0c82105620a8d549c1713640b84d55882600ba442c35d110934be34b8ae9a4ae0922540c47709022a024d0c6670356160429b93de8fcf0c0419c439987d20e6409047db955228c413f8a5c87ef0fdc28147cf872211d483546f1885a43c2372c5b706de0f5235cc1a704ae08420c0c6b902f6060478e46b9a4fa3c62210ce4d1ca6) (q (ReplayFast.packedGroup 6 0x119c292c4711f89119e23382e1180d119e08b84db0ce6368c4a087eb09be42fc2338c6f080e363c96d908502ed119e6f884ed18ee42b4632441f81420d8420f81170ca21a3c5db850d08e219cc23387ed175a1ecc2038e4925b60d8c179853d176614943138117080e4b6c1b186730fd61d1c3f6877f0ca2459c6d182d30b8e137c0eb8d8f0b160eec38090b3215a2eba286c11709b6220413a81bd1fc1119e33987eb217e368c6f884ed175e42b45d5441f85c23e2a1b0c0a116520c4c1708b3682fb316c580894681434f740be80a106c2320c6478b591772276c62d85b512fe1d64510814f09aa38f21b0c361139605f41b080a1083e119c23893dd08ee274c28686f51b260d5c63346f58b6a1bd43ac897e8deb1204510814f1ede1fec4e8450d88e2007c5a5835789a20d5a233c47117520ea423b84d117560d5e3fd84f51a8e119c6ab835708d9107e4e986f513951076155864b22ce42e447d87ed0fd61fdc3d6817f0ea21d1c3b283eb25be0b4c92680cf0f790d860be84d510ca11c41b0810b060205dc0b2814c86c321941b080a102fa1274627864b083a2d2462c8bf9055616d46c4870f0dd622a442c850d02fe0fac3f687eb0ea242fc3a38a210886408416a441d90ca11c40be8477083a364c9ec8c66883b05f443284771c0e0284627831f0b6a0df4387810b083e10747814e0788e2007c9ec8b4a989f11c46298863261a2162432c36102fa02844328c4f09aa19cc3f687eb0ea242fc37a8b491442452c0a784df097618fc95d486586c20284627886516ae301c6d7c67322ce368c15588fb0fda1fdc1f591b10ea21d9451092df065a096406787c090cb192c4a0870718ad0d86432817c814302844ed80a1131e39cc0be89cb13a615b42388f6f0902274426886b51b5d02860508361177136de23893e886c3320c62d83610b360df41ba903a8a03172c4228db710250d861898301181102860be84d510ca0c4c18a8e0708e23ba4280810b0602375c0bb817106c23ce40508ae49e73042c1c28d629dd311c440393d92685381e62786f518b2250462b4c4f9902250463f486597622ea4432847108ee0ea49ec8baa90cb2ca42b6c6510e0d05f62b689db0ada05f4627847113963dbc43289d10d6a0c0448283411c1e13e42904c4f8ada263c4a7c65113961c1c4e9456d82fa4f742b6894f18b6320c6478b5918e2195c2da83ff098e482c2718c7b0d6a3ba24a7c56d02fa313c180894e989f381c3288c4f0cd9381e9ee8b5716a24064703494f88e2042c9a4814d028e1bf40c393308adb1a44347817d0ada316c6418c8f16b231c41ff894f101e1ecc2f983750a86109c0de80f71bad253e32b8845191915b645487eb0e8e05f42b6867f0ca23c2415582d502363d74238894f1036471c95d4f0988e214041d4467f88e2007c280c50110b115b645487eb217e15b433f865111521fac85f86f518b2211462b46f58dea22a22b6cc810c96211463f417d82fa276c7398f0882fb0c7c0be856d08e24f740858da926863c246418c8f14de4a0c41ec5b510793c2662788a88adb166c784417d863e166c0be843f20fa15b48194f099f163fdc1be837520c915b609c8141027e3df479c8e8f1e12032c2b6502181ba13ca80dc27f065940665a484c71699313e43787ed27ba348c39f84cf1d66313a7fbcba906262fe233fcb490cfe2d5a0bec59b02fa3dbc2cd8ff702fb0c7c0be907d10363ff60858da882fb042c0be4ffb98e239546344f6f9ede272a7fccb591e7e2cda7fbc9db139e4e144e64da989b2356c0b88165030e05120bec31f0936141426c8d5b02e205940c38e8f1e123ce47be80cb006a05f46d44ff5a28e086a7f5c64523953db69368f6c9fcb13348a64fe380aa3bb2768c2f71da13f861b184029da3044c8aa4ec5899a274221dc43b093e102c20481cd038e00ba739d3771d8a2e5272dce451ce6089c72d4e91a3ea3a421e6ced120920f3481b4fc589b610dc21e84090702013c0bb4faf89b6045c4408275066e01548fc475b84121724940875b25493e2e5d8831318013e1e10486d49a5f34bc5ca831715793e1615d83969f0718ec31f92ac9eff06240b84f7389b64a4408684950a3a062c0b84f6f93b611dc4e6472d81a60262139c1bf0dae09ec3964003800609ca7b6c00320d535560018d54882b000c20a45e58006179221cc00308713d2e001914e8203000c0804e9580063a527a2c00327bd3d0600193ac9e7b000c9d34129800604a279dc00327253cce001939a9e5f000c9d24f2980064eba0e2c00303893c9e00192f88207000c0814433800610ca78fc00325ed3c6e00191c88e6b000c39a4f198006441278ac00323313c360018fae9b2f000c6cb4ac980062b22780c00326b50f3e00183ce8373000c0dc4dd38006374a77ec00326a515160018544918f000c46348ff800623fa71bc0031c6d0546001815090db000c4364efb8006449277cc00321e93bde00190d89de3000c86e40c180060302017c003005d3bb600190b69dd316ec58084d9124e11c429145df8bbe29aa772c5af0b6a322a765cd6b136d3b1618989b69d7b4e045fd47b98996274233fc69106ea1c1c30f86210f7219fa758c26513a53a9615893b68027133c1ba86c70c3e18843dc80129d3b12647c24e5387522ee2431c86318e538fe2de85af15dd) (ReplayFast.packedGroup 6 0xb0c16581151df9244e48982c8964f244c77e82c4955b06440c6846c95572ab418b831315552ab6593831515593d0626789b88a0f1a442834f35a1721fdc3b291671e6a0cb279fd3e11faa30fa79cd16524013c7e26689969e1313345054f03899e2642774c4cf12d13b860928238973f2e7c1234ecd89ae1eaa74dc1cb1dd9220626d81170e26220421b840b1ded394e2df85b115dd3946335836a9c931cec85f914b0a161f2a71ece3f15d616cc63f4e078992280a6fac4c913f92c4e2668b12974b13345ef4acd974a0c4c18b8acc974b2b8418a8ba4970736c41934b179a1a30ec5c18b171bb62f924afc31512bd2b1e1898317158d376e104912c9b6f07142c1413f827e0cf2540c1b3150136d62db94089b5f14c4917834f07e9367620285310d99364e7768434882b105425c4d8f899a133c6554d8b899e13346574d579dda355a6c4c5c526992a060f8825f048d246654089189b0b04047a04d57820238ea628c55b0aaa314431e80531bb12eee5dd847b177d317e8838c1d08ee303a62ecb1509024a3a627ce9b13c12eb62668a08973f3b841244b4985c2126a580c1cb1e8908e6299823882930bdc0a44981862e260256dcadb062a2e7a538c02d00360752515c4c913bd273e05492c6878f001c1e3494f86c63e4a4a3d30319512466538847b14e923ee00c81cd0592012c56e48a1862e2b1244ed2e5058922466a8814490e31ac49a548659d66277a431d2e9086d1fee41d8487070224623dec4e727dd1ee613d924c8cff199c130826326f9150620a8f1e8a1b16e413f933a89d7378484d832c881f103c793441f8f72272a20ec4c9139d0c462668c7682fb3a1c06fc363037a227a050c36b13b602840be836b19062d645dc80df18f61acc15586450622316c646841d18e249747f28af2883b0c4462d8c8d0a5216bc08b82ab0c8a195c2628df109c6453440787a115e61ecc2e18d3f0a8218e46c2431185560c44638868b09aa49dc646888b15e50c46322865709c60ffc3d085291919037e0be830101bd05f61b589db06d605f463d8c091772320c3228b5909d6316c2dd811709b630245dc831316b20c4420e841f0a1205c4286914a89d7191426585bb06230c4c32b836127e61cec9058c7118d2487426f831082fb0dac64180a10b7619140be847113b61ac45dc8c0906262d6432b84d90376133c7b98c5a837706ec905417d86d6276c05086b106d630245dc8b59191a3dcc64185af06260aac3228c5b02fa31c434580a315e6133c8a6436b89d60b841b54389890e24621b5c0a109d601941b589cb13a6268c33f84cf0b762144929838886d70dac032894e89d701940508e7309d6263c3de87fb136e274479f850b10b11fee73986731b46268c3f5846724a91ef63de84d70d6211c47ae851c8f7b368c26f86fe8f4b135c93946ff892a1ac426b851c89d70194275467f9f22272a275ce7313a616ec064885086ef4884438436b80ca263a142c5bb10a1047e8e8929881bf236c6da8e0f03223f6a032c0df05c2028406f811f08e2042c1808dd70bc201940a6411f8142037c08f8285055646c408d810b0602375c2f0806502850a161428bb11752004c5d7428581be028414286b31ee50a1606f811f050a36dc15591b10236042c1808dd707ca236a142cf091b46137c7ed411f81be2d443258b490cfe1c1a06fc28501be047c1b5837709d62ffc91e913f17f513ae32884eb0f4a1bfa3d6cc5d09c613b462f47a588e2043413a8363227e216479f908b0a16394237fc2ab09b642e43f687511d9a498a275cc73247a477a1bbc36b023e037c1898bff022e48f47e2848b17f50dae050852501bd047e05080df0a4a2ebc91e913f1755037e14287bd0f4a1fec06f811e862313548948890823f190c6ee85bb01721cfa06fc2ab0ca21a3c3488ff70626237446c934317fe1eb433691b1247a137c27184eb0fda1fac5fd8bfd0ea217cc3a384d51122037c169814f0622069c08f86ff1bb60dac1bb47fb98a63e2c60088631b5d1e963de80a1063e0a143fd84d90d621e9469747fb89b21ac40858171029e28843a9875910de205c339915708e206ea3dec0a1063e0a143288bb117521ef472987068f7b13643588651176a1e9455e8fd714811e962e186f59c3e1a82142c0a116a22ca414286f5169e48f489f8b4a8deb2ca414285258d623dca142cb3716aa2d243218d9c81430a1405089da8a1b053c40787511441119e85f921d2296137c0ed8a2086c3138c82140a1850a028408b8bb906c2136c6418c8f0b6a19145ac8657083a101c96d817702e242140a78d8f1442137c6fa441fa25e28ac26f81db829e076a20ec11718e244fc7fd84c518f6100e24a8da886c30c4c1708c08850b02841708467050a02841b089d313b2044c2388ddf0806495442c440389ae0cdc21e863f06c619448ad840286c3119c3288285083e0d8433687f70eca27646c589b70ce21072233c98f050b0a140508361083e045c292865109b6119c336428581420d8420f850d0dea2d5c2da82e105091bd608b84db08e21e946e38da9215d0a1633987f70eca459c2eb85d51b462cdc450889d1ff24eec926817f050a1ff2286c11709b62d4445484678fda4b340b8441f93462edc0508b290ca22ec4286847112822ed21b0c0a106c20b84739436181420d8408b841f0626)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8c84589c0900f16c45b247bd8cda1fd43c5876d1f1230d23b6c66d0fda1ecc98b8e728b9f16c44ba91d885af4ea40bec5290f6600c47e583fb1049005e328801705ae05f42e785b1099e476228bc68b09b200742e281cf1bb21a840488f331e02162431f851706a24cba16bc65105ae1064403866d0fda1ecc2f98419121e1c4475e474d89b2125413a927f1121108e26c817701224a4424a91f904e905f600b84d90ca219ac348866f0fda17cc0be84e90b9e201c00e810b02ee05c47128165028a108c3a68c2515aa4d94529474d8fda17cc2edcea31a5d108e26c938b1bb202445b5863f0c720acc1b183cf1f72108c28b932f261d173e274866b100e00744a08c1689d31364086849502e209d4712837b24fe176a0bec6510cde1fb422487b3002e05f4215c8070be6237448742d7802e194433787ed0f6611240be82778f7a30420bec4d92522043424a889907f605c413a814f06c63f2c8648c2a802f005c62f817d181e3074328866d0fda17cc7518bfe82fb005c0be874d0ca22e62102c68f0cda1fd43c587f30d9e0b5c13b85f50bf6288c21585cf019e09f443e887f160d05f6328801718be19b43f986cf0fea1e2c0be84e90d221a3c3f685f30efe081407b889317f61db41b68c1b07ba135498048938cda1fd43c587f30d9e1fb42f9866b003a3a8c46c4205840a224c68a44e98d221a3c3358c0b11c623845fc801d09d2305a61dcf8b15b12e662d891048e9b3534605417d802e05f43a6490f9822307c7518c0091bb17cc3d987bd21b23af23ded31717f11d363288c5f181e1c1c61a451397320c5456a417d802e317c0be8c110f7a307a0bec6510cda1fb43f58df31fb2302a00bd0b10a2605f408684db0e2619442d8918123d2420400b8ef70a8905f6328866d0fda1ecc3a68c3502fa3f2a3a6c5132046353460f45138ca219ac289874d003a30ec2e5890e8e9b408c61a45138a26194433687f50f16408c7c48c1e8a27194433687ed0efe1a4434788dc89d309dc3a685f50bf6144c274912c91bb136c086817701120f741b1888091b3236446e8c0703264fb488a85fb02fe4944896c5cf2379408e32880df8dce037c84549ed9d6627b27eac2a91fa901d634584d100e928b65168221149132ce2dd8cb2868f15dc1a34bc18a6245ea583c4cb085644840bf91b894af09ec5834a3f84fa2b52511ca5714a2288c51f831522090b5e60b8acd05ad15de2bb91e506f206e25d6c707213d21ee0ee887a957f0de477e43978b622f04189870e868f4d4408b83970aed077e77481bf03bd01069578246802319449af90b90fda190c2948031068e1c1c85c87ed232635b4328935f0dce010429485af172e1c3c0089043037e2afa569cbad037e1c1c5694bad8e0e294258bc4cd19592b865d191d885af2b8458b85b32209083656391d881c3408c5d64011a1721fac3a387ed0ea2194432182ab168644b410693c105ae038400842cf87fa194416751298b621c3a780d1bf0b8a155431e8f009583202c96a831315814496266870e9b430c5c4bd42cf8a5a36841c88565059e0d2a780d2b11e01441e759899493170c4c4c54973862e25ca6c2c5bf1595232e4658b6b271218f4943455ba37e17146c88c4d0ab60dec6c242398a6208e233fc25f0cfd43be24a93e6802712040094e9b8d621842084c1ab021115fe14b857e8a8b1514440d1e51d351c168f288808de3136474e435386a61bc200bc02b002d0d7603d835c85c7190c87740ed85c603b2125c24d0e0a092a021c699008601140bb44438caa110a094c66502511c96322872489131984244432b8d220caa882c4cb2741138606e84e089e7060c27950fb8b1e4fc287ac25f27e9042600c8108a1c3064489c479f89921e7a86fc5bb23f52ade1588ab69e7b133c91c4ef5899e3bd2794d1bf1e792dae8df8f28837306e408a452b899a2daa1b3c3670a5614f2627cc4f090211ec4ee436b8cd614ec86c836aa1bb261418a89b0889b11344d350d98d224bf43109050972f43145698315172d431618b8313157d11ae294846a8a8b47942a2446b87fa43142354ba3a1a62b7c18a8ba2a1a70c5c1898aca88ab115493d87071371115629d8691062e25f40ef845512f542de4e28317130942ce1b68ea3001e330a853c707096542965e183131829427e5e28313182d3e0e3188f82a13b0c4c4d850958cca18f484a8efca137327496a5089a50e4b3a7fbd0891fed2d968c0870f215d106e32185292116106c3654afb982e2d9465e8afb1bb62f1284ac39d0b15424e0348f26a037250480d5091899a2dfa847c80f108942263fc8ff8a037261480d89c4a0d7132450049638c861c948ec87910c3e193c328853d16d9257e4af89629a2b1a4468a505da67221124d6c9ad06262702821c4cf099a29d281dc08907b93a6e08b889f25b6074c74d50238bb2459a153c23f054d40860a58fdb1c65406635a85229ff7133c4f24ff9899e279a515c4cf14553fde26789e89fcb27a42658a0c9fc32d8423b8b6c9fb70534071814a9fab044c1644adb899e2f02563cac715b53c8e61a84cb182134e626789e2928f3c8c4a34ce999d2138c69c4fc587fe473a7c8c4cd260d260e4c18315135d039611e818901ca0b127c5c31517393df600b8ef69ee7133c59c4f5d899a133c5af4f458d820cf40c8846e822b) (ReplayFast.packedGroup 6 0xd8c189827527322eea106c6510cde1fac85f842a81bf005c1b582cf01be194433787f70eca08344a08c9b12dd08364a0898683bf250457d40df88d6077c1b5820d01be176e35884c314561a2c8f3446b859e0dac06f80170ca20ab42d886510cde1fb42f991d9101635ac751897c855b4a3c6d091d883bf0dac06f82ad059e194469c935f03be1b9a167c36b01be005c23582cf1fee194433787ed0ea217143fb8765039e3b242f985db0a0e269a2edcdb513d217ac4b442cf802e11ac0e7836b01be4a5c328866f0fda1d442e287f70eca073c76482cf104911ae10682ad08d60dac06f8ff688d7130c3589277063e3814710814102cd0ab61b580df08d626ea0d1c2ad03450dae00b820d021613640b88e251ab6463406f866b06d600740b281450a2e2c842ed89411061176e328866f0fda17cc56091d90bb62e5a28bc01d039e4e2c6ec80910a2e3c047998d970c660acc5b580f10b320d3c05d8db120950dae00b86510cde1fb43a8820d021613640b8814f1686037c4498ef31ca20dac0888ada86d7194440391d906d62b1a449c0170ca219bc3f68751041a042c26c8171029e2d0c06f866b1126260456d4893802e194433787ed0ea2083408584d902e2053c5a185b101be201c8ec866f0fd642fc3f685f3112621145d68bec912701d4728836b2165201e328866b13020e5a283c1cf0a0d0b3e328866f0fd61e4c3f98771134e268c16789ae8b9f25a497a897a8b431b9c0de8ec888d7194433787eb0fda190c2d7870f096611ac22643378d2219c2106c0df0ca2083419b8eeb0b9e3bac328866f0fda17cc38b81cf09661134283c8931f250cde10680df0ca2005c33787f70eca0cdc2d8870f208626e422ac66b00390cde19b80170d1e1a4456083170626194433787eb217e48d456243378216083406f8651002e19bc3fb87650fda1d4433581cf0b8a3764764863d0ab20d8c00e833722521a3482185eb1b150cde33787ed0be61a3c348833706562edc5e8911b213d0cde5df8f931791083606f80170ca2141c77980111dd6201c22a91d880233bcc3288011066e0832008c10b0ca219bc3f686430a521b9c0de82c90552004401883fd218a1c3c82192f50f6a2bda283c0df0ca2141c77585a1137726b489445a18b5e429c8ec450781be194400b866f0fda1d4408585070b4226ec5a1814f02e22706261912893772e9489445a18216194433787f70eca1fb43a887eb0b5e4d7c37391d9037a410c16482a9083616844dcc6711b1516862e18ec906de2ea20d1cd6d0b4235a412c81a28a0f005c18986510cde1fac85f85070cd6260608880a092631c1c5df431d8d1e0caa06fc017063a037a3a6c4d702264c543a6431d8ca2044c26b8495087a0d8c8458e3b08161024463871109ae10f442f8ef70a9e0c7483e48c7822638ec31f86370c62135c24a843d085a0f6c6fa9089100f3bcc4c091d887b712547d740e181a24c6206fc0170ca2037c1ed86c90e2e005c328866f01be0f6c36481130e221fdc3b280e12036500a24fc713093e0dec463476da10224c2070c01701c2163479a46c98226201a1edc1130e22194433787ed0efe1d4433591e50aee2204382854509b635d41b183791dee00740a7815d02ee2c845a180890d920f6c40583bf1585141e4dc8bca81bf037c08985070ca21db489587168edb19442d7935f0dce1c3c1b181bd0986127a283c6510cde1fac85f876d13e248d450340df8ca2005c06f89c10a0e3bcc19b870e8a0f270400b865101be26ec66585070b624b524ddc6510cde1fb43a889bb27962d0a4e0c651002e136c8f281130cde1fb43d9866b062602844e0843b13760d8c8458bca93834c5c56349bb89b6479408986510cde1fac85f843b06c6422c4dcd23517bd25de33589dd08fa3dba4b2cff70e1d243e328866f10de190c2d88eb30e1e13344fd48258ca219bc3f9877113ca25a4412890e9063133c57d482593ba27941c889ca849b05946a9824c86570cac866442b8856332c2428c60885711f491a8c72866f2e946ed8b12802f005c2158825066e20c24a7d387182d20c6328866f0fda17cc4dd89b91d4626da19bc49509ae044c19b8713081649bc4188ef7118d23863f9877111c1224e9b9836301ee224c9c4493382260cdc31b8932921f14b49fb48e192ca21ec4e148dd8a521ecc0188e8705524b82412c825002e2702412c6510a5216bc86881bd0cde1fb441280170c86237416482a9006223844dd48dd802e26ec328882501ee005c33787ed0be63d049b988dc91c30ff446ec5af1e8212cc8ec48258856005c24a811309ae10f432888249133071c39a487d838e3cca215d0b1002e194433687f5085621f49ff8899137623748ec85b312ed23764dc89bf1f363b2a44cc0170ca242c4336842b10fa4ffc3f987711132113446e9355184923760e79297184221ec52948998856005c328887d27fe1c5c0e793ff216219b43f685f31132376431e84b3129e4e2244cd3ff216219b43f685f301ee4dcc25948938c7a376243ec113223e16c45b2880792ea1c4679491bf039e232c6ec871306f63bf2215c6512162201c33687ed0f6610ac5fd8c1f0e22302a215c017100e4ffc32890b108562d9469084e7224110ae32890b10cda10ac3f648078ca2005c3dec9bb022621f485887bd100d21f68ea881f104b)) (q (ReplayFast.packedGroup 6 0x13aa019c0170022068c335820500663d040e09128840b073c8df85c5091e4e2c085846b1e024b146ad85991b5218fc31c80910b12424c27a8db883470704019912903463d020e0c033002e00442478651040a088c1ab84b31ce6120c33687ed0fe617cc36793870381088e11181cf040a1944337929711c1088e10280330ca247c43d984b3041b47344d64205802e0044247918d0216356c04881a3039e4e2c7998b6b1b520d446a341a3802e0044247846b0066476c3f687b30346305c8e68c408383305c60391131861068e3f590bf261a4a720aac36f1235019626489bc8067004476680168023005c0088155006625d40328c5d1dd61c3a032c065090a2c5438784c30f5501963d584c31ca61c3a019c1550022005c328913f0346019433787ed0ea200cc0888af7122a2efa0d1cb97090205f661d83131141055600b815502fa068c7759128834727043d5417d82aa004400b865102fa068c4f0848313a1068e24084b282fb11c40898dcf06c60b3c84589ac82ab005c0088651227e019433787ed0fee1d443b2815502fa17140e78ec9075105f6328866f0fee1d943f587470fda1ecc01985b10e1e410c0888ca9177e3a1c75d90c082ab01941898017227e0ea400840658022005c89f8c90806716c48924011802e19440198065002225d40be8eeb02220ab2008c03300ca005c89f801102aa16c4088870f099a2bdc6ed8bbe82ab19443358313062e2b1418e801d1599019601990b90fee1d943f6877f0ea2194403281550b8a073c1678ec91dd6068c1678eeb13560c744e381cf059e2e8434782231349055603280170ca205540be8eeb034505f60898af5121d05560be8065802e00cc85c87f70eca1fb42f987510ca219ac89f810b00ca17140e780cd1bb23b2431e938906c600740aa85b1213505563478155001e2f6c1958bd482ab1a3c84f832b177d019600b913f006642e43fb876500ca05541c6870f1b160cdc821415580ca005c89f80330b8642e43fb87650fda1d4432885b102221c3c2668ca90b4224c2032c0170066194403281548307077467841558626070489f837d063e2ec41b69062807f0ffc8c3800f251a0efc252803f01b6060c0aa41c18d2244fc1cb41118b62133c38740338ca200cc2d88111223e25d48c041118b62005c328913f0cda1fb408891810382133460741118ca200cc00b913f0b62044433687ed0efe19ac3488b97003a2b34697820506da2b641ee822d219900ce019911f0ca2068c01981110ca219b43f687f50f161fcc36785f30efe087c10682770d1e447c0af89be84ef0b3c4a7420d859e073c5d0868f223e0834111cadd1ce6022461b420d859e12ca019c01702221944335913f039e042c164863d056619b49c487ed0fe61fd41b1876b0d9e1e2c06685f30b6247a43bf86430e7e47a410f868f0066003c614815f20762b72066c1cf02160b2431c85c509aa1a8400e86b680671a443478c0f17f244540c983b907ba05fc01980cc8383190c267873e82bf057c46c4111802e19440888f3f038230d42668ac72301070632881c1223e25d40d141c18ca244fc56986e682231944088911f034604440bec017135a194433687ed0dce06f4853848b02f9044600b8651227e04440e08f230345070600b913f0ca219b43f687b30e0e09da088c017227e087c328868f0d2219b43f687f50efe17cc3c5806503823042032c66b022201920e0cc351802057e0c9911506da0f740bf815f0a35068e2d8918081bf042c6ad86cb02e1005e2d8801701be068c238820d01c2070411182d712ca176c38742d7862e368423b897c844711c40898ddf05ae16c411142d7862e35ac23e897c84471944337886f0c861c3c20e847d13d908360d180df0ca2005c33787ed0ea208341118c5d062e245438784cf177508360e080df08e2044c6ef87050d92243a0e0c1a301be11c432880170cde1fb410682d701c2070415685cf1a7107063d981c081c313640858d5b01c205c216bc113118e135c8d2420d9de608344a3822325ea2462106c4710ca219bc3f6864302260834914852905ae4342106c4710ca2083421587088347037c4128483034611c42f58807059e19ac7b7482581be068c23885eb100e0b3c4bb48078216382c6ad86cb9c4a4cfa2f5c2cf06d719ac40d42cf82261c420d1c0df08e2194400b866f0fda1ecc0d1838d059e0dac2f581c10ca219bc3f590bf255227a22f5c11310be231c215c1bd21cd0dae16781a301be194400b866f0fd642fc3f6875102160f6c705814f16860da423b92a917a10da69548bc4859f037c2388651059e130c1b4842b24510da606f82cf0d22068c2388651002e19bc3fb876502160834845836304ea24643388cd08347087c06f8471002e170c1b5807508d624cc51581a3062644a20d1c6510cde1fb43d981a3038311dc8e689f08347194433787ed23261fac32185b1106e27744f1896913be14a484590d1038210041df836903461b2a235c0751ff90dae06f84710ca20b3c261836b225610ae775908b02264a821b5c0df059e133c34684710ca2005c33787f70eca1fb43a8810b041a14a484590d106c606f413a8ec917750b3e06f84710ca219bc3f682cf245216bc29490d1037a313c0bec64302263f540be42cf81be11c432880170cde1fb43d9810b041a16bc294908b23b2) (ReplayFast.packedGroup 6 0x44328820d0cde1fb43a881951ff210b483541958986042c0ca82218f8e05c20cac195099e2f0a106c4c9099e30bc4e28719182900ce11285bf006600441068220844b00440198985041b1944106866f0fda17cc041815700660044335810b01a206540708471003a2c844058af9160a3a8c5774195a34e13a2041c01101063c240ca422393ce132c50541958066004404190b70ca2065433787ed0fee1d443b2870f1b0a42d4196822513090656041801100662b7c2df8220810700440ab810b032a130c04182ad19d608462a287131ef9065601980111746042c10686510cde1fdc3b287f50f161fac3a387ed0ea21c3c6c28b1505562d0c85a90c1065e0cb416a814f04a2069c0ca8225042205c439984db09c23174287420d806600445d1865115be16fc8ec415782ae08341114221a16e1c3a0abc1570ca2088c33787ed0ea2004426c810b02e2053c5a18beb0446194433787ed0ea2042c0ab84d902e2053c5a18d5b01121ce4019801105ad055e1118033002208b450890b70ca219bc3fb87650fd61d1c3f687511e7209dc906849d13620aac5a190b521820b547e180dd130a055c1108c9b0e1a3eec1bb4277a16e194413b422d8ca2088c33787f70eca1fb43a880330022042c869822d17d62c6c5a190b5065a053c11291d9098605c2116c033002208b411142d7959622dc524422da1a61944779822d23b20ab62678b16845b3bcc869810b0ca219bc3fb87650fda1d4439c870f19d6207c6ef933706c61c8c2388089233a053c5168b43116e2b2a111c011187e00cc79f8011006619441168223182a133c38384771846034485b82778cde21bc3924223802200cc3288495085a3b340708065044508b63288c39099a2b82111d0b723b1083632880110cde1fdc3b287eb0e8e42fc3f6875113620aac5a190b515661bac8a5924d05aa094406783eb0f8100fe0428081238500ce00880330ca2083433787ed007e1d442e287f70eca073c76489b0807f083400880330ca219bc437803f1ff228442dd909d0e4900fe1678849142200fc2dd8f09213a1c3a106c033002227120d1c4771b56141a0c9c7b30be614f43128426807f125426b8113087638ec42f8409039a0e02019c03f0cd600cc102810b1ab64634705866b0a2e201a019c03f0ca219bc3f590bf0066123c08fd30d229500ce01986510cde1fb43a8803f0022042c705814f168617cc1ed8bc3179e4e045f5403f823e004401986510cde1fb43fb87650ea219ac01f85b70b8a073c764801d17e500fe08f85c50ca200cc33787f70eca1fb43a88011007e073c7648be2807f047c2e2803f227e004401986510cde1fb43fb87650be61d4433584cd041a12040e780cd1d92005c5ec411f807e44fc00880330ca219bc437811f1a0632b42dd84cf0325047e01f913f087e1944019866f0fd61d1c3f68751043e00440d18cb30b7612045f582ab168642d486091b1023e1ae20d1c4cd007e44fc00886510346120410641a3899a00fc00880330ca2068c36392d506262faa0d1d13f0ca242948c0403f807e133c0d186510cde1fb42f980110446333c23b85068447133c019801109021714328866f0fee1d943f685f30ea2073c2838ec9179d068e328866f0fda17cc01f80110346333c9c08d028347194433787eb217e1b1c91a8cd6807f194433787eb217e004401f82cf195a48d464b403f802200fc6568c971966068a106d0a523b1068e85287b48327340c392831317c500fe8f284db021a1944019866f0fd642fc008803f0876068c0c98471227a1c2431886370c7e102c44c41a38d2233ac266846717c5064e96a831317c6194433787eb217e48d45e7403f8b76335c91a8d02806700cc01f866b040a004401f913f182a30fc43b8c048067004401f913f182a00cc62388f111de194461c8481099619b43f987f50d9e1e2c2db93ed032644542fd925104aa05fc8de403f8022308c01f8c39034613a460a8477099e19cc3f685f30a0d068e0088c23007e30e43288c3f07b63054088c4770e0d00fe0088033188e23c4477865108f619b43f987f50d9e1e2c0c991150b6e4fb40bf85fb09ca09548de4033802219443358033227e305400e8c3f180a120c3834033802219ac6118033003a149461f8c15263e15b2019c0111872194423d88b10cd9005e8c3800f01ee0d8c6e64011802e004401f803301a20834590865123b2005c008803312ea034624784d90216356c0b880d1028a061c24793d8807f004400b8ecd0066123c3288643007e0d5c337886f12ea044201fc6b1091e1364085851d09ea36a2019c017002219ac01981a3040a00fc328866f0fda1d442e287f70eca073c76487eb217e4aa44d9403f8ca200cc33787ed0ea2005c0d185c50fee1d940e78ec90022123c335820506ae3b344378643252e00fc088c111038100fe328866f0fd642fc3f987710fda11242f98691044637842ec89d513fe120c01f422393ca21ec4b441c18b6221920d1c6510cde1fac85f87ed0f66005c0088ecd03460e340e0820d0e1e12cc8e692a9142508367668ff68383068c00880171d9a1944019866f0fd642fc3f687510f66042c705814f16860da48e6884517d9068e00b8011091e11ac0d181110ca219bc3f687b30419068e00b8011091e11ac35885c31d9a1944019866f0fee1d943f590bf0966))) (q (q (ReplayFast.packedGroup 6 0x1541654337860604f4165432b99b213b467b43198b96478217ed03f24e23a0a174d0552092167c7f442419d060ebc81f410182020b1200fc01f048216b4018830111b609c44fc85cb0caa37ea14ac20915f909060188a1e82c70c0491985c5039e0a546ae92891bed00c618088db0d6a3f2424c93cd0dfa09da00fc301003e126c40d904e803f0c04357801f06063fbc03791ad0062342482d8e8b13a20ec41d7903d2626411a018c3010d5e007c8998633058a03dc7f7806f006216b40b1841f05d238441a082710bee1f5439f89cd0ece272a0b1d04f08fe11e464a85c920a900c61808fef006231646ac816320b500c6180904f08fe11e464c401f8d5e0c042388031235646cc17a82b10cc645c40de80f7027a04cc09f83410d860bbc18c827103ae45e42b5856f243e0bf43208a630bba0fec12089390986007c19589d10b96223a195cc79195e4144682401f89860cac2d683570bf61f543d985f31d0e38bc00f432b86ee0cac0ff87270f6617cc7438e2f196900c62388301006220b42c787ff066e0d244cb89e113de281c32b864707fa237484743498692172c2fa87d3217e3f344ee8d8113e10d264c789cd1396268c9ee89d30cae0ff429493c1211d0cde19b89d880630c04037834913a228244f089ef141a342429686590c8e0ff41c88e13071a423c01890470cf20aa49d5434980de11c418083490767172c82a434993ee139c1a443978b163eac157863f05850e36180906086ef319c4698c5886d302fc90c434383220d0c6a143578fba17ea1a4c99d13b227dc50c89b313d20aac1fe852d0c8e18aa19bca1313ee27a47f2905e865f4b747d5432b94f62a6c82f8a86863b19749f942d796c629e40ee8cb8845b2714094c22d0572287208fcc8d08ea338c41f8d0f1a3e256c2388d170f860dc442e81931a36203c094811f17210ae623882e106021abc89a9151060646b413b825184a2319462b847318ed09de180902112090946128892308ea333a128c81d195908b650e815f82be125c1a4415f8602057c829422598ca315c4698c7682bf0c04827815f13ad077e1fe8dc51b4d057e0af83010076126489a86af060203dc1a0827103be08466868ce111a632f20efc30103be083689a838d0409077e65681df1a0508162fd87d50fa642fc91a8c971aee335a0afc6790d5e163c102815f19162d54642881914d5081618091ab23660ac40e58133027e1614177415f8b1e1264111913513ea279c0af8a1683bf0dc41be90368383282c50084e30f51068e323872f0ed20dc429e8625124d06561a093d30679057e1b683910765055e267931082233f9c81590330b3e15bc81a40df8d220702068c96b098e25a2066c10d0845020e5d88bcb0ac22fa2019ce31038a3c3200fc4e71925004e1ba8c0e8023004400f899b0026007c00880330992133c5bc871916c500ce00f8011002619ac019808301a22e1a041c01f00222d142dd864b23b20c4c5994033803e00440098b710066020c5b184770ce61fb42f98ea316a900ce00f801116e2004c3258b8702220f6c5b140138022007c0098b8f17022d142db803316e244fc5b18481147100ce2db847b1471004e008801f170200cc89f8b630cd6004c00e8b868067007c0088b71247a2e0200fc1570022007c06f80cd006619ac0688f0282af00442d8815f0c96055a0afc01f01be00cc33580d1840a034206fc0df019a0044781815e81bf057c267815f098600cc00f80df08e2042c0bb81710cd6463428b8195019a077a0cac15f019a00cc008866b003a3c0a0afc011006603340af8195041a16c44c882b9132506564c889930c9e068a0abc15723b1057e019801f002219ac26c810b01be05c40bb918d08e2007428b8ab915564b52066c033003e0044041822d085a16c442884c91329020e89f84e88067004400f803301063c0c008801f0066020c06684cf16c10336085801f002200cc0418f73098605c40a785290d1a192c33790d10fda1fac0de875105920aa420d92631655020e261868d0d22190c24a842d022610f41b183db13323f2c3c891068067033400f801102be020c2d8848f00662d0418b8999156a11ac5c48a370b960a0c720415f819a00442d8815f25aa47644b18fe10c9e0dd45ad415f8022057c5a083131661057e06680110067192c84583750065033600f8011092a135c089843d06c63b342d8896307b6055a019cb3906262caa00fc0110066007c2618f5d1e3e06543b6810d0421007e0418225002219ac00f86730022033459f8313165d033600881570fda17cc1128033002219ac55585c5039e057c1898b2b002e0334596415f80660044555866b043e1fd43c587f30d9e1fb42f9877f0d1e089459c801d02bd0896041803300220894116c2cf04190896008810d0e222aaa019c01100663d7478f913f021a14ac32781951bbe207c238836326be42420cac4cd24b1055e4c5898c806716c442880330022055c0ca420d92e626320cac9971332004c4c841578066004408981570916373c4c583631682192c84541578022262c93d87bc806700cc041c5b110a100ce0088aab002200cc189808316562cbc0098b308107042c8f284db08760d8c89f80110c9619bc84587f5215e2db45bf878b1f1100ce5a08b3f00262ce489f8b3b24f611ec9af836f166d0046019808302ae) (ReplayFast.packedGroup 6 0x126c28286030c0e0ca40038d9b0a2a0fe441a8efb02f23a447bb80398196067438a921100e200e481b41638196067438a9211231201c401c8eb880cf0c04359833d0296019c24d415f9c661fba08fc01f052e014404a811f0e02465c18083cc82b30174041413780be10840208e470106396208fc01f052e014404a830105f902562a7838280cf019c0c492ff1b35020e063917e8083095c12d8e7680630c0400f86b3006216442c9804123560b0c16583030c7e18e431982b50566438c07b810f027e452401785e10682099c14d860301260254041822506fa0bf2041c09501ee020c9e78159023e396c094c1f91f45047e7c68eb5044e3ec204ac369074d020e17e835105d1010600f83010d660d0400f859306020a5c9cf8041256606544a64041803e0a5c018804104460ae42c9859101ee01440ea8383005a0e940418c6518ae31dc71e81de8107164c14b805103aa00b4012939f0b2245e430386b3036e025433c813f055e0b5c041811f06d21f8a08fcd9b1e9612c487840838c8e0a5c02881d5005a009407b939f0446001c7a58ef307f610943c190dd0e81010600f83010d6601040418340818739b41d78fd0810711c418086b322a60a5c20d4041803e0c04359804122a60cd418085e08083007c18086b30682007c2c980410602020c33c82af273e065469640838602007c35986790b26164402082af026e06f401880f700a20afc09f81d507064adc01681b1074a09c41b48eeb078a001c32083fb05fa020c6298ba901862b92041c425254e1e3c3b482870ee23a1c041885715d5010618085e1003f0104180801f11b61bf406a81ef0595007e020811f003e094424d90a3060201042338041023e1664180800b1ac611ac213411f86020cda05bd31f19c632fc23a8c8c812b0ddc73640418082025405b83010d6a236c482827704c20c6c15080ad0a42148c2688502816f007c05b804104a211ea05bc041016e0254180859b0b320cd400f82510dde0ac471683fb21ba46cc07b82230422047c65f838b05a1047e2128da70f0616e490987f5060e2c1205bc01f065219ac11640958602010405b811f235609dc04a859b033102563cd82b30c6618e418080952465047e1808041016e007c0e7859b029a03dc7fc90a3263e047c65f40b786020c0c8768fef039e1652020c01f06020cec8d5879b1bae0acc08780b7008208a40348129073607cc102412986761e6c6eb810f2356010411480b700d218cc31c815f0936166435a8128808302dc19d801f02c6275c3cd82b30c6618e46eb91ab0382152c020416386761e6c1598633060246ac00f882902c61c84102cfa512d9070631986390c7e16542cd894d047a0c04357834104e2253400f8499021e03dc108834302521c0426081c10b6a083468141c1840a32b40e08d0286770c0419d905287074bcc1c1415f88e2007c0af433b816e007c194854f250a08b205bc0b705bf0c0482940b7860211c400f80b7250a48cc7fc8b2105a3437496a42af860246cc1588f0f02660bba0cace3307c904de1579175067504a618080ff027e0d04130832707b60e5c05781c4816f007c09440958b8a01066fb804f1aba4d5c69d80ab0081007e00f8301012a02dc23383010cd61bf446d8198816f02541808467003e4a1404a83010cd61bf40058d63235a166405580a90fce1a5405b8326812b0254180813705860acc698801f0cd6058c3908fa5033209dc238819512120b420cac01f026e025418082cb021e0b0c1598d310cd60ca40b187211f4a06641be935714ee24147c08ee31d2608f45238f5a82c70c0446d87e70936408204ac301026e34c400f9285012a236c35a816303290b46774848112c102561808d310cd6126c8108339067a1a6c04a4137803e107c16882df039e0c042118301026d0b7e168841f039e0c0419a82df0847236c48282612032148415084d1082d0cd6810841b06710b7e20f81cb003e19ac2cc830105a23f6c0e9814d057e206c37784230296151c333833505be380a19ac5990cce074c18081cb0a8e053415f881b0dde3f6c211854d0a9e073c19a81b704be0a8405289cf1aaa1eb485042d1883e073c180801f0cd6126c168847d8d6a0652168c41f039e0c0400f866b093624141c680ff11b6098415080a508fa074c77b80ad222e072c168806f074e12cc1a8842e896701bc1f48d5920c111f620f8301003e19ac24d8905039e236c13082a1015211f470744818ca22c844af918088fb107c0e78301003e19ac24d88db120a09841508b210b32074c1c680ff014a365c09982bf0d6a11c40e581bd0cce0bbc6aa81d7082e147c261847d12be4b5223ec8db04e2493a23dc30120b104de3358136883f007c180928520a50b460528ac91b2e199c1688e290b021a5c6b942d19212199c33f841f054238a4168446ba3660ac4333812f05dd119e698843d85960114215d0e5084f02ac05480d5064e1f9a05bd1b3056238b409785e8812b0b2c08782c3056634c405b841b015202546fb44238ae234f487f93b6883f0ac47528d3d21fd106e0a586c1016d0cd60e782b10cce38b41758261066a0a8426e80a51e5d102678a835103960e0a19bc6af235a0cda1edc26f17050eb647c890311a623f21c6c2c501db03b40a14377875a3f420acc15914c10d5e7318e6a833b032c0ce434980a6)) (q (ReplayFast.packedGroup 6 0x20c1b4833c81071acc77d93790679019e00392bb00d2001403391350141019e15f8f85056607540268633056a019c00291350b36020a07cc315101212d2033c0070602019c2cd857b1299019e414806680d30f2c003c069000e0c04002848f245901a6003830111b601a414b822905360a4c00386b50602001419e848f02964ecc69540698602001400386fb00d250440b14069800e1ad41808341000e1ad40b183010586001437d828f02a6029c07c9233237e123c0348aad027d03e6180859b06fa056407c4163860211f40034153920a001a053c4871bf9001e18086c3000d020e0b18152803f153c2cb4007800a44d40028007235612fc0028301003e001c8d591b305ea029c04182b10cd234f48ac80ff035614e4017844f106a15cc0c04083856219a469e840523fa041c87c8f4b18d64894042808726d2166c29c85751ee211640a98082814f001c8d58005097e001c158800525da0bd48d58301236645640d580ff005e19a41708d3b05fa20d2003c005226a001a052c37d00cd001e003801f0149001e00380a682c70c0400284590285029e180803a800f001c00f800502c614c40538051057e072c0e7918302bd029e0b182e10602001416180a70aae010473c40a7800a0c04161816305c2043c053839d1cf23bf49198228814f001c0028301003e19940b182c30c7e06740879357056614c42c580a70a9637dc131919f0bd9029e161863f0a6248c434d80a70679058e00f859b05bd05661618fa505661c82003c3010076007c00380a586021664829400785c2007c180800501fe043c0ac82bf000e02140528229253e2e7a003c665038a3c9c0af8ef10356166c9a78587000e113c0c04159821e0b0c159815915920214040824504510566161863d0c7e0014332839d06723eac053c66525ba0564099846480830e741cd40399dee364434f8712803f001489a86b3060200140e08297003e46ac8d982f5056219a401c8d3b008219a48d5922d277a3cec1574041804a07548ca8ab6807319a4158840523fa041c87c803903aa02cc2e085471782388a00fc6b306020cf400f80bd1c1e070200fc1c1052e08a414d829306020304360801f07ca0b2a00fc3011a5a01040e0829305360a5c11480c105c21cb43598301000a0ca40c881891d3e4d9c26e91e71b3617fc050837d0c0e054c22b844f021e03fc0ce8db7074629c47d2801e80830704149829b052e08a406082e10d660c040028d2d03220624020936709ba479c6cd80a106fa181c1f44041860200143598297052608a414d80c1014e3d1431982c300a2199432483bb0d823bac0c88dc101fe10240ef82fd1ca6058c020819917722d6463d888b18b50666886819883bf257c17e8e53230229ba034c34900d107063598301068101de0e0807703f63a0a0e0d01d1cfa0ec480b41b19bb2073c31e931a833b097c907419993064b520cac34f22110606144880502a5058e6428b55191a46bc5da415f8822103c01741598cca0cbc2374153a14642341d88ea0828f10cc24f40079ca229ba002c00706020cdc1808007000a051c46d86fd2691051e0028b4902160c0400391b305960b1437e82b5067238cc0a3413fa3560c9a09bd37b0af60cfa003c005026e1abc0034137826e00145a486b5000d04de094800481cb03941be93691006045c3848fe3086d04a618093c2823f139c532410186e236b2072c4db06f9001e0858006800b0b8400240dd8482413a062cd5912a102de77e8100810710bc485407189f601c203bce6d07623f3a038c7ad20ad019e1f480a080bb017473f8e6103f63e7a02ecfbd08823e52020caaf15e62bb48d78abc8063153c0db401f94ee3e047ad8ee3148e3a4a003c301071a0cf2002c30120a60c0400f86b3000a46b423340058602007c35983410602001400f91ab05960b0c15a86390c0e366c0af814b0602001416582c3056a46ac31c801f0c0e366c0af810f05360a5c049815305661c84149860321c62b2407b80310d660ca424d813f0a2a14142688067064e0da40bc92151d4e130c1e6834f1c9e001c02e81291eee3a2c722804102b101761748a79150a1b4455340079c9e3a9c7b18fc71d6a3ec402e825901050016180801f0d660d04180801f0d6600148aa82c5056a065419e4005803e1acc002830101ca0cf2002c11f003e0a5c07b82931ae215fc30183010d660014099833d066a0b9c0388701000e3a941f9852105d20892038c01f052e00140998301066a1acc19e82e70d82047c028809501fe0a4c6b8857f232e180c0188329018a141480c852109a2084c28183df00e201dc748407181ba01c41ab80b71cdd03767a6817b1ecd031614b82bf01ee15fc301860710360eb43778d9b007218ec2c585971e5e137201cc05121f219047a5853303a9001600f8297023e014404a857f232e181c01883010652052c002849b0e0214140038d9b0a2a3a447bb80391e423d52038c1631ecd001600f8297023e014404a82931ae215fc8cb86030c0e00c418083290296126c03880dd000a031434584d11b3503162828ea7242a0f7c09b4005860200146cd84d1242a0f7c03bc077018a032c7574077a06e415403b903e81bb1414194857d1b361454268921507be39b40c08ea702c63d947a48f1d1ed23dac7568f6101ba111c06288bc80e3007c01883010296) (q (ReplayFast.packedGroup 6 0x154c1a992b28a0f141c633851b15ce298413e8b4b04c2171c2dc86571bf5146e0e793250b1e0c1c63445078b1a4c945a582610cae31942e38ae717561f149c142758cae4174169426184c200145fd8a6118ca09d42838f5f0b1e319c63085cb1b4a082a283ca6118d2141c573864b26ca3f5c633858d18c109d6632827518d222a43f687b30a36318428fce870a3b06f49cb451b8cce00145fd8a610a624c94183858315ce06f40eb91f284eb0be47af8c670b964182130c005169631940088c690cbe146c091800517f6298463382830b9609d48128d3504c1146e632800517f629842c7859118c2319c77282830a2f172c287d16d2551141e002801111521fb43d99397037a073c6308e8718c913d66348a6118c222a43f986cf09ea172c63244f58b6a17dc14184eb800a2fea274c63f2289139672f8fac89c32c3c13d8a9289bb16c478844cb89ce4faa205c9b513f24fac4e443e18b820f842ac8d530c210f8637e861084b301f412c8b8480e7032c7bd406180c201fc1f0807284eb172c84141df89b6377c98282750816077a260c6010bf912d69da8edc8967488c30543d18c8e181211bc6450b7e1ecc39c873f23de0f4411b44b186261cba086c10d1ab5127e3308686890344fc6ae42a5817602a41524137826e289c529827f150d04de09b8a3f184908c613d823088fb1b140fa861085bf136c21d41b59bb2073c31e9388826f0a0c52b412b853a021443a88f7112e0b7c09b895a8233455433482b1080a47f408c81b5025511ee8aa8051039604ac6e9446f8b1e1a0a235ca7d154628c46068aa688cf073c6984457a2aa10246984257834e095c91344438b8a092a095c63b0c6a14cc33488ff025600ba220c5c50a6a07242ac414ba1f2052a21ac4d7092a355c77683790869042607580f30a0500de2e090f5006e04240f84423a3fe108a21ec52d0f3d10ce273843288734f1c98985528867143c6c38d7e885f1744891442b9f362052213c66707f908ee0d5823a884b4a7c1244423a6660532210c6450e15040e08181c71aa9102633186ab1ebe1a1409982b1081239321e4c6130791107e2668d0a84ef191426782768837481442244158b6a068a208c4cd099e2bda1d5c3750755052e8a3814a881f1a2c2a0423b847645e43084409a2de0bba201c1d924ae0baa1c2c4db021a0e12200c0bb017a17ba1fec0bf04de2a7a1fdc4cf181d0fe68798d8e87d344fc3a643e5a1f200ba157c6b5055d011e2de804687bf14ec18385bb037a22a43f687b30a860dbc72843db9bf250043d840fb81f60b521e2d0bf0e8e110a116c5ab0d1e1fac3fb90bf0eca1a94116832c8097012c125434989da0d221d8d4050ce50eb608982d087570dbc62a439d8a4e1e120c9c0f703250e6e00c887c872f073c780438d839e232a1c5c6471e610e0e18993ba86ef14c477043578e0a3eba1a8c6551f390d26200879e848309048ec434386ea150a1a0c10d08050c961e78414825704ac2bc40578122015a025c04b06490cfe2df85b115bd0cf6202848b08710ae605f915e832f065c15c8e5c867716b495a433782be00bc31f839d08dd0cd62668de4865f2f540078bbe864f3e847df81f71ffd0c960a58cc701560872130c26105490c6e31e85330a6a244a183d39705e90c0e358937084c7026490d826285eb001400842e79f663e5c0fc8e7685bf09ec7ef429b85361f6a004c27b00110b5e6cb8d5485a3122c6e742b9832e39a40fb8e7a8537468462591a105350ad667b83bf1a2d08c618b823125e2326a07fc0ff021e00ba04bd1930e7e191c30c8cbf0302168a026c09722e60132157d2bb02160c046eb82b506820cf4699857a809b013444f42a7844606f477a42a18b62463a14dc27d15c50a5e0e785990ab50a560fb82d2852713245024047837e011a147c3fd08e63cf20f9c1f30d7a4c9a13bc3750b9902de94382c3038e02da133c5b70b7e28ba131c72d0c21077e0bb81df02e1083610689c8848f19143e841ef83de345a122c049079d083618989b481bf037c3268ffa81bf190c8c0866d1ff2133c43780de820f041c08c802f06aa0832120c61f008d077e02781de847b133c5df422d84e2480a114c5bb0d25089e90d8e9a844b32342ec8c88814b02944c4422386261cfc349875f0eb23b220e0cc4906262fd20cec1c10339084687b860a841b04646c9420586f62afa0fdc31f204d07be5f78209163904fe1be813f204d077e0bb80970152458a0e0c315062e2e9a0dcc0bf06490676567831315c5066665f85d91975060665f8295178d05be319886a82c71a2c91d41598b6e16ec68c4153a14642341d5909682974d74123413f86de0db465b4137a6da225a094c497086e1a7434240a5862e2722023c6451d3100161808004800f17042ac4005800e001402391ab00cf002c8ac4047800e019c023842a80cf10f4003c06704ca001a033c0070602019c2f080a5039e4d22052c005226a001c180800505c2042c09481430b3611640524083822a071c0e68b2680cf08a4003830100ce06e400d802b027e0ce41a0869d021604dc7bf8082827f08a4003830100ce06e400d810b2692050c153816e80cf019c0038301000a042c9a4814306720d049bd8127009a020e19380ab012d01a632b933c80cf001c95d806900ce29c4114800706021acc15f8efd009a) (ReplayFast.packedGroup 6 0x29d418b801311da3d7c6548cab0a4e011a1fcccb1084229d21afc5cb0caa490a156cc0f00262efc189835f195e4134156435f94ea0d7c658939716be46bc5df43d186262efa1afd3d1181e2d7c2e18645002616ec1118bbe864b0c5c13d9242864303fc16240db81b6128a081c59102050c6e1c386fd27a90b5e18d93d6855b19142da873a847b0a7c0bac3051ffd040e355918a80333fb436b4013800a006482181030642004c13d88a90fee1d94926823c8207004c0028019208609ec3488175037a4f447ae832d0ebe1d4408141758026001400c904304f60ab411e8857050e1d8c9264103800a006400982ad122a08f206ec65b0ba2490a009c00501ba004c00883208027004c20840dd84ca3baa009cc9d0ab6004a05cc6632659006626683fa8027410c6c580131f22171400c8f5d01720d3440c8d8e817300647ae80131f22072434584c31dd63ee425e90431b1602e406e810300360d5419286750cee438481940dd8cae3bac34883d1033502e60098f9103921a2c2618eeb1f7202e406e810382060dfa06ec63d069e073c06e401980263e442618eeb097a0ac400c40dd8b8a155433e867b049a0372081c09103a2110a00cc663039200640ae817502060b5a0e4d289088105d60e481d105ad00663318019039205d41af8d548033198c2e2868b003234ec97d40198032040e04884428027362c00984c3097a3bac9e88103037a0fe211ec4cd0479040e33193d125660ac4028810287a3137c99484cd0d1a1a441e88c0e80273d746c590430cae1a342b7880f10261ecc36784cd055a172c7e585f70506004a2b7cd8b108a0ab22b6c6571add156e2088eeb09864d84225c639128910ee77b830688433c4c3dc441f88ea112a1e3c1cf26350b7e70f83c723ae1b0a14bc4db022e10ea123cbf1000a31145518247037a286c14b8b1f037e344c2a28cbb003a191c68e84cf1c850a5e12381bd154600146228313052e344c32285bb05be1d7c407924d0ce209c468e92370b8615b40d98d0b083e48d41118cdf22b22e3216fc2971a2616ec3228aa3000a3114189873f083e15b468e82830ce21d8c36793e50bed0a5e50d8397003a1662123ca1b1546001462283130ade091c2b68d1d05060b7c2ad8297264232ea16fc005188a0c4c551856f048e15b468e86710ebe1ecc6898e871a35091e2b78aa3000a31141898d0b048e3474338875f05be108468942df8b320e5a123c01d1a2616ec689856f000a311418989551a3614a42ba8cbb022e0b7c1b1841f048d15d66898005188a0c4c77a456f954600146228b1f0f7209ec3af873910ae346a2b6c5c30ada00148b0856f143515c60e78c508adf00742cb8e27014515b674d85618d62170c0028561017a3a5c305856d0146286a2b6c6b10c6a059c1f085968ac31ac42e18a1b09b21bd44aa815103221ac48cd8a1a8ab7191c14b8cba8aaf195c1b044af895e37c22a5c0050562150618f8511a0ea144474641b78ab206dc299819e8a7f15bc136913a8a3b329c1b68c708a230ebc83444f390da020428844a3894613ca27ac01b09da059c002831e89db43948bb8e1e8083009c020815e89d3001459b449f8922127a094c11309d204a2275c6ad21750f162dc92b883f713ac0fd8c8f13b213b418b8af107b60f12276c1fb191e22a427687f70eca29b40fd8c8f07b6334c57844ed83f6323c4ec83c584ca3942193c4ed04c107ee28e8c79064e32040fd8261246a203c21084f5176d07ee1e2913513b244fc1938c81268a0df418281fa8a3b12643568327060a1a24342851b8cbe165227ac31309d50d5e249835689d700146034327864e0f1613289d8864f0c145ab8bb70556001418f84eb04c20c9c3ae90bf078a48d4817849918f10c9e5368005180e0c7c5db8305249a1ee4138832689d729b4002831f16ae0c14330849124d213d4643446f8cbe11ba193caf1039e17141f681f3064d018e32b806305a50fd6298858f0cbe0fd436c80bf04da0e846b043db839e0c1a0e1c4eb0b8e070c3758c88838713ac2e381c30dd6320a0e1c4eb00de171c13086550a4e14741ed871d038643442768e3f0b5e31bc03a8c7687b70f6c64644eb8b2e13ac17b906089d7098432a82250cde1fb43d984eb18fa147c64244eb84c21954112866f0fda1ecc06285d914d631fc36b8aef247a216463b84ed00ea31ba130c26118c613ac2ec8c6489d729841308c63000a2fec28d831f0e86319c27586eb08ae31a21edc5d90b5e0f6a28dc51b04c20d4c27590330b2e14ae22b85948a3713ac530826118c62d2c27ac1dd03e63efa1a9c4eb000a29841308c6306a6119c0f98b4b03ba0c7c7df4353800a2fec530826118c62b9c18b827b06a62d2c6938baa86a700145fd8a6104c2318c3a18c9b18ce1d84476886f06a513ae17b826114c2318c5a5830518d246bc5d543539e8631a2130c4eb04c20d4c5a5426197560c4c28d8c6704c2171c6f088170eca19c4530435394c213d41a9851b18ce31842da82610b8e0a0c2fb87d50fa61ecc85f86a50c3e369429f44f586a6146c27a8c668a3709842e385070dd631a2283c65f0b22048a1a9c2610b8e23f42838667000a29845fd851b15ce09ec1a98c69060e06f483b924f18ce075c2c68daf23290d4e15886670a623d7c2c782f9053e34c46f5846f0396074c716869b1aaa))))) (q (q (q (ReplayFast.packedGroup 6 0xe00180a7002e003c18380450b1a00140e7897500ba1a3406f405d801e001418381cf014e25d432580ae8007000c02e40af8e2e003a053c0170137164c00e400f808a005c2c685930006091c00e8a1d13b627ac502803106da13743e4878d001d01de2ec887b23ba3782007c00f00bb11c4290404580061bfa01bc305208900c650e83bf1409005e2e086b1006e126424780310c5a005c00282f71b76004430a82710815005e48480370062005c24a85c10c5a18cc6e48e2d0d62156c90d80051a4a185200bc037092a126424785c1006218bc2a9800500224c24218836308e200742b880a524d6005a018c031234600dc24a85c100ba154c88c8031008a0dfc01385552512387c78c40318b82017401b84950aaa3724247803100ee387c32082bf028617042a991190d6215c415886150d8204b203bc5c100ba154c01b8495008a0dfc3c085551b92123c24c80310ae2007404d82df0c8243a4076405d806e18d400284950b8214c435885710c2a1a843d38870808b0a2c2aa4041886a28748388a04806f000c2904031800617043588031006e155494a86350c7a18bc02487a51a7500de01885c10d621bf430a40318b8216340188d630dfa089a018c0030a4204f40a082ca802f249c4f540038d62010402281911c3e000c28a8fb8800700dc022858d080217043588611006e017402280410b1a10040018e1b0062005c26f86b101e6158429180770941011600180370b1a386c02e80410062005c26f85c10d620fdc02280f30ac21284053807789ae10c403b83912131029e00183f70082068428180bf0d620c8c70f8fb880ef091c646843d18e100de00180310b821ac401b80410b821ac405e93251c4501762c98041000600c42e086b1006e02f40c88e1f00ba1004792405d8b2617043589297232a1c0c32f846f07f207446d7849305b234ea020c0050006170435881090082163402284010c2101161fb86108083000c00281090b821ac430a4037882e3be2001c005008200c401b86b1002e108427c84f70b82084c0018e23003a098c3d380f3008a1be402e82930d62029c5d082170f4e1084935801d014a091c2bd84df08d60b9c0c086530ba50176109854f0a8e15bc71c84b520cd011635880d51ac60f8402290e48083170410980310006089c0208d631aa243942ac8045891e011431e8239026a0b1a020c6b10b8218441098031006e000c27b85ef04da056c05384211c4600740208307014a0a4c235848d00ba1454260405d8b8201740db87e9032e139406183af10cd010627b8213006200dc00186b10b8218442108e23003a13e42a783890a8e153c2f7826d02b624842b7801112ea0a4c4ed846b0bce067c22890c320ea0aec03b40038cca465429892970b1a13e42e086b11df2185406983950082469c6c8800280830154298837f1b924a243668040806f13dc27c85c10d62054401b86a3044d00de21084f709f2054400e85c10d6203045cf82690c2100c68df821300621084002801d0b821ac414e80370162184201bc081004e00548ca839510aa0dfc6ce8010806302cc0578502802f005c2e385c10d6218440028e70802f171c2e086b10a5a15d430580170062043c2c685c108fa097c08c8036821f14b401884f709f205442e380f31e4a007439680170d621704305858d048e084c08784fd0799043e7e0855f207d00c62e386b10b82182c2c68e1b002e14b407985751e4a091c26f822509420e448f384d70a2a066423a9040802f171c29680f30aea001479286b10b82182c2c6824709be36ec1128293021e386c32984a1002e14548f34017848e08941c885230062135c0cc841f08ea449c3ca851d0be6005a087c6b1014e1ac42e0860b021e03546b1813b236e0f82087c4f905ee38e4247858d021e117c09880310a960b22087c48f0472051408782bd05823bbc86185108af7097c01b40318dfa00c22bac5c10d62387c0c880051d2d03ce109830701e634cc37e82de81e70c1c0e78307000a03cc00880eb0ab6151c2b7cdd30a05156e35885c10c1514b635885c70b821842250c4a119c514361048230867f0cfc42844bd8c5e0472250c52d0ca612842d885d90d75128e2998558816302c405985ee891b0c1c4ed44359d1e0ebc836440ba3ee102a215c54b13b510862c9848c845b1ac4194864b002219bc3f6822d07b60c1c2f9858d0de6394c0e581d30b6216fc21a84bf15f23a8c58244118c8a43f43a08feb037a1e0c8f643fb885648d21fcc5310aa6357c87d43958b1a4a5c298831b05bd04ae9b5812a850b0e542af91410edd011e355918480430a1401082f9000a303c22b8caf008e2bdc010828505f2119c6548a7500260fe21e8c5b51e5a1d7c33841f383e63f02010c00500410ab61a683ed21f601544024021804232bc142850719560fec654804715ee0f4415643fb808e2bdc0e78021195e0a149eb862f0b26048a010cb5f050a011c57b83fb195217140e783ed00410fee0098c0f14ea0fe614185b50c8a4cec5df40598b5a1f62010ccab004201621e8c28516be1af401083051f810a166588005181e011c57b83f907a2004c14243f987b632a2023c047000a303a023d2eb008e2d7c5df86d5041232b2023cbbf062e004c0238caf0b720fe44288cb087f3011c657827f0652087c00982f9053e37a4286404787f2) (ReplayFast.packedGroup 6 0x3d1c82c81311e2d06de23c82f0815f11e405741a1a3ca0a5a0cfce010a3613aa0ccc6450fc9065e2679322832716ec3d984cf06ea064c9c641918506043a00cc019193506262d9850c82eb0a0c19d409b81360e5a057c65509ce02ba06fc96f02ea2aa406f817d822e0c14162863f1fe5037e002817d02ea2aa418281fb01be2a5c53d847f063e0fec8178491150d0616161818188f614c46e9417d84ca25ba0bac175000a296a0bac0df152e05d424280d882eb19ac06f83290d6e2a5c6d184e3152625bc0b185ab0706292a0b7c265100d056e2648fc48133195c192404d809a0262086c3170219052613283e88253131c69b4123804a0e6a078c18901e10476332833681c3099407041158c6e3e0a087c5b70bf504362dc8d7a81db16b418c409580aa025206fc96f09b2037c74e8aa9021a03b4543848f278503b626c8e9d155203640768a7b04ca28ec7ac87ed0be63a8a086c16501b2099451d80ed14f63d643f685f309061364267836d085203dc0bb40ed81be43bc0b2810c81bf099426c8005060a2aa46ee810b02e2053c51d8a5b0ea22d0c52540d981da0c1407680d9037a00dc08781fb00da0014527811521e629a432f8a330b6a048c4b3810b01be13ac5528a4114ca004c189831d1c920984248902e822b09944b3410f800a259c0768a41021e478c6a480f2821f00145278313006e01b406c81bd14be3bd453540f38d564fec182834681b3043c0fd896701da0014527812301b229ac08a92070b86289418b915d01e5045601b806d0b7629ac076810f03f6177c88680f2821f03b49e880d9006e01b42da8a330cae0014527812314d6172c8dd8313148103664b380ed099e133452f8a6509261c2201bc0ed060a259c076803727a228cc43082d703f6047c0028a4f0246045427a8a4101b2289437085c5002616dc11140d9806e03b44b38a4127a2218416b80d914d207ec0028a4f0eb629aa01bc0ed12ce00145278123039e289418b810f025204742a6859303f600dc14f8deb1afa0cd4532412992ce043c0028a4f039e289418b80ed023e297c09184cf0b7e1a4c3b28129006e4dd2094c6ab02de1a0a091c96701da1914323806d14be047e1828576823b03b40e78593144a16e40fd410f860a03b2079c50714d103b64b38a6b0b6229bc00280ed037a22a43f687b31d0e01b41ed801d006e4ad40fd40ed860e29ba06cc58f0cbe03641f6869b0239036606c80ed0b824b4415640ed9466195c0fd80ed000a073c52780370f3a2892076c5cb14d503661a98a330cbe163c00281cf02460c145278037144a11bc18b92470d5a047a036cbb100da3ac4050406d80da141c06c8b5114ce31f499586d3102e440c2ec8c7e81b301b4061c2f908ad01b60618bb11a4601b206ac28306bd030e0028c0081630c7c0ba406d83f60c4c63f85cb0f764b62035c5b122f9016664d831704661d7a01bc1fb1342293a004c03717ce01645f280f3002600240028307039e2b140be913080b3291401b8be701e60ea45d7805917c2193433687eb0f261fcc3b8876b0e561fb42f9810f0026008445f88c101622f2424d93730722107c88d834b06ca0dcc06c818500da0edc597811b01ee01ac0a4406d872207742b3820103fe159412a83eb00da14bc8e040b1806e0164058803717ce016425f830680b303cc01b8be70752004c0108009118646541b18673217a1fb45e485f3065e00143458f3b01d900de00480590b2600dc5f088ed018500de2ae800900b2164c35585c1175e079c5e48211072200da02cc0d517c204a40ad8005173a05f402c8be282b700145228be5158a09f414f8305201503565f28a4502522b1413e80090b1e001406a829f05fe402a096c58f264904a608783051f46073c004410f935606f41838be702130c149a4405981e6008432380130012164c5228be50506172402c40f381e6011400280ec81a70a0c2fd404582260c1401d400981e600140768a45000a2f7c5d780f3021e034c01080090a0e2f240228be081a70424069410f948a00140878507021103ce13289aa80132914002800917be03cc5f38491060a127c02381090b2903ce59780210ca20ea43834009800a2e7452280f317ce0f6c1d48ac502fa0022079cb9d148a03cc2488be1109a1d0c5f241198e8e1ec2087c10f01a62912087c10f17be2f845978a45175e3b1c3d883050e8a4ec49fc8bc8821f1aac5f08b2f0b2617043408baf08722f241c88a450c1a3f4a084cbe317ca172c0798bdf17ca2e741418be30a5216bc10585f7037a1f543d9853d06c626ac44f91cd004103ce2c780c3264a2b1414f8b9d04f60c7c80a40ed80222f9a06fc3050251034e5f28b2f0ada2f82061c6ab0b82465487d834f01a61a0406140d58cbe001406a812317c90356597831f01aa125c0108baf01be2f7c1b8837d20c9037e06a8497004212445e48baf00260c14237869b069a0d8c88d8789217e4aa45f140d5860a43aa069c3f51255030e2e082ac8183198435584911af102c65f388a90fe61dc45f08b2f10f62f8a057c4330d1a10ba053c5b50ba20e7495185f480bb0a0c99d4045899e2a842d38ec6802f158c6f782f2801f4a8c96b40038b820c0c022800f060e029c001906b00ba00140e78017263e0cfc11692d4802f005c2c6800f060e00140e58ab70021017600281cf216d)) (q (ReplayFast.packedGroup 6 0x454c1eb88271a4e20aa05fc645045102d604e800d000201fc03e8847109602d43aa87791ada16a442183d70b264c9204ec07f00fa02742d287cd0eb202d6000800500f601f44158de7105d02760008846801b214c000c00d0e6e4874002800111ea01ec03e8de711a90036000809d112a003400288f500f201f4086895d0006252445b8872813b000446a8005000223d4006809d243a0c4c05a892d0082247432384cf0e76502c2dd814b12b902d6000809d0ea61e3405a891d1d46244205ac001001a02743ab8787016a1c6449b40b5801a0004002807b00fe359448e8041095a24b204ec00511ea00f603d807d1bcd0036000800d04ca22b2006c005000223d44a1807d10e6003444a827b0daa2352006c001000a23d4006893709aa195c439807b00f201f446a83130daa491414184e712ba24b404d87ab12920e2c48e4001800a1bc4000400d80f601fc254874f1be1000600082f9000200f403d807f00f23b3c05a8f52800300f4006807b00fe01e403e8d49063e02fc000800910f20c5c7ab8ff11db638640b5809d11a209fc807825d0545027603f807d0d56479c4628ef3119a14a42668dca8003003401e80bf063e352403d807f00f201f46f387591eae3fc476d8e19102e05ac0b48f051ef2000483986a7031619247fa400180f601f46f38759102e1d5c3c3807f09be000445384a9246a229473288a28003137c03d807d1bce1d6440b87570f0e1d5414387530e9601fc32b8001111a12a491a88891cca221a000c2ab06260274000807900fa043407880130a12106407d40f18d2645342d5890712ad02fe03d807f10fe22bc474889b062a28843ab87590f0e205c254914b246a239c26f8e6511c902d60b492b2807b02d405f8169007a4acc182831f00fa3f9a05fc03d00f201f47608195063d00f605a800d00f245a410a82db1c56058425b8ff50cc2197c01e83d7017e3b7c75b855f1db102fe006816902a102d600680b50432086c05f86e2816b01ec03e8f4e801b03c400680b506ba01e403f807d1d863b6c4348e9481e3003405a807900fe02fc1ae8e171db502d60d6800d1d4e01e403e8d4b016a04d418f80f10cc60f2209ac00d026906b605a81ad1b3e0584006807b00f23aa20d6c0b51b29065603c807d05fe3afa09ac07900fa3b0205ac68b09aa4d8405a8195026a004c03d807d0012008449e85b70626379c3238808826b1a2c26a93610269065647981b911d102d62038ff2801b06542e19207016a003435593fb0026078c0d68789044e239c45d89170626191c39d85b11269089e355807b00fe12a42718787102a089c471914b07fe38bc44d422780f601fc25487a30eb201f46f388b5218e22ca0f1c07b00fe01f4474892f001200843748de6837301ec03e88af0dba1df490e82651ace226a0d6c07b00fa48740d688e71bce22ea0d6c79900f601fc25440b5816a1aac0cac13500f601fc03e88e9127624f42d287cd0eb2379c0044135899a01ec03f807900fa04d4479895711a216c46f383d90ef61d5a09ac07b00fe01e403e8d990efa487409a88cd1bce23c205ac16902d602d44068fb482c3365471a9162816b003405a927903b2387a0a8c1ad04360acc164414da6c61a0a0a5c003129104d603f807900fa36646d985a481b704cc8aa40bd9d2e08ec175404f86260022024c4cd00110106243852109ae00c4768848707124f6c6a4800306f2171441d91a7227e101426f80410c1e1174298814b01ce00fc017404180220a4c6ff80490082083470e873f2416203c32b86a904662e42024c01103c60c7c28889da808306e469a8aad1c6e38e470640318226122c8d3913f1da210146e78031009211b406d80408093373c936913f080a3b448d380310092200c02780db026a02f4122814c826b028409a854081b706e41a7838100aa0c1c6a08a0e809f373c2028ed1009e00c4024880326d2036c09a8161069e0e0412f81511c72063e2cd907882c336e418f80a10b2e10d483e40db9b9e377c90b84050062012405ecdcf24da44fc6ef81611da210fc1138f51205e3dd4818902b1dfe142c1f180da809302f4093804188da065423440319bbe373c8d3910b0062063c4484031a34e377c8858405086e373c1f7869f1006013c89f8ed109fe06e41f9803127c60044050824b0b2e358c02040319bbe469c27f83f31da206e489f8dcf080a10dc1f7869908c200c41c080490a220282018c355002200c409a842a806300c4824404f822644fc0f180811da210148d3848b15ea0b4412d926d1006013c885802f069e36e405085970511097e24584050036218c19e869f1155096e24082d08467172c8a58b92845b2e2c683855719ed089e8bb8369063e383c6ae8e370849085e361916b21c9084e2a78ee68087010c2764193832611dc112847104264fa44bb4213832611dc10b801104ca278c00882f7045a064c23b801104ca279a0c9c00500220ac41138213192e22a40c987ec8427089c0028213002108b629485af277e20ca113c005002209944f88217844e085c2418260842f089c10b89dc844f089c3fc84772639089e1128003042e089c23b89e8844f000c4fb4217842e08961b5811305c23b54008421788e205ba109c8a90fda1ecc28f4211864e31c2105c0d903f609f495f420184b60a120f3c1cf0585074618987ca8263) (q (ReplayFast.packedGroup 6 0x3f9c7a890352052409c0bd80cb04b100560028085002a008c013808726d600cc088890a807b00bc01280670562001401e84671a62165c0e381cd001615ac36185e526d607aa01ed155005e006c158803d03d634c402881ab22de085c03d403d81b200149b588df11060a7413d8ffe805f456413282b100ce009401f80551ee2199c175818d005e006c06c80050fe20ae44348323007a09bc3618901022a38b405c403fa2aa006c0128265091a006c002802f1d9603dc130802500ce044c24d80951036004c81c865508463b4c1e99181121a27aa017c02500ce006c06c82b1000a0b142338d3100a2165c2cd81c70cce3dc417580e326d6085c0c6802f081e071469e92ef0b1604bc09982650c060fdc06b8521044a276a012c2b10cc6009469882c500a200fc1758217000a4dac0e382ef01c600bc69e818d08ce019c204859502d61f8472b403f804a34c400586c300ce14fc0e382b1058a0144233866300360014029869b0d3a4444355867b007e041c2ca856b0bca355405a840300e213ec3d68f0b04a1014e0128d3100161b0c00d846700da0ac4331806701b2001404080bb2276040c2b581fb0c82432c029869f0486464473989b707a23a74762405380360094698800b0d86020415882c5017644ec0028103054a07ec233806d01b22ba435084c302da39cc02940818cc60ac4002808124820bb2040c66301b61a12012c66305620014012829f0d563d7c1618067000a0a7c30380eb056202f2012c01b000a03bc00d80c900da036409881bf000a0204331806705620b347cc802505de3cac8b7826b0a7e15742b98323020a403480181792012111c1cc40258192006c03680d9026206fc7cc8a71273e00140408869007a1b0c15c80250cc6019c15882e5031a34ac7e08d9f04de3f740d3813d02861edc9db4143a01a0b3480182b704021cd41a29000827b14ac0334131800a020443482b900360324012806d0cc6036415882cd15a22af409e81bd14e204c4926875f0ec21ecc3948e8703fe075c177818d1a56367c127826f1fba403435c81a70e6248840f486db0aba0e8c801413d80364f3a098c01b000a03be22b820a8103032433182b1113a0baa012c005004a0054040936b11060a740ea822a8193006c00288ed053e082c064936b1ffd032600d800511da082c14f8deb03020014476829f0036082c15882c300ce198c00d82b103a6072c2a38d551f9213ec3d690088173006c0368e3d000a3b2c0de80b90482276a05cca7100363b14064841d10021fec33381c2815b30246468af303122ee2033c2f720a5014e1e889b6805717644eb401f803603640028bb318061ee4576401b85ee007c00d82fd1a62007c00d82b1000a00f4005805300564554097813d1ee2054c02ac59700061662029c2b110d202e2015c03d1a62002c8ac89cf0562006c162812f027a044c6e0904e803f4e5c00f82f70056046c00d82b100aa392c3618ed501ee044c0998a630cc6199c2cb80ac803f00ac17b82b1035200ac17b811b00360ac400286c300ce014c1aa8663058a4e5c07b8133003e02b68228e89075e04c2029c00500a5019e158866706aa014e17b93971602153c9b5903280670a440f8402b85620bdc01586630cce0b0c00f90528057393417b82b1000a21a401e81430d86044c0298d3a8037006c17b902c8037019c1ad8359003600ac013802d0562001417b82170bca00cc15c83a680cf0bdc033407b82be14c40ea406785f603bc01e80ad07460e840c2807b00ce4e4203dc2b11ba201ec1754185a2d6387a077c2b1000a1b0c82980ef030a44042b48573258217a40c6845b084e0c8a0c2c18b0562165c1d283a3016606120c5c2fb05621aac7af9153074a1164227857881df414c36180ef031616541d283a3016606060c093d08317414c36182fb0562001488085690ae64b047b8818d08b60ff419140efa0a61b0c17d82b1000a16642cd85311c5a15cc0f380ef25820a7c9b5900508760a6a0b5c63d0a6e0c820b4c29f008a073c2e293490596072402540178b5e176400b400f801e11120a6c6ab0b2605320b0d0071a8a08720a8c4e11861052e855937e826b0dd4539410da57a4aac56b40f1a50e3bb2073c30509d50276182819e80ff077403ec30503e501ee22d853880f30a840018dfe80bf191c4bf405b800a00c201ecd63035d003602f805b0405000600087ed01e10006006800100f20f6c01e80e7022606f43a8807d08921ecc04e8329000219ac03d807f006216ec45c8543095a0d8c40f88ba81cf0c1c000407d813a01ec03e810c80f31ce404e800100f201f418381bd007a21e4117885a807b1d4401e809c801b0004073814b060e01ec39c81bd026a1d4404e807d0019052e03d8751013a000403e83db021904d604e807900fa0c5c11a40e78efe039c3a8809d00f601f46f388b4821b379c46240fb8b5a1cfa078c8a90001039e03f80790b76375204ec005013902d633380e7110a00ba04ec09d11e6000403f807d11521fb48c985a511e10276000809d11d60f7c132882e813b20bc22a8000801b379c43c4001800a000441780b5104601e403e882104f600343468058801b0004002882f016a208c00688390c8e208413d831721b616cc423400d813a125c006409d801a000404e884b0d5600144178821016a208c13d83170e06) (ReplayFast.packedGroup 6 0x2ffc01b8053172a0aac03d812d00da301402a80530a5202045fe92070a0207ea040c64709c6020203dcb9515a2222c602406f81b200dc0298305020607ec1418329278a00dc029830502060ca41528e39205900de043801300322d4c0028c03006e01b43228c750cae03642dd806f06262eca037c01900aa014c86d8361050631b44ea920703f501a632280678b7a443a01bc005003231d4033826109ce014c5a98c03246a203c4ea85f3006e047c18290cf002631545768473271e3e4a033c05300ce011400c80530d5e300c01181fb002631543238037050616dc99d8bb280cf01c40294019800a01a400580190f7e0364033887b131d019e06c800b0aba02540294019803201ec0fd8085033201b403380fb180a1d0c01b406780f61574062806f00ce3842042c0691ce501ee0348e7300a6008c0368645001600642ae873f0b5e0262034c00b010a01ec03481fa810b157403d80c500de07ec02a805316aa02146be8b4f0e362d3482a81630cfa42a2042ce151c3d01ee02a8053240e02145a6807b09be138c4a98b4e80f7014c02a9207010a2d3405085d9004601b4293807b0d1e194c1df86ba8143014c2ae809981b2025603f8b5480f7001406c8085166e01ec5aa85d9003201540298023240e01b45a683bf1ce902162ae805300fe0362040c3ff0f4101ee3a181fa8033130c029801900f60364002800b166e2abc18f874303f61aac93b863902ce23ec276407b81b20b342ae807f00a501c618293b880d3206406c4019803207ec0348005001603643a18b36803301a406c8053004601b400c800b09d101a606c805300e201b401181fb0ba20f1404c87d70f2e4b5c03440718dae09cc3d88747265600145ca4069800a3012033c30500a5015606c80550b8a01b402986970d3e4d840fd80050016019c0388283180a01a459b407180aa014c34b869f26c207ec002800b00ce0a0c0fb8b95180a2cdc155827480cf002c02a80530d2e1a7c9b081fb0b8a01b403386450b5601c42e58bb516aa0c4c02e9329099e0c4426f851918ad01c697192d90fa60c4c85f8de11651019e02986970d3e4d840fd80050b56301428b8b3680ab01c406c805500f601b40028d2f00a602045688c05172a030c0df806704122cdc129891f25bd020603d806d000a34bc2d5808115de021457280939b7a0dd43b48fca810b014c34b80f312f1020634b805301b209ec042808113ae133c0798c56810b036403d806d037e1a5c02980051a5e021477a89a301e62ea2042c1bf03110156038869701b201ec002806d0c8a34bc2d580850e5e02043b4808700aa024c13d91cd15dd024e5688c05037e0e3a043c04500a502160298ec501e6004a040c07b00da19140028d2f0b56436c3498ad1180a04845ca4071800a01c203dc0050d3e1a5c029926500e30a7c105800b000a02c40294067800a3014294853b0d3e1a6c029836302aa122424982610e062324187834917f90156572827b0065014e00582f5000a302402983131771014e02981fb000a30240058b5901b20a0c7d48c8c80a7014c5798005001603646048b5919361d7c3a88bb927063232029c05313b500f6003803c80a7002c04d80a0807b31340e781b10aaa14cc07f4023800a030c01e80230b2603ac71c8305206500f62c986ab070d008e3558007097a0f1c003c1cf0016164c00e82cf1742001c01182991aba110a011c5c5000e00142c9824d0b1a0c1c00e803d1b12357469a897100a63e3c0118fb680a7091c0ee899e807b06cc0fa86c524961842003c0070a6611048df80ff0369009e01e803f19aa171449481cf07b6091c029838d004e081418280b680a700fc66a803d07b6091c54181cf0b8a00140e48a81060a48cc0a68169049a240201fc5bb001600f401f8cdd0b8619140028c2116de195c008824700a633344f99207198a0d841898bcc80a7001452c803d014627ca01fca83000a3084141803f249a2f32028c8130d9e4b8a01fca83000a30842da87630d9e4b8c2e58cda807b2c0c0028c211506326c3af8b03000a308413d803d19aa06fc18b8236807b00f40018cdd007e12640b789f2807f00fc123403d960600f4123864b1b7e2a0c0028c210f722f3201fca83000a30840ba8cda807b2c0c4f9800518420c5c541827b04ca2dbc01e85c1248e481c674403d960600145418cdd053e0c140028c2104f637a42dc8ccd062e0cd2019c00b005700ac60b8b390cae03b460a402b80564ff401986eb183100ce0158c1314a2030c03f8b38805f002c17a402b8a0e002c0088c18804f0de425140259946172c652402383fa399a000c0010ff9007e000925a802b0c4c06a400b85ee0ac4161800b00a24552005c02f0356019c29f801b004a002c2cc859722f207c40d9801d039e02ac4ed809311521fdc3b28979003e00ac76b400b8036019c01781ab002a002c361803d0562199c2b586411aaa3bb40748005004600bc0f681050cce0ac400586c30c26006c033853f035600542b586411dda35540de803d004a076401382c508ce03dc036803304223c2c646403384c2193c0c986e718ae0ec46374027837a075c06c85dd015a1634105924e8047199c158802f00161b0c00d8067035600542b586411dda355433382b105da019c017800b0d86084c0f685730aba14fc01e801b0d86061c0b08e811eea)))) (q (q (ReplayFast.packedGroup 6 0x2e2a013c283258619c200fc01f089a00fc00d80c3184600ac2e186ab003e1a3c0b1800d077e0c7c034910d183a13ec01392670b2241fa01fc03f183e309461185290b96437c00c403f803e1134015801b039e0422015c513003f006c00f8c250056007c612801b007e141c013403f94a607742ae82cd00fa006a015c0c31675007e2f8801f003600ac04e8c1c8057133400f8c1f0b6a191439786cf2516308a00fc01b008a006c0118c251846172c2d680330c8e133c6de86cf003e009c09681370bf1007e07d880f0b96440a00dc02f184d0046092846307c9003e31f80f0801b001400680110056003c3788c28801f00640088005001a007c019847f0036008c618803f167a010c2488a552146163c616800f185d010e00c8005001a004400d80231862306c02180af1859010e00d80110b1e0c14829401b800a0034615801b1862003400280110d56007c0198071000a003460d8011007e006401581011852141c24c8953185a0c7c70d87ce803700140068c2b0086006c008804506f9006e002800d1836004400d8c2d0cbe00640159209006604040738c2880870144002800d1856004400c804300660dc42488305000a006400680110df640e423f8c2880a30df4021c0110e3e00aa00dc011000a0064006802b014e006c42e8c1b06c6497c019401b80320dc442e400d801a006c021801100a2141c67a4051801a00fc00d8b770cae03b46794043807e0034008830503e6010c00d818316ed006e008830500560ca401f831f00360422021c329007e0044015831f060a04240068a8d0037008c0b481cf00ca3ffa006c02b04ca0034596802b04ca003400d8a35156206fc0c48b78804b05cc186824880370064189800d0022006c0128b75008a2d74009847f01010096006801b146a0c4c194802b00d216ec5bc8b7b0b962492006c329059a004418f8043001a019411e401f808a0042006c043002200ac2dd800d099a133c028817d14e6009400f4051802200ac0ab835719d90036008804500ce16ec322806d00ba00341ba8bbc801b019c0068018803f01446f0400d850616ec32b841b0bf647846f187d50fae1f7c2eb85d50f661dfc394876506ce1b941ee800d06620f040bf80c703c2007a036c0670086195c6528375008e0c4c5ed406780ce00ac1b181a10269019e2dd853b14860c4c9ce8fea8087010c0088a43062600ac03386ab00da16ec9b084c30c8a170c69f8a73054e2a42036c3291a9d01a66a480a280870b34021855d03ba01f400840438056004419482cd00ce01a4261804280d301a403380110cae0b34194802b0086136c1d5804706262f5a034c5070021019e008806714522c3403b85071615019e033801100d201b404a80450a0a004a034c0110056433c13984df00da254c2838ce880cf01b4008802b00ce0254034807f16110256008802b151601fe24c80e080db030400840678a0a191427d806d15fe019c53f406d80220b3419484e7060a0c7c8184043a6c20c7c0218166802301b4002803f002101ee1b7801880db00ac03d806d23d64c24037c117092a077a036c07b16222a54036827b00dd01b603d8b1117ba0c540368cf7152a06fc2dd86450dbe33fa03dc02b007e01fc653913f00f6332203fcbdd00fe2a540368cf70b76191401584cf012a340402e83cb1865025601f8b7d00fe2f74015806d19ee16ec32285c30796088c619407f80da33dc03f8ca706ea4c240de8bdd0b76191404a8769096201ba04ac06d19ee16ec2a14085a7924dfa03fc02b227e3324005807b800a2df45ee802b18660c4c1a0806d19ee16ec3228cef23d60c72036c02b00da073c54a809b0a8a340465393090b6e191c5ee805d00dd01b65888bdd19fe01b468085cb062a4e8c54a827d00f64c2404b87d50bf101ee54a8b1117ba33fc10493a30056151400281bd046230ca037c005186501b600e802a807f0994015c019005e00fc0158cf7000a30cc0058b7d00da0a4c32b8a9506de011e32285bb017e436c7f590fd0da6189c14a403f803200ac0368045060a01bc238807b08ea11fc023803f19861bec673404794fe1bec545403f860a002c03f8103008e00fc03e81dd16d101fe00c8371060a067c0098ced0b6a104203dc305008a0014005802b00da29cc64f80330c8a01ec32f810309d63294009883c80df011403789de80f729cc5ae807f194101be1828045003201b403d806f01a2105406f810304ee2a3a037c07b060a0014005806d137a265404286711406040c03781f2810b3f643af40818b76068a03dc02b13f901960868150805701941678065237e1714017802b00f600f4680407b801600ac0328023025a037c67c807f16f500ae032802f00da01ec00c800b000a16dc0408a73194e2d74015812d05060374650408180da0194323836d032e233c13880891b1101ee26789de80cb01ec00280851c0e02040324085800a002c03d8085053e2c3c06f8c3109c233f48878087863e37b2042c005137a0206002810d00f6002c03680810ce21d8c367810e8103099c51a86571bf6172c548407b805e008c502406f83ba27fa036c9a9000a26f202ac0750d62170c6dd83f10dd9014e5fb85cb17e900de09f80198032014c01b86ad060a1264342865f13aa00dc02a8053089635f201bc00b000a01bc4db806f010e00cc0378b370cae) (ReplayFast.packedGroup 6 0x130c27180e500120084323804f0d261d9405c910f0ce202c4055809b01de0052027c5bb0b7e16dc00a80b1013602aa015c4d9001a013c27184d9009e136c006802b013e09940508df1101e11240ad80248057136402784db001a130c1898033268600aa027c04f01c903be00683ff0b76136432284c3017e1d9407b800189c613c427780ef01ca074492682790502000207bd0d70049037e64d80de8133099404c402b89c600ac8a140f3819e010200cc3b50031035e1dc801881ab11fc00c40d3893a13fa068c49d22c5003626a800c819f134c00640cb89a20032064c40d0019031e345800c80cb1c14032402380460072062d1bf022903060e2811c815b188c25340a7899a02e2045c10d011610b40794089800a025203cc075063a020202ac1b7003100c60ae800c804b009401882cf00f100c6002802500f200c406080550196035c01280c5099a006423c835080ab0154002802500f200c406080d50506035c06680c70996029a03cc0ad000a035403c80cb04fe03e418b832d0ec61b3c069805480f3035c0568025003a005407f864500f200340538089098a031629280c680f3007407f80ad014e009400e80150c8a02242668719018d009601280f7004a16ac0628079007a043a03cc0fb004b035c01280ad01a2191c03c80a70113001406a83170e7e1d7c3dc805480f3133c068402581a2133c0688055000a0354053810700f2003426a86470e76436c02e921d04e2032c00e85c3002a0094044838a80f3034403c80cf0192099406b40c9818e191c00280c90cae041c1b040cf821e03ec07b85ab018a00f203cc079019e03fc00180f8819f001406a8079015a0c5c06884c70c8e1cfc3af80550f72029a03cc079014d030e40786a680f30344263864700f2002c0644079843e001406a80c300f200be155865706261cfc39d920b267607443a4921d09e213bc06782d304ae42d200ac02f002900de017803680a700bc0294079805e01e208ac02f025504460178246821f00bc150410d805e0a4a084c02f0419029601780a4820f00bc0e04105805e0562081c02f03390406017829a811700bc04540ff805e1dd207dc02f1bfd03e6017921281ef00bc93540f3805e34a2078c02f109d03be017893e81db00bc47b40eb805e3392074c02f17a5039e0178ba681cb00bc61e40e3805e312a070c02f12e103760178a0e81b700bc50f40d9805e262206bc02f143903560178c4881a300bc65f40cb805e347a064c02f1721031e0178d0e818b00bc4ad40c3805e2562060c02f19c502f60178b46817700bc5b340b9805e2a6205bc02f15f902d60178b24816300bc58c40af805e2b8a056c02f164502ae0178d10814f00bc5fa40a3805e2fda050c02f1669027e0178bc6813b00bc46b4099805e2aea04bc02f1725025601789c8811f00bc4da4083805e2932040c02f151101fe0178a3080fb00bc52e4075805e28f2038c02f13f101b6017899e80d700bc53e4067805e27aa02cc02f198101560178aa680a3066c0064043880e0032020c4b9001900fe2dd834280570db400c4015802a001462140158056285454e803f001a0ca45f78313002a34643388765008242b40338cb7098e05643494041953a2fbc194802b142a005468c8283007e336419593ea805728541948d07008233641328655246a2e2c407875117de0c4c01592de805b00b4091403f942a00fc62184d517de0144020804280a300fc5f78c43002a015402c404399b20144683403f855e00fc683804317dd00fe01f84d508a500fe180803f047e0f2a01fc03f1a32252c0418339005a104c03583c31a2e4a6c1d9406b811e4cbc2798d1703b20ba201fc6b3007d00a60148f6c80872c7402184cd163a1dd4132806b05c20b8a035cb8b0cae141418a80f9045a0c74905814f09aa0ccc66c404184ca2e2c5f7806b227e0b8c009806d001a1354206804109be12ec0a78a210eb20a8434940418082452a036cd07227e32dc54e82ab00d610fc2718df12352491c146880f04f20a042248fa7077a04a2035c31317dd019e85682e280cb039439e4059a49a2a7414187b91a3201d458e40559a32345c3ae90bf0ebe464c42290870caa0eec6a38cd8802b310c54e83130d62345c00a800d007e2c743ba827b193606247c38765037a2e2c02f82b11b0632da00ac4d90d62310c189849d00ca053c02c85c3014601e415a80150ebe0cb413883f100aa05c409d8e08802b132468b8c430626464c39f86170c3200540354059953a2c740f7877504f60164044817280cb127468b8c430626019400a8079056a132425540658cae002c5c5402b988600540068d07142a0c4c26a82a100a2336489f8cb700be1d640154051a46a01064078751005500562648051093a310c18980151a0e027c1b086a70c36203c22482b509490056621801500a212740f7820718860c4c2e1804119b20cac50a8e5527d6028c138824902ca0e4a028c5b11a2d010635881ef0b864dc40068041196e131c17182071a2e310c189800b063e0144138824902ca059c0518a1480a3490c2ce90da802b2a7468b83131a3200542e582830ce23364921875f0c2e03ec2638a15215a32da021cc43153a326c3ae90bf0ebe1d443b28c43062e14142df84cd00be1cfc65b86170c3a1a9c93184df03b6027a01fc5c302c500ae132810b0442)) (q (ReplayFast.packedGroup 6 0x8c38283470a8a2204080829f029205042a886bf05b900260078001002600342648017002a00640d08009004a0d8c1898628801b0034007c02100350036003800d001d0066003800f8212022c00e400d8002010c0098017001e005400881e506c6002c0328b7308e2002400f868d014e006435384df001a421499b4019901e204440b87b30eee1d942a1801903fa493200fc0170626011200ec01500f600e2009c0130d62000426b800700160c7c70f92770042022c08180ff00222dcc00a8645092a06ea009c01d00020334009401d820a001c00b80150c8a008408181010116436a00bc0890002005c06680070002004400f80e5099a1ebc1a84017802a001c2dd80010022007c3228103002e03942668054802f02240378000801f0074010801d00020684003800b063e49b40c79079002e4fec0d083851aa2136c2608609022e4794016800f260a068420c803b1d1a3c1c83d9011266e04e401a807304aa3c6c79b80fd20de3aac37b80608013000408b91e5005a003c9828471002203a4004804906a100860008347002201bc08b91e509b601946ba8177009a02a44e7808d19f600a40f280d110060f3c006401d811e006c0098007002a1914045810900561cec85f872f0ed202fc3ac85f1043e0004008807b00162dcc179920b0d4a3fac314854307ce189c0d285e30611004e0448007021204140458013002a191400080111caa03ac074805d0101004e00a86450116001c08481050e5e1b3c00980830322028a009c0010086001c0848105002a19140458ed11d0a004c02e80da80370364003809501fe022c00a8645221e038200bc00b0c72059c94384ec8027000400880790171003602180f2800f0b84000c0050002001c06d800d000e022c0158647012a038402e808e801b019c003c26500560004003800d0142028c0418283004a014c287400d81ce001e000802b000e038c05e800d0b960092006c65723c1001e000802b000e025c05d80750c8e133c02e4007800e004c000810b1c16053c5a187510ebe133c02c901300d5001e000804f02160c4c01580070c8e0164013806a800f0c4c10791b480030004047801d0002020c04e809f002e0054003800900360994050808501d20324085800d0042049401880f4801b00ac00e80170002027c003801300360024006801506ea099404280e90192028404182a9005e1ec43b9877d0066018c26f804107760f52019c37501aa035c0fc803e805f00ac00e8017002a0004041809f000e006c1ba826501420aa401781110c66002404280e90192195c18f809d217e1d1c35286a705a60b542e384df03ae046c84a846906fa00dc0e6814100ad00be17981192239008606480c71b863c9c08880770049006e0038009002e00541ba800b015a0282003c26500d10006005801d002e001c000810905c600ac00a821f00ce0ffc036808b0556195c04a80f121aa14a40174001803a001c00b82e3002a01a4000803301ca02f41ff84e30556195c3d0852900490006009802b001a0c4c39f875f003602e400080208037042c0b8814f0155001e00e801705c600ac0238013000e00cc18980670e76003490e82650216088405d40178b8600f2003c025003a011c0638007002a0dd402580ed00fa039400d81bd038e07341c78ef500b61ec408490bf0e8e099405e86570556005c8a582d50222137c08d80510181006e00e8047009603940158007002a14a41ba84cf239a3fac14787b10212006c85f8747272e01f407680bd258a195c155801705a61a94159811103ae171c56e80912129012e00e8007002a00ac1898092800f170c0034047818e1ac40659276803b0074033801d009600ac023808b014a191c349875900fe002c05e4047814a191c06c808b0e7e1d7c3dc808e803b0074025801501320b8c00a802b00be195c081804b099e1a4c3ac807f06ea011a03fc0e7015e4e0c012405f80be0074171405f8206012c03f80150132133c02f4099816e027c01981bf0312009203fc1030006004c02fc05f04ca028202fc02b0e7e1d7c04c804b0f7203da025c02b00fa01ac03f831700be1d6407080830096099403a404b922a0092003c007189a073c04d804b036100f6062803c815b0354257405b8066052c00f404580720052008c3ad008a44fc0458011002a0d8c02d8005014a00e631480248023044c3888039008a00440028101053e407a01cc1130072153c1684039808a044c01c40118226011400883ad0a9e00e600280c5028d004608982d109160dec2e08d910226469c6e3869d019e02b42a4831b007219941cf80111736034a008c113234e17046c88dc70d3a033c0568699080a3b4423484651082004201cc1131b8e1a748d385c11b220dec06780ad0a920c6c0a28113234e17046c8837b1b8e1a7406780ad024a00e434e8e22807302cc01c40ad8b824a5c9ea84b30a6a0ddc11c8d8d21fe049c06940ab898a138c18980ad06161884061404f801a00ae2d88024801b003426c84db0056013c07780fb016202ac323861700d602dc353923f0f7103ee01980e50c8e155c07bc265017903be027802b001a136c04f8647015502c6027802b001a136c05880ab0c8e185c02c806b0d4e48fc33840b18056003426d809b05c6013c055c4c32416188407b40218042191c1ff80f6809f00ac26c800d09b6) (q (ReplayFast.packedGroup 2 0x40b2000c305000200241678009000e000c00680dd00020044007800d09ce01c2007c00f001a0004008800b16e61a9c40b87650112326c070400f801a0362003c01301f2001c080800d014a022c39f800f0ebe038c06f80b48027001c14f81010016021a007c00d0116001c0528de4801b0004004800709b6) (ReplayFast.packedGroup 0 0x40058005063e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32870 : (runProg 6 (evenMask 217) (s32870,get4 s32870 0) p32870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [23, 33] [57] 0 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h31 h38 h40 h52 h63 h64 h76 h80 h84 h90 h93 h94 h100 h102 h104 h117 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s32870 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3875,(R Z7689 u28 28),(R u1 Z4 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5032 u14 14) u117 117),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u57 Z2095 57),(R Z5592 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2909,(R Z6528 u52 52),Z2909,Z2909⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4206 u100 100),(R Z7795 u31 31),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1199,(R Z5158 u84 84),Z1199,Z1199⟩,⟨Z2254,(R Z5695 u100 100),Z2254,Z2254⟩,⟨(R Z3118 u122 122),(R (R Z6839 u28 28) u31 31),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4486 u100 100),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5278,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R Z2452 u127 127),Z5835,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3425,(R (R (R Z7132 u28 28) u40 40) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),(R Z4931 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5490 u117 117),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2660,Z6248,Z2660,Z2660⟩,⟨Z3674,(R (R Z7466 u52 52) u80 80),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4051 u14 14) u84 84),(R (R Z7726 u40 40) u104 104),(R u65 Z27 65)⟩,⟨Z1077,(R (R Z5059 u84 84) u93 93),Z1077,Z1077⟩,⟨Z2151,Z5620,Z2151,Z2151⟩,⟨(R u57 Z2940 57),(R Z6588 u31 31),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4323 u100 100),(R (R Z7843 u40 40) u104 104),(R u7 Z316 7)⟩,⟨(R Z1231 u84 84),(R Z5184 u84 84),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2304,Z5763,Z2304,Z2304⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R (R Z6876 u40 40) u52 52) u104 104),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R Z518 u12 12),Z4590,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5307 u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2505 u80 80) u104 104),Z5874,(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3501,(R Z7199 u80 80),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4966 u14 14) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1813 u100 100),(R Z5516 u93 93),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2740 u61 61),(R Z6324 u80 80),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3739,(R (R Z7522 u28 28) u31 31),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4096 u14 14),(R Z7750 u28 28),(R u1 Z45 1)⟩,⟨Z1115,(R (R (R Z5103 u84 84) u93 93) u100 100),Z1115,Z1115⟩,⟨Z2194,Z5640,Z2194,Z2194⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6688 u40 40) u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4395 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u90 Z1328 90),(R Z5226 u93 93),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2347,Z5786,Z2347,Z2347⟩,⟨Z3321,(R Z6973 u31 31),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z592 76),Z4666,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5437,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2585,Z6020,Z2585,Z2585⟩,⟨Z3548,(R (R Z7284 u40 40) u104 104),Z3548,Z3548⟩⟩,⟨⟨Z880,(R Z4985 u14 14),Z880,Z880⟩,⟨Z1897,(R Z5545 u93 93),Z1897,Z1897⟩,⟨(R u126 Z2809 126),(R Z6412 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3787,(R (R (R Z7592 u28 28) u40 40) u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4144 u84 84) u100 100),(R (R Z7768 u28 28) u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R (R Z5129 u84 84) u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2234,(R Z5674 u100 100),Z2234,Z2234⟩,⟨(R u121 Z3047 121),Z6802,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4429,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1378,Z5244,Z1378,Z1378⟩,⟨Z2402,(R Z5811 u117 117),Z2402,Z2402⟩,⟨Z3372,(R (R Z7011 u40 40) u104 104),Z3372,Z3372⟩⟩,⟨⟨Z647,(R (R Z4906 u14 14) u84 84),Z647,Z647⟩,⟨Z1706,Z5467,Z1706,Z1706⟩,⟨(R Z2634 u52 52),(R Z6176 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3616,(R Z7411 u80 80),Z3616,Z3616⟩⟩,⟨⟨Z938,(R Z5014 u14 14),Z938,Z938⟩,⟨(R u7 Z1990 7),(R Z5567 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2842 63),Z6480,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3833,Z7636,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3879,(R Z7694 u28 28),(R u1 Z13 1)⟩,⟨Z1032,(R Z5037 u14 14),Z1032,Z1032⟩,⟨(R u121 Z2117 121),(R Z5596 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2922,(R Z6548 u28 28),Z2922,Z2922⟩⟩,⟨⟨Z247,Z4223,(R (R Z7808 u40 40) u104 104),Z247⟩,⟨Z1205,(R Z5163 u84 84),Z1205,Z1205⟩,⟨Z2271,(R Z5700 u100 100),Z2271,Z2271⟩,⟨(R Z3123 u122 122),(R (R Z6846 u28 28) u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4498 u100 100) u117 117),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1469 u31 31) u61 61),Z5285,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2458,Z5844,Z2458,Z2458⟩,⟨Z3441,(R (R Z7143 u31 31) u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z745 71),(R Z4935 u14 14),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z5496,Z1765,Z1765⟩,⟨Z2664,Z6264,Z2664,Z2664⟩,⟨Z3707,(R (R (R (R Z7481 u40 40) u52 52) u80 80) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4064 u14 14),(R (R Z7734 u28 28) u31 31),(R u65 Z31 65)⟩,⟨Z1084,(R Z5065 u84 84),Z1084,Z1084⟩,⟨Z2162,Z5625,Z2162,Z2162⟩,⟨(R u57 Z2947 57),(R Z6600 u31 31),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4355 u117 117),(R (R (R Z7848 u40 40) u52 52) u104 104),(R u71 Z320 71)⟩,⟨Z1235,(R Z5190 u84 84),Z1235,Z1235⟩,⟨(R Z2319 u61 61),Z5768,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6923 u31 31),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z529 76),Z4604,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1606,(R (R Z5419 u93 93) u100 100),Z1606,Z1606⟩,⟨(R u57 Z2512 57),Z5968,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3510,Z7237,Z3510,Z3510⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4971 u14 14) u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1817,(R (R Z5522 u93 93) u100 100),Z1817,Z1817⟩,⟨(R Z2745 u61 61),Z6352,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3759,(R (R Z7541 u40 40) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4108 u14 14) u117 117),(R (R (R Z7754 u28 28) u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2208,(R Z5648 u117 117),Z2208,Z2208⟩,⟨Z3018,(R (R Z6743 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z337 7),(R Z4403 u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5230 u93 93),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z5794,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3326,(R (R Z6987 u40 40) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z596 76),Z4687,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u1 Z1672 1),(R Z5444 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2596,Z6052,Z2596,Z2596⟩,⟨Z3574,(R Z7294 u80 80),Z3574,Z3574⟩⟩,⟨⟨Z897,(R Z4989 u14 14),Z897,Z897⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5552 u93 93),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z2826,Z6428,Z2826,Z2826⟩,⟨Z3805,(R Z7597 u31 31),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4171 u84 84),(R (R (R Z7777 u31 31) u40 40) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5133 u84 84) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2238,(R Z5678 u100 100),Z2238,Z2238⟩,⟨(R u121 Z3060 121),Z6811,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4443,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,(R Z5251 u100 100),Z1388,Z1388⟩,⟨Z2408,Z5818,Z2408,Z2408⟩,⟨Z3382,(R (R Z7028 u40 40) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z683,(R (R Z4911 u14 14) u84 84),Z683,Z683⟩,⟨(R u38 Z1718 38),Z5473,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2642,Z6192,Z2642,Z2642⟩,⟨Z3642,(R Z7420 u80 80),Z3642,Z3642⟩⟩,⟨⟨Z943,(R Z5018 u14 14),Z943,Z943⟩,⟨(R u7 Z1996 7),(R Z5572 u93 93),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z6493 u28 28),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3854,(R (R (R Z7647 u28 28) u40 40) u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3883,(R (R (R Z7700 u31 31) u40 40) u104 104),(R u1 Z18 1)⟩,⟨Z1046,(R (R Z5043 u14 14) u117 117),Z1046,Z1046⟩,⟨(R u121 Z2125 121),Z5611,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2928 u104 104),(R Z6565 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z290,Z4235,(R (R Z7818 u40 40) u104 104),Z290⟩,⟨Z1212,(R (R Z5168 u84 84) u117 117),Z1212,Z1212⟩,⟨(R u76 Z2278 76),Z5754,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u62 Z3193 62),(R (R Z6858 u40 40) u104 104),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4507 u100 100),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1473 u31 31) u61 61),Z5290,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5850,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3469,(R (R Z7164 u40 40) u104 104),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z751 71),(R Z4956 u14 14),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1773,(R Z5504 u117 117),Z1773,Z1773⟩,⟨Z2697,Z6284,Z2697,Z2697⟩,⟨Z3713,Z7494,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z35,(R Z4072 u14 14),(R (R Z7738 u28 28) u31 31),Z35⟩,⟨Z1098,(R Z5071 u84 84),Z1098,Z1098⟩,⟨Z2177,Z5629,Z2177,Z2177⟩,⟨(R u121 Z2956 121),Z6644,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4374 u93 93) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5214,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2326,Z5772,Z2326,Z2326⟩,⟨(R u126 Z3304 126),(R (R (R Z6941 u40 40) u80 80) u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4624,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5425 u93 93),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R u121 Z2535 121),Z5984,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3521,(R (R (R Z7252 u28 28) u40 40) u104 104),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z847 65),(R (R (R Z4975 u14 14) u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,(R (R Z5526 u93 93) u100 100),Z1833,Z1833⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6364 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3775,(R Z7568 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4114 u14 14),(R (R (R Z7760 u28 28) u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z5117 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2220,(R Z5665 u100 100),Z2220,Z2220⟩,⟨(R u57 Z3022 57),(R (R Z6759 u40 40) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4411 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1361,(R Z5235 u100 100),Z1361,Z1361⟩,⟨(R u126 Z2377 126),Z5799,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3337,(R (R (R Z6996 u28 28) u40 40) u104 104),Z3337,Z3337⟩⟩,⟨⟨Z615,Z4702,Z615,Z615⟩,⟨(R u65 Z1692 65),(R Z5448 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,(R Z6068 u31 31),Z2605,Z2605⟩,⟨Z3591,(R (R Z7353 u28 28) u31 31),Z3591,Z3591⟩⟩,⟨⟨Z909,(R (R Z4995 u14 14) u100 100),Z909,Z909⟩,⟨(R u38 Z1942 38),(R Z5556 u93 93),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2830 63),Z6448,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3825,(R (R Z7613 u40 40) u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4182 u84 84),(R Z7783 u31 31),(R Z163 u12 12)⟩,⟨Z1182,(R Z5148 u84 84),Z1182,Z1182⟩,⟨Z2242,(R Z5685 u100 100),Z2242,Z2242⟩,⟨(R (R Z3094 u28 28) u64 64),Z6817,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4455 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,(R Z5255 u100 100),Z1392,Z1392⟩,⟨(R u63 Z2417 63),Z5823,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3388,(R (R (R Z7077 u40 40) u80 80) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z4919 u14 14) u84 84),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1726,(R Z5477 u117 117),Z1726,Z1726⟩,⟨Z2647,Z6208,Z2647,Z2647⟩,⟨Z3651,(R (R (R Z7439 u40 40) u80 80) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R Z966 u84 84),(R Z5023 u14 14),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5579 u93 93),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2878,Z6501,Z2878,Z2878⟩,⟨Z3861,(R Z7654 u31 31),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3903 u84 84),(R (R Z7713 u40 40) u104 104),(R u65 Z22 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5048 u14 14),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2136,Z5615,Z2136,Z2136⟩,⟨(R u57 Z2935 57),(R Z6577 u31 31),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4316 u93 93),(R (R Z7826 u40 40) u104 104),(R Z297 u102 102)⟩,⟨Z1224,(R Z5176 u84 84),Z1224,Z1224⟩,⟨(R u76 Z2287 76),Z5758,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u126 Z3198 126),(R Z6867 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u90 Z486 90),Z4571,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1584,Z5296,Z1584,Z1584⟩,⟨(R Z2501 u104 104),Z5860,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3473,Z7175,Z3473,Z3473⟩⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z4960 u14 14),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z1790,(R Z5512 u93 93),Z1790,Z1790⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z6304 u80 80),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3733,(R Z7512 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4083 u14 14),(R Z7744 u28 28),(R u1 Z39 1)⟩,⟨Z1103,(R (R Z5098 u84 84) u117 117),Z1103,Z1103⟩,⟨(R Z2186 u122 122),(R Z5634 u117 117),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u121 Z2960 121),Z6664,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4387 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),Z5219,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2342,(R Z5779 u117 117),Z2342,Z2342⟩,⟨Z3317,Z6963,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z582 76),Z4655,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5433,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2548 121),Z6004,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3528,(R (R Z7263 u31 31) u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z854 65),(R Z4981 u14 14),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1844 u40 40) u52 52),(R (R Z5530 u93 93) u100 100),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u62 Z2787 62),(R Z6396 u52 52),(R u62 Z2787 62),(R u62 Z2787 62)⟩,⟨Z3782,Z7581,Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z88,(R Z4123 u84 84),(R (R Z7764 u28 28) u52 52),Z88⟩,⟨(R u7 Z1145 7),(R (R Z5123 u84 84) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2224,(R Z5669 u100 100),Z2224,Z2224⟩,⟨(R u57 Z3032 57),(R (R (R Z6788 u40 40) u80 80) u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4421 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,Z5240,Z1369,Z1369⟩,⟨(R u126 Z2390 126),Z5805,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3352,(R Z7002 u31 31),Z3352,Z3352⟩⟩,⟨⟨Z626,(R Z4713 u117 117),Z626,Z626⟩,⟨(R u65 Z1700 65),(R Z5452 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u122 122),Z6108,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3596,(R (R Z7372 u40 40) u104 104),Z3596,Z3596⟩⟩,⟨⟨Z919,(R (R Z4999 u14 14) u100 100),Z919,Z919⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R Z5562 u93 93) u117 117),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u63 Z2836 63),Z6464,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3829,(R (R (R Z7625 u40 40) u52 52) u104 104),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4199 u93 93),(R (R (R (R Z7789 u31 31) u40 40) u52 52) u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1187,(R (R Z5153 u84 84) u117 117),Z1187,Z1187⟩,⟨Z2247,(R Z5690 u100 100),Z2247,Z2247⟩,⟨Z3105,(R Z6829 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),(R Z4476 u100 100),(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨(R u90 Z1424 90),(R Z5273 u117 117),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2434,Z5829,Z2434,Z2434⟩,⟨Z3417,Z7117,Z3417,Z3417⟩⟩,⟨⟨Z705,(R (R Z4925 u14 14) u100 100),Z705,Z705⟩,⟨Z1746,(R Z5484 u117 117),Z1746,Z1746⟩,⟨Z2655,Z6232,Z2655,Z2655⟩,⟨Z3656,(R (R Z7455 u31 31) u80 80),Z3656,Z3656⟩⟩,⟨⟨Z973,(R Z5027 u14 14),Z973,Z973⟩,⟨(R Z2024 u104 104),(R Z5588 u100 100),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2902 u40 40) u64 64),Z6512,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩,⟨Z3866,(R (R Z7673 u40 40) u104 104),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3876,(R Z7690 u28 28),(R u1 Z5 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5033 u14 14),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2105,(R Z5593 u100 100),Z2105,Z2105⟩,⟨Z2911,Z6532,Z2911,Z2911⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4208 u100 100),(R (R Z7796 u31 31) u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1200,(R Z5160 u84 84),Z1200,Z1200⟩,⟨Z2256,(R Z5696 u100 100),Z2256,Z2256⟩,⟨(R Z3119 u122 122),(R (R (R Z6843 u28 28) u40 40) u104 104),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4488 u100 100),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1433 90),Z5280,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2453 u127 127),(R Z5839 u117 117),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3427,(R Z7137 u31 31),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z720 7),(R Z4932 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1762 u100 100),Z5491,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2661,Z6252,Z2661,Z2661⟩,⟨Z3675,(R (R (R Z7469 u40 40) u80 80) u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4055 u14 14),Z7729,(R u65 Z28 65)⟩,⟨Z1079,(R Z5060 u84 84),Z1079,Z1079⟩,⟨Z2157,(R Z5621 u117 117),Z2157,Z2157⟩,⟨(R u57 Z2941 57),(R Z6589 u31 31),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4335,(R (R (R Z7844 u40 40) u52 52) u104 104),(R u7 Z317 7)⟩,⟨Z1232,(R Z5185 u84 84),Z1232,Z1232⟩,⟨Z2310,(R Z5764 u117 117),Z2310,Z2310⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6877 u40 40) u104 104),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,Z4594,Z519,Z519⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5308 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R Z2506 u80 80) u104 104),(R Z5918 u31 31),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3503,(R (R Z7210 u40 40) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z4967 u14 14) u93 93) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u100 100),(R (R Z5517 u93 93) u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2741 u61 61),(R Z6328 u80 80),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3741,(R (R (R Z7526 u28 28) u40 40) u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4099 u14 14),(R Z7751 u28 28),(R u65 Z62 65)⟩,⟨Z1121,(R (R Z5107 u84 84) u93 93),Z1121,Z1121⟩,⟨Z2196,Z5641,Z2196,Z2196⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6708,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z334,(R Z4396 u93 93),Z334,Z334⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5227 u93 93),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2348,Z5790,Z2348,Z2348⟩,⟨Z3322,Z6976,Z3322,Z3322⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4667,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1659,Z5438,Z1659,Z1659⟩,⟨(R Z2586 u52 52),Z6028,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3550,(R (R (R Z7285 u40 40) u52 52) u104 104),Z3550,Z3550⟩⟩,⟨⟨Z887,(R Z4986 u14 14),Z887,Z887⟩,⟨Z1908,(R (R Z5547 u93 93) u117 117),Z1908,Z1908⟩,⟨(R u126 Z2813 126),(R Z6416 u31 31),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3789,(R Z7593 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4154 u84 84),(R (R (R Z7771 u31 31) u40 40) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5130 u84 84) u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2235,(R Z5675 u100 100),Z2235,Z2235⟩,⟨(R u121 Z3048 121),Z6806,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4431,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1379,Z5245,Z1379,Z1379⟩,⟨(R u63 Z2404 63),(R Z5812 u117 117),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3373,(R Z7014 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R Z649 u93 93),(R (R (R Z4907 u14 14) u84 84) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1712,(R Z5469 u117 117),Z1712,Z1712⟩,⟨(R Z2635 u52 52),Z6180,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3617,(R (R Z7413 u28 28) u80 80),Z3617,Z3617⟩⟩,⟨⟨Z940,(R Z5015 u14 14),Z940,Z940⟩,⟨(R u7 Z1992 7),(R (R Z5568 u93 93) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,Z6484,Z2848,Z2848⟩,⟨Z3835,(R (R Z7638 u40 40) u104 104),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3880,(R (R Z7695 u28 28) u52 52),(R u1 Z14 1)⟩,⟨Z1038,(R (R Z5038 u14 14) u117 117),Z1038,Z1038⟩,⟨(R u121 Z2119 121),Z5608,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2925 u104 104),(R (R (R Z6549 u28 28) u40 40) u104 104),(R Z2925 u104 104),(R Z2925 u104 104)⟩⟩,⟨⟨(R Z268 u14 14),Z4224,(R (R Z7809 u40 40) u104 104),(R Z268 u14 14)⟩,⟨Z1206,(R Z5165 u84 84),Z1206,Z1206⟩,⟨(R u76 Z2272 76),(R (R Z5702 u100 100) u117 117),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6847 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R (R Z4500 u100 100) u117 117),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R Z1470 u31 31) u61 61),Z5287,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2461,Z5845,Z2461,Z2461⟩,⟨Z3443,(R (R Z7147 u40 40) u104 104),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4952 u14 14) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1767,Z5497,Z1767,Z1767⟩,⟨Z2665,Z6268,Z2665,Z2665⟩,⟨Z3708,(R (R (R Z7482 u40 40) u80 80) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4067 u14 14) u93 93),(R (R Z7735 u28 28) u31 31),(R u65 Z32 65)⟩,⟨Z1088,(R Z5068 u84 84),Z1088,Z1088⟩,⟨Z2164,Z5626,Z2164,Z2164⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6609 u40 40) u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4362,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1248 57),(R Z5208 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2320 u61 61),Z5769,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u126 Z3301 126),Z6926,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z535,Z4614,Z535,Z535⟩,⟨Z1620,(R Z5421 u93 93),Z1620,Z1620⟩,⟨(R u57 Z2515 57),(R Z5972 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3512,(R Z7238 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4972 u14 14) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,(R (R Z5523 u93 93) u100 100),Z1820,Z1820⟩,⟨Z2772,Z6356,Z2772,Z2772⟩,⟨Z3760,(R (R Z7547 u40 40) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4111 u14 14),(R Z7756 u28 28),(R u65 Z66 65)⟩,⟨(R Z1127 u94 94),(R (R Z5112 u84 84) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2210,Z5650,Z2210,Z2210⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6748,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4404 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R Z5231 u93 93) u117 117),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u62 Z2360 62),Z5796,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3327,Z6991,Z3327,Z3327⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4688,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u1 Z1674 1),(R Z5445 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2598,Z6056,Z2598,Z2598⟩,⟨Z3575,(R (R (R Z7302 u40 40) u80 80) u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z4992 u14 14) u100 100),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1923 u117 117),(R Z5553 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u63 Z2827 63),(R (R Z6432 u40 40) u104 104),(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3806,(R (R (R Z7600 u31 31) u40 40) u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4173 u84 84) u117 117),(R Z7778 u31 31),Z141⟩,⟨(R u71 Z1172 71),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2239,(R Z5680 u100 100),Z2239,Z2239⟩,⟨Z3071,Z6812,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z424 65),Z4447,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,(R Z5252 u100 100),Z1389,Z1389⟩,⟨(R u63 Z2411 63),(R Z5819 u117 117),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3384,(R (R (R Z7029 u40 40) u52 52) u104 104),Z3384,Z3384⟩⟩,⟨⟨Z687,(R (R Z4913 u14 14) u84 84),Z687,Z687⟩,⟨Z1720,Z5474,Z1720,Z1720⟩,⟨Z2643,(R Z6196 u28 28),Z2643,Z2643⟩,⟨Z3645,(R Z7422 u80 80),Z3645,Z3645⟩⟩,⟨⟨Z958,(R Z5019 u14 14),Z958,Z958⟩,⟨(R u7 Z1997 7),(R (R Z5573 u93 93) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z6496 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z3858,(R Z7649 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3884,(R Z7701 u31 31),(R u65 Z19 65)⟩,⟨Z1049,(R Z5044 u14 14),Z1049,Z1049⟩,⟨(R u121 Z2126 121),Z5612,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2929 u104 104),(R Z6568 u28 28),(R Z2929 u104 104),(R Z2929 u104 104)⟩⟩,⟨⟨Z294,(R Z4240 u117 117),(R (R Z7823 u40 40) u104 104),Z294⟩,⟨Z1217,(R Z5169 u84 84),Z1217,Z1217⟩,⟨Z2280,Z5755,Z2280,Z2280⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6861 u52 52),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z4508 u100 100),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u62 Z1504 62),Z5292,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R Z2480 u40 40) u64 64),Z5855,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3470,(R (R (R Z7165 u40 40) u52 52) u104 104),Z3470,Z3470⟩⟩,⟨⟨(R Z754 u80 80),(R Z4957 u14 14),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1787,Z5506,Z1787,Z1787⟩,⟨Z2703,(R Z6288 u52 52),Z2703,Z2703⟩,⟨Z3716,(R (R Z7496 u40 40) u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4074 u14 14) u100 100),(R (R (R Z7739 u28 28) u31 31) u52 52),(R u1 Z36 1)⟩,⟨Z1100,(R (R Z5090 u84 84) u100 100),Z1100,Z1100⟩,⟨Z2180,Z5630,Z2180,Z2180⟩,⟨(R u121 Z2957 121),(R Z6648 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4375 u93 93) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5215,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2334,(R Z5775 u117 117),Z2334,Z2334⟩,⟨(R u126 Z3305 126),(R (R Z6954 u40 40) u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u76 Z576 76),Z4631,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1637,(R (R Z5427 u93 93) u117 117),Z1637,Z1637⟩,⟨(R u121 Z2541 121),Z5988,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3522,(R Z7253 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4976 u14 14) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5527 u93 93) u100 100),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u62 Z2781 62),(R Z6368 u31 31),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3776,Z7577,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4115 u14 14),(R (R (R (R Z7761 u28 28) u40 40) u52 52) u104 104),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R Z5118 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2221,(R Z5666 u100 100),Z2221,Z2221⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6764 u80 80),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4412 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5237,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u126 Z2380 126),Z5800,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3339,(R Z6997 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z618,Z4703,Z618,Z618⟩,⟨(R u65 Z1694 65),(R Z5449 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2607 u122 122),Z6080,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3593,(R Z7356 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z4996 u14 14) u100 100),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u38 Z1943 38),(R Z5557 u93 93),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2831,Z6452,Z2831,Z2831⟩,⟨Z3826,(R Z7616 u52 52),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z164,(R Z4183 u84 84),(R Z7784 u31 31),Z164⟩,⟨Z1183,(R Z5149 u84 84),Z1183,Z1183⟩,⟨Z2243,(R Z5687 u100 100),Z2243,Z2243⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6819 u28 28),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4459,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R Z5256 u100 100),Z1393,Z1393⟩,⟨Z2423,(R Z5824 u117 117),Z2423,Z2423⟩,⟨Z3412,(R (R Z7090 u40 40) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4922 u14 14),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1727,Z5479,Z1727,Z1727⟩,⟨Z2649,Z6212,Z2649,Z2649⟩,⟨Z3652,(R Z7443 u80 80),Z3652,Z3652⟩⟩,⟨⟨(R Z967 u84 84),(R Z5024 u14 14),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),(R (R Z5581 u93 93) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2882,Z6504,Z2882,Z2882⟩,⟨Z3862,(R Z7656 u31 31),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3923,Z7717,(R u65 Z23 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5049 u14 14),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2141,Z5617,Z2141,Z2141⟩,⟨(R u57 Z2936 57),(R Z6580 u31 31),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4319,(R (R Z7833 u40 40) u104 104),(R Z298 u102 102)⟩,⟨Z1228,(R Z5180 u84 84),Z1228,Z1228⟩,⟨(R Z2289 u100 100),Z5759,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u126 Z3201 126),(R (R Z6869 u40 40) u104 104),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z493,Z4582,Z493,Z493⟩,⟨Z1585,(R Z5299 u117 117),Z1585,Z1585⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z5864 u117 117),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3489,(R (R Z7183 u40 40) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R Z782 u14 14),(R (R Z4962 u14 14) u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1791,(R Z5513 u93 93),Z1791,Z1791⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6308 u80 80),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3735,Z7515,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4084 u14 14),(R (R Z7746 u28 28) u52 52),(R u1 Z40 1)⟩,⟨Z1105,(R Z5099 u84 84),Z1105,Z1105⟩,⟨(R Z2187 u122 122),Z5635,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2961 121),Z6672,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4391 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u90 Z1316 90),Z5220,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2344,Z5781,Z2344,Z2344⟩,⟨Z3318,(R (R Z6966 u40 40) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z586 76),(R Z4659 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1654 u94 94),Z5434,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2560,Z6008,Z2560,Z2560⟩,⟨Z3531,(R (R Z7267 u40 40) u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z856 65),(R Z4982 u14 14),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z5542 u93 93),Z1871,Z1871⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6400,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3783,(R (R Z7583 u40 40) u104 104),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4135 u84 84) u93 93),(R Z7765 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5124 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2230,(R Z5670 u100 100),Z2230,Z2230⟩,⟨(R u57 Z3033 57),(R Z6796 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4422 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,Z5241,Z1372,Z1372⟩,⟨(R u126 Z2393 126),(R Z5807 u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3353,(R Z7003 u31 31),Z3353,Z3353⟩⟩,⟨⟨Z629,(R Z4716 u117 117),Z629,Z629⟩,⟨(R u65 Z1701 65),Z5464,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2612 u122 122),Z6124,(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3613,(R Z7375 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z922,(R (R Z5000 u14 14) u100 100),Z922,Z922⟩,⟨(R u38 Z1949 38),(R Z5563 u93 93),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2837,Z6468,Z2837,Z2837⟩,⟨Z3830,(R (R Z7626 u40 40) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4200 u93 93),(R (R (R Z7790 u31 31) u40 40) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1193,(R Z5154 u84 84),Z1193,Z1193⟩,⟨Z2248,(R Z5691 u100 100),Z2248,Z2248⟩,⟨Z3114,Z6832,Z3114,Z3114⟩⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R Z4478 u100 100),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R u76 Z1426 76),Z5274,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2448 u127 127),Z5830,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3418,(R (R Z7123 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u7 Z707 7),(R Z4927 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,Z5485,Z1758,Z1758⟩,⟨Z2656,(R Z6236 u80 80),Z2656,Z2656⟩,⟨Z3663,(R (R (R (R Z7456 u31 31) u40 40) u80 80) u104 104),Z3663,Z3663⟩⟩,⟨⟨Z976,(R Z5029 u14 14),Z976,Z976⟩,⟨Z2083,(R Z5589 u100 100),Z2083,Z2083⟩,⟨(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R Z6516 u40 40) u104 104),(R (R (R Z2904 u40 40) u52 52) u64 64),(R (R (R Z2904 u40 40) u52 52) u64 64)⟩,⟨Z3868,(R (R Z7681 u40 40) u104 104),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3877,(R (R (R Z7692 u28 28) u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5034 u14 14),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u121 Z2112 121),(R (R Z5594 u100 100) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2913,(R (R Z6536 u28 28) u31 31),Z2913,Z2913⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4216,(R (R Z7798 u40 40) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1202,(R (R Z5161 u84 84) u117 117),Z1202,Z1202⟩,⟨Z2259,(R (R Z5698 u100 100) u117 117),Z2259,Z2259⟩,⟨(R Z3120 u122 122),(R Z6844 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z473,(R Z4490 u100 100),Z473,Z473⟩,⟨(R u90 (R u76 Z1436 76) 90),(R Z5281 u117 117),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2454,Z5840,Z2454,Z2454⟩,⟨Z3428,(R Z7139 u31 31),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4933 u14 14) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1763 u102 102),Z5492,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2662,(R Z6256 u28 28),Z2662,Z2662⟩,⟨Z3677,(R (R (R Z7479 u40 40) u80 80) u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4056 u14 14),(R Z7732 u52 52),(R u65 Z29 65)⟩,⟨Z1080,(R (R Z5061 u84 84) u100 100),Z1080,Z1080⟩,⟨Z2159,Z5622,Z2159,Z2159⟩,⟨(R u57 Z2945 57),(R Z6592 u31 31),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4339,(R (R Z7845 u40 40) u104 104),(R u71 Z318 71)⟩,⟨(R Z1233 u84 84),(R (R Z5187 u84 84) u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2316 u61 61),Z5765,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z6912 u40 40) u104 104),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z523 76),Z4595,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1604 u127 127),Z5310,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2507,Z5956,Z2507,Z2507⟩,⟨Z3505,(R (R Z7222 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4969 u14 14) u93 93),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1815 u100 100),(R Z5518 u93 93),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2743 u61 61),(R (R (R Z6332 u40 40) u80 80) u104 104),(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3752,(R (R Z7529 u28 28) u52 52),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4103 u14 14),(R (R Z7752 u28 28) u52 52),(R u65 Z63 65)⟩,⟨(R Z1123 u94 94),(R (R Z5108 u84 84) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2198,Z5645,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6721 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4399 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5228 u93 93),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u62 Z2351 62),Z5791,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3323,Z6981,Z3323,Z3323⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z4675,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u1 Z1663 1),(R Z5439 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2589,Z6040,Z2589,Z2589⟩,⟨Z3551,(R (R Z7286 u40 40) u104 104),Z3551,Z3551⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z4987 u14 14) u117 117),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5548 u93 93),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u126 Z2816 126),Z6420,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3801,(R (R Z7595 u28 28) u52 52),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4162 u84 84),(R (R Z7774 u31 31) u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5131 u84 84) u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2236,(R (R Z5676 u100 100) u117 117),Z2236,Z2236⟩,⟨(R u121 Z3058 121),(R Z6808 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4435,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,(R Z5248 u100 100),Z1384,Z1384⟩,⟨Z2406,Z5814,Z2406,Z2406⟩,⟨Z3375,(R (R Z7017 u40 40) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4908 u14 14) u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1714,Z5470,Z1714,Z1714⟩,⟨(R Z2637 u52 52),Z6184,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3619,(R Z7416 u80 80),Z3619,Z3619⟩⟩,⟨⟨Z941,(R Z5016 u14 14),Z941,Z941⟩,⟨(R u7 Z1993 7),(R Z5569 u93 93),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2857,(R Z6488 u52 52),Z2857,Z2857⟩,⟨Z3837,Z7639,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R Z7696 u28 28),(R u1 Z15 1)⟩,⟨Z1041,(R Z5039 u14 14),Z1041,Z1041⟩,⟨(R u121 Z2121 121),Z5609,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2926,(R (R (R Z6552 u28 28) u40 40) u104 104),Z2926,Z2926⟩⟩,⟨⟨Z284,Z4227,(R (R (R Z7810 u40 40) u52 52) u104 104),Z284⟩,⟨Z1207,(R Z5166 u84 84),Z1207,Z1207⟩,⟨Z2274,(R (R Z5703 u100 100) u117 117),Z2274,Z2274⟩,⟨(R u62 Z3191 62),(R (R (R Z6851 u31 31) u40 40) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4502 u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z5288 u117 117),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2467,(R Z5847 u117 117),Z2467,Z2467⟩,⟨Z3445,(R (R Z7153 u40 40) u104 104),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z748 71),(R Z4953 u14 14),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1768,Z5501,Z1768,Z1768⟩,⟨Z2693,Z6272,Z2693,Z2693⟩,⟨Z3710,(R Z7491 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4068 u14 14) u93 93),(R (R (R (R Z7736 u28 28) u31 31) u40 40) u104 104),(R u65 Z33 65)⟩,⟨Z1090,(R (R Z5069 u84 84) u117 117),Z1090,Z1090⟩,⟨Z2171,Z5627,Z2171,Z2171⟩,⟨(R u121 Z2954 121),Z6632,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4363,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1251 57),Z5209,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2321 u61 61),(R Z5770 u117 117),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u126 Z3302 126),(R Z6933 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z545,Z4615,Z545,Z545⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5423 u93 93),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u57 Z2518 57),Z5976,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3515,(R (R Z7243 u40 40) u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4973 u14 14) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,(R (R Z5524 u93 93) u100 100),Z1822,Z1822⟩,⟨(R u62 Z2774 62),Z6357,(R u62 Z2774 62),(R u62 Z2774 62)⟩,⟨Z3762,(R (R Z7557 u40 40) u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4112 u14 14),(R (R Z7757 u28 28) u52 52),(R u65 Z67 65)⟩,⟨(R Z1128 u94 94),(R (R Z5113 u84 84) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2213,(R Z5663 u100 100),Z2213,Z2213⟩,⟨(R u57 Z3020 57),(R Z6749 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4407 u93 93) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R Z5232 u93 93),Z1341,Z1341⟩,⟨(R u62 (R u38 Z2362 38) 62),Z5797,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3333,(R (R Z6992 u28 28) u31 31),Z3333,Z3333⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z4695 u117 117),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u1 Z1675 1),(R Z5446 u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2599,Z6057,Z2599,Z2599⟩,⟨Z3579,(R (R Z7327 u40 40) u104 104),Z3579,Z3579⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z4993 u14 14) u100 100),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u38 Z1931 38),(R Z5554 u93 93),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2828,Z6440,Z2828,Z2828⟩,⟨Z3809,(R Z7604 u31 31),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4175 u84 84) u117 117),(R (R Z7780 u31 31) u52 52),Z160⟩,⟨(R u71 Z1174 71),(R (R Z5135 u84 84) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2240,(R Z5682 u100 100),Z2240,Z2240⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z6813 u40 40) u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4451,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,(R Z5253 u100 100),Z1390,Z1390⟩,⟨(R u63 Z2413 63),Z5820,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3385,(R (R Z7030 u40 40) u104 104),Z3385,Z3385⟩⟩,⟨⟨Z696,(R (R (R Z4917 u14 14) u84 84) u117 117),Z696,Z696⟩,⟨(R u38 Z1723 38),Z5475,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2645,(R Z6200 u31 31),Z2645,Z2645⟩,⟨Z3647,(R Z7423 u80 80),Z3647,Z3647⟩⟩,⟨⟨Z961,(R Z5021 u14 14),Z961,Z961⟩,⟨(R u71 Z2016 71),(R Z5574 u93 93),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6497 u31 31),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z3859,(R (R Z7650 u28 28) u52 52),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3885,(R (R Z7703 u31 31) u52 52),(R u65 Z20 65)⟩,⟨(R Z1070 u93 93),(R Z5045 u14 14),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2128 121),(R Z5613 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2930 u104 104),(R Z6572 u31 31),(R Z2930 u104 104),(R Z2930 u104 104)⟩⟩,⟨⟨(R Z295 u102 102),Z4247,(R (R Z7824 u40 40) u104 104),(R Z295 u102 102)⟩,⟨Z1222,(R Z5170 u84 84),Z1222,Z1222⟩,⟨(R u76 Z2281 76),Z5756,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3195 126),(R (R Z6864 u40 40) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u90 Z483 90),Z4554,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u62 Z1509 62),(R Z5294 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2481,(R Z5857 u117 117),Z2481,Z2481⟩,⟨Z3471,(R (R Z7166 u40 40) u104 104),Z3471,Z3471⟩⟩,⟨⟨Z778,(R Z4958 u14 14),Z778,Z778⟩,⟨Z1788,(R (R Z5509 u93 93) u100 100),Z1788,Z1788⟩,⟨(R (R Z2715 u84 84) u100 100),Z6292,(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3718,Z7497,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4076 u14 14) u100 100),(R (R Z7740 u28 28) u31 31),(R u1 Z37 1)⟩,⟨Z1101,(R Z5094 u84 84),Z1101,Z1101⟩,⟨(R Z2183 u122 122),Z5632,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u121 Z2958 121),Z6652,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4383 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5216,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2336,Z5776,Z2336,Z2336⟩,⟨(R u126 Z3306 126),(R Z6961 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4635 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1641,(R Z5429 u93 93),Z1641,Z1641⟩,⟨(R u121 Z2542 121),(R Z5992 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3525,(R Z7254 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4977 u14 14) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1842 u52 52),(R (R (R Z5528 u93 93) u100 100) u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u62 Z2783 62),Z6380,(R u62 Z2783 62),(R u62 Z2783 62)⟩,⟨Z3778,(R Z7578 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4116 u14 14),(R (R (R Z7762 u28 28) u40 40) u104 104),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R Z5119 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2222,(R Z5667 u100 100),Z2222,Z2222⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z6774 u40 40) u104 104),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4415 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1364 u28 28) u31 31),Z5238,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u126 Z2384 126),Z5802,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3341,(R (R Z6999 u28 28) u52 52),Z3341,Z3341⟩⟩,⟨⟨(R Z620 u14 14),Z4704,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u65 Z1695 65),(R (R Z5450 u100 100) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2608 u122 122),(R (R Z6084 u40 40) u104 104),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3594,(R (R (R Z7357 u28 28) u40 40) u104 104),Z3594,Z3594⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4997 u14 14) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5559 u93 93),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u63 Z2833 63),(R Z6456 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3827,(R (R Z7623 u40 40) u104 104),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4184 u84 84),(R (R (R Z7787 u31 31) u40 40) u104 104),(R (R Z190 u84 84) u100 100)⟩,⟨Z1184,(R Z5150 u84 84),Z1184,Z1184⟩,⟨Z2244,(R Z5688 u100 100),Z2244,Z2244⟩,⟨Z3102,(R (R Z6824 u40 40) u104 104),Z3102,Z3102⟩⟩,⟨⟨Z436,Z4463,Z436,Z436⟩,⟨(R u90 Z1421 90),Z5268,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2428,Z5825,Z2428,Z2428⟩,⟨Z3413,(R (R Z7102 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4923 u14 14) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u38 Z1729 38),Z5481,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2651,(R (R Z6216 u40 40) u104 104),Z2651,Z2651⟩,⟨Z3653,(R (R (R Z7444 u28 28) u31 31) u80 80),Z3653,Z3653⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5025 u14 14) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),(R (R Z5582 u93 93) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z2899 u40 40) u52 52) u64 64),Z6508,(R (R (R Z2899 u40 40) u52 52) u64 64),(R (R (R Z2899 u40 40) u52 52) u64 64)⟩,⟨Z3863,(R (R Z7668 u40 40) u104 104),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R (R Z7723 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5052 u14 14) u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2147,Z5618,Z2147,Z2147⟩,⟨(R u57 Z2937 57),(R (R (R Z6581 u31 31) u40 40) u104 104),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4321 u100 100),(R (R Z7834 u40 40) u104 104),(R u7 Z302 7)⟩,⟨(R Z1229 u84 84),(R Z5181 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2295,Z5761,Z2295,Z2295⟩,⟨(R u126 Z3202 126),(R (R Z6874 u40 40) u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4583,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1600 u93 93),Z5301,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2503 u80 80),Z5866,(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3495,(R Z7189 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R Z783 u12 12),(R Z4963 u14 14),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1805,(R Z5514 u93 93),Z1805,Z1805⟩,⟨Z2723,(R (R Z6312 u28 28) u80 80),Z2723,Z2723⟩,⟨Z3737,(R (R Z7517 u40 40) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4092 u14 14),(R Z7747 u28 28),(R u1 Z41 1)⟩,⟨Z1108,(R Z5100 u84 84),Z1108,Z1108⟩,⟨(R Z2188 u122 122),Z5636,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2962 121),(R (R Z6680 u40 40) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4392 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u90 Z1317 90),(R (R Z5223 u93 93) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2345,(R Z5783 u117 117),Z2345,Z2345⟩,⟨Z3319,Z6971,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z587 76),Z4663,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5435,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2581 u52 52),(R (R Z6012 u40 40) u104 104),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3534,(R (R Z7273 u40 40) u104 104),Z3534,Z3534⟩⟩,⟨⟨Z864,(R Z4983 u14 14),Z864,Z864⟩,⟨(R u38 Z1873 38),(R Z5543 u93 93),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u62 Z2790 62),Z6404,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3784,Z7584,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4136 u84 84) u93 93),(R (R Z7766 u28 28) u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5125 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2232,(R Z5672 u100 100),Z2232,Z2232⟩,⟨(R u57 Z3034 57),Z6799,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4423 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,Z5242,Z1373,Z1373⟩,⟨(R Z2396 u102 102),Z5808,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3355,(R (R (R Z7004 u31 31) u40 40) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z632,Z4723,Z632,Z632⟩,⟨(R u65 Z1703 65),Z5465,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R Z6136 u31 31),Z2613,Z2613⟩,⟨Z3614,(R (R Z7378 u40 40) u104 104),Z3614,Z3614⟩⟩,⟨⟨Z926,(R Z5012 u14 14),Z926,Z926⟩,⟨(R (R u38 Z1950 38) u40 40),(R Z5564 u93 93),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u63 Z2839 63),Z6472,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3831,(R Z7633 u28 28),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4201,(R (R Z7792 u31 31) u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1195,(R Z5155 u84 84),Z1195,Z1195⟩,⟨Z2250,(R Z5693 u100 100),Z2250,Z2250⟩,⟨Z3115,(R (R Z6834 u40 40) u104 104),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z466 u12 12) u14 14) u26 26),(R Z4480 u100 100),(R (R (R Z466 u12 12) u14 14) u26 26),(R (R (R Z466 u12 12) u14 14) u26 26)⟩,⟨Z1427,Z5275,Z1427,Z1427⟩,⟨(R Z2450 u127 127),(R Z5832 u117 117),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3422,Z7127,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),(R Z4928 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5486,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2658,Z6240,Z2658,Z2658⟩,⟨Z3671,(R (R (R Z7459 u31 31) u52 52) u80 80),Z3671,Z3671⟩⟩,⟨⟨Z982,(R Z5030 u14 14),Z982,Z982⟩,⟨(R u57 Z2086 57),(R Z5590 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2905,Z6524,Z2905,Z2905⟩,⟨Z3873,Z7684,Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R Z7693 u28 28),(R u1 Z7 1)⟩,⟨Z1023,(R Z5036 u14 14),Z1023,Z1023⟩,⟨(R u121 Z2115 121),(R Z5595 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2917,(R Z6544 u28 28),Z2917,Z2917⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4219,(R (R Z7803 u40 40) u104 104),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1203,(R Z5162 u84 84),Z1203,Z1203⟩,⟨Z2269,(R Z5699 u100 100),Z2269,Z2269⟩,⟨(R Z3121 u122 122),(R Z6845 u28 28),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4495 u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u76 Z1439 76),Z5282,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2455,Z5841,Z2455,Z2455⟩,⟨Z3430,(R (R (R Z7140 u31 31) u40 40) u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z742 71),(R Z4934 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z5495 u117 117),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,⟨Z2663,(R Z6260 u31 31),Z2663,Z2663⟩,⟨Z3706,(R (R (R Z7480 u40 40) u80 80) u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4063 u14 14),(R (R Z7733 u28 28) u31 31),(R u65 Z30 65)⟩,⟨Z1082,(R Z5064 u84 84),Z1082,Z1082⟩,⟨Z2161,Z5623,Z2161,Z2161⟩,⟨(R u57 Z2946 57),(R (R Z6596 u31 31) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4343,(R (R Z7847 u40 40) u104 104),(R u71 Z319 71)⟩,⟨(R Z1234 u84 84),(R (R Z5188 u84 84) u117 117),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2318 u61 61),Z5766,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),Z6920,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z526 76),Z4603,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5418 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2509 57),Z5964,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3509,Z7227,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4970 u14 14) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1816 u100 100),(R Z5519 u93 93),(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2744 u61 61),(R Z6340 u80 80),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3756,(R Z7535 u31 31),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4107 u14 14) u117 117),(R Z7753 u28 28),(R u65 Z64 65)⟩,⟨(R Z1124 u94 94),(R (R Z5110 u84 84) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2207,(R Z5647 u117 117),Z2207,Z2207⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z6726 u40 40) u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4400 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R u90 Z1338 90) u122 122),(R Z5229 u93 93),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u62 Z2354 62),(R Z5792 u117 117),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3324,(R Z6982 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z4686,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u1 Z1668 1),Z5441,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2590,Z6048,Z2590,Z2590⟩,⟨Z3572,(R Z7288 u52 52),Z3572,Z3572⟩⟩,⟨⟨(R u90 Z895 90),(R Z4988 u14 14),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5549 u93 93),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z2825,Z6424,Z2825,Z2825⟩,⟨Z3803,(R Z7596 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4170 u84 84),(R Z7775 u31 31),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5132 u84 84) u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2237,(R Z5677 u100 100),Z2237,Z2237⟩,⟨(R u121 Z3059 121),(R Z6809 u31 31),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4439,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,(R Z5249 u100 100),Z1386,Z1386⟩,⟨(R u63 Z2407 63),Z5817,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3376,(R (R Z7027 u40 40) u104 104),Z3376,Z3376⟩⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4909 u14 14) u84 84) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1715,Z5471,Z1715,Z1715⟩,⟨(R Z2638 u52 52),Z6188,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3620,(R (R (R Z7418 u40 40) u80 80) u104 104),Z3620,Z3620⟩⟩,⟨⟨Z942,(R (R Z5017 u14 14) u117 117),Z942,Z942⟩,⟨(R u7 Z1995 7),(R Z5570 u93 93),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2858,Z6492,Z2858,Z2858⟩,⟨Z3840,(R (R Z7643 u28 28) u31 31),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3882,(R Z7699 u31 31),(R u1 Z16 1)⟩,⟨Z1044,(R Z5040 u14 14),Z1044,Z1044⟩,⟨(R u121 Z2123 121),Z5610,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2927 u104 104),(R Z6560 u28 28),(R Z2927 u104 104),(R Z2927 u104 104)⟩⟩,⟨⟨Z287,Z4228,(R (R Z7811 u40 40) u104 104),Z287⟩,⟨Z1210,(R Z5167 u84 84),Z1210,Z1210⟩,⟨(R u76 Z2275 76),(R Z5705 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u62 Z3192 62),(R (R Z6854 u31 31) u52 52),(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z4506 u100 100),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R Z1472 u61 61),Z5289,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z5848 u117 117),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3446,(R (R Z7163 u40 40) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4954 u14 14) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1770,(R Z5503 u117 117),Z1770,Z1770⟩,⟨Z2694,(R (R Z6276 u40 40) u104 104),Z2694,Z2694⟩,⟨Z3712,(R Z7492 u31 31),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4071 u14 14),(R (R Z7737 u28 28) u31 31),(R u65 Z34 65)⟩,⟨Z1097,(R Z5070 u84 84),Z1097,Z1097⟩,⟨Z2173,(R Z5628 u117 117),Z2173,Z2173⟩,⟨(R u121 Z2955 121),(R (R Z6636 u40 40) u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4371 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1254 57),(R Z5210 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2323,Z5771,Z2323,Z2323⟩,⟨(R u126 Z3303 126),(R (R Z6936 u28 28) u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u76 Z574 76),Z4623,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5424 u93 93),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R u57 Z2522 57),Z5980,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3519,Z7247,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4974 u14 14) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1827,(R (R Z5525 u93 93) u100 100),Z1827,Z1827⟩,⟨(R u62 Z2777 62),Z6360,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3763,(R (R (R Z7559 u40 40) u52 52) u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4113 u14 14),(R (R (R Z7759 u28 28) u40 40) u104 104),(R u65 Z68 65)⟩,⟨Z1129,(R (R Z5115 u84 84) u100 100),Z1129,Z1129⟩,⟨Z2217,(R Z5664 u100 100),Z2217,Z2217⟩,⟨(R u57 Z3021 57),Z6757,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4408 u93 93) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1355,(R Z5233 u93 93),Z1355,Z1355⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z5798 u117 117),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3335,(R Z6995 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z599,Z4699,Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5447 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z6060,Z2602,Z2602⟩,⟨Z3589,(R (R Z7338 u40 40) u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4994 u14 14) u100 100),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u38 Z1934 38),(R (R Z5555 u93 93) u117 117),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2829,(R Z6444 u52 52),Z2829,Z2829⟩,⟨Z3823,(R (R Z7607 u40 40) u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4176 u84 84) u117 117),(R (R (R Z7782 u31 31) u40 40) u104 104),(R Z162 u12 12)⟩,⟨(R u71 Z1175 71),(R (R Z5136 u84 84) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2241,(R (R Z5683 u100 100) u117 117),Z2241,Z2241⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6814,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4453 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,(R (R Z5254 u100 100) u117 117),Z1391,Z1391⟩,⟨(R u63 Z2415 63),Z5821,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3386,(R (R Z7048 u40 40) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R Z4918 u14 14) u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u38 Z1724 38),Z5476,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2646,Z6204,Z2646,Z2646⟩,⟨Z3649,(R Z7433 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R Z964 u84 84),(R Z5022 u14 14),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5575 u93 93),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6500 u31 31),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3860,(R Z7651 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3886,(R (R Z7707 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R Z1072 u117 117),(R (R Z5047 u14 14) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2131,Z5614,Z2131,Z2131⟩,⟨(R u57 Z2933 57),(R Z6576 u31 31),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4248,(R (R (R Z7825 u40 40) u52 52) u104 104),(R Z296 u102 102)⟩,⟨Z1223,(R Z5175 u84 84),Z1223,Z1223⟩,⟨(R u76 Z2284 76),(R Z5757 u117 117),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3197 126),Z6865,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u90 Z485 90),Z4559,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u62 Z1515 62),Z5295,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2486,(R Z5858 u117 117),Z2486,Z2486⟩,⟨Z3472,(R Z7168 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R Z4959 u14 14),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1789,(R Z5511 u93 93),Z1789,Z1789⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6300 u80 80),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3722,Z7511,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4081 u14 14),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u1 Z38 1)⟩,⟨Z1102,(R Z5096 u84 84),Z1102,Z1102⟩,⟨(R Z2185 u122 122),Z5633,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u121 Z2959 121),(R (R Z6656 u40 40) u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4384 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1276 121),(R Z5218 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2339,Z5777,Z2339,Z2339⟩,⟨(R Z3315 u127 127),(R Z6962 u31 31),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u76 Z581 76),Z4643,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1650,(R Z5431 u100 100),Z1650,Z1650⟩,⟨(R u121 Z2547 121),(R Z5996 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3527,(R (R (R Z7260 u31 31) u40 40) u104 104),Z3527,Z3527⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4979 u14 14) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1843 u40 40) u52 52),(R (R Z5529 u93 93) u100 100),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u62 (R u38 Z2786 38) 62),Z6392,(R u62 (R u38 Z2786 38) 62),(R u62 (R u38 Z2786 38) 62)⟩,⟨Z3780,(R Z7579 u31 31),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z87,(R Z4121 u84 84),(R Z7763 u28 28),Z87⟩,⟨(R u7 Z1141 7),(R Z5120 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2223,(R (R Z5668 u100 100) u117 117),Z2223,Z2223⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6786 u80 80),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z387,(R Z4416 u93 93),Z387,Z387⟩,⟨(R Z1365 u28 28),Z5239,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2386 126),(R Z5803 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3351,(R Z7000 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z621 u14 14),(R Z4711 u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1698 65),(R Z5451 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u122 122),Z6092,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3595,(R Z7364 u31 31),Z3595,Z3595⟩⟩,⟨⟨Z917,(R (R (R Z4998 u14 14) u100 100) u117 117),Z917,Z917⟩,⟨(R (R u38 Z1946 38) u40 40),(R Z5561 u93 93),(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u63 Z2834 63),(R Z6460 u31 31),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3828,(R (R Z7624 u40 40) u104 104),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z194,Z4196,(R (R (R Z7788 u31 31) u40 40) u104 104),Z194⟩,⟨Z1186,(R Z5151 u84 84),Z1186,Z1186⟩,⟨Z2245,(R (R Z5689 u100 100) u117 117),Z2245,Z2245⟩,⟨Z3104,Z6828,Z3104,Z3104⟩⟩,⟨⟨Z440,Z4464,Z440,Z440⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5270,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2432,Z5826,Z2432,Z2432⟩,⟨Z3415,Z7107,Z3415,Z3415⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z4924 u14 14),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1732,Z5482,Z1732,Z1732⟩,⟨Z2652,Z6224,Z2652,Z2652⟩,⟨Z3654,(R (R (R (R Z7448 u28 28) u40 40) u80 80) u104 104),Z3654,Z3654⟩⟩,⟨⟨Z971,(R Z5026 u14 14),Z971,Z971⟩,⟨(R u71 Z2023 71),(R Z5584 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2900 u52 52) u64 64),Z6509,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩,⟨Z3864,Z7672,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3963,(R (R (R Z7725 u40 40) u52 52) u104 104),(R u65 Z26 65)⟩,⟨Z1076,(R Z5054 u14 14),Z1076,Z1076⟩,⟨Z2149,Z5619,Z2149,Z2149⟩,⟨(R u57 Z2939 57),(R (R (R Z6584 u31 31) u40 40) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4322 u100 100),(R (R Z7836 u40 40) u104 104),(R u7 Z314 7)⟩,⟨(R Z1230 u84 84),(R (R Z5183 u84 84) u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2302,Z5762,Z2302,Z2302⟩,⟨(R u126 Z3207 126),(R (R Z6875 u40 40) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4584,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5305,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z5869 u117 117),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3498,(R (R (R Z7197 u40 40) u80 80) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z811,(R Z4964 u14 14),Z811,Z811⟩,⟨Z1808,(R Z5515 u93 93),Z1808,Z1808⟩,⟨Z2735,(R (R Z6316 u31 31) u80 80),Z2735,Z2735⟩,⟨Z3738,Z7518,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4094 u14 14),(R (R (R Z7749 u28 28) u40 40) u104 104),(R u1 Z44 1)⟩,⟨Z1114,(R (R Z5102 u84 84) u93 93),Z1114,Z1114⟩,⟨Z2189,(R Z5639 u117 117),Z2189,Z2189⟩,⟨(R u121 Z2963 121),(R (R (R Z6684 u40 40) u52 52) u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4393 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u90 Z1322 90),(R Z5225 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2346,(R Z5784 u117 117),Z2346,Z2346⟩,⟨Z3320,(R Z6972 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z588 76),Z4665,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5436,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2582 u52 52),Z6016,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3545,(R (R Z7283 u40 40) u104 104),Z3545,Z3545⟩⟩,⟨⟨Z877,(R Z4984 u14 14),Z877,Z877⟩,⟨(R u38 Z1879 38),(R Z5544 u93 93),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6408,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3786,(R (R Z7588 u28 28) u31 31),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4142 u84 84) u100 100),(R Z7767 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R (R Z5128 u84 84) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2233,(R Z5673 u100 100),Z2233,Z2233⟩,⟨(R u121 Z3046 121),(R (R Z6801 u40 40) u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4424 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1375,(R Z5243 u117 117),Z1375,Z1375⟩,⟨Z2401,Z5809,Z2401,Z2401⟩,⟨Z3357,(R Z7008 u31 31),Z3357,Z3357⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4904 u14 14) u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u65 Z1704 65),Z5466,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,Z6172,Z2632,Z2632⟩,⟨Z3615,(R (R (R Z7406 u40 40) u80 80) u104 104),Z3615,Z3615⟩⟩,⟨⟨Z930,(R Z5013 u14 14),Z930,Z930⟩,⟨Z1977,(R Z5566 u93 93),Z1977,Z1977⟩,⟨(R u63 Z2840 63),(R (R Z6476 u40 40) u104 104),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3832,(R Z7634 u31 31),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4203,(R (R Z7794 u31 31) u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,(R Z5157 u84 84),Z1197,Z1197⟩,⟨Z2253,(R (R Z5694 u100 100) u117 117),Z2253,Z2253⟩,⟨Z3117,Z6835,Z3117,Z3117⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R Z4482 u100 100),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u76 Z1430 76),Z5277,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2451 u127 127),(R Z5833 u117 117),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3424,(R (R Z7128 u28 28) u31 31),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z714 7),(R Z4929 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5488,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨Z2659,Z6244,Z2659,Z2659⟩,⟨Z3672,(R (R (R Z7463 u40 40) u80 80) u104 104),Z3672,Z3672⟩⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5031 u14 14),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u57 Z2089 57),(R Z5591 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2908,(R Z6525 u52 52),Z2908,Z2908⟩,⟨Z3874,(R (R Z7688 u28 28) u31 31),Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32870 ok32870)
