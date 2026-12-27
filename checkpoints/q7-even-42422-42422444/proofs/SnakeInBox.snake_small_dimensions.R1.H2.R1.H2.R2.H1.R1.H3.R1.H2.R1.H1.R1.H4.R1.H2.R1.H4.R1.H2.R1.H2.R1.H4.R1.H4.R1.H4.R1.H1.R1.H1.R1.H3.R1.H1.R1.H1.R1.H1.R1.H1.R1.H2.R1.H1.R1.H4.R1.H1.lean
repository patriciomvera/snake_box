import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s36599 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918833289358835764) (lf 828750302701420570) (lf 57349)) (node (lf 11476983971) (lf 864776894657511452) (lf 11476983971) (lf 11476983971)) (node (lf 954875284410613892) (lf 1080966172667084858) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 140203907735759) (lf 7969732104954111623176) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 221195) (lf 981901276059746388) (lf 909815092638990368) (lf 221195)) (node (lf 1417261) (lf 9150395803058917769260) (lf 1417261) (lf 1417261)) (node (lf 1958095) (lf 9372062987713613070400) (lf 1958095) (lf 1958095)) (node (lf 140204310257855) (lf 5534689831825006821388) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1543675923) (lf 126455380754476) (lf 101166479114282) (lf 1543675923)) (node (lf 3557187603) (lf 1026919677798301748) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769429) (lf 8486529211176512684116) (lf 66526963769429) (lf 66526963769429)) (node (lf 3178801) (lf 792710507210866700) (lf 3178801) (lf 3178801))) (node (node (lf 15944663597068) (lf 17046683720) (lf 999903577860980798) (lf 15944663597068)) (node (lf 69823216705591) (lf 981886979388424246) (lf 69823216705591) (lf 69823216705591)) (node (lf 1035953273856082082) (lf 7010393326728413020168) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 14630838362) (lf 7969849205141493235732) (lf 14630838362) (lf 14630838362)))) (node (node (node (lf 1335431) (lf 9060286518) (lf 7969786158045244817434) (lf 1335431)) (node (lf 11611185285) (lf 9150449837458353291292) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 9371972912422530613306) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175194289) (lf 7010528434717234380808) (lf 16175194289) (lf 16175194289))) (node (node (lf 81000834017453136398098442) (lf 1026943869403299936) (lf 101166076461092) (lf 81000834017453136398098442)) (node (lf 11879686285) (lf 7822284272944942678060) (lf 11879686285) (lf 11879686285)) (node (lf 131955221430416) (lf 1144030862041055304) (lf 131955221430416) (lf 131955221430416)) (node (lf 3211529) (lf 5682272791614206427148) (lf 3211529) (lf 3211529))) (node (node (lf 46732801122323) (lf 131953475846196) (lf 7969849220534656024624) (lf 46732801122323)) (node (lf 12148170901) (lf 9371810779537410097204) (lf 12148170901) (lf 12148170901)) (node (lf 423388398255423514) (lf 8486529214475047567450) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3162443) (lf 8191264172823892541452) (lf 3162443) (lf 3162443))) (node (node (lf 4228128799) (lf 14630600794) (lf 8191327255104513048646) (lf 4228128799)) (node (lf 4362584112) (lf 125351037042742) (lf 4362584112) (lf 4362584112)) (node (lf 61029942616135) (lf 7969660047360073564168) (lf 61029942616135) (lf 61029942616135)) (node (lf 16644104312) (lf 1071938082557460500) (lf 16644104312) (lf 16644104312)))) (node (node (node (lf 4630618117) (lf 1008908580441292858) (lf 7305649331493499338784) (lf 4630618117)) (node (lf 11879637157) (lf 8043735265026314502172) (lf 11879637157) (lf 11879637157)) (node (lf 58829979607107) (lf 1144019866924679232) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023543) (lf 855785093397463048) (lf 2023543) (lf 2023543))) (node (node (lf 1187975) (lf 1144040758518464614) (lf 882806693175001126) (lf 1187975)) (node (lf 12819243183) (lf 918828889097732140) (lf 12819243183) (lf 12819243183)) (node (lf 48933972369429) (lf 1080989262411497544) (lf 48933972369429) (lf 48933972369429)) (node (lf 3178773) (lf 7969687071156861091852) (lf 3178773) (lf 3178773))) (node (node (lf 10256632915856606773254) (lf 105565599039546) (lf 999903583229689918) (lf 10256632915856606773254)) (node (lf 34638576050203) (lf 9371864822732938641460) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862875) (lf 1080987063388291168) (lf 140202833862875) (lf 140202833862875)) (node (lf 3187075) (lf 7453178241490100633620) (lf 3187075) (lf 3187075))) (node (node (lf 14966579351) (lf 131956831289446) (lf 14966579351) (lf 14966579351)) (node (lf 5033730115) (lf 1117009263874179126) (lf 5033730115) (lf 5033730115)) (node (lf 62129454243941) (lf 675614717875765256) (lf 62129454243941) (lf 62129454243941)) (node (lf 918820095219302428) (lf 828753600967917590) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 188423) (lf 1026926277485690944) (lf 101165808025632) (lf 188423)) (node (lf 1400875) (lf 1026906484061798428) (lf 1400875) (lf 1400875)) (node (lf 5167939596) (lf 8486511185782886891584) (lf 5167939596) (lf 5167939596)) (node (lf 66528440295513) (lf 7453367386077380771848) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 2214731789) (lf 125354795368476) (lf 7969885243834116915238) (lf 2214731789)) (node (lf 11879702701) (lf 9150593961442522431532) (lf 11879702701) (lf 11879702701)) (node (lf 6376071239) (lf 8855392030659290234956) (lf 6376071239) (lf 6376071239)) (node (lf 3211553) (lf 738667311682322444) (lf 3211553) (lf 3211553))) (node (node (lf 102815008776339) (lf 123158187999296) (lf 1071975470918910040) (lf 102815008776339)) (node (lf 1532085) (lf 9150593965840568942644) (lf 1532085) (lf 1532085)) (node (lf 6510280736) (lf 1117019159479009382) (lf 6510280736) (lf 6510280736)) (node (lf 12080734260) (lf 6494019607249497178132) (lf 12080734260) (lf 12080734260))) (node (node (lf 123708011454621) (lf 774704904928591900) (lf 123708011454621) (lf 123708011454621)) (node (lf 46734412161093) (lf 1117024657037197366) (lf 46734412161093) (lf 46734412161093)) (node (lf 60480320978986) (lf 6493974564656153624584) (lf 60480320978986) (lf 60480320978986)) (node (lf 864785695783780396) (lf 855766399552307222) (lf 864785695783780396) (lf 864785695783780396))))) (node (node (node (node (lf 548869) (lf 1035926879402246196) (lf 7453205266386399789082) (lf 548869)) (node (lf 15235113123) (lf 1008892084880850972) (lf 15235113123) (lf 15235113123)) (node (lf 1630279) (lf 8265096210403906191418) (lf 1630279) (lf 1630279)) (node (lf 1144046262788341966) (lf 6494001586253917896712) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1269899) (lf 1080980466318344203) (lf 7305658340891777351716) (lf 1269899)) (node (lf 26941055082509) (lf 94562832269356) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972615) (lf 1026932871938015304) (lf 14966972615) (lf 14966972615)) (node (lf 140204243140798) (lf 6124985642184786214924) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 10403094675) (lf 139649520484396) (lf 855777394668585002) (lf 10403094675)) (node (lf 3959840787) (lf 837768491569725492) (lf 3959840787) (lf 3959840787)) (node (lf 136354476007636) (lf 9371972926716181774420) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309873) (lf 101164465848332) (lf 3309873) (lf 3309873))) (node (node (lf 10805813403) (lf 136353133035596) (lf 7969885260326791331908) (lf 10805813403)) (node (lf 140200686117039) (lf 1080966172666970166) (lf 140200686117039) (lf 140200686117039)) (node (lf 57181383442500) (lf 7969624018563054534664) (lf 57181383442500) (lf 57181383442500)) (node (lf 15033524320) (lf 7305793440084505690132) (lf 15033524320) (lf 15033524320)))) (node (node (node (lf 1597579) (lf 123154631229494) (lf 999900282681540634) (lf 1597579)) (node (lf 15369281669) (lf 981870486714122268) (lf 15369281669) (lf 15369281669)) (node (lf 57729259986953) (lf 9150666026733141884986) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 7969759126551875895304) (lf 974899) (lf 974899))) (node (node (lf 6346382602072256233604) (lf 1144037459983581280) (lf 7969885242734605287460) (lf 6346382602072256233604)) (node (lf 3288719403) (lf 918828887084433452) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 119853881704520) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 6493929530858903093260) (lf 3326217) (lf 3326217))) (node (node (lf 10182981046450943836164) (lf 12885426230) (lf 7969876242132420296752) (lf 10182981046450943836164)) (node (lf 101716973625493) (lf 1008905279020531764) (lf 101716973625493) (lf 101716973625493)) (node (lf 122060489244874) (lf 1035947768177016922) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293515) (lf 5682272796012252938260) (lf 3293515) (lf 3293515))) (node (node (lf 6375596059) (lf 125359358771296) (lf 8781650087062056714310) (lf 6375596059)) (node (lf 12953575609) (lf 136347495497782) (lf 12953575609) (lf 12953575609)) (node (lf 61029808136231) (lf 5903633718300100444168) (lf 61029808136231) (lf 61029808136231)) (node (lf 17046683659) (lf 7010456384819777716246) (lf 17046683659) (lf 17046683659)))) (node (node (node (lf 10000343173) (lf 102263910383674) (lf 7305658338692754096160) (lf 10000343173)) (node (lf 11879637129) (lf 954848890023739420) (lf 11879637129) (lf 11879637129)) (node (lf 120410416455883) (lf 8043735284817523802176) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147447) (lf 972878683709308936) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 1117024658312331376) (lf 999900283486847014) (lf 1302667)) (node (lf 16040452267) (lf 8412670155297269645356) (lf 16040452267) (lf 16040452267)) (node (lf 48384216547348) (lf 1080990361923141704) (lf 48384216547348) (lf 48384216547348)) (node (lf 3162391) (lf 828750301761896460) (lf 3162391) (lf 3162391))) (node (node (lf 10604437638) (lf 119859250413626) (lf 972885284000301124) (lf 10604437638)) (node (lf 34088820228122) (lf 8486457135990288580660) (lf 34088820228122) (lf 34088820228122)) (node (lf 140202699612367) (lf 9372063005305799114848) (lf 140202699612367) (lf 140202699612367)) (node (lf 9328574471) (lf 828750302298767380) (lf 9328574471) (lf 9328574471))) (node (node (lf 35736342732817) (lf 16643981418) (lf 35736342732817) (lf 35736342732817)) (node (lf 14161584323) (lf 123152416636982) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 6125012661583527231496) (lf 62129454243913) (lf 62129454243913)) (node (lf 981870490002604060) (lf 7305703369191469744150) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1237127) (lf 105562445267008) (lf 8191210140623480274976) (lf 1237127)) (node (lf 58827831877675) (lf 9150620974244193681436) (lf 58827831877675) (lf 58827831877675)) (node (lf 13758931085) (lf 8486529200181396406336) (lf 13758931085) (lf 13758931085)) (node (lf 8121024600) (lf 7453376393276635529224) (lf 8121024600) (lf 8121024600))) (node (node (lf 3288604689) (lf 136349911810076) (lf 909818391173873702) (lf 3288604689)) (node (lf 12953460909) (lf 8855464070661142249516) (lf 12953460909) (lf 12953460909)) (node (lf 7986733127) (lf 8486529206778466173004) (lf 7986733127) (lf 7986733127)) (node (lf 3227941) (lf 7453232280287582666764) (lf 3227941) (lf 3227941))) (node (node (lf 6862900449933387776138) (lf 131954281152576) (lf 7305793463174249873470) (lf 6862900449933387776138)) (node (lf 1581229) (lf 8855464075059188760628) (lf 1581229) (lf 1581229)) (node (lf 15101272225) (lf 1117024657037197418) (lf 15101272225) (lf 15101272225)) (node (lf 12483354682) (lf 7010555462912068419604) (lf 12483354682) (lf 12483354682))) (node (node (lf 1008911880453079196) (lf 7084360458003596869660) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 55531042021381) (lf 7822284280641524072506) (lf 55531042021381) (lf 55531042021381)) (node (lf 1957999) (lf 7305631303900850290696) (lf 1957999) (lf 1957999)) (node (lf 1035922481624170540) (lf 882787997316579350) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 548899) (lf 1080962875944468532) (lf 7305649328194964455450) (lf 548899)) (node (lf 55528894341157) (lf 1116978477548355612) (lf 55528894341157) (lf 55528894341157)) (node (lf 6912811079) (lf 8486484160886587736122) (lf 6912811079) (lf 6912811079)) (node (lf 9372026984762097385646) (lf 7305658325498614562824) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 24740957921293) (lf 1035947770391609434) (lf 7453250307880231714852) (lf 24740957921293)) (node (lf 26391299260428) (lf 1026915279751790636) (lf 26391299260428) (lf 26391299260428)) (node (lf 16174932173) (lf 1117004865827602504) (lf 16174932173) (lf 16174932173)) (node (lf 3187075) (lf 7010429357724455305228) (lf 3187075) (lf 3187075))) (node (node (lf 12013723795) (lf 12080185396) (lf 7969885246033140170794) (lf 12013723795)) (node (lf 12550824083) (lf 7822284277342989189172) (lf 12550824083) (lf 12550824083)) (node (lf 16644833497) (lf 1080980466318524500) (lf 16644833497) (lf 16644833497)) (node (lf 3195205) (lf 8191210129628363997196) (lf 3195205) (lf 3195205))) (node (node (lf 88521223348365) (lf 126458065109076) (lf 909834883848290372) (lf 88521223348365)) (node (lf 864796144299262110) (lf 1008911876090232886) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 125909316706469) (lf 5534689829625983565832) (lf 125909316706469) (lf 125909316706469)) (node (lf 15436144742) (lf 7453376399873705295892) (lf 15436144742) (lf 15436144742)))) (node (node (node (lf 7158066364012550996100) (lf 131950724382774) (lf 7305793443383040573466) (lf 7158066364012550996100)) (node (lf 30239724199971) (lf 85769021095964) (lf 30239724199971) (lf 30239724199971)) (node (lf 57730333745161) (lf 954868679756546112) (lf 57730333745161) (lf 57730333745161)) (node (lf 64877763379250) (lf 828759097586614280) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 7527046286980775231620) (lf 1117018060974129252) (lf 999889284209819684) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 1026915279751938092) (lf 3154468903) (lf 3154468903)) (node (lf 680003) (lf 1026943867054456904) (lf 680003) (lf 680003)) (node (lf 3260685) (lf 675616916899020812) (lf 3260685) (lf 3260685))) (node (node (lf 117110136348821) (lf 14630469686) (lf 8781541988576371720240) (lf 117110136348821)) (node (lf 531458844581576742) (lf 1080962874132201524) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1826911) (lf 8486529217773582450784) (lf 1826911) (lf 1826911)) (node (lf 3318163) (lf 8191029990041315360788) (lf 3318163) (lf 3318163))) (node (node (lf 10805829787) (lf 136354475212896) (lf 1071967769371410506) (lf 10805829787)) (node (lf 106115691323553) (lf 1026932871938015286) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941383) (lf 6493929528659879837704) (lf 135805726941383) (lf 135805726941383)) (node (lf 810733704162213916) (lf 693636812966674454) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 11074117765) (lf 1116994971498381370) (lf 7010555469509138186272) (lf 11074117765)) (node (lf 12416491657) (lf 8486484144393913319452) (lf 12416491657) (lf 12416491657)) (node (lf 981897982156300426) (lf 954868681233039424) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974951) (lf 7231979435594699227144) (lf 974951) (lf 974951))) (node (node (lf 1433735) (lf 10469425180) (lf 7969849215037097885734) (lf 1433735)) (node (lf 1450033) (lf 9150539918246993887276) (lf 1450033) (lf 1450033)) (node (lf 119311307530389) (lf 136347495776328) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293463) (lf 7453205258689818394636) (lf 3293463) (lf 3293463))) (node (node (lf 85232590831888008332066826) (lf 12483117114) (lf 972886383511928902) (lf 85232590831888008332066826)) (node (lf 12819325083) (lf 8412697181293080428596) (lf 12819325083) (lf 12819325083)) (node (lf 1144037465621479582) (lf 9371981942711529554020) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 10469212167) (lf 7453205263087864905748) (lf 10469212167) (lf 10469212167))) (node (node (lf 10625612834976808796176) (lf 139654620758136) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235342531) (lf 1035953265466703926) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738633) (lf 7010456377123196321800) (lf 66527500738633) (lf 66527500738633)) (node (lf 85770967531548) (lf 909828289865531414) (lf 85770967531548) (lf 85770967531548)))) (node (node (node (lf 1188959098322862084) (lf 116557292929096) (lf 7969876233336327274528) (lf 1188959098322862084)) (node (lf 90068884478223274941366282) (lf 9372062967922403770396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 9371972915721065496640) (lf 6375989323) (lf 6375989323)) (node (lf 136905708208312) (lf 8781541966586139164680) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1187981) (lf 102266124582956) (lf 999890383721447462) (lf 1187981)) (node (lf 12953460881) (lf 1116987273641803820) (lf 12953460881) (lf 12953460881)) (node (lf 1777753) (lf 9371972922318135263308) (lf 1777753) (lf 1777753)) (node (lf 3260711) (lf 7305676342096147333132) (lf 3260711) (lf 3260711))) (node (node (lf 8043618172539877081226) (lf 14227767368) (lf 7969885257028256448574) (lf 8043618172539877081226)) (node (lf 1417373) (lf 8855473082258443518004) (lf 1417373) (lf 1417373)) (node (lf 7181475939) (lf 5534653800828964536328) (lf 7181475939) (lf 7181475939)) (node (lf 12886040640) (lf 792714905257377812) (lf 12886040640) (lf 12886040640))) (node (node (lf 1335331) (lf 8264952078723155656732) (lf 1335331) (lf 1335331)) (node (lf 117111747289283) (lf 9150449853951027707962) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826572574823) (lf 720650714149552136) (lf 69826572574823) (lf 69826572574823)) (node (lf 1116987274916986924) (lf 891795196571336726) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 1204357) (lf 1144013269854748683) (lf 828755800259641370) (lf 1204357)) (node (lf 12148056227) (lf 9371783744745506291740) (lf 12148056227) (lf 12148056227)) (node (lf 126457193447558) (lf 9371954898024021098554) (lf 126457193447558) (lf 126457193447558)) (node (lf 7584202856) (lf 747672311913824264) (lf 7584202856) (lf 7584202856))) (node (node (lf 42334217805837) (lf 1080983766665396314) (lf 7305703376888051138596) (lf 42334217805837)) (node (lf 11611234469) (lf 7084387488397454164012) (lf 11611234469) (lf 11611234469)) (node (lf 16174915729) (lf 1035944469373550664) (lf 16174915729) (lf 16174915729)) (node (lf 3260675) (lf 7969660049559096819724) (lf 3260675) (lf 3260675))) (node (node (lf 7748434236364146507923) (lf 123157382692916) (lf 909820590197129258) (lf 7748434236364146507923)) (node (lf 3557179412) (lf 8486367063997741006900) (lf 3557179412) (lf 3557179412)) (node (lf 51683154083914) (lf 9372026969911710318676) (lf 51683154083914) (lf 51683154083914)) (node (lf 3211591) (lf 7453376395475658784780) (lf 3211591) (lf 3211591))) (node (node (lf 720662262378037388) (lf 139652204838996) (lf 7969903275824812474438) (lf 720662262378037388)) (node (lf 1144019871287591070) (lf 112155286896694) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 125909249589412) (lf 828743704423596040) (lf 125909249589412) (lf 125909249589412)) (node (lf 16107233392) (lf 7969903248337021779988) (lf 16107233392) (lf 16107233392)))) (node (node (node (lf 2483101701) (lf 864793392365174842) (lf 7969885237237047148570) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 8486421093999130017820) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829174317131) (lf 1035933474257174592) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859795) (lf 7969786148149640167432) (lf 1859795) (lf 1859795))) (node (node (lf 647199) (lf 1080990363466727526) (lf 828759099599880230) (lf 647199)) (node (lf 7449468967) (lf 1116987273641525292) (lf 7449468967) (lf 7449468967)) (node (lf 14698569923) (lf 1117015860944044104) (lf 14698569923) (lf 14698569923)) (node (lf 3244303) (lf 7010456379322219577356) (lf 3244303) (lf 3244303))) (node (node (lf 954862087519248530) (lf 868406) (lf 882809992917844030) (lf 954862087519248530)) (node (lf 16711622837) (lf 8412634130898297126964) (lf 16711622837) (lf 16711622837)) (node (lf 6376087631) (lf 1035951066711900256) (lf 6376087631) (lf 6376087631)) (node (lf 3285391) (lf 828747003763834900) (lf 3285391) (lf 3285391))) (node (node (lf 10671579287) (lf 131956697071716) (lf 10671579287) (lf 10671579287)) (node (lf 106115288670369) (lf 1026937269984591926) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846502) (lf 7305586267904576503816) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 864776894657298443) (lf 720658410730946582) (lf 864776894657298443) (lf 864776894657298443)))) (node (node (node (lf 13221798021) (lf 105562444988480) (lf 855785095008075808) (lf 13221798021)) (node (lf 96768164659336) (lf 8486511165991677591580) (lf 96768164659336) (lf 96768164659336)) (node (lf 42336231399437) (lf 8486484164185122619456) (lf 42336231399437) (lf 42336231399437)) (node (lf 16712130791) (lf 8191210127429340741640) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695919) (lf 112160655638556) (lf 7305793449980110340134) (lf 1695919)) (node (lf 62126769446929) (lf 9150566939844758159404) (lf 62126769446929) (lf 62126769446929)) (node (lf 118761551708308) (lf 1144050653250650184) (lf 118761551708308) (lf 118761551708308)) (node (lf 3277083) (lf 828752500785184780) (lf 3277083) (lf 3277083))) (node (node (lf 120407194837147) (lf 12885491776) (lf 972888582535184458) (lf 120407194837147)) (node (lf 105015911276699) (lf 9371927873127721943092) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 9150666049822886068324) (lf 53332690018337) (lf 53332690018337)) (node (lf 11543830572) (lf 828753600833699860) (lf 11543830572) (lf 11543830572))) (node (node (lf 10625756967207516209168) (lf 7527046286976412385308) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 1613893) (lf 1144039658134208566) (lf 1613893) (lf 1613893)) (node (lf 13282196226605860044872) (lf 7969687068957837836296) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 1144000075715018763) (lf 1071957876451164182) (lf 1144000075715018763) (lf 1144000075715018763)))) (node (node (node (lf 1188989885118226438) (lf 126452897726536) (lf 7969885240535582031904) (lf 1188989885118226438)) (node (lf 783720904639398026) (lf 7822230229749414133804) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449862223) (lf 1080969471202246720) (lf 7449862223) (lf 7449862223)) (node (lf 69826908110942) (lf 972852293282758664) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 11879587985) (lf 116559775957036) (lf 792726999885283370) (lf 11879587985)) (node (lf 8855301943827497320592) (lf 98960878780468) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6510288969) (lf 9150566961834990714964) (lf 6510288969) (lf 6510288969)) (node (lf 3195179) (lf 7010555458514021908492) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 15435874376) (lf 7969903271426765963326) (lf 15944730714125)) (node (lf 35738356244511) (lf 9150666023434607001652) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789635) (lf 6124949611188743929864) (lf 15369789635) (lf 15369789635)) (node (lf 13691347020) (lf 891813891221798932) (lf 13691347020) (lf 13691347020))) (node (node (lf 11208532131) (lf 8855247889082935050268) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289221) (lf 1008908577555415098) (lf 117111747289221) (lf 117111747289221)) (node (lf 110621361578709332299202606) (lf 828752500516749320) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 864790088797028363) (lf 972859989864153110) (lf 864790088797028363) (lf 864790088797028363)))))) (node (node (node (node (node (lf 90117) (lf 981883684142137396) (lf 7010483408616565243930) (lf 90117)) (node (lf 12013854883) (lf 85766739247132) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878448541828) (lf 1116994970222919738) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 140203907735727) (lf 8191093033839028895752) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 352267) (lf 1008922873824018516) (lf 972865487422292000) (lf 352267)) (node (lf 26941055131685) (lf 9371756731943835041836) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 954875276826345544) (lf 13893198023) (lf 13893198023)) (node (lf 140203773386943) (lf 5682263784414951669772) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1812111379) (lf 11543593004) (lf 7305766430581369323562) (lf 1812111379)) (node (lf 3959873587) (lf 1035926877187260468) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 1026937270387376212) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211569) (lf 855785093665898508) (lf 3211569) (lf 3211569))) (node (node (lf 17594132365324) (lf 116561923440716) (lf 8781650082664010203198) (lf 17594132365324)) (node (lf 96111964126363120197550110) (lf 1008908577555300406) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 7231754255613330292744) (lf 1876069) (lf 1876069)) (node (lf 14630871130) (lf 8191210134026410508308) (lf 14630871130) (lf 14630871130)))) (node (node (node (lf 1597575) (lf 112159514787894) (lf 792718203792261146) (lf 1597575)) (node (lf 15369347237) (lf 9371810766343270563868) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 8855473085556978401338) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175186096) (lf 7231889363602151653384) (lf 16175186096) (lf 16175186096))) (node (node (lf 81000834017453136196747268) (lf 1035951068658057312) (lf 855774096133701668) (lf 81000834017453136196747268)) (node (lf 11611185293) (lf 864785693569187884) (lf 11611185293) (lf 11611185293)) (node (lf 1080987069697327248) (lf 1008926169741606984) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 3227913) (lf 5903633720499123699724) (lf 3227913) (lf 3227913))) (node (node (lf 46731190509573) (lf 136351522422836) (lf 8191210149419573297200) (lf 46731190509573)) (node (lf 99517816152213) (lf 918833285130944564) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066955) (lf 1026940568922259546) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195211) (lf 909804097522712588) (lf 3195211) (lf 3195211))) (node (node (lf 6375612447) (lf 131956025983066) (lf 972886378143219782) (lf 6375612447)) (node (lf 4362584096) (lf 126450682888246) (lf 4362584096) (lf 4362584096)) (node (lf 61029942616103) (lf 8191020976244990836744) (lf 61029942616103) (lf 61029942616103)) (node (lf 16643981323) (lf 5903651740395191353366) (lf 16643981323) (lf 16643981323)))) (node (node (node (lf 2483200005) (lf 1026922976333217803) (lf 738678306798600224) (lf 2483200005)) (node (lf 12416508069) (lf 8265096193911231774748) (lf 12416508069) (lf 12416508069)) (node (lf 99739700883462732043010058) (lf 7822338327135587500096) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8523817079) (lf 882806691161735176) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302673) (lf 131950724382826) (lf 891813892429758502) (lf 1302673)) (node (lf 16040468655) (lf 9150503889449974857772) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 1117018059967332424) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195157) (lf 693631315408535564) (lf 3195157) (lf 3195157))) (node (node (lf 86871553228934) (lf 12482838586) (lf 104465953521726) (lf 86871553228934)) (node (lf 32439015923739) (lf 8043735278220454035508) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195679) (lf 1117015860944126048) (lf 123710025195679) (lf 123710025195679)) (node (lf 3219847) (lf 7969687075554907602964) (lf 3219847) (lf 3219847))) (node (node (lf 14966841503) (lf 136354877866086) (lf 14966841503) (lf 14966841503)) (node (lf 5033746499) (lf 1144030862041055286) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 8781325793804024987656) (lf 66527500755045) (lf 66527500755045)) (node (lf 954848891969896476) (lf 7305658333195195957270) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 319495) (lf 1035933476472012864) (lf 7231979448788838760480) (lf 319495)) (node (lf 25841543503907) (lf 9150611967044938924060) (lf 25841543503907) (lf 25841543503907)) (node (lf 13758980293) (lf 1008911876761583680) (lf 13758980293) (lf 13758980293)) (node (lf 66528373178456) (lf 7969876220142187741192) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 3288473613) (lf 126454307012636) (lf 8191246172719034187814) (lf 3288473613)) (node (lf 132503030849709) (lf 9371954890327439704108) (lf 132503030849709) (lf 132503030849709)) (node (lf 6376071191) (lf 9150539935839179931724) (lf 6376071191) (lf 6376071191)) (node (lf 3244321) (lf 6272640659568023879692) (lf 3244321) (lf 3244321))) (node (node (lf 120407194820755) (lf 125357211287616) (lf 122058139566174) (lf 120407194820755)) (node (lf 1532077) (lf 9371954894725486215220) (lf 1532077) (lf 1532077)) (node (lf 15101321433) (lf 9150666050922397696102) (lf 15101321433) (lf 15101321433)) (node (lf 1105974) (lf 828755799856988180) (lf 1105974) (lf 1105974))) (node (node (lf 123708011454609) (lf 9150359765465805717532) (lf 123708011454609) (lf 123708011454609)) (node (lf 55530505183301) (lf 1144046255204073526) (lf 55530505183301) (lf 55530505183301)) (node (lf 60480320782378) (lf 828750301493461000) (lf 60480320782378) (lf 60480320782378)) (node (lf 94567328710700) (lf 7305793441184017317910) (lf 94567328710700) (lf 94567328710700))))) (node (node (node (node (lf 286731) (lf 1035926879670681652) (lf 7969714100451206758426) (lf 286731)) (node (lf 8338730055520019054755) (lf 1026906483658768412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4899528771) (lf 8855392020763685584954) (lf 4899528771) (lf 4899528771)) (node (lf 1144046262788341934) (lf 828753600028393480) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1400971) (lf 1117009265149542484) (lf 828755800930730020) (lf 1400971)) (node (lf 26391299309604) (lf 954857684640120876) (lf 26391299309604) (lf 26391299309604)) (node (lf 16040714439) (lf 1035940071326974024) (lf 16040714439) (lf 16040714439)) (node (lf 140203706269886) (lf 6272559594774731063308) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 12013707411) (lf 12080037940) (lf 8781505956480817807402) (lf 12013707411)) (node (lf 12148170915) (lf 8043618184630142189620) (lf 12148170915) (lf 12148170915)) (node (lf 15034163412) (lf 1035944469642133588) (lf 15034163412) (lf 15034163412)) (node (lf 3162431) (lf 7305766414088694906892) (lf 3162431) (lf 3162431))) (node (node (lf 86322065875085) (lf 119860995244116) (lf 8191246189211708604484) (lf 86322065875085)) (node (lf 140200686117023) (lf 1116994970222805046) (lf 140200686117023) (lf 140200686117023)) (node (lf 57181383442468) (lf 8190984947447971807240) (lf 57181383442468) (lf 57181383442468)) (node (lf 15301927012) (lf 7453367392674450538516) (lf 15301927012) (lf 15301927012)))) (node (node (node (lf 1335443) (lf 126452897726518) (lf 7305766421785276301338) (lf 1335443)) (node (lf 125905692565637) (lf 1008892084880998428) (lf 125905692565637) (lf 125905692565637)) (node (lf 57730333745221) (lf 9372026955618059157562) (lf 57730333745221) (lf 57730333745221)) (node (lf 811091) (lf 8191120055436793167880) (lf 811091) (lf 811091))) (node (node (lf 7526974222789667537028) (lf 1035953267681312868) (lf 8191246171619522560036) (lf 7526974222789667537028)) (node (lf 3288719399) (lf 954857684640268332) (lf 3288719399) (lf 3288719399)) (node (lf 696403) (lf 1080983764853276744) (lf 696403) (lf 696403)) (node (lf 3178765) (lf 828744804203675660) (lf 3178765) (lf 3178765))) (node (node (lf 117108525670547) (lf 589878) (lf 7969885249331675054128) (lf 117108525670547)) (node (lf 12148056213) (lf 1026919677798449204) (lf 12148056213) (lf 12148056213)) (node (lf 122060489244826) (lf 9371981937213971415130) (lf 122060489244826) (lf 122060489244826)) (node (lf 3342667) (lf 7010438369321756573716) (lf 3342667) (lf 3342667))) (node (node (lf 4228112407) (lf 126458870415456) (lf 1071965570348154950) (lf 4228112407)) (node (lf 12953575585) (lf 139646433034294) (lf 12953575585) (lf 12953575585)) (node (lf 4353927054535982596166) (lf 6051207670890045292552) (lf 4353927054535982596166) (lf 4353927054535982596166)) (node (lf 17046790270) (lf 7305604289999667413014) (lf 17046790270) (lf 17046790270)))) (node (node (node (lf 11074084997) (lf 1080966172666970123) (lf 747685506053357600) (lf 11074084997)) (node (lf 12416508041) (lf 9150539909450900865052) (lf 12416508041) (lf 12416508041)) (node (lf 120410282221763) (lf 8265096213702441074752) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800679) (lf 999900281473581064) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433739) (lf 1144050654123114616) (lf 101166210678822) (lf 1433739)) (node (lf 12819226791) (lf 8486457131592242069548) (lf 12819226791) (lf 12819226791)) (node (lf 46734747664404) (lf 1117019159478976584) (lf 46734747664404) (lf 46734747664404)) (node (lf 3211543) (lf 7010483400919983849484) (lf 3211543) (lf 3211543))) (node (node (lf 1269787) (lf 123157785346106) (lf 107764488405060) (lf 1269787)) (node (lf 32438948806682) (lf 954862084163272756) (lf 32438948806682) (lf 32438948806682)) (node (lf 140202699612319) (lf 1035953265735155812) (lf 140202699612319) (lf 140202699612319)) (node (lf 123154362793995) (lf 7010483405318030360596) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 53328528777233) (lf 17046683754) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235326147) (lf 1080987063388209206) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755017) (lf 6272586614173472079880) (lf 66527500755017) (lf 66527500755017)) (node (lf 1008892087766876188) (lf 7969786155846221561878) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 1368199) (lf 1116998270033264704) (lf 855771897110446112) (lf 1368199)) (node (lf 58827831894059) (lf 9371981903129110954012) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713499443340) (lf 1026926275271098432) (lf 112713499443340) (lf 112713499443340)) (node (lf 136905775325369) (lf 7969885227341442498568) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 9731940489) (lf 139648446742556) (lf 8781559997477323096102) (lf 9731940489)) (node (lf 11879686289) (lf 9150611975841031946284) (lf 11879686289) (lf 11879686289)) (node (lf 6375923735) (lf 1026932872340865100) (lf 6375923735) (lf 6375923735)) (node (lf 3162407) (lf 7969741114352389636108) (lf 3162407) (lf 3162407))) (node (node (lf 8043492070650799079562) (lf 136352327729216) (lf 7969876249829001691198) (lf 8043492070650799079562)) (node (lf 1581213) (lf 9150611980239078457396) (lf 1581213) (lf 1581213)) (node (lf 123709958062240) (lf 1144050653250650218) (lf 123709958062240) (lf 123709958062240)) (node (lf 12482723851) (lf 7305703368091958116372) (lf 12482723851) (lf 12482723851))) (node (node (lf 8265006124671624773776) (lf 810733699665920028) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 97926090784102505085681668) (lf 8265006138411358617658) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129856929895) (lf 7453205256490795139080) (lf 62129856929895) (lf 62129856929895)) (node (lf 94567328989228) (lf 7453376400973216923670) (lf 94567328989228) (lf 94567328989228))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991672695062580) (lf 828753601236353050) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 1144000075715231772) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217785703672605851654) (lf 9150566947541339553850) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1144045712428351662) (lf 7453232278088559411208) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 42334217707533) (lf 119853881704459) (lf 765702103586127908) (lf 42334217707533)) (node (lf 97318390292645) (lf 1035922479140749356) (lf 97318390292645) (lf 97318390292645)) (node (lf 16175079631) (lf 981901273039798344) (lf 16175079631) (lf 16175079631)) (node (lf 3195139) (lf 7231790286609372577804) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 112162266251316) (lf 8191246174918057443370) (lf 14161207443)) (node (lf 837768498751226002) (lf 8043645206227906461748) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136354476007636) (lf 1117009263874359380) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227973) (lf 855760901994168332) (lf 3227973) (lf 3227973))) (node (node (lf 10805813397) (lf 14227947604) (lf 972885278631592004) (lf 10805813397)) (node (lf 1144019871287689390) (lf 1026926274868150326) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15369781444) (lf 5682263782215928414216) (lf 15369781444) (lf 15369781444)) (node (lf 15435874315) (lf 7969885233938512265236) (lf 15435874315) (lf 15435874315)))) (node (node (node (lf 1089541) (lf 136348770959414) (lf 7969876230037792391194) (lf 1089541)) (node (lf 56628540203047) (lf 1116978477548503068) (lf 56628540203047) (lf 56628540203047)) (node (lf 396356904081195016) (lf 981890277923422272) (lf 396356904081195016) (lf 396356904081195016)) (node (lf 2023651) (lf 7010555456314998652936) (lf 2023651) (lf 2023651))) (node (node (lf 253969) (lf 1117018061242564708) (lf 828755801064947750) (lf 253969)) (node (lf 4228243499) (lf 1035922479140896812) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 1035951066443415624) (lf 14698586323) (lf 14698586323)) (node (lf 3293453) (lf 6125012663782550487052) (lf 3293453) (lf 3293453))) (node (node (lf 117110136283269) (lf 15033172022) (lf 909823888732012592) (lf 117110136283269)) (node (lf 531458844581576726) (lf 1116991671688036404) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6510338139) (lf 1026943867457142880) (lf 6510338139) (lf 6510338139)) (node (lf 3228009) (lf 675621314945531924) (lf 3228009) (lf 3228009))) (node (node (lf 10805829783) (lf 139653010145376) (lf 999917871512141912) (lf 10805829783)) (node (lf 12953526449) (lf 112157300195382) (lf 12953526449) (lf 12953526449)) (node (lf 135805726941351) (lf 828744803935240200) (lf 135805726941351) (lf 135805726941351)) (node (lf 85771235541020) (lf 828750302432985110) (lf 85771235541020) (lf 85771235541020)))) (node (node (node (lf 13221601413) (lf 1144016568389681163) (lf 7305703374689027883040) (lf 13221601413)) (node (lf 12416589961) (lf 981870487788011548) (lf 12416589961) (lf 12416589961)) (node (lf 981896882577490058) (lf 8855392024062220468288) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7986798647) (lf 7305766411889671651336) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695879) (lf 102265050841116) (lf 8191210143922015158310) (lf 1695879)) (node (lf 35737416622125) (lf 9371900847131911159852) (lf 35737416622125) (lf 35737416622125)) (node (lf 117112149942421) (lf 139646433312840) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162395) (lf 7969714092754625363980) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897477251082) (lf 131953878499386) (lf 999907981276201030) (lf 85232590957989897477251082)) (node (lf 12550824091) (lf 8486484157588052852788) (lf 12550824091) (lf 12550824091)) (node (lf 1144037465621381278) (lf 1080989262411546724) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 10470088732) (lf 7969714097152671875092) (lf 10470088732) (lf 10470088732))) (node (node (lf 10625756950164884652048) (lf 6641602571436743295004) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 125351439925302) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642313) (lf 7231817306008113594376) (lf 66528037642313) (lf 66528037642313)) (node (lf 85771235967004) (lf 972878684648833046) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 9740205138888510980100) (lf 116557561364552) (lf 8191237162221244547104) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 810742494550982700) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 8855473088855513284672) (lf 7449731147) (lf 7449731147)) (node (lf 16711876792) (lf 8191264170624869285896) (lf 16711876792) (lf 16711876792))) (node (node (lf 10805715081) (lf 105564659515436) (lf 828759099868315690) (lf 10805715081)) (node (lf 16174817457) (lf 1144008871808679980) (lf 16174817457) (lf 16174817457)) (node (lf 6510288981) (lf 1117004865827848268) (lf 6510288981) (lf 6510288981)) (node (lf 3309863) (lf 7453250294686092181516) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 14630469704) (lf 8191246185913173721150) (lf 1286173)) (node (lf 864793395117523100) (lf 9150620987438333214772) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 6778806339) (lf 5682227753418909384712) (lf 6778806339) (lf 6778806339)) (node (lf 1105992) (lf 8781442893991406600212) (lf 1105992) (lf 1105992))) (node (node (lf 2617548835) (lf 8412526031313100505116) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311491) (lf 918836583665827898) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438324327) (lf 6125057697579801018376) (lf 69826438324327) (lf 69826438324327)) (node (lf 98965375074356) (lf 8781541974282720559126) (lf 98965375074356) (lf 98965375074356))))) (node (node (node (node (lf 1335429) (lf 102263909990454) (lf 7305676349792728727578) (lf 1335429)) (node (lf 15369281699) (lf 864776895194464284) (lf 15369281699) (lf 15369281699)) (node (lf 126457663250566) (lf 8486529196882861523002) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129789796400) (lf 8781397851398063046664) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 80999653353768227677749252) (lf 1117012563684425818) (lf 7453277329477995986980) (lf 80999653353768227677749252)) (node (lf 11611234445) (lf 9150422824656682041388) (lf 11611234445) (lf 11611234445)) (node (lf 16175079569) (lf 116555346772040) (lf 16175079569) (lf 16175079569)) (node (lf 3293443) (lf 8191020978444014092300) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 125356405981236) (lf 972870984980430890) (lf 1220629)) (node (lf 29140413874196) (lf 864790091615698996) (lf 29140413874196) (lf 29140413874196)) (node (lf 51683154083866) (lf 9372062998708729348180) (lf 51683154083866) (lf 51683154083866)) (node (lf 3227975) (lf 7969885229540465754124) (lf 3227975) (lf 3227975))) (node (node (lf 1302559) (lf 123159932829786) (lf 8191264204709729747014) (lf 1302559)) (node (lf 1144019321196232862) (lf 116553870278710) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15369535652) (lf 7010429355525432049672) (lf 15369535652) (lf 15369535652)) (node (lf 16107044875) (lf 909808495569223700) (lf 16107044875) (lf 16107044875)))) (node (node (node (lf 4630585349) (lf 102259413696523) (lf 891797395594592282) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 918820093004709916) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 50032947060803) (lf 105560230395968) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859763) (lf 8191147077034557440008) (lf 1859763) (lf 1859763))) (node (node (lf 647215) (lf 1080990363735162982) (lf 7969786164642314584102) (lf 647215)) (node (lf 7449600047) (lf 1144008871808401452) (lf 7449600047) (lf 7449600047)) (node (lf 14698569875) (lf 1144037459110920264) (lf 14698569875) (lf 14698569875)) (node (lf 3260687) (lf 7231817308207136849932) (lf 3260687) (lf 3260687))) (node (node (lf 954862087049461892) (lf 16107044918) (lf 891817192172601406) (lf 954862087049461892)) (node (lf 16711688377) (lf 8486421107193269551156) (lf 16711688377) (lf 16711688377)) (node (lf 8523604059) (lf 8855473106447699329120) (lf 8523604059) (lf 8523604059)) (node (lf 3309935) (lf 7010456383720266088468) (lf 3309935) (lf 3309935))) (node (node (lf 12819095707) (lf 136354743648356) (lf 12819095707) (lf 12819095707)) (node (lf 869299194036617376) (lf 1035944469373550646) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1071983720075411622) (lf 7453160220494521352200) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 864776899690758172) (lf 6272631657866327261206) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 7231862348606289805445) (lf 918839886428602432) (lf 891813892027105312) (lf 7231862348606289805445)) (node (lf 101166211170440) (lf 1008892085552283676) (lf 101166211170440) (lf 101166211170440)) (node (lf 5167988804) (lf 981890278997311552) (lf 5167988804) (lf 5167988804)) (node (lf 17114783975) (lf 855758702970912776) (lf 17114783975) (lf 17114783975))) (node (node (lf 7600842271574581133446) (lf 116558702215196) (lf 7969876236634862157862) (lf 7600842271574581133446)) (node (lf 11215908654132681342992) (lf 8412724198492798189612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 972894631594852500) (lf 8412670172889455689804) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3293467) (lf 7010501415318493364236) (lf 3293467) (lf 3293467))) (node (node (lf 102814874558611) (lf 112163071557696) (lf 111063023288394) (lf 102814874558611)) (node (lf 105015911211163) (lf 8412724202890844700724) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510329944) (lf 9372026978707803340900) (lf 6510329944) (lf 6510329944)) (node (lf 11543085067) (lf 7305658332095684329492) (lf 11543085067) (lf 11543085067))) (node (node (lf 123705863954589) (lf 7822194192156302082076) (lf 123705863954589) (lf 123705863954589)) (node (lf 42336097181763) (lf 1117019159478976566) (lf 42336097181763) (lf 42336097181763)) (node (lf 13282196226605860028488) (lf 8191047997842755108872) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 810742500255236140) (lf 7305766419586253045782) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 79174032212100) (lf 136348502523976) (lf 8191246169420499304480) (lf 79174032212100)) (node (lf 837765199746654346) (lf 8412526040109193527340) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1695947) (lf 1116998268758081600) (lf 1695947) (lf 1695947)) (node (lf 69826908110910) (lf 8781623031379431981064) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 1319057) (lf 119858310889516) (lf 855785095679164458) (lf 1319057)) (node (lf 1466419) (lf 954862082686631988) (lf 1466419) (lf 1466419)) (node (lf 8120967257) (lf 8412724220483030745172) (lf 8120967257) (lf 8120967257)) (node (lf 3244331) (lf 7305703363693911605260) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 868424) (lf 909831585313407038) (lf 18143888187405)) (node (lf 69823350956091) (lf 9372062981116543303732) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369789603) (lf 6272523563778688778248) (lf 15369789603) (lf 15369789603)) (node (lf 14228185172) (lf 972878684514615316) (lf 14228185172) (lf 14228185172))) (node (node (lf 11476967587) (lf 9150395794262824747036) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 1026922976333332538) (lf 125907840311429) (lf 125907840311429)) (node (lf 140203907735783) (lf 7010501413119470108680) (lf 140203907735783) (lf 140203907735783)) (node (lf 864790093830291508) (lf 999881587628425238) (lf 864790093830291508) (lf 864790093830291508)))))) (node (node (node (node (node (lf 155653) (lf 1008905281637974068) (lf 7231844337501482516506) (lf 155653)) (node (lf 15235080355) (lf 918820090991263772) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276495052932) (lf 1144016568389795898) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140203773452495) (lf 8781388844198808289288) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 614411) (lf 1026937269984591883) (lf 999887085186564128) (lf 614411)) (node (lf 26941055131661) (lf 837764092583657516) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 981896874993221704) (lf 14966972619) (lf 14966972619)) (node (lf 140204243271902) (lf 5903624713299868942348) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1812127763) (lf 131952938975276) (lf 7453340383171314171946) (lf 1812127763)) (node (lf 3691405347) (lf 98963160481844) (lf 3691405347) (lf 3691405347)) (node (lf 66526963769417) (lf 8855464092651374805076) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244337) (lf 891813890684928012) (lf 3244337) (lf 3244337))) (node (node (lf 88521223397525) (lf 119860458373196) (lf 1071961172301643838) (lf 88521223397525)) (node (lf 96114251527134608856825886) (lf 1026922976333217846) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 57731139264581) (lf 7305541231908302716936) (lf 57731139264581) (lf 57731139264581)) (node (lf 15033491552) (lf 855765300040679444) (lf 15033491552) (lf 15033491552)))) (node (node (node (lf 1204363) (lf 116557561364534) (lf 891813891624452122) (lf 1204363)) (node (lf 12148056197) (lf 918820090991411228) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745223) (lf 9371981919621785370682) (lf 57730333745223) (lf 57730333745223)) (node (lf 974947) (lf 7305676339897124077576) (lf 974947) (lf 974947))) (node (node (lf 112710479093893) (lf 1117015861950873696) (lf 7305793448880598712356) (lf 112710479093893)) (node (lf 792728653582860428) (lf 9150449846254446313516) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 131956429406352) (lf 1026940568519524424) (lf 131956429406352) (lf 131956429406352)) (node (lf 3260681) (lf 6051207673089068548108) (lf 3260681) (lf 3260681))) (node (node (lf 46732801187861) (lf 139650057355316) (lf 855780693203468336) (lf 46732801187861)) (node (lf 12416622757) (lf 954862082686779444) (lf 12416622757) (lf 12416622757)) (node (lf 122610245066907) (lf 9150612001129799385178) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244363) (lf 972854492306014220) (lf 3244363) (lf 3244363))) (node (node (lf 2080595991) (lf 136354072559706) (lf 8781623065464292442182) (lf 2080595991)) (node (lf 35738289045536) (lf 7114129462) (lf 35738289045536) (lf 35738289045536)) (node (lf 57731273252903) (lf 666607518621007880) (lf 57731273252903) (lf 57731273252903)) (node (lf 16644137080) (lf 6272586621870053474326) (lf 16644137080) (lf 16644137080)))) (node (node (node (lf 4630683653) (lf 1035930178205564986) (lf 6272640670563140157472) (lf 4630683653)) (node (lf 11208532105) (lf 8412670146501176623132) (lf 11208532105) (lf 11208532105)) (node (lf 99740291179273090748661770) (lf 918839884214009920) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147495) (lf 891813890416492552) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433745) (lf 136348770959466) (lf 909828290939273254) (lf 1433745)) (node (lf 11745452199) (lf 9371864818334892130348) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 1144039658134208584) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227925) (lf 6125039685380314759180) (lf 3227925) (lf 3227925))) (node (node (lf 86871553228934) (lf 112162668904506) (lf 1071961177267748926) (lf 86871553228934)) (node (lf 34088820293674) (lf 8265096207105371308084) (lf 34088820293674) (lf 34088820293674)) (node (lf 140202833862863) (lf 1144037459111002208) (lf 140202833862863) (lf 140202833862863)) (node (lf 1105931) (lf 693635713455046676) (lf 1105931) (lf 1105931))) (node (node (lf 8191210140627843104918) (lf 139653412798566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13356277955) (lf 119853881704502) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 5903651732698609958920) (lf 57731273498697) (lf 57731273498697)) (node (lf 954848892238331932) (lf 6494019608349008805910) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 581639) (lf 1035933476740448320) (lf 7305766425083811184672) (lf 581639)) (node (lf 32438747504683) (lf 9371972895929856196636) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758980237) (lf 9150593972437638709312) (lf 13758980237) (lf 13758980237)) (node (lf 8121139304) (lf 8191237149027105013768) (lf 8121139304) (lf 8121139304))) (node (node (lf 2214731785) (lf 10469851164) (lf 891803992664358950) (lf 2214731785)) (node (lf 16174686383) (lf 8486529189186280128556) (lf 16174686383) (lf 16174686383)) (node (lf 5973270551) (lf 9371900864724097204300) (lf 5973270551) (lf 5973270551)) (node (lf 3277089) (lf 828753600296828940) (lf 3277089) (lf 3277089))) (node (node (lf 120409073901723) (lf 126456722931776) (lf 1071978769453793374) (lf 120409073901723)) (node (lf 1532061) (lf 8486529193584326639668) (lf 1532061) (lf 1532061)) (node (lf 123710025179297) (lf 9372026979807314968678) (lf 123710025179297) (lf 123710025179297)) (node (lf 442379) (lf 7305676346494193844244) (lf 442379) (lf 442379))) (node (node (lf 864779649745649808) (lf 9371720694350722990108) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042054213) (lf 1144050653250650166) (lf 55531042054213) (lf 55531042054213)) (node (lf 58830449360938) (lf 7010483398720960593928) (lf 58830449360938) (lf 58830449360938)) (node (lf 981879286095626284) (lf 7969876227838769135638) (lf 981879286095626284) (lf 981879286095626284))))) (node (node (node (node (lf 548875) (lf 98965107064884) (lf 720660609754202138) (lf 548875)) (node (lf 1351717) (lf 1035913683047727132) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 9150539925943575281722) (lf 5302198343) (lf 5302198343)) (node (lf 1080995317645164718) (lf 7010510420318724866056) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1663115) (lf 1008926172627337306) (lf 7010528450110397169700) (lf 1663115)) (node (lf 26391299309580) (lf 981879282806997036) (lf 26391299309580) (lf 26391299309580)) (node (lf 16040845519) (lf 112157300195400) (lf 16040845519) (lf 16040845519)) (node (lf 1148553160883421374) (lf 6493920523659648335884) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 14161191059) (lf 102266661453876) (lf 7305793452179133595690) (lf 14161191059)) (node (lf 12148170899) (lf 9150422829054728552500) (lf 12148170899) (lf 12148170899)) (node (lf 136354476007636) (lf 8855473099850629562452) (lf 136354476007636) (lf 136354476007636)) (node (lf 3309887) (lf 7453340366678639755276) (lf 3309887) (lf 3309887))) (node (node (lf 10537361557) (lf 123159530176596) (lf 891820485338775620) (lf 10537361557)) (node (lf 140200551866543) (lf 105557948629046) (lf 140200551866543) (lf 140200551866543)) (node (lf 55531914428452) (lf 630578721601978376) (lf 55531914428452) (lf 55531914428452)) (node (lf 15301640203) (lf 8191237155624174780436) (lf 15301640203) (lf 15301640203)))) (node (node (node (lf 1597587) (lf 126453166161974) (lf 7969849208440028119066) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1026906483658915868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 9372062984415078187066) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 765686710423339016) (lf 811059) (lf 811059))) (node (node (lf 7527046280383705464964) (lf 1035953267949748324) (lf 891802893152731172) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 981879282807144492) (lf 4228259887) (lf 4228259887)) (node (lf 6107603027) (lf 1117012562409111624) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 7305586270103599759372) (lf 3195149) (lf 3195149))) (node (node (lf 117110136283283) (lf 13690830902) (lf 8191246178216592326704) (lf 117110136283283)) (node (lf 828761849185206420) (lf 1035926877187407924) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122060489179290) (lf 1117012562409242714) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162463) (lf 7305586274501646270484) (lf 3162463) (lf 3162463))) (node (node (lf 6375596055) (lf 15033253984) (lf 972888577166475338) (lf 6375596055)) (node (lf 106115691389105) (lf 954875276826345526) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526567) (lf 6124994647185017716744) (lf 131407143526567) (lf 131407143526567)) (node (lf 774704907143184412) (lf 7969687076654419230742) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 13221568645) (lf 1080966174479351866) (lf 7305676353091263610912) (lf 13221568645)) (node (lf 12416589989) (lf 9371900838335818137628) (lf 12416589989) (lf 12416589989)) (node (lf 8043708269824413548682) (lf 8412670166292385923136) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1040503) (lf 101164197412872) (lf 1040503) (lf 1040503))) (node (node (lf 1695883) (lf 94568469331996) (lf 1071957877524906022) (lf 1695883)) (node (lf 16040452263) (lf 954857686116761644) (lf 16040452263) (lf 16040452263)) (node (lf 48384216432660) (lf 1144040757645852744) (lf 48384216432660) (lf 48384216432660)) (node (lf 3227927) (lf 7231844329804901122060) (lf 3227927) (lf 3227927))) (node (node (lf 50031738724379) (lf 125356808634426) (lf 1071964475802632260) (lf 50031738724379)) (node (lf 12819325107) (lf 9150539922645040398388) (lf 12819325107) (lf 12819325107)) (node (lf 1144037465621479630) (lf 8855473108646722584676) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 126452897726475) (lf 7231844334202947633172) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 53330676293661) (lf 136355548954736) (lf 53330676293661) (lf 53330676293661)) (node (lf 13624729795) (lf 1117015860944044086) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642341) (lf 6493947543058389352456) (lf 66528037642341) (lf 66528037642341)) (node (lf 1026906486276390940) (lf 855785094336987158) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1630343) (lf 1144019867797536832) (lf 7305793446681575456800) (lf 1630343)) (node (lf 58827831861283) (lf 1116978477548781596) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695823) (lf 8855464081656258527296) (lf 1695823) (lf 1695823)) (node (lf 16712122584) (lf 8191246156226359771144) (lf 16712122584) (lf 16712122584))) (node (node (lf 10805715085) (lf 98967589650476) (lf 8191327237512327004198) (lf 10805715085)) (node (lf 16174686381) (lf 9371972904725949218860) (lf 16174686381) (lf 16174686381)) (node (lf 7986536471) (lf 8855464088253328293964) (lf 7986536471) (lf 7986536471)) (node (lf 3211559) (lf 828755799320117260) (lf 3211559) (lf 3211559))) (node (node (lf 8043618172539944263818) (lf 139650862661696) (lf 8191237178713918963774) (lf 8043618172539944263818)) (node (lf 1482925) (lf 9371972909123995729972) (lf 1482925) (lf 1482925)) (node (lf 1859683) (lf 9372063014101892137072) (lf 1859683) (lf 1859683)) (node (lf 12483387450) (lf 7453277320681902964756) (lf 12483387450) (lf 12483387450))) (node (node (lf 1008911880453079184) (lf 7527082315773431414812) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 97926681079912863791333380) (lf 8412580091001303466042) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826572574827) (lf 7969714090555602108424) (lf 69826572574827) (lf 69826572574827)) (node (lf 1080958477897957420) (lf 7969885235038023893014) (lf 1080958477897957420) (lf 1080958477897957420))))) (node (node (node (node (lf 1106053) (lf 1116991671687872523) (lf 7010510430214329516058) (lf 1106053)) (node (lf 10773348923200854310916) (lf 7084387479601361141788) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113263053914246) (lf 1008908578226700346) (lf 113263053914246) (lf 113263053914246)) (node (lf 1974385) (lf 7969741112153366380552) (lf 1974385) (lf 1974385))) (node (node (lf 24740957888517) (lf 119856096428122) (lf 828759099465662500) (lf 24740957888517)) (node (lf 11879686315) (lf 94565113970732) (lf 11879686315) (lf 11879686315)) (node (lf 16175079629) (lf 1008922871206674504) (lf 16175079629) (lf 16175079629)) (node (lf 3227907) (lf 7305577262904345001996) (lf 3227907) (lf 3227907))) (node (node (lf 12013756563) (lf 116560312827956) (lf 891806191687614506) (lf 12013756563)) (node (lf 1482805) (lf 8265006135112823734324) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 1144030862041235540) (lf 1794139) (lf 1794139)) (node (lf 3342661) (lf 7305793435686459179020) (lf 3342661) (lf 3342661))) (node (node (lf 10805813389) (lf 131955623329876) (lf 8781623064364780814404) (lf 10805813389)) (node (lf 1144019871287689374) (lf 1035933474257109046) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15369781412) (lf 5903624711100845686792) (lf 15369781412) (lf 15369781412)) (node (lf 15436177510) (lf 8191246162823429537812) (lf 15436177510) (lf 15436177510)))) (node (node (node (lf 872488965) (lf 139647305891894) (lf 882790196339834906) (lf 872488965)) (node (lf 10846928735012479320070) (lf 1144000075715379228) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 1008911876090298432) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 7305703361494888349704) (lf 2023635) (lf 2023635))) (node (node (lf 385041) (lf 126452897759334) (lf 7305676356389798494246) (lf 385041)) (node (lf 7449468971) (lf 94565114118188) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 123152416637000) (lf 14295916739) (lf 14295916739)) (node (lf 3162383) (lf 6272586616372495335436) (lf 3162383) (lf 3162383))) (node (node (lf 810733704834072708) (lf 15301640246) (lf 972874283515314224) (lf 810733704834072708)) (node (lf 12953526453) (lf 1144013269854912564) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701915) (lf 9150612004428334268512) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309929) (lf 6125012668180596998164) (lf 3309929) (lf 3309929))) (node (node (lf 12819112095) (lf 126459138850916) (lf 1071975465952804952) (lf 12819112095)) (node (lf 12953526433) (lf 1117004865827602486) (lf 12953526433) (lf 12953526433)) (node (lf 131407143297191) (lf 7010438362724686807048) (lf 131407143297191) (lf 131407143297191)) (node (lf 837755296490422283) (lf 7010483406417541988374) (lf 837755296490422283) (lf 837755296490422283)))) (node (node (node (lf 11074183301) (lf 1144016569262653498) (lf 7969786161343779700768) (lf 11074183301)) (node (lf 828759099600830600) (lf 9150566931048665137180) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 981897982089117834) (lf 9150539929242110165056) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974903) (lf 7453340364479616499720) (lf 974903) (lf 974903))) (node (node (lf 1433759) (lf 105563585773596) (lf 855775195645329446) (lf 1433759)) (node (lf 62126769446957) (lf 8486484153190006341676) (lf 62126769446957) (lf 62126769446957)) (node (lf 119311307415701) (lf 1117024657037197384) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195163) (lf 8191075021639542636556) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 136351925076026) (lf 108864000032838) (lf 85232590957989897410068490)) (node (lf 12550758555) (lf 981883681927544884) (lf 12550758555) (lf 12550758555)) (node (lf 1144036915530023070) (lf 1117018059967381604) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 10469212171) (lf 720657311219318804) (lf 10469212171) (lf 10469212171))) (node (node (lf 87046201075363972919820304) (lf 7084324429206577840156) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235375299) (lf 1080989262411497526) (lf 15235375299) (lf 15235375299)) (node (lf 13282196226605860044900) (lf 7305604282303086018568) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 1080949681804935196) (lf 999900282413105174) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 9740205138888510980100) (lf 123154631229512) (lf 882793494874718240) (lf 9740205138888510980100)) (node (lf 102816082649251) (lf 7084360466799689891884) (lf 102816082649251) (lf 102816082649251)) (node (lf 6375989319) (lf 9150620994035402981440) (lf 6375989319) (lf 6375989319)) (node (lf 2089087) (lf 909801898499457032) (lf 2089087) (lf 2089087))) (node (node (lf 11879456905) (lf 11543314476) (lf 7010555475006696325162) (lf 11879456905)) (node (lf 16174686353) (lf 9150666019036560490540) (lf 16174686353) (lf 16174686353)) (node (lf 5973385289) (lf 9372062994310682837068) (lf 5973385289) (lf 5973385289)) (node (lf 3326247) (lf 765688909446594572) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236565) (lf 15033172040) (lf 891817186803892286) (lf 18143888236565)) (node (lf 1564735) (lf 1116991671688314932) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 5903588682303826657288) (lf 7181492323) (lf 7181492323)) (node (lf 1138760) (lf 855785094202769428) (lf 1138760) (lf 1138760))) (node (node (lf 2885984291) (lf 8486313007608072929308) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 954865381221662778) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076833839) (lf 6272631650169745866760) (lf 61030076833839) (lf 61030076833839)) (node (lf 837768490630152203) (lf 909809595080851478) (lf 837768490630152203) (lf 837768490630152203))))) (node (node (node (node (lf 1597573) (lf 105562444922934) (lf 828759098794573850) (lf 1597573)) (node (lf 125905692565667) (lf 7822284264148849655836) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177349128326) (lf 8855464078357723643962) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584202800) (lf 6494019600652427411464) (lf 7584202800) (lf 7584202800))) (node (node (lf 81000833945388945089052676) (lf 1144034160575987723) (lf 792723701350400036) (lf 81000833945388945089052676)) (node (lf 11879686309) (lf 9371783753541599313964) (lf 11879686309) (lf 11879686309)) (node (lf 131956429406412) (lf 1080980466318344264) (lf 131956429406412) (lf 131956429406412)) (node (lf 3318163) (lf 666609717644263436) (lf 3318163) (lf 3318163))) (node (node (lf 29139004465171) (lf 126455917625396) (lf 972878686393663536) (lf 29139004465171)) (node (lf 3557064724) (lf 8855301945472603127860) (lf 3557064724) (lf 3557064724)) (node (lf 51683154018330) (lf 8486511200076538052698) (lf 51683154018330) (lf 51683154018330)) (node (lf 3293511) (lf 8191246158425383026700) (lf 3293511) (lf 3293511))) (node (node (lf 2214846491) (lf 125358956118106) (lf 909835983359918150) (lf 2214846491)) (node (lf 1581121) (lf 119852807815222) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 7305577260705321746440) (lf 1892455) (lf 1892455)) (node (lf 16107266160) (lf 972858890352525332) (lf 16107266160) (lf 16107266160)))) (node (node (node (lf 1409392645) (lf 102263910105146) (lf 972862188887408666) (lf 1409392645)) (node (lf 15503515811) (lf 9150503880653881835548) (lf 15503515811) (lf 15503515811)) (node (lf 58829979623499) (lf 1080969471201968192) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 792708308187611144) (lf 1728691) (lf 1728691))) (node (node (lf 81605370723245044590002182) (lf 1117019160485757030) (lf 8781442903887011250214) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 8412634126500250615852) (lf 11879702699) (lf 11879702699)) (node (lf 981901281160872082) (lf 1035953265466703944) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293455) (lf 7305604284502109274124) (lf 3293455) (lf 3293455))) (node (node (lf 7822230220957683957892) (lf 16643981366) (lf 909831590682116158) (lf 7822230220957683957892)) (node (lf 136352328261812) (lf 918833287144243252) (lf 136352328261812) (lf 136352328261812)) (node (lf 105785658228184424664121374) (lf 9150621011627589025888) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3342703) (lf 7231817312605183361044) (lf 3342703) (lf 3342703))) (node (node (lf 14966579355) (lf 139653278580836) (lf 14966579355) (lf 14966579355)) (node (lf 1597507) (lf 116555346772022) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 7969669054559328321544) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 85770967253020) (lf 6493992586751244533782) (lf 85770967253020) (lf 85770967253020)))) (node (node (node (lf 1105927) (lf 981890277923356683) (lf 972878685319921696) (lf 1105927)) (node (lf 101166882275464) (lf 9371954881531346681884) (lf 101166882275464) (lf 101166882275464)) (node (lf 5167988748) (lf 9150566950839874437184) (lf 5167988748) (lf 5167988748)) (node (lf 139654621749478) (lf 8781505937789120135176) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1187857) (lf 119857237147676) (lf 882796793409601574) (lf 1187857)) (node (lf 11216124826914795126800) (lf 8486511174787770613804) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112082825364) (lf 8486457149184428113996) (lf 117112082825364) (lf 117112082825364)) (node (lf 3326235) (lf 7305649320498383061004) (lf 3326235) (lf 3326235))) (node (node (lf 120407060603027) (lf 116561118134336) (lf 999917876880851032) (lf 120407060603027)) (node (lf 855786745484361882) (lf 8486511179185817124916) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332622901280) (lf 9372063007504822370404) (lf 53332622901280) (lf 53332622901280)) (node (lf 11543863340) (lf 7969741118750436147220) (lf 11543863340) (lf 11543863340))) (node (node (lf 123708011454623) (lf 8412490002516081475612) (lf 123708011454623) (lf 123708011454623)) (node (lf 46734143692867) (lf 1144040757645852726) (lf 46734143692867) (lf 46734143692867)) (node (lf 61030076604459) (lf 693629116385280008) (lf 61030076604459) (lf 61030076604459)) (node (lf 94567328563244) (lf 7969849206241004863510) (lf 94567328563244) (lf 94567328563244)))) (node (node (node (lf 1138699) (lf 136348770959432) (lf 891800694129475616) (lf 1138699)) (node (lf 837764100167843978) (lf 8486313016404165951532) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1695943) (lf 1144019866924957760) (lf 1695943) (lf 1695943)) (node (lf 69826907979838) (lf 999873891047030792) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 1450129) (lf 123156845821996) (lf 909828291207708714) (lf 1450129)) (node (lf 3691421747) (lf 981883680853508148) (lf 3691421747) (lf 3691421747)) (node (lf 8120901705) (lf 9150593983432754987092) (lf 8120901705) (lf 8120901705)) (node (lf 3260715) (lf 7453277316283856453644) (lf 3260715) (lf 3260715))) (node (node (lf 17594132414484) (lf 16107044936) (lf 8191327250706466537534) (lf 17594132414484)) (node (lf 35738356211759) (lf 102259413696566) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007363) (lf 6493884492663606050824) (lf 15504007363) (lf 15504007363)) (node (lf 14227767307) (lf 101165002719252) (lf 14227767307) (lf 14227767307))) (node (node (lf 12013838499) (lf 9371756723147742019612) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 1035930175722291258) (lf 125908377182341) (lf 125908377182341)) (node (lf 132507192058063) (lf 7305649318299359805448) (lf 132507192058063) (lf 132507192058063)) (node (lf 98965106786356) (lf 6125039693076896153626) (lf 98965106786356) (lf 98965106786356)))))) (node (node (node (node (node (lf 286725) (lf 1008905281906409524) (lf 7305631313796454940698) (lf 286725)) (node (lf 12013887651) (lf 954848888547098652) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276964839556) (lf 9150503897146556252218) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 140203773452463) (lf 6272640657369000624136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155211) (lf 116557561544788) (lf 828753601907441700) (lf 1155211)) (node (lf 24741897609229) (lf 864785690750533676) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714443) (lf 1008918473160097864) (lf 16040714443) (lf 16040714443)) (node (lf 140204243271870) (lf 6051198665889813790732) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10134659219) (lf 136350985551916) (lf 8191210146121038413866) (lf 10134659219)) (node (lf 3959840803) (lf 1144013269854765108) (lf 3959840803) (lf 3959840803)) (node (lf 136904298930389) (lf 9150611997831264501844) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260721) (lf 972878683977744396) (lf 3260721) (lf 3260721))) (node (node (lf 88521223397517) (lf 126457528238156) (lf 7453376426261984362564) (lf 88521223397517)) (node (lf 140200686117051) (lf 1035930175722176566) (lf 140200686117051) (lf 140200686117051)) (node (lf 57731139018789) (lf 7453115184498247565320) (lf 57731139018789) (lf 57731139018789)) (node (lf 15033171979) (lf 8781505944386189901844) (lf 15033171979) (lf 15033171979)))) (node (node (node (lf 1335435) (lf 119856096297014) (lf 972878684917268506) (lf 1335435)) (node (lf 15369412773) (lf 954848888547246108) (lf 15369412773) (lf 15369412773)) (node (lf 48933166964745) (lf 1116994970223198266) (lf 48933166964745) (lf 48933166964745)) (node (lf 974931) (lf 7453250292487068925960) (lf 974931) (lf 974931))) (node (node (lf 112711552835717) (lf 1117015862219309152) (lf 8191237164420267802660) (lf 112711552835717)) (node (lf 1433647) (lf 9371810775139363586092) (lf 1433647) (lf 1433647)) (node (lf 131956429389968) (lf 1035947767908483144) (lf 131956429389968) (lf 131956429389968)) (node (lf 3293449) (lf 6272568601973985820684) (lf 3293449) (lf 3293449))) (node (node (lf 46732801122309) (lf 12482723894) (lf 7305793455477668479024) (lf 46732801122309)) (node (lf 12416622741) (lf 981883680853655604) (lf 12416622741) (lf 12416622741)) (node (lf 122610245001371) (lf 9371972930014716657754) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260747) (lf 999876090070286348) (lf 3260747) (lf 3260747))) (node (node (lf 4228112411) (lf 139652607492186) (lf 999907975907491910) (lf 4228112411)) (node (lf 4362469408) (lf 131948912115766) (lf 4362469408) (lf 4362469408)) (node (lf 61029808365607) (lf 5682272789415183171592) (lf 61029808365607) (lf 61029808365607)) (node (lf 17046757502) (lf 828747003898052630) (lf 17046757502) (lf 17046757502)))) (node (node (node (lf 9463472261) (lf 102261695397899) (lf 828753601639006240) (lf 9463472261)) (node (lf 12416589991) (lf 8486457122796149047324) (lf 12416589991) (lf 12416589991)) (node (lf 99740291233317385788735498) (lf 9150503900445091135552) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991351) (lf 909828288926007304) (lf 991351) (lf 991351))) (node (node (lf 1695889) (lf 139647305891946) (lf 972878685722574886) (lf 1695889)) (node (lf 12819226795) (lf 8265096202707324796972) (lf 12819226795) (lf 12819226795)) (node (lf 48384216547396) (lf 126450951569480) (lf 48384216547396) (lf 48384216547396)) (node (lf 3326229) (lf 6272613637970259607564) (lf 3326229) (lf 3326229))) (node (node (lf 10134634630) (lf 116560715481146) (lf 891820490707484740) (lf 10134634630)) (node (lf 34088820293658) (lf 8412670159695316156468) (lf 34088820293658) (lf 34088820293658)) (node (lf 140202833862815) (lf 9372026976508780085344) (lf 140202833862815) (lf 140202833862815)) (node (lf 94567060045835) (lf 6272613642368306118676) (lf 94567060045835) (lf 94567060045835))) (node (node (lf 1318945) (lf 16107044970) (lf 1318945) (lf 1318945)) (node (lf 13624713411) (lf 1117012562409111606) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 6051225685288554807304) (lf 66528037642343) (lf 66528037642343)) (node (lf 981870486713761803) (lf 7305676347593705472022) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1122439) (lf 105560230330379) (lf 7969849211738563002400) (lf 1122439)) (node (lf 32438613270563) (lf 1035913683316555804) (lf 32438613270563) (lf 32438613270563)) (node (lf 112713566560397) (lf 9371954901322555981888) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121139288) (lf 882780300735184904) (lf 8121139288) (lf 8121139288))) (node (node (lf 3288473609) (lf 131951865233436) (lf 8781541983078813581350) (lf 3288473609)) (node (lf 132504104607919) (lf 1026915280154820652) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376022039) (lf 1008918473831350348) (lf 6376022039) (lf 6376022039)) (node (lf 3195173) (lf 7305658327697637818380) (lf 3195173) (lf 3195173))) (node (node (lf 120409073868947) (lf 12885770304) (lf 130854232637544) (lf 120409073868947)) (node (lf 1581237) (lf 1026919678201331764) (lf 1581237) (lf 1581237)) (node (lf 15101321377) (lf 9372063008604333998182) (lf 15101321377) (lf 15101321377)) (node (lf 1138742) (lf 765693307493105684) (lf 1138742) (lf 1138742))) (node (node (lf 1008894837821505680) (lf 810733698457960476) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 55531042086981) (lf 864793387868880954) (lf 55531042086981) (lf 55531042086981)) (node (lf 495454789460115498) (lf 7231844327605877866504) (lf 495454789460115498) (lf 495454789460115498)) (node (lf 1035922481355735084) (lf 8191237156723686408214) (lf 1035922481355735084) (lf 1035922481355735084))))) (node (node (node (node (lf 286739) (lf 98965375500340) (lf 828752501724708890) (lf 286739)) (node (lf 29140078338083) (lf 85769020948508) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630151028807) (lf 9371900854828492554298) (lf 56630151028807) (lf 56630151028807)) (node (lf 1144046262788145326) (lf 7231871349203642138632) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1155085) (lf 1026940568519524363) (lf 7305676355290286866468) (lf 1155085)) (node (lf 24741830492172) (lf 1008900880973873196) (lf 24741830492172) (lf 24741830492172)) (node (lf 15101190349) (lf 1080976068271767624) (lf 15101190349) (lf 15101190349)) (node (lf 3162371) (lf 828743704692031500) (lf 3162371) (lf 3162371))) (node (node (lf 10403111059) (lf 105565196386356) (lf 7969876238833885413418) (lf 10403111059)) (node (lf 12550824099) (lf 864790089333997620) (lf 12550824099) (lf 12550824099)) (node (lf 16644776148) (lf 9371981933915436531796) (lf 16644776148) (lf 16644776148)) (node (lf 3350935) (lf 7969849200743446724620) (lf 3350935) (lf 3350935))) (node (node (lf 10537361549) (lf 125358553464916) (lf 8781541999571487998020) (lf 10537361549)) (node (lf 140200551866527) (lf 954868679756480566) (lf 140200551866527) (lf 140200551866527)) (node (lf 57181383196708) (lf 8781280757807751200776) (lf 57181383196708) (lf 57181383196708)) (node (lf 15301959780) (lf 882786897804951572) (lf 15301959780) (lf 15301959780)))) (node (node (node (lf 1597603) (lf 9329000502) (lf 8191210137324945391642) (lf 1597603)) (node (lf 1368103) (lf 1035913683047874588) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 918839882200711232) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 8781415865796572561416) (lf 679987) (lf 679987))) (node (node (lf 7527046286980976582794) (lf 125353386131556) (lf 972867686445547556) (lf 7527046286980976582794)) (node (lf 7449485359) (lf 1008900880974020652) (lf 7449485359) (lf 7449485359)) (node (lf 745555) (lf 1144034160575987784) (lf 745555) (lf 745555)) (node (lf 3244301) (lf 7969669056758351577100) (lf 3244301) (lf 3244301))) (node (node (lf 117108525670533) (lf 14227767350) (lf 891809490222497840) (lf 117108525670533)) (node (lf 34638307581975) (lf 98963160629300) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410617757850) (lf 9372063002007264231514) (lf 120410617757850) (lf 120410617757850)) (node (lf 3211615) (lf 7969669061156398088212) (lf 3211615) (lf 3211615))) (node (node (lf 6375858207) (lf 131956428636256) (lf 999910174930747466) (lf 6375858207)) (node (lf 106115691389089) (lf 981896874993221686) (lf 106115691389089) (lf 106115691389089)) (node (lf 127008828350631) (lf 6272568599774962565128) (lf 127008828350631) (lf 127008828350631)) (node (lf 810733698323546123) (lf 8191048005539336503318) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 10000375941) (lf 1116994970222805003) (lf 765699904562872352) (lf 10000375941)) (node (lf 11879620745) (lf 8412697168098940895260) (lf 11879620745) (lf 11879620745)) (node (lf 927853687049044106) (lf 8486457142587358347328) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523800631) (lf 1071957875511640072) (lf 8523800631) (lf 8523800631))) (node (node (lf 1302663) (lf 98966515908636) (lf 7305766428382346068006) (lf 1302663)) (node (lf 16040583343) (lf 8855392013067104190508) (lf 16040583343) (lf 16040583343)) (node (lf 119311307530437) (lf 131948912394312) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277079) (lf 7305631306099873546252) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 126456320278586) (lf 909835988728627270) (lf 85231410240267290920763402)) (node (lf 12819325099) (lf 9371900851529957670964) (lf 12819325099) (lf 12819325099)) (node (lf 1008928926708908190) (lf 9150621013826612281444) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 136348770959367) (lf 7305631310497920057364) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 53330676293649) (lf 139654083887216) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161600707) (lf 1144037459110920246) (lf 14161600707) (lf 14161600707)) (node (lf 62129454227529) (lf 828747002958528520) (lf 62129454227529) (lf 62129454227529)) (node (lf 1035913685531148316) (lf 891813891356016662) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1122313) (lf 116553870278663) (lf 7453367399271520305184) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 1144000075715657756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 9150611986836148224064) (lf 5302214727) (lf 5302214727)) (node (lf 16712122552) (lf 891787499989942280) (lf 16712122552) (lf 16712122552))) (node (node (lf 11879456909) (lf 11543167020) (lf 972868785957175334) (lf 11879456909)) (node (lf 132503030833297) (lf 1035922479409578028) (lf 132503030833297) (lf 132503030833297)) (node (lf 531476438982475846) (lf 9150611993433217990732) (lf 531476438982475846) (lf 531476438982475846)) (node (lf 3227943) (lf 7010528436916257636364) (lf 3227943) (lf 3227943))) (node (node (lf 8043618171440365453450) (lf 13690830920) (lf 882809987549134910) (lf 8043618171440365453450)) (node (lf 1482909) (lf 1035926877456089140) (lf 1482909) (lf 1482909)) (node (lf 6913040483) (lf 5460866824533992112136) (lf 6913040483) (lf 6913040483)) (node (lf 12885426187) (lf 7969786154746709934100) (lf 12885426187) (lf 12885426187))) (node (node (lf 1008911880453062800) (lf 7822230220953321111580) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 97926681115941660810297348) (lf 8486367067296275890234) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129856929839) (lf 8191075019440519381000) (lf 62129856929839) (lf 62129856929839)) (node (lf 1116987274648551468) (lf 8191246163922941165590) (lf 1116987274648551468) (lf 1116987274648551468))))) (node (node (node (node (lf 1138821) (lf 1116991672963498036) (lf 7305658335394219212826) (lf 1138821)) (node (lf 11611185315) (lf 837755297430192156) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 9150593969139103825978) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856913457) (lf 8191102041038283653128) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 42333143932933) (lf 1080983764853276683) (lf 7010555471708161441828) (lf 42333143932933)) (node (lf 97318390292621) (lf 1144008871808253996) (lf 97318390292621) (lf 97318390292621)) (node (lf 15101173905) (lf 1026937269984591944) (lf 15101173905) (lf 15101173905)) (node (lf 3252619) (lf 7453151215494289850380) (lf 3252619) (lf 3252619))) (node (node (lf 14161240211) (lf 119858847760436) (lf 8781541985277836836906) (lf 14161240211)) (node (lf 3557179428) (lf 8412580087702768582708) (lf 3557179428) (lf 3557179428)) (node (lf 52232909840411) (lf 9150666041026793046100) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162439) (lf 7453367388276404027404) (lf 3162439) (lf 3162439))) (node (node (lf 10537312397) (lf 136353669906516) (lf 999906876395864132) (lf 10537312397)) (node (lf 9371810785588751483038) (lf 1116998268757737526) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 125909249589412) (lf 6124985639985762959368) (lf 125909249589412) (lf 125909249589412)) (node (lf 1138794) (lf 891794097059708948) (lf 1138794) (lf 1138794)))) (node (node (node (lf 1409359877) (lf 864793387331960843) (lf 7453376403172240179226) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 8412634117704157593628) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 50033081294923) (lf 1026926274868215872) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023603) (lf 7453277314084833198088) (lf 2023603) (lf 2023603))) (node (node (lf 647185) (lf 126453166194790) (lf 8781415882289246978086) (lf 647185)) (node (lf 4228243495) (lf 1080958476085690412) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 1080987063388209224) (lf 14295916691) (lf 14295916691)) (node (lf 3211535) (lf 828747003226963980) (lf 3211535) (lf 3211535))) (node (node (lf 954848892909928580) (lf 15435874358) (lf 1071953475720249392) (lf 954848892909928580)) (node (lf 136902151184565) (lf 7822338320538517733428) (lf 136902151184565) (lf 136902151184565)) (node (lf 8523620447) (lf 9371972933313251541088) (lf 8523620447) (lf 8523620447)) (node (lf 3342697) (lf 6272586620770541846548) (lf 3342697) (lf 3342697))) (node (node (lf 14966595743) (lf 15301689444) (lf 14966595743) (lf 14966595743)) (node (lf 12953460897) (lf 1008922871206674486) (lf 12953460897) (lf 12953460897)) (node (lf 1108016365720846534) (lf 7231799291609604079624) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 837755301926486044) (lf 7305631311597431685142) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 13221666949) (lf 105562176553024) (lf 792721502327144480) (lf 13221666949)) (node (lf 101166882275492) (lf 8412724189696705167388) (lf 101166882275492) (lf 101166882275492)) (node (lf 1679437) (lf 9371900858127027437632) (lf 1679437) (lf 1679437)) (node (lf 17114800375) (lf 7969849198544423469064) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695903) (lf 10469572636) (lf 8781505954281794551846) (lf 1695903)) (node (lf 62125695672337) (lf 981879283881033772) (lf 62125695672337) (lf 62125695672337)) (node (lf 118761551708356) (lf 1144046255204073544) (lf 118761551708356) (lf 118761551708356)) (node (lf 3244315) (lf 720652913172807692) (lf 3244315) (lf 3244315))) (node (node (lf 87421711769747) (lf 139650460008506) (lf 1071965575314260038) (lf 87421711769747)) (node (lf 105015911276715) (lf 9150566944242804670516) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 1144039658134257764) (lf 1843297) (lf 1843297)) (node (lf 10470121500) (lf 7305649324896429572116) (lf 10470121500) (lf 10470121500))) (node (node (lf 10625756967207516225552) (lf 774704902646890524) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 8338874188302428700867) (lf 1117018059967332406) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282160193960349040712) (lf 7453178234893030866952) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 1116978478823964700) (lf 101165136936982) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1188989884648439812) (lf 125353654517832) (lf 7453376406470775062560) (lf 1188989884648439812)) (node (lf 6862972516324592599178) (lf 810742495758942252) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449731143) (lf 9371981922920320254016) (lf 7449731143) (lf 7449731143)) (node (lf 69826438225983) (lf 8191327221019652587528) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187977) (lf 112161729380396) (lf 7305703380186586021930) (lf 1187977)) (node (lf 132504104607889) (lf 9372062976718496792620) (lf 132504104607889) (lf 132504104607889)) (node (lf 8120901717) (lf 981901274113589332) (lf 8120901717) (lf 8120901717)) (node (lf 3162411) (lf 828759097855049740) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236557) (lf 15301640264) (lf 8781541996272953114686) (lf 18143888236557)) (node (lf 35738356244535) (lf 1144013269855191092) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504023779) (lf 6051162634893771505672) (lf 15504023779) (lf 15504023779)) (node (lf 13691314252) (lf 882806691967041556) (lf 13691314252) (lf 13691314252))) (node (node (lf 2886000675) (lf 810733701947621404) (lf 2886000675) (lf 2886000675)) (node (lf 125908377247941) (lf 981886979388538938) (lf 125908377247941) (lf 125908377247941)) (node (lf 110620845065368920025317422) (lf 6493992579054663139336) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 837768496066019380) (lf 8191327228716233981974) (lf 837768496066019380) (lf 837768496066019380))))) (node (node (node (node (lf 1204359) (lf 4832280583) (lf 7010555466210603302938) (lf 1204359)) (node (lf 12148121765) (lf 8412580074508629049372) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964805) (lf 9150611983537613340730) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584153648) (lf 828755799051681800) (lf 7584153648) (lf 7584153648))) (node (node (lf 81000834017446539126980612) (lf 1144034161448697946) (lf 855785095276511268) (lf 81000834017446539126980612)) (node (lf 97318390243469) (lf 864785691287486508) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159128408208) (lf 1117009263874179144) (lf 123159128408208) (lf 123159128408208)) (node (lf 3178761) (lf 8781316788803793485836) (lf 3178761) (lf 3178761))) (node (node (lf 46731190509587) (lf 12080463924) (lf 7453340386469849055280) (lf 46731190509587)) (node (lf 12148170917) (lf 9150449850652492824628) (lf 12148170917) (lf 12148170917)) (node (lf 50033282596890) (lf 1008926170412744794) (lf 50033282596890) (lf 50033282596890)) (node (lf 3342663) (lf 891789699013197836) (lf 3342663) (lf 3342663))) (node (node (lf 2214846487) (lf 126458467762266) (lf 8781560015069509140550) (lf 2214846487)) (node (lf 35738356162593) (lf 123151745351734) (lf 35738356162593) (lf 35738356162593)) (node (lf 65428391796839) (lf 7453151213295266594824) (lf 65428391796839) (lf 65428391796839)) (node (lf 16643981319) (lf 999880488116797460) (lf 16643981319) (lf 16643981319)))) (node (node (node (lf 2483134469) (lf 981886982677020730) (lf 6125057710773940551712) (lf 2483134469)) (node (lf 1035923583015338118) (lf 9371864809538799108124) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979639883) (lf 1116998268757803072) (lf 58829979639883) (lf 58829979639883)) (node (lf 135255098540210) (lf 8781442887394336833544) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1187979) (lf 1117019160754192486) (lf 855785095410728998) (lf 1187979)) (node (lf 11879702695) (lf 8486421102795223040044) (lf 11879702695) (lf 11879702695)) (node (lf 1744981) (lf 125351439925320) (lf 1744981) (lf 1744981)) (node (lf 3326223) (lf 7453178237092054122508) (lf 3326223) (lf 3326223))) (node (node (lf 954862087519248516) (lf 17046683702) (lf 972881985465417790) (lf 954862087519248516)) (node (lf 1531963) (lf 9150503893848021368884) (lf 1531963) (lf 1531963)) (node (lf 123710025195727) (lf 9371981940512506298464) (lf 123710025195727) (lf 123710025195727)) (node (lf 3252619) (lf 7305604288900155785236) (lf 3252619) (lf 3252619))) (node (node (lf 12819095703) (lf 15435907174) (lf 12819095703) (lf 12819095703)) (node (lf 4765294659) (lf 1080980466318344246) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720617126) (lf 8191029983444245594120) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 85771235688476) (lf 738672809240461334) (lf 85771235688476) (lf 85771235688476)))) (node (node (node (lf 73735) (lf 981890281211904064) (lf 999900283084193824) (lf 73735)) (node (lf 101166882259080) (lf 8486529180390187106332) (lf 101166882259080) (lf 101166882259080)) (node (lf 42336164282380) (lf 9371927879724791709760) (lf 42336164282380) (lf 42336164282380)) (node (lf 2039929) (lf 7305793433487435923464) (lf 2039929) (lf 2039929))) (node (node (lf 1140957193) (lf 123155772080156) (lf 7453376409769309945894) (lf 1140957193)) (node (lf 11216124835161333678096) (lf 1008900881645305900) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 118761551593620) (lf 954875278302806092) (lf 118761551593620) (lf 118761551593620)) (node (lf 3178785) (lf 7453223273088327909388) (lf 3178785) (lf 3178785))) (node (node (lf 120409073885339) (lf 119859653066816) (lf 118759604682840) (lf 120409073885339)) (node (lf 1581243) (lf 1008905279691817012) (lf 1581243) (lf 1581243)) (node (lf 53332622901280) (lf 1080990361923174502) (lf 53332622901280) (lf 53332622901280)) (node (lf 12080701492) (lf 747678908983590932) (lf 12080701492) (lf 12080701492))) (node (node (lf 123705863938193) (lf 8486276978811053899804) (lf 123705863938193) (lf 123705863938193)) (node (lf 55530505150531) (lf 136347495776310) (lf 55530505150531) (lf 55530505150531)) (node (lf 60480320979018) (lf 6051252706886319079432) (lf 60480320979018) (lf 60480320979018)) (node (lf 837764098019508268) (lf 8191210135125922136086) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 106507) (lf 1117004867103031372) (lf 7969903254934091546656) (lf 106507)) (node (lf 837765199679471754) (lf 810742498040643628) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1827023) (lf 9372026958916594040896) (lf 1827023) (lf 1827023)) (node (lf 140204310388959) (lf 1071931485487693832) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1204243) (lf 125355869110316) (lf 972878685991010346) (lf 1204243)) (node (lf 3959857203) (lf 1008905279020384308) (lf 3959857203) (lf 3959857203)) (node (lf 53332287332425) (lf 9371954912317672259668) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309867) (lf 7969786150348663422988) (lf 3309867) (lf 3309867))) (node (node (lf 17594132414476) (lf 16643981384) (lf 972881980096708670) (lf 17594132414476)) (node (lf 69823350956087) (lf 954865381221548086) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 828739306377019400) (lf 15504007331) (lf 15504007331)) (node (lf 14228217940) (lf 7305766418486741418004) (lf 14228217940) (lf 14228217940))) (node (node (lf 15235063971) (lf 837755296490635292) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276964839618) (lf 102261695512634) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 132507192058031) (lf 7453223270889304653832) (lf 132507192058031) (lf 132507192058031)) (node (lf 98965375221812) (lf 6272613645666841002010) (lf 98965375221812) (lf 98965375221812)))))))
set_option maxRecDepth 524288 in
private def p36599 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40c0ba814ea61f041c0a3c069028d4a2e073928a828701a40a14f519ea205dc0ba8e969ea33b440bc8f50a4e30ab4074839f05b5052603481b302911be693886f88d9b02041a082b703ee09cc37d873f0d9a4abe0d38063065e4aba8f3c56723cd4c361b481e4a61715a40f4530980be01c2983c1b70aca079a982c56503d11076036841ca6071594980c1b70aa548fe07d84a08e1b1cc43864fd1a18a0cbc7e8472b8e1e1caa369c7410da547f691f826923f91bce03f80e3051200fc04d469b80261a6c37952ff8202050297ec089037a4bb297dc02d0032101297cc1090061050e0d98142a5ef06cc06d51d38116474a8edc04d23b54bd632786308d770b24309423780c608da05ec6bb01794af603192bca5e703f423e80daa5e312bc8ea52ef895618c2976c0fd142b11fc06d471b8e36027a4ffc9ff06fe2852975c2e501b54ba61cf81d0a5cf1c5c34f52e581fa036a965c3c3259549a693480bca5c70ac491f52e181fa4b7a391c7430e454b7e04582bd01b51146046845085df0bbc06d52dd81f2079a22ac08d08a94b6e03582bf01b54b6623f8554a49f0cbc92752d78caa18c296ac035013d4b4e35186faa5a3039c2378696a59f039c23a85a50d2d4b3624c80da8d7f1afc05e52cb8bba111a34bc42900be1a5a54cc3430c611ad635a80bc950f2a645538381150d490e9218236a4ef0cbc93b52c980aa47ba962c05f25894b1e351870480f3017c03c52c5807201c2961c0e50556493a960c05f24c501d602f8074a57f0e7c16f5277856e493e02f92770e621bcc11a800f000e493a93bc05f0d4e1b4493b5269a4d208e2929c0bd24a6075a95ec105034a020c1a0832f029e4abc93586d6a4b7004c05e925b0d251bfe39886fea577041c95b52b981b2129295bc06903820512389c73f0e254ad6083929c8e3f1c3c38f471b8e3602f235bc6b7017949761a080bd24ba053a959d29503a14ac635186aea55f04140a0426f868209ba956c4af0a66146a955c08304dd4aa61bd83a08d671bfc39886b2a513021c077829f25114a9e48f8993024a239234dc7310d351af635e80bca3f70bfc18c46f78dee47ec16d52a58c9a14dc33e4075885e00ec03a52a38b861992950c30307020d1a91bc0ed246d1b0e36187430d414a7e24080da8dd703ac375529d80d206fc0a1529b85fe0c5a94cc7410ded4a5e0fb85a904751bbe39f86eea52b1b8c351c73f0d454a4e0ba81d0a517018c945529181f615a40f6528f8df249c416e528d8092478a945c03700e11ab63a186aca47748ec16e528980a202a293fc08300c607dc93f82710dda4a1e3a186f8a4d349a4377526780c649fa4efc19d02ee02f404e871b8d6a1d0435546eb810e011c054469d93be27d41088a5e8d231bac37986910d3a1a7c38e92668d731ae405e4697817a1ad435c86910d2e1a7c38d9267a4ce01d2942c0bd08261ae4941c73f0e354a0637987310e3949fe0fb8236a4fb06fc93dc069029149e606d8025028949de0388005028149d616d92738d5a49c63a18702a4df0234936c47b01b549ae39f86cca4d31cfc35c47098d3a1c22933c009082548de0438191246d1b263a086c8a4cb018401c80e524c701c491cc0bd24721a7a36cc7390db147f68fe82daa49b49343755261834a050292fc7410dd51b563a186d48e2f1d0438b525d8daa496e3a186b6a4b31b6439c8726a4af1b7c0e95255817a494e91c86de82db02240b65251820e050a367c6cf0e721bc2927c14100e21b24926c7410d3d492e37092498e861b0a920c08b248147c604691f0a48f1a7437952458ae2177a921c6f3017a1a7435e5241858e09ea0b8c08902e148fe0fb823482e3043c0b8523d85b648ee05e870124731d0435a5237809e02a291ac0c3018a0e6a919c64b0cf548c60448170872b190c3324393872a03541c9522f8bf61a1a916c203040a18fa915cff31f86168c7f852298cae489e19d866ea44b19142e58662a44705340be52218c8619f290fc0fb03d54876328841109dd486e0fe8030a433193c33e5217839a0e8a90ac6570d0d0bde909863e85cf0bdc17380daa42700ac0168580a42308241648278a41f0b1c13b520d858a09e2905c633094f141c336449d893a031c25343318c9e0dfc198520989ea481e25584c6a40b00640168400853307ec14c827686470c8c0858134a3bf0f348ef5203811a120c1e68454a403041c09a4001800e0004155823723ff0b748fec6eb23f71d0438051f98186031c2a7470b8e821c2a8fbc0c701ae079a20ac06d082947d639c86ce83ff0334069803083fb07f40ff863ea3e701b42418414a3e3121422a51ef865204d28f6c06d0cda196420e51eb891a036a8f4c10d0979479e23f91e5836e153a8f1c0f300f7019c03d472d8e821cb20f7c0c1019e07aa0f4c1ef018607a28f0c47f0949477e046848308994766113859a8aa302341e391d8882f11f403683c5082d15362a880d70a994776033847d082d476e03380f700f54766231847b0899475e23e8414a3ab10f428c51d3859209ea8e8c20104ed473e21e85e2a39b10f428f51cb8b6a46fa8e4c11702d5471e3248666a38b12d425b8030a387199c3148316a3830b5430f518386060ddc1a250d3a30645cc2d490d2a37f0804162823ea37b14cc8ddc4af0a3146e627d84fd186946de63284f9187d) (ReplayFast.packedGroup 6 0xe827b6c56f0aea2f4a7b0cf6d1ee617747b0542985064aaaa13c5170885508e14294229dc70aa41558ee2a84b015409d542381361acc95554218b6a08faa0fc1a5020a053a9b6c0df006a4d8c2b3849f02e64db2998c0452661507604582c701b51b0e21684c50d8601caa0dc101020a3a0a361c6c30251506614281f72555505e02c8030a82b07d414392aa8df30aa416d86f92555504e15481f5050609c2a08c4770b42104a939d27305b9503e0dc810f028950360dd835b058e0e42a05c35b241d118604c8460a81303bc056510b84d217b48855407895613cc26454058ade162aa01c33b0ce504fe0848168827304fc00c8138a80318e42c953ff87b213329fec4b309ad4fee28393ee880f12ac27a84c887ff0ffc00e8406a7f303c405653f7878e10029fac66d27e718cc2ca53f185fa0c5a9f7c4b309b1148629d8520a7db12cc26e53eb86f60d229f4c2f30c454f9e32193caa7cb0bf41bf8332a7c718e42ca859300b20f2420053e1843600c29efc3f70b314f7627b84c88bc717b42f153db8a6e156a9ecc3d909ad4f5e2bd80308a3b14d428e53d58c86199a9e9c4c90c4e199a9e8c57b0af200c29e7c4b30a510bbe31a852885c70b8c17753cd8c06036a0efc1df03b6036a9e5c4f10ccd4f2616a828ca78f04940c053c589ee199a9e1c37507454f0632385cd0cc54efe17f834aa77b07ec13c53bb810a020c9d853b98c82199a9dbc08100fe4ed60e6817ea76711fc24d80daa76315c42f253af895a147a9d6c0630e3a4a0c92386b9001608da9d5c08508e61ad29d4c08701da036a9d3c05301553ebe7d781a5274d3ebe7d78fa9035a40ba7d7c1ab034e06bc7d7536381f64d8a9d3c1a9034e3f7a9d2c3c308524b9a9d1c1b701f628529d0c17b01354e7e01d80e7085e01ca9cec2ad073e1af43868382a73700ec21192e788264b9c03951298846109c8944ed1a73637ac06f8ed0a73703940708d86a733011c055539785864e563109393890218329c8c52523914e3e06380c50c1d4d4e04d935303a54e3631f81fd006215e4116538b873e0684038538983560cbc0a05387821206c40c28168a70b05a40b681170a514a3e14181f5251d48de1509236a70706d40f653818a2a153a9bfc47f0aa54d5e0d4935687a30f441e7863ea4bb020c159925ca6fb0cbc95786cf046944f6197810125c61b3c0a04fd19fa244f29bdc3cb08014de61b28390a6ef180434253758c6619ba9b9c1b507214dc62b381ec84e70ac40fb808300c61af437f8272a5ef01a497b536f81aa07929b6c45701394dae06f9344a6d30ad435c536781b2127a9b2c51502a94d8e2b381eaa6c3070c1c8535f8682069c0a7535d836a07929adc2c103864bb29acc1c323d54d5e23a9242a62b06fc0349314a6ab074c04e93538d5a1b829a8c3cb08094d3e01a817700e14cd62469334a69b0aac2d186170bed47ae16791eaa697122420d53498d8a1aba94ad29503a54d1e1e2848908294cd63419334a68b00d4984534388fa4ce29a0c0c501860e4299fd1f500254cf623e849ea6770c0c1a35339878a105299bc02f080547fe15585a30c2e47fc11b52578d6a495a99ac2cf0c214cce015822ca6631314094532f82e604d2993d327072109ce139833f07214cb63418554a65707f411653298d060e5a993c2cf0d094c9606c8390a6470b3c990c48b01b54a3e154928f04e14c7e02880ed05460654054531d8d060b3c1cc52ff81e211a405652f3809e4b5607880a8a5a74b4c98446f781060a0c0fa86f6a5a3032c1c852cf8d5e1bee351930887970f2c1e4863e8dd3084c37486faa59703ec24f52c3820e4b22940d281082547f603191fc8def0aa437b471b80fe1c6a921c063248549a6031926893bf03844ef52bf810a4b4294bc2ab259d1a460328690a4cb067c932426f810609ba93fc2ad257d46de04292ca8e87019494b4741a37246da39fc19f25fd1cf603692f28e77067c961473980fe4b5239bc2b124fd01de02f807680e7017c039414f8102053a11ac0630469027e03f809e814701fc0514271810609c20a8c08102a10556040815488270194209409b80fe026a222c0850889054e04081528477018c11d423980c608e20a0c0610281110e0428442813b01fc04e40a180fe0282139c08304e5111e04284468d2b1cfc34a47338e7e1cca374c73f0dd11b1639f86c48d6b1d0435a468f8e821a3a390c7410e411c3e387873c8e6b1c3c39b47158e1e1c52398c7310e751c4639887348dcb1ce437246938e861a4a373c7430e211a663a186e680271a6400946958d2a004a349c69300251a3e347801280e3039402f8070a6370d040d382b307054b8e03192e2a4c304140309260a6230674988521181164842906c08b2419483e045920e86470154191429981160a628ebc06d23ad1136046844c8163021c05840ad810e02b28e5c06b2395113e046844e88a70234229423f80d608fa13fc08b04fd09de045827684f3022c13c427b811609ea8e8c08b23a109f6045827c8157021c05540a9810e02a2057c087015d05160348144a39302248e4416b811205aa0b4c08902d105be044816e883301b420c441b80da106a98cc6590cd947ce1e691f2a62f01348f151bf80d646fa98ac2cf253d1bde37b8270a567194c3184071a56601c2989c1b324a301a492853118102)) (q (ReplayFast.packedGroup 6 0x154aa61c01f002a530609b836f027552fe06780c103da0dac0f354bd86fe4862a5dc4f10ab61e12a5cc2d104b152de036806b0bf616faa5ad4ad080952ce3c894b1a95a1e2aa57c79108221dcaa56c06d00d652ae2bb85bca9530aac92146918d2208daa53c1f3294b0ae411b54a3808e03ac03d54a1803a008c014802f238a136aa4fc1ff08395276245841ca937035c06381eca933031c06286830c25508e081817902a11b6e1a082850db6053c002800f28451b6e36d86d90dfe1ac413780070135525e1b280a8a92b145c0aa54238552508aa45c3d50c7d520e06080bf078e015c018547b8a4e477a11dc2b1047551e610082788e6f044c0a242d78b5202142ee81f7248608dc39b86f505ae1c3c2fb5467831a04faa2dc48707aa113a9fbc91b11c24d3e092898e8ebf1d4c3bd81250ebd49e60349278a67f053428d522f8cae19b28a6c5fb2053196c342501d8c8a198a80cc62d0635403e1f28fa58ae2162279ac62709913bb625985670ad214ac9c393ee9d6706d4a0e4ea18c86198a261c62b09861632463c5770b2522a62ca859300b24fda453c5350a31227e2f5888d8aea177a414c05301610c268a68e4f0846455a174ce0b2182108c861428fa16643142ee90cc82470254043808b05d2087c152411f8a0a199a04ac76d0ece048c04a875d06d61d5c19a836b019a0324044811f0a2a053414786710cae1554814830904d214ec46343098116022480c428f804a005c28381370ad2519a08fc33528be047ca3b828e823f0e0408f8f370f55047e1ba830906d6516c32b811f0ce21594344428f8196032404590fb07363cdc3c1409582460dac3b38095066a033406580c901161fc43eb828f092a2324414889b1e6e0e6c465860f292a2312414c7f106d61f5c181814d1ffe2312147c87f01323cd4043808b1dd9048e3b38303012a048c14788c50fe209a4a36889b06960534414488b819a02fc252482f8ca615d4318428f812a048c14788a7111620bc43e48878cb648ba418c64106ea1a1a417c4ff105e023404384c707b211aa417c08d011212a4256852f11351f36181838128a10a3e04a81230fe2033405f84a3118a21fc3e68269051e0264414c36b0fad1f3604a88c5012a1fc419a826927d2021c04586210f9a208e1448eec8f9b022c87947b386ea5142133c6530ade18c2091c33504ce14c43a484ef02451d2604680890a59099e19a876704ce13be32b866e888306749a74267866a033406580c90736154c13343098196009c11f83078cb219ba133d14107021eaa091c123111a14dc44f41238a6614ec454411f804a005c75983670269025619a945f011a02243ae948b06d61f343d98829110e209404a88271e6e14b429788350a6212a431a86390c8e13dc27786790cc610242d085e90b6e20b204ac8250e92021c03e808b0112053425693af0a360254411809908763ad4750818102fe099c091811f267e1cfa04ac471029a1d24043807d0116022424a8831105e09a42208eb51f4a0d2c0488095035a18b418483070bc21a4c2f786b6910f51b4413814d01160224a3d90188f9b1d74a2f833506d6221c3e68303010e0224a3c814d06963adc7d38285050e0d1c80e900f065e09048095479a8f2221a3e6c3670f620c0c324929b0632524c333820d02361f3427884d90c721652443c75d066a0daca4b888704d20c0c0438025002e022c1a58eed02f204dc7b14887a906221aa4bd4830f8952561c0910aa91b0f9c2c4548ba9165232a49c211253552361b58756a917522ca46882528da209ca48c14d2559523e2a7868aa91b192427d8666a9171404a44c6470ccd521e11385949e733d2479c81771d1d52162808666866b0cd41b4875ca90719249e24eb39d8e3d2c1a08eb2a90317343c7547f84460a92a3ec2fd06310cd63b6836b066917e623985f90e621af219ac3b5066951ee134882ea8f351b43c143358eae0cd40128017026a3b1ca3bc2690f2d3ace04380891d663d2aa3ac6490c8a20b284bc28705063be276dcedb050a425aa39c5710b153d1e1348ec69e6f023404485410a593b1e0458f371d8e05dc0bc8f469d8f3cdc043808b1d1605d476354718a024f4aa37c43d0bbd51b604680891e511dfe3ab8761024a1dfaa35c025002e04daa34c269087a42427fec57104d210f42f24f3584d22312794c4b30a5d3ace759832f1e523e8c0bd8ea09d67021c0448ffd1e6a05ec7594fff84d20d2a79bc0870116022475a8fff02f63cda436c38110d9516e44f8381104d4e9623793a49e97021c0448eb99d72516c7a581791d953ae675c9002a8cf021c04490011d6e05ec79c546587ee08b2a31c303063151861bb83a2a8bf00940648144a8bb14048e34f3b895a132275ccf3b02f63ae2a2dc17502ee3a42a2cc1791da5515e02980aca8ab189431584eea8a717cc919545184d20d12a27c207041218faa26c08305521af2a25d3f906e202aa347c06303e61a3aa24c08508e21ad20d7c2b7035e1ae2a23c0e301d235d2a22c0ef052e02b2a21c1bb06b605a2a20c0f9287f06d406d543d81f206dc06d543b8916106aa1cc2bd052607ec13b43b1836a0b041d88390a86f3c2401e8f7ca86b012c03d4cc98ba2173466454338b8e172c2e18cc0a863172c8da90ef0b52468aa17c4ad0a3550b62b8858ca85701649a84f7385aa) (q (ReplayFast.packedGroup 6 0x73c06980c100da01ac033874709421f9c40484251c22377c6c288ab0c4216ec73885a30f2138061b181689157019c03683270ace37a400f80150c4635d44558e011baa399e0c681349c030384033806d00d236e40cf806b1c220344067817703a61b8c370926b0daa4abca0f8e53067e4ca26bac06b2a0920263f3806d00ce39bc034806709ca370220fce6f083e399a3f3c0670182034c2508ddf1b1239e4193801f002a3b8c03580671c2a01b473585a50ace37b4070807f00d236f40cf94b91aea18842dd8e7b049a1f9c40482b908ee38041079242a97301ac0338e1500da39ac070807f00d236f40cf80d100420aaca5c828504f238a2a5cc61500ba103491d4ddf81820054a254747914a01b403387471bbe52c673594319cc6108473c440f855607cc144840ea4eb030400a94e2881f1c6c04f840f0d5e1bbc11b4ddf8e8e01b40338ddf1cbe10ac73752558722394a6efc067083e109473347478b7e0c9c3a3801f002a0084a61943102691d1e0e785bf11062294839845708c611a43a38327092a0344060801f002a377c6ba82f91dc70dc409a4d7580da019c6ba4ddf80d6019ca5c47478ace0d7c6ef874711570ca400f80151155377e0368067076635d671e8e35084a38e23a3c39d06d252c4033944701a201b4034805d004209dc3a38d751dc649d46fe8dab1bbe37fc0cf94bb08de495293ac03f24ea027aa5dc19f03ad3b8e035806705560aa47034d7580ce511c036806b00d201746c28d751b0e35c4771819f08de48f2a58c0d100ce00841408277296235dc1418d7aa9630a141448df4a8ab0a1c70e507380da019c73b8e6d084a39f2452c8830b7e01b403388a50ac639b473e8421117a3992721d4550b55229644188a5084610bc0368563234d229644181cf0b7e158c45288bd0ad241ca45ec4d5298522960368069003e005407288a52316454c7f784d5033e04ec09b832902e6228c85548a58852530c26a919691474a549624883a976220a450ce4d0842390a441c883039e2284214841129fa228a450c1cf1fee229403388a11146172c45e8e789143034c06780c129ee5322441c1cf1fee22940368067114252c4441850329aa39ac8c494d3885e468aa58d4bb1142034c067806d117a4684a6c84d69143073c7fb88a51142220c28185091fee229403691a329f2172c45148a1839e16fc7fb88a50e9601b426a83f71142174445e91a29ebf18a418c48bd839e3fdc27e88a48e97034c060849e8b7f1d2c0e785be8e9b01b479f8f4f033222f474a45bf80ce01b46ce8f9501a6033c0608f9708623e4c2b18ff7114a12942e585bf11451d2e0e780d3018201ac034874d084610a42138f9d1f1e3d7c7998f9f0ac61d2c252849f08c611a47cd8e9d08de53c401a80df114616a4a798fa0a8cb05dca6f48bd82ee1d4a3a6c0671b461d347fb94c50a2236823a6c06700d2364427285631b41073e06980cf0182019c2ab94f51fee13e40e78da31b42129424f85090a9e12cc26e83f700ce01ac6cb806d1b3a3694a7885a50e9a22f20e7c4f90aae3fdca7a806d00ce073c2888e6a91570dac09a41cf89f253d40e788ab1fee144406980c100ce007c00a80211c0239e424f8329284a108409a8e6328630dc4a3248ab9fee53d403385111c91218e3d08667244a19a432087910ba252c20e7c1cf09f2157a0e7c20d29ea034c060806b00ce12940e7862104b11fbe2bb8594839f034c060849f094a083403580672a0e096c035806d0b76115c1068ff700ce017400f8015039e534c2cd8327026a0bb40c681970fde1d3470c8e7f1bba363423b82b9010200fc4ef474d8b96174445541cf80d601b42dd806900ce0ecca7d8505286239ec6de8e150e9a218c23b82b9033e07cc0e79242aa0f01ac106950580ce0962a81c08113bd540639186eca9ff021493254fb882222f2a7ad4fb29e953f606980c1084e46cca7884a4a9f753ec7fb80d301821294a5b87a1072a1e9aa7dcff7086210a428894f981a6033c060806d234253de2df84a4a9eb53d47fb87a10b961e42a7ac4f91fee1e4480e87a0a9e718847b882ab29e652fc7aa54f380ba067c93154f181a6033c2dfd4b70aa516ee2df86330b7553be06780c103d953b601a9262a9d73de4a74c4291ef9539e03694e5a9ca10c42139154a9cb4544214915ea297452c217842322a9452e8a384292295538e0cb80a8a9c3033c00f8015031a519c1b0813ca9bf00d4967809ca69305ec9a454dda9ba401c0bc8ecea9bb05ec0ba8ebca9b7190c33c54d98966153aa6bc1f3295153567fb8508a9a7135428954b78cb652daa68c3c3088522c6067801f02d60d94918481381a2033c1d483988fdf1fbc409821111613656a678d951ade05dc6c954cfa99e35d40bc8dc4a99f05ec0ba8d72a69302749a48128a5cf004400392e6a98f0bf4417539b89564872119d2c50d3e08cc35a50ed877e4e6a7fbcff721da52ec33654c58f0a13e43b950ed81a6033ca624ff7a98e0ceca5d806b29a243b40348ff701a2033c3b1832f299e45f2a68d4bb29a25324034806d1fde109c3b954d1a98e0cec27294bb00da033c03590e301a21d8c1979173299f48bc1cc54c980da01a40338e771b7e139473654c7a976531ca6454cd8c96532e2f88678a99301a4036915d22a613947ea54c781a6033c33894c58cae) (ReplayFast.packedGroup 6 0x1e66070809c8f2300f40bc81288ef71b1436b4777819e007c0c4835102d116fe0bd9354886716fc0e7811b1cd6019c03684f11cde391421987a10cd6141c3bb84950f3217242e794b28eef1dec0368067004600543bb840107c2397a219c06d00ce39bc3c883d9086539ae033806d1cd613f427a87a10ef619b47b5c63509b13b8e01e80e126911e0631c84dc8e8f0fdca0084dc8b7f073c0368067298a39ac2888ff70a62142c08d80d30182127c3c285330f0212cc294846309b9073e06980d1018201b4035806900ce017400f80150042073c3a38f6b0b7e127c22b9071229e397c6dc8e111b3a06b4a5f8de9064e46d477181351b0a05cc1b2818d00fe0384020809d04ee37543558e25020a1b4c15881510a72277a838cf6b0e8e01b403390708b7f3dac3a3806d00ce16fc838c8a11c8916fe7b585bf00da019c8d290711b3946d67719274a32b0aac8ca51a5839e1d1c7b5914f89d6453a8cac2b11c39453e03480671b6e44ae2108dc0a0e30c9c8da94c306d6141c19e4f6ba0e200ec2178f6b0b7e073c067806d2256155c2b4914f01ca068c8ca8f79234a46d41b0836d28ce49d488d902502ee3c128dac01f002a04d28d2c0e523114656072855700da007c00a8f97064e04d48c4c1732235453e036907ca25741c42178f6b0e8e16fc0e7806d229601b47cb8531003e00543c294c309a20c9c29981350f0206342955129865e1cea88dd2952611443e34f9308a1b70a2404f507180da1d1c7b591470b7e3e24036918d00d643640348fe301a2033c00f80150f221e843359227067204d43b1832f26f245a23c8c5cb0ba21e44463878a9fcb01a47f44f6b8852108c0e7874700d222f62758fe88e8f16fc45e87469eb701a403381a3035a36a23a3c0670e8e073c03484eb102736442148f328fcf09a48c147598be216aa3a6c5f106fe48ca3a3c7e70b7e073c40988bd00da15a406780c10046007c00a8f4f0e8e512c2008e950a0e1d343bb88810ea605a404c83630eb122061b5836f06791d1e033806d1b3a01a479680e5035a155c29880cf08ae118c23484951f223a540428471006a1d1c79f8881270a05cc9aa488180ce01b46ce80e500d23cb40358f5b01a2030402e833f06be0d8c1a882f91efe3dac197939c902716fc0e7853101a6030424f88bd08c6142c267852908d222c4a5f874c8fcf0f642df84f1039e01b401180150fce100423188131ef25384036914f0a6240942968517099a2202409c067039e01a440984eb1b65204e2df88bd29d11f9e03385bf00da1354a758d988e8f0394a3245bf839e204c2df87471fca41c421484270a621f9c7ce50718b7e01b40349071215f3fb42188ff0a15344ac218912ea0e316fc0e788130e8e3f9429884e300da1f9c7c94fe5a98a034c060849f08ae01ac034806700ba007c00a8fe5085209cc7ce913521de3fe4231846901ce0aac0d691ad1e4a512401a82590d560274194932e9fcb531406980c1093e115c252861500da01ac034805d003e00547c9912b1fda438416b80e7035a0aac231846923323c6c0428471289200d491d86ab013a0a240b991ef21511d1ea7385bf80da019c2df81cf1fca5314036806900ce1d1c7354fe5839e14c43f38fe4a06710942158e5e8fcf1f9c2b54fe580da019c7f24883876a15aa409c06d00ce204c4418fe59b3a22e66d084251b49220e4098883114b10a42138f9c910701b47c984311f2d204e0e7806d1026539429880d3018201a412687e70ad6129424f8621110610a421384eb1ff1220e036806b00d20b5c23188a5086242a483c8fed21c246944419198914b01b40358069235642b48728ff120fa4674441c479057253fa409c06d00d2019c4098e6b09c636e2409c06900ce13843a3c4eb1b7916fe7228e49084a393216bc2d7231210c48c642d7885a534a139c4230852109c8c941cf839e16fc44188a50e8e09cc16b8427085201b445c881329c93b8e00f801506da3b8a409c0d1019e0304035806907660934857908321de3fe401c80e5033e4c2434f86a524be1b940e9881305f218848da85a9294d204e1b182a128ce3c940bb903c85af16fc44188a50e8e09cc213842301a2033c0358069117215ac16b907122923f9486d912901ca067c155924f22d6204c1d483910d060d441a791952066443c23b85a9010244460fb924285af16fc44188a50e8e09cc21388b90ad610a406880cf00da01ac03494e5210643bc7fc913501ca067c155924f22fe204c1d483910a821a0c1a78551236a446c8d6847705ad41ce15894149173159c3f3915c9157084418e4273910622943a388ab019e01b403580690ace09cc8a88fed21c241e4072819f234641cc89582ab249e45c41d4931d0c4616ec8d285a30c2e22e2839c06d07660934854803900da01ac87080d101824c2434f86a124be1a6483982f90c4246942d194a6a0e707cc1408295042a44442e28ddf8562499a139c8a50e8e01b4a728747086210b444188a51156159c036806920fa3fc48c680e5033e377c8ba881304e615042a8919c9bbf01a40368ff1033e0394035927721c909ce035806d21ca034406783a907224c741a791ab222a11cc2ee8272915701b48d08431234d20260d5924e8fcf007c00a8327032604d23a3c8a500da01a403387471c8a36cc2728e488e8f220c2df88a520e6)))) (q (q (ReplayFast.packedGroup 6 0x37b40358e15052607bc3b1832f1cae39e42108e63086636240bd875303320ea475e401385260ed403381ef019e03040e783db03d612c46c4807f007a01ac70a810101a2017401087451cee479c28a818906e20d946ec8277034a508c71486d903ee102c009474589d607ba258c067086650c21edc0670ace13ac73b429380ce0f6c0f788a1039e019c03483db1b6604040f784331afe00f43a2845708c6391c1e182930d9612c2149c07f00d6019c70580d100ba008435686931cbe07cc70f8df904f20a04149809f01c638c2258c3db00ce01740e7806b1c1601a46d984331afe1d1422b81ef08c6391c23783c30462378c25881012712390427284eb1c92392c7fb91e70a1212cc3bb852e846300f403f8101033e1e6407086af0d5649ac34a86b5046205023a2c0d30182127c258c06700d20f6c6d981ef09ca392427585631c9510ce060801508d2512a1edc1ef01a60304036842907b6037c072914b29ca3c2483084690ad2127a1edc1cf006e4c240f78429039e00dc06980d1018201b4035806900ba008435086ad229653948658fd707b615a4080849f08ae118c234915b1e120f0c04f8e5f050209e488043db8d3e1b2435081cf006e07bc213811b00d601a402e8745086641747e990c7227a1cfc0cf810122b211bc1e183db0d2510ce0e780690d421ab40f78037084e034c06084b1093e115c2348d75086614c47fb88629aeb3ecc3cc8eaa89631a9437281cf00d2155c2b184331f663f540d181d302f605d475588b51f4d10ce3a281ef086613ac82f4433839e040434f86c90d4200dc0f7806b00ba1cfc0cf840b09d6103434990c907b708c435a41ef80da10cc258914b1aea10cc0e7806d09620f6c01b80d3019e030400f8569093e115c2348f0501be4c2435086ad013a05cc0bc81ef204a0d7c0b44d75886601b4a7284b187b610cc0e7806d1aea4134854904d202e0f6c0e784331f8601b406080150962512a7e1d0710202039c08d80d3019e0304036806b00ba42bc89e8fc3086243948ce82ab25161a7c35086c90d5a4e248ba83af26da42248d34fc381ce034c06780c100da01ac02e90e11f864664155928b075e1a7c35086ad26da42248d0513d80460054873c4630aa243669f78400a15f3c7c2188f1aa11306b4a24507180da01a4857504d9fda0f6a81bc1ad0281202615580e71011405e1ed843300da3fb416b4ff385aa0e9a7f6c569297d3f0e073806d00d601a47f690e122e20aac4044d7580da046c01180151f8635d416b84010806136431c8fc7849a16527e1c3b9019e03040f283710772034406082f9092a52fa6bac3b90ad253ba258c46905ad0f6e21981cf00da12c482d8fc320a60f6c150806d018200540568fc720f90f6e03680691f6e04040359049006e017401180151d9e01fc06f8ff31aea1abc04e8457049a410496281f30d421a4c92483db025241b425f84009aeb01b476780df1ae93fce0368ecf01be01a47db806b209200dc0b994dd1fe64194808c1ab24ed3fce00f80cf02d20cfc0369443209a3fcc143824d20813fce035806d209207dc15880df25a64aaa7e1c1cf00da01a42588fb7020201ac8248433019e007c94582ab0d3e4a64364938920ca3f0c0b98ff31d9e5374a218169209a0cfca0c4ff3839e10cc258806d1f8605cc0348fb7020201ac824928b0d3e1b249c486a70e120aac07380c1002a02a414083a305b53f1e217846920d93f0e03680691f6e0404035904925161a8492486ad01ce00dc09484bf1f8641b4217907c9f8701b401180150802115c234809d1d9d01c60cf80709dcf12fc2854ebd81a2033c1a883909c03067c072911a916b033c060801f002a063c70080a88963034c06880cf018201b40358069003e0084258819f033a06840d18fcf1f563f6c7f788b107520d44293839702d23fac341854106e23fcc25282771f8e1774a5b922b116935d601b86fa896335d406980c1202e127c22b8433039e039401b806d096210bc7358f1e896335d406980c1202e127c22b8433039e039401b806d00d612c47738e6ba59e1e62258cd7501a6030480b849f08ae10cc0e780e5006e01b4984869f0d421b4c35687991cd63c5423184b09cd701b4735833f06aa4c4475e4e6b81a201ac033802104ee0a6414a82588963039401b806d00d20174984869f0d42497c35687991d5a3c7c78c8ef1020210c41588e5f24ce5124258921c9aeb034c0609017094a127c21981cf01ca00dc03680d100d601a402e8015004211a4232901126121a7c350925f249235d4151949704ee452c16b824d09e239ac7f190d9224e461c886810105565124933939b025139ae01b806d00d601a402e842f21ca3fc48ce9115020239aa6bac0e500da0344060805d002a00846ba82ed0c42525c13b8fc3206e41c49d59187085e4672838d18f085e46aa81bc2b90562445a7e1c06d00d601a47e190df216a42248738085056a11cc93250178866073c0728037202e406e37d86e2a02f155c21981cf01ca033c036806b00d2007c0e9817302f6405c77394dd1d5a05a41a883551e1644f4778501782e6030400a80ab08d21194808c0c102e60054054817501ca00dc067806d00d601a402e801f05360a8c1b18169206e404480d9031202e3eac1e092c50202397c3504e6b8782397a3ccc17b0f31397e04181f70d25) (ReplayFast.packedGroup 6 0x215aa75c13509b9359666b8d650b8a356aa74c6510c61539e0159230a9cb046c18c40d38046034aa71c64f06fe19eaa70c6490cc9537e016801d0275034e0698454a9b304948fd54c587aa531292ec2bd24b932d62808503196932de2808503196d53561ec8592a9a706e4087816aa99303ec25254c5878e164aa61d45d13cd52fe2bb9470a97314ec28c54b58ade17042c454b3839a13fc2b054af895a52962b792b385fa4acaa33d4671a2152562858672a8e319642db54678be2342a184c5f3061134ee2f685f31a7534362f685f31a19519609288ea914f12b445354598cae4ddaa26cd2f1ace336420885332341512e8de8b58a88f049446a54439a8614d4696536d89564db2a20c4ab27b950ce06a81eca86317ac687542389f65222a10c4110b55179e2ba85f30bcd50661bd8c1ea74307ec2cc539986f64a929c8c3e524114e260688030a6fb13c4338536d824a4f729b1c12528e14d4e27b9488a6930494264532f824a51f2994c62d063148ce2f89232a63b06c406d52e78b9634c2969c12506394b3e20889648ffb004c3fe52af8446166a94ac4ff0a02330a945c4ff0a023342438c01310e149fe2e7900ea4eb07340be526789f2325a92ec2c90c45496610082c504fd492609281cd1ea548ae06280c304fe00ac0b4520d8cae1a228f7c1b103d547ae264862f063147462808922a36f07342b046db855a1b6a8dac0e126a546960d3925ca12f170c06745bf81c216fa3acc64b0eb13b6e84b8eda835f018c0d7519981ca074a86dc2b726f939ae31d8e6a916b021c45a479182061e4216bc03f21b509ce13982d6a32706a4a4a4cc98b8633228c7c2c12881462601e93a08a4312bc290426f856609ba8a7c0e924fd452e23791b68e870ad43a14763837a1d8a3ccc03d0f3144f60739446a2571704a02511b859a5082880c1c326394386078944aa15f06dc9b1473f80c21cfa39cc0df0e710a661638298a15306f49c85089858a4742838c451089e12cc1e384dca0bf16a4348504d82be14b280bc47b089d402e0408083277d3fde24682c901b53fb62ba85e49fcb191c3314fc382be1dda7d9c66f0b7216dc24493390486165a7d3c6350ce13d6e32686789d8319649134ebd89ae3aae31a866c9cd70d741b192109cc718ec2de4e5f81ce1a4271ec0f1015d38a614192708d234b9c348423b83ee08ea6fcc0550279306e2e685c7183537b68ad91670bba44026f1c3e72859370e8e189fc8e8b1d14a2c900a9b7b14ec9784d4f8b9e17242e98d4e99a736f466685eb19a536f62f885ed198d36ce4bf85c712f135d65958c97024a28b24efc5c10b9e173466549dd998650cc65e48b580ce03ac8f548a183e60adc11a486381d64e623d3c9d913ba0f9c4ed4777896614aa305c1bd027d182631f83cb09db15fc01844e98a02198a258c39b06be0e62219c20124190c160df8398852707e411f41ef8c12036430541cf810204140d2925a819f1914332405d85fa18c200ac5a92949004e03481ef0026005402e842708523fe202ec06900ce36f42128dc0802b004c0f7806900ce0054211912a802b0054a5f806900ce004c0f781cf01a60344060806b00ba00840678dad1b5212c46db849f0866115c2318d711b7600f40bd846f07861e6435586d30e42110c28a88b11b4e040c0ce89df029e0ac419f827f1b5d033e21480691fda3f947dc80690866034c060849f08ae10a401b80e51cd63ac200ac01303de073c00a84290ac615a403480cf0526068c7fd429380d23ee2067c4290ad201a47dc8429084601a40678fe900d210cc75840cf81ca00dc2ab817b223500562b1856900d2019c00981ef039e36a46df8f5b002a033c1498d70802b11d4034806701820054219944b116a36dc22b84651b4e0efc6dd810302ea145c221925902a10a4e0348067002615a42b18dbf1eb636a42ab81cf007a03840bd8dc105260a049a9429380ce004c034806b1b5a07bc2d284750526034406083051b5607cca6b92431b620ae41d982f90c42370a182c067002601a40358dad03de169423a829300ba09346d882ab295213a405e9269060a1b940ea839f066512c6068806900ce0084041807f010236bc6b88da705360d5413b401383de004c3bb87a703de10a421184ed0026158c25847a7802607bc3d387778eee14423d3c4ed002607bc033856309d639942108e7c8f4312b4263478b8a561152276c01309da155c28884ed0aae07bc3bbc4eb1fed13b6009829303de008c00a878509da19ac28394b5295d13b600987a10a1e1ddc00984f103de0fdc276878b0ba2198a3bbc1ef00da01ac0118015080652bc27584ed0b7652b42f4865b0cf21e9a2dfc03d0b7d1da62b193808ec7149c0b54299869e0a623afc0e91c79033e040807f010603440678067003e00843af8d731af60d5413b837102d11d7e04080850182019c00a88b5289611946eb4753a5561bfca2644b189d6465a1edc19f01ca00dc88d4013802607bc2148423084e464c0f783db039e004c2588427085210cc841811b0aae00dc3a988b127de1d8c3b4836506c21d7a3b1c19f01ca033c00f833f231205a23a9c11b03321d4c3a2c17b02ea3b02258c3db03de004c2b384eb03de10a421391b287b707bc27583db1fee1e821edc1ef0026109c21486688027004c27281ee8027019c0e7811b0026)) (q (ReplayFast.packedGroup 6 0x27a61af89e8943f0d941af8a1e94172b9c5498363141633c451fc36513ee27845368211147e0f945184cf186ca2982505ca9306c6282c1b28ce5919e2334108942d07ca235a505c36514ae29945058b0786fe4a92573cb0715262b9a583ca93098212541b294c313e12c06583945d16c52a4e260836316022a4c0928ce5152b2a54675c21125a52a56a3e8a9499cb51f45e94cdf824a4f4c2818cbe96830d7c6384a9386c613045808125086a2d0466f88ab1473049466d947d152e2a24aa783e5152628e42664cdf824a10d4a3e8bd717b2553c8f58bd099b72ae41f284cd09fe12545704c43824a0c7418c862d0bca09841438283278e0e840a5837506b92ec618e83190c5e18a426585870cc92d06260936d16032c045b39391165d2c0621a8b0116820d7c5d6d391161d2d0621a8b0106be2c5a580cb01248a125453d4b3b8c7a0d7253dc5e90c460b441d383a1039a29ea57fcb2916722bfa580c39d16da2c041bf84952a992ce628191c6957b0bd49754a7b95fe0dfc5b14a63aa7a2c8251dc5d1201d281e0e6891893df2ccca598b6093b714048db46e987b22ca42e88fa489830d8c1b2955109821ba44ed8a07148a2ecc4f749ed8cae1a12374c3630dd25544260843513da2b34aa58cde93db0d7c21a89ed1542552c62149ed886a27b250ed2450bd21a1432b8bc117662b424f6c9ed248a17a434583752a820e824f6ccdb2a962b224ecc653254513061b186e906ca453450e89ed098228ec4f08a6714c20f9c108856f0b19130621a8365229a13048a68a632a5233ac4ec4a6394be2af453144c1898254a467889d88983297c50585750ca60bf402e866709820c624f6c365086a27b4a9489f2943b1ba41b18a1d15820d8c3748a1d086a4db40928a7b2a5249142f486850cae51f45da4a7b824a29ec548809908be0f8459bd47d17412a46a3e8a9094f751f45d84a1d886a29fc8a68435143a453453d9529157f2d945b58abd8aea195c3428a7d8bd2177a53dcb3f1672195ca898684943b1e9caa58b3b212e2ce23d3ca7b212e29f2374c3650dd21e9c52689ef143a55445224a1d886a2924aa78a472a2e49142f485bb045e4fa450e8a37140d1e9e1b186e90f4e2b3466f8099086a11723d3d5510dd20d8c3d34a6b80a202c23d3c4352a2e1e9a4e9cb4124891e9e3d389d314d6552c66d8211062e0bf45d64a6baa9e2b2456592450bd216ec53593e9154129ae1178a8b146f0bf419849d399ca552c56947a794f2552c59b46e986ca0d8c37489d30f4e28ec4f08a372aa2298251bc21107ce28dc5368a3f8b1a18ac2b784c714ce28e62789318946f163431584f7098d1e9eaa887a6940b29ac52e864529091e9e1b183650dd2274c57389d3086a1e9c51c8a05157a2994531954f1d82297a502ca37147e2afc50285710422130c6f1c2fd25e928e6a8b843514722af45328a1f14c6553c23d8a5f089e19641ea85b7141628f62f494e29473545c21a8a3d146e28fc23d92452a9e113c2f48a3907aa51c23d3c43513b21e9c22d4ae786ca2b9a678ca3719d728145d9c21127e12b9e27b953693a7274caa8843513ee27b44f98abd87ce4ec422f82871bc51ba6aa883630dd22af4560c125086a2b04aa58bb319d52b961e9948a95832b04a928ae6957b10d4aa88a7e8dd35544374836315792b16254814b0a552af69ee8abd024a2afc04c93c70296545255fc43519e2553c4558cef23d633a255ec125086a2af4a948aed15d6553c8f58ae4957b545c21a8abd158a2b0c922954f0bd22afca3883d5202d4f7621a9539024a10d4aa986432aaa02649e3814b0a5612a49ee5555824a199c18e850304223222aa9c1252a9633c64558cf0aa73554c32181252a72199c18c85030c5e132c1f38ab0aa732af41ca831d0632161ca9c555395da54a456246e98dd25546a629016aa9f15d42f985deaa9b2c5c90b8b5aaa6719642dd866f048e188a374c3630dd12d062f493e88dd310d4aa7833f2a9a2d041f39245056a117c6f18099012e07d437494149683553421a9517011a2d04a9992450bd216ec311847b01fa113c96d83d302ca14aaaa6c4352a99553e9d8954d967229ecaa5c09908b95526278867297672b045d9821105fa0c6aaa3c48701b5497631a852a967b497413c4a7f94fe2d9c59e83e70132117aaa2ca7f167a02640bf554380a202aaaa0c2d10c4540762e1901caa7f08342cd553d8be62c62a9dc3192a7318bc26555378cce189c32186692386131c2c38a64aa6b471c583553396722ceca98c5f3248947ae98c84f123d554be1ea8580aa5b5314227552b8976059c295552987ce116aa93c4fd193554961f395238956132aa90c4ab0991547e2e88ea0aa3b13dca8dc4ab07ce131aa8cc5370ab9545e1e68483089d545629583d3202d48865b593b116e92d0e50f83e514352bee5a18b1115f62d145a68b4f0a6a0dfc9104c5fa37a317aa89c5e924895446231847b09ae12d42598454aa1f11ec252550d839a26a2a85c07b04b1542623d8454a9d70234a758030aa0f124422a550581ae0e62a7fc1cd11c94be604684d709b20f1c97c54fd88c6135aa7dc16b01ae1152a7cc51109b153de2e685cf19a153d600e94eb878e53aaa79c01d078e53c29ecc4f127b153c626e94ef821204d29c3d3870ad5103e071840e90f7004c43d48578026) (q (ReplayFast.packedGroup 6 0x130452789db086a2bcc1b28a5b114e294a579c36514dd2b761f383e519192b5e2bd93a094af16143184a4f93b613041b18a35149a10d41b28ce514ae29944538a4e958313045264a9580b2101253dc6450ccd28e62f9864b0cf1287610891c293b7130451a836313b6130421a8a7b024a28745608495152a28e4108831b05fa2f244538bc4947310d451c4a959a66348c53fc435237929ee21a8b5516ee29fc24a88a716bd293623d849508a128e656b91bd15bd28766ab88ab15e5276e2608a35143a27bc1b189db098228e424a8125086a293492285e90be622ac901843519b611ec22a83d528e22b744538ad4949b480c21a8a4d08f611541ea954f14f617a499485de94f751c469088a71a61293669a88a71a4928e650e89ef06c6276c2608a39092a293251cc125086a28e4108942d06360f9417e8baa94c70844a394a4d886a28ee69391bd1a6d28769b689da93df130452f49db8982276c52f835f240610d451a8a1d248a17a423d849508aa0f5451d947113de2eb251dca7b14c5276e1af84c1149a297c51d8b0f13b612545944a918c6e18ec2db4a5f88f61142526c4c1086a287451ad4c52a1128c6a258b62943b2d445b684ad2971283e50e8d06941b13ac74d48718cae4834a2c8685089e516c1e9852b06b218fa3e1c7110e391e9e0929522898313043e187a714162b2c3018449011a126443880da941705941c7852b101b18d434447d197822ee484b8bba8f4f1f0c2608acb0c060d94224808d0f4e282c4068a0d0fa2283c5188b39149a29b2506ca5f024a4db4a3e8bde901b4534597880d16de13d4526922516e9282e5058acb0bd20d948a684351522283490683510a5618e451a4a0d941a2a544468a68952b19242ef8575152a28ba506ca11141a280c3228a958a06199a548cacb0bd2453421a8a5f024a51f42ef862b0aea132427b8bda94bf0494906922f06a213c4295863927fe164a505d14d159617a421a85df0ada15d45058b2c8f4f1f0c1b283630f4e297c4fb89e193c229845d98a0e94bf2b2c2f48365086a453492288af911a297a3d3c7c309820d8c3d3843506be2a44224808d115e049454a4ae789e248ba457cacb0c06337c4578d55149b29349064a91959617a48a68ae7241a0d341a8852b09522a449228c69298e2e4a548c125248a310c5484ae7a48a2922565c68b0d0a18d41a8852a949304949b6947d17ad1e9e8a68449011a1e9c5b3880d16de29249068abf871a29361c792cc9493425c5ba47a7a29a10d43d3865f0cae1a144e9c5e9100b491455f47a786be453421a84950f4e2c7c58a8b171632140480e47a78f4e20144e98b3316d617145b949d395fe140433391c70c8a2c0a402c80516c22dac5b99221039a501414183a6900b199433486450a022d723d3c7a715011f0e260952b06c620144e98a4906ca1f0c225808d159529264e9880515ce0d945268a49148a10d42b891f32a9e177c52385e92a652b9e40289d306ca29345228a4b0c8619942e88a2693a7274c402808d06c61304a95887108962b2e56584630b2618e431d863304524e32565c59b0b2a0fec9eb4a098c86047a4e9c4c1092a274a4ead34f28fa2ee24e9c80506c610d44ea89d306be28245888c51189a2a84625821128e649142f4942d0c4630c4168842b052215840bd831c9413282450f84f126322b9c564cac92a9e34041089473285a10ac64c4ac9959254c45654ae7959a340c563c2111779287e50f8ac704224fc48db8bb6958f46dc67d4a1fa36e2b1a504cb4b168e2d140e692450be62d2498c8a0589e215824e9c363100a27545028a09086a274c5738a1f1642549a5ded3f117792c86590821128e617445a1c31705fa2e6a590c4fb19f52b9e9ea8a1f86be31524e9cac9159a274c5504a0986c620144ea8a0506be2c42502ca051412287ca938d12943f282450f8ae71a0e0844a39942d0856327a573c6430cca13ec562ccfb0ba2325252ec7330d71287e56884fb158d28269ea91b719f928165a28b4d039a13ec2b049d5969e34545698d0919fe0844a39942d06be328462b842b236d20162608495158a13044ea8365100a281450f8a5d09e2282252ec66d0c6628d6231859294130d949ed8a5b141212ac17e84c7105e0f644638a58943f28d49048a1307b254fc9f84a0593aa0d944028a05143e4f5428185011455287e21a8a6d1466553c50f8a689417282c2c94a0594ba28d453884ff140a1fbc1068dc2958b27541b2880513fa13041b289f7086a553c4fa8463118d20162608495100928fe7e3866e93d315b41068594900b27541af843513d220140928a3f158a2b9c6318c652a9e318498c88c709e24ffa573cae710092c06106831c95cf0494a034ac5a80e319a51fc805024a28fc562947d2a4213d45cf4ac589e62a4e0e69518947f049451f947d179d28fe27981cd024a05f456284c8900b27541af8435100a2c3c5908b1b2a9e2c6450fc8c714170f649044805898227a4046952b13aa112c21a8a0b143e2d845af88052a9e2d743f793190cb2231c27883d907f6131c01884a903f9287e27991b694172d8ca598b3493d34db404684c12a5627542258b0113d2201459485031d42172c5ae87ef04524f824f4c64329092756260849515ce2a4c1b18a0b143e28fc1b28a1f13d22754108835f168650b24eac35f13a9) (ReplayFast.packedGroup 6 0xd9423d8455005e00b400e83d329d527f60bf84c1096614ac4fe89ef8cae27ba4fec4c11f8612cc29594f313fa405a504c2fb063128165b1954f16b927f626084b30a5605fc1a9844902ca023421a89fd0cb218fc8f9856d0bbe17a42dd862309324b6a4fec4c102fe3f0c259852b13aa059450289fd08c610d492285e90966112404694f109ba135c40280490cd6188c24c92db04b527f621a89fd08c6052c26e84d7023613c42ad8537168249d45324a0586a618fca97801b08c653c24fecd372a9e34c24edc5ff0b760afc31149d589660fdc2cd880529e105fe0bf8a4d02fe297c4ea89db16c205fc53f8b5693cb1304288951093b713044ea817f140a118c21a84dd0236276c8de947d1799276ea3e8bc693ab05fc52f89d502fe10d452689e5146a27f44ed49f58af6164a4f3c07b04bd27964ea817f086a13045268a3513b610d4a8884f114623a842e891c715f127561af817f13ce27d44ea836513c9281625a950693cb0d8c2c184c1154e27924fac4c102fe27541b28363146a291a4eac17f13aa279e22983c707a627d426049d582fe293426089d502fe279c21a89fda48a17a456049e786c6279c55393d493cf10d44f38c5f086a15c42f2826102e6485c1ba89fd08c627d24fec63d096a12dca7d835c93eb135c26e84f1023627f24f3caa713cd27560bf8435149a275451a914d13ea28142f485df0c4a15d408f8cbc940b1a2c34283750c82485c8dc866693eb34c465886450b9619924eaca4d086a28d451d89a9141246f4652417f86be05fa374c3c700ae100a0bfc17f2aa21304374817f07ee231c7e18435140a275453485752a9e177c4fa8a70940b0fdc4638c750aea281453e8aca940b553c64049d587ee12cc26e8495023614ac0a5843524ea231c69e85750bbe27544fac5e91595278e2bd821b0b291ba60bf84c10dd227d4046844907ee231c25984d709e214ac0b2849927aa278c565860310ae036a4fac4c109660fdc26e811b09ae13c44fa89fd9ebe199a4fac4c107ee231c25984dd0236135c2788fc30a56052c24a89fd24ea27ac91289f493fb2d749128b2893df0d4434449e398ee19149e546e9aaa205fa34ec57b043a16520bfc4c11f860d8c259952b0a561a740bf89ef13fa1ba44f1821127e22842374c435092a1ba46328aa5187e08449228a630bd250b4565842b27b63202374c4b30a5612540a58a0515c2084425986e8949313c48db46b38d66027a4f7c69d137505fe0a584351502287c24a89fb16d62c7c5b09221039a05f40bf811b050e13741ec942c8f7b02649da46e9a85a27bc18e469d86c6130437489fd149213047e184b30a5610d43de8a4713ca4ec484b84f104c2135c1ec83f9285a4be4106869d061e082e11e857f0415291e5238aa789e25442524ca4912c612cc21a92450bd22b2c55384d707b23e94a1685d104222a7a553c4f1154e298c2e893d518812a9e553951f153d29262598435149249142f48acb157e13c4a7e4abfa7aa470c33482110ba22aea524c495096614ac0a58abf023613642788667238e2924322914d17a12afe0c09275063a0c6456d862d050e1792524d3d50cce2bb469b8625039a4ed42f28285074d279684b93d52386084434e914d13c9291e9ea866723862994322914d0d3927f626084b31f8654ac50f445f8132117a4f3d3d52386084457146e9898212cc7e186e913e615c44f389f5229a27f432189eb0ba2198c9ec858893cf27644f346e989823f0c259952b143e243c21a8a47123649142f48acb092a12cc5b193e70dd2135a523c4b30a56052c502c1cd24ea046c50284d8943f11eca7a844e88bf117c0c089ef87b2046c26e47bd80261ef24e9c4f113a527566a4954f1a79274e08d93ee900b12cc3e8c05900aa1372260c4c1146a20143e88b4b1a060d8c5638acc915f0dfc1d047d1898228d41af89d306c627bc3e88365100a1304901843508f611541ea88af28e217a492289d5148922be23d845507a60f5421a8a1f0bd2291c32b88af2419291e9228d09189a34045dc837f28a5287e23d8365157e10d452484951592553c6278a1f148d29266848ad31a1e328410885c528e5274e40287d109822d1c901843508f611541ea89d32a2651c24e9c8050fa227bc260847b168e197c21a8b491492274c55f4a49886a54c45a74a0f95ae09e2453c6370b791f461af84c1146a229c524880509820d8c52f8495086a283c8a687d114be10d43248ac10bd2199c922926719f52b0623d8abe9493130451a8a48949f53142294a49958220142608435149233e48de8cfc949310d44c591bd19fe2b141ca48a7898229344028b4d0982229c8a68b49212e28d45a348a7900a130457d4805898228d445384c1100a195c906945908aa0f4c1ea88af869a18fa402c9ef092a1304453914d100a22bc5248a4f1ac22f7ca578d2c949f20143238cb50ccd29266aa8d3326c633c2457cb6716ea2dbc4ec8b04900b13045268805098228d2402c8a7229a10d4524865706ca1a142f48805248a22bc09285df28fa15d45e848058cae1a142f4865f229a10d44024a49949e130445389ef0922453421a8abf0bd20d949228a49115d293e2608a4f086a2bcca8984c1114e27bc55fc0d3011a2afc3454af3892227ba527c43513b72d6c8de8b508463018c11847318e621c72453c4c1149a))))) (q (q (q (ReplayFast.packedGroup 6 0x44d616786128e77420c73c91351ff21cec87754fda9fa2bda9f2c64f27c9549e616837717c954961bd83a28cef44fc8ae867722c1548e25d815d2a32547e5a4852eaa3314a4295844f02ba07faa8ac1590a5551362a6944caa2718dca568ac8a9e72e6c5cf850117514f9ea798622972f4f9c5cb4fd197ca35ac67a8d2f087a3f42a88d1c71755512e1bd8b7c986b30d41bd944a95970dec17f945089f713ec56555098a0a2fd2a83c37b28a52dd6586826916e953f66b5826918594bfe185830d00612b8602992fe89ff2ae457084ff15a153ee06280c70c2553d62a684b3298553ce240849ea9d711fc24f4dc19b8213ac7374c358a6e30d2a61c54d0a5e05649bf54b9859a08fa5cbcbf107022e5aa59c15d0a5d52be0ab80daa90b19eca428678a9174714018812b09b12d3659f8b61169a2d5c5978b32a7af4f5c632544da89a3522603cc0718195216a71837b170614d45c04c07980e0f84601545d99b20f8468d4b7b985a4efc5bd544b8a762fda582cb051781508629d8916a80f0ddc4ab54058a6e14ec4cd4bdb89e62f6a9ffc65d0c7d2e3e5f48381171d4f9e1bf837b17154f866068c13180e305c5978c02a7bb317429a8c6494bf297c609410b8216043431f4397836a0e5a9ecc1ed03314f5e6238c5d18aa2cbc61f53d386f648ca9e1c4bb0a554ee64cc84f513014ed64ae84f512b14e8625c844ea71b13dca93536d89ee13f44b8534f932e13d44bf4b718b8617345b853299fa645742759150a64303140618398a5f30974a1a8256a5eb17146b152eb85820e62966d14d110e0e349d951b987ce46e293ac57125ad499e2578630a44b17aca105221818e155219bc3370cdd47ae1bf8f72a3730f946484fc3871a180c3434fb38b8217ac66d4f5f892e123c06d4f5b85fa471c27894e509b13ca631c84b5148d13b62be84ec968315fc5a04dc387e213726a3c11b1a8d33ce108831d062e046c3168cf309b9351e1ec84de9a7b086411280309a77170ca0246698a02470c3d085870cd134de2fd914d26b6188a699c7210d55336ea39861b0506336a3a9c2a90ea534c67b989069a4f0f9c1f28c8e990f0f9c1f28c869a4b11fc2a74d23a41a32d42a74b4b9a762d2c6a34d2185fa4b5a684c533134d340e298867c99f701549994cf989e6546a679c3d90b1933c606180d70949339e7af867c968b18642f489ed09f22d12672d3f112553186630855c943f0b547b98375143e485266fc2c92429336e2b885e0996b4854246920c994312142a74c7d80da4c8225ec02f097931a6108831698c7057c7944c618a624f0c9064c5f842223ea628c33909dd31361f38fa4988b0b2413c4c43809e04ea5edc4f912e12f3627a897495b72b6c2974bc581ae127a5dec5771f652ede2f4853113d92eb6089814696ef0cdc2774b6f8bd218725b6c43d13112dae24284508c3b0b5430e4b67803600ac09d4b5b8fde2d6c3374b638a620dd49064b5f8a1648ba5aec5ed29c52d6e02c857708020f1412185bc947314dc51c4b558c6e19ba5a8c2d50c352d2e2f58d3e969312142274b478bd21a145a2c5310ab52d0611e85bc967314c43424b2f895a13fc590c3e1098d2c6e298914c9633006c0178400962f013412c4b158452166a588c6490c8a2eea582cbcd09fe2ea257fcaff16662d8427f8b4c95ff2bfc8e8850516492bfe594850316892bee5db8503173d2bce4d8897f09fe265a3b9c0130ee52bb657684f309f6265a576caf309ee2bb2579ccfd09fa3252578c4150b7520267e990c71c924474404913e95db13d465c4ae3890a121c4f64adf8aea17ac2f04adb890a154a56bc4f912212b3624691e4959713f44ba4ac9861e0c440184ac7887a46f2562d50908d52b062468686957f03642a74aa78252492c0e94aa587ee2a8e1e3844e95270c3c2bd863e94ff090c3374a6f8a66156a534c5371eb5299e32384fd0ccd299631a84cf0cd929862f68a5f8a763d6a52dc43d08b5291e2de85b90917122c20a4a3b87ee231a518c5c90c3d287e2f4861a93fb0dd41d049f78aee165a304c031061e18224f2c3f709391d66208875893c308442c749d5878e114a4e9c9d30b9a174c65f49d39aa617446674871809e02a20bfc3f70b25034e0bf80d2898314d433e445f839a15720bfc4c102fe12cca958fc3092a287a0bfc35f098227941b184b313a621c4295814b1f8605fc21a955108be2c6c4fb8b5f039a551222fc4b30a56052c22f8a3113c1274e4f284c1096614ac0a58fc302fe0d7c1a8920d13aa2c6c4fb8b5f13a62dda4eac9e5098212cc2958fc302fe2754472835f096614ac1a8920d06c6052c4fe8a319396259c4e9d27513a62a4a4fecd3315be08449f88bc893cb0d7c2608fc302fe27944fe955106c612cc295814b146233cc5368c7b1476350a518d14d148e28c4530909714cd28c6259852b029628c408d93ef20e213c49dc9376948f34cc84b8d3893fb0d8c260817f1f8612cc295814b13ca10d422f89fd19e629b463d8a3b8f7a2bc24fec435098205fc2598fc30a56052c4f2845f09f627f2518d2750302311404c8aa293fb10d4260817f09663f0c295814b13ca117c4fe8a11878e405a4fec4dd02364f544fe445f99ce296c22f8ade93fb31f493a8a6e82ff13040bf89fd0a0e11eca888a4d089e12cc1e384d693fb27f4069c4c101a6) (ReplayFast.packedGroup 6 0x1b3486346778b2a08341b2867710af2bfc579929b17f119de1b289e300461d041b583f31586045c08a810f02ae00940a585130cee215c320863e8cef15344f1827d27fe167419e839321fe44fc7e9915d0cee020c15981ab0c7e122c2ff85b30bfa454486380db08ea07dc06e9242958700c487a8a9b8112021c05f80c927b1297e23891a491535444a26487b8c6a18dc08c48578cce22a23a0c3fb1629008e1b8802281d703ac05646db8af20fd42c9430981c61b6a068c59b0b2a15e4200402393c6008c1848a4f01a2231c3f783f5041a1d0431185fd0bfe126ca98952d10ae0dac43d811b14be522c035934e94bf0c743b048b1902e4a6c428487b93c6293c46383f50c4617f42ff849b2a62215c1ec84d927de18d425b94ad1bda00c242bc4cf09aa158c2b495190332215c04488b1295d1d0606887ef041a008c46383f5149e0c244f187410e961ff4a45474b817e4f9a3a0c02301a2231c1fa8a4f13c6133c43d85fd2a5a1d04a7a95188e830d94068887b0bfa17a4463802309aa133c278830906d60fd42bb8a4f13c64f9c3a593f9259602fc0188199022a052c31f86410cce22a4a42874090f70c2431140d18046293c18489e31586188c24980d10b2618e42bc84dd0c2604ac065938881a32b0c18484930c46008c52789e307ea21ec30980cb01a2522a43dc3091586008c1fa836b0936293c1b2953100f6124c31185e913c613c426784d50ac615a40cc814b0c2654b4a8c82cd10ae096408a820d0b2218fc320866710f622a454d8a5f27d64a6c5ba4ac3861254ca527c3fd16290c260118309118e1fbc2bb83f507fa086c1208a4f148e18d426c812b03fe188457845058f1214143ba4a4f86120bd4463945700460d9427884d50a2215a46a4487b98f631d42ba8c5d163e2fc425782ff0c61215e2b4856303324f3c04488b100610c261b282e505e6008c1c98ac30452086c1278241049a215c2c986390af2135c26e84f1025610640a381ff2a5a184c845948906123f4242bcac300460d9410d859110ae04ac269953e90af2d34278802307ea2b0c1268b7b05ea08a40568365043609ec17282f305a213649f784b7149e07fc3098c6510ae21ec3d281de90af071c0ff83a710ad37b63bc878314b61e5a42bc85712ce077c6f688650b962162632c1991162539a5a6cac300460fd4127824d16f60bd411480ad0482086c1b2827b05e6319409584d503fe527ca968b4c98cb02b41c981731a92076c0c4927b0ad24af25bdcac3043608a417a802316f6164c31c857909ba04ac0ff849e96f72b0c10682f30ffa0934120824f043608a41b2827b05ea008c1fa8b7b09e2522c066849e96f71ff40568b7b02561354a4f8c0916992dee0568d492936127a561c2e505ea0bcc011859b0b2a0ff42bd823f13eb0cf403d825a8e831d04632402386ca4f8c01189f5162a231c2cd85930af22dec1b5820d1586188ca7d84930c260b349a7c33d25f12dee5bd8c17a6da4d3a5bdc0230b260d944fa8b15118e166c2bc82f305ea02b41268241049e09f45bd813b2a46293c287841916992dee1c981731a92062428791491c92457c87f8f07227e3dec81380df006a10bc03983410206069c0a78b2f8daa1a82561cb2f0ffa2b0ca91951903fe00c4582c0c90aa52b0e60b94330c8e2b0a454d4fd16f5008e58280230926188c1b2920527c6476c1b5833d04ba097c0fc82cd0b220c4c30988218b6618fa011c2f528ae0b94582920506ca20841148591049e09041268401115200a401183c527c213c487a94e70926077aa73c56b25fa06629f0d45704f6143c5a64d498332052c9f093d512ae272c4848d491249530e1bd8926982f305c8e19534969b457c8a890ff1e0e39248ac90c708de10a42d280df05621a42582d20527c60d94a739527041a164410d88a9062618fc3208aed298654f45a68b04aa7f0c4c9ff552786d6165431d863326f6013419e825ea9cf48141b288210452086c120840106260f141e5865d0c4216eaa19cb050cce2b0a410c2f305ca1fbc2ca863b0c6615ec9bd823f009a20825a6d3d517162d32597caff27e22bea582c667165d208619e825a8ffb1ff400993f110412bee57d8b04a7af12cc25b9230a4970314a1950f580ae04ea879d5271901426e0da8198a12315ec2ca47418e824f6a145c26905152a6e540929b1535422e259852f031a1372609d24b0251301e14183a096c30fd425a84dc95874f5c6038c1316c20dec5614edf9dbe426c1429090904743cc411908aa11b539c13b4edb9db643d47778289211930260468c08aa7b4f8caa88528950b0dfc1bd8a84aa7318d452353c382ba4f0a13dc2bd04f554de2a9852c9a370af413b4c17982e346a5e2c0c3178954ce9f39509a9f6188a603cc07181934be02c85929a37346c3d08d2ea57b409c86390ff227e4af47e9545d837648c29f0c9551392248c4838d4984d24efa604c3c700612fe66a48bf90a0630226a4c5012a1133d62298579078e1662597cd1b165e352260bd45d19e92cbe66c8cf5165e34ba561cac30a6a4f8433e86290c9651446b04ac395862b64a998ad084e317741384b6196c24a6c60b54f387a611325c5c31725360bf45c5430992fe270c18489c898272d5c94d8c1295f72bec28294f2aa672cbc55c522181864882603c4ab180e131aa98c49527f1)) (q (ReplayFast.packedGroup 6 0x1cb44098d9d006a027404d82630ad61ddc7ca84f10a0e15447c8847114a9098e140845700be06742b1847f1b2613649f78f2d29e6507c0828f9111ba0cfc21d84370d2a1ad40f88263054e09dc7b24813873a038437d855723b636440ce81d50dc21b547d58813020a054428a85511e62158c45288b89f570e7407086fb0aae476c6c8819d03aa1b8436a8d930eee1544798815101fe051a798cf310852368c28b8d9e9e633e7c28b8f9a9b27158c0e084d9096e051252ac51714aa4f5429e4d91a68652ea37dc1c702e605dc0bd94630df64d0c6c88d931ec63d0c2138f3e9b273644a3186fb268605dc0bd85570ac640b40bd940f1b26068c0cf8f309f073e7c2758f969b270e7401a80e11f55364637d9343038e476c0b9817702f636746c9940f1b223d8c2b192529ee314540b546fb86be1bea795c431084e3fc26ecd2c705b51bee0e384d50ad605cc305946301c2476c0bb86fb073a155c95a8f2b033e075c37186a326864d146ec8dd49e573eb46d384311f611beea3191db038e1bec1af8f2b09aa15ac0b9860b09aa05dc9a18dd920493cae0e3817b02ee03848ed808f073a155c7958d931d7200d40d08faa9e5705cc0e38f2b1ec715ac85484d89e57071ca079463268605ec37d835f06d20eec0b9839d099e158c13d95411e5605a40b7852908c63dc2795c0e100fe155c00c802d0806118c9c2819b03ae1b7c7bc80651e56103435a82b31ec53cae7c184eb1e5555060b981c70df60eec1af856307ee28449c28f7185e654ca37dc3b3038e1bec2b5855701c2476ca3184d526865504a07817b073a55140d08f711b3a00d47d54f719ee2552e6c8925389d6368a7b8c0650342038403f84291f3e3dc423a82ad24a555166cd8f7f08523e12aa0c17702f652ee6c9902d9e7e10a47a24faba036075a37dd46302f605dc0b991db0ac61bec26c934321523cfc6c984271e851bee0b9835f0c16476c0b9817728c6158c1b38fab205a37641fa80572402550401a83f502ee03848ed839d0aae550437d86e303ae52ec7d4c1a11f5155068eb8dd4a05b015c810c403005a04d27d5c05728c6476c0b9817707660d9c1ce83f11f5604d26eccdd9084e10946ee4dd99bb210a481e4fab8ac6155c08391d701c201fc7d58061033e075c37186e50d465504272840d205a408415680bcaa834d146ea4fab9b4e3eb42138faaaa7f1694348546386be0d9c0bd89431222518c4955535878611bc20955338186035c25055318132241aa93c16929eb0064a7a5519837a05a2a88c1c124f553f602c803107ea4f8237cc1f505061be237bce8d1d0e1bdc7454c138202304aa7ac02d0805539e017802d29cd304e0cf817b007a304c0eb54e786260f2aa58c9190a6e2492a57c0f303d952b693d81470186527e00c807aa90f120c1e6841ca75b168ca5386f50e6a175a006d3ad082600340089242a90b25b44d981cd11d51cc61e38b488bef1cc42fb544d8a8214aaa19c53f08f614a29ffc5fb0b6d4f8602c822ca6eb0ce411393750b294f6631c852b0a5e0f545a453cd890a11329ced1c509ad4e2617987ef0c46166c240861329f60b3412c934f809a01ea994c05918113b7e91784f118c1098613082871dbd4af62d485a322a9397e1558e5ea4db06c404480fb24d94a060d88168830f061c0d88169003e4ea2050c3c308de019404281a50d7e1adc39592870d5a110c955814d01412cbe01b810302ea03940a88b2f00e547f6081819d02a146662ac81a32331469608787628d8700dc36151a181ee158ca75518981e211ec23280ab003a11328b0c20d27e1457e1168258a2bb0ddc8ac4fd188ee07cc7e8515985fe0d1a8a8c1250631452609284cc9143430c27590c88d3707cc34d88a0916b070c45a42d781c60b5a87ac0e1231108ce0318232881f019420745f9810a17e2845c1a127393f4e13591fc914703944514bbd8cb22ef27e8c5a92502005273bc6f10d4a4c2400382369c9312542274ded8cae1a14167920c9a93088c3f74c75809201ea632c5630cd930d669b888697f3015c2004b7b81f64a7a58fc1e314692b0e16a83a494bf18049e64a3587160e2406d48578aee521a29ac53524311ff602980570331044606a80d70c1d008e1b7837100461254011874113c604441fb86db0b36164c106863909ba04ac36687fd00611b36043808d08d504463b9851300460d941b5874113c6044446385930c7215e413e841910ae2bb44fa80312786057423f855301aa0704309833d072645248af90ff22a244fc210902706821b345fe8c050be645824fac089011a14ba42bc0230222231c2c9857908320d94289836b158a528c5768856915309cca5848578a9a0cf41c9914922be44fc724915d085e30d4454411180460dac3a089e3022215dc2c8833d10ae031417289e690af0cf411f89f505ea095a088c1110046278c3a0836b07e62b0c25d815d08c614ba33bd1b3234210a473b41118b2a08341b2885706ca278c13e86770b2a008c3a0836b07e62b0c07f851302e604442ce854d067a0e4c81390ff22ba44fc9af86d70dde377c8638241048a28d488e8e4922b2017c0738a5e8223278c011874106d60fcc561811100460fcc20c854d06d6144c58f4b4d859e188a58fc33d26512bce238851729a10446089811127fd1b3619e8393047e409c87f913f1fa6) (q (ReplayFast.packedGroup 6 0x226a130c81304c20b5c1c3833485af0b5c33a859d00ca032c06480bf004a022c0448de11b1e0e444618243048e05146d5868306ca07946e38dcb1c3a38bc84482af0bf1371e0fa8dc71c0a37dc84482b50bf3185c2fc4dab9bea07d470184eb1b5537d60458daf09d638aa6f0d22f1186091c6ebc0c9010e375c6be92912279375e07180e1252237826c7c2d7078611bc03280c9010e009404580891b1e372c6bd8dd70d0616ec71782431bea091c01f81451c3a36bc15781ce9baf022c6c780c9004a38ac0a284eb1b5d363e6c788c38b7617ec6eb47ed8fda230c134884c9baf032c06480bf002e009c19c839106c60be48af4d8f810e022c1218247054a363c6be8df7050e1d726c7c0870eba0a141418d7685af48bc04680870116361c71382d71b1e090c6ff8247050e0a943ae4d8f8116023471380891bae167403e8e130b760ac40fb868326ae39ca16bc08d010e032476883af2521098640988b3118a15c413085e90bf623242e785df118a0984341874911361674043846f0786104c38c871d0d5a491c6c78ddf087a41cc28b8d8b1c2e090c1238e0305ae38ea839c087011237246b98243048e371c16b8dcc9b1f023404580891b9638ac28b956c84c3021c04585bb0486091c15287f104c2363c2ee8e3f9af637d41448e1c9b1f363c71f82891c09098604680870116361c1308e26902755a483980891baa022c71280cb017e204cab592550d0617ec72988c9068221441af836310d60be43f882d51c6955ae409956b13ea03340648554aadf0d04729556b8196032431e92552ad61a0c258556b811237540458e251ca60d74ab54813811237540468812aadb14b444d556b8682214292ac08b1c4a02347348e710bba2312839c6590cde022c71280871d820ce48398247048638d41528dfd05061d72839c59d011237540458e250196032400b80271c2207dc6ef86ed250e41cc6fe822d05020d8c1379254a0e7022c71281f7011237540438d8501960324143907304de0cfc92a55698f2a1e3c2e28774902714b4409889aaacf39c42d18e10a97f022c712808d1cd239c42ee88c5297e22daab2c02f005a0c4aa8cc51127f91e061fb878127bd4ac601684b9060314bca8c8528843b15ec10e93de823b0c0408e83188e734ac439c4b71921624bc09288d096d30da404a4b6596e22d942e38b68aac7149c8f255618c5a0c5aaafc5231355557623280f108f61282aadc2ab046d55663568798aaaf32540928a2aa74f03c423493a6aaab08fc12a55538ade1622aa6c125146555160e1856aaa8325f42e68976a9e7171c4dc54bb924608444dd54638c06188aa2ac5ff16f550162ff8622a7f327d42a74d09a80a34244d952b5a04a188a571cae32a59494e8658fd7065e450a3c2c5c70cc915f62f586188a474ad44d48785135e148c92989b08a471e144d792b51352148c2e789748a47148c19c8919256a26a42be89ad14c60d8c47e457d9d821e144d7865b0c3217a4343868503860e4406c82cb0b7216ec2be84148a4751549fc43d387a6148c22a5455a56a26a43c289af24a71734929460b8a5e182c29453f989de26c299bc01b266d4d1607392c48f0b1e143c48c34a56b4ad42bb859307ee26349a28b5f13614d1627b91c712654ad63c28789186a1272929d4e1126548961118594977b2ef44f651b187ee135a875c5c92449437e02f90dea1d30ad415882a92179437e03080651b7142260d2819d1b5137666ec92c4a04b27b49ad9214954f04040cf8aa681d7011c0754d9180a24fe252ac05709ad15ce8128a551b210f7e144801100121bb4356869905ae08542b983df0b11417e084810d0a5540b604582c916f540960bd8d9098ef44ec2d290be97df0adc11c4b9598ee2fbc1c08b94a03711dc82f500581be01ca800c1ef0c1a12343444fb1859209fa7d6c47d08353eae51a86889f070f8c2c44f4581f615aa7a1c5cd1f493cfe76690e9233a16a48d84ecd9d9a437c2d090ea9d9b16942d1919e9d773aec0bc81751d993aee75d817b20093ade75b8e949e633a647a181771ea53b2679e81771e993ade7a781771e7d364676481751d6d29560bc90008e0f3d5474e81771e891bee0bd817920191a3e45987f10422205a131c2a315c107560ea86e50e0d07660e380e123b61bec1318a55073a155c0ec86e30dc21ab45088f3126860dac26a856b08fe1b7c351835f0c161a3c08d836711a6233c18dc2ff0635304e01581348d1f0d7c01f809d08ae1a3c07e82f309411a3e01f809b05021bcc03f8f831b22304c6e68e371c6a422408283c30d1e38227c1cfcb1b62109c7e44f638052100a799c03501353cc637d836b11ad28462318a109c97042c09a4d93820a05426c8c03f261129560e3826309aa2952609c03f0de6515404d4a55a57615aa45cc5171c95204e73685171cd1098e07091db0df60dac131803d097e155c1ce8c131026071c0ec86e30dc21b1435681290f22027407f84571172133c2b181471b4e2954508852894ab0d7c0b748b98ad63d8c6c98da69027155c1ce80e104c600f437d901b03b1098e37d836b11ae071c8ed836b0df6155c131940f1ec6158c409954b102610a4a079343114b3e0c7994813a81e4d0c6ce8f2d087700d47004263a686071c07091db06d61bec03f839d0aae36440ce81d50dc61b8436f86d50d5a) (ReplayFast.packedGroup 6 0x32c082807d0d1e0d941b080a1004e08fc0648025002e0e64122824d026a07943ca808701160224258826f0b4a38946fe826b1b3909be043808b0112381c6f98d9704d70a1ca6787ac848b024403e80a10196009c11f84ef117e382c2d28e44820b024403e80a1019a032c0648369244a0bb4319860d06c60e4434385f911762192050c24f04a60b4434785950c7618cc050866f019603241c88027047e20cc4358851117e0ddc63b40a181960324045808906ba0dd41cc84ef074221aa03ec72900f9025ea6e8eb680fb025c050826f06c2032c013823f04b2083403e8d8b106501f60488b05012e02841378245070e09ac19f80cb004e08fc064808d00fa00940458089245e05146eb83170fd20cd40828e351c6e38746e68e091b6211bc15881f7034a490a082d0df0122160c046807d01160224169828505aa04146e58e271b5e17540d2846f14b90cd6046808700fa022c0448d7b1b0e36146b98d7d1af235c40fb846f034a52a218bc087066a0c5c258cd850b4a35e219ace350b4a382218bd0df019a032c046807d0116022408285a10b4a381c7098dc91b5a386c14282a908de069430686152475041686f808d011602247348e251baa38446dc82b103ee0a140d281050fd64aac3a986fd087e1b640aa426f819603241c88369117109ae0658027014208fc04b8361048a0e1c40e87fb05fa09641068316848b09bc04b40a1812e024406580c9014209b45828245096222e41c3886b0fc213bc121826a84db032c06494ab0cb612c2050c0910aee025c1ba80cb01920e741cc865b0b6e16f42fd8b050142092c27788c91ee61fc2050c091012e032c064839d073215dc32d85b70bf62c141c8836114fe0282135c087011602f671f80bd1aee0a0c6be40bd850a0a1c6fb40a1810e022c419881711921fc416a8e1d1afa0a1c9f8409781220234043807d011602243478729066a1d3c41988c510d62104453945f10a236dc1bb8dd11c42360472a8e331b6a09ac134826d01c611bc1e181a5020a028405e925b087a1b6404b8150914f021c0458363114e1fc43f782431c3e35fc1428e309083024443588330196022c0138089117e08fc3e5885106c20d7440b863b100f45842ca47cb9b6e0ddc2d28e0c866b0244394868f0196009c3e58a7f047e21942fc922f241a201c41c8db70b4a0cd470648078ac60334064808b01120d7431e93f88f971ca46d588c1241a14c491784f10d1e158c403855b0f960d9442048078ac613c40b990af010e0224a6791b701160224420836106ba282440348c181221ca406680cb14fe184c2fc8623117517e606580cd0c26009c11f85f92acd22ee06580cd0c2622ec460882d116e17b41bf8e5c9b570244394833f1b5636dc53f826184c217e445b4db781160224712956f1ba917e62d285f894ff15dc32c85bd14fe1fba6d5d20d245e195c19f80cd017e00940139375062636ac2b18db70b221b3424f4db78c7e164c267850a9b57032c0138da784b21fbc11f4d8f89d644ea122c2450fdd362e9f88816960b021c045947e918742f42d2913081231ca404848b98196032404a8390916718dc73148a78b76022c044835d1cd6229a456ce870b0e3a4a409c08d011218d42974729817e005c03d43358116022470383411b9102460488813066a17e42d288ad105a22dc394836110160d8c5d987e88e53032c064839b04c11bfe06580cd0c2517e606580cd0c26032c013823f011a384c04585f8866b032c013823f011a022c19a86ff1c2617e62fc8e1b0b4222da19ac3350dff16943ca4335804a03240658027047e0cd40a28dac866b032c013823f011a384c23780871af202246e4808b1c0e019406680c900fa04140d284eb1c2e1a0c70682b30682139470a85630a9e14540aa86d9017a038c9cb8e0884c3517c0658027047e0334045861304c20cd42fc85a5105a23041c088448bf3381c2ee8e1a866b38842ee8e5c84c3032c013823f011a39546dd8e131d9a0cbc416409184c20244137c0cb019212c20a9c17703a50246130881300ca0234043807d0052005c04580890f4a517c2fc83351f5e22cc6d38d711b5e36fc6dd851708ea0f0c048844308ae11642018db681230acc28b83410e521c9c39586ff0db21afc8c981530122003c13748b38cb20c1ca2f85f90b3a021c012808b011213ac6c58ddb1c560d0415988b30e324a1c36a9415283e380c0b981792592368a459c08d1ce60f0c23780891bb6021c6c58065019202fc01480170826139421086771cca100c2028457094e13546d1868f007a07b4a818dee8bf30cd46da84eb1cb10cd632c8c65019a2c1216bc37f1c8109862ce881304c2221c16b83351166231446485cf0bf21a3e1b4835f012917e6459831510d617e41b1885100ca0234043807d01160224419945f06ee360472a8dd11b6a388423783c3020a09b420987190d26010401f942c8bf321ac46480cb017e005c01382f90fe208b434782d51bed0cd6906922f110e02fc2b191e085af221c16b84ef06721d8216bc8b3118a205c1b081231192173c2ce886b01120d844288065011a021c03e808b1066517c1bb8d811caa37446da8e2108de0f0c082826904da104c3f88719043e1a4c01f8dfa84c3098427788c5011a022c70f8e4705ae177472742d784c2023472380891b9e13bc34187491172)))) (q (q (ReplayFast.packedGroup 6 0xc0ca2845738ae63ce23e5d41918dd1f165ca8c2506ee2f723dfcbd918e20ddc61047bb8f762e4c1c08bec8f770dfc1bd8b848f6f2e541bf837b170d1ec65438a85152e0ddc54e47ad8e9e501c4b647a58526097a3a7c74f127d1e765cb90f28f2f2e441c08bea8f2b03940e8478f8f1e0a1c1418ea88f1f3a941428fbc8ef31bf44cc477191f2233409288ec8ebb0efca084753837604623a7d4c312511d1621482d28dfb519449246d986f60dfc5c14643884641d22fcc56301f60ed40db81ec8b8f04540b4450581ee31d218bc8a911ad0b5e2c38c9684d70dfca2542619786303c1bb8c5682630d9c1b58138824703d49a740a18aee17ec32d80a10b6d047e324811e812b18e431a93fe80fb01f40438089012a0c5c16b82610262048c28288031022203c13585c70332202c3d885771d8e489413487da8a0b04c413082d700fa141413586d91132171c3f788908a0b09841b68123067e0b5c04a850500f912c64fa8782824704c42588361107e0dbc09187b70c8620e2098c4b10262098416b807d06c221342e38857108904c62588131067e098404a836d00fa0b5c282c5050b8e215c043808903321f3c45b8f470fd104c616b83170bf204c4408836f0fa904c62fc831700fa009400b85d30262530236cc22704c104c63ff81310f7d17e608d8261004a005c0b9814d026a04dc1b6826d03021de404c875c84c30b5c1304505810e02240cc87d50fda3b1a16bc2d706de0b5c18b83710fb60d941b587f70ff6203c13491830fe50b5e16b84b1862e1d8216bc09505ae09ac1b08123096217e42824643812a0d8409185f98eda09ac06580c907223d2c1bb87668a0b0b5ca3687c526a601f2258c1230f763b1c1b0883906da12c4134886889630d9c3f042d789620c5c04a8025002e141409a82d68a0b12c41b687830eae1d741b0850528ee1db2282c3610ef20234043808b011202647798eb5087a053442442d790061ec4400880f087a0b5a258c3170ec21dd403e84950a0a025432f85cb0ba21e3c24a8087004a005c044826d026e144c19a88570f9d0cd63a28f30862f0c5404a807d004a005c18b946d066a05cc09a82d7074e09b43c785d10ee90e9e3c18779087a1e5a16bc08d010e02247a882d7201205ec75f4335812a021c04487570332046c1b291fb0ed90c5e18a8017004a04ec18b8095010e02240cc877f00fa1e3c18c82fd1762209218bc095062a005c012813b010e02240cc877f063218bc17e831d041a166c1ec84cb10490b5e046808701123d447a0426d87ee1b3204ac09500fa1e742e9877484c31e74a40807c812b032405f826103da079c1b483650129098616b826d038e032405f8495062e1a3c0f2833505a209841b883650bf20e9c258885a8bf30e9c3fd44b1811a022c1d3885f10c21f8441c8869042251a2130c017004e098219ac0c9017e1a3c0f2831705ae005c013833506e208b219ac68f05ae01f432f833d002e02fc4f343178d1e125406480bf03ca0dc41b282d704da071c3bc831710be20e443487e10ff610f4134929b13d2179218bc08d010e022c3b0876d0f061e5c3ae83a7253610f413482891de50b5e06480bf02460dbc0f2426d819202fc136868f03c909b603e826d03c23cdc3a4853128da1eac16b94bd0ee10b5e32193c5104909b606480bf06d607b2135d46d004a005ca60426185da08b210fc0cd01920234044953680fb028403e410585da188a050c0cd0052105203ec31704c20d8406580c9004e08fc091839100fa214441c8845067213bc42a826d18ed01f61308123062e01f4037810510d60284432412386c2048a082c31704c201f4037839d05ae1e94050c0cb01920d841c88027047e0334046808b01120ce4277825b066a087c135866f102615543098f3f0142434c28b81050fc90b5e06580c904c20d841ce8391062e009c11f807d00de22fc416833906ee096c16b821f0fd209a445b431784c20c5c1ccc339060d0cd619a886d10390cd6136837710690b5e043808b05ad0c5e2ce826106c201f4043808b10a220cc1b680950fe222e44358377118a09a416bceef006a037c046808b220a4e9488142d3806a176c802826f8e6a1aa2130c07d04c21e92136c37b06fe206a135d02b0b4a4052130c68f019603240438025002e0224130826b03320d9408d813b072251b416b922f048a4832135c68f019202fc0f6826b04da09bc336865905a50b5e3b087830ee21eac3b6853b06f6339a169c3650ee21eac3b687952a0e1e5a137c0c9252109b69178565241909ae06580c926f1098634780c9017e079400b8025026a021c0448757012e10a43ba4245819a0324a3685070a9d041641f82691129028605085a30b4242d2050d1170b4a42da048c5a51ce101f6048807d0142041412787ee820b15dc912824506be04143f7824104d909162bb8245244a0252122c577019603241c89225020b032c05f82f90fde221c1268a7f106621ac16b88ca814301f404880cb010e022c013823f01420414347826b11720984122824d04de12c41698317050e1f743ef87cb0fc10c5e6fe85a51be50b4e71285a51c0d09be45c808b108a20b443288b70fd209a41bb8e2084c3041413588b9012201f405080cd0196184c2fc8261297d09ae048807d0d1e0284045808904d621041ae86370c7628fa135c091017e) (q (ReplayFast.packedGroup 6 0x94006935b01fa3a4496d832f1d1128fe23e802d08292306006873c9177226474448ad8dae1bbc0fb8235865e08d2448c2010b52535c42a470f801a1c3c74e486b803e009400680dd253d21a6006927a90b70cfc13f484d801a13ac74d84e50aa6158c74c471f81ee35bc2148078822f1c7c08b8e9f055e16ba08bc4810e3e0a9c00f80250056003406d811704fe3a2c1548e8d109a21a442d484d85ea183208bc025054e007c38f802d003200ac5648117047e20862d68820822f00b4012801f00322b2438f82a70056003408984bb022e3a0411f85b51d2a206c275932d1d35206e1b1843306b91c7e00f8e890deb0ae474f800d09022132138c2c3253d0856072807280131bd492f871f0d3e104c004807680430ad4138400d80423a34006881b1add008606180211d120aac74e800d1ade03548ed807b286a22b400d801d00663a1c0f9886b046e1bb434c821505020a0c13c8e8a90d716742d291dd1d291b4620d8e94801b3a740108e89001a039474281b3036206d47408e831d220cbc46090db0da247d400392470d4a29742ce8bee85b71884252400d85b60084744819b10d63a542d28429001a0adc5438e9090d747cc74b808500423a2445d8e9b05b6066c06b886b1d3e28fc03a8890947f02140108e8900c6066c06b80c30d3e1a9435186c90da6512437281af05620aac7488e8d036a06fc0dd8a3f0c423a147408e83094a506c28b855702aa460c0eb49e984fe0d8c13c49e7a89e09fa16dc0d7018602dc45d8e9b08ea11c474a8e97079a0b6c2178e9308c62f1472484a085b702dc45d8e9b08ea3a5416d869f00f122ee0108e89033607040e18e8124ee3a4216dd25f0da602ec0108e8905b616746ef823704723a2c0f8800f11763a041978e9103863a6c23887f29177066c06b80d5037207047418e9b08e23a5c1e6827f08aa0cfc9b242db816e0084744819b11763a4416d8e9b038249dc74048bb83863a6c16dc471290e3a5a010c5af0042080607480e71d0a122c6b7402181aa3a3c12582431ade3a1c54286a70e12008474882011d0206cc7428e2924e23a2c140947884033a3c12580211d220ab46b78a850d4e1c244f38e9b0d46017c1218e8713d21b4c364820111763a7c7428a9705b613ac1418e9523963a2a010c1bf150e3a0474a82011d3e008488d4a97833606cc0d881b511823a04741941b1d220df41bb808102aa14e435c4a87837e070c5068e8093d31a7c4f48a859d3a16bc06b80e7273e01e4749842926723a5252ec077085e10a474984171d2923060d981b1118128fe0df81bb1183230474049e7838606dc4f34a0988ee11cc74a87f3a3e63a5a100c7f3036a080474249e98e3a35ba3f9c71d0fe6020474181b113cf22ec74247f39ade3a4415d88bb1d0a06c40db8e831d3611e44f380391d0e09043f980e71d19279e0db8e9b08f20aec030819b24c6039c2d7c8991d19080638e81c31d3611e40dd8e830336035c6b780e50b5e080474e48bb913222ea460d2611d0522ee06a88b79d1a229e6b78e91073e0ab407287e91d0e3764140828328f23a2a44cc2471d1d1fce040819b0fe64b022d7c4eb11323a52100c0d701aa35bc15a82bb055e3a2c7488e8d040206fc0e18e811d36090411f84eb1d2a16bc99c8e930b2e22b4217897691330204960803b11234ce4749486b80be0ae42d1882da4861fee35a8007221d1c3e036807d01b6507415382cb05823a2c7448e8d03ee21ac11b80e70dea1c3c9a685dd0ff63a5a010c2011d1607e47438027004222442da8869105a3a52448c02f293a3a5427584e51d363a64424c1c3109120e6153806b00fa20e42ce91bf047e3a2c01582a91d1a4a7474084eb01fa4d6474d4839816a4e943f9c03910b5175e74983bf0bad122e245871d84963a3a245c8910e3a122c74a471d8fe63a6441c8e9b262e3a4c4488e891d3a01f403385a508420efc23a84130e3a491c6ef8e8b0592226474081b316f522663f98e99107228323f9ce9d11323a54448807d01e6019c45380d509ca1fca453c48127464bdc74084e31d3522662458891a3b63a747448e9f1d2622644538e9908561fdc44848a79d3e226474e8e890b46229c74388ad294e1bd439a85690baa197c28848a78096478a44cce9d0c2e2072448ce87115a4eb2436c42f083a0f14749448ba3c60074245486b80fa16942d18e9526463a7a434c86901ee35ba434c1f5041a16d474a8e9d0b3a03740638039085201cc9d286a11d2e03f434c8e8d0506085445683c708c6113a432c55703ad0eb61d6910090c313ac3f5485f80f235ba42dce8f04863a1a42ac7f71d0d213615582b11d1a4b84745484989021a0c2b18552908b0f448eb4841a49a01e241fc3cb282d20e607981b70aca4c1c1b594ae906b169474e47df835a06a43ef8e80905b4d64506482587723a3a40ece8d1037094c74747c385060b722ebc5a11d2622b421094110f86175a1e9c48507a520460419110901f3a2ca068e82901728447494803a6b2200603e8e9c8ff7120c03685a3283a3a2c0fb8ddf23fe497c141869f1d0e545c2318e93273e35bc3fbc2511d1d1fce93d8e808fdb493c74047eb828a3a023f4c2431d1d1f9623b8e9f26b21a0ca2d8499271d1f860cd927a8fbf503c74141d5873e06840ea47dd81b61f6e23f93768fab0bd407b825e8f9f) (ReplayFast.packedGroup 6 0x122c742801f059a0b241678e891d163a441cf87f71d0e1bdc37c8fd3065e1faa05bc0f71d3a01f42458e8500ce003474a80b704e23a7c24080db059a0b241678e891d163a446ef86ef0e0a38a442a42719d2a3a7430b87f723b6175a05bc0f71d3a01f4033800d0b4a16847448e9f059a4a7a00ac3cf09b9004692f8717002a0044a0840b39d0206ac3f640099d0201f41008e8d001a01bc002873d1d2a039474280dd00124dc4506400984023a3407288251d0900166b782011d1a02dc16182bf057a3a7c7448e8b0b46377c0028e9508520022002cd6f10d23a041008e8d057e3a241608e91065e0b0c74f85a3057a3a2c6ef925f0d3e1bc48fa80b30282001403b842f26863a4a11dc1a3289108e60d587e11d01053e07e8270822f3a146b78117029e3a34747885b016e02e40358155a4ee3a2208bc801001a045c16192ec829f02dc05c800d00d63a2489480131d2201e488086a5073a1b940eb8557029d045e7428d6f1d1a055474482391ade045c45342399d0a35bc0aa8e8908da003408b86830aa600342b193b31d324cd42da84e51d29055608b80b7017202ec00691291d2244041ce814f0aae4ecc0eb93350dca167473b414f8d0611b42a94117859a0b3c74491291d21007e0168a3f1d2a053c741801f08da11d4237871f1d35007e34b8e890ff63a6c51f8e9510d23a0400684e51d32007c10083831d1a03642b18a5d05860af42a78e9f1d1616a411d95010e85007e51f8e9510d23a042728e990ff63a6c0a78e83003e009408b819f03563a1474893a30aca031406c930323ca0e240ae91ee822f1da434b8e8902aa3a4451f8e95106a1a5c744814f1d0621a47408061022e00ac40892431d1607cc1ad940b281a3a1ca1c8281073a48f47464155947e3a544348e810d2e3a2419782390fca3a7c0aa8835022e1a5c9348e888fcb1a5c7448a3f1d2a045c2d492690ed31fec74d814f1d0600b40428e970d7f121435f42398ff63a6c0a78e83005a036411c80850e3f3a5c35fc52708a908e634b8e8910d23a0403081170d721bbc11c8e9f05924b8c7454239947e3a5408b85a904711a5e3fd8e9b0d2e0b1474582cd1d3e020c08b82bf1d1a08044348e8100c20b2c74881ab0d7e1cac3a186b50dbe0364006871f1d0a0e7c0d588650a9d1d0e0a78e83147e3a5428a852722963a5a38fc697058a3a2c0418117057e3a3410088691d0201841658e9103561afc39582cd1d3e03643fd8e9b029e3a0c51f8e9509ca3a642b2871f23ca3a5c28a914a8e3f1214ab146978ff63a6c1c1814f1d0628fc74a88691d02018408b801f004a00349d1847f1d0a036c0cf84e51d32158c2a785271d2e021435a869f0e3e3a721c1c01f004a003406e8a1482ab053c741802d0056020c0428e8b1d2e121c13f816708a9053e51f8e9510d23a04506814f1d220094448801f0ed20e0c434814b10f628fc74a815508de3a5c3f285bc82ab1a5c74f814f1d221a0c01288911d1a1d0c00f800d0402213406d88691d0206940408061022e03fc35b86d507360cfc0aa85152441053e4488e8d07063a244348e81065e053a448c6971d3e007c012800d05862134972485b875a3a42426c6971d3e21a47408a3f109a3a523b4c6971d3e21a47408a3f1d2a1da4426c48d14191fee51f8e9510d213ac7404769947e3a544348e81001a1a5c74f8e8d0e861da41c18e89065e3a445068025003e526406d47699d1a053c74886971d3e21a47408a3f1d2a007c01284eb1d3652649ac414f8e8608041c18e8900561da454b814f10b63a2a3b4c8691d02007c012800d08da036c07b80fb1ade44a4742474384021a5c74f83831d1221a474081a5147e3a5408b80ff005a036416782c91d223a2c1978341115a2a5c0aa846f0a2a115474b469787063a244348e81034a28fc74a81170b5211dc34b87431d1a0804426832f150a3a423a1c69701b228fc74a83831d1221a474081a501fe003415e82c11d163a441a0832f09d613943a18e9b1d321bb436a876902a91a5e34b8a3f1d2a11dc1c18e8910d23a040d2808100c2045c35e9247116e3a3444880150ff635ba45bc8691d020e0c7448e8f147e3a5423b81a5022e020403086bd248e16a412694a71d0d213651f8e9508ee21a474081a5022e02041c18e890b5249a234bca3f1d2a21a4740801f004a003406e80db08fe28321c1c02b07061a5c1008e8d0e1b0afc11f469787061c344348e81034a020451f8e95022e213474f8e8f04963a746b785a10d2d21ae23f85630a9d21361c1802b29711c3651f8e95005611dca5c8e9e8707052c4348a3f150e052c1c182cb0e1a21a474081a5010228fc74a8061022e007c012800d09023a7406d871f0d3e1ad423a884d0d063a6a386ca3f10d221ac5434383916e3a720a7ca3f1d2a21a47408081034a03fc08b84e51d3213ac74d80610d7a1c3435b86d521160e0c0a78e85073a05cc9824a97947e3a544348e810102069407f811709ca3a642758e9b00c21af438686b70daa4d7c1a0931b02e6422c1ce93051d0922de0a58a3f10d2007c012800d150e0b3454b846d01b603ec07e80f7116e3a1254bc869147e052c54382cd10d616744348e81034a020451f8e95022e3a3c12586971add2a1e43d8a910b6e18e408c4a8585820b1c7468e8b0402204238ec71d1d1129764348e81003e))) (q (ReplayFast.packedGroup 6 0x1c3e1e884148e17006c01581368df30b2c9b046f7818a4dba37acb2b16460f9c59246f180ae4d42368c8e31322049448e46cf8cb61a22361d3270d111a6e15982b720891a5e81f8ec5050e4112348c377070231022fcc0e9073e0d0437c45d782061b0a2d7c471284d122e1348ade875f04240b540ed81da0eb602780aa870b0f4420c43838ba23f92164d48503d24172002c0051a9e0b242e885cb1a990b266a782c91ab10cce2a195148593160c6a792f4858b070c44342bf87aa114a15ec2e528c50ac61fc84dc84e300b400e813480d7023403582cd2a8d08e623d846508a100360068f011dc20a0c77a42378a6e347211ac1bd1941080603f82a9050a48ea0d7c5c10c3105561588810822f03f48f040c1a1de0cbc7fc40bb8666138c90c40b78ba2163a059c1c30aa501e696a846a80db0b3ca1f406981d202da033c74f0f5a0dfc1c08940803f0404197869a80270cbc39f86cf17dd003600690f9050e4272006c289050a424a005c1bb2135001e161862105f100164ee8cc913be3352001c00300163a240028e91055a16ba002c00b1d1222640058e8900ce35bc00180bb000a037474682af0552001c74f8e8b1d2a3a748df88390b3a3a5c876880a8017000c00280c10de9001e00182a91d160abc74f82ab23963a22001c00501f6000c0038e97001647cc74a400790d23a04033847308e2001a005c8691d020014033847708ea03ec003ce9f022e3a6a001c06d0016000c7448007001a3a3400280dd00ce35bc02f9263006600ec01c801f1d25001e04180811d163a0c1ad92588007002c4348e81000a03740338d6f00be004c1ce80030d3e1a9403486e51d0a067c3ca86b501020602001c00501ba019c6b7930900da000c0034069875e3a3a009c00b10d23a0400280690026001a036c00510d23a04009c19f0025001e00280dd018e019c6b7805f0d6a1ae4931869f0dde001c03c823708221674368406981060204407400d81fa0012005c8691d02001406e80671ade3a440d581550b5e001406e80671ade21a47408e91035605544348e811d2206ac0338d6f00be001406e800b0d6a1a7c0068e9300d200cc01c801f9d0e07e400280c5018202fc0338d6f003e08fc2ce803118120f1474b8e95257e3a72034c8691d023a440d580671ade017c00280dd0016498a006c0671ade00ec034400b9d2221a474080030016003474380690d3e497c11a87e91d1101a600280dd00ce4c246b7400d800a3a44006801381f63a12006c0671ade020474180851d2e000c4348e810356001406e801f001a0e7c9c592c502e61a7c35281690ec61c2c372833f1d36075c29b8384800b06bc0098e9500da00140348e890556019c6b7820100be003423e80b31d3a01f406d82c91d16020c11c86b910221a8c2ce939f082e3a4a11cc0b300263a54036847d001a3a7403e80db059e08e474840b380d200340028e9f04e23a4474482ab00ce35bc100801f028a02ca138c0131d2a11f40d780670e1e35ba0d7c0131d2a06bc74f84730fe506be0d78e9b000a01a474482ab0402019c6b7886901663a440098e9500da200a0d7c00500d23a24155820100ce35bc43480b31d22004c74a806d001a11e42388e9f1d2e0b3c9374013803e00340d780b9028a004a0d7c0671ade001410080691d120aac41a83831d39004e00280691d120aac0338d6f04023a0474781af0b3a004c74f8e9d070611d474d811709ca17e474c4013835e16740338d6f000a01a47448e8105560804006901b08ee109c009881109d63a647458e9b0ac611fc8f08553283a221a0d7c00500d23a2415580671ade080402f81af1d3e16a423b8793105906be740800500d23a240338d6f0402003474e85a508521e4c72f92971d36045c0d78e8b1082377a0d7c879205901a60d782c51d160b3474f80050402019c6b78e9d0c2e1fa4743928f00d217743828e970d4628449cf8e92835f01ac006926f1d2e09c40d78e9484e301ac006847d04e106be035800d035e3a6c23f82719002036a0d7c06b1d3a00140338d6f001a01f406d84811d3e168415787df257d01a615487c2800b0014746401188c61282002c0051d39002603680db00521072002c8bb000a01f400685a30b4a3a7c74a82c318f900160338d6f000a01a4035806d1d0200247448e95085206bc415832f1d223a3c1268e87007201cc34f801104e23a7a0d7ce8f000a06bc036806b0b763a540348e8104e30eb450641af80ce35bc0358e8900d2002474882b7016500161388e9f00fa019c6b7800d09160afc74485bb057a4b7c06d8e8b000a0b040418ddf1d221bbc92f869f00f2019c6b7842f1d264d1c50481af1d350afe03e80671ade007c00692db057e3a541208e870bae051400442bf857e01f4460448b891622ea2ebc0671ade00e400f800d274a3a5c24288611d35122e1388e9f00fa019c6b7800d05720af496f80db1d1600146ef925f0d3e122c74a84770705122e0338d6f10da019c42f42bd857201f40338d6f001a036423682bd07061cf474a438388521a4215ec0671ade21a4004427180fa00340a740b7855e1ae2033c81d0fee3a741388e9f00fa019c07b800d016e11f406d8e870e3a3a7430b82a70402122c74285a303e608dc8ff86ef05061c14745914f058e3a42138ce9d00fa019c07b800d016e11f406d820105a2) (q (ReplayFast.packedGroup 6 0x28b41a28cbc976f2ffc5fd8bf517ee10f4a9448619c7621846498c9b192e10f45db8c990cb649142f48ddb0d092ede44f8c9c90c321847218e5f176e32ac6678cd5195315c421e84ad07ce131c7d291cd2762198454c4bb790c2390c72f83e7176e32b47a18ca8976f21847218e5f07ce2edc52d89d2976f0f9c7d28bb719a1397e65f8ca5095a47348ea814d0a6228b41a2c34504d20dc45584e4397fe2fec6008c030b9a3132430c97707ce390c4308cd49c870f9ca5a8cc71e86332a71fd51d19592edea4686250cc912f601584bc8a332d445db85189c7732446478c890b9a1994719c649173138c61f38e2f95ce1e82715d1972322145c81a46f596662c9437a88609c5302c4414804f09b9388664f91b91985387e488821112ed2abe4f582111459287650e8aae9c3b195c2838e129c2b07344ba4e138ee6150479b8d4d1c0d3826aa68c9e9c0f15043424e058a8215aa6ffc4f717e937eea88940f0eed0d1632d86cf0d0a0dd42f483450c5a17826fbc1b1030a07926fac3f109ad0d6e1ad816c9be715d48754a01857228026f0c3bf07d5376e29891ba9bb3129c2838f6a9baf14540a84dd1895613c42644dcfa30a435c2d29176980f0ddc60391829b9b43840cc4d679ace3f7a6e5c6470cc9372652b84c69b8f068c0e94dbd9ace3f726dbc4b3239136d61ef91849b6332fca288ab09b5f544493e920c9b5b059c1b94daba30a45ec2ee910883f315ec0fc85949b17362c8b14da1a33a365e2758ff49b1745542758fd69b030d3c92c49d393a63554a7b8d6893f3022498e49f393d627e42e789f2861305dc1844d7f9e1205ec8304cc99b7a2aa227fccc909fd35f604c80029af70a0c76c439b8d0a0e6a15acd7b22620ad487b4d7b85520abc88b4d7980fe021475f4d77a0ae3c040bb90229ae7020c03f80851de535be8e284dc9acf359c27584e322e1359e8b984e522f9358e032847725090fbe262804507dd358631f8d59897612e40184a978c722a5a6a7c6870aa93536344882b0ad51e1632287849a2f345c8a48b789a83104404b4d379b8239f2693cd27034a067c0d590029a4f349c0ce81a71f69349e7d48fa299cf158c24e4ce180e6277401b800296972d2c6a04cdd81163fda1acc1bb06b2171a50ccc8b19ba0f946744a0181be406a4ffc9ff1402286266cc0d3279d33262818501155d32be0d181ad1f7132868b392bd219531f64738125124131c601b80e5261131be07e84a48d2713ec4bf43df8d260f7a620c0e501be3b3a612c4e109c63f6a2dcc6370c7616e2610c0c701ae0792604c53123a930168d8863927bd2fbe27c84af0a6648725f6c37111d12fae33684f11e752e1e1768b870c452f760a68a86970f0dc41118b87255d2f6e256814d285e13242ac922297b309ac6024bcd890212925d8c8b716591bee37d8ed702ea3b0a5cac0171ec52e4e0a692a09723088c176859b0c462e1e34e93a710012e1604382a49707218c1524b47823647ea597c0250269288e00e8ac494270dc4079930c93ff28044ff4221842e08840184a019426288c1c08a009643262c0928916950b2a144864b059e8a07942b54adf8ba63f9254ec99711d204944914a97823213b2543c3772675284e1bd837714250bde2e382f702d12a164698125128d29be0e69460856f0adc15990b2935b48ac152485b90b626b252ec9af12d207344734a3fa516350a3dfc1752a491eee3dd87be942b0dec8ac4153833a054a415c0fb105528360ce8b2e9417112c9584a09836e4dc2460c02b118122ee31c88ba916f22dc4434309834e0c224efc46f29a1084e07e8212800f03f400349dd806a40120c8c17523f903b60c880ec82e306e40b841cf80c2073a460c0192a4522ee25c9538916f52dc69b48ad8a96282a00ac3c50029229e657853719451e963d2825c846b149c11a489980aa486a0a9c0e102a5224609a813900ae4ff243dc2851e6521e61b283711a3521b602a8031284a08b41fa939c802311ec008486986b6030c06283712119026e071927301351d76210875c870b18cc31d838490cb04bc09584ec90c313dc903485fa29a1be4443485ba9fe259a42ac5c3198d18be3178346909b0e4c8a14841968e18622a4c54926ed20e623f80c30aa520d628384d88227041c08984d88e6f1cdc92884d8905b4ff450893ce9057120403648258a0e500a40ec5c50ade3e0a408c4ab16411bce1ec88c683ab03a40ea46ed8a8227b234ccf45094105f6092817c8d271a4c6b185f31ad11a4e2f685f11ac10f7e6b38d6d0bd635aa16dc07f00be037ca76421389020b6a08ec1f300c60a2401f807f0dda0f7c35686990d261bcc08e8212901f0264148480b803a475a401c57f04fd200615283631f611fee2f881ae8fef2f6c5e6898c8e3f135438f478f8ad24b2a047c08f0f1e3a9a3f9c0f903d90f46ab283d08fdb015c26a920502750d068598341217d1fae165823e864f18d419386708fd3141c33947e58482188a3f0d5610b151f7e0cc836527ad16ce2d98821245a0c4a0eac1d5229d1f0e2e785cd19b11eb66938c9d07c633823cac19f03a51da613885812426006c09a476389f229ba3a7c65b0a8a181434247438ca2390a39fcf811ede3cbc6d08f5322523d7239ec16902de06f4294471f80ae537c202408f811e1e3c7dd82891f891c7604782851045) (ReplayFast.packedGroup 6 0x372453e451b8ee62ea4181887d092e123c7d583690c6a2ae4a26814b1ffe33421a3ccd5187e0d1c65c851b0a62167e576855a8a372ea41818a87029614ac254927519a10d1e61f8c9f0a82167c519851b0c8218a4709868906ea0d1c2e684f11e6917360928b3306da05d45618ab88b3f30fc5d4837706e22ae43e78cd08a3730fc5d48303150e052ca2684a919a215c431845198c8e12ac1818dc91fc9117e33186250c9252345cc434584ce0d142cf8c9c868b099c22f834519aa1eb465b9206868b0d14256cc9119f232e222fc26708be323ca8e8cd488bf099c22f817d19223884a5a8ccb0cb6384c278951a88bf1734a708343aa3a2e6218dc7730cb61d3c7d5428d9962508c661426790aa325a0bec31b0cae489c0be8c9317ea325c6188267144e2f745cd426786de0dc42f78b2482fb0a3418d83431062117c28d851902fa30cc5148ca314de2e720bec4ad02fa2c3c50d82ff029a0d1c5b1933e82fb12b430d8267029a2a1c0a68b9f15f207340be426793d628bc1338a028c372cac6ba8b368a37285c584812528fa2df228cc773186a221c06492d088bf314418d4343851a0dbc1b8834308be1464256850129261dcc25687e3186a2acc544826785fe099a280c7730ffe30d45968af9060620bc48f445f986e2cac5d082ff06ee36c21a1c773107a2fec5fb8b09186a12b45fe856f25662df218dc343051a140418d8c9317ea325c5558495192a117ca488a2688bf0dbca498b248637305c18d8cad238e2e7218dc61b08be140428d836706360a3422f85010a36186c1b384ad0c5e217c33484ad060619243318a570f41217e4eb949313d519a699f8531203a218218dccc315722ccc7048211063518be6ba8f3a8c370d0c14685010a360dbc30d89f31985186e30d89768c5b22dc659461b892a40748e38b9f0ab614c4430451b8c36300a280c36908bd13fe0a6914d110e14c41ba862f0a35117e22f8c172912327a22fc28d0c5a20c427f8aed08be32946568c3319462d0c514445f895a140422f8c3f14362a6499f445f88be32e45198bdb1c1228b4599445f895a40748e3885f10c214c422f8669145a27aa430d14d1745217e5158cb30fc32c6c99f450190be32c227fc7e110620dbc27f8ca5195a2c9c5568ca3042214048e144ff851a0dbc31687e11062218457f84ff292621de94a8cb090c321841b7887713e72ccca498ab890ef407443b8669143921de1b78b29143e2cb2430ccc3103f21dc53d88b719791f86418862d051a27cc43083710fc232b45938ca326c628a23f0caed0fc10b1e13f8fb1058e1a1a3f0c4ad06e21f8417f9151103d21864f9828115ce32b46198ca310c214045a1c1cd0aba14c480e914d194d2b9e5768a2d86de28b454fcc3f146646dc65c4a2d86de28b450d814d285e2a66298914d203a30e2516c4ad06de4074516933f236e14c48a68cb2945b28ac5178a1f9636156a4f9cca5198632c44f98b2b26c60dc451649f386de217e516814d0a6650ba42ad353198520c61a184950519207e51991c31fca161c26347e1895a2ccc4f5933f0a6240748a68b2c8c5b300c27b861ba38e2df228ccb2729262ab2146ca9924522a641468c9317ea325c6188c51164a146451383710bdf2aac1088b428a3305348ae8b9a851b2a64146894312fa31444bb8973245e13c428c837112b21e842c3929b14ee3dcc1bb8af88a3312b491784f10f42161c94d89f30bde2be2146ca990686250c14685190c36330455b87e11661186e30d862d153e2c3c3f0c2110fc118b650f88f48c3730dc5588b2b16a20bfc2f4921506ea36c228cc28d06e2146459394d9145114664be8371095a146446b85ef829a2b9c99f451990aa12b499f853113da0d262f48618851b0db41468cab18662ab45ce83771ee50a365db828d187a2adc5d387e7199d0a361468303095a0d2454f883118750d2618184ad06ee3dcc93a8ab4851b12b4146814d267e14c44f6920d0bd20dd430d8347069218b42c5828315110a362568457171a217c40f8b5105aa14642f48473242a27b45d283750a6209a47d285ef15860a34a174bb7998230dc50f8ab095cf2d8c99d4add8b9a25f254cc87312fd29f666888318ae2336ca2886310bd220c2439c97712fa305c9e04861955a0dc4514485f951221561b88a028b3f327c1f4c5cd1b950a3614683e92a050d1657693c086870d0c9148343068a167c6428bf3190612b4646886117e6195c5cc8855191617ec42f85b98b7216ec244870e90c312b48a68c8b17322156181882e8b3f0d0c2cf8c93192e2edc64d459f86860d142cf84ab07ce2b9c263459f994a12b42cf914d0a62475465f459f994a12b465e8cbf0aea167c60489ec8b3f10f453e43438686320c64284ad19122fcc6488c8d0ae238cc318830317310d0e1a18ca51c7e324a1a1c861068a2a641a18873193e425c45b8c9886870d0c1f3859f195221f445b459f99a24e343d04343895a2b7442a8cd1199615c421e85e5248a47341a1859f0c612156654885495bb0f9c6269553198d2a664308345192e330c2568cbf087a47348ea8531229a32f4322857515323fb2430cbfb18062fdc5fa83e71bfe1e821a2c96f12e60d144308add176f10f492285e91bb627b256ec34510c2326c56e8e2e868b2edc64b8cbf194a10f42568cc1239a47540a68531113e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5f466287c319ad09ae135834b17191a4601c8e00869709ac3488be684d72f641bb826b175505f61a58657244e05f2323c1cd0132060a0bec6f50696195c0be84a706ca191a4ebd4f50ee51bd637a834b12ee250c6288a7d1221221e32b82bd159921662a5920d03761dda37ac17d0dea0d2a3f0d319229a091445b46f5952e0dc4323d22f09e2235c4ac91b712e913fe2a786c2869725fc27f835f06950fa653b8aad09663d6a1a5c92b069619243498666869725dc27f894310b21bd40be83e90fc2191c181834b060631a21a5c91f06962c9a323c647173a1504558914d09e22e8c2e186628fc30da447a46f592ee1bd44a1885907d213fc1b488870fc2275c0a683031ffe31a448f49d793d62abc9f847e195f2280c10884af0fc234ec5d1488794ee275c54484af0fc25294559485986ce13fa1a5c269096651340a5834a8deb0dac27f462f887a12bc0a6851e89ff25fc4ac84ff0dea18bc1f4897506ca221c46b462f8c5e1bd64bb83e909fe191c3ba86f5254625e227fc3e909fe30dc42c9097116e30e2566c4990fb9295ea118b2889ff295c1f4817d12ee250c56688f506e2235c56e837109fe235a566c9111c3e4a6a52bca57159a0fa44ac897715bb25d4443d217212e0dd44438978959b295c0be897707d213fe32389430cce199427885c3156225e427f897294af0dbc46b43e992fa24ac0be8a5707d22b74573859f12ee24444ba82fd06be250ca4889730966244418c811b1d821374566897895cf05f454b83e895bb295c5bb83e8959b0f64a5a4ac9a0021a1a52bca57245e0fa64be897707d225fa50dca1b0d092ac625993ef289a15049c34a5792b205f452b850709e2167c4ba81cd18c1295e278897714ae2ac22cfc59f11ad2b0e08c82b100612afe55f8390957b0b8417580da95730314166950a95633f944bf4aaba6e61a2a554cc210c1920c645c8830953f517491885470d112a663448acd0d0d2a5e32b84a6950f144426f4a7da536084447a459f86de0dc42cf891094df539c2014a5f8cae286c4f64a5795ba25fa51ac6c300161a2211ec267047a291a519c25b01ea095a091c25b0246095a07ac0f500f528beab2870e945b54cc3614347868e235a37ad14d0a8e1bd2514c0ef015d1dce3b98d6e944f1dcc66e49f98ee627e2512c7731ac1287e3b98d58943b1dcc54b4a1b8ee6353244cc773113108863b9822090cb1dcc432482b8ee620aa436c77310d9285e3b98abc89db1dcc27649f38ee649ba41fc773107d27663b99328829f1dcc0a7406d8ee601b23eec7730fb921de3b993d090eb1dcc7d548738ee64092430c7732569217e3b994fc90ab1dcc9ce483d8ee65152418c7731469207e3b98b1e8fff1dcc5bd47e38ee649b23d9c77314bd1e863b9948a8deb1dcc96646ed8ee64bfa334c7731ebd18b63b98d3c8c531dcc56446098ee61822313c7731d6518963b992de8c371dcca1e45ef8ee650722f2c773231d0b8e3b982e28bc31dcc9d441df8ee6077a2c2c773276514663b993a28a031dcc9ac44ad8ee64d6a1f3c77325f90b9e3b982e681b71dcc06d40318ee600c2133c773238905f64b8817d04ce235c488812528fa24aa1a3c1251221099e628826682fb0d940be428d87ce25ba133d35312fd05f61a3826702fa0a345af86570a921504344914d095a13a624a845e895b06ec0b484bb05ed117e2a0944d274214b21a3c28d0cae250c1a3922706e22aac6188c9b04d2460c5cd4347851a48a4133837112860d1c1b7845f0956524c280445f8ee61f8c55a8a77186a15c425582ff29d22aca1a3c371186e2ac465f826923062e821a1c52d0972405a146c267051a0d0c24a83468687099c14683430a320d9c24a894312ee117c51994d91665117e57684e90c8e12b422f44e99652555ca20445fa03a1784323920708be1614274451984ce0a341a1849512862bb44bb8a9f203a178432384ad203a14644308531116e157451781cd1871178643a862c8687250c146826706e20dbc24a834313e62bb4a4444ad80fa13a222fc4ab0c8e18c417f8bb08687330c43b881e851b099c0be828d192e327c1a18347992a508c64f43438a82453484b8c98851b0d1c146826712862bb41b4834312ed0d1e3b9828d04ce05f42a08f370936124c51a8fab0d1618d4301944d0a5249b4287856a868712b422f83470b8618942f085e506061ecc443428d851a0d0c57685ef098e189c33384ac8bcb322c67c8cb28bc32e6467c8b9e8687330c43b9488851b099c4a1817d0a824534146836d0bc20d0a146c28d0bca250c37a82ff22a228cca8e8a248bcb330c6ba94408bc315048a6861a8687150465f8cbd156215d413485e10bca17a421a82ef85de381a146c62906e2250c146834315725474554462fa84632c2314c267128605f42a0914d10aa0dc430dc61b06870d0c617951d187d0d0e312826923060d0c5d44625991a5474668461b95722acc4ec8a888bdf3884a118c868b9b073476f426784ce25c21a3cab5151215c4255830325ad099e1a38b5f04cd0d1e13384ef12fa099c0be8943068e25da2cfc8f51c3e339228dc2690bc10d1e32b8e1309e20d1c25584c70b0e4a6c19c8910868f0d243764345a70a14b2133c94302fa099c1a28873068e146c29885410b3e32e228dccd50a362ea41818c9f06d22ae457684ab0caa) (ReplayFast.packedGroup 6 0x18ac263478187c24822097c3fd025e4fb210ec78104da0fdc5b08ac500a21dcc10e92d482d300b40b44c5393722cd44da4c4f8966302c1e3852e987b14449f74c3ba29a17ec2dc4a15aabe26ca3dfca150f7e47ea619d52d08be14a431a8c3898470b343434381870248ca1cac0bb072908ae3c083f7043a08ac3b943f3861a0c2c2cc83f307f600c260ec5412051303e1fb93ec981712cca8f877698130f647d24bfba3e2034a5fbd44712b904ae097812b10ed2efe5df8bbb16fe4f4c5e14be99aa6352c3a68d5697cf31f44ca4aa19542314c627848b17d1281e50388ce97bb0fdc2cd4bd9882244525e9d3df04da2f743c04bd197aa2f4459a8bd297472384a868962973310641e784d690630e1c418487b81be21ea1eac63907a90d6631b835886b706ec1ad40a1814222da504c0fb1411230601688c096ef05f46624b638af22fda59bc0811af1103e25a8dc2803f018c00f420181c6080201fc03f081d1e2e214953e8e3b0b4438e43d587aa1e2a59ac6511be52cc600e80a700ae2b12591d197234e108c73e4b11a2ea396c211916e961f2cb422780d7027e2d8a1acc63d06b25132584c3e507c6260a581c0d7166d2b3e31e84b7096a18b41964ab3959e2efa376c63d1b860c2c55982b10dd9192675086630c9224fa57fc0bb1b952bee61185c318392b4e68a8c0f18ae1f9c5694acf9a22346456787cd18150a7e14f94088227044c0a34abb805a113a55ac65b1c252abe8e3890a873711fc240839a951317b46a84a77859a0a9411f801b21c1299e46e843d11c9295e31c863b0c6604640e081bf0d1128660b2852e85c701f417187c58f66188a3dbc7b70f89264619e87a490230c441c7816106b9199e3d9868a846f14ec11b464585e60d2e12f825d05260b3431141f9887a24c208fd3f1125d02ee0fc811f0176286208fc5d30176172c0fc89c0817701f40fc834b023e02ec4f182270b2a18e42bc89790c8a199c5598b228ccf197c5ec4661978a1ffa05dc11f06960d8405d411f86960db41b7811f03f22644a44411f8cc20d2c3338495023d199e1fb87470b3604b457f46618b960d2c0fc881123b20f643308667240e2c42408ca570b9617440fc8d0119d2140c4084a57892a295c3248c3a94af047c2e5834b03f2197c57d8bbb1866476208fc5cb0ba207e45e8811f16ed286632f8bfa86970d2c5338910869728641a58c831eb618e44034a199432170c533834b197e2e8417e882f09523d6a50cca6703f225e24f5c3f7255d26462e5842b11c6261c23089008bfb0f8450c434ba6da17f40fc85cb0696198628189908bfb471c0fc8a7b17450d2e2e581f9069617f48e38b028bfb172c0fc91c71776470c90383e9841a0f642cd434b8b9617448e38bd0847b0af411f41f983f2352453381f906c602ea0fcc3e906de299c32f8c0907d217f41a5807d1256192433384f117ce0ff41fa87a1047a196c0fc8bf487d3299c2fe86610cbe215c1a5423d8bfa299c32f8c09069628ec1f489eb14ce17f411e8b0f166247ac59a43e987d22ad455d49eb86d60d9c330ca670bfa302464186490cbe0d2c33384f117ce299c2fe8c090cbe0d2c51d83d913d608f66048a670cbe17f41a583f507fa15dc11e8f5a8bfb19843f7822714ce30243308a3b0fde083446383d90cbe01f445b802314ee2a242fe8a5694ef01f433088b714ce302451d87ef041a231c1ec835f14ee2aba573cb2d27dd29de9f8891f14ee2cd43e68b08955f197c0118a8894af4fc452b4a899512280c2308b988cc331a455784f10cc23214533817d1256256461e8ae6990b299c1af80ba956b332455a4c8394ce24aa634c4fb155f299c55743598a820d6211ec07d0c6a08f21acc3590d113186a51825e986303c4aa145fd80fa1b6c46383fd116e197c01187ef186217f41b995130bfe278c1338821067a3134061800725f1313603e8b1a987f10f413480991de530f61bf87c29877197c576866698732a7c0ac85410d8530d609c800298670f649034c318c460904617d3430b7530269b694889017202c03d4bff87c233b25fec7cd18392c76281898e961f2c3c2e98b1c976316445d84bfb9b6625f25fbc3f30b252fd62bb94ab078a291a5f3c07d17ce135c25a84b717e708a410d803097cf165c31c84d697bb15e42bd8ab2979b4e3c5e64bdb80320ff457f8ba496474f2c26c49eb94ee2c8c23089ea95ff1b6c03e85930c7218cc57f4bd9982e199a5dbc8e3039a26aa5d8c4cf0c7d2eae5a480d297532f1490f4ba580fa166c2ca8b9f87fa21da5cec3f7280246c25c6c4990922036a5bec0c701ae07aa5bdd21302152dde2e892e6862f0cd418b4b638eee121459647698ed2392a5a1c02f04ed2cde9f695270eed2cb6259860a965712cc31f4b25897212ec22792810a592ace0998ab2963f154c0de852e9637126c06d4a5594aa136258bd1db04b12bfe44c84dc95f3016458b44f789ee2452573c9bd0ba22602558c4b315612b760e180da959b04240b74ab3825a00c2558c80526551bd625593488a6b0e0429a459f92fe02ee4958a7d0176167c4a186f5172625ca05dca7d12562ac46ff83030702192405d4ab1a38e24aa3e1c3a3038e1f0a557d1c702fa4f545d54aad8a76229a53ec17d13011f0e681856a8deb0e0490c85312676052c3bb434baa820e540be8bab29c2)) (q (ReplayFast.packedGroup 6 0x2dc0658fad07060d9c1b080b70196089c16484fb07260c9c4288b10870703dca1a42c98196089c19580b705920d841b383030a0e3e9c41a430383de2bfc1c98c1e8197032c5aa82c901960c0c9ba836f0fd20e065568c98864f314c4db430381962d5428280b70592032c1b782250e161c32112c507064e135a065c0b706ce0d841c98ade816f0d841cc80b710ae167a05bc36715fe0e641b6836f06c20fcc1068227044a02dc18180cb07b2101450586ed14d9032e1b3836106de0db41cc83f3041a089c05b8303044a032c03c430395fe30543c4830281970d9c1b0839305920e6457f879d07e602dc113838123e60e0a05bc36706c20e641b680cb07e60cac56784d909e2089410c877307b2089c10680b681972bfc06580cd0c1d0fce3f7839915fe0fca324cacf09b90fce4e487ab17c10e0e24b850f182e0fcca1a8ca68703167c1c183ff0b3e0e4c1c083f38a1e305c8b54381982a2c245fe8b1d0ba61922164c36706c20db41b782c9041a0cac10c8227044a222c3dd839907020fcc5448a3f154255242614a89872607bc5748b77228a2a245e88be918d528fe1f98aa107ca19bc55b8c850c8244ac33d8ccc87031dcc13383d909b213c4033838093a707bc5d34381872607a4661858d285a15bc6af885b07011eee1b682c9044e0d841b38aff041a167c3dd8af515d6173c3c4947315651eee1b682c9044e0d8410c836711160894195820d0ee60f6457f879d0f1235749528d348f13163c4e986eda85a0c0a1f9c26b0f7609841f28cba8593127444582c9065a18ec1f982c9065a0bec24e888b0dda1e240f7863706c20d9c57f8393147e19bc0024acd96fa532251fc26b0f3a32ac9be8c668f130d841b38aff06da0e643f7859f15ea2bac3ce85cf172e403c51f862a8a07144c5eb43838f3a1eec28183828ce3543c23544fb8f7632ac13084f50c550b2660c836709f60d841b6836f0e161fdc2858505059232243c48671027e18d456d47898726329227dcc19093a0d9c1b0839306da0dbc5e9930f0f12141403384fb196e13543388641159a28445964acd83d22b342a68d09274e30a265bc39319e23eb49bf813f0eee32da633c26b0f7618ac1304c1f8f3a001260cc3990fde1e261b383610b3e0e4c28881f30f1244fa5ebcaed227d2d565aa832c960727543988b0320e1232e3a48a1f0a5521462e785c51381183e30788509187230c89b48c981b25412428c08b072623143f88851119623243ce910a977f46148bb84291cb92e862b785aa971f526c9814ad397423434a334ab387ca344a550cb8f15422acc5698b5d177d168e2d185a1219d2bae60f8d5d17ae332457544c3899a130c2634bcf9832319c1bb8bce986f0314063861095a72b4c5e14bdf88ea08025d0cd192862345211bc23717bd17462e585d11a012dde65e8cc116ee2e843a68c36998f1eec130939104d500160028db4982b333c6698d0686072bfc3ce8302971f305468845038f3a140c130c261171e0dec1bf8b7e86170c2c386c25f0e1a096a181cc1f17ae35541818cc699a70f841f28cee999f0f8c1f28ce299971fc4134885099931f346aa4cc7983e51445754b97972e2b425eac067072607a42a68d0917aa41a4883826910b533162e089cc991303540618c8899872e8c82c4c29a05e41a472c8fdf1e2230a4a424c69936207344b54767a8da1d9a5d3cc8522891eae3d58ba6972f344ca288c0c95bf07bc57f879d07be45123d5c5d30ba226e23c4c7bb07061e7205bc0b7174e31a205bc0b715be26e23b3c7670f121eac3b685350f050b2657f8aed072644fc5cb82c8997f2bfc4aa893d06062bfc033890712aa51444e44cbb8f7632ac2c74cb79a1239648b6842322e532ce70a8958996325644958975160e2602655c7b70b8a1eea614c03502ee30a47004ca580ce3292654cbb712c9329e72b842322e132962a68d0922f9322617c95549853130446e4bff939226944aa89bb13123ff44834a898bd62a2256dcadb0a552f8664489cc846f08dc2998d2a97bf08dc69f4af595ea35a46148be10f9a35b25eac8ef11e223f447d853512112ba65748bdf17a92ff65ff8d04956f2adc6674bdf9ab62ff46a94a6d94da2f7a454d1211f96404485d432f865e24e216fc2ad05bd1d4e28b8e74883f188c24c8491059e4c543a980da84e722a41399033083d1cee04b8d9508463aec001873b02ee3cf239dcf4d08463d3a220ce7921063c94220903c818345fc060873a98d3163c4dd4b938cba20fa536cd6b14da309c5c98d2c974f31a44e6469387e2127227dcba712f507ce34984fb03e5328e28587f71151327664e85a30b4a455a64ed0c30b424332048c0911c22168470d4c9980ae101264bc5b5287502462d18090992b108c87242df81ce0b7c9639308992745047ea832f21912ab6016801d026d079e06280d503cd229e55688a70a6632ea647c037006a000a5d3cba712f9075e07281d6883f09cc20f4c8d88fe15aa645d1ab233a177488a4c8993a2321e2f6861883e713e44d8411d83e60474aad4c8599a625f2641c4eb22ad31f69a5943b13d931a62e789ba980349f4a888688974f25e447a8fb312ed2ade66b8ba718021f3455b4c57a2ae43342d29166982b342c9198d149793510c6b54b61a3ee53221c0c561179234e460a83811a8918ae1f285898b12) (q (ReplayFast.packedGroup 6 0xc258dc511026a4fba58cc28721ed1ce65a885e90e712c461c284170b252c0e5cf812a8b97241c2e589548ce319c424e4afb84e2005257bc14d22b12bd6138840e95df0f949034aeb8b8a403a09bc5c5026d17065bc85c116e52ba602892d4949731545258cfc8e7327b4255873895cf47cc9a1846a949746dc525458f9f4a163caa9891f04222bba2c5c21113c2351c2c54ae5837a4dfa56fc0170c912b6e06a80d70c252b460458b84959f03849aa458ba032162a0e7c3c1039d2b0ea51846a957b45d42d490d49577059c0184ab980aa4ccc09a4ab7a66e4f82559c099087a3c8a3acc56f0eb10a36584828c9543136452a902109ad0f5624383d4951312d46fa4a8581122c6a510c40f158516ce05b85b2943b0b0c55c4869816e4caa00fc043003d1f2e0b98a8486b721a41ad416982d2405a3cbd25d0d0904b62598797025a1f2a505c0f727cd215eab28ae4909b4e4c342483582ce313a27ec4fd130104ae31c812b09b91f5657393ef27fa0f1c58747cb8f2e4fb23ddc56b0776070c2aa479784e22c3a39cc53124391a3639c936a8c8f09ac20887b68c5f06f406d462d897a48b2307c8771449132e5b689a4853f014414f4399a89e0b1a1acc4ab095e290219cc63b14390876607821c865b03f424f40b786c202da193c5cf0c5502de05b8399064d0cae7d289c8864f0d9c57f836d0f7502de05b833909de0c9a18fc8e11a8226d205bc36106de0db405b836715fe0c7c4b584950fa90c7e57f83670f2e25aa113cded0c1902de1b78361016d04de2088ba0825b2c0ca7a8300816f213409680b682671f2c6ae412d98a2089c1b3812d15fe046c1b68646825b089c096884d0a823cdc82f8133155a18b409b41338a82213458781330eee00bc09f80d5047e0cac519422798a204b457f8227187a2bb418f8a0a844f2134096836706b20cb4113883510ad0c7e426831e825b21342778aff025a0db45ff412d86da04b4426831f02360d9c57f93750c5e288425584cb07b24762096c22726ea213457f836706da0c7c2ca859b149e4fcc4f191db1f5a04b467a8ba50d1a21dc43e88c5117e183c385c411191504de385854120be04dc024870c94db54443614a3f9d763b240014a0b941626ea510cbc11a262b443f38c0c94172624a8d8996909b0db442649d9847e1fac611485790ae274e2878e0490af15046108b2508be14a455d92808c5f28846238bf118ba18bc63d4851812e10a46ca484d86722bfc1b383610f75191e4b58907131223a432389b08f2f1e5c4e64835a7da150458193ce8fab26c44748767242d1f3e1c88ac88f772554483893d12d61f9c4e447978ece34c2346c277241e484406a80d91a9e1a323c4c16d03761dce0de86888ecf25541bb893c8ddb4bcc56246d99da63bfc6c48eeb1d5e44a4787464980521014366460f800e097a2fecc1b15f51746483893d0f9e27222e5c269139113ee57f895487e72f3c36c879687cf3344648843d19590d2e1298b82864f0db41b380b706720d8465f43218c6a1372185c17b1c010b2655e825884f73f9c6df84231fdd086663488e882470e0458840cb84f6188a05bc3210246032c05b8219059252548ed84fb06150b2605b82c9092a0d9c1b083f3043302dc091831f05920c84065836706c20db41b783270cde1fa48ed834b06160b949448241287208640338cb107261fa40f487670c6e299420785cb15860f9c1c98463279e2f546848c93124d172ea0795111bf63ae468488e311c217148c04327816e0b2424a836102460c9a18fc2270b2a18ec196430b86160cb2164c3210196476c16483ff1632089c38642c9816e032c19091db06960db41b7882902460d9c1b0839305922e5499b94f5159e1c3468d89d906021cf418f87e903d2019c5ea8eb911a50c7e19080b701960b245ca91db266e1c34a7a831f17250b261138a4f05910c9e3b38326874b2bfc3ce4321816e476409180cb06c20d9c190866f0c6a18dc26e832d292a3eb466383cb092a0e4c1d243cb893650d21d2d14307020a3489c4381870239442149168870310bc2108e52851b25c4146897686430c8406580b706ce0d841f984950b3e019c1c9884d227230542e885cb0bf90c86091836706c20e4c1b7864915fe022404380bf01921e743eb81e51d7108968ed870c8247089402b832b019602dc1b782c90702135433980b701960cac11280570592048c19080570cba0f2c24a84028593278c3ea807b0e19048e112836f070208948ed822509a60d9c1b0859f0656032c1c9836d06de1c3412f8123005e4cdc168922d083219041098463165a2bfc3ce8bbf059219f45e493dd0be62edc1d2450398ea1c32112c32b016e089402487d500f50896195836f044a1c2c065870c844b0cac05b859b01960d840998503044a167c32e87d5146601ec386802f245a106426882728a070d9c05b832b0faa0dbc0f4813301960d841c9807b04be1c3401784191962019c3108b11177e140c42d94850be632a2281d063085e3792065c36706c20e6406544fb844e12541ff43f395fe1e741c98502864f2b3ca7c430383661cda164caff15ee2bfc6b58c2d19021f9c5f240cb86da32fa05bc0cb06ce0d8413580b70726274a065c0b706ce0d84065820d044e0b2418183f3082e19cc1ec84fb072613c48ed81ef177e2b4c261832687e7) (ReplayFast.packedGroup 6 0x1c1aa828e92b71b8c43dc6a326d521160bb8c2c8f2b47cc08943ad8502292c0c9804918ea382c01c8ee5006a044c2ab85690ac6411c86481a3236a0d8c0bb901323e6475c08483cf0e7900e65258193009231d47058871075a1e5484380390ad2158c232904721924314150829b01ca068c2388085217242cc15492c08f2b292c02482a310e1044e0c985632192430c2758844809301240cb8ee4820f476c705404980920634809409da16621ec85c40498226411c0838e0b006a037c02490c1032605cc2ab81530dc61b841b786a30d5a277404e84570fda29ec8634113832632642b3856919164322083c04923b64302024c04901be141470540498326012486381071f8214140b985571c1615a482381130f29041e02490c7032605cc2ab8a4b020e4adc8648c751c1615a482381a303a6044e03a86e2809313c44ad8fc1195632c47058113009132c680981930aae10b44ee86a50dca054c989904699572fb44adc04102e6064c2ab84e509c6430c864895b030a411c3ca86e10d5a027422b845928f643124adc04102e6064c2ab895b08ae027435886e50f2a159c823495ba026064c1b5804102e6155c655809d0d5e1aac358926b0da61b94930941f0f2a51844ad4cab88b2545c8624c99a6263f02024c1070092530246bccb311ad01d635180752195064e64c81930fee431a64cc1930a150fee1fd90c68b87170ca7989ba8b87170c6624845a61e3f020c9ca4b0326211464c933d093e53ac24090c9279e329c28282e9114e27b42884ca7a192430c652c4e1218d32660c98a4b08f6127a422c1931496135499e90c721860fee27284e11f824aec864419383260fec861934309ae18d431e884487f7064c54490c707f64ff465243fb8326431c1fb8c9923b6382c213817d09c20fec8644c998326431c2728fc08327115c25f850509aa382c860803b1932064c86182e91bc21c5435489dd00e63b9407392372171064e23e819303d20d9c57a8414993343042828e0b1932411a652d1d7218613942708fc1219207046924c9f884a432a64ccad301ca00ec03986a10dce37841f590c3077a475a190c321150e144a190c5690a160c84337410d827204d408684d6992713ac7e04c8b89c6431a0a1c1431f813226525949f028d28ce0268a33049e4be2642c0b70271320e35189dc990306740cf901317db503c7e04b338852432a569c42f219529ee21890ca949703dc07e825c9093068c0d090c9109242fa3e7c65713da4d8434340cba3a6032a3c2c1ef22cd085e50f94b3006107b65eb81ec8417085c10543fb83824dfa135c6590a1d09861b880b71a922e44111869d244a166c5ee863307b20fec1b48363082e292c09c87850cde19b42788a1d0f9e0e4c135897d17ce09847bf8f850852476c6cd4261a40e0982135c393016e04e453d8ad316661edc2e4826a96673e1c7bf8617190a10a47b482531b352b4e36885c9068d29ee1c9813914f621f4033918494f70e4c7d08a7b1f0a17ac56989ff2292247a3e7c7cf13b20314170950a94f70e4c3db8f84943b07bc50e87ce8f0b0dc45ee81390b36143c60b8a7b0f0a3e7253dc3d90176270c5f68b330b92345a525c2230b3635241b483d9244a18cc5ee8371016e04e43fb850b0cda292c3688a7b1539292e7ce80bb149531ee27a939a98d317bc5138d4e980703dc252478597ce2a743c286d096670d8c5f68b33193e53646014c6788c61544008849d266e0ffca7a948327f53176072925698ab45946418fd898a72bfc54e4347868e25c25cdc24d0ce5280e9f88b9b25a6280a5e9cbd31b79314605b891e988f149c9e64c2d878211642d78d3301392b7623f8adc950718e431d81188ff7246c49287fb124129de279891894eb46fc53b810494e729cc541833114e9307e60f80b7067a090c616865721222762616c0b702fa24742e2891a9853133c2024c25940e3b7a611d20d0ac648ba60fcaff184517062e08c1e9827006c6094c23816e0cec4914c1f816e246a60dc08326d130662048c190492093c64e90a121963f448b34c199c9e16847264c158a2a1532607c5010386126c2a94309a23a44fc87f8f0720ba0c248134c0d820240da5ffc06722852fc6314835c85bf0b7c47494db11d50b7e4288eb91b2a35dc64782de97d30194042846f0d7129b632b951114da48325f2c86509b92f8605b833c940342fc720913b1e0628048a24bcf979e10842178de8945f28bc20a4269920e09a44aa4a6d837e29b23c5c0e705561e2a5ecc4bd03f92f5e0da81b724192f564d9893306fe25825e9cc251acd2f4642282728df3485437c89ec979f41b42148de6979317140064bc18c4221ca5dbd49b25952e9e8fc94ea974b526ca644ba1818a4d9a5cfc2c124292e5e27a88f88f9f195c3e780d70a8e089a5cacafb08312e4e4c0841113892e161098872970712044f64b7d809e01e25bcca9d1ef52ddea5d8906917f00ac00c822c90fb2f9c3bc85f10da100a60668029083a01f404588bf10fa2ddc5ec470b819a00a420e807d011a022c46288bf0e1621f25bbcccb11892dd646c89830dea244a113c22713d9292e2668a4a96e708841524b6d96ae2a0459f891f16ea473a5aad34b290e10641e78528967313d45a885e916724e6a596c907131204e454e80af1afa23a2592c5f30cf12c764f1874116c6)))) (q (q (ReplayFast.packedGroup 6 0x3e04e90c7006a3d641ec84c5001e050c26f886e828702741d7414188b23b8a007c09d218e0eb40074021aab21ada007c049218a021404e90c7022642fc0d082bb0282382c01a8f59098a0f6400780e92172432c12790870b36137c16b400f8092431404281a10576050470583c1006a3d6426280450d721adc9d586c50e264a1c36f83eb08ae1164772804710c603ac0b9828104ca4cc485c800f288a0084859414180be10b40729239073d044e04e90c72192012486280351eb2292c0e1847f0bde42cc08990c1008a13141e081411c16017c21680e5073e1a8435186e707d6116477280870a02433460d819d033e404c0bc8fc0828300d47ac809d218e044c86084c5219201248628a4b0282433445a85011dca022422c8ee30206404a0a0c1132192070c525847f0bde02748598049218a177401a8f59218e430426290cb0856137c64d4113a192070c525847f0bde42cc04e90c7009243149a390c30786432c03e84250a0212b4866828f21d2327485c94110c2e17da04ec113219202748618141028643020a0d0c91496044c04e90c314662ccc7054113a19200d47ac8a4b02260504705803701ca01cc35086ad08fe158c24f845708d20d020a0ca4b1466044e02490c5013a430c1e1846f218206a420985630226039407490b904263062089c47f0092431404e90c308de0f0c860856302261b8436580351eb201940428a4b19021adc15382351f8204040a08239010e036c56e81bd217e404c1be92928473292c23f80490ac611ac24f4235838249e20d4c049218a027486183c308de1c642b181138dce1c8c01a8f59008a01248628a4b08fe127c22b844307da14542c1817d0a99027601a801480d32c7c2a640158912158c20a934b002a0c1c2844049a3e6027482380690092044a0d2cc891f81064e431837101d5027601a8069013a05c62b4832082871084865409d80d247cc23d819280d300d404e8ee50286011c0d280692182119c1e34069846a05cc0d283cd090605c48098069219206a401a8f590206027477290c726621b0436981510a2a11942264235813a3b940a180471496119405541a580d2329a0a1c0690f1e4322034c09d1dca1194034801d169101a639890c1090a00d47ac81712026040c04e8ee5218e292c055817326621b043698069208e1144460851502a206940a14069806a3d6486381712026040c99886c500d207041fd4179821e4ada0b8c09d1dca05c486484650eb905c62938238813b431c01a8f59007a027482380e102f60f1486481792026149c2a890c1098a05c47e08aa70aae08d20b8c52702e246920bcc09d208e0f1486480351eb205ec8638103033a0fec0e080690d8a4cc43ca90c10dc2154436a8dd680d31b8c034409da18e023401a8f5909c2382c06f91f32186109c4ee8791202605e42eb809d088a43023c8c4e1086a1e44864852723cd138686380351eb2211401cd0c12196131433984df00710f1686384e107891e46862878fa18e00d47ac8e0b0eba118c26f90c1085a13144b8475d8a62431c2718fc109c2430c8ef940f0d632eb42954627885218969a190c2878f0f1c86c91de834f15a455690468327118c089878f208d027601a8f5902f2040c34f86a10da61ab40a880351eb205e452581a9034e432485f84850c4e179404e417186ca05c20a9ca4b267a53ac450404988ca189477286af0d621b143728153202647cc024415381c200d47ac817b155a3b9c3c84049809206f4293886a809301248614113a18611ec52581130326382c8d0849f2192054c7728047015a0dc443141938226430c01a8f5901ca256c34f86a50e2e1b940c9817302f63b948c4852700930124864419388f6292c53d90c1155a128c865875d219a1884424887b217227cc1328192955b155c2b181d30346432253dc47b14960f1c623849f2192155c6e3495b806a31c47ac4113a186071c01a8f592026040c0ba819d0226382c01b80e512b61b8c37086a30daa01cc0a8844505d1256e0e390c30226382c07280351eb2404c0ce817508f6292c0e98557093d044e809847b006a292c8d0849f2192044c77280471b9a02aa3cac0351eb205d408190c70f2a4cc470588452181189601a8f5908ae11941a0c7991dc901a652589f308f600d47ac86d7262201a485c862505820d02034c0351eb2040c0ce86d702a2145452589f310f643340349203218501a60ce808100ca11dc034487b85860b3c85c8265217d21161e3804d21cd1e5601a8f5901ca46642eb90c921824d1c2a890c30a2a109c50644458a2a15421fdcfc109ca0f168f990c284cb03a497441538aae054c82385691949054e03f847500ca00d47ac8a4b034603840bd9257054e27cc0dc8c92822700d47ac803d00fe11d40328557020606a40bc84e1218e15a482380e102a646d492b86e105020a9c36a81512622145419f826508a62d0c859404989d62fb201cc0bb132d00d601c90c308fa105401c90c3022600d402483cf09ae2ab21d7d0c7075b10ac865439f807608520c9c1bb217d044e9a190c300730fec01ac113007200d486084d5078a2b9c5fc4035875a292c0c98c751c1600e4772803501be155c2b48563208e43240d18795218a11c41e08459108a404c4ad81d7073e21ec392439f873a042486280490886111428a816f075e06ec85f839f2172) (q (ReplayFast.packedGroup 6 0x11c403a806521820f0401a8f590072382c01b869f0d421c8437383ed0886160c29d8a7c80eb00840398415003a01948608049218a115c22c90e11dc901ce23e802080cb4d0c0104039801e411c01a8039262e05c201cc021268600d47ac8039218d0186863803509b21fda010c00f208e05248618fc100421394863800f208e4c5c01a81708043019470580211f82430c27584e52192431c59990c3001e411c02490c523ce018428a846913be3b94641872480cb00d47ac8e0b006e00847e08049218a430c007904705d213ac86491e70a2a277c39286a300ed018600790470aca06dc8618049218a292c23f91e726fe128c28a90cb13be01f439287b325063274a9a40219f82115c01090c2808f159ca7540218042003c823856902a5008627290c6801f011c860800f0346012486280351eb200840308ee50a66050a030c04700c2430c03294a305d1018603a806080cb027401a8f59008e4304022800f03460124862810717d21a8c039402180c2008404e8049218a011c86083c1006a3d64022800f08e2068c05c8ee500ea430c0838be900ca1a8c391844307c201ce03980b51c1501d60248a4b00e902e61e084590f3234cc2214075a3ae0f3c00e802d031e044a032c09d0092431400784710346021403281070d6d01860108049218a011c86083c1001e00d47ac90130a2e064436e872b0b5e11641f08ee5141a0182010c0351eb2011c8608045001e012486280212026040c0ba8517017204a2010c0472182003c0d18049218a00d47ac80210aae050c772810101ca03a470590b9054201d2080c0351eb20124862800f0346011c86080210aae050c77281011f82528c0a0414388b216fa0a0c557013a00d47ac80472182011402490c5001e11c40d18531010a382c02f8c5d0d7205cc35194d300e614a417484b923ad04060108557006a3d6402390c1008a0124862800f14960404553814102e63b9427590c323ae00b400e83cf02271cf41b180a88043027402490c5008e43041e080351eb201140078471034602145258021093a129422b847d2186019408386b90d6e1c4c35683eb0f3206a4174410781c203947728061a946382a010c0472182012486280351eb2008406b81b9178a3f0408081411dca018407280e91c1642e41768075831e1baa030c03500c2115c04e8049218a011c86083c1001e11c40d18531010a1adc27587232186110c8eb841b0a6614ec207914d19fd008604e804721820124862800f08e2068c04281070226050c0bc80211c16017c03a86b8804300840d4417981d207240e590b905e6312a0a1c107008e044c46d4021813a011c8608049218a003c23881a3010a00d47ac80e102f611643a88020822700d46db84dc820f011c0e380350226041c26e94a30fbd044e04e80351eb2011c86080450092431400784710346021470580e52581041e02390c100924314083849129463b9422c8982820f011c0248a4b093e063c23540b98ef6064204ec09d1c16292c05a880b218502d600784eb0349027602390c115a6011c03780b9016a00d47ac90c1008a003c52580730d4a1b9404e90c308fa475c1e78107034e13740b980b7068d041e24f840f0a15027605a82a700924314238840921da13ac2ce8fc1013a42e49ca8c9d219502e670590c1006a3d6486384c5085a137c4b8409d94960ab415482af217e42cc866808b2629011e02391db1c16189c8654047808e02748098089017206e40838049218a003c23881a3006a3d64525805f006e0394039869f0d4a1c5c390823b0dca0a9c0e980db090211f486690c3078654d429985f5088d02e60078fc109d6189204ec00f0092431401a8f590a2e28340834047806a3d640b9817b274e3b92007c049218a4324007846f2186011c9a390c0808f432404e8049218a003c23790c308e6433402390c7006a3d640898e0b006e085435286e50d421b9c34f9299017211b452584c507820fac22b8459087210dc7728a0d010e404c0de8a2701b6053c859887b217205cca099543210d044e864809d00924314007846f21864d1c86081130382475c0168144822700d47ac90c7098a01248628fc10202528c0a08ee4808f431c9a383ad2181003e04e90c7001e4324023819d2181011e04e90c7075a003e00790cd022642fc0d0809d218e432402490c5010a00d47ac8a4b008e382c01b80e5042a05e435086a5055a0adc35686e52172289c0a181bd1dca404c14b81750bae2b848604047801e433408990bf013a431c8648049218a00d47ac8a4b03a208d402382ad056e42e4513824f037a421c809810302ea476c86590c10b0e0f0499883ef0e2a1b1a11ac09d2192019486190c7006a3d649a391d721825284262886e83a303840d4d4a31dc9011e864800f219a123408990bf034201248628085006a3d6452586b70d7a1ad435687090dbe050c7728087008e06a40b981750152404c14081bd01b60b0c93890b88353068402490c5010a1ad436f925704ca155c10990b88287068401a8f5902f643d413281d1050242e41ce8006801f044c85f81a1219201248628085006a3d642f482bb001e43040a18ee5007a03840bd81a902f24d1c86180650786358c9d58c190dbe099485c417980be05e20d4c00f2182027486390c9033b4d1c64f90c282f348e410a4143801e43045708371274d) (ReplayFast.packedGroup 6 0xd7c064819b037a070c0e08adb00f62cf4121859d118e4d0c5fa88b30c6a072c9028119023603040e894db09f9074618e8b6c81831b6406081d90176175482a906720fe41e434d8733227a2fa20e5c85f1bf2305c39f82df068d00a657f8028836f2b6c31141a58a8a151c1734175915238e201cd4c523e100862b48567092a554401c8175036a0eac0db882b059e4de41d58021263e069410681c906da0d8c1cb80a1116201f4a3a866483932bfc0dcc07d0fe21f5c462887f1566226a0dbc175075606d431182c107220d945824175836e3d14010943502ea07741db835f0c462da441e864482eb008411181751e8a06e405b8372837306940ed802301421a2c57f80290f6505d60108f4509264c7c24a81a506ca0d841b186f7037227e41ae863d06462bfc26c807702e906de0d28021064a0ed419e41a99a6e3cac21384e3234d06962b49319092648bc0d286730ace220c7e3862315b644d42c99343160a05241b281a780ce2f4a0d2c6330ad219b2010c0210ad24fd20d0d13f2276109c7204039905a54f2010c03900420ee45f04021834200e407c87ef092618842b38aff0b2a166c31d86330af6105c34280230e161bdc2f289f913d20d7411f802083430bcc01cc039076a166c8ed825e8073188c57f87ef0342180430181a506ca06540ef837123a601f401c41a589361fbc0d081e50a8e06d49f986888343008c24d8adb03c9064646893f1119d025673684711cd101de4c4953111d1014664e8ca080970d940db81a907a601dc1b18361012a027435f84350a6204f40dc835f033a42bc0c88ab110d201540288059009612540d081a506ba19bc33682fb048613c48f988b3034e072439d855b063227c20e4c55b06322ca20d2c495215e14c48f9850915da09cc19a81a4837307ec59e41a9836e0d8c04a813d00ee0d8404e8495092206a4259819d00d106de03b836306c2025404e80d319b206a654a8ae908d5025604a87492a562c7204ac36300ee086c59e8b63045206a431e84b30976149450f81ff082a0d7424a821f16be02543418aff0e1506a65b18077045227d43148b1d02ce14bc1ae84490386285c5a68b8c80ef01dc2ca859b0e8218e431d86330af627d43078167142214ba0d0d101095a188a03bc077057a22b45c6813d802e51b4324407780ee04f424a821f03420b945c6849102ca06a4059852c83430d8c09e836500ee125410f8623034206a45c682cd04b21bac58b846a8353059459d8a188343126428082cf0a5a05945c64077827a0d84046844b01a6149c0c8807700362fc40e18495171a0e349bf419181a618dc1ae81c30d0212549bf4077827a0d84069852706be0d942258449011a0d8c0c890af0342150c0e1835d17e20bec31d807723ae084c5484077811a22dc2ce844b08ca118c8eb8a4700662bfc0d480770a2207cc19e830880ef08bc57f86150cde092c03b831914e501de05e800d036e176439a86a900ed06de0918429085e2f3c88690a5206217e489341a982364fb402d850b153a092c33941a1971a285ca024191aa5e0d8406983d30896023421a863f05f618a40ce8191034219b20d3c6d10ef2553c95341a189e21254298850b0562046c2ad8319140a247a0c8c463092a2bfc2989519032106762a582bd1719064657681910ab632e209ec35502790646576855b131a4e4469a413d86c6067459e8275011606440d08495027906862a58b8c827b0d8c1b2819d089606441e98531167a09d4015801b08661124045846508c614641b091d7289e19040d0865915e22bfc2f48b1b0056006c09e8aed0a1219e419a8a7083432cf413a8209040e00ac00d808b0d76188c29883d30c360d8431f813527da19740d084f10cd615cc0d2855b148631ec52c41a58ab628aa0d0c67304a61fdc18b419d86c60d3c1aa852f096612e40d0846b092a1244202801b033906861b1836506aa0d3c24c80a900361254248819d988a14bc31a852d0d0e27a406a8552832302dc069418f82fe0fdc136812a831713cc9ed417993164e444ce4175953a30d20b8c2db18ba2f3c1318ece82a7528c63a819881c70224166848d047e036c10282030c7e19fca7d40e181c2038c82b4129825224820a1c04f0212062c09a4141825224940a085e90be624740a183951245050e09489250cb24c6433784f1092a188c48c82d10766243c8db88cf06ca4aa448641418282050c48c8a69124a04a449085cf1221050e48885cf092a24820a0c141121618644908129124a193ca5886788283125430c89208253040c4858657092a48bc48c891f09e2489c48791b7119e0d941b8890d0fce23b205cc0b906ca3092089c915123e49fc48840b9921e02e448641078cae2ef448d8911122a13d40838e07122e0c9c49084951c62244a083c50b2631040e57f8922820324649ed89248173246448a80b9273224940808ede8173474405c4101940e0dc4476891f0fce242a05ccaaf124502d631c859109b90276017801d045901d65b285c080e719645ad88c680cb0a4c16687e480c3503ca8886b08093150470382cf0d1100e600687f08043270c3ce8020806b00e495e8c56804331dc8a140159f1641bc0bd8f16801f00840079047006a01cc20a83cf00ca01248648567002a0182032c065218200e45698e0a809300d47ac80391c1600dc03b8049218a))) (q (ReplayFast.packedGroup 6 0x4f8a049c015092a23041b583650a82124c6194073892a405a02fc05f1bd203a471a405f81ce03948294029805211c423c919e8053466c23991a8802b00a4010805f002a141c2b54015802a12540b781710126125400a89d500be028403981a9085210444df899f130e4bc421e81c88353017c039849502e2024c0fd897912f615d42d085de82e3024c24a801513aa017c0148073039637640b7817103f6365c8d74171882226fc4cf898725e210f46cb416fa40a051a04ac34708221b42049c495002a275402f80a10052024c0398fad039646746ec920503f602548d181470351025624a801513aa024c02f816f018201cc7d6919d03963e5c0fd8dd90802455405b83d909e219aca738365254e2dd421e9209131501ce24a80728127017c24a809300e74c642838072812700a4010856b02de030424a80290042438424d849300be02847d681cb1bb24f8c0d68015240a075c335863f09e202dc20083bd00fa16544ea865f0b0618542ab814729ce437c1b2834d06a60d8c1a38d27038a2cdca6e877101b6090c15381711b0a37a404a8db91c2208c4049925682e3437c01b8c4102e207e45ba843711b9075e050816f01821254010855720b639140a380371f9e43841858f04839700540148495004202dc3f6856a835b017c7d6816f0182125400a89d5005200846ec8f911f2a3de49f19205080202dc0a38f2d09c63e4c335863f29ce43841b28353012e299c5ba416f892a005402f920b240a051c0e5801500be482c24a863b0c664dec02992050af22fe42bb83850b22197c05080290042155c0ed81ad000605bcaa585830c2a1d120b7c0030aae36747ca8f4f1e5a3d5c23881a303f60b6c348817310a205bc0b581bb1efe0d541598f64835b155c01084950052028402f857b0aee00542c883850c6615e49058bf90c764dec01980530396076c05b92050cbe160c0fd81ad03ae10444df899f087a261a0ebcd851bd236e46fe817b033e46d41408287167a38920d6c0850c2a037c0d684290402080c348817302f62c849538f1d087e075a101c30b1db9075e0cf842918e21a44932869f0d4a05cc428817b0d921b940b581bb1e1630341be81d684033ab40bd8c710d463fbc3718dc683f725cc4bd843d12dd06b606f81fb040206b43a28fb684031d1483d41ad810a11c427581ad20824b0498482a70d3e1a9c3648711181a1754119823f209107ee76a81fb1d9d037e62080e501be3b540fdc4eb1d45076e69b88a503b642147938ffb03f642c20edccaf03b613ac78f907d215a07ee0bd869083b73ac47dc8fbf02f6228a0e5c05f0c6602dc00a920b092a18ec9bd8053006648142bc8bf90aee0e144ea865f014200a401085830aae051c0e58da1235d072e7688615039607e40b981db085241dc7c8817b1e3107e60fc842919c209bc2ed41f9a0ee38047f541cb9ce639a40e4c4eb1b75005602f865f014200a424a80210b0618542ab859b118e164c7d68633057e482c33780b70926126c12681cb002a37b49068243053249f41d490df255e36446b981f902e60d94361819b03f607247398e691b0e389c5ef8e36839307fc1698efd03923c820ffc429085e461a0fdd0811cea3c8c21d8ff483f304e41b9838f189a036c3bf8f9a802b4abc00a41db82720d1c00182d31b3d005630a85830142017c32f88c71f5a12542c982bf0396166c319866f016e09343118493226a36440ed820d0ada482c91381d90042019c1b281390029076e8bd8e5502460b4c7864015823e076c00a83e11406244208fc11f1229076e1ac88eb11a2378c46741cb80be164c319922700be166c46385930c6619bc05b824d0c46124c7d6820d014212540ed8daf0395076e89a81d903b64fc40fc893883b7247c21e8b5916262c9c57e837f0245076648993f11259072e02f859b0b2618cc33780b70396009424d824d0c46482c0148495241a1ecc1c781bb1506046c0ec891323f625120ecc66d09e2076421e8beb132507664c5897307c213320e5c59b0b2615e424a83a717e5017e57f80b7092a554402f836506d60dc4065833d0372172c87e405f95fe12540dc84952aa22bfc05b805f153a305c0ed405f81421254aa881cb004237ac723805f09362bfc05b86db17b6475c0558e691b0e25fc2108e6103b20cf20e5c49515fe072c02f41db8272143c7cc41cb92fe27244c489a5085e296a0e4cf19252e3ba202fc4952aa2126c57f80a10052008430a81c9039646bc8408e750346017c44081db13c62e441798b3d015e44cc88c8f23050a080429c8ad883b72f840e441cb892a2bfc0dc41c9892a554457f915b0373132c4e441b795fe247c94d8c26818334bc2ca40a18796476c2cd4029892a2dac2b180c100522e4415e922f0a8e161471e81c88053151c15e80a1245e0d941b880290b0903062b192d90182008c33993f5263209340db40c1a5b2070c0de80c12442158c4f180b717222cf40dc81cb15b6076c3118fc706e618ec1ae41db8ce612545c880b703a32bfc59641cb93c62e4459e80c1016e293c36d92d9019206f40e181ca8373488424a8b91015e278c59e80c10ac602dc5b587ef263208a457f81b925b206f40e18b2d0db6072e5f88372818348842b189e3016e12545b585310042160c30a839d28060bcc9c493e909264b64011820d2a8608a411185e90f76) (q (ReplayFast.packedGroup 6 0x1844f680b7067a09742a089ed016e018419e8e070c6a5134a078529290e095c01a8d8b041a270c03a929b0bf906962a08e070c6a51340308f37034a036a0a2c06101f205141d881b506ca07920d4d04d03c9051607c85410d121a2c31a82c30a52121c0a2412d802a01842a0812d0a5a14a40d886350d860124703815f155104b60308541025a1a2c0da8e070c6a51344f68aff138600542b487e3160a0e341b8890712aa272424589cc834b0364610815f155504b600a8487025a18320c9c0b700c226420a2cf370a8227e4036880d289904b624380490c6a5134096837106c64a040168261089d04b624380c5009218d4a2685411bda018431980d50bd210d40968aa3028a057c0f2414595fe270c05b8597041a22340db412d816e018479b8541089606241b9952b14222fcc2cc4061828a150409681e106be07741a28f37103e1a2c0f180db0d1218d4a26928100320b0c035920d00c215a47768883182e01ec404412d828a0da42a0835f06d604b43cb868b071620c424b8020825b0dac0a2835f0a8204b406184970042117a096c36b1c0a05141b4854106be3cdc4188875241a18d4294944d025a035409f8a1109ba143a096c541028a3cdc18d816f025a0054306412d816e0dac1af812d028a0da44188541241a02dc1b581d082df125430641698c8641f20a2c54106be035c23d836b068904a683e9075084637c2089c9a5037246f2083c04b17f5040608083650207253ca6389268203238ca6388d081a302dc05c40cf939201dc0dc82691de502e6050807315fe48a449140a1820602e448880cf123601cc32b80a1245e129c0c781068143034448e8915014202e44888073121e04a491784f10202044c1b8873911d9044e05c8911019e246c1308372820302e4039865702520d8c59c88ec81a3244406781911235028648880cf123601cc05c80a10251033e03980b90252173c08940b980e602e448d8aff124648a406889191216244c487891f0ae2244461283e306e20d942c688ed180e243205cc1450ec201cc0808921116e247405c80cf1245051605c80bb124502e63b080730202248445b80151232244c43084ef123e02e430086db158e245c42c8c0b02d248a45c38c1f142e05144608dac82d301cc0808921002a02e43b088610bd2247c45b891d12262464563891715c64f3c2988911082248bc2788742820301cc30a8aff1246195c08084a70939040648989150f022442049c4b30a564fb440294ee80e72494039891915ae4f6a039c1010206024c03981410ff624720a0c659094d04060398103012624840b78924814317240804073924a024c490864d0142248c03984f70cc5028604989211222028448d891509ea0c9a050c9110322247420880931242172449285f1162207bc8d540938142024c48940a18206249424a8919014205a448d40a18282247a049c4570126246400a8aff0142248a049c9251222115c049891b15fe248c0b4c19102d102e605c8193124902e648c92290172243a0c9c915123229dc9ed4169923a28e448f410183222472049c9130b06024c57f892302d22bfc491931909e219d408040a182d22474050891a82d3246c32c891102d2244c1f19208832315dc32c8595118e2fd4121830682df141c0c8864d02de46c42599421299505be3268615299614c4a108699096650ca089caff124648a40898aff124605bc2788507122218ac48a416f95fe248c487861f05aa23b41b1890d02de24949e98191a63224720b7caff245e248a0b4c4a71229044e57f89230cae19b448c8aff1246195c2788840820f24644678a49121d0346050891d152e044c08385fb12410286488881d1225024e40e891c80e7174c488400980e6293400a83ff02fa126c24980930ad2158c8a680a10d0a1a2431080090f1206fc1c58373145e047c06893f70da2171404a828d2319047e310849b032601eca1a801b100103460688c3114ea0962068c13907fe1cec452831f0b8a238a004c603027205b43d98009010e01f4394877f0e763e6c3e087c9087a1f4a050c6570a1d024e05080d115fe48bc09c8c1701250346068849b16d206943e240d18936124c582836910622da433340a1827203242a38a5f0ad6305c0ee8aff01270cf45bc40738926150422f8021037606c490689d2804305a49c2401580e6005424a80a10a52150400a8495014201cc29785290a7e150c29889f501260084a07816f005e00b400e85790db60c04068859306c20d8c1a98351041a37e41ec883f142e190431185630b0a17fc166865d0ce609440c8811f03b206b423081a911e906b636892a7164a1bf20d4c73f08c22e5a0b7c015092a028403985290a7e150c29789f50126008420a80b713c62e1c50b86230ac6161460782cd035205bc0a2801902ce4814068837304e609441dd414593c6051457c80308353293c55d87d482df005424a80a113ea01cc29485430a7e285c2c28623059a158c24d852f01262bfc0b791db286a166a0b7cb87016e09645f9816706e6500c4bf4073a98a01ca0a2c59b0b2615e45f9409386ca024c00a836b072612544608493004654b40508529066614bc2b18145031a4fd498c86730cda3eb46ec82510c82019c126824301ce05bc0b8d1792242395c8b890d108de1e2a0b7d3b50f864ee2073cfe122ea13948bf40a18966) (ReplayFast.packedGroup 6 0x194c29b8b2482f3040c27d876d0cb2129c4a581b112a622dc0bc8956836313ec0be894d0aee167405b80b90ed6489476088f11282249c035895716de2ef20bec17d12a606a62e7807482fb040c27d80750b8a253c32c81411d82249c4a5865502fa06a42fd914d0df216e20d4c95700ce19f2081c0b7017225444a384ab09f606a41ec920709e219b432c8102835301d40d88953035225342e488c7129d06c64a384ab035225344a88015129613cc05b80b9098e4d243798100835b00544a584fb0cae0cdc4a0836f0b9a234a0d4c947016e02e449382fd22a2234c5d981a586e223c20bec5310a6e45344ab417980ea048e27c93da823f012c57a821d07ee1bb2086c10d09bd00fe08f803f06d20d8c1c9836300220dc432b837500ea173c2c1922f094e13c40bc862b128e2bdc46d403f823e00fc277836906c601d42e78bfe807f047c1b4800906c6115c03a85cf0b060c541b8803f1846019c72d868d1e260a6c15082a3014e442489290a3268a1a7c94c94130246050409c8f85190e1de2091cfad143a048c6338daa807f0d8c1b4845700ea528c1288253295a092c573803f1846019a01fd0a322ea44947898fe121aa00fc0cd819f142641aa08fc0750012241408f88f924fe240a08fc075001224140a0890111de0bf4328856f0b9e1d64484801124ce23ea004c0750012047c4808495103a23da08fc00900ea196498c84a709e22bbc47c400980120dc42c184950a0e0c545508635094d00261b8831506d21254082858307fe01d458483630012019c1c9916f023e12041c08fad0b6228ba03ac97b00ea1dd40be81a512b206a44c081ad12fa005443088b7170e25d42f4897911ea15d428d894306ca235c76f41ad835226040be8075035a17a42f58bbd12f106b649580b70172458403a817d0352260432b81ad036223d46a4869d13b106b60d688f50363069430e8958835b06b40d289590c2a01d40d489810cae05f46a492af0d3a25e420b81b105c227f456441b184b2528c40088c2835b01d40be81a91302195c0d2895905a20b5412c88f529461a741528363058d06a60d28959125606a45ae897c835306a40be892b034a2564a7185e90be6188c4bc824d0fdd06a60be80b7017224ac03a866f0c66201a0d2c075244e3b041b4865712f223d44c085750be6146c1af894282fb06941b4817d130225640d4897d16ba24aa0d4c17d130225640d28105147a24aa0d2c977016e02e447a821119c9067614693f680d70dfc45783a305b201aa094cbcf0251041e0838baa83270f2461440f381ae03ca0b7c011153d011e07d804682b309b4115413f804a107a002c1ef000904b6128834a81e703641cd40a3824a4b4c1f4953a80d70bf4a7194bd27e20cc423c81a329ad0186277878480b749f41ae404990c2180c025922904c22e340ce874113c60dcc0ac88ca806b084416a8291063a05ec7f940338ad22e92010c41d082e15e42c940118a82018401a865b0d9e004401087768023004401a850f156900860dd8048802300d43a78541183a181c0088f370cd2117c32d806100424f0c0af8c38804300d40088f37183a181c334874f0a82117c36783510041004601a8e1d183a1504367865b229a018479b80c30376513429686390c7a55740088033000e0a741b8836d052a082c09c8a2509de094c02d40338a8200d48a68bd70d9e06ec296955d289a22b406180610066054c0354033806a030c5eb8541229a1b3c0dd852d002254cc463817d2aba513425d845723e606fc456819b1c3a018433a85570a2a03cc096817306e20dbc920813b284a00cc09f8bcf02de09ec047819301463ab42148d7083271abc35586a30e5a14f42068fe31b724e7c7e4416f9c0202f40a280a30d561b4c6c981699ba610846ea41459b0610846c2413f801a04fc39786d50d5a028c7618d931d6104fe591853d1a6e10340b48e011fe104b603080350a821b3c70e88ad03765134296914d2aba3214079c00b00d713bc45d80b70486360403540359e6e150407980350cae48346f6812d09361f740dd84e8825b150401a80f3044d01261a886c2806b00d40248e050a82143c9e78a1127d903ce2a0847b09020bba024c0f30a8204b424a848f009218d4a2681450d1606ec1a8813e828b00d40968541092a123c02486350a52284411380b71c0a03cc2828061272e05bc166850f067a024c12a404980921834703412d81e605147038481025a117a0a2c5410c6a14a405b8271202d04b62a086890092381c0dd8a850c1903ce0798635031a5132079c5410d12018407981bb02be1b0a079ce07090201242a084e9109901d657f897e80d70a941b940359e6e150401a856914bd00d6030803515fe150405b89c300d606d40798e0700ea18d429480d3290e0e44165833d257a003a079c06b036a02dc03080351e6e180416787b30bca03cc4c84075816e01842a08e070c6a14a4a269487281e0cf462a406b816e00d479b85410d121a2c31a86010c0614a4a2681df01a64a040168e48806b04b40308541006a4834344868b0c6a17a4294944d086a503c0d880fb00d62bfc4e180750b862bfc4e1925312723db42ef4075a41a2f8201ac1450a8200d406280c701e6089c0c9406d816e264201ac1b500c23cdc2a0803500da0b3c24381a9072100d60da812d028a0694165838d0a82))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc12882671c5209341218be1076a0ea41ce84410db202ec03b408581260ca409c8c13035e0154133808509ad024e02a8329026a04e400a83f7019e304c0d78267041a088c7148092819f0ca402a8577027209c400a8a3b048604d4085865b23ae16ec240938f0941024e09c810904e2046c605845315fe270c04980cf0b9206e403b8f22819f0c744904093812625f2042c329010a13c409c8055026a04241388c0b044652240d784531826099c71480e104fa033a070c35f17c1024e4e18cd107ce227a042c329027206bc609805504ce46c40c383290ac62f841b5813101020722041c1a701c23b5a040c3f70b36063c5b180930dd901fe57f81df00fe02043ad407f80fe02140f0407f80fe048c04193c90eca2ecc0eb4123816e048c0504085a76e1e1a040c081016e0d8c0ec810081031ea40ed87870f4607740408085010607d42f185e703ca1e4c00a9319112e141c9d7888883eb0204042852111250796040808501064eec2f3888f0f264ebc32c84a71109076e0ee81db010202140f287d90a3a1f1a0f2c1dd010202140f2889d095e147a0f2d3b703ba048c04080850a3a21720eec1dd03c70d8c02441e183b61d520eec1db03ba02dc80587ae83bb07740f081e320160db440c41e380221e1a0f0d3b703bf048c3b741dd82460204041836303ba0d8c09181df0102020c0f193eb03c1078e1b687f483bf0d8c04280832016077c9d8884283bf0d8c0ef900b1096048c41b81e5002a4edc4a541df83c6077a0f2c1db0246020404187b527d61ee20f1c0850106178a0f0c36d0ff1077e09183630102020c0eec84727d6219a0edc0b701720d94805876a83af1e3400a879a8247048c3d194030a0e1df41b381db010201fc9e380b88247075c1af812283b70dac3aa4123816e07644a58853024620ea0ecd00b0171075e05b9229102a0d7c805884e839714148ed84dc835f005c59741a781ca1d7a0d0d29b0171050654e8f4882671eac03a4111a1522954a7784d8821b12248f640f9818a4ae2076c0b923f60122036cafb0829009694684dc800b0da41b881e90ad203b41b8800509b212d425b836903d2159c58280c904410016076931f06e20da437b81e906da4c4c02a810d0ace476c9a18b05036a0dc41b4836d00aa04d4012810d053a088ca7a849500da0dc41118369160a0d8c088800502820a4c09981a0800b00142dd824303b101b652f86cf00d903b61b883690dee30840f4836306da03e4076946d0eee150c30d85650bc20a949f7827f00562242076c0ed06e20da40f4836d038e15a42b3810d09ae005c31a8aff143618d41b183690cda1e740e540ed81da0dc41b481e90ad2159c58281b3036a075c0d341a180ce068450041a786e20da4582934323b60d8c12d813381922f8452f81a6800b2bfc00289cd13860f7c0d7813283af0dc41b48b0501924d0c8ed836306da496415282ed048e54cc33983f707f2076c31a84d9026a00ac0eb81d883b7286c0ecc59f074a06820ebc6cf0e190746152925904b1072e1d1896a81db03b40c382a118c103b61b4837103d20db428393a709be043459880ec830f0da45f040f993f2061c07c89ac839333ec96441c585862e7a0dfcbd7252106c632b84fe835b233447981cd11f9016602c8868834b0f8c0bed5610b1905e627c807482070aa40fa94288093040c2788049129604049ed8956820713ec08194031281040e4938049129604045838956809325440d6810306d625040d2810112ae00544a985ed00922d42081c0b70172040c0bc817d128e01d446987cb080d06b605b80b9020625440bc817d128e01d4024900f129905f627d850727fa4fec1fb811b129a22ac0be4179820602dc05c804909f606b40bc850703620fdc10e8c0500aa04320bcc95100ea04044ab8049128e403c0bc41ad9292254403a810112ae01240d68947201e253400a8a6112a506b605b80b9020613ec0248507035a06c64a6858b02f906b654483f709be065c562417d89f6002401f8952820701d44a2810112ae01244a8810302f3253400a8c8712a5040e02483e31f490406080894b09f6195c081895302f2129c4a341798202252c03a8015129a01248078950820701d40818947272248244a683d9118e253c59a8950820704044a58011129213ec024876d0a0e02dc52f84af017214c4081894502f225342c5803e82f3141c5ce4103929247544a841018202234c27d81030b9a2502081d22909f504064a881030202253a081c76d116e0dc44a9810311e104be10880b88207012427d91c11d822502080c17d020225242ab84fb02062b1c4a241018aea167427d86570eda19440808179005e00b425c812f129a21dc30782fb035a0fd45aa94c507ad06b69778946820304040be412f86e223c40248a6306de02e2080c173009204bc4a381010afa254a080c4ab0b3a06b408080b882f3155c0bc817d0af606c44a384f30956535426341b18af613ec32b84b303fa16520bec1a5016e25340248a63017105e62ce84fb0cae1db401888c106e223c40bc894d0b0228940be830d017105f60248a6282f313ec081c18f16bd012627d876d020602dc0be894d00ea05e44a785c912a6005452789e312961b6c0188bef12922e1c0d88957245201240dbc8c106e506c60be894d00ea05e44a785c912a6249c4a880151296) (ReplayFast.packedGroup 6 0xdac0c088c716d200e41c58831171a03dc2cd85930c72015426d92270a21015691380550c8900e60c0836b0d1200e40c3821d16fa11aa0c3c181002a060e5d38688830318cc2c9415981aa03641c48603291d01fe120862100a101ae03f806a803f01fc00f414d80fe4b020a0c07f24b504de03f94d6825b151463440b3919202ca093c62113d902ae18382470259029e05b80b9014e317c05380ab27e22a32055c67512e6049c0558bb3104e221c0d28bae815719d40938973015604dc2e2899e826f19d409380ab014e02dc09b8b531a52298c56a4137828248542f489730ca204da0a0c675024e02ac05380b703860e3c4f685e9028215bc47d814d15fa524c5c0414d9766247c28d8b0a828330446948ad50ae2146a055c2c52299029e32b922706e223740ac8371274e02ac0ac80a70cea049c24a814d02822f5c06188b712e631f403d812912be07344cd41598cea049c0558371092a05340a0815f17ae035c45b8973016e05640c18181030e28fc1f2898d0b9a31220c3c0b706e2060c09c4181830225ca0c1c46b15ea11520c0ca5114a62bac520415f837606f490641598cea049c0558371092a05340a0865706c61e241ec8bd7116e25cc0ac8a5114a617147d2415992e6195c0ac8c090b8a19b468e8a4918b105664b9841718b634a468f93910822073427c8cf7012e135483c414d810e023403e8895181211aa0a0c675024e221c055412d8cae30ea055c675029a050432b8c650cea049c24d83710b0605341ff8657241a37b48a689ed272e19b42778fad0ad20d8c3c48151016e04e44b9812d11ba1cec61880ab04b2006c3f5415193ce12f413f414d829a2a5c5e2414d8cae0534336886b06c61b0a0a7c49f29d651620a6c675026105065af89a6826b195c3368563229904ce0a78872826348a44d341279346049c4c589730b9e403c4d0412792e6268c4d381271336173c5a24127952e269a091c2110985048657f803482270a14144908e81c3208c38e82872129033e70c8e6f0b5239fa051c47f0c5d00d601180b701c2028c2598035086a4f3c297851127de044408d8c6301d900d6011803513120384051845b07b25462051c023136200d408940778b8a01d2011c0a3006a008c03b80cf037211744c4402380460da44b540e1814623a405b80b9132e4cbc49e40cf804625ac05b80cf139a0054070836916ed038606789cd002a26ec01a8989139201d41f1942c819f008c4b5836901c2052c06740e1814600d403b8907131223a405b80b9278e06044cb811b096613741ec8460819f00444e889c90bda00d432686790a620d0c29540a380460dac4b54035804625ac1b5802312d600d41af84fa806b00d405b91fb017100d6011896b016e02e408d8a9d043a26ec01a804929260da4483403580460d7c4b54023804626944e48035137615c405b80b9095e348449e4035814600d44e680b701720e7400a89b1019e26241b888e903d227ac4cb81390a262bb492440cf8046269401a89cd002a26c456389c88147008c05189890372033c03b845c819f0d9401180a30372272405b80b9009209a4067929b1fda26ec10687ef1385028e4e48907016e02e4051836500920bfc3b39450814702dc05c8035139a03844dd88e90146265c08f8747023603b2070c9c9120e00d44e680b7017215c410880cf06ca23a4675831d0b1a265c08d83d9092a2a1a067c907016e02e405dd493009100d64e480b7017202ec4dd80cf120e2ddc16a80350516049c47440cf939202ec30a8023134a02dc05c836300920dc4474814d277e04cc257851f0bba186205dc0b70176033c07080ed06c602ea070c3710236056454e40cf8176272401181b9113e048a05dc9c9017601241349183127902ee48382d5016e02e4067831d1fe60a440bd80ba819f272410687ef138601d42f585c916a102ee1b288e88047008c4e880bb01c2265c09084fb016e02e41b286f511d102ee01189d10176033c4dd8011096614448d840bb804627440988011016e02ea098c9970046274400889b1073a02dc05c8aed0a1a04c4090812786ca13ea090c02313a202dc05c8121168e049a090c0b7017204848fd4127802230f2090c07f067e008c4e88515016e02e43cf8997153a0484092812706e2241c07085d106f2272413493bf2536054410786d70d2a01d41ee920681c3004457640cf81c2008c4e88011016e02e42c180ce81c3008c4e88011016e02e4070813500920bfca728c3c826b0044288804b0b064ff409983d9065504c647481e902724922070c583016e02e4070836517160dc45bb40e1816e008c4e88011073a2f840704023804627344e48b5d1279048e6a489c28047048c27d80b7073a012c4c48131002a26c4011890706ca23a403b82190f7a060c0a58a9d096655442974023826219d40118b908263048c27d813106c6241a098c9bb016e02e410893f11279048e1bd85d106e202dc05c87bf11d1038609c81e904320502067c9b1131226ec0678cf9132d033e18a80bb9362144408984b327de4ff46278a550236042409a815f01d9015610d822304fa0ca4535811b041a09c402a845309e2522418e891f167e27ec5ab8b0d187e2a0202ac329035e0154042813918262152049cc91195a33445638cb8810b0ca409c8c1309aa021402a813502124b0c0d783f70446)) (q (ReplayFast.packedGroup 6 0x3940a6402f8b6a446c017841c80bb192c2b7805d27ca037e27394bc80d71d3403540cf8cae0482060c62d13b102b631e85c72aca547a048d2290241020641180e11af63bda03fd1ad2366145c81e4079890e00e202acac10d1100e605b885708a9004e05b8079002600549bf819100722b6c9f440398026070c0de80d7019206444f18b87002a2cf402a8adb16c61d043118bf100720dcc0c7850a80ab005424f832d2a11012e04880ce804301fc6e7401380420bcc05b8b8700260154126866f102602040258b1d27860dca040c0210072004c00a81370a1501560108039002600542858bdd026d004e01082f300f2004c1c988c900720bd405b8b87002a142c1b2811f093d004e02a807903223eb400989e300420b9411f803905ea0bcc5c380150a16293c03d8007015a0204987927b0e8e2f12040cd0900ce39b47f790e3292e037c808405580420bcc17a803900aa09343378633010102b68bb917300fe08da040c0152936142c0bf849e80ab00542cd949b0a160fdc24f401393c600841728191047e00e417a82f3170e197c00a85830c2a004c02a85950b3618e498b81e90fe607b41b28195036a5454056405580420bcc01c8013049a19bc31a82f5002a0154295818923dd01560108039049a19bc319801500aa05fc285405580420934277824f13c60b940c8823f05e62e1c32f80150b06185402a8081072602b632380c08103008401c801305e600541b281e880732e6c9fa401380260084179807925d606ec064839305ca0c1446489e3016e2e1c00a8039149e1b6c133862900620464040832c80f32e1c00a8159245d007e1b2813880272e1c4f1802100f2093459e8fc70c76166c9fa8253241a0b940c8823f05ea0bcc32f80150b0618542858a4f09aa0fdc0569551279e0304323835d281e01d40038d090816004c8588ffb1f3e007c8784013881210a404882371b46385c6f780131b7d0306204812a80f3030403c412b8256001c5df807f046e0502095c8a702890306010866f0c661654127820d018248340c882f505e60b445c3865f002a160c30a817f015a55449e7812b00ea34240338b93259e52f41b2892d11a2203c47741419cb210a48c0412ba28639043a28f0280f319cc01cc0150a15008601c862309024d0c4638020807300e4a629017028200e4046801508c6142c4f180b7170e293c133808109b900e653f8155162a164c0a08623170e005428580390dfe53ec095807927cd05560a0862309022e1c00a81551742184c0acc0390a1505560a0801507ee142a0a0c623002a4c64336922f0c6a53ec0a093e723621fda0a0c623263248bc00a94030ce64fd41218481226a094433686330b26284420b81410c6a14a403a8d0917aa13e433b41459e2239641699180828305c48bf4137aaa24f3a077c7db27f20102074c6230d0e12b434240b587b21e9a042d4e3297a11e41bf82fd07420e8c9f8833101d2068c09b407f8b462af2032d1810ab241aa020c7db01b61ecc31182c10d0d00e602081590072005436d901700ca12cc2978511096602dc9fe8a5509b202147334065816a056400a93e701ee188c30180650b2a15ec6d34065802a02d40ac8ba727ce03dc06180bf00fe1b6c0208039149e278c13380ef0c7e1644032851117a103be31486c2816b01fc00a87db0127188407e86870d0a070c1608add28da153a032caff0125015614f80ef28ae166a020c07f00720054336804100aa16542cd84d515362184581860100ca285c0af8a5680cb01fc3368041002a00e402a859b09aa2a6c43086010b2a15ec36d815915c60ff410b836527ce030c0d8405580fe19b436d84ef02b200e400a805507fa13545d88a9b057a2fcc4308661022a373202ac0150b2604ac05f824d27cd010600a807f0cda00e42778159016e0dcc7e1804114ca2a4c02a806505ea053a032c01503064f9a02ac3fd0db600545d8824d0e9618a2020c07f016e00e41b98fc3002a19b436d87e118fa13bc0ac85930b36283c31c80b50fa24b24979806504a2093490094f101fe20449f38c0b10d603740c0807503d204a40d681a3028a0154020912f222a0a1478f4041917a108c0a080411b1905160a28475085210847078e230b4a05520a2c187034a0a140a2842f1e290696893842f1c69061e712842f221906060f48075164604a40d6816322263c74142912c82c710a42108e6482b300e405b818f023e0dca03fc65b0cae2bfc4e1863302fe1b6c2ca841902b2058c311824d00fd058e32d86570c82005457f89c30bd2083405b816315fe024c0c087631a850606257857528de2cfc02e8bb482c72f1c9f88b5682b318cc36d85950b2605fc01c80b728da2fcc042c835036d00e601c83f702b218cc0428595002a093c505408582b200e431985950cae196c31a836b002a191404294f882b300e40c383f706d60fd400a868f02b2302c2a4835f202e1cf40b182e7030200ac31193e70b22180c0c1c0f71b4d05660c1838703060e2c00a81590d1e22dc0d280f7075219120d2c0f301b5060e01c801507ee060a0c3c3f50c7212dc2ca835f16d22fca0c0c3f707ea302c5958549022a2a9439e403986d600e41af93ed0966182ca628b0f27fa00540bf85110c66489a0a0c063084611d41df8e2d232a07dc0a04055a1ba325470c4039a7d2180400a815906be) (q (ReplayFast.packedGroup 6 0x15c420885c50ca216aa027c04f032e1da2056c1210cae19b40908657027a04dc0569215029e489c9a040ad8156048432b814d0966055407786030a9251b400980db015a029c50b815082ab48b44ec415181ee09620a6c1370a1503be090813701dd04f60908013027a12640908657026e05440a687b282a32184090414d8cda03be42c850a815b02b409083710932195c00980ab026e19b428584b310b20bdc077852a815b048432b80ab016e02b41e88418815b04dc0568121002601d40a783ff01ee328a056c1210cae004c05580b706e212cc42c82f727b214ac0568b2a8197032c88a413b8156278c11e40ab815604ea0a2d08f1dba0a1484c4141860e0482055c0ab024104ee2fd8622826f002c090413582ba000a096c05d0171049e57f881682332bfc41941018966000a078c3130c7d03ae9f6800281cb2f9431f40cd8a52000a060c7770005021e1f08074807f13d403a403b8056275a00fcc072535004657c8259032621a2005c011001648bc28380b7003d004601d8011001648bc28380b729be47a48eb856313da120432b803f0c76021c3788a7f044d021e05b81390902158c344808702120f541b58197268211ac2504087816e04e40b78c4307aa0dac2358a2c807f042c31f813b00360c4a01dc011001648bc28380b729be47a409c8505007e195c2b1868913da0404009914d06ca2dec45c88990181002e0058657245e158c4f680cd06d600fc34481010a0e046407880eb1b220302005c0b7245e195c2b189ed090203340b9868906ea37b42b48075007e00440018557092a125c005808715c2528caae8669262a0d940cd815f009228bc22b80b7017204a409380e503a61b943528727261231c401d8f8b22b23e245798f8c824f34dc044c089024e145c0b4412782c639b2044ce61084239a2005c19900160224334411986ca28d2066c119024e13bc91786570ac627b42f48507016e02e4096877f019a2f9c30e922717ed04b69178507016e00fc05c86570ac61a244f681010bd251f4076831d06be083449480c10c3a24ea093c0b7007e48bc2838771024e083400884f1000612bc09640cda45e158c4f684811bda195c344803f016e126c1d480cc825b0c742648a78824f00fc917856313da120409388ff00261fbc1134127816e48bc283803f0ee2046432b85630d1249f44f6810100ea030412c8c97120a173c4524119a45e00fc32b85630d1227b42408ded016e1ca407b9227019b033406d4101890203f44188006819b0e3c1b9403fa45e033401f825109dd00fe06682230a0e03341b880110cae2f6401f80b725f650ac1b18312807f158c283810100ea0a0405b811927ee00fc2e785c517ce4534368403f816e141c9fb86570ac61a2493e8075164602e4004803f033a3fa4275918c8233141c05b81390ac6040403a81191b4a3e3c2118f968233141c05b8139002203342b18569020227b424082a300ea000c08c849509360b8c0af81408233158c00880cd09e2141c08089ed09020a8c08c83630259046627782430cae049c2de856d00ea083408c8135131e2ff426641358f5a1632093c9ed0902089a080c9ed0902040208cc0030b9e3cec4c7410186c604c2066c11905d648bc08c8101019a035c09941018a0e040409a8563024e128209ac26115bd04060e2865701b6151c3448bc109420e3c1b8826105020402096c0110cae00e423541198cae04641528137025a27b42408ad10232195c1528137025a286c2838ded0d12004409a838f02a104b60088547025904de07b922f0a0e031c08c82a5026e05340a2849707fd053632b81310e1e0d5c12c91cb2429051608c922f0a0e04dc03a82a50022000c32b80b70ac615a424b868906b60dc409c81418e76238446d8e3111b104d606d85ef19bd046691785072946046407880c18022195c09a80c0826f004432b8d490183030412c41318cae02dc5174119a45e0a0424a836306e20984080c0b7017201248fd803f8172141c9fb803f17cd03c62b180f11706128205ac1b3033102c600d801d0b0102be23e806c814f1f44434409983420122001c09912be0dac001409981320342050c5c900e9026604c80a1134e24c44d088fb00061f9c1b281008143026447d80030142084494d803481432684090899d1262004c5ae89a281330dc4001403586ca0122011c21102f9000e05b80350142257c00188fb15fe046401180a7133a004c4d188dd126201ac4d3922f0a0e262c05a92ae800700d44af8aff0232008c053899d0026268c16a80030a0e4c6403a8a31133d000e46e8131130a026401a895f15fe046401180a7133a004c4d182d5050202dc09c8b21000628a4057882914d602c406280c713ee268400d801d04f211343068f6082632bfc08c8023014e2674140878311ba02dc08f898b1642374446e80b702322bfc0118783014e2674140811f164200d40508b0127e9047e28383f72362301426f84b7182621b2053c035016e02844988bb3014e268c05b803501422bfc08c80090045029e05b80350142257c4988aff0232008c053811e82570f9403a411f80d6269a02ec05d0109046608c803512bd04664cd88dd12e613e48db403595fe00d4a0181190a0e262c255940309e203449a488dc823304c44cd86750a9a500c285853700ea02dc760833b133e10445ca915281c3) (ReplayFast.packedGroup 6 0x1f401c80011ee202c4a7a40018022048432c93430cda02dc5a0814b094e005c8ed81e909aa299430a93a70b3a01f425f80d5178a06ec22b83f1006203fc0b0811513ce0dcc140810505da208402d800101b9016e95683f28003016c89e800105560b7438287030dde1ab46ef809f1ddd016e77c90511dc63da201cc121002219642538017182a19b48ed8a1126860c1c0f480b709aa29949d380530b3a01f404b80a301aa2f141f88b41006200e41888363144209e402d40398336005c30a837305020e4c4ff82ed03a200e4121913d01ba018c00082ab05ba026c3808f0d28923c4206ece0d01b6433a051c121002219649a180b700a601f40518a6f0163276c5c640a38242004432c84a70cda476c9a181e909aa29949d3805300fa49ec19c863f0c520c441f880b080a704840088659094e0fe424e8a65002e2f1402b937f142203349a18053009a00647608bb701621ff41b280a281633dc404b88e511be2b1c46c40979b2a036c04b402186ca539a008c1210022004c00b80dd0042476c08980b1137a258c065cb07135102c603b8017138a26ac0bc8537016232a42af40b1802e0d943db92a4802300844f28c6719e2037406584170022500c913833b06be133c93d865726fe07bc6b280cd016214d402440b196963152008c02119e2105c0938011023204a49bf80b082530374065802113ca35943278c6719e2133c9bf80cd098226ba008c1270042279424e846908ae33c4065807d0cae48bc09981bf099e476c0aa801105020dc41b18a5d0d8647849a08de50d1a3b2a093c0cb0042279409380dd19e201f41bf83771aca195c9178133099e476c0aa81e30021049e639807718d9046699088c90949037606580dd1275044e19d864481bb004c02540cb8c2a008405081a9093a0fdc4da40b18e6e2f4a010c1211bb2046c00580b700420054025947d00e5012e49a8077126d008609080b71bb2002c010811b00e651f449b4021824220943f48dd9261e141c005920b082e028403b80b12a6600840e38567247e012c58288c906ca0374065896881bb31fc6158be306ee2f4a065c0cb2a4a2e22065c53b297902c61fb89b88043323403b80a10a0a002c2508c371372008406585a101b639ea010d2250041012e2b380fb1bee0302010cae1261e141400580b70aae105c64684a101ba03f461b9321014201f49fa89e3048621b40258021021202c481c90791e3605d40bb81d481e3143c135866e81df11fc9c040e98202033203ac42300e9038e213807481b710a403a40cb884a01d205fc42100e902c62188074815b104403a40ab8a2a1552052c51502d9028e28a9230800714ac001409d8a5e000a049c165000502462258002811b14fc001408b82ce000a044c017044d01e60de80e2809f05140278ef105063bea027c1131631011663a84dc808345fc2728fe08073447c80f85172245005e00b8038805f04a403a40278cde048200bc363002e02ac1b280cf1f862764187835f004e0e3c3b9881a804f02ac4ec802701d218843ed801b25aa04ec14991bf026e01045c687ff01ee01d40179337008a04a200bc363002e0e3c06b80c3009e01e41b28089241a152c04586570cda004c09b80b7093e004457a825915d22b12045c0890cae0534336408980f2013c1af8be104b901e600b80c90c4203a41c7868b0c6e013c06180d501460d7c1ae93bd04b62f045f0404f802e0e3c06183650dd6048432b866d241a152c8d0807b23b6288a00bc2bd01220d8c0278017171a04dc1b28e3d175204845e0814f018e01e400980b706ca02ac12c8ab7013a107400980b700ea04dc09481ad174602e45d988d080f3004c32b866f0cda02dc09b8365015601e400182591562142a03cc657016e145403a82590022027445f92c9083a05ac39d404f826e005c5c680f7029e048200bc3630e52022c1af807d017e023409b80b706ca07ac00b80070242195c33689ed048a1dfca358f551ece3e847cd85dd10b5005e00b8027016e0964106822d0026049c9f881188073048432b81370cda00e42854045974632a45e481ac8073024405681210cae04dc01c8a9917ae2afc36140398242195c33780ab0242195c04880ad026e00e490680551a4647e40af805f009e29940aa8657269e02ac63e8137008a053a027c0910242017c055865700ea13c40568137007248348fc8531242a01e42f48c7d0026053c235804f294612a409480db06e20124044921d1369022605b80b9243a524c480404f8cae004c05580b709ba013c235405fa45e048201cc1210cae19b40908657002602ac05b803914ca017c537933729ea02c4078405f82420244055865718fa4d0401c934f14ca055409b82bd0fb60e440af80458126115c00980b70e3e0f6403a8657026e2c5c008820d05020dc4151804500be2144472942d11c1017e6f8868d1dad01165d1942d10b500e609080b701224d0432b80ad0072094c39494a300f6006c00c801d058e2dcca2e815306e500e6090809114da4d04055865718fa01d40568003002604dc05b812901e6053c04981b100721b34235815f038603a42f4804f09ba036c1b880a504ce07c4022805f164638ac2118dc080bf10a4044404580be0114044842f03fe462c28b9030808b2c8c7158f97225e032c7f8919d207611c402282a9039d036e5d1885b1952)))) (q (q (ReplayFast.packedGroup 6 0xf40dd813120b605ec0cf88db010e2b3a014c0b7011a049c0038028802b02dc0468127000e04e409b80150ef22dc41bf81a30171001e0c7801b011a001c04080150ad205cc09b855701e20d94033418f826e0d940af40f19c823f341ed90588103023405b813700e6006c093811b16ce2c04386400786ca001a00dc08d024e03c2003c081011a03d400e812701e2106400d824f049204dc0af94a306e221e400380510322427c78190fb050e2402040c13702be0234a51856301ee01eca1a8371003600748eb80811f9a363c8a04081831e09f404040038006019c04f91408383476c5614131a28e4d3c72240d98302036204cc58f0131029625a84d68023004405240558022015202dc01100b504860988120823f047c09041bf8022191a0dec0111951004e0098120837700449ae41b980224c2a059c011016506de008924a821b04340904009801204820d6c011035906d66338120836700443e78120836300449a04089811204820d5cbd7024106a600886f90241069e00883f2834b31f409041a380222fda0d0c01110b506760088ba2833336bc0904197802237da0cac01114b9064e00886c2832300443db40678022019a0c7c0110f61001e00880068313129c0904187802252120c1c01114110606008932082fb0044a4d417794ca04820bac9ed024105c69fa812082df4854090416d80220dca0b5c66d024105a6335812082cf19640904165802231aa0b1c01112b9057e008839282bb004417c415b802207a20acc01112c5055e00888d482a700444b44151802225820a7c01112cd0516008896c827b004463c413b80222592099c011125104a600888f2824f141c0904119a632048208bc00b1489044e00588da821f00445c740d980224e0a019d40f2a2200ca022c0d7018e036423f8044821304aca9d40f3882e2e6204dc09b0241039e6ec81208017002c073801112ba2634583892e81cf0044090800b133225742e6898c8017048400580dd178602dc5a782fd0ef20c6206ec0110242257406e801301a224bc02e898e81bb02dc05c8995125e0044035895c81b71bec38340cd8242195c0798cb4817b13bc0904071905e272a012c121060e3eb48aa401182420094a0180110a150096090833b004a01c41b593a680e3050409080252806476c00084d506d620941ce80bd16c233c493d8015286e39348308fd71afe01c2062c02b117e1c3205ec1211d82044a05acb85024101164f980e8804b04841b5836706763b0491384ef0c6a18cc1b48025008a0eec1af859309ba48d455c8c130a05011609092270c6a0bc4022812106d2489c31986351d820cec1b5836709ba164c6098ab90e190096090836b104a009496e82f319e10096090836b104a079c91386351d820cec01287a4815723bc1088934814b0d8c1b281ac814726ac29b89c4813f14ec29989b2813326f44dc8c87136d01563618055264a4e02046c6730241018609080130939001609085071d7a0264090836d0a0e002c4128005000215ac0888495013e018404683630382019c073409f8242040404e91b118ce135a04cc12106da141c002856b0222027c029c09900a5027e09085070137004c7558aa081330484005953300c10236aa2806080fb13cc09581a90b1101569c08055182901862b58c8d0155014e08080c1013a135c0468aa2807704247b84033975a000a008c12106d62094760833b016e0044014c139002b3df400a8f77082e3de406d91db1b31005605f8fad1ef10046008836b016e2dc4014801506d24fdc05c8bb30ee100a61b580b70022314c0058ec10da20cec43e8be701420182010ce7d0ea63772008c8250241000600881210cb2129c000801313c90006090800100a600a4008865923b601f49a1802101b2031c06b848128e249ec2768865067200ec760815b08d21244401837105f20262010c1210002014c01480110cb2476c253807d004218ec2bf84ed10ca00ec2348033016249ec2528c6f144203141b8809902b609da04cc0a7009e01a648281a911fd00ce2768157016a0ce2010c1210002014c01480110cb2476c253807d0b6e16f42f482cd245a02dc76080330cde008400b862104860d9413f840306e211a4034804f817a036c027406991fa29a448440399cb2036c8b940338d2618fc01887a1022a042c019803b08d20662014c0110242196403e826726862d02000c12100221964253800108fe00e42678029002e018e50880688053048401c84cf000211fc0088659094e33c463393810052027201cc12126320042000d3430242004432c84a7000207a41da8306800300e409080110cb2489c09080110cb2129c000805a807304840088659007200a691380288073476c060844500c600e406d90770a2e401a01ccdc50a2e37aa014d3430242004432c84a70002127422b8acd18ce33c49d38db7007203bc7b880a5021e04248ed805b13de2f342dd806321be0d8c1aa83510cde029c04c80db1882091c01440999bd213ac6d4402981b6323c0278fb70052419476782b503561c6a031cdef01b641ea01cc12100221964253800119e236dc24e83f118ce4e9c029807d019a478408b80c50072022c3044039816e279c1b982a5041a00e202dcba30352297201cc0b70131000609080110cb2129c00b8a651422000404e8ae501990006008934300a6) (q (ReplayFast.packedGroup 6 0x27c8424037816e2e52014d0852102145c80640278006005c60a800d06ca004c0de819d013e02b403b91a6804300341b280170026000c00c801d005e06f403b819c801f03cc001801509ae0004014800e800700840749487001a03040458031003202dc0228027005200bc001814306c6034c0d6835518de00b2014c46300c21ba2013c01514221372010c045002a009c04e80211072154c24f800d06c202440838cf080430054013809d290e00341b18361006212c400c80cf002e017c6738af500422f741fb817f045200bc0148195037a068434180ad014217ac8d54021802a033c0aa84b10041009e0068363002a12c4045809306a2154c0b78079019e005c02f8ce7163a008605380b504b100660068365002a006401084d68033049c0ad4015801a18d40c4801506ca056a00ac63502d6134405b8189020205dc0068019182a009c01880af00660074017819d00ee0d8c04f81bd035a3ca401b812f002900c61b2800c804f18d402394a3016e062425a8177001a03dc33893e7020e070200cc635031204040138031008200e40778018808318d400b818919e100e631c8635004e013c2de818902024e0404440278c6a18f40d280270e1d00c631a816b002e1344080818902ee0034017803319e20d94077805b032a0d240ba4029801a2fc49088686802b429c70180752155003600a800d026e00e451d8060801b02dc05c804b002a02dc06794e700c6013420180390052167400b81371802017ca5183830e5203d49a78051009e133c26a80c303622d04020839900aa00c451081350296003402d82a5009201a417f8697011e3b6c7ff832e80c7005405b80cf0096539c01c8017026e017c02884cf1682033424e8cf101f2118c1fc80550366222c04e80310092045409a882102da0b24106929a809700e400a8017026e033c67880550096040407581a90b6616b4085404b802a04dc00b804b007202dc028888b005200bc06780411e5216ec1098259041a039402d819d28e60682028c015004e0482025c015002e04dc0668c02801b0a9400681ad1dae412c82b811d2085010631d9565148d00e600a8017026e033407c860d036500ce3a38060803b305404f91a7232e01d473e4015802a01042ab817d260206dc033802902be106c00e853301821f8c074401d807245cc8c09317017e45b200ac0410aae057c03180150a0a476c07b807b01d600748eb8067013e46048b680bf22e5005600a80510082155c0af80670065005603180510096057c0378067002a01cc01c40158082155c04f8065002900e601c918080df012c05b806f005d01ce05b806e80cb03040c680ea80c701042ab8c150202018c26e811b016e03b2028c16b02ce03cc31a84d70082155c0af8063000201440df817923450146032917e8083019c028894b02be02dc05c8041009600cc8fd811b01d6305404f916d230202fc8b9806f88fa28ba019c4cf268600048ba80632302027c27580331fc1018e23f8062808305ac31a816709ae13640798001008101460af812700de15ac03980510002049c0738041a2ea4c3c0204051824e014426b4073824e4d0c052810c80df049c0148567060603cc5e9405780ae17cc49c405780ae17cc628405780de015a01fc12b007e481a02bc0570be617c42f4813d020a04a202bcbb30be601bc0b2806f0be217cc02b406f85fa192c51b85a727ca037c3184057802604f2010c02109b2014631a816a804300a420b802080074b24001404f8496000a025c1690005011e1298002807b091c00140378486000a010c057016e00f401b83f7251a012c02384450041012e0c180c0807b0614a774037806e4a3426980fb08c600040c18197001e027201bd28d016e134c3748aa1030a027402380218002003e03f802101c6003a014c119037204642b48028805b013c006402986e204642788167038e0d9401680290356064c298855d0a4500b608c84f1038e005c2b081a7005900a62788561016e00a2016c3a302a100a60a880b9005226bc03589b280532f2c7f98a8e804f18142448174804b05d42408088803312040ba4007812e036a001c0070282004c00180b7295a49ec0a380c501aa0bb43d2400fa33a469c28b903a800f000c0a3802d003200ac93d819b01ae030c06a814924fa4c3c0cc8007004e059c11f8611083a003c1b1836501520092007c00f00a206448a28e411eea44ec82c8477057200dc0704025800649ec06b8147005a009c0b3841d03320354308802b047e0524987940f0ae601444714007a95a000e0a080030052088c0098007007a03e4012403d870600a6001814113c608942cd402580361e92001c029000e000c49a80cb02b1000e01486750282001c001804b00ee04ec05194bc8007000c0148141000e00f44d580ad004900f6830867500de4d2c059803d22aa450c0de8365037d01be29b9162807b4d2c0569154800700a433a800701b205f4046810f02b606dc07d802713f20d9431a8002805302f401480ad137a01dc0124029817a05044e2401b81fa057200ac537030d001e00d8fad011a049c05b8007005204dc3bc80150aae00f40378073012a391489d8037030206ec82d8e01024a0372037c029000e023409380b7012a3f3a01ec08d024e02dc0038029002a0254003808d024e04dc2ab8fcf294601bc89d8f050302) (ReplayFast.packedGroup 5 0x1605c8009002200fc000800527e208441b888f8802300240038017001a26f40ac805729c5002600689350012000449740098256001c05c8013050200240038011031624ca009c0b9004623ba008c017127d00360098007800202dc001800d000e00544cc84ab002224fc05c82fd1a9201c44e240118002266405c8909127e0bf44e587e722a2004200ac0b7000e005400c80b9003617b430e806b11dd006e03589388033005400380b70032000405c837100d62dc200cc00d044605c41b884f12a42001200ac003139e001c05b80b912760dfc4e3945301090046024836511d5001e006800300220d8c0a2813300ce352432780070275004605b8003028a02e409980010252058c9978157029e1f3401a400d816e02e40088159001a04a410893f102650046008800d86e20032008c011001a000c05b803501724a6c055806b003e2422008c003016e02e44e7893b137201740a9400d816e003400280b9024a0044a3e893480230014007c12502110036473800311d6055c05b80b900d62342003c0570cf500160008112800700040a6805e80030004001800502ce062400a84dd007a084c61740018002032400280310006059c05b8015001a003c0038af50562137430486290c46058431f813f1cd5001e001800102ce06245e24001801a003c00181670312005c9bf80b701a603a400280330062006400a84dd015e0d8c1ec91db00024e9c00894f51ee2001c47080b913c22332008c031002a001426e93a70006059c8ed80b7015e00340078189002e4dfc06980e90032115c0588027000e1d5a007c0050006059c0c48033006202dc00c8015001a0cfc24e80f908ae0d8c57a82b109ba02bc02c801b25aa476c0008083111618240158279005a06b47aa905720863b5c82780430d66040a002c5050006059c0b580b70062001403684d5118e003400a8189003200bc0ce801119e60342002c00302ce05ac26a800d06c602dc01882710312031c43891d7090211ec33885bb08d600f49f34003801a0d9400e800f0006049c00a84d7268602dc07381af000a00041ec8137023e026200ec0190006049c00780b70ad60444029400f800602dc09384950135000e00180150395000e7d68021000633c407780250042127422b8cf1001a0d9400780030032009c01484d5003a00bc0de80a1032900a6010800319e203bc00683650032005401984dd036a000401481bd030e065404f94cc804f03bc00683650032005425f803b1ee2137407f8001274e027c79390851dc63e7a007c0b700060054006805f14aa136460a800f06ca53ba010c00d06ca00dc0018017182a006401080270002))) (q (ReplayFast.packedGroup 3 0x1c0058365002e02e405d89088003000c005800101720024002801506e20d94009808504224a6c0074013817200140428012802b002405c8005010a0052008c01d000600140088019001202e402e801a803b001400e89b5002e04dc33a8005138201f450a401d800a26d40028937003a04b4004401d800a2712000c0011331006e0008bba80330004680401580022ee2009c001151500460008d0e801f00045bf400b8002004405c8013001e002a009c007002e004400480b911d60174468401191c2000408b80b9024a0014a9084f1023226d2004c009017200040d1831905fa04ca004c15906ca0dc405c80bb0251) (q (ReplayFast.packedGroup 1 0x240058007002e00040018365137a26dc47f8acb0091000e1b8800a8003002c1b880090006004408c84f1000204ac05c81230172001404288ee8007) (ReplayFast.packedGroup 0 0x5b800d0172)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36599 : (runProg 6 (evenMask 217) (s36599,get4 s36599 0) p36599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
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
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h91 h94 h100 h104 h107 h110 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s36599 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4272,(R Z7297 u28 28),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),(R Z4953 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u100 100),(R Z5529 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2859,Z6802,Z2859,Z2859⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4558,(R Z7477 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1076,Z5206,Z1076,Z1076⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5652,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3256,Z6884,Z3256,Z3256⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4779 u12 12) u76 76),(R (R Z7650 u28 28) u116 116),(R u1 Z389 1)⟩,⟨(R u57 Z1245 57),(R Z5321 u91 91),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2254,Z5774,Z2254,Z2254⟩,⟨Z3545,(R Z6990 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z4848 u12 12) u76 76) u100 100),(R Z7794 u116 116),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1566,(R Z5423 u91 91),Z1566,Z1566⟩,⟨(R Z2556 u117 117),Z6722,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨(R (R Z4018 u12 12) u76 76),Z7141,(R (R Z4018 u12 12) u76 76),(R (R Z4018 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4322 u91 91) u100 100),Z7349,(R u65 Z26 65)⟩,⟨(R u84 Z902 84),Z4989,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1821,Z5576,Z1821,Z1821⟩,⟨(R u104 Z2914 104),Z6820,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z271,Z4650,(R (R Z7529 u28 28) u116 116),Z271⟩,⟨(R u94 Z1116 94),Z5237,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5671 u100 100),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨Z3352,Z6901,Z3352,Z3352⟩⟩,⟨⟨Z450,(R (R Z4796 u12 12) u76 76),Z7701,Z450⟩,⟨(R u94 Z1320 94),Z5351,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R (R Z2321 u61 61) u173 173),Z5823,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3661,Z7024,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4879 u12 12) u76 76) u117 117),Z7827,(R u7 Z713 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5448 u91 91) u100 100),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2619,Z6744,Z2619,Z2619⟩,⟨(R (R Z4042 u12 12) u76 76),(R Z7172 u116 116),(R (R Z4042 u12 12) u76 76),(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4396,Z7404,(R u1 Z42 1)⟩,⟨(R u84 Z997 84),Z5013,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1888,(R Z5597 u100 100),Z1888,Z1888⟩,⟨Z3018,(R Z6839 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z319 71),Z4708,(R Z7589 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1163 71),(R Z5264 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2140,(R Z5695 u100 100),Z2140,Z2140⟩,⟨Z3412,Z6928,Z3412,Z3412⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4813 u12 12) u76 76),(R Z7738 u28 28),(R Z514 u12 12)⟩,⟨Z1461,Z5372,Z1461,Z1461⟩,⟨Z2430,(R Z5847 u117 117),Z2430,Z2430⟩,⟨Z3866,Z7062,Z3866,Z3866⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4895 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1666 1),(R Z5471 u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2667,(R Z6762 u116 116),Z2667,Z2667⟩,⟨Z4080,(R Z7217 u28 28),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4448,(R (R Z7451 u28 28) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1023,(R Z5043 u117 117),Z1023,Z1023⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z5633,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3079,Z6857,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4745 u12 12) u76 76),Z7614,(R u7 Z336 7)⟩,⟨(R u84 Z1209 84),Z5296,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u43 Z2194 43),Z5714,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3470,(R Z6957 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z637,(R (R Z4831 u12 12) u76 76),(R Z7765 u28 28),Z637⟩,⟨(R u126 (R u94 Z1533 94) 126),Z5401,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z5864 u117 117),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R Z3988 u12 12) u76 76),Z7107,(R (R Z3988 u12 12) u76 76),(R (R Z3988 u12 12) u76 76)⟩⟩,⟨⟨Z800,(R Z4933 u117 117),Z800,Z800⟩,⟨Z1723,(R Z5506 u91 91),Z1723,Z1723⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6782,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4204,(R Z7263 u116 116),Z4204,Z4204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4294,Z7301,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R Z4959 u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1765,Z5544,Z1765,Z1765⟩,⟨(R Z2872 u117 117),Z6807,(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4579,Z7494,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,(R (R Z5210 u91 91) u100 100),Z1088,Z1088⟩,⟨(R u71 Z2021 71),(R Z5657 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6888,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4783 u12 12) u76 76),(R Z7658 u116 116),(R u65 Z418 65)⟩,⟨(R u57 Z1254 57),(R Z5328 u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2289 u100 100) u107 107),Z5778,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3550,(R (R Z6999 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u94 Z681 94),(R (R Z4857 u12 12) u76 76),Z7799,(R u94 Z681 94)⟩,⟨Z1588,(R Z5428 u91 91),Z1588,Z1588⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6727,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4024 u12 12) u76 76),Z7145,(R (R Z4024 u12 12) u76 76),(R (R Z4024 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4344 u91 91),(R Z7359 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z906 84),(R Z4994 u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1828,Z5584,Z1828,Z1828⟩,⟨(R u57 Z2941 57),Z6825,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z294,Z4672,Z7548,Z294⟩,⟨(R u7 Z1132 7),(R Z5247 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,(R (R Z5683 u100 100) u117 117),Z2083,Z2083⟩,⟨Z3359,Z6906,Z3359,Z3359⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4800 u12 12) u76 76) u91 91),Z7708,(R Z462 u12 12)⟩,⟨Z1328,(R Z5356 u100 100),Z1328,Z1328⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5828 u117 117),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3668,Z7037,Z3668,Z3668⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4883 u12 12) u76 76),Z7831,(R u7 Z720 7)⟩,⟨(R u94 Z1633 94),(R (R Z5452 u91 91) u100 100),(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨Z2632,Z6749,Z2632,Z2632⟩,⟨(R (R Z4047 u12 12) u76 76),Z7179,(R (R Z4047 u12 12) u76 76),(R (R Z4047 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4408 u117 117),Z7416,(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),(R Z5017 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1899,Z5609,Z1899,Z1899⟩,⟨(R u57 Z3022 57),(R Z6844 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4724,(R Z7594 u28 28),(R u71 Z324 71)⟩,⟨(R u71 Z1171 71),Z5271,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z5699 u100 100),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3422,(R Z6936 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z4818 u12 12) u76 76),(R Z7744 u28 28),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5377,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2441,Z5852,Z2441,Z2441⟩,⟨(R Z3914 u91 91),(R Z7072 u28 28),(R Z3914 u91 91),(R Z3914 u91 91)⟩⟩,⟨⟨Z772,(R (R (R Z4899 u12 12) u76 76) u117 117),Z772,Z772⟩,⟨(R u65 Z1694 65),(R (R Z5490 u91 91) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,Z6766,Z2672,Z2672⟩,⟨Z4092,Z7241,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4456 u117 117),Z7458,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1032,Z5049,Z1032,Z1032⟩,⟨(R u104 Z1963 104),Z5638,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6863,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4749 u12 12) u76 76),(R Z7621 u116 116),(R u7 Z342 7)⟩,⟨(R u84 Z1219 84),Z5300,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 Z2206 43),Z5738,(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3491,Z6965,Z3491,Z3491⟩⟩,⟨⟨Z646,(R (R Z4835 u12 12) u76 76),Z7769,Z646⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5405,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R u104 Z2498 104),(R Z5869 u117 117),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R (R Z3994 u12 12) u76 76),Z7119,(R (R Z3994 u12 12) u76 76),(R (R Z3994 u12 12) u76 76)⟩⟩,⟨⟨(R Z807 u76 76),Z4939,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1732,Z5511,Z1732,Z1732⟩,⟨Z2825,Z6786,Z2825,Z2825⟩,⟨Z4236,(R Z7270 u116 116),Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4304,Z7313,(R u1 Z17 1)⟩,⟨Z882,(R Z4964 u91 91),Z882,Z882⟩,⟨(R u43 Z1773 43),Z5561,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2876,Z6811,Z2876,Z2876⟩⟩,⟨⟨Z261,Z4632,Z7506,Z261⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5216 u91 91),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2059 104),(R Z5661 u100 100),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z3318,Z6892,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4787 u12 12) u76 76) u100 100),Z7669,(R u65 Z427 65)⟩,⟨(R u121 Z1280 121),Z5342,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R Z5783 u117 117),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3633,Z7006,Z3633,Z3633⟩⟩,⟨⟨Z689,(R (R Z4863 u12 12) u76 76),(R Z7806 u116 116),Z689⟩,⟨(R Z1600 u91 91),(R Z5436 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2596,Z6731,Z2596,Z2596⟩,⟨(R (R Z4030 u12 12) u76 76),Z7152,(R (R Z4030 u12 12) u76 76),(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4360 u91 91),Z7370,(R u65 Z34 65)⟩,⟨Z928,(R (R Z4998 u100 100) u117 117),Z928,Z928⟩,⟨Z1838,(R Z5588 u100 100),Z1838,Z1838⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z6829 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z298,Z4686,(R Z7564 u116 116),Z298⟩,⟨(R u7 Z1141 7),(R Z5252 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z5687 u100 100),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨Z3376,(R Z6915 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z485,(R (R (R Z4805 u12 12) u76 76) u91 91),Z7717,Z485⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5360 u100 100),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2401,Z5838,Z2401,Z2401⟩,⟨Z3756,Z7050,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4887 u12 12) u76 76),(R Z7842 u116 116),(R u71 Z733 71)⟩,⟨Z1640,(R Z5458 u91 91),Z1640,Z1640⟩,⟨Z2656,Z6753,Z2656,Z2656⟩,⟨Z4060,(R Z7186 u116 116),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4416,Z7435,(R u65 Z67 65)⟩,⟨(R u84 Z1010 84),Z5031,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1921 u117 117),(R Z5613 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 (R u43 Z3032 43) 57),Z6848,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4736 u12 12) u76 76) u91 91),Z7601,(R u71 Z328 71)⟩,⟨Z1182,Z5275,Z1182,Z1182⟩,⟨Z2166,(R (R Z5703 u100 100) u117 117),Z2166,Z2166⟩,⟨Z3428,Z6940,Z3428,Z3428⟩⟩,⟨⟨Z621,(R (R (R Z4822 u12 12) u76 76) u117 117),(R Z7750 u28 28),Z621⟩,⟨(R u94 Z1476 94),Z5391,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R Z2450 u107 107),Z5856,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨(R (R Z3973 u12 12) u76 76),Z7076,(R (R Z3973 u12 12) u76 76),(R (R Z3973 u12 12) u76 76)⟩⟩,⟨⟨(R Z779 u12 12),(R (R Z4903 u12 12) u76 76),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1701 65),(R Z5494 u91 91),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2680,Z6770,Z2680,Z2680⟩,⟨(R Z4106 u117 117),(R Z7251 u28 28),(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4474 u100 100),Z7464,(R (R Z162 u12 12) u20 20)⟩,⟨Z1046,Z5056,Z1046,Z1046⟩,⟨(R u7 Z1992 7),Z5642,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6868,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4770 u12 12) u76 76),(R Z7630 u116 116),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u84 Z1225 84),(R Z5308 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2242,Z5742,Z2242,Z2242⟩,⟨Z3503,Z6975,Z3503,Z3503⟩⟩,⟨⟨Z651,(R (R (R Z4839 u12 12) u76 76) u100 100),Z7778,Z651⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5409,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u57 Z2512 57),Z6714,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R (R Z4000 u12 12) u76 76),(R Z7126 u116 116),(R (R Z4000 u12 12) u76 76),(R (R Z4000 u12 12) u76 76)⟩⟩,⟨⟨Z811,Z4945,Z811,Z811⟩,⟨Z1743,Z5519,Z1743,Z1743⟩,⟨Z2830,(R Z6791 u116 116),Z2830,Z2830⟩,⟨Z4248,(R Z7276 u116 116),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4311,(R Z7333 u28 28),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),Z4978,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5571,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z6816 u116 116),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z267,Z4640,Z7515,Z267⟩,⟨(R u94 Z1107 94),Z5222,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u104 Z2072 104),(R Z5667 u100 100),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3323,Z6897,Z3323,Z3323⟩⟩,⟨⟨Z436,(R (R Z4792 u12 12) u76 76),(R Z7676 u116 116),Z436⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5347,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z5787,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3644,Z7016,Z3644,Z3644⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4867 u12 12) u76 76),Z7819,(R Z700 u110 110)⟩,⟨(R Z1604 u91 91),(R (R Z5443 u91 91) u100 100),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6738 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨(R (R Z4038 u12 12) u76 76),Z7159,(R (R Z4038 u12 12) u76 76),(R (R Z4038 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4372,Z7379,(R u1 Z38 1)⟩,⟨(R Z942 u20 20),Z5007,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1874,(R Z5593 u100 100),Z1874,Z1874⟩,⟨(R u121 Z2961 121),Z6835,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4698,(R Z7578 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1148 7),(R Z5256 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2126 121),(R Z5691 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3385,Z6923,Z3385,Z3385⟩⟩,⟨⟨(R Z489 u76 76),(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),(R Z7733 u28 28),(R Z489 u76 76)⟩,⟨(R u84 Z1435 84),Z5367,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u43 Z2412 43),(R Z5843 u117 117),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3823,(R Z7058 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4891 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1649,(R Z5467 u91 91),Z1649,Z1649⟩,⟨(R Z2661 u116 116),Z6757,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4071,(R Z7200 u116 116),Z4071,Z4071⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4424 u100 100),(R Z7444 u28 28),(R u65 Z71 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5037,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1931,Z5627,Z1931,Z1931⟩,⟨(R u121 Z3046 121),Z6853,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4740 u12 12) u76 76),Z7605,(R u71 Z332 71)⟩,⟨Z1202,Z5290,Z1202,Z1202⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5707 u100 100),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3446,(R Z6949 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z629,(R (R (R Z4826 u12 12) u76 76) u100 100),(R Z7755 u28 28),Z629⟩,⟨Z1485,Z5396,Z1485,Z1485⟩,⟨Z2461,Z5860,Z2461,Z2461⟩,⟨(R (R Z3982 u12 12) u76 76),(R Z7097 u28 28),(R (R Z3982 u12 12) u76 76),(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨(R Z784 u12 12),Z4926,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1712,(R Z5498 u91 91),Z1712,Z1712⟩,⟨(R Z2691 u20 20),Z6775,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4119,(R Z7256 u28 28),Z4119,Z4119⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R Z4494 u100 100),Z7470,(R (R Z166 u12 12) u20 20)⟩,⟨(R Z1072 u117 117),Z5198,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1997 7),(R Z5647 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z6879 u116 116),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4774 u12 12) u76 76),(R Z7641 u116 116),(R u71 Z368 71)⟩,⟨Z1232,(R (R Z5315 u91 91) u100 100),Z1232,Z1232⟩,⟨(R u43 Z2247 43),Z5766,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3519,Z6983,Z3519,Z3519⟩⟩,⟨⟨Z657,(R (R (R Z4844 u12 12) u76 76) u100 100),Z7783,Z657⟩,⟨Z1556,Z5415,Z1556,Z1556⟩,⟨(R u121 Z2541 121),Z6718,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R (R Z4008 u12 12) u76 76),(R Z7130 u28 28),(R (R Z4008 u12 12) u76 76),(R (R Z4008 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z840 65),Z4949,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1756,(R Z5525 u100 100),Z1756,Z1756⟩,⟨Z2850,(R Z6796 u28 28),Z2850,Z2850⟩,⟨Z4263,(R Z7288 u116 116),Z4263,Z4263⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4284,Z7298,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z4954 u91 91) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u100 100),(R Z5530 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2860,Z6803,Z2860,Z2860⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4562,(R Z7484 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1077,Z5207,Z1077,Z1077⟩,⟨(R u71 Z2016 71),(R Z5653 u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3257,Z6885,Z3257,Z3257⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4780 u12 12) u76 76) u117 117),Z7653,(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5322 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,(R Z5775 u117 117),Z2256,Z2256⟩,⟨Z3546,(R Z6992 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R Z4849 u12 12) u76 76),Z7795,(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1574,(R Z5424 u91 91),Z1574,Z1574⟩,⟨Z2560,Z6723,Z2560,Z2560⟩,⟨(R (R Z4020 u12 12) u76 76),Z7142,(R (R Z4020 u12 12) u76 76),(R (R Z4020 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4328 u91 91),(R Z7351 u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z903 84),Z4990,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,Z5578,Z1822,Z1822⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6821,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z272,Z4654,(R Z7537 u116 116),Z272⟩,⟨(R u94 Z1119 94),(R Z5243 u117 117),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u104 Z2080 104),(R Z5680 u100 100),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3353,Z6902,Z3353,Z3353⟩⟩,⟨⟨Z458,(R (R Z4797 u12 12) u76 76),Z7702,Z458⟩,⟨Z1322,(R Z5352 u100 100),Z1322,Z1322⟩,⟨Z2332,(R Z5824 u117 117),Z2332,Z2332⟩,⟨Z3663,(R Z7025 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4880 u12 12) u76 76),(R Z7828 u116 116),(R u7 Z714 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5449 u91 91) u100 100),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2620,Z6745,Z2620,Z2620⟩,⟨(R (R Z4043 u12 12) u76 76),Z7173,(R (R Z4043 u12 12) u76 76),(R (R Z4043 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4399,(R Z7409 u116 116),(R u1 Z43 1)⟩,⟨(R u84 Z998 84),Z5014,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1893,Z5598,Z1893,Z1893⟩,⟨(R u57 Z3019 57),(R Z6840 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4712 u117 117),(R Z7590 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1165 71),Z5266,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,(R Z5696 u100 100),Z2145,Z2145⟩,⟨Z3413,(R Z6930 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R (R Z4814 u12 12) u76 76) u100 100),(R (R Z7739 u28 28) u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨Z1464,Z5374,Z1464,Z1464⟩,⟨Z2431,(R Z5848 u117 117),Z2431,Z2431⟩,⟨Z3868,Z7064,Z3868,Z3868⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4896 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1672 1),(R Z5472 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,Z6763,Z2668,Z2668⟩,⟨Z4082,Z7220,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4450,Z7453,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1024,Z5045,Z1024,Z1024⟩,⟨(R u104 Z1951 104),(R Z5634 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6859,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4746 u12 12) u76 76),Z7615,(R u7 Z337 7)⟩,⟨Z1212,Z5297,Z1212,Z1212⟩,⟨(R u43 Z2196 43),Z5715,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3471,Z6959,Z3471,Z3471⟩⟩,⟨⟨Z638,(R (R Z4832 u12 12) u76 76),(R (R Z7766 u28 28) u116 116),Z638⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5402,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R u104 Z2485 104),Z5866,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨(R (R (R Z3990 u12 12) u76 76) u91 91),(R Z7108 u28 28),(R (R (R Z3990 u12 12) u76 76) u91 91),(R (R (R Z3990 u12 12) u76 76) u91 91)⟩⟩,⟨⟨Z804,Z4935,Z804,Z804⟩,⟨Z1724,(R Z5507 u91 91),Z1724,Z1724⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6783 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨(R Z4208 u100 100),Z7265,(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4296,Z7303,(R u1 Z13 1)⟩,⟨Z859,(R Z4960 u91 91),Z859,Z859⟩,⟨(R u43 Z1767 43),Z5548,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R Z2873 u117 117),(R Z6808 u28 28),(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4584,(R Z7502 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5212 u91 91),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2022 71),(R Z5658 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6889,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4784 u12 12) u76 76) u91 91),Z7659,(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),Z5332,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R Z5779 u117 117),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3606,Z7002,Z3606,Z3606⟩⟩,⟨⟨Z683,(R (R Z4860 u12 12) u76 76),Z7800,Z683⟩,⟨Z1589,(R Z5429 u91 91),Z1589,Z1589⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6728,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4026 u12 12) u76 76),Z7146,(R (R Z4026 u12 12) u76 76),(R (R Z4026 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4350 u91 91),Z7363,(R u65 Z31 65)⟩,⟨Z909,(R Z4995 u100 100),Z909,Z909⟩,⟨Z1832,Z5585,Z1832,Z1832⟩,⟨(R u57 Z2945 57),Z6826,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z295,Z4674,Z7549,Z295⟩,⟨(R u7 Z1135 7),(R Z5248 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z5684 u100 100),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3372,(R Z6907 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z473,(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100),Z7714,Z473⟩,⟨(R u94 Z1331 94),(R Z5357 u100 100),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5831,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3670,Z7044,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4884 u12 12) u76 76),(R Z7832 u116 116),(R u7 Z722 7)⟩,⟨(R u94 Z1635 94),(R (R Z5453 u91 91) u100 100),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R Z2634 u179 179),Z6750,(R Z2634 u179 179),(R Z2634 u179 179)⟩,⟨(R (R Z4048 u12 12) u76 76),Z7181,(R (R Z4048 u12 12) u76 76),(R (R Z4048 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4411,(R Z7421 u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z1004 84),Z5019,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1902,Z5610,Z1902,Z1902⟩,⟨(R u57 Z3029 57),(R Z6845 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4732,(R (R Z7595 u28 28) u116 116),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z5272,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z5700 u100 100),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3424,Z6937,Z3424,Z3424⟩⟩,⟨⟨Z599,(R (R Z4819 u12 12) u76 76),(R (R Z7746 u28 28) u116 116),Z599⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5378 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2443,(R Z5853 u117 117),Z2443,Z2443⟩,⟨Z3947,Z7073,Z3947,Z3947⟩⟩,⟨⟨Z773,(R (R (R Z4900 u12 12) u76 76) u117 117),Z773,Z773⟩,⟨(R u65 Z1695 65),(R Z5491 u91 91),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2674,Z6767,Z2674,Z2674⟩,⟨Z4096,Z7244,Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4464,(R Z7459 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1038,Z5050,Z1038,Z1038⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5639 u117 117),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z3107,Z6865,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4750 u12 12) u76 76),Z7622,(R u71 Z361 71)⟩,⟨(R u84 Z1220 84),Z5301,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u43 Z2207 43),(R Z5739 u117 117),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3498,Z6967,Z3498,Z3498⟩⟩,⟨⟨Z647,(R (R Z4836 u12 12) u76 76),Z7772,Z647⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5406,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z5871 u117 117),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨(R (R Z3995 u12 12) u76 76),Z7121,(R (R Z3995 u12 12) u76 76),(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨Z808,(R Z4940 u100 100),Z808,Z808⟩,⟨Z1734,Z5514,Z1734,Z1734⟩,⟨Z2826,Z6787,Z2826,Z2826⟩,⟨(R Z4240 u117 117),Z7272,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4306,(R Z7322 u28 28),(R u1 Z18 1)⟩,⟨(R Z885 u20 20),(R Z4965 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1788,Z5564,Z1788,Z1788⟩,⟨(R Z2877 u117 117),Z6812,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z263,(R Z4635 u117 117),(R Z7510 u116 116),Z263⟩,⟨Z1103,(R Z5217 u91 91),Z1103,Z1103⟩,⟨(R u104 Z2064 104),(R Z5664 u100 100),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z3319,Z6893,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4788 u12 12) u76 76),Z7670,(R u65 Z428 65)⟩,⟨(R Z1282 u91 91),Z5344,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5784 u117 117),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3635,(R Z7007 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u94 Z690 94),(R (R (R Z4864 u12 12) u76 76) u117 117),(R Z7813 u116 116),(R u94 Z690 94)⟩,⟨(R Z1601 u91 91),(R Z5437 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6732,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨(R (R Z4031 u12 12) u76 76),Z7154,(R (R Z4031 u12 12) u76 76),(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨Z35,(R Z4364 u91 91),Z7373,Z35⟩,⟨Z935,(R Z5000 u100 100),Z935,Z935⟩,⟨(R (R Z1840 u40 40) u164 164),(R Z5590 u100 100),(R (R Z1840 u40 40) u164 164),(R (R Z1840 u40 40) u164 164)⟩,⟨(R u121 Z2955 121),Z6830,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4688,(R Z7568 u28 28),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),(R Z5253 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),(R Z5688 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3378,Z6919,Z3378,Z3378⟩⟩,⟨⟨Z486,(R (R (R Z4806 u12 12) u76 76) u91 91),(R Z7721 u116 116),Z486⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5361 u100 100),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u43 Z2402 43),(R Z5839 u117 117),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3795,(R Z7051 u116 116),Z3795,Z3795⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4888 u12 12) u76 76),(R Z7849 u116 116),(R u71 Z736 71)⟩,⟨(R u94 Z1643 94),(R (R Z5460 u91 91) u117 117),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2657,(R Z6754 u28 28),Z2657,Z2657⟩,⟨(R Z4064 u91 91),(R Z7192 u28 28),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4419,Z7437,(R u65 Z68 65)⟩,⟨(R u84 Z1013 84),(R Z5032 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1922 u117 117),Z5614,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3033 57),Z6849,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4737 u12 12) u76 76),Z7602,(R u71 Z329 71)⟩,⟨Z1184,Z5276,Z1184,Z1184⟩,⟨Z2171,(R (R Z5704 u100 100) u117 117),Z2171,Z2171⟩,⟨Z3441,Z6942,Z3441,Z3441⟩⟩,⟨⟨Z623,(R (R Z4823 u12 12) u76 76),(R Z7751 u28 28),Z623⟩,⟨(R u94 Z1479 94),Z5392,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R Z2452 u107 107),(R Z5857 u117 117),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨(R (R Z3974 u12 12) u76 76),Z7078,(R (R Z3974 u12 12) u76 76),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨(R Z780 u12 12),Z4921,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),(R (R Z5495 u91 91) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2683,Z6771,Z2683,Z2683⟩,⟨(R Z4108 u117 117),(R Z7253 u28 28),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4476 u100 100),Z7465,(R Z163 u12 12)⟩,⟨Z1049,(R Z5193 u91 91),Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z5644,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6871,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4771 u12 12) u76 76),(R Z7633 u28 28),(R u71 Z365 71)⟩,⟨(R u84 Z1226 84),(R Z5309 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2243 43),(R Z5748 u117 117),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3505,Z6976,Z3505,Z3505⟩⟩,⟨⟨Z652,(R (R (R Z4841 u12 12) u76 76) u100 100),Z7779,Z652⟩,⟨(R u94 Z1547 94),Z5410,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u57 Z2515 57),Z6715,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R (R (R Z4002 u12 12) u76 76) u100 100),Z7127,(R (R (R Z4002 u12 12) u76 76) u100 100),(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩,⟨⟨(R u1 Z814 1),Z4946,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1744,(R Z5521 u100 100),Z1744,Z1744⟩,⟨Z2836,Z6793,Z2836,Z2836⟩,⟨(R Z4256 u91 91),Z7277,(R Z4256 u91 91),(R Z4256 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4316 u91 91),Z7336,(R u65 Z22 65)⟩,⟨(R u84 Z894 84),(R Z4979 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5572,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6817,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z268,Z4644,Z7516,Z268⟩,⟨(R u94 Z1110 94),Z5233,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u104 Z2076 104),(R (R Z5668 u100 100) u117 117),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3325,Z6898,Z3325,Z3325⟩⟩,⟨⟨Z440,(R (R Z4793 u12 12) u76 76),(R Z7683 u116 116),Z440⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5348 u117 117),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z5788,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3645,Z7018,Z3645,Z3645⟩⟩,⟨⟨Z705,(R (R Z4876 u12 12) u76 76),Z7820,Z705⟩,⟨(R Z1605 u91 91),(R (R Z5444 u91 91) u100 100),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6739,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨(R (R Z4039 u12 12) u76 76),(R Z7161 u116 116),(R (R Z4039 u12 12) u76 76),(R (R Z4039 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4375 u100 100),(R Z7381 u116 116),(R u1 Z39 1)⟩,⟨Z943,(R Z5008 u117 117),Z943,Z943⟩,⟨Z1876,(R (R Z5594 u100 100) u117 117),Z1876,Z1876⟩,⟨(R u121 Z2962 121),Z6836,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4700,Z7584,(R u7 Z316 7)⟩,⟨(R u7 Z1149 7),(R Z5257 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2128 121),(R Z5692 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3386,Z6924,Z3386,Z3386⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4810 u12 12) u76 76) u91 91),(R Z7734 u28 28),(R Z490 u76 76)⟩,⟨(R u84 Z1438 84),Z5368,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u43 Z2413 43),Z5844,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3824,Z7059,Z3824,Z3824⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4892 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1657 u128 128),(R Z5468 u91 91),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2662 u116 116),Z6758,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4072,Z7203,Z4072,Z4072⟩⟩⟩,⟨⟨⟨Z87,Z4428,(R Z7446 u28 28),Z87⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5038 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R Z5628 u117 117),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3055 121),(R Z6854 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4741 u12 12) u76 76),Z7608,(R u71 Z333 71)⟩,⟨(R Z1203 u20 20),Z5292,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2186 u122 122),Z5711,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3447,Z6950,Z3447,Z3447⟩⟩,⟨⟨Z631,(R (R Z4827 u12 12) u76 76),(R (R Z7757 u28 28) u116 116),Z631⟩,⟨Z1487,Z5397,Z1487,Z1487⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z5861,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R Z3983 u12 12) u76 76),Z7100,(R (R Z3983 u12 12) u76 76),(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨Z788,Z4927,Z788,Z788⟩,⟨Z1713,(R Z5501 u91 91),Z1713,Z1713⟩,⟨(R Z2692 u20 20),Z6776,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z4192,Z7258,Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z4506 u100 100),Z7471,(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1073 u117 117),Z5202,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z5648 u117 117),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),Z6880,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4776 u12 12) u76 76),(R Z7643 u28 28),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1235,(R Z5317 u91 91),Z1235,Z1235⟩,⟨(R u43 Z2248 43),Z5768,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3521,Z6985,Z3521,Z3521⟩⟩,⟨⟨Z663,(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117),(R Z7785 u116 116),Z663⟩,⟨Z1557,Z5417,Z1557,Z1557⟩,⟨(R u121 Z2542 121),Z6719,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R (R Z4010 u12 12) u76 76),(R Z7133 u28 28),(R (R Z4010 u12 12) u76 76),(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z843 65),Z4950,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,(R Z5526 u100 100),Z1757,Z1757⟩,⟨Z2856,Z6797,Z2856,Z2856⟩,⟨Z4264,(R Z7290 u116 116),Z4264,Z4264⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4286,Z7299,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z4955 u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1762 u100 100),(R Z5531 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2868,Z6805,Z2868,Z2868⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4567,(R Z7486 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1079,(R Z5208 u91 91),Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z5655 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6886,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4781 u12 12) u76 76),Z7654,(R u1 Z398 1)⟩,⟨(R u57 Z1250 57),(R (R Z5323 u91 91) u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2259,Z5776,Z2259,Z2259⟩,⟨Z3547,(R Z6994 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z679,(R (R Z4851 u12 12) u76 76),(R Z7796 u116 116),Z679⟩,⟨Z1577,(R Z5425 u91 91),Z1577,Z1577⟩,⟨Z2563,Z6724,Z2563,Z2563⟩,⟨(R (R Z4022 u12 12) u76 76),(R Z7143 u116 116),(R (R Z4022 u12 12) u76 76),(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4332 u91 91),(R Z7355 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),(R Z4991 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1826,Z5580,Z1826,Z1826⟩,⟨(R u57 Z2939 57),Z6822,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z291,Z4666,Z7539,Z291⟩,⟨(R Z1125 u118 118),Z5245,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5681 u100 100),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3355,Z6903,Z3355,Z3355⟩⟩,⟨⟨Z459,(R (R Z4798 u12 12) u76 76),(R Z7703 u116 116),Z459⟩,⟨(R u94 Z1325 94),(R Z5353 u100 100),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2334,Z5826,Z2334,Z2334⟩,⟨Z3665,(R Z7032 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4881 u12 12) u76 76),Z7829,(R u7 Z716 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z5450 u91 91) u100 100) u117 117),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2623,(R Z6746 u116 116),Z2623,Z2623⟩,⟨(R (R Z4044 u12 12) u76 76),Z7176,(R (R Z4044 u12 12) u76 76),(R (R Z4044 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4404,Z7411,(R u1 Z44 1)⟩,⟨(R u84 Z999 84),Z5015,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1894,(R Z5604 u117 117),Z1894,Z1894⟩,⟨(R u57 Z3020 57),(R Z6841 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4716 u117 117),(R Z7591 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1167 71),Z5267,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2151,(R Z5697 u100 100),Z2151,Z2151⟩,⟨Z3415,Z6933,Z3415,Z3415⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4815 u12 12) u76 76),(R Z7740 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5375,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2435,(R Z5849 u117 117),Z2435,Z2435⟩,⟨(R (R Z3895 u12 12) u76 76),(R Z7066 u116 116),(R (R Z3895 u12 12) u76 76),(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨Z754,(R (R Z4897 u12 12) u76 76),Z754,Z754⟩,⟨(R u65 Z1689 65),(R (R Z5484 u91 91) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,Z6764,Z2669,Z2669⟩,⟨Z4084,Z7227,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4452,Z7454,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1025,Z5046,Z1025,Z1025⟩,⟨(R u104 Z1954 104),Z5636,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6860,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z4747 u12 12) u76 76) u117 117),(R Z7616 u116 116),(R u7 Z339 7)⟩,⟨(R u84 Z1215 84),Z5298,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u43 Z2198 43),Z5716,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3472,(R Z6961 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z641,(R (R Z4833 u12 12) u76 76),(R Z7767 u28 28),Z641⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5403,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2487,Z5867,Z2487,Z2487⟩,⟨(R (R (R Z3991 u12 12) u76 76) u91 91),Z7111,(R (R (R Z3991 u12 12) u76 76) u91 91),(R (R (R Z3991 u12 12) u76 76) u91 91)⟩⟩,⟨⟨(R Z805 u76 76),Z4936,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1726,(R Z5508 u91 91),Z1726,Z1726⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6784,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4224,Z7268,Z4224,Z4224⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4298 u117 117),(R Z7305 u116 116),(R u1 Z14 1)⟩,⟨Z864,(R Z4961 u91 91),Z864,Z864⟩,⟨(R u43 Z1770 43),Z5549,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R Z2874 u117 117),Z6809,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4624,Z7503,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5214 u91 91),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2023 71),(R (R Z5659 u100 100) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3263 u125 125),Z6890,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4785 u12 12) u76 76),Z7660,(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),Z5338,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2291 u76 76) u107 107),Z5780,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3611,Z7003,Z3611,Z3611⟩⟩,⟨⟨(R u94 Z684 94),(R (R Z4861 u12 12) u76 76),(R Z7801 u116 116),(R u94 Z684 94)⟩,⟨Z1594,(R (R Z5431 u91 91) u100 100),Z1594,Z1594⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6729 u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4027 u12 12) u76 76),Z7149,(R (R Z4027 u12 12) u76 76),(R (R Z4027 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4352 u91 91),Z7366,(R u65 Z32 65)⟩,⟨Z915,(R Z4996 u100 100),Z915,Z915⟩,⟨Z1833,Z5586,Z1833,Z1833⟩,⟨(R u57 Z2946 57),(R Z6827 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z296,Z4676,(R Z7550 u116 116),Z296⟩,⟨(R u7 Z1137 7),(R Z5250 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2089 57),(R Z5685 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,Z6910,Z3373,Z3373⟩⟩,⟨⟨Z476,(R (R (R Z4802 u12 12) u76 76) u91 91),Z7715,Z476⟩,⟨(R Z1338 u122 122),(R Z5358 u100 100),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5833 u117 117),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3750,Z7046,Z3750,Z3750⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4885 u12 12) u76 76) u117 117),(R Z7838 u116 116),(R u7 Z723 7)⟩,⟨Z1637,(R Z5454 u91 91),Z1637,Z1637⟩,⟨Z2652,Z6751,Z2652,Z2652⟩,⟨Z4056,Z7184,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4412,Z7427,(R u65 Z65 65)⟩,⟨(R u84 Z1007 84),Z5020,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1919,Z5611,Z1919,Z1919⟩,⟨(R u57 (R u43 Z3030 43) 57),(R (R Z6846 u28 28) u116 116),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4734 u12 12) u76 76),(R Z7596 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1174 71),(R Z5273 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z5701 u100 100),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3425,Z6938,Z3425,Z3425⟩⟩,⟨⟨Z609,(R (R Z4820 u12 12) u76 76),(R Z7747 u28 28),Z609⟩,⟨(R u94 Z1474 94),Z5380,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R Z2448 u107 107),Z5854,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3955,Z7074,Z3955,Z3955⟩⟩,⟨⟨Z774,(R (R Z4901 u12 12) u76 76),Z774,Z774⟩,⟨(R u65 Z1698 65),(R Z5492 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2677,Z6768,Z2677,Z2677⟩,⟨Z4100,(R Z7248 u28 28),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4468,Z7461,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1041,(R Z5052 u117 117),Z1041,Z1041⟩,⟨Z1977,Z5640,Z1977,Z1977⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6866,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4768 u12 12) u76 76),Z7627,(R u71 Z362 71)⟩,⟨(R u84 Z1221 84),Z5302,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u43 Z2209 43),Z5740,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3500,(R Z6972 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z649,(R (R Z4837 u12 12) u76 76),Z7773,Z649⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5407,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2507,Z5872,Z2507,Z2507⟩,⟨(R (R Z3996 u12 12) u76 76),Z7122,(R (R Z3996 u12 12) u76 76),(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨(R Z809 u76 76),Z4941,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1735,Z5515,Z1735,Z1735⟩,⟨Z2827,Z6789,Z2827,Z2827⟩,⟨Z4244,Z7274,Z4244,Z4244⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4307,Z7323,(R u65 Z19 65)⟩,⟨(R Z887 u20 20),Z4966,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5568 u117 117),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2878,Z6814,Z2878,Z2878⟩⟩,⟨⟨Z264,(R Z4636 u117 117),(R Z7512 u28 28),Z264⟩,⟨(R u94 Z1104 94),(R (R Z5218 u91 91) u117 117),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u104 Z2070 104),(R Z5665 u100 100),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3321,Z6894,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4789 u12 12) u76 76),(R Z7671 u116 116),(R u65 Z430 65)⟩,⟨Z1288,Z5345,Z1288,Z1288⟩,⟨Z2295,(R Z5785 u117 117),Z2295,Z2295⟩,⟨Z3641,Z7009,Z3641,Z3641⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z4865 u12 12) u76 76),Z7814,(R u94 Z692 94)⟩,⟨(R Z1602 u91 91),(R Z5438 u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6733,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨(R (R Z4032 u12 12) u76 76),Z7155,(R (R Z4032 u12 12) u76 76),(R (R Z4032 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4368 u91 91),(R Z7375 u116 116),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),(R Z5001 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,(R Z5591 u100 100),Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z6832,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4694 u117 117),Z7571,(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R (R Z5254 u100 100) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R (R Z5689 u100 100) u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3382,Z6920,Z3382,Z3382⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4807 u12 12) u76 76) u91 91),(R Z7728 u116 116),(R Z487 u76 76)⟩,⟨(R u84 Z1431 84),(R Z5362 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2404,Z5841,Z2404,Z2404⟩,⟨Z3799,Z7055,Z3799,Z3799⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4889 u12 12) u76 76),(R Z7851 u116 116),(R u71 Z739 71)⟩,⟨(R u94 Z1644 94),(R Z5462 u91 91),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2658,Z6755,Z2658,Z2658⟩,⟨Z4067,Z7193,Z4067,Z4067⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4420,Z7440,(R u65 Z69 65)⟩,⟨(R u84 Z1017 84),Z5034,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1923 u117 117),Z5615,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 (R u43 Z3034 43) 57),Z6850,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4738 u12 12) u76 76),(R Z7603 u116 116),(R u71 Z330 71)⟩,⟨Z1197,Z5287,Z1197,Z1197⟩,⟨Z2177,(R Z5705 u100 100),Z2177,Z2177⟩,⟨Z3443,Z6943,Z3443,Z3443⟩⟩,⟨⟨Z625,(R (R Z4824 u12 12) u76 76),(R (R Z7752 u28 28) u116 116),Z625⟩,⟨(R u94 Z1481 94),(R Z5393 u117 117),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R Z2453 u107 107),(R Z5858 u117 117),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨(R (R Z3975 u12 12) u76 76),(R Z7080 u116 116),(R (R Z3975 u12 12) u76 76),(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨Z782,Z4924,Z782,Z782⟩,⟨(R u65 Z1704 65),(R Z5496 u91 91),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2688 u20 20),Z6772,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z4112,(R Z7254 u28 28),Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4488 u100 100),(R Z7466 u116 116),(R Z164 u20 20)⟩,⟨Z1060,Z5195,Z1060,Z1060⟩,⟨(R u7 Z1995 7),Z5645,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3211,(R Z6872 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4772 u12 12) u76 76) u100 100),Z7634,(R u71 Z366 71)⟩,⟨(R u84 Z1227 84),Z5310,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u43 Z2244 43),Z5752,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3506,(R Z6980 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z653,(R (R (R Z4842 u12 12) u76 76) u100 100),(R Z7780 u116 116),Z653⟩,⟨Z1553,(R Z5413 u117 117),Z1553,Z1553⟩,⟨(R u57 Z2518 57),Z6716,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R (R (R Z4004 u12 12) u76 76) u100 100),(R Z7128 u28 28),(R (R (R Z4004 u12 12) u76 76) u100 100),(R (R (R Z4004 u12 12) u76 76) u100 100)⟩⟩,⟨⟨(R u1 Z817 1),Z4947,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,(R Z5522 u100 100),Z1746,Z1746⟩,⟨Z2838,Z6794,Z2838,Z2838⟩,⟨Z4259,(R Z7281 u116 116),Z4259,Z4259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4320 u91 91),(R Z7343 u28 28),(R u65 Z23 65)⟩,⟨Z897,Z4981,Z897,Z897⟩,⟨(R Z1817 u107 107),Z5574,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6818,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z269,Z4647,(R Z7520 u116 116),Z269⟩,⟨(R u94 Z1113 94),Z5234,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u104 (R Z2077 u100 100) 104),(R Z5669 u100 100),(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨Z3326,(R Z6899 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z446,(R (R Z4794 u12 12) u76 76),(R Z7693 u28 28),Z446⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5349,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z5818,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3649,Z7019,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4877 u12 12) u76 76),(R Z7821 u116 116),(R u7 Z707 7)⟩,⟨Z1606,(R (R Z5446 u91 91) u100 100),Z1606,Z1606⟩,⟨Z2613,Z6741,Z2613,Z2613⟩,⟨(R (R Z4040 u12 12) u76 76),(R Z7168 u116 116),(R (R Z4040 u12 12) u76 76),(R (R Z4040 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4376 u100 100),(R Z7393 u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z947 84),Z5010,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1879,(R Z5595 u100 100),Z1879,Z1879⟩,⟨(R u121 Z2963 121),(R Z6837 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4702,Z7587,(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z5262,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2131 u107 107),(R Z5693 u100 100),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3388,Z6925,Z3388,Z3388⟩⟩,⟨⟨Z491,(R (R (R Z4811 u12 12) u76 76) u91 91),(R Z7735 u28 28),Z491⟩,⟨(R (R Z1443 u76 76) u91 91),(R Z5369 u117 117),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2425,Z5845,Z2425,Z2425⟩,⟨Z3825,Z7060,Z3825,Z3825⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4893 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1659,(R (R Z5469 u91 91) u117 117),Z1659,Z1659⟩,⟨(R Z2663 u116 116),Z6760,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨(R Z4074 u100 100),Z7204,(R Z4074 u100 100),(R Z4074 u100 100)⟩⟩⟩,⟨⟨⟨Z88,Z4439,(R Z7449 u28 28),Z88⟩,⟨(R (R u84 Z1021 84) u116 116),Z5041,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z5630,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6855,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z334,(R (R Z4743 u12 12) u76 76),(R Z7610 u116 116),Z334⟩,⟨(R Z1205 u20 20),Z5293,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5712,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3449,Z6952,Z3449,Z3449⟩⟩,⟨⟨Z632,(R (R Z4828 u12 12) u76 76),(R Z7763 u28 28),Z632⟩,⟨(R Z1499 u125 125),Z5398,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z5862,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R (R Z3984 u12 12) u76 76),Z7103,(R (R Z3984 u12 12) u76 76),(R (R Z3984 u12 12) u76 76)⟩⟩,⟨⟨Z794,Z4931,Z794,Z794⟩,⟨Z1714,(R Z5502 u91 91),Z1714,Z1714⟩,⟨Z2735,(R Z6777 u116 116),Z2735,Z2735⟩,⟨(R Z4196 u91 91),Z7261,(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩,⟨⟨⟨Z194,(R Z4508 u100 100),(R Z7472 u116 116),Z194⟩,⟨(R Z1074 u117 117),Z5203,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5649 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z6881 u116 116),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4777 u12 12) u76 76),(R Z7646 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1239 57),(R Z5319 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u43 Z2250 43),Z5772,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3522,Z6986,Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z4846 u12 12) u76 76) u100 100),Z7791,(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1558,(R (R Z5419 u91 91) u100 100),Z1558,Z1558⟩,⟨(R u121 Z2547 121),Z6720,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R (R Z4011 u12 12) u76 76),(R (R Z7135 u28 28) u116 116),(R (R Z4011 u12 12) u76 76),(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z845 65),Z4951,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,(R Z5527 u100 100),Z1758,Z1758⟩,⟨Z2857,Z6799,Z2857,Z2857⟩,⟨(R Z4266 u100 100),Z7294,(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4288,Z7300,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R Z4956 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1764 u100 100),Z5540,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2869,Z6806,Z2869,Z2869⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4576 u117 117),(R Z7491 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R Z5209 u91 91),Z1082,Z1082⟩,⟨(R u71 Z2019 71),(R Z5656 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6887,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4782 u12 12) u76 76),Z7657,(R u65 Z415 65)⟩,⟨(R u57 Z1253 57),(R Z5326 u91 91),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2280,Z5777,Z2280,Z2280⟩,⟨Z3548,(R Z6997 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z680,(R (R Z4854 u12 12) u76 76),Z7797,Z680⟩,⟨Z1583,(R Z5426 u91 91),Z1583,Z1583⟩,⟨Z2576,Z6725,Z2576,Z2576⟩,⟨(R (R Z4023 u12 12) u76 76),Z7144,(R (R Z4023 u12 12) u76 76),(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4340 u91 91),(R Z7358 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z905 84),(R Z4992 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1827,(R Z5582 u117 117),Z1827,Z1827⟩,⟨(R u57 Z2940 57),Z6823,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z292,Z4668,Z7543,Z292⟩,⟨Z1129,Z5246,Z1129,Z1129⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z5682 u100 100),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨Z3357,Z6905,Z3357,Z3357⟩⟩,⟨⟨Z460,(R (R (R Z4799 u12 12) u76 76) u91 91),Z7705,Z460⟩,⟨(R u94 Z1326 94),(R Z5355 u100 100),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2336,Z5827,Z2336,Z2336⟩,⟨Z3666,(R Z7034 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4882 u12 12) u76 76),(R Z7830 u116 116),(R u7 Z719 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5451 u91 91) u100 100),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2626,Z6748,Z2626,Z2626⟩,⟨(R (R Z4046 u12 12) u76 76),(R Z7178 u28 28),(R (R Z4046 u12 12) u76 76),(R (R Z4046 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4407 u117 117),(R Z7413 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z1001 84),Z5016,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1897,Z5606,Z1897,Z1897⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z6842 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4720 u117 117),(R Z7593 u28 28),(R u71 Z322 71)⟩,⟨(R u71 Z1169 71),Z5270,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z5698 u100 100) u117 117),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3420,Z6934,Z3420,Z3420⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z4816 u12 12) u76 76),(R Z7741 u28 28),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5376,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2437,Z5851,Z2437,Z2437⟩,⟨Z3907,Z7070,Z3907,Z3907⟩⟩,⟨⟨Z758,(R (R (R Z4898 u12 12) u76 76) u117 117),Z758,Z758⟩,⟨(R u65 Z1692 65),(R Z5486 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,Z6765,Z2671,Z2671⟩,⟨Z4091,Z7231,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4455 u117 117),Z7457,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1028,(R Z5047 u117 117),Z1028,Z1028⟩,⟨Z1957,Z5637,Z1957,Z1957⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6861 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4748 u12 12) u76 76),Z7617,(R u7 Z340 7)⟩,⟨Z1217,(R Z5299 u117 117),Z1217,Z1217⟩,⟨(R u43 Z2202 43),(R Z5734 u117 117),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3489,Z6964,Z3489,Z3489⟩⟩,⟨⟨Z644,(R (R (R Z4834 u12 12) u76 76) u117 117),(R (R Z7768 u28 28) u116 116),Z644⟩,⟨(R u126 (R u94 Z1539 94) 126),(R Z5404 u117 117),(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R u104 Z2489 104),Z5868,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨(R (R (R Z3992 u12 12) u76 76) u91 91),(R Z7116 u116 116),(R (R (R Z3992 u12 12) u76 76) u91 91),(R (R (R Z3992 u12 12) u76 76) u91 91)⟩⟩,⟨⟨(R Z806 u76 76),(R Z4937 u91 91),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1729,(R Z5509 u100 100),Z1729,Z1729⟩,⟨(R (R Z2745 u61 61) u181 181),Z6785,(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩,⟨Z4234,Z7269,Z4234,Z4234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4300 u117 117),(R Z7310 u28 28),(R u1 Z15 1)⟩,⟨Z869,(R (R Z4962 u91 91) u117 117),Z869,Z869⟩,⟨Z1771,Z5550,Z1771,Z1771⟩,⟨(R Z2875 u117 117),Z6810,(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨Z247,Z4627,Z7505,Z247⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5215 u91 91),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z2058 104),(R Z5660 u100 100),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3317,(R Z6891 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4786 u12 12) u76 76),Z7663,(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),(R Z5340 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5782,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3613,Z7005,Z3613,Z3613⟩⟩,⟨⟨(R u94 Z686 94),(R (R Z4862 u12 12) u76 76),Z7802,(R u94 Z686 94)⟩,⟨Z1595,(R Z5433 u91 91),Z1595,Z1595⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6730,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4028 u12 12) u76 76),(R Z7150 u116 116),(R (R Z4028 u12 12) u76 76),(R (R Z4028 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4356 u91 91) u117 117),Z7367,(R u65 Z33 65)⟩,⟨Z917,(R Z4997 u100 100),Z917,Z917⟩,⟨Z1834,(R Z5587 u100 100),Z1834,Z1834⟩,⟨(R u57 Z2947 57),Z6828,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z297,(R Z4678 u117 117),(R Z7562 u116 116),Z297⟩,⟨(R u7 Z1139 7),(R Z5251 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5686 u100 100),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3375,Z6913,Z3375,Z3375⟩⟩,⟨⟨Z484,(R (R (R Z4803 u12 12) u76 76) u91 91),(R Z7716 u116 116),Z484⟩,⟨Z1358,(R (R Z5359 u100 100) u117 117),Z1358,Z1358⟩,⟨(R (R Z2346 u110 110) u125 125),Z5837,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3752,Z7049,Z3752,Z3752⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4886 u12 12) u76 76),(R Z7840 u116 116),(R u7 Z725 7)⟩,⟨Z1638,(R Z5456 u91 91),Z1638,Z1638⟩,⟨Z2655,Z6752,Z2655,Z2655⟩,⟨Z4059,Z7185,Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4415,(R Z7432 u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z1008 84),Z5030,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1920 u117 117),Z5612,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3031 57),(R Z6847 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4735 u12 12) u76 76),Z7598,(R u71 Z327 71)⟩,⟨(R u71 Z1175 71),Z5274,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2164,(R (R Z5702 u100 100) u117 117),Z2164,Z2164⟩,⟨Z3427,Z6939,Z3427,Z3427⟩⟩,⟨⟨Z620,(R (R Z4821 u12 12) u76 76),(R Z7748 u28 28),Z620⟩,⟨(R u94 Z1475 94),Z5381,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2449 u107 107),Z5855,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3966,Z7075,Z3966,Z3966⟩⟩,⟨⟨Z778,(R (R Z4902 u12 12) u76 76),Z778,Z778⟩,⟨(R u65 Z1700 65),(R Z5493 u91 91),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2678,(R Z6769 u28 28),Z2678,Z2678⟩,⟨Z4104,(R Z7250 u28 28),Z4104,Z4104⟩⟩⟩,⟨⟨⟨Z141,(R Z4473 u100 100),Z7462,Z141⟩,⟨Z1044,(R Z5053 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1990 7),Z5641,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6867 u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4769 u12 12) u76 76) u91 91),(R Z7628 u116 116),(R u71 Z363 71)⟩,⟨Z1224,(R Z5303 u117 117),Z1224,Z1224⟩,⟨(R (R u43 Z2210 43) u171 171),Z5741,(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,⟨Z3501,Z6973,Z3501,Z3501⟩⟩,⟨⟨Z650,(R (R (R Z4838 u12 12) u76 76) u100 100),(R Z7774 u116 116),Z650⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5408 u117 117),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u57 Z2509 57),Z6713,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R (R Z3999 u12 12) u76 76),Z7124,(R (R Z3999 u12 12) u76 76),(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨(R Z810 u76 76),Z4942,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1736,Z5516,Z1736,Z1736⟩,⟨Z2829,Z6790,Z2829,Z2829⟩,⟨Z4246,Z7275,Z4246,Z4246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4308,Z7325,(R u65 Z20 65)⟩,⟨(R u84 Z891 84),(R Z4967 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1814 u100 100),Z5570,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2885,Z6815,Z2885,Z2885⟩⟩,⟨⟨Z265,Z4639,Z7513,Z265⟩,⟨Z1105,(R Z5221 u91 91),Z1105,Z1105⟩,⟨(R u104 Z2071 104),(R Z5666 u100 100),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3322,Z6895,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4791 u12 12) u76 76),Z7672,(R u65 Z431 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5346,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2310,Z5786,Z2310,Z2310⟩,⟨Z3642,Z7010,Z3642,Z3642⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z4866 u12 12) u76 76),(R Z7815 u116 116),(R u94 Z695 94)⟩,⟨Z1603,(R Z5441 u91 91),Z1603,Z1603⟩,⟨(R (R Z2610 u116 116) u122 122),Z6735,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨(R (R (R Z4036 u12 12) u76 76) u117 117),(R Z7156 u116 116),(R (R (R Z4036 u12 12) u76 76) u117 117),(R (R (R Z4036 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4371,Z7377,(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z5006,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1873,(R Z5592 u100 100),Z1873,Z1873⟩,⟨(R u121 Z2957 121),Z6833,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4696 u117 117),Z7577,(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),(R Z5255 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R Z5690 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3384,(R Z6922 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4808 u12 12) u76 76) u91 91),(R Z7732 u116 116),(R Z488 u76 76)⟩,⟨Z1433,Z5363,Z1433,Z1433⟩,⟨(R u43 Z2407 43),Z5842,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3800,Z7056,Z3800,Z3800⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u94 Z1646 94),(R Z5466 u91 91),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R Z2660 u116 116),Z6756,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4068,Z7195,Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4422 u100 100),(R Z7442 u116 116),(R u65 Z70 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5036,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1924,Z5616,Z1924,Z1924⟩,⟨(R u121 Z3045 121),Z6852,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4739 u12 12) u76 76) u100 100),Z7604,(R u71 Z331 71)⟩,⟨Z1198,(R Z5288 u117 117),Z1198,Z1198⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z5706 u100 100),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3445,(R Z6944 u116 116),Z3445,Z3445⟩⟩,⟨⟨Z626,(R (R Z4825 u12 12) u76 76),(R Z7753 u28 28),Z626⟩,⟨Z1484,Z5395,Z1484,Z1484⟩,⟨Z2454,(R Z5859 u117 117),Z2454,Z2454⟩,⟨(R (R Z3976 u12 12) u76 76),Z7088,(R (R Z3976 u12 12) u76 76),(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨(R Z783 u12 12),(R Z4925 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1706,(R Z5497 u91 91),Z1706,Z1706⟩,⟨(R Z2689 u20 20),Z6773,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4116,(R (R Z7255 u28 28) u116 116),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z4492 u100 100),Z7468,(R (R Z165 u12 12) u20 20)⟩,⟨Z1070,(R Z5196 u100 100),Z1070,Z1070⟩,⟨(R u7 Z1996 7),Z5646,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3231,Z6878,Z3231,Z3231⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4773 u12 12) u76 76),Z7636,(R u104 (R u71 Z367 71) 104)⟩,⟨Z1228,Z5312,Z1228,Z1228⟩,⟨(R u43 Z2245 43),(R Z5764 u117 117),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3517,(R Z6982 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z654,(R (R (R Z4843 u12 12) u76 76) u100 100),Z7781,Z654⟩,⟨Z1554,(R Z5414 u117 117),Z1554,Z1554⟩,⟨(R u121 Z2535 121),Z6717,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R (R Z4006 u12 12) u76 76),(R Z7129 u28 28),(R (R Z4006 u12 12) u76 76),(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨(R u1 Z823 1),(R Z4948 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1755,(R Z5524 u100 100),Z1755,Z1755⟩,⟨Z2848,Z6795,Z2848,Z2848⟩,⟨Z4260,Z7287,Z4260,Z4260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4321 u91 91) u100 100),Z7344,(R u65 Z25 65)⟩,⟨(R u84 Z901 84),Z4985,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1820,Z5575,Z1820,Z1820⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z6819 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z270,Z4648,(R Z7522 u28 28),Z270⟩,⟨Z1114,(R Z5235 u100 100),Z1114,Z1114⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z5670 u100 100),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3351,Z6900,Z3351,Z3351⟩⟩,⟨⟨Z447,(R (R (R Z4795 u12 12) u76 76) u117 117),Z7699,Z447⟩,⟨(R u94 Z1319 94),Z5350,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z5819 u117 117),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3651,(R Z7020 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4878 u12 12) u76 76),Z7822,(R u7 Z710 7)⟩,⟨Z1614,(R (R Z5447 u91 91) u100 100),Z1614,Z1614⟩,⟨Z2618,Z6742,Z2618,Z2618⟩,⟨(R (R Z4041 u12 12) u76 76),(R Z7170 u116 116),(R (R Z4041 u12 12) u76 76),(R (R Z4041 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4392,Z7398,(R u1 Z41 1)⟩,⟨(R Z969 u91 91),Z5011,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1885,(R Z5596 u100 100),Z1885,Z1885⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6838,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z318 71),Z4704,(R Z7588 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z5263,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2136,(R (R Z5694 u100 100) u117 117),Z2136,Z2136⟩,⟨Z3390,Z6926,Z3390,Z3390⟩⟩,⟨⟨(R Z492 u76 76),(R (R (R Z4812 u12 12) u76 76) u91 91),(R Z7737 u28 28),(R Z492 u76 76)⟩,⟨Z1447,Z5371,Z1447,Z1447⟩,⟨Z2429,Z5846,Z2429,Z2429⟩,⟨Z3854,Z7061,Z3854,Z3854⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1663 1),(R Z5470 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2664 u116 116),Z6761,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨(R Z4076 u100 100),(R Z7213 u116 116),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4440,(R Z7450 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5042,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5631,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z3071,Z6856,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4744 u12 12) u76 76),Z7612,(R u7 Z335 7)⟩,⟨(R Z1207 u20 20),(R Z5294 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z5713 u117 117),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3469,Z6953,Z3469,Z3469⟩⟩,⟨⟨Z635,(R (R Z4830 u12 12) u76 76),(R (R Z7764 u28 28) u116 116),Z635⟩,⟨(R u126 (R u94 Z1530 94) 126),(R Z5399 u117 117),(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),(R Z5863 u117 117),(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,⟨(R (R Z3986 u12 12) u76 76),(R Z7105 u116 116),(R (R Z3986 u12 12) u76 76),(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨Z799,Z4932,Z799,Z799⟩,⟨Z1718,(R (R Z5504 u91 91) u117 117),Z1718,Z1718⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6779,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4200,Z7262,Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4548,Z7475,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1075 u117 117),(R Z5204 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5651,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3254,(R Z6883 u116 116),Z3254,Z3254⟩⟩,⟨⟨Z387,(R (R Z4778 u12 12) u76 76),(R Z7648 u28 28),Z387⟩,⟨(R u57 Z1242 57),(R Z5320 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2253,Z5773,Z2253,Z2253⟩,⟨Z3524,Z6988,Z3524,Z3524⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z4847 u12 12) u76 76) u100 100),(R Z7792 u116 116),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1560,(R Z5421 u91 91),Z1560,Z1560⟩,⟨(R u121 Z2548 121),(R Z6721 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R (R Z4012 u12 12) u76 76),Z7138,(R (R Z4012 u12 12) u76 76),(R (R Z4012 u12 12) u76 76)⟩⟩,⟨⟨(R u65 Z847 65),(R Z4952 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1759 u100 100),(R (R Z5528 u100 100) u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2858,Z6800,Z2858,Z2858⟩,⟨(R Z4268 u100 100),Z7295,(R Z4268 u100 100),(R Z4268 u100 100)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36599 ok36599)
