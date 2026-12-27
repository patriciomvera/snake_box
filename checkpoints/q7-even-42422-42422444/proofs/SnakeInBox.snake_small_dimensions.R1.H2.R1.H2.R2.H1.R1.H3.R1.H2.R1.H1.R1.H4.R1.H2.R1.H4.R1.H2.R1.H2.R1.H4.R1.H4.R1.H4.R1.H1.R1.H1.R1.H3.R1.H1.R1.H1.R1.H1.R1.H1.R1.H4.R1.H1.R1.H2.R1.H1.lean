import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s34585 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 936849886958714892) (lf 57349)) (node (lf 1008894837821505680) (lf 1035951068658057312) (lf 7453277332776530870314) (lf 1008894837821505680)) (node (lf 57729259986953) (lf 125357211287616) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114685671) (lf 8486511200076538052698) (lf 17114685671) (lf 17114685671))) (node (node (lf 614411) (lf 1144008872681259052) (lf 101165002719252) (lf 614411)) (node (lf 26941055131685) (lf 7379562406379015110684) (lf 7674737355146901635140) (lf 26941055131685)) (node (lf 1712335) (lf 136355146301546) (lf 1712335) (lf 1712335)) (node (lf 2089087) (lf 630578717038575624) (lf 2089087) (lf 2089087))) (node (node (lf 14026940557) (lf 17046757502) (lf 891795196571336726) (lf 14026940557)) (node (lf 11363716796102272647188) (lf 123156845821996) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909840411) (lf 9150620994035402981440) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227941) (lf 855758700152127496) (lf 3227941) (lf 3227941))) (node (node (lf 120409073901723) (lf 112155958018059) (lf 882793494874718240) (lf 120409073901723)) (node (lf 4765294659) (lf 918833285802065972) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 9150566957436944203852) (lf 7181475939) (lf 7181475939)) (node (lf 3211601) (lf 999873891047030792) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138823) (lf 10469212171) (lf 7305586274501646270484) (lf 1138823)) (node (lf 15235080355) (lf 1053968763756265483) (lf 118759605272624) (lf 15235080355)) (node (lf 936859236700815496) (lf 13690896460) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 202317723664432) (lf 9150612004428334268512) (lf 202317723664432) (lf 202317723664432))) (node (node (lf 112711552835717) (lf 981883684142137396) (lf 972888580119150612) (lf 112711552835717)) (node (lf 4228259887) (lf 918820091662532636) (lf 936857581124190278) (lf 4228259887)) (node (lf 101553310987325458780586000) (lf 981886979388637242) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3318163) (lf 7010429355525432049672) (lf 3318163) (lf 3318163))) (node (node (lf 10403111059) (lf 1053944576715079738) (lf 909811792090529818) (lf 10403111059)) (node (lf 1414164371814629402) (lf 981879282807259180) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1794253) (lf 1008916274136907848) (lf 1794253) (lf 1794253)) (node (lf 3522861) (lf 6494019600652427411464) (lf 3522861) (lf 3522861))) (node (node (lf 1279038238836817932) (lf 119852807913483) (lf 891806189405683748) (lf 1279038238836817932)) (node (lf 46734412128323) (lf 1116991671688134708) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134604253569890156580) (lf 119852807929940) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3162463) (lf 666609717644263436) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1409392645) (lf 1008892087766876188) (lf 720657306655916052) (lf 1409392645)) (node (lf 15503515811) (lf 1144046256076603504) (lf 118760410644548) (lf 15503515811)) (node (lf 8634058124478226456714) (lf 16643981396) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2023635) (lf 9150639029324633423974) (lf 2023635) (lf 2023635))) (node (node (lf 647199) (lf 12885426187) (lf 7674566193072293806102) (lf 647199)) (node (lf 11215908654132681342992) (lf 8412724189696705167388) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 132506252353681) (lf 918839882737614912) (lf 132506252353681) (lf 132506252353681)) (node (lf 3293453) (lf 7305586267904576503816) (lf 3293453) (lf 3293453))) (node (node (lf 99516339626117) (lf 981890281211904064) (lf 882790196339834906) (lf 99516339626117)) (node (lf 96114251527134608856825886) (lf 12080283700) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 105785658228184424395685918) (lf 8855419050058031251528) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162431) (lf 909828288926007304) (lf 3162431) (lf 3162431))) (node (node (lf 6375612447) (lf 136348770959444) (lf 936857579513495588) (lf 6375612447)) (node (lf 1026932878649893058) (lf 8412724202890844700724) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1108012517094375590) (lf 1144037459110920276) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506533) (lf 720652908609404940) (lf 3506533) (lf 3506533)))) (node (node (node (lf 581639) (lf 864785690750451723) (lf 828753600833699860) (lf 581639)) (node (lf 58827831861283) (lf 8043591149838238384156) (lf 7453367415764194721854) (lf 58827831861283)) (node (lf 13758980237) (lf 139652607492186) (lf 13758980237) (lf 13758980237)) (node (lf 7986798679) (lf 111058526748708) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695919) (lf 14630469643) (lf 882806692101259286) (lf 1695919)) (node (lf 16174817457) (lf 9371999917527620468764) (lf 16174817457) (lf 16174817457)) (node (lf 12544308434414017740820) (lf 1144019866924793920) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3195163) (lf 8191047997842755108872) (lf 3195163) (lf 3195163))) (node (node (lf 153933775552532) (lf 981894679258415176) (lf 8191102054232423186464) (lf 153933775552532)) (node (lf 1581121) (lf 8043645206227906461748) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 9150666034429723279432) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162439) (lf 8191237149027105013768) (lf 3162439) (lf 3162439))) (node (node (lf 14966841503) (lf 1008926172627337306) (lf 909828290939273254) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 112162668904506) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 199018786078762) (lf 1144034160575987798) (lf 199018786078762) (lf 199018786078762)) (node (lf 3482023) (lf 118756651335692) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548869) (lf 3539325) (lf 7453367388276404027404) (lf 548869)) (node (lf 1008911880453062800) (lf 1053965465221333003) (lf 118759605223466) (lf 1008911880453062800)) (node (lf 57729796874249) (lf 136352327729216) (lf 57729796874249) (lf 57729796874249)) (node (lf 17114685615) (lf 9371954915616207143002) (lf 17114685615) (lf 17114685615))) (node (node (lf 1663115) (lf 837768496066019380) (lf 7305793440084505690132) (lf 1663115)) (node (lf 1351106279510458380) (lf 8855301932278463594524) (lf 909834883848290372) (lf 1351106279510458380)) (node (lf 14966972615) (lf 7379562422871689527354) (lf 14966972615) (lf 14966972615)) (node (lf 1720444884563509310) (lf 7010393326728413020168) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11879587985) (lf 918836583665713163) (lf 909809595080851478) (lf 11879587985)) (node (lf 101167217918100) (lf 8043645201829859950636) (lf 101167217918100) (lf 101167217918100)) (node (lf 1558297154224209946) (lf 9372062987713613070400) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227943) (lf 118756382900232) (lf 3227943) (lf 3227943))) (node (node (lf 8043618172539944263818) (lf 1008918473160097803) (lf 891800694129475616) (lf 8043618172539944263818)) (node (lf 13356277955) (lf 8486421107193269551156) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 9371954907919625748556) (lf 15772459235) (lf 15772459235)) (node (lf 3391829) (lf 666609713080860684) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1204363) (lf 864776894657298443) (lf 675621314945531924) (lf 1204363)) (node (lf 29140078338083) (lf 1117019159478976523) (lf 7453367408067613327408) (lf 29140078338083)) (node (lf 1663051) (lf 125358016593996) (lf 1663051) (lf 1663051)) (node (lf 16174940336) (lf 9150639026026098540640) (lf 16174940336) (lf 16174940336))) (node (node (lf 7527046280383705464964) (lf 1026919680415924276) (lf 936830093333495828) (lf 7527046280383705464964)) (node (lf 11879702699) (lf 85767679016988) (lf 972891882277961802) (lf 11879702699)) (node (lf 132505178595533) (lf 8855464078357723643962) (lf 132505178595533) (lf 132505178595533)) (node (lf 3482023) (lf 7674512142180183867400) (lf 3482023) (lf 3482023))) (node (node (lf 14161240211) (lf 1144016568389681163) (lf 6494019610548032061466) (lf 14161240211)) (node (lf 105015911276699) (lf 9150566939844758159404) (lf 105015911276699) (lf 105015911276699)) (node (lf 1679517) (lf 1117002666804412488) (lf 1679517) (lf 1679517)) (node (lf 3309873) (lf 7674611221371986198536) (lf 3309873) (lf 3309873))) (node (node (lf 86322065875085) (lf 125351037141003) (lf 93465468026916) (lf 86322065875085)) (node (lf 55531042086981) (lf 1026919677798563892) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369781444) (lf 136347495612500) (lf 15369781444) (lf 15369781444)) (node (lf 3318163) (lf 6493929530858903093260) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630683653) (lf 1035913683047514123) (lf 828750302298767380) (lf 4630683653)) (node (lf 11879637129) (lf 7084324429206577840156) (lf 999907981276201030) (lf 11879637129)) (node (lf 44535388921925) (lf 15301640278) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 9150666053121420951658) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 13422362635) (lf 792716001010810902) (lf 1187975)) (node (lf 11216124835161333661712) (lf 9150593952646429409308) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8855446076609906966672) (lf 8633995066380284166208) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3244303) (lf 8191029983444245594120) (lf 3244303) (lf 3244303))) (node (node (lf 98966046916740) (lf 1035933474257109003) (lf 8191264180520473935898) (lf 98966046916740)) (node (lf 106115691405471) (lf 125356405981236) (lf 106115691405471) (lf 106115691405471)) (node (lf 140202699612367) (lf 8634085142770878251080) (lf 140202699612367) (lf 140202699612367)) (node (lf 3309887) (lf 101164197412872) (lf 3309887) (lf 3309887))) (node (node (lf 4228112407) (lf 125353654517846) (lf 999910174259494948) (lf 4228112407)) (node (lf 1026932878448541828) (lf 9371954894725486215220) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66528037642343) (lf 1144040757645852756) (lf 66528037642343) (lf 66528037642343)) (node (lf 3228009) (lf 828750301761896460) (lf 3228009) (lf 3228009)))) (node (node (node (lf 1630343) (lf 94563771711499) (lf 828755799856988180) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 8855247889082935050268) (lf 7453376422963449479230) (lf 90068884532267569981440010)) (node (lf 13758931085) (lf 131956428636256) (lf 13758931085) (lf 13758931085)) (node (lf 139654621749478) (lf 909823889604427824) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 2214731789) (lf 15033524320) (lf 7453340372176197894166) (lf 2214731789)) (node (lf 1466419) (lf 810742496564248620) (lf 1466419) (lf 1466419)) (node (lf 65427317907527) (lf 9150566950839874437184) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326235) (lf 6493974564656153624584) (lf 3326235) (lf 3326235))) (node (node (lf 50031738740763) (lf 1026930675263766600) (lf 972874287273082912) (lf 50031738740763)) (node (lf 175926223028256) (lf 9371810779537410097204) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101321425) (lf 1053954470104957004) (lf 15101321425) (lf 15101321425)) (node (lf 3293511) (lf 972886380290555912) (lf 3293511) (lf 3293511))) (node (node (lf 6509830173) (lf 1035947770391609434) (lf 101166210678822) (lf 6509830173)) (node (lf 127007486189767) (lf 123157785346106) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772442795) (lf 1053967664244621398) (lf 15772442795) (lf 15772442795)) (node (lf 3252619) (lf 7010528436916257636364) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286739) (lf 3441023) (lf 972888579582279692) (lf 286739)) (node (lf 3422855203) (lf 1144037459715145824) (lf 7453367404769078444074) (lf 3422855203)) (node (lf 119311039013063) (lf 119860189937736) (lf 119311039013063) (lf 119311039013063)) (node (lf 1144046262452797614) (lf 9150621008329054142554) (lf 1144046262452797614) (lf 1144046262452797614))) (node (node (lf 80999653353768227677749252) (lf 900818890580885556) (lf 8191237155624174780436) (lf 80999653353768227677749252)) (node (lf 11812577450) (lf 900805693018800156) (lf 999917877686157380) (lf 11812577450)) (node (lf 44535523156041) (lf 900822185693216826) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114587327) (lf 972854494452875272) (lf 17114587327) (lf 17114587327))) (node (node (lf 1204243) (lf 102260353220619) (lf 6493974574551758274586) (lf 1204243)) (node (lf 136902151184565) (lf 918828887621337132) (lf 136902151184565) (lf 136902151184565)) (node (lf 14967070875) (lf 8265060189303468556360) (lf 14967070875) (lf 14967070875)) (node (lf 3162411) (lf 828753600028393480) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236565) (lf 1053954470104891403) (lf 909815092638990368) (lf 18143888236565)) (node (lf 13624729795) (lf 9371864822732938641460) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 9371972922318135263308) (lf 15504007363) (lf 15504007363)) (node (lf 3539285) (lf 828743704692031500) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1597587) (lf 85767544340491) (lf 6493947549655459119124) (lf 1597587)) (node (lf 10773348923200854310916) (lf 1080992560946429963) (lf 8191264192615101841456) (lf 10773348923200854310916)) (node (lf 99740291233317385855918090) (lf 139651667968076) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974947) (lf 9150621013826612281444) (lf 974947) (lf 974947))) (node (node (lf 253969) (lf 1116991672695062580) (lf 7010456384819777716246) (lf 253969)) (node (lf 11745452199) (lf 1080949679992766492) (lf 999917878491463760) (lf 11745452199)) (node (lf 123709085556937) (lf 9372062984415078187066) (lf 123709085556937) (lf 123709085556937)) (node (lf 3211529) (lf 5682272789415183171592) (lf 3211529) (lf 3211529))) (node (node (lf 46732801122323) (lf 918839882200645643) (lf 7674611231267590848538) (lf 46732801122323)) (node (lf 104466155454634) (lf 9150638997438796218412) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332690034767) (lf 1026930672914841672) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473717) (lf 7305703361494888349704) (lf 3473717) (lf 3473717))) (node (node (lf 10805813397) (lf 126453166162004) (lf 107764488110116) (lf 10805813397)) (node (lf 97926681115943860034904068) (lf 1144013269855027252) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 56631493189671) (lf 1053962166686400596) (lf 56631493189671) (lf 56631493189671)) (node (lf 3440993) (lf 6272586616372495335436) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221568645) (lf 1080949681804935196) (lf 7453205263087864905748) (lf 13221568645)) (node (lf 11812520072) (lf 8264916049926136627228) (lf 111063023288394) (lf 11812520072)) (node (lf 1495239061920104516) (lf 16643981398) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 958549) (lf 720652914045222924) (lf 958549) (lf 958549))) (node (node (lf 1302667) (lf 13691347020) (lf 7453232285785140805654) (lf 1302667)) (node (lf 16174686383) (lf 8855464061865049227292) (lf 16174686383) (lf 16174686383)) (node (lf 5839167571) (lf 1008911876090396736) (lf 5839167571) (lf 5839167571)) (node (lf 3227927) (lf 6125012661583527231496) (lf 3227927) (lf 3227927))) (node (node (lf 86871553228934) (lf 1080969471201902603) (lf 909815090625413152) (lf 86871553228934)) (node (lf 140200551866543) (lf 136351522422836) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144037465621479582) (lf 8634103157169387765832) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3440961) (lf 7674701293364533772296) (lf 3440961) (lf 3440961))) (node (node (lf 10805829783) (lf 131948912230411) (lf 14496366628) (lf 10805829783)) (node (lf 56629748359235) (lf 9371972909123995729972) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129454227529) (lf 1117024657037197396) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391851) (lf 7453205258689818394636) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9731907717) (lf 1008900883859898412) (lf 7453277320681902964756) (lf 9731907717)) (node (lf 129205167038635) (lf 105563585773596) (lf 7674755366246876266558) (lf 129205167038635)) (node (lf 5436465223) (lf 128658162139236) (lf 5436465223) (lf 5436465223)) (node (lf 206716307161204) (lf 104461457227838) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 3288473609) (lf 15436144742) (lf 7305793441184017317910) (lf 3288473609)) (node (lf 12148170899) (lf 8633886968994110799916) (lf 12148170899) (lf 12148170899)) (node (lf 136904298930377) (lf 8855446067257749012544) (lf 136904298930377) (lf 136904298930377)) (node (lf 3490077) (lf 7305631303900850290696) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897477251082) (lf 1053952273028038728) (lf 7453340377673756033056) (lf 85232590957989897477251082)) (node (lf 106115691323553) (lf 8265042163909842763828) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025113761) (lf 981896874993303628) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260747) (lf 972888579313844232) (lf 3260747) (lf 3260747))) (node (node (lf 106113677910173) (lf 1080983766665396314) (lf 7453367402570055188518) (lf 106113677910173)) (node (lf 1035941177416278150) (lf 131953878499386) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17114734827) (lf 1144040757645852758) (lf 17114734827) (lf 17114734827)) (node (lf 3449251) (lf 972870987395973132) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 774704907143184412) (lf 118756651892748) (lf 1138821)) (node (lf 6644097059) (lf 1080989262411497483) (lf 972888581595545642) (lf 6644097059)) (node (lf 114912455598217) (lf 128656283091016) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144042963649282222) (lf 9150666044325327929434) (lf 1144042963649282222) (lf 1144042963649282222))) (node (node (lf 95118293082253) (lf 98961684070411) (lf 972886381095862292) (lf 95118293082253)) (node (lf 11812577420) (lf 8486403079600620503068) (lf 972888583474593862) (lf 11812577420)) (node (lf 53331750395977) (lf 8633977048683239768122) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195139) (lf 5903624711100845686792) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 1026922976333217803) (lf 7305631313796454940698) (lf 10134659219)) (node (lf 1531963) (lf 981879282807242796) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 9150503904843137646664) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309867) (lf 7453232278088559411208) (lf 3309867) (lf 3309867))) (node (node (lf 10477894764999764770828) (lf 1117004867103031372) (lf 101166210138148) (lf 10477894764999764770828)) (node (lf 15235375299) (lf 1026919677798547508) (lf 15235375299) (lf 15235375299)) (node (lf 57731139264581) (lf 9150639015030982262860) (lf 57731139264581) (lf 57731139264581)) (node (lf 3391835) (lf 7453151215494289850380) (lf 3391835) (lf 3391835)))) (node (node (node (lf 872488965) (lf 981870486713761803) (lf 7305604288900155785236) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1144042956669141003) (lf 909831590682116158) (lf 10847144907794593103878)) (node (lf 129207314784459) (lf 15301640276) (lf 129207314784459) (lf 129207314784459)) (node (lf 811059) (lf 9371999957110039068772) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 12483354682) (lf 6125039690877872898070) (lf 253963)) (node (lf 1433767) (lf 1053928081825906716) (lf 1433767) (lf 1433767)) (node (lf 132505178579089) (lf 8043681241621995257920) (lf 132505178579089) (lf 132505178579089)) (node (lf 3178765) (lf 6272568599774962565128) (lf 3178765) (lf 3178765))) (node (node (lf 5704687637) (lf 105562445086784) (lf 936849887898239002) (lf 5704687637)) (node (lf 855786745484361882) (lf 102266661453876) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909938767) (lf 8265123239698251857992) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440955) (lf 8191147077034557440008) (lf 3440955) (lf 3440955))) (node (node (lf 1302559) (lf 131948912214027) (lf 909831583300042788) (lf 1302559)) (node (lf 125907840344261) (lf 8634058110177997701172) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577781959) (lf 1035951066443415636) (lf 16577781959) (lf 16577781959)) (node (lf 3375461) (lf 7305604284502109274124) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1105927) (lf 1144000076588236828) (lf 765693303332306964) (lf 1105927)) (node (lf 1400875) (lf 7379508363183486566428) (lf 122060287705182) (lf 1400875)) (node (lf 14027432139) (lf 126458467762266) (lf 14027432139) (lf 14027432139)) (node (lf 8121147495) (lf 999883787524096026) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433735) (lf 1106006) (lf 7453250300183650320406) (lf 1433735)) (node (lf 106114751766673) (lf 9150620974244193681436) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 981890277923536960) (lf 14698569875) (lf 14698569875)) (node (lf 3408153) (lf 7010456377123196321800) (lf 3408153) (lf 3408153))) (node (node (lf 2214780949) (lf 918844284475113544) (lf 7010510433512864399392) (lf 2214780949)) (node (lf 1144019871287689374) (lf 7379562419573154644020) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1843297) (lf 9150620998433449492552) (lf 1843297) (lf 1843297)) (node (lf 3178821) (lf 7305793433487435923464) (lf 3178821) (lf 3178821))) (node (node (lf 12819095707) (lf 139647037456470) (lf 7453277330577507614758) (lf 12819095707)) (node (lf 56630151012419) (lf 9371999930721760002100) (lf 56630151012419) (lf 56630151012419)) (node (lf 13282196226605860044872) (lf 1035947767908483158) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3285391) (lf 720652913172807692) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1138699) (lf 1080958477897957420) (lf 909828289731313684) (lf 1138699)) (node (lf 8633913991695816810634) (lf 125354795368476) (lf 972891881472655422) (lf 8633913991695816810634)) (node (lf 6375989319) (lf 131956831289446) (lf 6375989319) (lf 6375989319)) (node (lf 16712122552) (lf 5460866824533992112136) (lf 16712122552) (lf 16712122552))) (node (node (lf 5436219409) (lf 16107044875) (lf 882787997316579350) (lf 5436219409)) (node (lf 1482805) (lf 109962706092076) (lf 1482805) (lf 1482805)) (node (lf 16644776136) (lf 8855464081656258527296) (lf 16644776136) (lf 16644776136)) (node (lf 3277089) (lf 720650714149552136) (lf 3277089) (lf 3277089))) (node (node (lf 120407060603027) (lf 1144024265575612488) (lf 7453367399271520305184) (lf 120407060603027)) (node (lf 106115624206496) (lf 8855337974269622157364) (lf 106115624206496) (lf 106115624206496)) (node (lf 123709622460577) (lf 1117004865827684428) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391821) (lf 8191291192222633558024) (lf 3391821) (lf 3391821))) (node (node (lf 123705863938193) (lf 1144034161180262490) (lf 972888581327110182) (lf 123705863938193)) (node (lf 57729259987013) (lf 12885590080) (lf 57729259987013) (lf 57729259987013)) (node (lf 16175128783) (lf 1117024657037197398) (lf 16175128783) (lf 16175128783)) (node (lf 3187075) (lf 972874285930905612) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3441021) (lf 7453340366678639755276) (lf 90117)) (node (lf 1008911880453079196) (lf 1035951066443415563) (lf 972874287944171562) (lf 1008911880453079196)) (node (lf 57729796874309) (lf 126456722931776) (lf 57729796874309) (lf 57729796874309)) (node (lf 15772475599) (lf 8634085152666482901082) (lf 15772475599) (lf 15772475599))) (node (node (lf 1155211) (lf 12080701492) (lf 7453340371076686266388) (lf 1155211)) (node (lf 26941055131661) (lf 8412580074508629049372) (lf 972886384317087812) (lf 26941055131661)) (node (lf 13893198023) (lf 139653681234026) (lf 13893198023) (lf 13893198023)) (node (lf 69826975096895) (lf 6124949611188743929864) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10805715081) (lf 17046683659) (lf 7674755344256643710998) (lf 10805715081)) (node (lf 1387172460461588500) (lf 136350985551916) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 50033349713947) (lf 9150639008433912496192) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309861) (lf 891787497707962376) (lf 3309861) (lf 3309861))) (node (node (lf 120409073868947) (lf 981896874993221643) (lf 7453376406470775062560) (lf 120409073868947)) (node (lf 5033730115) (lf 8043699249423435006004) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 9371927886321861476428) (lf 7181492323) (lf 7181492323)) (node (lf 3244369) (lf 5534689831825006821388) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1204359) (lf 10470121500) (lf 7453160227091591118868) (lf 1204359)) (node (lf 12013887651) (lf 1053968765970890854) (lf 7453340386469849055280) (lf 12013887651)) (node (lf 972888033719779464) (lf 13690912844) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 202317723467824) (lf 9371972933313251541088) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 112711552966797) (lf 1008905281637974068) (lf 8191264177221939052564) (lf 112711552966797)) (node (lf 3154468903) (lf 8412634117704157593628) (lf 999917877820375110) (lf 3154468903)) (node (lf 101553901283135817486237712) (lf 1116994970223018042) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326211) (lf 7231790284410349322248) (lf 3326211) (lf 3326211))) (node (node (lf 12013723795) (lf 1080966172666970123) (lf 6272640667264605274138) (lf 12013723795)) (node (lf 1414164371814563866) (lf 1008900880974135340) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1794205) (lf 1026930672914825288) (lf 1794205) (lf 1794205)) (node (lf 3178801) (lf 7010528434717234380808) (lf 3178801) (lf 3178801))) (node (node (lf 1279039888305586188) (lf 119856096297044) (lf 909820588183601188) (lf 1279039888305586188)) (node (lf 46734412161093) (lf 1144013269855010868) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369781444) (lf 123151745466452) (lf 15369781444) (lf 15369781444)) (node (lf 3211615) (lf 5903633720499123699724) (lf 3211615) (lf 3211615)))) (node (node (node (lf 2483134469) (lf 1026906483658555403) (lf 6125039689778361270292) (lf 2483134469)) (node (lf 15503581351) (lf 1144050653854679160) (lf 909835988728627270) (lf 15503581351)) (node (lf 8634058123378647646346) (lf 17046683732) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023603) (lf 9150666050922397696102) (lf 2023603) (lf 2023603))) (node (node (lf 647215) (lf 12886040640) (lf 972865490508840982) (lf 647215)) (node (lf 11216124826914795126800) (lf 8486511165991677591580) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8855446076609906966728) (lf 918839882871832640) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3326221) (lf 7453160220494521352200) (lf 3326221) (lf 3326221))) (node (node (lf 810733704834072708) (lf 1008911876090232843) (lf 7453376403172240179226) (lf 810733704834072708)) (node (lf 11732696719620923834398) (lf 12080300084) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 105785658223678075989245982) (lf 9150566955237920948296) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211583) (lf 936849886690279432) (lf 3211583) (lf 3211583))) (node (node (lf 2080595991) (lf 139647037456468) (lf 108858631045156) (lf 2080595991)) (node (lf 918844288368394372) (lf 8634085131775761973300) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 62129454243941) (lf 1053967664244621396) (lf 62129454243941) (lf 62129454243941)) (node (lf 3539301) (lf 6125039685380314759180) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1122439) (lf 864785695783780396) (lf 7453232284685629177876) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 8412526031313100505116) (lf 7674728344649111994430) (lf 90067113590792198824411146)) (node (lf 14027432133) (lf 125359358771296) (lf 14027432133) (lf 14027432133)) (node (lf 17114800375) (lf 101166210785318) (lf 17114800375) (lf 17114800375))) (node (node (lf 7600842271574581133446) (lf 14630871130) (lf 909828289865531414) (lf 7600842271574581133446)) (node (lf 16174686353) (lf 9150666010240467468316) (lf 16174686353) (lf 16174686353)) (node (lf 1531287650685190164) (lf 8412697187890150195264) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3244315) (lf 720650709586149384) (lf 3244315) (lf 3244315))) (node (node (lf 153933775536136) (lf 1008916276754251848) (lf 7010528447911373914144) (lf 153933775536136)) (node (lf 35738356162593) (lf 8265006135112823734324) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457250336) (lf 112155958083660) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211591) (lf 882780300735184904) (lf 3211591) (lf 3211591))) (node (node (lf 8191210140627843104918) (lf 1026940568519524363) (lf 936849888703545382) (lf 8191210140627843104918)) (node (lf 98531217821735768159698950) (lf 12482936890) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 199018785882154) (lf 1026943867054456918) (lf 199018785882154) (lf 199018785882154)) (node (lf 3359091) (lf 76972793561100) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 155659) (lf 3359103) (lf 7453376395475658784780) (lf 155659)) (node (lf 1335331) (lf 1080987063388209163) (lf 7453340383171314171946) (lf 1335331)) (node (lf 114912455614661) (lf 112163608428616) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114652879) (lf 8634103167064992415834) (lf 17114652879) (lf 17114652879))) (node (node (lf 1155085) (lf 864790088797028363) (lf 7453367392674450538516) (lf 1155085)) (node (lf 1351104630041640972) (lf 9150449837458353291292) (lf 972891881875308612) (lf 1351104630041640972)) (node (lf 1695943) (lf 9150449853951027707962) (lf 1695943) (lf 1695943)) (node (lf 210015244501054) (lf 7305541231908302716936) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 14027071633) (lf 918836587893719098) (lf 936831192845123606) (lf 14027071633)) (node (lf 12148162708) (lf 8265006130714777223212) (lf 12148162708) (lf 12148162708)) (node (lf 1558295504352788506) (lf 918844280784126024) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 999873890375467016) (lf 3260711) (lf 3260711))) (node (node (lf 8043618171440365453450) (lf 1026932871938015243) (lf 7674755349754201849888) (lf 8043618171440365453450)) (node (lf 13624713411) (lf 8633995059783214399540) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 8486529206778466173004) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 6124985642184786214924) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335435) (lf 900805696709787676) (lf 5903651739295679725588) (lf 1335435)) (node (lf 55528894341157) (lf 1144040758250029158) (lf 7453376415266868084784) (lf 55528894341157)) (node (lf 58829979623499) (lf 126457528238156) (lf 58829979623499) (lf 58829979623499)) (node (lf 958563) (lf 9150666047623862812768) (lf 958563) (lf 958563))) (node (node (lf 7527046286980976582794) (lf 1035926879670681652) (lf 118757188763668) (lf 7527046286980976582794)) (node (lf 11879702695) (lf 1026906483659014172) (lf 8191291228506517274698) (lf 11879702695)) (node (lf 123709085573321) (lf 9150611983537613340730) (lf 123709085573321) (lf 123709085573321)) (node (lf 3514795) (lf 972858892499451912) (lf 3514795) (lf 3514795))) (node (node (lf 7748434236364146507923) (lf 900825487650652224) (lf 7010528444612839030810) (lf 7748434236364146507923)) (node (lf 105015911211163) (lf 9371927868729675431980) (lf 105015911211163) (lf 105015911211163)) (node (lf 123159933714588) (lf 1144024264971288648) (lf 123159933714588) (lf 123159933714588)) (node (lf 3375413) (lf 8191120055436793167880) (lf 3375413) (lf 3375413))) (node (node (lf 10537361557) (lf 125353654517844) (lf 909823886718533668) (lf 10537361557)) (node (lf 46734412128261) (lf 1053941275965440052) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876164) (lf 139646433149012) (lf 1876164) (lf 1876164)) (node (lf 3342687) (lf 7453160222693544607756) (lf 3342687) (lf 3342687)))) (node (node (node (lf 4630814725) (lf 1035913685531148316) (lf 7010483405318030360596) (lf 4630814725)) (node (lf 12416508041) (lf 7527046286976412385308) (lf 936859785516154954) (lf 12416508041)) (node (lf 44535388921869) (lf 15435874390) (lf 44535388921869) (lf 44535388921869)) (node (lf 135255098540210) (lf 9372063010803357253738) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1302673) (lf 13422911560) (lf 909809593067274262) (lf 1302673)) (node (lf 11879702701) (lf 9371954881531346681884) (lf 11879702701) (lf 11879702701)) (node (lf 8855446076609906933904) (lf 9150503900445091135552) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3260687) (lf 675614717875765256) (lf 3260687) (lf 3260687))) (node (node (lf 810733704834072708) (lf 1035933476740448320) (lf 909811794104107034) (lf 810733704834072708)) (node (lf 140200686117051) (lf 126455917625396) (lf 140200686117051) (lf 140200686117051)) (node (lf 140202699612319) (lf 9150593976835685220424) (lf 140202699612319) (lf 140202699612319)) (node (lf 3350935) (lf 7231979435594699227144) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 126452897726550) (lf 111057654333476) (lf 6375596055)) (node (lf 1026932878649892996) (lf 8486529193584326639668) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 62129454243913) (lf 1080992560946430036) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309929) (lf 7010483400919983849484) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1122313) (lf 94567328825388) (lf 7453250299084138692628) (lf 1122313)) (node (lf 102816082665643) (lf 9150395794262824747036) (lf 7674737351848366751806) (lf 102816082665643)) (node (lf 936861435992506508) (lf 136354475212896) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2039929) (lf 111063023394890) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 15301927012) (lf 972881983183503382) (lf 3288473613)) (node (lf 3959857203) (lf 810742496698466348) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 9371927879724791709760) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375389) (lf 828750301493461000) (lf 3375389) (lf 3375389))) (node (node (lf 50031738707987) (lf 1026930672914726923) (lf 855785095008075808) (lf 50031738707987)) (node (lf 175926222913568) (lf 7527172400960118521908) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101321377) (lf 1080976068271833164) (lf 15101321377) (lf 15101321377)) (node (lf 3342663) (lf 8191246156226359771144) (lf 3342663) (lf 3342663))) (node (node (lf 53330676293661) (lf 1053962168632688730) (lf 7453340380972290916390) (lf 53330676293661)) (node (lf 927851487757353094) (lf 125356808634426) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15772246187) (lf 1117018059967332438) (lf 15772246187) (lf 15772246187)) (node (lf 3375481) (lf 7231889365801174908940) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548899) (lf 3473791) (lf 8191264172823892541452) (lf 548899)) (node (lf 6644080675) (lf 1144037459110920203) (lf 7453376411968333201450) (lf 6644080675)) (node (lf 114912455614601) (lf 123158724870216) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080992568866095278) (lf 8855491117547673960538) (lf 1080992568866095278) (lf 1080992568866095278))) (node (node (lf 81000833945388945089052676) (lf 900818890849321012) (lf 882786897804951572) (lf 81000833945388945089052676)) (node (lf 96768634470540) (lf 900805693153017884) (lf 118760409989188) (lf 96768634470540)) (node (lf 62127843434573) (lf 8043681238323460374586) (lf 62127843434573) (lf 62127843434573)) (node (lf 140204243140798) (lf 8190984947447971807240) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1812111379) (lf 102263910219834) (lf 828750302701420570) (lf 1812111379)) (node (lf 16711622837) (lf 8265060173910305767468) (lf 16711622837) (lf 16711622837)) (node (lf 14698569931) (lf 8412634141893413404744) (lf 14698569931) (lf 14698569931)) (node (lf 3195179) (lf 7010510420318724866056) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236557) (lf 1053954472319729740) (lf 936836690403262496) (lf 18143888236557)) (node (lf 14161600707) (lf 98961818550324) (lf 14161600707) (lf 14161600707)) (node (lf 15772442819) (lf 8855473095452583051340) (lf 15772442819) (lf 15772442819)) (node (lf 3490135) (lf 7010429357724455305228) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1597603) (lf 85771235786780) (lf 828747003763834900) (lf 1597603)) (node (lf 10773348927598900822020) (lf 1080992562758418538) (lf 909823888732012592) (lf 10773348927598900822020)) (node (lf 99740291233317385788735498) (lf 704596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 9371981942711529554020) (lf 974931) (lf 974931))) (node (node (lf 385041) (lf 1116991671687872523) (lf 7453178242589612261398) (lf 385041)) (node (lf 12819226795) (lf 1116978477548601372) (lf 118761215295568) (lf 12819226795)) (node (lf 132505178579145) (lf 7527172407557188288576) (lf 132505178579145) (lf 132505178579145)) (node (lf 3227913) (lf 5903633718300100444168) (lf 3227913) (lf 3227913))) (node (node (lf 3557007381) (lf 918839886428602432) (lf 8191120065332397817882) (lf 3557007381)) (node (lf 104466155454618) (lf 9371999926323713490988) (lf 104466155454618) (lf 104466155454618)) (node (lf 69825498701915) (lf 1080973869248593992) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522869) (lf 7453277314084833198088) (lf 3522869) (lf 3522869))) (node (node (lf 10805813389) (lf 128651921014868) (lf 111063023042596) (lf 10805813389)) (node (lf 112713432342723) (lf 8265123228703135580212) (lf 112713432342723) (lf 112713432342723)) (node (lf 15504007367) (lf 1080983764853276756) (lf 15504007367) (lf 15504007367)) (node (lf 3490145) (lf 828747003226963980) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10000375941) (lf 1116978477548142603) (lf 7674566191972782178324) (lf 10000375941)) (node (lf 12349390984) (lf 8412490002516081475612) (lf 118761215950928) (lf 12349390984)) (node (lf 1495239061920104460) (lf 17046683734) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 958517) (lf 909809595953266710) (lf 958517) (lf 958517))) (node (node (lf 1433739) (lf 1106004) (lf 972868789043773462) (lf 1433739)) (node (lf 12953460909) (lf 9150611967044938924060) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 1053947873035190336) (lf 6107603027) (lf 6107603027)) (node (lf 3277079) (lf 6272586614173472079880) (lf 3277079) (lf 3277079))) (node (node (lf 86871553228934) (lf 1116998269764829248) (lf 118757993512992) (lf 86871553228934)) (node (lf 140200551866527) (lf 139650057355316) (lf 140200551866527) (lf 140200551866527)) (node (lf 9371954918371161129118) (lf 8855464086054305038408) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3506497) (lf 972881982243979272) (lf 3506497) (lf 3506497))) (node (node (lf 12819112095) (lf 131950724382806) (lf 828755801064947750) (lf 12819112095)) (node (lf 47834058006599) (lf 8634112153373526245428) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500738633) (lf 1144050653250650196) (lf 66527500738633) (lf 66527500738633)) (node (lf 3441003) (lf 7674566187574735667212) (lf 3441003) (lf 3441003)))) (node (node (node (lf 13490004101) (lf 1026915282369413164) (lf 855785094202769428) (lf 13490004101)) (node (lf 129205167022243) (lf 109961632350236) (lf 972888582937722942) (lf 129205167022243)) (node (lf 6376005711) (lf 131956697071716) (lf 6376005711) (lf 6376005711)) (node (lf 206716307144808) (lf 936859781019861066) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 5435957257) (lf 15436177510) (lf 7453367393773962166294) (lf 5435957257)) (node (lf 12550824099) (lf 9150395803058917769260) (lf 12550824099) (lf 12550824099)) (node (lf 136354476007624) (lf 9150593972437638709312) (lf 136354476007624) (lf 136354476007624)) (node (lf 3522845) (lf 7453205256490795139080) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897410068490) (lf 1080973870792310856) (lf 972881983854592032) (lf 85232590957989897410068490)) (node (lf 106115288670369) (lf 8412616116499787612212) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101272273) (lf 1008918473160179788) (lf 15101272273) (lf 15101272273)) (node (lf 3293515) (lf 8191264170624869285896) (lf 3293515) (lf 3293515))) (node (node (lf 123705863954589) (lf 1117012563415990362) (lf 7453376409769309945894) (lf 123705863954589)) (node (lf 1035941177349128326) (lf 136351925076026) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175161551) (lf 1080992560946430038) (lf 16175161551) (lf 16175161551)) (node (lf 3473785) (lf 8191120057635816423436) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1204357) (lf 810733698323546123) (lf 5682272796012252938260) (lf 1204357)) (node (lf 3422904355) (lf 1117018060974129252) (lf 8191264189316566958122) (lf 3422904355)) (node (lf 119310502109321) (lf 131954818023496) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974385) (lf 9372063002007264231514) (lf 1974385) (lf 1974385))) (node (node (lf 112710479126669) (lf 98965375320116) (lf 8191246162823429537812) (lf 112710479126669)) (node (lf 1433647) (lf 8855337961075482624028) (lf 8191264204709729747014) (lf 1433647)) (node (lf 62127843418185) (lf 8855337977568157040698) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227907) (lf 6124985639985762959368) (lf 3227907) (lf 3227907))) (node (node (lf 10403094675) (lf 1026922978950807610) (lf 7453205266386399789082) (lf 10403094675)) (node (lf 34638576050203) (lf 1008900880974118956) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 9371864833728054919240) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391789) (lf 7674593206973476683784) (lf 3391789) (lf 3391789))) (node (node (lf 10477894764999764770828) (lf 1144026464598868044) (lf 891803990382395428) (lf 10477894764999764770828)) (node (lf 8338874188302428700867) (lf 1035926877187506228) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 9371999943915899535436) (lf 57731139018789) (lf 57731139018789)) (node (lf 3440987) (lf 7674512144379207122956) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1409359877) (lf 981870490002604060) (lf 7453178241490100633620) (lf 1409359877)) (node (lf 1324114368157466630) (lf 1117024658043895920) (lf 118760007991358) (lf 1324114368157466630)) (node (lf 129207314768067) (lf 15435874388) (lf 129207314768067) (lf 129207314768067)) (node (lf 679987) (lf 9150666049822886068324) (lf 679987) (lf 679987))) (node (node (lf 385035) (lf 12482723851) (lf 828750302432985110) (lf 385035)) (node (lf 1564847) (lf 1116978477548617756) (lf 1564847) (lf 1564847)) (node (lf 132506252353737) (lf 8412616123096857378880) (lf 132506252353737) (lf 132506252353737)) (node (lf 3195149) (lf 828744803935240200) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 105558888153099) (lf 7453340374375221149722) (lf 46732801187861)) (node (lf 1564735) (lf 105565196386356) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 8412697192288196706376) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473723) (lf 855785093397463048) (lf 3473723) (lf 3473723))) (node (node (lf 2214846491) (lf 131950724382804) (lf 118760006991908) (lf 2214846491)) (node (lf 112713432342661) (lf 8855419039062914973748) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781927) (lf 1053965465221333076) (lf 16577781927) (lf 16577781927)) (node (lf 3391845) (lf 7453178237092054122508) (lf 3391845) (lf 3391845)))) (node (node (node (lf 73735) (lf 11543085067) (lf 792714901499183124) (lf 73735)) (node (lf 58827831877675) (lf 7527082315773431414812) (lf 14497022056) (lf 58827831877675)) (node (lf 114912724082829) (lf 128657491050586) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147479) (lf 855771897982861344) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695879) (lf 704523) (lf 7453277321781414592534) (lf 1695879)) (node (lf 132504104607917) (lf 9371981903129110954012) (lf 132504104607917) (lf 132504104607917)) (node (lf 119860928987282) (lf 1053947873035206720) (lf 119860928987282) (lf 119860928987282)) (node (lf 3424537) (lf 7305604282303086018568) (lf 3424537) (lf 3424537))) (node (node (lf 1543675913) (lf 109960223162440) (lf 7305658338692754096160) (lf 1543675913)) (node (lf 9371810785588751483038) (lf 7527136372163099492404) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332689952801) (lf 8855491107652069310536) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195205) (lf 7453367386077380771848) (lf 3195205) (lf 3195205))) (node (node (lf 14966579355) (lf 139646433148939) (lf 855785095410728998) (lf 14966579355)) (node (lf 56630687883331) (lf 9372062981116543303732) (lf 56630687883331) (lf 56630687883331)) (node (lf 13282196226605860028488) (lf 1053962166686400598) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3408241) (lf 101164465291276) (lf 3408241) (lf 3408241)))) (node (node (node (lf 106507) (lf 1116987274648551468) (lf 936849887495585812) (lf 106507)) (node (lf 8633913990596238000266) (lf 136349911810076) (lf 936853183077679166) (lf 8633913990596238000266)) (node (lf 14027448523) (lf 136354877866086) (lf 14027448523) (lf 14027448523)) (node (lf 136905708208312) (lf 5534653800828964536328) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 9731940489) (lf 16107266160) (lf 7453376400973216923670) (lf 9731940489)) (node (lf 29140480991253) (lf 112161729380396) (lf 29140480991253) (lf 29140480991253)) (node (lf 136354476007624) (lf 9150611986836148224064) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326241) (lf 747672307484622856) (lf 3326241) (lf 3326241))) (node (node (lf 120409073885339) (lf 112159246417996) (lf 7674728328156437577760) (lf 120409073885339)) (node (lf 869299194036617376) (lf 9150485879449511854132) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1013431976446263456) (lf 1144026463994560588) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3457357) (lf 936823496263729160) (lf 3457357) (lf 3457357))) (node (node (lf 123708011454621) (lf 1144034160575987723) (lf 8191264187117543702566) (lf 123708011454621)) (node (lf 40136939708425) (lf 12885606464) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175128751) (lf 1144046255204073558) (lf 16175128751) (lf 16175128751)) (node (lf 3219847) (lf 792710507210866700) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3473789) (lf 8191210129628363997196) (lf 155653)) (node (lf 8265006124671624773776) (lf 1035951068926492768) (lf 792726999885283370) (lf 8265006124671624773776)) (node (lf 44535120437257) (lf 128655746220096) (lf 44535120437257) (lf 44535120437257)) (node (lf 15772475567) (lf 8855446081551400173658) (lf 15772475567) (lf 15772475567))) (node (node (lf 1269899) (lf 12080021515) (lf 972881983049285652) (lf 1269899)) (node (lf 24741897609229) (lf 8486367050803601473564) (lf 8191246189211708604484) (lf 24741897609229)) (node (lf 14966972619) (lf 136355548954736) (lf 14966972619) (lf 14966972619)) (node (lf 210015244697694) (lf 6272523563778688778248) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 11879456905) (lf 864793387331960843) (lf 972888580253368342) (lf 11879456905)) (node (lf 101716973740181) (lf 139649520484396) (lf 101716973740181) (lf 101716973740181)) (node (lf 1558297154224275530) (lf 9371999937318829768768) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162407) (lf 909801896485879816) (lf 3162407) (lf 3162407))) (node (node (lf 6862900449933387776138) (lf 981896878281670732) (lf 7674737335355692335136) (lf 6862900449933387776138)) (node (lf 5033746499) (lf 8265060178308352278580) (lf 5033746499) (lf 5033746499)) (node (lf 7181459523) (lf 8634085144969901506636) (lf 7181459523) (lf 7181459523)) (node (lf 3342673) (lf 5682263784414951669772) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335431) (lf 837755296490422283) (lf 7674521155976508391444) (lf 1335431)) (node (lf 15235113123) (lf 1080990361923141643) (lf 972881984928333872) (lf 15235113123)) (node (lf 972891882211819656) (lf 119860458373196) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1657386792259289136) (lf 9150621011627589025888) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 6346382602072256233604) (lf 1008905281906409524) (lf 909808495569223700) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 8633995046589074866204) (lf 118760544206918) (lf 4228243499)) (node (lf 101553901350691461298454544) (lf 1080966172667199546) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3416479) (lf 7305577260705321746440) (lf 3416479) (lf 3416479))) (node (node (lf 14161207443) (lf 1080966174479351866) (lf 828753601236353050) (lf 14161207443)) (node (lf 1414162721943142426) (lf 1053936877918928940) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843405) (lf 1035937872303784008) (lf 1843405) (lf 1843405)) (node (lf 3211569) (lf 7305676339897124077576) (lf 3211569) (lf 3211569))) (node (node (lf 88521223397525) (lf 123154362794068) (lf 936842186350477348) (lf 88521223397525)) (node (lf 55530505183301) (lf 981883680853770292) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876194) (lf 128649974693972) (lf 1876194) (lf 1876194)) (node (lf 3244383) (lf 675616912335618060) (lf 3244383) (lf 3244383)))) (node (node (node (lf 4630618117) (lf 1026906486276390940) (lf 6272613642368306118676) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1144050654123114616) (lf 936857586492899398) (lf 1035923583015338118)) (node (lf 8634058124478159274122) (lf 14630469718) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1859795) (lf 9372026979807314968678) (lf 1859795) (lf 1859795))) (node (node (lf 81605370723245044590002182) (lf 13422362631) (lf 720658410730946582) (lf 81605370723245044590002182)) (node (lf 91882494649641645491191824) (lf 8634085118581622439964) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8265082710607389065360) (lf 8043699256020504772672) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3162383) (lf 7674521149379438624776) (lf 3162383) (lf 3162383))) (node (node (lf 85771907383428) (lf 1026926274868150283) (lf 7674755346455666966554) (lf 85771907383428)) (node (lf 11732696719070832476190) (lf 119858847760436) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 140202833862863) (lf 9371927884122838220872) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244351) (lf 118759604944904) (lf 3244351) (lf 3244351))) (node (node (lf 4228112411) (lf 139646433132555) (lf 936859778536783908) (lf 4228112411)) (node (lf 8412634141899923931268) (lf 8855446060660679245876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66527500755045) (lf 1117018059967332436) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178857) (lf 6272613637970259607564) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1237127) (lf 94563637493771) (lf 8191102047635353419796) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 8486313007608072929308) (lf 972885284402790462) (lf 90068884478223274941366282)) (node (lf 114912724033677) (lf 126458870415456) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712130791) (lf 909818392046288934) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 15033491552) (lf 936849887629803542) (lf 1187857)) (node (lf 132504104607889) (lf 9372062967922403770396) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232641470535) (lf 8634058116775067467840) (lf 52232641470535) (lf 52232641470535)) (node (lf 3277083) (lf 6125039683181291503624) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 1008916277022687304) (lf 7453250305681208459296) (lf 1269787)) (node (lf 1441187619047604256) (lf 8412580087702768582708) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 193520556703776) (lf 981896874993287244) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227975) (lf 7453376393276635529224) (lf 3227975) (lf 3227975))) (node (node (lf 1318945) (lf 1026940571136852058) (lf 118759605190694) (lf 1318945)) (node (lf 113812943986883) (lf 12482953274) (lf 113812943986883) (lf 113812943986883)) (node (lf 1630361895557480490) (lf 1035951066443415638) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391859) (lf 828753600296828940) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 8191246158425383026700) (lf 286731)) (node (lf 2617548835) (lf 1117015861950873696) (lf 972881984525680682) (lf 2617548835)) (node (lf 119310502125765) (lf 13422461000) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114652847) (lf 9150612001129799385178) (lf 17114652847) (lf 17114652847))) (node (node (lf 24740957921293) (lf 864790093830291508) (lf 7674728321559367811092) (lf 24740957921293)) (node (lf 1351106279510409228) (lf 9371810766343270563868) (lf 8191291225207982391364) (lf 1351106279510409228)) (node (lf 1827023) (lf 9371810782835944980538) (lf 1827023) (lf 1827023)) (node (lf 17114783967) (lf 7453115184498247565320) (lf 17114783967) (lf 17114783967))) (node (node (lf 14027202705) (lf 102260219002891) (lf 118757322981398) (lf 14027202705)) (node (lf 12349513876) (lf 8633941012189639344172) (lf 12349513876) (lf 12349513876)) (node (lf 12765570287405265141786) (lf 918844280918343752) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3309863) (lf 6272640657369000624136) (lf 3309863) (lf 3309863))) (node (node (lf 8043618172539877081226) (lf 1026932874555457612) (lf 972888580924456992) (lf 8043618172539877081226)) (node (lf 14161584323) (lf 8855355988668131672116) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 8855464088253328293964) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 6272559594774731063308) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597579) (lf 918820090991050763) (lf 6125012668180596998164) (lf 1597579)) (node (lf 10773132750418740527108) (lf 1144040757645852683) (lf 7674755358550294872112) (lf 10773132750418740527108)) (node (lf 99739700883462732043010058) (lf 128656551526476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 958547) (lf 9372063005305799114848) (lf 958547) (lf 958547))) (node (node (lf 7527046286980775231620) (lf 1053941278180196404) (lf 999880488116797460) (lf 7527046286980775231620)) (node (lf 12819243183) (lf 1035913683047972892) (lf 936859780147445834) (lf 12819243183)) (node (lf 132505178595529) (lf 9150639005135377612858) (lf 132505178595529) (lf 132505178595529)) (node (lf 3383707) (lf 8191020976244990836744) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 900825483422728203) (lf 7305676349792728727578) (lf 1220629)) (node (lf 102816351084699) (lf 9150593961442522431532) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 981894675970048072) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 7010555456314998652936) (lf 3391797) (lf 3391797))) (node (node (lf 10537361549) (lf 126452897726548) (lf 118759067353124) (lf 10537361549)) (node (lf 97926681079912863791333380) (lf 1080962874132316212) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 1008926169741606996) (lf 1892455) (lf 1892455)) (node (lf 3375457) (lf 972859992279531532) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9463472261) (lf 1053928081825431563) (lf 7231844334202947633172) (lf 9463472261)) (node (lf 12416589961) (lf 774704903452196892) (lf 118760813297738) (lf 12416589961)) (node (lf 42336231399437) (lf 15704342614) (lf 42336231399437) (lf 42336231399437)) (node (lf 991349) (lf 9372063014101892137072) (lf 991349) (lf 991349))) (node (node (lf 1433745) (lf 13690830855) (lf 118757322424342) (lf 1433745)) (node (lf 132503030849709) (lf 8486529180390187106332) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609772716176) (lf 9371864829330008408128) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3293455) (lf 5903651732698609958920) (lf 3293455) (lf 3293455))) (node (node (lf 98966516703364) (lf 1053947873035026443) (lf 747685501624156192) (lf 98966516703364)) (node (lf 140200686117039) (lf 128654940913716) (lf 140200686117039) (lf 140200686117039)) (node (lf 1144037465621479630) (lf 9371954905720602493000) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3375425) (lf 7305766411889671651336) (lf 3375425) (lf 3375425))) (node (node (lf 6375858207) (lf 128651921014870) (lf 114356189265956) (lf 6375858207)) (node (lf 1630279) (lf 8634103146174271488052) (lf 1630279) (lf 1630279)) (node (lf 66527500755017) (lf 1117021358502264916) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342697) (lf 7231844329804901122060) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1140924421) (lf 981879286095626284) (lf 7674611227969055965204) (lf 1140924421)) (node (lf 102815948431523) (lf 9371756723147742019612) (lf 972886383914434622) (lf 102815948431523)) (node (lf 1695823) (lf 139653010145376) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583272) (lf 14497022069) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 5435957261) (lf 15301640203) (lf 8191210135125922136086) (lf 5435957261)) (node (lf 12550840499) (lf 8043591158634331406380) (lf 12550840499) (lf 12550840499)) (node (lf 12618104422856248672326) (lf 8412724209487914467392) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3440925) (lf 7010483398720960593928) (lf 3440925) (lf 3440925))) (node (node (lf 85231410240267290920763402) (lf 1035937874518523976) (lf 909828290536620064) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 900818887158333492) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179345) (lf 1117004865827668044) (lf 123710025179345) (lf 123710025179345)) (node (lf 3195211) (lf 891787499989942280) (lf 3195211) (lf 3195211))) (node (node (lf 6510092321) (lf 1053962166686400523) (lf 972881984257245222) (lf 6510092321)) (node (lf 8486430125394151096454) (lf 126456320278586) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 129207784521898) (lf 1144039658134208598) (lf 129207784521898) (lf 129207784521898)) (node (lf 3408249) (lf 7305676342096147333132) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506559) (lf 909804097522712588) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 1035953265466703883) (lf 891806191687614506) (lf 2886000675)) (node (lf 119310502125705) (lf 125357748158536) (lf 119310502125705) (lf 119310502125705)) (node (lf 1144046262452601006) (lf 9150639022727563657306) (lf 1144046262452601006) (lf 1144046262452601006))) (node (node (lf 81000834017446539126980612) (lf 918833289358835764) (lf 7453376399873705295892) (lf 81000834017446539126980612)) (node (lf 96768634470540) (lf 8043681221830785957916) (lf 999906876395864132) (lf 96768634470540)) (node (lf 62127843434569) (lf 8412616119798322495546) (lf 62127843434569) (lf 62127843434569)) (node (lf 3162371) (lf 5534689829625983565832) (lf 3162371) (lf 3162371))) (node (node (lf 1812127763) (lf 981886979388424203) (lf 7010483408616565243930) (lf 1812127763)) (node (lf 16711688377) (lf 8633995055385167888428) (lf 16711688377) (lf 16711688377)) (node (lf 14698504347) (lf 8486421118188385828936) (lf 14698504347) (lf 14698504347)) (node (lf 3244331) (lf 7231871349203642138632) (lf 3244331) (lf 3244331))) (node (node (lf 15944730714125) (lf 1080976070084001868) (lf 999917875270238240) (lf 15944730714125)) (node (lf 15235342531) (lf 981883680853753908) (lf 15235342531) (lf 15235342531)) (node (lf 8634112179769926238370) (lf 9150621000632472748108) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3539287) (lf 7231790286609372577804) (lf 3539287) (lf 3539287)))) (node (node (node (lf 7158066364012550996100) (lf 85767678558219) (lf 7010456383720266088468) (lf 7158066364012550996100)) (node (lf 10773348927599370608644) (lf 1117021359777448042) (lf 999917876343980080) (lf 10773348927599370608644)) (node (lf 113813212455107) (lf 14630469716) (lf 113813212455107) (lf 113813212455107)) (node (lf 974899) (lf 8855491123045232099428) (lf 974899) (lf 974899))) (node (node (lf 647185) (lf 1116991672963498036) (lf 8191048005539336503318) (lf 647185)) (node (lf 1433771) (lf 1144000075715477532) (lf 999913473465630800) (lf 1433771)) (node (lf 114912724066449) (lf 900825484228100160) (lf 114912724066449) (lf 114912724066449)) (node (lf 3293449) (lf 675614713312362504) (lf 3293449) (lf 3293449))) (node (node (lf 5704491029) (lf 105562176651328) (lf 7453277323980437848090) (lf 5704491029)) (node (lf 104466155389082) (lf 9150666019036560490540) (lf 104466155389082) (lf 104466155389082)) (node (lf 53332690034719) (lf 1117002666804428872) (lf 53332690034719) (lf 53332690034719)) (node (lf 3359035) (lf 7674638242969750470664) (lf 3359035) (lf 3359035))) (node (node (lf 10537312397) (lf 128649974677515) (lf 114361557975076) (lf 10537312397)) (node (lf 125907571876035) (lf 8412697181293080428596) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007335) (lf 1117012562409111636) (lf 15504007335) (lf 15504007335)) (node (lf 3514795) (lf 7010456379322219577356) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 1116978478823964700) (lf 972865490374623252) (lf 13221601413)) (node (lf 101166882275464) (lf 8633850931400998748188) (lf 999913478834339920) (lf 101166882275464)) (node (lf 1495237412451287052) (lf 123159932829786) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023543) (lf 765696606900404250) (lf 2023543) (lf 2023543))) (node (node (lf 1695883) (lf 688139) (lf 8191102048734865047574) (lf 1695883)) (node (lf 11879686289) (lf 8634112140179386712092) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 1116998268757901376) (lf 6107619411) (lf 6107619411)) (node (lf 3293463) (lf 6493947543058389352456) (lf 3293463) (lf 3293463))) (node (node (lf 10134634630) (lf 1116998270033264704) (lf 6272640670563140157472) (lf 10134634630)) (node (lf 864796144299262110) (lf 7379535397975390371892) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1144037465621381278) (lf 9150611991234194735176) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3522881) (lf 8191210127429340741640) (lf 3522881) (lf 3522881))) (node (node (lf 14966595743) (lf 136348502523990) (lf 7453250308979743342630) (lf 14966595743)) (node (lf 56630687899719) (lf 8855491096656953032756) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642313) (lf 1008926169741606998) (lf 66528037642313) (lf 66528037642313)) (node (lf 3457387) (lf 972865489837752332) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13490069641) (lf 1035922481624170540) (lf 882806691967041556) (lf 13490069641)) (node (lf 6862972516324592599178) (lf 10469670940) (lf 8191264200311683235902) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 136354743648356) (lf 5302214727) (lf 5302214727)) (node (lf 136905775325369) (lf 999910175803162698) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288604689) (lf 15704612970) (lf 7674728322658879438870) (lf 3288604689)) (node (lf 12550824083) (lf 102266124582956) (lf 12550824083) (lf 12550824083)) (node (lf 15034163400) (lf 9371954901322555981888) (lf 15034163400) (lf 15034163400)) (node (lf 3178785) (lf 7674566185375712411656) (lf 3178785) (lf 3178785))) (node (node (lf 102815008792731) (lf 1117002667811340360) (lf 855771897110446112) (lf 102815008792731)) (node (lf 106115624272048) (lf 8486403092794760036404) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101272225) (lf 1035940071327055948) (lf 15101272225) (lf 15101272225)) (node (lf 3342667) (lf 909801898499457032) (lf 3342667) (lf 3342667))) (node (node (lf 123708011454623) (lf 1117012562409111563) (lf 891803992664358950) (lf 123708011454623)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 16175161519) (lf 1117021358502264918) (lf 16175161519) (lf 16175161519)) (node (lf 3506553) (lf 765688909446594572) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335429) (lf 810733704162213916) (lf 828744804740546580) (lf 1335429)) (node (lf 11476983971) (lf 1117018061242564708) (lf 909820590197129258) (lf 11476983971)) (node (lf 119311039013001) (lf 136352864600136) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129454063665) (lf 8634103170363527299168) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112711552868493) (lf 98965375336500) (lf 891794097059708948) (lf 112711552868493)) (node (lf 3288719403) (lf 9150485866255372320796) (lf 972891882009526342) (lf 3288719403)) (node (lf 62128917192781) (lf 9150485882748046737466) (lf 62128917192781) (lf 62128917192781)) (node (lf 3252619) (lf 6272559592575707807752) (lf 3252619) (lf 3252619))) (node (node (lf 12013707411) (lf 1035930175722176523) (lf 7674566195271317061658) (lf 12013707411)) (node (lf 32439015923739) (lf 1053936877918912556) (lf 32439015923739) (lf 32439015923739)) (node (lf 999919527894007962) (lf 109956934828104) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440941) (lf 972868788104249352) (lf 3440941) (lf 3440941))) (node (node (lf 1279039888305635348) (lf 1144026463994478603) (lf 909818389160312868) (lf 1279039888305635348)) (node (lf 1613893) (lf 1053941275965423668) (lf 1613893) (lf 1613893)) (node (lf 13134604255219359170628) (lf 9150666036628746534988) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3473755) (lf 972858892767887372) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2483101701) (lf 1008892087498440732) (lf 7674539170375017906196) (lf 2483101701)) (node (lf 1324114368627269638) (lf 1117024658312331376) (lf 909834889216999492) (lf 1324114368627269638)) (node (lf 8043708269824413548682) (lf 15704342612) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13651122103079349665842) (lf 9372026978707803340900) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 385031) (lf 12483387450) (lf 7305631311597431685142) (lf 385031)) (node (lf 1450033) (lf 8634058096983858167836) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 8855337980866691924032) (lf 123709085524113) (lf 123709085524113)) (node (lf 3244301) (lf 7010438362724686807048) (lf 3244301) (lf 3244301))) (node (node (lf 46732801122309) (lf 105562445103168) (lf 8191210137324945391642) (lf 46732801122309)) (node (lf 69823350956091) (lf 109963242962996) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825364451407) (lf 8486484168583169130568) (lf 69825364451407) (lf 69825364451407)) (node (lf 3506491) (lf 882806691161735176) (lf 3506491) (lf 3506491))) (node (node (lf 2214846487) (lf 136348502523988) (lf 104460584468516) (lf 2214846487)) (node (lf 125907571875973) (lf 9150566944242804670516) (lf 125907571875973) (lf 125907571875973)) (node (lf 15503777959) (lf 1080987063388209236) (lf 15503777959) (lf 15503777959)) (node (lf 3424613) (lf 7674539165976971395084) (lf 3424613) (lf 3424613)))) (node (node (node (lf 188423) (lf 11543863340) (lf 909808493555646484) (lf 188423)) (node (lf 58827026554915) (lf 810733700471226396) (lf 122058139566174) (lf 58827026554915)) (node (lf 13758980293) (lf 131956025983066) (lf 13758980293) (lf 13758980293)) (node (lf 8523800679) (lf 909815093511405600) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433759) (lf 1138774) (lf 972874286601994262) (lf 1433759)) (node (lf 132503030833297) (lf 8855491083462813499420) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531287650685304900) (lf 1080969471202082880) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3522841) (lf 7453178234893030866952) (lf 3522841) (lf 3522841))) (node (node (lf 2214780937) (lf 109960491597896) (lf 7453232291282698944544) (lf 2214780937)) (node (lf 1144019871287591070) (lf 864790090139303988) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 193520556818512) (lf 9150639012831959007304) (lf 193520556818512) (lf 193520556818512)) (node (lf 3227973) (lf 7674728314962298044424) (lf 3227973) (lf 3227973))) (node (node (lf 12819095703) (lf 1008926172358901850) (lf 882806693175001126) (lf 12819095703)) (node (lf 98530627489893313900199942) (lf 105565599039546) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925227) (lf 1080983764853276758) (lf 1925227) (lf 1925227)) (node (lf 3441009) (lf 891789696731217932) (lf 3441009) (lf 3441009)))) (node (node (node (lf 221195) (lf 1116987274916986924) (lf 118759605043220) (lf 221195)) (node (lf 8633913991695749628042) (lf 139648446742556) (lf 118760007335998) (lf 8633913991695749628042)) (node (lf 14027448519) (lf 139653412798566) (lf 14027448519) (lf 14027448519)) (node (lf 16711876792) (lf 5682227753418909384712) (lf 16711876792) (lf 16711876792))) (node (node (lf 10805715085) (lf 16644104312) (lf 7674737329858134196246) (lf 10805715085)) (node (lf 1387172460461703204) (lf 11543412780) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 136354476007624) (lf 9371972915721065496640) (lf 136354476007624) (lf 136354476007624)) (node (lf 3178789) (lf 765686706262540296) (lf 3178789) (lf 3178789))) (node (node (lf 102815008776339) (lf 112155823800331) (lf 972885282389524512) (lf 102815008776339)) (node (lf 106115221553312) (lf 9371846808334429126708) (lf 106115221553312) (lf 106115221553312)) (node (lf 1859683) (lf 8265123241897275113548) (lf 1859683) (lf 1859683)) (node (lf 3490125) (lf 999917873659625480) (lf 3490125) (lf 3490125))) (node (node (lf 123708011454609) (lf 1026943867054456843) (lf 909818391173873702) (lf 123708011454609)) (node (lf 57729796874311) (lf 119859653066816) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114734799) (lf 1144050653250650198) (lf 17114734799) (lf 17114734799)) (node (lf 3375485) (lf 882806691430170636) (lf 3375485) (lf 3375485)))))) (node (node (node (node (node (lf 286725) (lf 3506557) (lf 855760901994168332) (lf 286725)) (node (lf 1008911880453079184) (lf 1053965467167572064) (lf 909828291207708714) (lf 1008911880453079184)) (node (lf 57729259970569) (lf 131954281152576) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114685647) (lf 9150593986731289870426) (lf 17114685647) (lf 17114685647))) (node (node (lf 1400971) (lf 12080734260) (lf 855765300040679444) (lf 1400971)) (node (lf 26941055082509) (lf 8633941003393546321948) (lf 891820485338775620) (lf 26941055082509)) (node (lf 1695947) (lf 139654620758136) (lf 1695947) (lf 1695947)) (node (lf 210015244697662) (lf 6493884492663606050824) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 14026940553) (lf 864793392365174842) (lf 8191264178321450680342) (lf 14026940553)) (node (lf 12349513906) (lf 9150422824656682041388) (lf 12349513906) (lf 12349513906)) (node (lf 1558297154224275482) (lf 9150666030031676768320) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211559) (lf 936823494652755976) (lf 3211559) (lf 3211559))) (node (node (lf 8043492070650799079562) (lf 1008918475777507404) (lf 972886381901168672) (lf 8043492070650799079562)) (node (lf 6644359235) (lf 8412634130898297126964) (lf 6644359235) (lf 6644359235)) (node (lf 15504023779) (lf 9150593979034708475980) (lf 15504023779) (lf 15504023779)) (node (lf 3375445) (lf 5903624713299868942348) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1597575) (lf 837755301926486044) (lf 972859992816402452) (lf 1597575)) (node (lf 1017911383730471075) (lf 1117019160485757030) (lf 855780693203468336) (lf 1017911383730471075)) (node (lf 972891882211803272) (lf 123158993305676) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 16174948529) (lf 9371981940512506298464) (lf 16174948529) (lf 16174948529))) (node (node (lf 7526974222789667537028) (lf 1026919677798285323) (lf 972891878654083092) (lf 7526974222789667537028)) (node (lf 4228243495) (lf 9150503880653881835548) (lf 999907975907491910) (lf 4228243495)) (node (lf 101553901350691461164236816) (lf 9150566947541339553850) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3449251) (lf 7453151213295266594824) (lf 3449251) (lf 3449251))) (node (node (lf 12013756563) (lf 1116994971498381370) (lf 7453232287984164061210) (lf 12013756563)) (node (lf 105015911276715) (lf 1144008871808516140) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843357) (lf 1053952271081701448) (lf 1843357) (lf 1843357)) (node (lf 3244337) (lf 7453250292487068925960) (lf 3244337) (lf 3244337))) (node (node (lf 10805813403) (lf 123154631229524) (lf 118758664650788) (lf 10805813403)) (node (lf 55531042054213) (lf 1008905279020646452) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369781444) (lf 131948912230484) (lf 15369781444) (lf 15369781444)) (node (lf 3277151) (lf 6272568601973985820684) (lf 3277151) (lf 3277151)))) (node (node (node (lf 2483200005) (lf 1035913685262712860) (lf 6493974571253223391252) (lf 2483200005)) (node (lf 12416589991) (lf 6641602571436743295004) (lf 118760544862278) (lf 12416589991)) (node (lf 1679437) (lf 15033172054) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 9372063008604333998182) (lf 1859763) (lf 1859763))) (node (node (lf 1187979) (lf 13422878792) (lf 765694402843934742) (lf 1187979)) (node (lf 11216124835161333678096) (lf 8855446047466539712540) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8855378520966094717072) (lf 8412634137495366893632) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3211535) (lf 972859992011096072) (lf 3211535) (lf 3211535))) (node (node (lf 98966516703378) (lf 1026926277485690944) (lf 972888580521803802) (lf 98966516703378)) (node (lf 106115691405487) (lf 123157382692916) (lf 106115691405487) (lf 106115691405487)) (node (lf 140202833862815) (lf 8412724213885960978504) (lf 140202833862815) (lf 140202833862815)) (node (lf 3277119) (lf 999900281473581064) (lf 3277119) (lf 3277119))) (node (node (lf 6375596059) (lf 123154362794070) (lf 118760812396580) (lf 6375596059)) (node (lf 1026930679425286276) (lf 9150593965840568942644) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 57731273498697) (lf 1117019159478976596) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211625) (lf 6493974566855176880140) (lf 3211625) (lf 3211625)))) (node (node (node (lf 1368199) (lf 94567328809004) (lf 6494019607249497178132) (lf 1368199)) (node (lf 90068884532267570048622602) (lf 8633886960198017777692) (lf 882809987549134910) (lf 90068884532267570048622602)) (node (lf 14027432077) (lf 128657893703776) (lf 14027432077) (lf 14027432077)) (node (lf 17114783975) (lf 909820591069544490) (lf 17114783975) (lf 17114783975))) (node (node (lf 1140957193) (lf 15033171979) (lf 118759605059606) (lf 1140957193)) (node (lf 8855301943827497320592) (lf 7527082324569524437036) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 47834326425623) (lf 8855419045659984740416) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293467) (lf 6272613635771236352008) (lf 3293467) (lf 3293467))) (node (node (lf 50031738724379) (lf 1026930672914726919) (lf 7453277327278972731424) (lf 50031738724379)) (node (lf 175926223028272) (lf 8633941016587685855284) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321433) (lf 1008918473160163404) (lf 15101321433) (lf 15101321433)) (node (lf 3260743) (lf 7674737322161552801800) (lf 3260743) (lf 3260743))) (node (node (lf 4362346525) (lf 1035947767908483083) (lf 999900283486847014) (lf 4362346525)) (node (lf 127007083520195) (lf 119859250413626) (lf 127007083520195) (lf 127007083520195)) (node (lf 15772442827) (lf 1117015860944044118) (lf 15772442827) (lf 15772442827)) (node (lf 3424627) (lf 7453232280287582666764) (lf 3424627) (lf 3424627))))) (node (node (node (node (lf 548875) (lf 3408255) (lf 7674755338759085572108) (lf 548875)) (node (lf 2885984291) (lf 1117015862219309152) (lf 855777394668585002) (lf 2885984291)) (node (lf 110514274869385) (lf 13422477384) (lf 110514274869385) (lf 110514274869385)) (node (lf 1144046262452797646) (lf 9371972930014716657754) (lf 1144046262452797646) (lf 1144046262452797646))) (node (node (lf 42334217805837) (lf 900818886352863239) (lf 972885281584218132) (lf 42334217805837)) (node (lf 97318390292621) (lf 7527172387765978988572) (lf 936856481612562500) (lf 97318390292621)) (node (lf 1712209) (lf 7527172404258653405242) (lf 1712209) (lf 1712209)) (node (lf 17114783935) (lf 7674476113383164837896) (lf 17114783935) (lf 17114783935))) (node (node (lf 7674638256168252833928) (lf 102263910203450) (lf 6272613645666841002010) (lf 7674638256168252833928)) (node (lf 12953526453) (lf 9150449846254446313516) (lf 12953526453) (lf 12953526453)) (node (lf 14967070923) (lf 8043699260418551283784) (lf 14967070923) (lf 14967070923)) (node (lf 3326247) (lf 6494001586253917896712) (lf 3326247) (lf 3326247))) (node (node (lf 1286173) (lf 1035940071326973963) (lf 8191264183819008819232) (lf 1286173)) (node (lf 15235326147) (lf 9150503893848021368884) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 9150611993433217990732) (lf 15772475619) (lf 15772475619)) (node (lf 3490133) (lf 6493920523659648335884) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1335443) (lf 918820095219302428) (lf 6272586620770541846548) (lf 1335443)) (node (lf 10773348927599370608674) (lf 1144040758518464614) (lf 972888581998198832) (lf 10773348927599370608674)) (node (lf 99740291179273090748661770) (lf 136353133035596) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 958515) (lf 8855473108646722584676) (lf 958515) (lf 958515))) (node (node (lf 139275) (lf 1080962875944468532) (lf 5903651740395191353366) (lf 139275)) (node (lf 1450159) (lf 1053928081825890332) (lf 118760812642378) (lf 1450159)) (node (lf 132506252353743) (lf 9150666026733141884986) (lf 132506252353743) (lf 132506252353743)) (node (lf 3178761) (lf 666607518621007880) (lf 3178761) (lf 3178761))) (node (node (lf 3556941843) (lf 918839882200645639) (lf 7453250302382673575962) (lf 3556941843)) (node (lf 855786745484361882) (lf 8634103141776224976940) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690034775) (lf 1008916274136924232) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424565) (lf 7231916385199915925512) (lf 3424565) (lf 3424565))) (node (node (lf 88521223348365) (lf 126450682986507) (lf 96764002959396) (lf 88521223348365)) (node (lf 97926681115941660810297348) (lf 1116991671688151092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 1026940568519524436) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408225) (lf 5903651734897633214476) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 1053928084040663068) (lf 7305631310497920057364) (lf 10000343173)) (node (lf 12349472934) (lf 774704903586414620) (lf 999910180299456586) (lf 12349472934)) (node (lf 44535388872717) (lf 16107044950) (lf 44535388872717) (lf 44535388872717)) (node (lf 958565) (lf 909801899371872264) (lf 958565) (lf 958565))) (node (node (lf 1695889) (lf 13690830859) (lf 828753600967917590) (lf 1695889)) (node (lf 12953460911) (lf 8634103132980131954716) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 981890277923520576) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 693629111821877256) (lf 3326223) (lf 3326223))) (node (node (lf 10256777031044682629126) (lf 1053947875249963072) (lf 101165807468576) (lf 10256777031044682629126)) (node (lf 140200686117023) (lf 131953475846196) (lf 140200686117023) (lf 140200686117023)) (node (lf 1008928926708908190) (lf 8486529204579442917448) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3408193) (lf 7453340364479616499720) (lf 3408193) (lf 3408193))) (node (node (lf 10805829787) (lf 128649974693899) (lf 122060286967844) (lf 10805829787)) (node (lf 43435608825923) (lf 9150611980239078457396) (lf 43435608825923) (lf 43435608825923)) (node (lf 66528037642341) (lf 1144042956669141076) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359083) (lf 7305631306099873546252) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9740205138888510980100) (lf 1008900880973791243) (lf 828759098391920660) (lf 9740205138888510980100)) (node (lf 129204227498147) (lf 102265050841116) (lf 891817186803892286) (lf 129204227498147)) (node (lf 5436465227) (lf 126459138850916) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264583272) (lf 909831586185822270) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 2214731785) (lf 15301959780) (lf 855766399552307222) (lf 2214731785)) (node (lf 12148170915) (lf 8264952087519248678956) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248672278) (lf 8634085138372831739968) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3473693) (lf 7231844327605877866504) (lf 3473693) (lf 3473693))) (node (node (lf 85232590831888008332066826) (lf 1035937874786959432) (lf 118759605141536) (lf 85232590831888008332066826)) (node (lf 106115691389089) (lf 8043681235024925491252) (lf 106115691389089) (lf 106115691389089)) (node (lf 123710025179297) (lf 1144026463994544204) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244363) (lf 7674755336560062316552) (lf 3244363) (lf 3244363))) (node (node (lf 87046201075363972919820304) (lf 1053962168901124186) (lf 855775195645329446) (lf 87046201075363972919820304)) (node (lf 1035937878814244998) (lf 128655343566906) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175161575) (lf 1053968763756265558) (lf 16175161575) (lf 16175161575)) (node (lf 3424633) (lf 7453250294686092181516) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 999917873928060940) (lf 1106053)) (node (lf 3422871587) (lf 1053967664244621323) (lf 7674755355251759988778) (lf 3422871587)) (node (lf 119311039013061) (lf 126457259802696) (lf 119311039013061) (lf 119311039013061)) (node (lf 1144046262184165550) (lf 9371999951612480929882) (lf 1144046262184165550) (lf 1144046262184165550))) (node (node (lf 81000834017453136398098442) (lf 98965106884660) (lf 7674737328758622568468) (lf 81000834017453136398098442)) (node (lf 11611226252) (lf 8412616103305648078876) (lf 7674755370644922777670) (lf 11611226252)) (node (lf 62128917192783) (lf 8486403096093294919738) (lf 62128917192783) (lf 62128917192783)) (node (lf 3187075) (lf 5682263782215928414216) (lf 3187075) (lf 3187075))) (node (node (lf 5570256915) (lf 981886982677020730) (lf 7231844337501482516506) (lf 5570256915)) (node (lf 136352328261812) (lf 9150503889449974857772) (lf 136352328261812) (lf 136352328261812)) (node (lf 122610245066955) (lf 8633995070778330677320) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260715) (lf 7305658325498614562824) (lf 3260715) (lf 3260715))) (node (node (lf 18143888187405) (lf 1117004866834595916) (lf 118757994070048) (lf 18143888187405)) (node (lf 14161633475) (lf 1008905279020630068) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 9371981929517390020684) (lf 1876069) (lf 1876069)) (node (lf 3359067) (lf 7305577262904345001996) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1089541) (lf 85771235803164) (lf 7231817312605183361044) (lf 1089541)) (node (lf 1324083581831888902) (lf 1144042957273284714) (lf 118759067811888) (lf 1324083581831888902)) (node (lf 129206375243971) (lf 15033172052) (lf 129206375243971) (lf 129206375243971)) (node (lf 811091) (lf 9150639028225121796196) (lf 811091) (lf 811091))) (node (node (lf 90119) (lf 1144013269854748683) (lf 720658406167543830) (lf 90119)) (node (lf 12819226791) (lf 1008892084881113116) (lf 122060287049822) (lf 12819226791)) (node (lf 132506252353741) (lf 900825484362317888) (lf 132506252353741) (lf 132506252353741)) (node (lf 3326217) (lf 6124994647185017716744) (lf 3326217) (lf 3326217))) (node (node (lf 3556941829) (lf 105558753935371) (lf 909828290133966874) (lf 3556941829)) (node (lf 102816283967642) (lf 9372062976718496792620) (lf 102816283967642) (lf 102816283967642)) (node (lf 69825498701911) (lf 1144024264971305032) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391803) (lf 972874285662470152) (lf 3391803) (lf 3391803))) (node (node (lf 720662262378037388) (lf 128652189450324) (lf 122058139484196) (lf 720662262378037388)) (node (lf 125907840311491) (lf 8486484157588052852788) (lf 125907840311491) (lf 125907840311491)) (node (lf 127008828350631) (lf 1144034160575987796) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539297) (lf 7231817308207136849932) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221666949) (lf 1144000075715018763) (lf 720657311219318804) (lf 13221666949)) (node (lf 12349472904) (lf 98966515908636) (lf 114361558171728) (lf 12349472904)) (node (lf 114912724082885) (lf 125358956118106) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523817079) (lf 909811794976522266) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302663) (lf 1138772) (lf 6494019608349008805910) (lf 1302663)) (node (lf 16174686381) (lf 8855473069064303984668) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 1144019866924777536) (lf 14698569923) (lf 14698569923)) (node (lf 3326231) (lf 828747002958528520) (lf 3326231) (lf 3326231))) (node (node (lf 10604437638) (lf 1144019866924613643) (lf 828753601639006240) (lf 10604437638)) (node (lf 1144019871287689390) (lf 9150422829054728552500) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1144036915530023070) (lf 8855473093253559795784) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3547567) (lf 855758702970912776) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 136348770959446) (lf 828759099599880230) (lf 10671579287)) (node (lf 47834057990211) (lf 9150639001836842729524) (lf 47834057990211) (lf 47834057990211)) (node (lf 13282196226605860044900) (lf 1026940568519524438) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506539) (lf 8191075021639542636556) (lf 3506539) (lf 3506539)))) (node (node (node (lf 900799099506311300) (lf 1053936880133685292) (lf 891813891221798932) (lf 900799099506311300)) (node (lf 8633859947400709554314) (lf 119857237147676) (lf 909831585313407038) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 139653278580836) (lf 6375989323) (lf 6375989323)) (node (lf 16712122584) (lf 122060287156318) (lf 16712122584) (lf 16712122584))) (node (node (lf 5436088337) (lf 16107233392) (lf 8191237156723686408214) (lf 5436088337)) (node (lf 837768498751226002) (lf 105564659515436) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 16644833497) (lf 8634103152771341254720) (lf 16644833497) (lf 16644833497)) (node (lf 3211553) (lf 972865489569316872) (lf 3211553) (lf 3211553))) (node (node (lf 102814874558611) (lf 1117002668079775816) (lf 7305793446681575456800) (lf 102814874558611)) (node (lf 106115624272032) (lf 8633977045384704884788) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101206689) (lf 1053954470104973388) (lf 15101206689) (lf 15101206689)) (node (lf 3375437) (lf 972891877848776712) (lf 3375437) (lf 3375437))) (node (node (lf 106113677893777) (lf 1117012563684425818) (lf 7674755353052736733222) (lf 106113677893777)) (node (lf 44535120453701) (lf 112163071557696) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114734823) (lf 1144042956669141078) (lf 17114734823) (lf 17114734823)) (node (lf 3539321) (lf 7453277316283856453644) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597573) (lf 10470088732) (lf 7231799298206673846292) (lf 1597573)) (node (lf 12013854883) (lf 1144039659006836836) (lf 909828291610361904) (lf 12013854883)) (node (lf 972891882211819716) (lf 139651399532616) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 202317723664464) (lf 8855464099248444571744) (lf 202317723664464) (lf 202317723664464))) (node (node (lf 95118293049477) (lf 981883680853491723) (lf 7674755343157132083220) (lf 95118293049477)) (node (lf 3288719399) (lf 918820091528314908) (lf 8191291226307494019142) (lf 3288719399)) (node (lf 62128917192777) (lf 9150503897146556252218) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293443) (lf 828743704423596040) (lf 3293443) (lf 3293443))) (node (node (lf 14161191059) (lf 1035930178205564986) (lf 972865490777276442) (lf 14161191059)) (node (lf 1414164371814629418) (lf 1116987273641623596) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843419) (lf 981894675970031688) (lf 1843419) (lf 1843419)) (node (lf 3457325) (lf 8191102041038283653128) (lf 3457325) (lf 3457325))) (node (node (lf 1279039888305635340) (lf 5772050443) (lf 936839987327189028) (lf 1279039888305635340)) (node (lf 42336097181763) (lf 1080962874132299828) (lf 42336097181763) (lf 42336097181763)) (node (lf 13134604255219359170596) (lf 9372062994310682837068) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3490139) (lf 8191020978444014092300) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4630585349) (lf 1008892084880637963) (lf 972862191839690772) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1144046255204073483) (lf 936856486981271620) (lf 10847144907794593103878)) (node (lf 8634004080183119200394) (lf 16107044948) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023651) (lf 9372063007504822370404) (lf 2023651) (lf 2023651))) (node (node (lf 385055) (lf 12886007872) (lf 7453205264187376533526) (lf 385055)) (node (lf 62126769446957) (lf 9150566931048665137180) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178546321) (lf 9371846814931498893376) (lf 132505178546321) (lf 132505178546321)) (node (lf 3260685) (lf 7231799291609604079624) (lf 3260685) (lf 3260685))) (node (node (lf 99516339626131) (lf 981890277923356683) (lf 7453367395972985421850) (lf 99516339626131)) (node (lf 11732417495893935505438) (lf 112162266251316) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 105785658228184424664121374) (lf 8634058121173113978952) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522875) (lf 891813890416492552) (lf 3522875) (lf 3522875))) (node (node (lf 4228128799) (lf 136347495596043) (lf 909835981346619428) (lf 4228128799)) (node (lf 125907840311429) (lf 9371927873127721943092) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805189808295) (lf 1117015860944044116) (lf 135805189808295) (lf 135805189808295)) (node (lf 3457381) (lf 972862191302819852) (lf 3457381) (lf 3457381)))) (node (node (node (lf 319495) (lf 837764098019508268) (lf 936830091722522644) (lf 319495)) (node (lf 58827831894059) (lf 810733700605444124) (lf 7305793463174249873470) (lf 58827831894059)) (node (lf 112713566560397) (lf 136354072559706) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800663) (lf 118757994176544) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695903) (lf 14630838362) (lf 855785094336987158) (lf 1695903)) (node (lf 12953460881) (lf 9150638988642703196188) (lf 12953460881) (lf 12953460881)) (node (lf 1531287650685304852) (lf 1116998268757917760) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3162395) (lf 7674539163777948139528) (lf 3162395) (lf 3162395))) (node (node (lf 2214764553) (lf 109960223178824) (lf 972868789714862112) (lf 2214764553)) (node (lf 1144019321196232862) (lf 864790090273521716) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 193520556818464) (lf 9371999941716876279880) (lf 193520556818464) (lf 193520556818464)) (node (lf 3342661) (lf 972885280778911752) (lf 3342661) (lf 3342661))) (node (node (lf 14966579351) (lf 1008926169741606923) (lf 891813892429758502) (lf 14966579351)) (node (lf 98531217785703672605851654) (lf 109963645616186) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 199018786078794) (lf 1117012562409111638) (lf 199018786078794) (lf 199018786078794)) (node (lf 3457393) (lf 909804095509135372) (lf 3457393) (lf 3457393)))) (node (node (node (lf 352267) (lf 1144008871808172043) (lf 999900282278887444) (lf 352267)) (node (lf 1417261) (lf 9150422815860589019164) (lf 999903577860980798) (lf 1417261)) (node (lf 14966989007) (lf 131957099724906) (lf 14966989007) (lf 14966989007)) (node (lf 3113076) (lf 5903588682303826657288) (lf 3113076) (lf 3113076))) (node (node (lf 11879456909) (lf 16644137080) (lf 972886381230080022) (lf 11879456909)) (node (lf 1387172460461703188) (lf 11543429164) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1794139) (lf 8634112159970596012096) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 792708304429416456) (lf 3195173) (lf 3195173))) (node (node (lf 120407194820755) (lf 112159514853452) (lf 8191237162221244547104) (lf 120407194820755)) (node (lf 1597507) (lf 918833285667848244) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 8634058123372137234508) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 118756383457288) (lf 3178833) (lf 3178833))) (node (node (lf 864779649745649808) (lf 1026943869671735392) (lf 118758396723238) (lf 864779649745649808)) (node (lf 44535120453641) (lf 123158187999296) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114734767) (lf 8412724223781565628506) (lf 17114734767) (lf 17114734767)) (node (lf 3391869) (lf 909828289194442764) (lf 3391869) (lf 3391869)))))))
set_option maxRecDepth 524288 in
private def p34585 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x511602d80c50d8a1fe4357806f000e4e0216ec2dd01c5510e0848200a8830dcc0ff444581121112a1dc1c500fa50eaa1fc363150150f623f8556a87704549ce543980720252a1bc0f108ea509aa19c46f00b60e14a19543580b650ce1ff83dea86303c423c85af284d50be3bf84a28d9f1b3c062542d818a1b143fc86af00dd507e06580d1283d50ae2ad92eea8534f343c1542788021a7602d869ca84b1b14062542385c20de29c0d38104715066a0c80c48fcb20043f2863ca8430c6c19f541f88ca029aa0ec363058d506e2ad84a4a7374e6c11e54198d961d1e3ec8746a71f0054062938f0d31505e3d48718a82b0464a085413855e1862a08c06503be054a3aec7e90eb9503e08c93da8ed71d2c3b5540d8e92502e3d486e68ecb1d9406254098d8e03129c8c31b018a4e440b652ef818a129497786c484c70c6c131540789aa14bc28354058a5e388aa01c07f04c54fd632693f4a8030cf41b353ff818a14c40f74737901e200439b53fd8fb21c5a361c7850e961b0a9fdc09127f31c643d486c0a7ef1fbc3a84aaf955e2e7409a8a66955f04cc09c8aae8cdf19bc3ffc67f0fda20043ff46ab8d561e3a9fac6570cdd4fce407879990021e623f7c7f10fdd4fc636680c4a7df1e4c3da88148f1320043c453ed85d60bfa991c1010c511c46388932305814fae10a93bda77a4dfa9f4c2eb05fb194c17e53e78cbe14dc34453e583b20d7a9f1c4170c514afe95f867ea7c303f49bc53df8902038a9eec0fb0d414f6e03281dd02a14f661b7810303fd4f5e13293d5818a4e3c38953d38ff21c429e8c0c527364dfa9e7c7e90e114f363f486b2a73b0174062939d029d1cd64068734a797042c9e4c579040d4f1e38993a305854f16027931c8d771fec35d537ba6f60b0a96ac63d0cfe4b543f153c390161a229e0d3130b3d4efe03f805f042a4ebc9dec26527771c1c9dcc7fb0e254e6e9cd8708a76f017c9d753998376064c06280930ecb1b143fc86b88d43020c02680a48d2f1c1438686970d421abc3b493988d931b24062469d818a1b1436486970d3a1abc3b29399a73201ba9dac0c507be1b249d9c7e90ec94ec638687a90ed14ebe10a8238a75b07749d5c06502ad4ea60d781fea74f0e1427583e2a74b024416086bb27471fec39253a1811211ec071539f8fd21b429cec6d127371fa436447298d421ca29ccc00907bd4de604181af26f14e5e3ec86e4a64b4c94160538ba7161c129cac7f90e094e4e3fd86e08ec31fe43b053918dc24e3e3fd86c6831302140c4538d82320542369c6d30fb21c2a9c5c7f90d5d4c36044930ca7131a8438653878b024e162ef86ad8d5a1f3a9c1c80f0fa320043e853818e1a031435086cc831b02140c6537f842a08da0c6c12103194df6160937b818a1c8c3fc86c4a6f3014c0524813819a0d7a3efc8130c421aa635487dea6ef19749bac80b0d0d4b2e042818c86b3195c965435786b203741ab5353a6a61cd29b9c21f0442192a9b8d3630ab94dbe331936d862a19e2355c6ab0fe94dae0f4855ea6d319642e6866ca6cf059c0ce52dd8cae1a22352c6a50ffe4b72396c8010e59200e40192dca6cb0af41b353578ca2134426f45618cfe15849ab87fe9017202c356c6ad0ffb1ff433f5363a6961eba9b0c55f0ca213443d8934509bd4d7e3d986ab0ea60da23c5c1ed06d11a9e3c586a726bb200c33f535b8aba4d663c4935790021eba9aac1eb06d14d4e406872aa6230bfc397c67f26221cba9a8c1eb269f0da49a6c74f26971a943ff867ea693193433847e78fce18f29a3c6ed268b1fc43c547978f2e2034375534382160df29a0c79f0f6a1cf299fc787267b20343cb533b86660cd41798276a6731bb499bc7f10e5d4cd601780310b294cce11282b504ed4cc61598274899b0ac413b44c38986033c266532f8ca2134426e532d803600c41e1532b86960cca994c525040608040e98374a5d70e449754d938112120c1c884449b1b0c3c1834d8b9b1636342e185cf1b2936366ce85c51b25362e6c78d8d0b92362a993cf7707fa3da2992c70526471fe439153218196033c2a7531f819e037c10043eb80d20faa98ec063020601da98dc76726331f64369531785da0c1a98ac0d501b600d2989c67f0f7a4c463f88802a61f01a424183eaa61b1214222530b8cc61532984c0690cee19941f9530780c6042c20e8076a60b040c0e881fea60718a41579301891a038a97fc11f09b54bf623f92fb83aa153a97cc10303a2080297bc10300c6106c03b47a18ff21e82104c1190289080e10480cb04054bd6278867c8cf7198c33d52f38ae24bc623f84caa5df1fe43bf52ed855e185a975c089090610f22a8c1d50ad60802205c47d00d2102c1c483ec8a9b154406f854ca5c311f497052e983aa15c423f8552a5cf018c23e841307d94b960318107083201da971c47d08260faa970c41309954b7e33f83670ffe20043a752bf90061a9c39787ff0d4a1fb495f52dd8c9a19fa96dc42b25b3141496bc67f0f2e4b5640687fc84f30ad413c52d3843a09d2968c42b0bc54b3e3f687bb90021eea966c42b0a1512f62de92bc895712ac25e80e2a59719bc964c6870fd71fac963c80d10154b16326865b0ce14b0e0948186a583193495fc6710c6a0bf295ec21d0562091295dc52f09aa1412336c64d0cd94ae624d849f1b0d) (ReplayFast.packedGroup 6 0x105490e91a3242e484c106847128e114e6026853901f2485c98392188a73045403e805f26f2487438687050f521fe436686d50dce1c8c062814f08da4dfc0c7816f09fe14e490d92190ade4bea9bfc04d00c603ec03b80830d42029c13f82c105860d8430e82030962485a9bcc05f28ba468a97ec2a117de085403f805f26fe1c243f4871504ca0a048904bef842a01fc150831b04d21c543f4870900be0a849bf432f809a449c19780f901ea47dc8ae930723f11d062b892fc865f434408a81c523aa0c6c03f82a1065e1b960c7816d0dca1f6438b93ba865f013403180fb00ee020c15086a1014e4fac13f87130ff61c9416082c306c20d8c8ae820323fa12c430e91f6847f08fc19791eb244644ec9058f4f21d2017c14f807d042a03c40e1815d02b645c4939908301fa06bc9bc867104fe49d413287130ff61b1c3929465058249c41b0857904051b1603e8740865f08fc19791d923aa3c6489390d100fe0c6c0e2811517de05cc0b686c52735399e340854c8d8b063c03f82a101fa4fac3628e6723f51b1638987fb0e861b1c36253eb80fe4eee134820f23392fbe18d807f05422fba9cdc15d22b9399e33891f898d331a49ce814f0a7a1b54a40834498d314ec29c941906892fbe37287d90e2e099c0ae815b04fe45749f09062865f0cbc11f4be780fa063c0d7816d0226408a24ac57909950cbe153805f065e3b7489790b300fe08540ae937f22361c240ad87e920761c549f0827f04c90cbe153805f00fa125490090d91e4e0574078916501fa481c0ad921920d606bc338832f17de2f762ba82028ce307542b78200865f19c419747458c7e17b2362c0f100b60a8406294650a7a47dc1a083610923080c1cfc57923f108fe1cf8bdd073e124403e81c5047e47648ea8f1921a23f9c150831b00b603c408a80390506099c38a87130e321fa43fd87a90da21d0c360814f28420d14048815d0a760d840c7915d23f247ec1e7c56f040508fe0e2807d00be0a9c1e78f332402436c7fb831b042a0454073803904d21c5438987e90ff61a6c38486c7002a08fc062837f07b216b4236922b07e701a41f943cf854e017c03e83cf092b0c6c10a82690e2a1fa4384937e879f13fc86c8f271fde0574078916524322fbc5f381c5054e03c490c920702ba459401c805f00fa486c1e784950af21a4c90b866328ca0c5c36282f90ff2468c37e820d050e08b224ad21b0e8a0a9c02f81c500fa080c0c78495287611b4298847908e6319c90992170be2042c20884ca892b14e429780c518ce1b142f887f918d21ae415f8090879f03c424a81c5054e48640ae916500be01f41e789010af2485ca3284730d8a50ec9cd87f909d616b4357921300de0fd420283ef071248425f7c4ff06c21d1490d8be783aa15bc3a4c48d0a9d1d1608a82a700be071403e849506861d143a487e90f521b44366814f0a72031224ac2a70a7a14eca1d43cf854e0f3ca1d853d0a6231b21e7c53b0a5e31b21cfd1eb244644ec9058f4f21d2400c02f829f00fa085407881c3022a00e41418265277e1c5438987190b5a1fa43fd87a90d361acc36387250d82005403780c5058602541cf83cf092a4984934840b24e112462488bdda24e44d47dd912f00be0a9c03d828327d51246a3f807d038a520c0e2807d054e124490090db0636085408a874182e61b7e9fe826889230a9c02f81c509220d8436f80f128fa2fbc7f7815d007245940ad92190ce21234370868106861d143a087e90ff21acc384872300de08f416385cb24391b862b781d50aa91a0e98f85548ce30cd483592191cce486c3708be7061e0c545a28c5f27da1ccc3ab87f70d06318434986550ce11a0e34186708dc3147426c85750362051c18884f68dbf071403e8f271d860c6ca108115281a05ca248c2a7038a01f419784910dbe51f45f7811502ba45940ea92190ade080c103818f019e05bc2aa86e10d021fec3a183428dbf3c9c18d833517b91246153805f038a01f41b18bef022a4eec7938fef22ca03c401c81d5243215bc1018207031e042c0b792170dc61b8436f87e90ff61fe435986c70d7201bc062849101254eee153805f038a01f418d940a97df0a9c02f807d21b23eac18d937f05064eec133432f865e2fbc62d85ed0c7e1a4aa41d1d923aa43447f382a106360454141817304ce4ff69fe86e4a8ff44dc91c947f23c152063d48748a8fb0a9c02f81c5284251f49bf547f854e017c0e2807d240e438c18d811528174dfc0b9940b0e1951f638487e90e892fbe28e86410d250cbe19785ed066a191428e8be717fa0cf4630432f98b6320c602851d067a19241978bee8eeb1d2c3ba547b8ff21b7a992d37f04b64c92a3cc07b01d60a1c0218090a8ef1fa43fd87010e121c94118823928eb170c161547380620f22a38c5af270151be0e88150a8db074407153b587fa4ed29ead3d504d109e60438278a5cb0144972546b856a1862281c50325a951a614380eb26f9519e02f8238a8cb03e423980c48d971b2c062546380be4e6aa30c10d08fa038aa2fc47f01c51d963b28094a8bb083411b545b859e038aa2cc2d101c5515e3b086aea8ab4e4c3b15453831e07faa28c27f0581513e062876d0d8d4e6e9cd80c4a89b0a8c9bf5449821a5122a25c7630edb1fec3b65449810e0aa4071444181121102a23c0ff01c5)) (q (ReplayFast.packedGroup 6 0x2140c34185810a06120c5c08503150fbe03483ee87e301a41f846f78cca19da36ac391261d1b4602892f68d9b019c95e46c7809a0cbe0d786f684cf18748fb82bb27bd08fe031823988da055615d80e2818b08fc0aa91eb244644ec905829f00fa0854372917101ea1b443729171018a3d3c0af81192105055e3888264818b013407d92230dca45c407a913b0376482c10a807d053e017c03280772756077c93a80c50d8e1fec38986cd04c90316062946508f249c4209926882ab08fc0ab823902aa44d48ec92011fee01f40e282a70636085413487190f521b9c19786a10da9055615086e502aa449c7dd912f223601ec141821526fd055613381550e3e3c9a0aac2a100ca08549bc815484cf01f415091d51e3245747f3831b01e2064c01c828304cd4df60e892f980ca4e3211cc23f047244d48ec920100fa071418d82a7042a09a438c87a90dce054436ad1670daa046483846d580fa044c0c8816c82a301940e881510036044436a423982ae08fc11c8f270dca1c7e8b2815f20d6046608c870980ca0552359c7e10e3d08e60ab823f25f201949cd82391dba446c0af937d207508e603286b326fa08e2359c2a100fe085418d82690e261fec36387150fd21c24359869b038a017c08986df03223bcc078803b018a4ebc00a806f08da16b41bf83d107ea0fb48c14239854201fc10a831b04d21c4c3fd87430e4a1b1c38a87e90e12071402f80651d4e41440788363018a4ebca0e834108da16b430d86810c2e033406e823902a14e6e0328f1922ba057c831937d8232055236ac0fd01061b7c0c786d4a5f31b9411f46f781fa020c36ac0a70a4a080211cc11100360c6c03f82a1010609a436f8713031e1fec052872528a1055e11f8239226a4764900807d038a0c6c153821504d21c643d486e702ae3fdc19786a122ce03a40c992f9050a46aa350c06528dd0cbe03e8111023205b40ca907082af4804153807d042a0c6c13487130ff61b1c38a87e90e1207141979167009a03ec02f806500ee4ebc91985af2456104c91680f7018a11cc91881df02ad0cbe03281d10daa05440c781110dbd08e611f82a1065e1bdc897807d038a1b948b280f506c608e47f7819326fa00dc350537d9fde44bc03e805f00ca4df408c81510196077c03b921b234614e4a34537d9fde41ac0209165225e064c07a807d0d434e9414391a2847345941b1912f038a0a8402680fb22ca03d4897807d00be019403b91a3243a083411c811902a2077c90d8539270216bc9098415243114e62398479242e104c90943d981f614e211cc04d00ca468c106921d01f601dc041916501ea44bc03e906b0226011c11c827f0d4214a4054423980be0b049be87270fd21a6c3808709002a08c411c83d90b36484c207921097df017c38a94770e251bde150807f042a1b9437b8bef1f76446c141937f84ca1c4c3fd872523914de608881190dbe4bf697e819303223e6297ecfd1032a41425f7c2150e0a0a8403f831b04d21c4c3fd87250e2a1fa438091c91fa203ac97c819517de013c82852f980fe0c6c13487190f521b0436f80050121472615092f897df063c7e8819520a204640a182f922a2010c11646f78dee085403f82a122420a045f782648def085403f82a1038a0c6c13487190f521b9c97e86df02e2044438987fb0dee1b1c10a807f00be0a840328bef02a20a040ef9151239203d41b193fea5fb03ec10a818f0d4209fc5f752f981ea0d8c1604bef8e261fec39287150fd21c2402680fb00be0a84032807704722fbc07c80f523164b8e8c884130b5e460a5f7c2a105820b0c1b191910b5e18748c1841323151c3613287130e321fec3d487250d820b04048836128a51c1614182811fbd1b9603281d102ad1b7e03f81c506361b7c0b646d5820614e614886a0865f0a848ea9127038a0c6c197915d06c603d418d82a100fe467410782810e2209a21ebd3a30e250cbe03f806503a20544014801b02220464831832f1fce03ac1418041032a099e9fd8266865f040c19792f90a4a029a197c07f0dc908fe11f832f23d6488c89d920b053e01f410a83d722e203d429c86d1a0060a0c0c982650e321ea43608091008646e229cc6cd009a03ec14f8063277e01dc93984150a7249da366c28123710f5e03e83d7200646e414f807d042a0a0c13287130ff61c9438a87e90e0203ac02193bf058608c42e1927687af040c14f8063009a0f5c8dc807724ee03e41409271277e104c29cc5af24d10f5e0268103042a0a7c03191b900ee49dc14093bf0b5e0994934871308261fec93887250c3a0b0a197c32f226a476490090db00fa071418d811500be0a9c10a82690d8a1c5438987190fd21fec3d486d10e861b9c0a79421068a05b41b081e70a76063c8b39231020607540ff432f85420cbc29c8bef225e43647f7807d038a04548d180eb00be018c1068287008608dc38687050f521fe4366869f0d821b5439180c5002a02540a782c306fe0f5c249921325c6485a5f7c21500fe017c1508bef1f760a0c9de45398542475489390d11fce01fc0e2831b00ba0454075828304ce1c4c38c87fb0f521b1c39286e7018a05b40c78193032a45748318103278a0b041b081ff03aa47eca32847923ee104c8f9432f8542018c07d804d065e017c97e912f21b201f40e280770a72459407a9219083a) (ReplayFast.packedGroup 6 0x42faa3bc6910aad4ff60b693fd04d151c68c5946588e61a448c753fb847e03149fd9465236550ee9e6806ea777070ca0490a108e615bc851533189160e241f64e6b83a60dbc727c2070e0b149c0ff4267847e085403f80c5067639ac1338e5d1fa20a0c07593ba84cf099c07c80eb1d1a403c9729009042a0a743828fdf04ca012c38a87010462166c80a4267842a01fc19d82671d1a393ca1d426786764cc41335439a55a1f52998c103042a0a749618705031e0994a0b86c1239600dc04894651fbd472ea1c80769cd708fc14e8e6b1de603ec026807707ea472c05a80f923164b9420991792322460c1c092e38b5e4cc49db51cb81f608548a8919105021f549e392e30c3a462a735c23f018a39ac07c91cb1ede3d0407e81d306de51be10394698af23dc28e5d1cb01894ab692885af2485472e12791cb01fa074c1b78207009a01dc03180f901061f5495684b1052202a2956d2ad0b5e50d494b4e6b847e39ac7829465842a0a7414082650e2a4efe9e782369cd70314735823ea55f085403f924b24a2438c0e1924d082a490c2d791c588e22032735c24f01fa013403b81d3042a0a741b792c3238a081c0d787d504ca4f1c7358715277e011c3808bef045a0be418b84f1255d51862d7945d87020f7a971c04d25c601daa28c577040d513672e8fd128770a0c9dd5439842a1c149e3829d04ca1f549df91f1202a2fbc30e804b201e4b948045437897618a2a1ac2bb2863122c071542583a65086293820684cf0854133807f0e4a055c1418fdea83f12cc31453c7853a4f1c132541d97de4642a0dc529015150663bf84a0a81b1a442aa53fb86de4feaa05c69127ff0aec1ae53fb81fa074c0d981fea7db4c4c2d051cb84fe06cc9ee51c5809a03f413f80a9088e0a040e98215053a0dbc8e5820700ee15dc2ac83f5238a18742538781277209a49f5c31927b30aec1aa53bfa39618742d791c5082646fa735d0a50c3a16bc84f84132129099e1b48e6b269908fe133915d018a08fc78c815f20c6503c0ae90d0a3fb10248fe423f84ce457407a829d018a08fc7f38283032646748f8c043041e399604893f904c908fe8ae804d01f603d40dd80771cca08fc831472580fe0a041078156847f03ec041829d00fe503c8ce91fd21a20a04107805d04ca4ee43929409058608fc30e81e123ee47ec209847923e5399607a829d233a47f4140820f008e099438a93b90e021c9411882c30b3647c2133c0c504ce3f9c19d8e6523394ef60858200a3e318748f84e6581d60a0c0f28e6500fe083c9ddd34f02ad4ebe3aa8368871f0e3c1c6864a8d8f071c3ab426784ce3c6406281d30d8e0cbc83146c783a6056c9d590d084cf03140e986c704ce418a9d3c7010e29099e03180fd0106074c14e919d23fa0a04107804704ce099438a93b90e021c9411882c30b3603e48f8d1f125ca47da9d2c19526fd4e8e3d9855ca65303ac021828726514e6e08584c4a7031df43f1470b89a60e8c26e469f87ea0fc21e9c05f046e1c2c9c493190d6a4fc40a7846d00de1a7c1fa83d306fe4e029ccc3f509f54e362b78579243611cc90b538187d6484a197c053065d1d0e13493b90e854dfe08986dea66708f4998d3b107bd31a60e68c68a64b017c9924157853a055a994c07b27491d9603d8764901b017c9c0480981d24e62403c081286d201614f94308d2f018434b46df854a1b7a131c07f04c52006239941a8ff70a84a0e47f9854e50ea3f8c477274d1fa629493288fcf01a4a3047e188e250d23ecc07b28711f5615193be80df016c03745a18c9e16820b6c07d02d908de02f8236812b01ec04a426580fe09920b7c07d02dd05ce03e817287bf01841ef409180f60242217c081085d0f7603083dc87c701841f143e180c20f820b8c07d02e108ee02f823a847b017c11e414f80ba053a216c081085910c60408430812701ec049409780f6025a3e7c49d08a10c06329830085ff194c17f43038ca60c0a271c65109c5138632884e089bf194426f426980fe09a2219c081086519ce326867289bb194426e459d8c9e16722cfc64f0b3d1f263f887e68db71fc436d47bd8fe21ef23bcc8010ef11c6e400871a8d371fa434d47b58fd21f22380c7e90e011d5e3fc94248d2b1fe434a47558eae1d5239fc7570e7d1cce3ab87328e431d5c39046f38eae1bca36ec7570db91ece3da87b28f3f1ed43cf47938f6a1e4a3c7c7b50f1d1df63da877c8de31ed437847cd8fc21f523bdc7e10ef51efe3f087be8c7b203431e47cb901a1f3a3a5c74b0f991eae3a587aa8f0b1d2c3c2475f8e961d7a3d4c7a90f951c0e3d487028f4f1f643d346f98fb21be234cc7fb0d311d6e3fd875a8dff1fec37f467f901219fa3f1c8070cfd1a8e402867e8c7b1f8c31e40158d46005234fc69f00291a6e34d80148d331a6400a46958d2a0052987c31b038a0a9419f52f7856617c41a5827ca5e7017ca2652e180aa507a969c65327d94b0e0e993d8a57b021c99944cd810e1332911c08726611c7e08392e08e33042c979443d811210f2056c083015902a604180a8897b019c25e443f811210fa221c08908850916033824484fb021c13e4275810e09d213bc08704ed1c4e04392d284f7021c13d43ed80d20fb203bc06300ed029e04180a6814b020c05240ab810602aa0a9c06502a51c4604292c2830f))) (q (q (ReplayFast.packedGroup 6 0x50be9e38edca8370dcc89b53c7849a44da9d8d239042a1b7c0899078a74f0a8c12691b324a248f42cd804b23e14e3616993dca6030194a365243838a070c8745231838a06ec8b8522f8afe1682916c0e1098948ae1b0930ea43f0c6c0e2816ca43b0dc40e981fe812f025c8f052018692038a249c1e1092547c61078265274e08c28ecc145029a047418351c58c2e18548b3c58f0bd9436e1c083dca0e317cc0714097849a00de01b8097243d399623c880c9cc3054c01883ea812f00dc04b920697df0e3c1e3470da8ce004c1ef40c5891a0312249c2bb26010f6624483f087a316242f6423fa7620f820abc58f0b81025e01b9137047e085414f83d105060994a0b86c101d601fc02f803702ae06ec0c9870d27e22fbc04b80451e8248f4972924b09264f1a1e8c037226e00dc1ec8ffe8473085403f924d082a10749569243238a492a062c69127f500de0628239006e476490083d11fee4764151913522ce064c07491ab0a730a148f843d1a40244d403e8ff706de14e479980e700723984838940f21b6070c08a922f0362074c10a82a300be080c0ff85790ade0334067922d246251f423986af0d922034037869b0b5a0fd41e8837f07da48aa730c1d302b64eac86d4bef8072039c732453986de074c0819421258500de11c80c5047e14e401b80f5225e085414f8fbb05060994890804317de452a01bc0371cc2057c0ae906b281e4362730c29f042a398401c870c9cc3057c7cc940f02ba3eaa01bc0f5006e3fbc0c98e610086468a8e5c44f0125398614f921d2346083414380910d7a1b0438093cf0e5208c4a3a9466806f4e3407a829f006e3a34141819323e23c1201bc005006e08540dd807d01ea0a7c02f91cb0506064c02282652772502407a8283042a0a7c13294170d82025c8f893c7092611443bd8e610d454e3610a829f0e1a3a349c693ad1f554e3614f82150e1a05647cc804f022a472e7ef8215037603d414f872506c2079c9fe91cb0632486e06680cb06a91c3607a81930506399229cc23f053e08e40628539225e3eec88d8215050603ac0e982650e2a505c9e686c124363b7401c806f0fb24f1c24d870d0216451290dd2c32242063c8f84539847e0a7c02f8239018a055c7f7916501d6074c29c8f2728360dbc0e9807d038648649e58fef0072485c90d87570d5e50d4037521b83a611b49c68473281a486aa0dd3ab21b114e6075829f2586468c0c7820d050e010c04886bd0d821c049e787290462519c16185c3243908fe893823f23a908e606282390a723ccca0d942f22cd513623e83eaa85f057c0ae9071281e436aa0dd3eb285e436c0ad90708a7308e406285391e4e506c835942f289a4592a3fc05324655136a07815d21b150d6204921ca85f074c197541ba836057c8b2541ba7d6056c86c53eb83a64eaa919c101036a119c053522980660f1229cc239018a14e41ec8edd02be40eca07815d216514e611c80c502ae3b7488d81d3065e40ec9d5815b216508e611c853923b24804151804d01f601dc97283f5082648a491991ab2456166c02585af07021f549db827f0e0e02a43ad8447075914e611c804d01f614e403b841d243114e611c804d01f614e41ec80770826452c8909143050248462d787d48a7308fc8934239818a14e48ec922d0106018c07d8239226a01f490082a3042a017c026807707ea48cc9f59167037603dca0d827f0152111c406875724221dfc0f084a10ab648c211cc47304720784918541b8546085402f82650faa4ee4908940903c211cc91853eba4020a8c10a913503a60dbc96181af031e4eac83890db0226070c9f593fca42713ac0a752118b5e50d49154539818a506c8ea921701f244bc03e829f00be013407d8063010601dc1fa921d23461874908827f0152111c909916503764efc29c823903c2486a9dfc757285d484e106861d01f20a7c0e9836f040e156425393bf0f054846106829f05861c9c38093cf28ce16bc909840f2422012c2cd8230a8370f648939145042a03e48a591210c3a506a9fdc2bb0c2d05560aa944c87b3031411f815727f60f64128544da7e2505c132827f036a02920aac46d08e611c47b98f6503c201a40aa43d9836a0f62a0dc281278d4fee10a829d27f60994140905d02b24eb486553fb853a1c549a6d3cf042a08da735d41b0149099e1c483f282af08fc10a807f018a0cec13380f127f651349fd8267047e031473580cd021603c410a829d02ae492c7ff8283007209949e38715282e4f34360806f09361f620abd47f03a603c410a829d00fe0cec1b7940f28fa1ae43579483050600e43ec8157278e01bc24d83691ce64d32a41c1d3042a017c8078fab03860454808941d00fe09a438b93b9272e50240b68473031e0f3c809547f842a0a74a418fff050651fc9e98264a907074c10a829d06de51f4a3f8f9902b64eac7d5547f8d5e1ae4078828300721f6404893c700de065424d909ea8fb08549e9946584d2507618c83549cd708fc10a8267018a074c38693fb1cd63ffa386c0f1053a01fc14180390e194fee13380f1047e03149fd947d20a2507406680cb0202462ca0790bf038651941409150a8cb085402f829d00fe09940ab93b906c25024a32835ca83b4fec062823f04ce51f482881b500a603c410a829d014a09fc8a88265007a5072a3ec15b275a) (ReplayFast.packedGroup 6 0x418c15182150dbe04549be90cb9f5614e486550a3854608543a1c3730e8648e27f3c373035e014c8ec47d582123f9c85193b103a21f54927c37128a11f5685193b103a249a408482a3042a017c91c831b038a4f54134846d0e2e4e5c95682af0faa5242851cfe702120dcc85181d3040e15e49d590d1a142056c88250a386e60424151821500be428c0ff924f031e020c86850a3842a06e40e881d52146044c0ad90e9220a1b7c2bc818f0405428e151821500be01fc841902324ee428a927c2af021207fc10387e7031e15e42b8924f212b420c8519095038a11e49ea524f82261b7c9394fe782120a8c7f392af055a0dc40e9820706ba493c7ff803928fa1abc037924b08124942927d3b1055a020ca4d846d0a8a493c1569464a76349a487152af9fce498491c52ad842a0a8c3a1526982b641e27f3c10906e63f9c0e98207055a0a8c9f592692206408c01d947d0d5e5264037526983a6070c0ad909f214215bca32922b88e6428a7f3c2a3042a017c9158fe72106400c0ca90629fcf0dcc084831b04d24ee493494932882063c7f3526980fe056c11c909f031e4eec101522b82124984841815b298a43a25f3d10308e6441a3eac08303fe038c0328be6847304540ad86df2105055604b82a3042a00dc3ea82391dba3bcc9088edd02aa0a8c956923324d105567b7922b1e9e0a8c0aa80ff24d1055615192ad037649a4151821500be01fc0418154a55b014c934d48d1d1948ae0dd821500be4f542398f7324565054761522b842a0a8c18d82690e2e1d1c08a86df03ce4c3a908cef303763a9ca52815927fa529a8f8cfd122a246448c182852421471e8c89183231e16bc732c1c71cc946ce1518215255a48e49db831b29921c1a11cc037049a44dc01b8097049a08e48d9519da02214e48e34239806e025c11c81b5233a08e28d9c2a31ffe45b48d981930a714676027824d23b108e69e381050546093411c92fd24d108e6151804d00ee45b40dd82388fab025c1518215006e04243ea919d227e3b748f892af24554e9e15682e6a55f0a8c10a805f00fe06e40e981d103aa3d3c7618f7324ef0c6c8f5c11518d21b1289fc097006e09349e292e5082644fc0d791eb23f649849d39121050a3eea8f5c109055a0dc40e9820709760b9c13f9438a27f0a8ca57921d1f76448489f914b00860a14a5c519d821208548ce8edd23d6063ca53837103a651ba8f5cf4106e651a4101519da78e04248ce818f049a4ec41b881d328a14676084824d233a07fc10181d32956013405384b100ed46761b8938d29551f5601b8109012e0a8c10a805f23d61f5476e8f6f233a47c4915c1ff031e06bca458e8ca3e30dc47a7874386361d0c91547d5812e0a8c01b93c524ee44848a594af1f76010c14291f10faa166c2d7913f081e450a93bc037049a025c151921d031e06bc934cfff0a7246ca90ed3c5021252bc930921d23f5498615194aca3f70a8c80191b924ee010c14291f10faa166c2d79261081e49a28f5c037012e47ac7a08037012e47ac89b8037012e47ac08491fb255e52ac1b89424a55f00dc04b91eb23f6063c08482a30106013403b92af03a247f4156837106ba526c103846d0a8a493ca3251fda762025a8fdc10923f64874a5551fb82120a8c026938d00ee4c1495751eba3d647de1268edca3d70dcc1cf8109042a017c126919d03fe081c0c794a7055a4eb476181c31ee215bc7b9847328c946760dc81d303aa3d3ca668f72a1a33f9c831d0030a7246e27f3c6df292a044c29c8f98873f3dbc126924a812f025c78c839f22ba057c0ae9063023243421cac3950726192a1cfc0971e3200dc1cf80f301ce47dc7f3919d28fe418a8cec10902b6478486891f906e615460e893c8873f0e7c8f0449180fe0a949ea86cf00261dac1ee439f806e025c78c94cb20c6042402d912706e615447f391fb23ee12440c7919d23d6074c1cf8206a33b0a9429c919c89230dcc24851fb812e3c6401b912700b6532c83185511fce0dcc08491fb03a607fc0c7919d00720a1404886bd279a47f403751fb8aa23f9c1b9810923d646740e282a5041e14e49ea818f08e607fc0ea91fa8aa30dcc08481af275215440ff820323d615dc8ce91fb037247dc10794cd88e64f52a65c15b0dca43429c8c07f054a4e429eac07f054a0c6c9ea54c9a77209a2a57c105009e4f840d782d3295e080aa63d38b28cd53160d99440a987119c0d980a6a9834df47d554bf84fe16b43ea54bd86e64b862bb8202a2f3020c203840122f2460c97087e6a83b063ca0e54bb871e0f0a0a8c21502a152e62cd91f0a96f10441f853a983a64ea2a5ac0e91ffd52ce7ff80e922d952c68b680f7249552be29280a6a95b085418d82690e2a4f3c97954aba4720854a4854a9849a529e7a7937f1d4d529675381911de5528e9c58236847f08fc11d54a1882a01daa4fc24d240d52762398756a93701940ee80e2a933102488454978dca42caa48d4911ffd51060e89440a92b3f7c9d2905ca9273eac9d29022a9234e9483c548f88e6189c8a253fd9d863d04a0794871d4e0c6408993fca91b064ca45c5391e0952262c485a2a90f0774156836d06a952160dd81c3217d520e1b882ad03a60d54350947582460cdaa32c2a3042a01fc02f93f1282e5192927c1c7249d51b610a81c3286b0454a0ed41d27f9)) (q (ReplayFast.packedGroup 6 0x52bc89f8fbb01da4512058c15501620d0489f8f40868300dc04b81550162420c0e992f9073d055605891370162045c0728097006e05541a0924c868b0dc472743418af20d041b881d3040d0d067a09307009a52aa0aac037073e520c08b80b1214600dc0588f41073e05540c791fc82ab4e3498240b1806e47dc058937d006e045c04b80b103a24eb41a040b1873e045c05880e5012e0a8c10a803706e6055489f8ec3022a0d1415681d3283a07fa1a2c115042a3d3c1a286df03aa514a0aac3730fce15e4103820303a605521cfc117006e1b1407b839e8d8b00dc86586c51ee2045c0728097006e42fc05880e5049a0dcc7618f6f022a03b474681af275219c41a246c59ee200dc86581170162039404b82a3042a00dc3628717055a0dc487181d303fe063ca1a47179e820394851804d00ee10548d946c581621e543ea811321e6074c0ea824d068b0a8c10a8f4f1ee60c6c13486c50e2a1c5c9cf8747029e14ec1a250f38f2a044c1b980b101ca0a8c10a834103fe0ab4a0e4f719ee200da865c53922d942fe841837103a607fc0d790a3a49603b47ff50839e8248749e281af24c247ea7b8d24d0fcf09347b847d5849a3b0a3cac24d1d4d14e61268ef28683039410a837303fe05560c794a8822f055429c81172236057c81d815d023242ca08bc53902aa025c01b87d5022e0d043ca940f0546085403f94850fce037c851815d220a441c88490bf101a16bc84150bf88f2420e84190faa1471f9c06f82a3042a01fc8c691c72107104408686270ae6132a3f3d485055a0434151908302ba4414871910706da51f4a3286b908da11e487d86270fce104417384c7010609fc22387d91f55420ea4282ad021a0a8c10a807f22da0db48c69465238e11b43f38411005a189c1f694bf05cd1e56a0a81e10f2a05748828e678d22399a3cad18d0ada11fc0f0940c868300dc04b81550a72045c3ea83410f2a04640f15063807a01ba3cad2f924620434151821500be418c18d93d504d211b4a0b86c10f2a0574882910708f243ec15786270fce104404184c71f56111c01c819301251e5618d82a3042a017c03f90bf23d6463a1a0c539246200dc04b8155022e1f541a081df20c6420c3ca50958c2e055e0ab8614a10705740ef9105042a0a8c18d82690e2a4f3c23f9109276e16b42d794b721f50d0697c847f24620a8c10a9063063609a438b93970e8e1e540ae91050ada399c340834103ce05c427f854e9ccf15b45f3c47f0aa91e5610a82a3063609a438b8747217e0454362918d068a13fc2b68e66822f0a8c10a805f00fe045c1568795019606e40ee81e12106057488190e317ce441c1b693f10eae505c3bf826504fe0b9c30d910908122002841c07f2316432c36493cd22a2464401e840900dd1e5608b87d50f2a4be41569485212a05748718be72105425615690cb21291e563ea9415022e0ab41518215290a1e54851815d2106438a851c2ad212b45b4841c36d28c91e56156879502ba438c1b6869106b91e562369485055a42fca38811522da0db41ad85570632420a08bc7d50232045a34fc69f08e611e494b469fa55611c494d41178faa045c06f92310546085402f82bd20c6078c18d93d50a5a09a438a93cd279e1e540ae910308e243ec9db869f0b5a00fc1f9838921e51a7e15193b700de16b434f4e618062047408f8e5387e631a62d985b90c951e5610a82a3063609a438b87470e2a4e7c8c590bf08e20454362814f261e0d1432f84d509da0dac3aa8794822f4be491882a3042a017c03f906306364f5408b8be7022a05743628c69231d045e10a82a320c60c6c1348717272e48c402f93d50a5a398484a815d03ce394c36f8171022e4b6284ac21505460c6c13487170e8e11b485f81150d8a0d1427f86810aad418e8b8815d21d139861518215063609a438b8747261d1f563a19063275a1d0c151821500be1f5418d82690e2a4f3473080dd03be4254089815f00764e9436f91911fa2063c8bc806ea12b085415187d5063609a438a93cf2462017c9ea846d212a42849db84110b5a0fc2730d2310faa4f54236810d0e860194730815f274a3f4404190a29cc348c43ea93d508da0c6c3a190a1229242542088e60a29315b4a08854f0222420e27f86c4a0c7017c10a82a30e864eb43a192310faa4f5484181df20c6057c865d18b08e6463a841c46d0e860194841815f274a3f4404180ff21470abc071508388da1d0c032906328220abc014944726f1418e915909e8fab420c0af91708e871d0c85f815f20451d0e0ad815d20a114e60aa8097054600dc3a187d52076428c8a2941b0a72042406f81d303a2075489d90b32292418c8a3948f08f215e426584112285428e3ea903b0546506c851913b03a614e2851d41b054614e40ea914908e6418c0e890b2a0c70a8c02f807f03924f4229cc10903fe063c0d78fbb0a7244823eac15b292d1d0e01b810902aa025c15187d521461d0c83181d3040e15e408481d303fe06bc0c7919ca0c700dc04b81550faa1d0c85182a324c249cc2bc8203031e06bc8314743854608541b88742a14700dc04b81550faa428c3ea81d306e20ab4151810903fe063c0d7940f28da432a851d0a30546085402f807f24a206e40ea926124e249d423993f1282e099413f93e120060a148dc525182120a8c0ff818f035e) (q (ReplayFast.packedGroup 6 0x4b5c2834fb3810602148898fb3032e40caa41c2eb262151fe2998506a8fb00a406881529f7b065c0c88fbca8eb134c92154718d4e137281ac64d0cdd3ed681a81971f6951be0c881931f2551b60ca8fd4a8d3015405454658ca64d2aa29c7fd0e6a0c7aa28c223044a192aa23c52f28831e643d7855ea87304342645435810211dc3ab542f854e0734364542981d603d473f542581fe0a3c054541d8cba1a1aa0dc109281b074c071540382124ff60ea80e2a7f315e427a53eb89160fc29f0c5d30b9e355a9eac5c90b9a17146a953d189a6141a9e3c5810b414eee98d80e3010a0cda9d8c44b08923e529d4c6210d521fca9d2d3f30a0d4e7e08580fd1f354e36280842ca6ff0a0c04893f928054df62de8244a6f350a4251531b810e0acc0715307824e4b2a982c6990d614b86107828528054b6606780cd0d2218521ebc29d05820f5ca014265853a083c1408264a55f075c956c12102a5493e241924ea557076419582b306a94a6e3cf88150f3a1f342ef86310d094a5e99b8750a4ef06c41bb527588921572939c787220f4b1c3424a2d8afe167a4f3c4d113cd288629b93e7142b157c501c7b31029279e9f389af89be4d14408484985a60df20a6c3150cf9051e0a6801b028d0b7642482dd0fad21264d782dd8f3e441c37882dd109201f403d81e9033d26be3f1808100fe18ac510864f131e285216ec2dd0a4e280a16ec9af0ca2020403e82dd145a148c4f392d7231549c632987fca4d30cf433f873f06454986159835ca4a30404264524f87220fb2926c65124871a9c26f52398b3a1ef43e943cb8d4e138a1e0c3c1003e0f2a919c101015148c633b922b8c7e169290ec6470b51485e32892d6a4231e743bd8454a4174e0422a46a58d4a1fb48a8520785da0cda8fec7890f7616748fdc63709b9143629d850ca3ef13443c484dca3e30cf419151b9a372178a8f5c6a30f9a179239cc739266e4b4a8eac271066d45e68bc84dea38f07ec1bb51b98f961dda8d9c7890a6e46763d7855ca3230ba417f518f8b1a00d28c5c5330a1145e63c787f5269145c603e80810f2a134c3cd934509bd0c9631d83249443179451051518cae4d228a4c2e106f945163f69348a27f1fbc26f86332691440e0f685648c5f18c42ce42dda20618ba166c2cd05b907e62ff80e283e707e40f980e2a27b0afc14451378d661cea317c62f220f441c50141a182760682883c07d0102147c4f38795135d43a619d83688c5f18bc510808100fe43a4879c7fd0f96178a514c79f0a152896379867e931f16242d249498ca61ff417587350649247613883308c5f18bc42490f3123918be317894900fa020482886ef0dd61bcc3bd933d131e279c285862d0cfd263e290898f21a224762f88a248c5f28a403e80810c5e24741a586930a5a17c4512910713ce1484288850f131e395c884d38121a1441e03e80810a12440e3cf90e90fc543ce03e80810a4614a44d789e7131e1e5486890ed8ef61e72317ca2900fa020403f90ed06460c9419d862f0d261a8c3fe852d0be21dec99e8509144a279c8688521131d43b639f867f21d319444d750e385d60c92868c08100f6420a865c64f0fc542fe040807f0fa928a63318a29216b1934859c65521631ffc9a450a385a60dd2841c49d08a5414603e807b03d6067a811d4071ee31e6c5eec7ef26911f9e23f84c101c51f562c085e48f2b134c285474780be1da49d993890d920034a334743810603f40714717871210341f5471580aa029a388c52508811b7e38881c30dbd1c4638890b1039644f2388c1c9038a073485a46df838e071487646c5870a10042a8c3df28ae01ba29cc1d50216517a1e9c05d09d61fc498d814e868300fc078840700dd09a6150836327e2520419f423984723bcc0738fd0847303bc0748e8c82a301340534117855e189c2408612816314643884097819e03349fd858f0c2901b609382ed030900de01b806d23aa527c793809722ca057c0ae906b0232436204bd207293e3c9c1b98097016203cc073921706823fba058c09701624df486c40b1a93e3c9c897809701623fbc01c8373021201f40e18115022e054490581d302ab06c40ff4151854e0f4a08bc20d234502c61b9810900fa06bc9d494412416468c86c9243054e083401e811507a5025ea4f8f2720d6056c86c810906e607441038527288101b601b8097022e039405880ef01e601b4073815123163f448b682a3042a51fc88d874320a205548b893db28ea521a0aac11306361b7c134818f02661c543809151045a09fc052801b0e1105460aa8151226e054411c8fff073f3f9c1a0c1af25c108e60a893b103a208e491c924d255a4f2211cc1d1249d05461b981511f7608e481d815b216615448a3415186e608540a88239298204548088579040e080c0e9818f0dbe400a11cc1af2979054610a823903a2081c2bc901105464fac0a89272847343442bc82070406074c0c7823920464dfc8744155a01e492c1b981552206056c84f92a9035e2f720aad14505464fac0a89270816300dca1780b1022e025c01b815506820e7c7a0811701ca025c0278077082614e4a5a91f08a73013c919439f849a3bcc074947f1d190d061518215242209341a0841d24990d060728077009a52ca0aac0b1022e00dca588539049a03dc7b740b1822e00dc0aa80b11dba) (ReplayFast.packedGroup 6 0x3cf24e3d3992a7a55241ff8401138e552c5005549aa7a258c50680632a9228042e68f7eaa930fd406d80d7019201a40318f7d0aaa3dfc2fb84cb264d271e1ea89c6aa834a0c20392a4a7335524247896300d2018c9cc9540aa9354f44b183f509e60fd44b18a0d00d24a94aa485cd1401553e1fa8027002e0f0aaa0cf6920cb4a7420492a4843301a403182191d4a419484b909b88124272832c2192a7a01a484d83f501b6035c064909d213215b44b18a0d09961734aa08a0084330fd406d80c904320ffc1fd8401215642a484990ad0ada553210cc0631d5a0fd410c89632ab5086603190651d55085e10c82170c7941962b690651d5154f61fa80630ab254f44b1954f2ab713cc755554f8ab2553aaacc3f91eb9553ea9e954eaaaf161c2d2554f87ea553caaac0db0192554e26295518046005c86a554faa76018ca9f8f76901301f4404554b87ea036c06492b3256e552c265554981b6035c064806925464a74aa084caaa7b54ec1fa80db019201a4aa79549080e54f4941954d2539553e1fa896307f61004aa784fb2525553e200953b07ea258c06d80c909fa4accaa6c4630989552e06d80d72a8317dc2aa5119801e0f8a7dccfb9223206547e74fb9832e06447dc553baa821024a9d954987ea258c03484fb2549551e0ae9176aa8b01a403290bd02b6413aaa1c6570d095506034953b00c63da4a9fc3f52a7b258c279553b92c6018c1fe83ff27323dfaa9cc657216154de3ff8672aa6b0e1421655339d9a3a6473c81931d2d3b36a998e7f032a3b32a99c197032239f2a98c1590abd54be00a876b07c5546e03480631e7e0ff47a4506580d2018c75783fd1d49154600980070aa1258e4b190652a3554b6034806500c63b2c1fe8ec0aa5701a40318ef907fa3bc2a93c5230a9d54862bf859ca17701a485d83ff080a422285dc06900c63a941fb8ea29dd701940318eeaa0cb0c5433c866521765484832952711e154a61ff83fd1f01457e09c84e2a19b01a403283ff21fe05748c34f09a19a3c240ae9152a1a7019c03280631e3a434c0ae915ea177036c06b90ba9efb018c7be55278b5e497285dc6630aa93bae3698eeb1d3e019403181591d753bae03286d300c63baa369c6d302ba057c80e46d3a092056c85d414fa8ce1b4c0a748478a52211aa92cec502b23aa2872c15b21c9458618a8206a1ab14a40a2506581ae0324033806500c6008c00b8f1f21aa056c0ae91e720ca45840a48311040d548e88387acaa4301a4924551f8d124e8e9d18814aa3b1d5440b551b91ca54660f688be92c7234c3288e5911c924ae4b181ed125540960ae815f2049545e0ae9184aa2b14a4100551386960de2a4bd49725a524d64d281ed1269544690e8306aa1f01a403385870b81543609c9356aa170a7c40646978d2e519aa84c4a1287750ec3c15507809a03ec03b550581be033c103550388be1b9e1c5843c8a331464965400586360a0c373816d000a00449bf46e78dce4e5ca0b86bf04c6001c04855018a0205ca9bfc29d26fd53fe0e18115029d53f602e81cb27e153ee1cc864aa9f3015c1e454f7824a054aa7ad4f10c9553ce9a28750a9e3121c2f38399087d53be32d8c4ea9db1f343ce54eb8f961caaa74d4e9026604e455554e994c604d45cc47bb8fda1eec2ce54e78f2e067aa69c08f29a553963318676a9c7196433654e1874e537e2c0859ca93718cc31a949aa9bb074c98d529b8a664a6c31b86330bbe4e0c342529b8a664a6ca6c54db8b0e168a91cc5812472177aa6cc5330a094e069c087cea9af160c2ef54d5876a0ef401a54d383464d1c2705473803651caa63c0550159459e044808722cd52be32994ae8fbb1ef43ee54c191ae52ce041808705a60a4a7d9d4c700dd235e46b88bc8e8b0224043874491eb04d49ab48e98afe193c96a48e38cc619e246ec6650cf1235ea6094a90112021447f94b311d223d447188d70ca21f8c3c788dd1f664d5c296812d0a3a148c3248823061204ec4434fb38ca21f8c3c78083010a134472c81e509be04b40db882303223ecaa68c6531cb34d8c2af48f59cb223d441154cd8d4e4d5a47ac8e911ba14bc46b84d30ca214a446886790112021c31f85ed25b623d272cc16711d213fc06a80d1010a153c46e94070a5e1e7c72c87e2a96752cc293882302ce21740448083005a0064043808511ae1494468808f1f62096c47a83d111de0f24a6654cf87521672a66c3a91f6d532e3c784dca99310ac95d54c585c218a2a60c64d26961fb49a4865b11b952fe31994bda69251943f654b98c9a42c2a5bc12d227d272696289c8a96b020c04382db052952a645e831511fe0c3c32688872952520aa59c51f11c552c68038285237952be39793e88b3f16042cf511584b641160439115295e064c0ca9044a95f445404180871f1a06447e2513f8c9a1f8c9ae878f227d52b62158504a957134c26f54a98272235aa53d4a7026a04cc44d54a7903a04e441954a58b02096c21585e4a93f134c09c949b89be526617f94978e661e42a4ac083005200640428149036d524e0418087052952460418087052d523e149887ca91b1a8c354861ea9171f3439d546f8d461efc2ce51158106021c0428fb1221e065c81746c588ea1b12825c6ad0bc13f2e35186a90c453ed67da946f209606547e54fb59f6a4452a43c4d3290b))))) (q (q (q (ReplayFast.packedGroup 6 0x542e3218330a8db08ac14546ab8d564b129eac3a924154ede332936ca753191c2e0539981e215429b1c2ed06654c9e08080aaa3930a048e44697890e0ad42f586128aa3154434b52ef891a07843488552a23f0ea49e34f819f0251b488f5287821a04242bd4e318ba2172c2ea8e30a5030ffc8665065a0ca4c9a8b0cf7f20cb4a1c83250e58b8617442e78d58a17735549ea8d4e8a3304a428c50a7841a0a9c11b415181f60542104c04f0411292e5258a530752293275dc383089210b2500c33706bd133610e84cc938f012c201859b07591846242851b0aa5183e30780e10c2126b61388290907b0a8407c861d25dd1eee03e811503864e3a33ac6590afe1eec336421980ca271c33a8219107a1004886483d80ca018c763421980ca018c33a89c707ea086441e8eb322c2439241ec3f50802019450091612189086675d8675138e08641fd83ff080220f403289ad08c643e24d6c065221520f61fa840107fe019406d80c9098a442a10ccebb0cea271c1fa80db0192009c00b8219098a0f0c4d64219843219d40328063217639ec0cb8ebb138e14a441e8ec508c6429a85dc0630cea01944e390e500c601941fa90bb214d45ee0cb93989d7715cc03280630cea3aec872d52d1d893aee4e38675140301941ff8401221526b6032917b07f60ffc87a46758432056c33a8ebb0432271c0ac83f500c64a04247916127520fe4777484789a6137233ad0e507ea3aec50089c704324d8c0ad8027002e0f1c1e188472a1e19d427c484780ce018c9d488470b5e3c6c8b08ee4908f26b409a8846a753018c7bd91611df13df67be87f4a6c7056410c47eb8d0a1fac9a450e58432056487250ff8e0e519a872c9c707fe0fd401380170786035c06485250a520804a9550e1a75219b284cd3630ac9425e28d81869f7f136c3254f81832e06447df4ebb8432056c75d4f7d8f661592797c7b30ea53aee03189c704320fd40ac8ef71d763d7c1fb8f770aee036c06b80c91e5d3aee4e383f51f023df484c4a018432018c5008ebb1e87056c7a24ebb940201948734a01843204b47758063138e0fd40328a011d760fec1ff90e1212e4392500c21902b62804031821902b604b477583f51e86425e06d80c9212d3d0ea8d8f42a177036c06484651efa131284bc5792a99271e84b8219138e056c034806521fd425e1fa8219138e42ec8b09096a7330a1c048509782b601a40329096a5230afc1b5516181b6035c06485791e5f3cbc10050cda19a101420392a0a177086485d812d2a8a271a84bd0fd0812440241ed097107942ee4e3815f0431426e0ac8ec0a12f156ca9d4f3f832e3cfa7b4c07f042a1a6279fc0e901253cbe29484c4938f018c0348f6900c601a44e3821900ca3b040ac85751de1271e031806904323cfc031806900ca3b041fa80d701923da427d815922c23bc210cc3f501b6032403480630432425c84d89c72176131479795511d493cbe1fa80db0192132c033806500c611e49cc8ea31e2a3afc7b19291039613ac77793b70c4e3cba9dbc5af053e03d43a383e3001e004ca85539987ea036c06484c500c60fe4aa88eae940301a40318a00a177425c84d806900c64a0485d8f58a50343dc7b183f71ef542ee7b384031ed928065008f3e938f426c84b89c70046005c2b98527028a42ea8bdc06500c63afc1fb8ec4a1ef0ff4aac50bb80c642ec75450a79d7e0fe4765509b938e43dc2b990f707ea429c203909b00d2555484e50f7a14e101c202909b00d24a8286ac2870129429e84d909700d2429c866d0f72501429e0349097213642241fa80db0192554c03490972136271c03290f10af2551a84dc40107fe0fec84b928f138e429c2bc840107f6425c84d815d2301429e20083fb212e019484990a702ba43e2853d2912301426e03290f8a12f553caa8909b212e429c20084632151429e03184631d51426e84b806307fe0ff4757509780d2018c85390cd212e426c75250cd87ea4352853c9c70ae60fd484cc0db019255324e3c3f5004e008c00b89c70a4a149c1e181452131271e4e383f501b603242628463214e426603480631d5642641fd908ea14f0fd4aaa89c780d2429c8bd92911f02271c866929ca523035c06481b1040145ee01180170a4e0512853c06922f642641ff90a6a2f7018c7554f8180d2018c9438f809ebb0fec2009292938f01a40318f6884330fd44e382191eba45ec1ff83fb1efa4a442b4928aa5470854406528d85464b82943c40107fe4aca8bdc2191eba01a483289c7043215a48bd528585464eda8bfca3b057e254a8bdc06925453d7610c8f5d00d2018c7c0d3271efd3df601380170a4a0f0a7aec9c7043215a47be4f499ed23d7c1fc8f7e9e7b0d547a64219938e08641fa806900c6009c00b8f3d1eba15b47b58f8107f23d247b04f5d9e7a0864031917b1eba3e042b389c69ebb0fd40318027002e0ff41fc8f491eb945ee79e821907ea01a40318027002e3d9c8bd84031e923d628bdcf3d00c601a47b64f3d938e3cf41fd8407080a01a48bd856d254d45ee0348065253e43f42b795169e7b086479e89c6a1ef102494350d5804e005c7a4d55107853cf61fa80270046005c79e90d507853cf603480651e7a0ffc94290f10ade551a79ecf3d251a43d42b7815d22f53cf62b6857921ee05748bf49c7aa7e271a500cf4907f2) (ReplayFast.packedGroup 6 0x538e2e294e2864f0c9ca7a5323a646029a397c7e30e5e0bfc3c7955b8c761382a7ac2d70521534608080a6a6571e3c27143278a420c9c879c4870a253876243843e9aef0cec1b34bcba9aa16aa55cc1510531144eacb843e864f0c9c5e58513187a194c12c84292aa50c9e5e583270a26194c16d82590a4210a4aba8ab918592f4e512819c979731c4ab6851296cb190c9954513864e096429084290a252b7623d843e95ab022c14c451385b6556c32885132ab22e2c55cc3a90fc61df42288675891e18a2289c65121e62f32193c2590a42148c2148ab9064e17dc2898add2ab230f4aac8b65075232042fb9559293619d456a4add8bee144c56e959d1b852b76329953b18dd144eaad8add0ca22f2caac8b8b17a60ea433a43278cc655ac193851329e92f2e5e6953b17952d966cc959915492ae65b2825908522ae46bb9559187935de32990f31b852ae65b285210a4610a428f865304b23874aac8ab9027635dca668cda95732ae4af38aa49aef556409d8d770752138c3c6877b08a2123cab04d779aee3614a688d9a9c3b562c67b8de91c72387456794d183d614dca68558b84b2562c53c53618a6e4d82acece371bd25674567549b8ca6526c8584b6584b2148c214955b0a3e2d92af1c3a9265d2d963288b651786299c5b38bd92bc62eaa5b2c6512aa657945b255e789a20ea4a3855e5aaa6298c5e08ba917a2578e0f595e18a6e39625e7c391090610fa56ecbcf2ab22f5a230cadd08c14ebe9d7881688c31184af0550baa161a4aaf0c2d705294f062c093c0abbf194451247978f2e1e52aeec53b0a09576e0f58df2abb307a484c55d783d22a0aaeac0df06b9574e29b8dd6aba3173c2e88d5cab9f195ca5e55cd8c9a193c5e755cb843225d24b8c21912e127364e68537146d22c6326865311612b762948adcab9307641ad4f2f9e5e0daaae3c7992339369e95d8da6ab53009cad455c58cb637b2ae1c1650f29570616b8298ab5700c400f8148ab53036c222556d8ca655b256ec52115ba5652a41c13b0ca6520aad3d3410f29568e3c787c0ab2b121c15a9594aa8b5514315862d0bca53b428555458ffa47ac99e9544ab2f0e646e54225844a1692acac27d00661112ac9cb952b562e72ac8c2e92b79373e2e494e295bb568c2908dcf15b956061dc94daaaab0e742d154f38a6645843cf88152a851fde26993490fda1fdc3c487990eaa137c3ca819106d104860eb8121030d45e61ce94da8e5b1cb43c495549c2718ec26f4e0b8216132a6f9c52f1cb1373e2438697088a161c6e5c38b0b452b76ad395a30a42096421494f315ba5654ac290f295bb2b746e586531b9e37cc70995a91c15384e32985cf2afe5642705ce0b1c72134c8bc95929be7194cacb4dcbab0a2f645eb958117992b765ea8dcb1c262b7472484d322f237caacbce4b1c2a134c3fe933d0a0a14ec6fa558b8ca6562a6e7cdcf2b2e3732ad9ce4b2b6e3852ad5d5b3174556962e795368ce71fb4339556d84b210a487954f3aada121c3478445072e0e64ad25355a9e64d243f687f70f321d549aa95aaab7f0ee42d555bd82ca0cca56ac13b15a956ee51281a2ab7315fc2e1946eab4f121cad355b7a5ae45829f9d3f32b6b197434255b3a5362e5aad8c24504a5569e29095a72b465542ad7c4f50cf92b7656e813b1b9556b699b8302ab572af495d8ab8ab4f121c22283970732569a8b0c4d329b113b626e84ed07ee1572832d06522c14cfe2698795267e13726f2c53b1bc9564670b84d32b2156a609d8aceab4f198cad2c64b064e1a4aad1c2d726a55676268959cab434cf43d647978f2e06829a9c4590c51438e871935327d1329619e8ca4ab3f0b4c14c559195c204ecac8559d827645e2acdc6512999566609d913e896f12dc3145597ab02370aacac65321e5564e3298df51bd256046f955919bee392c8bcc65b22f1563e329813b248553ce6818adf1bea07ac09d836929e64d5aac6c3bf0b51562e09d867f23d61cccac4c63905fd561e99b82fe8f931f243e955858c9a19445d05583839e038aac0c5cf2aff4d2c3f693f4aae32894ab8489184322242abec72f060555ee3f6866caaf31e243e884dd0c6e1792abbc21912b555d63299552aae7127c84c557183d60672ab7c65b17b90ac610e82b104f955b634986670d2d55ae3318692aad3046c0a5556783d6341aab2c4d128e1558e27a8676aac30b5c314555f85aa0a62aaec7370d0d556e5cc8b9d2ab3193caa9555589be18ec17f55538b0247aaaa8c2b50c29553e32d90b0aa9b07ac84c550981e65422002c2a100094e460e293908ceb171433a517b81ea45ea9bfc0eb26fd50be02f942e87a7072c1e94e6189163982aa0c64706654a062479280a1ab010c86a4f6980be3da287bc40121ed3d767ae9540aa03071ca8053e18b8a4f828e5c0ed2395506e156941a8a1b13542864263854a098a400c0f710011fee07a87fa8fe301843f843598c9a0d6275dc46f1d7518460ed86109e7f010479f542981e250a2516c5c314594df615c937ca8170784a05554b861e0c32a61c0fd29851f6607387d8aa930bb4198451983b61462058c1db01614af62f492bc8e270ac43895547856a09daaa2c6370a1554fe03e807f21c554f615a80e2aa77160c8f5552d89121c5aa95c49d0ab9546e0198244aa2f02044e792bb13d9)) (q (ReplayFast.packedGroup 6 0x594626992ccac9f007401983c29c133824b27949aa8ff134ca3f564f9b120e8c6a656278b1a162cb13564d9afe0e8c69f564b876e16a2b24c6470b1a0acab23ce0709a636fab22c4d11b85581601784db2c09590eb128330ac5f58bcb1356418c4a36f2b1fc08500560aca6f8c6571be158f65ec8533177158ee1598225066d58e63269606abbb198cb07848d0a9e0344aee563788562d32b1ac5830bc1568632d8b428a131574ad08508975f14bc5d75633ac622efc2978bb0ac6314dc2998ba4a99314bc5c04b8d975a2e345dd94c917a958be06c8276ac5b2ecc5c292cd178554de3269536ac570ccc19a80872c4958a604280870669589eb12803502ee0acab12c2f305ea00d2b0ac335010e58525b2cb652c1d45fe1a5837690f745fc43d56238ffa4cf4a03850b198610ac66d5621a6961d3c3c5561f86761a4ab0ecc5f18a230bc640961b8a5e4b6ab0cc42b2bfd585e1548276abbb076caee561586964cec15a8334ac27196c623561186624af4325560f86961a4ab06cc55184e582e3fe933d259958261c5843eac0f10ac533560585e61634325560388564a6ab00c7fd267a4aec2158c30abff14bcae392ba9017202c34255ef8c660cec2f0850704b257baafec1f706f157ee29b8cd8abf30ba417e55f78b8257d624583eaabbb03740f0933a8a1b14346d14a678ffa4cf435187cd0a66462ca6c81650c6e18cc2f293c304b2299aad6c4d52bb91c76ad6871cabe71d3c1b555f18ef21d3aaf6c1eb2ba6068a9b5c53726d5441e1c584429c6b1ff432e8537220d356e6ad85cf0baa35426adce350ba6356aaf4c65b2979579e0f5855eaba7194c512451388f6144aad4c5332ba54c463299310ab0f193c3e1535580a603fc05253138a7614cc6f342b3866e0ccc1598276954719345514df18cb2196c6f84aa3a97a4d7431a9586885316342d2428d885230f4146959d262610a4551531388522e6432795e69c072e545d18b97173614cc2304cff86ba0cc25e0d2bb1b512b860b28a6786760cd23fbc4d51b511c4695d8b9288c3535c9c195b488531c4414695a9011210a4ab585fd06a20d4c220931301c510a6af485250e222f0457085f70ca210a46818a6719fd10a65e08c81051a1c445708bc12bd211845a685290bee10a42438445006617fc13b950b0676573c9aa8e030fee2b12ae7c6590cb637ba570c28d2be22b82ae2d4cb29bd56de1d394e12997532c3e0538789a64d4e2688dde97832f04146959c97831c442fb842917814c4e1719352978319449c386510ffa1f2c2ef858318dd2b861a5950b090e17fcafa8444957b19449a547c3a626537a388c28d0e220a345e087c308522b84ae28651158a56dc55e4ae195c2571629495e49a2f0ea41d38d16ab8704e426f45998b324b52599c65117b22ccc8b08e4aa3f70ea46e14bc197820a34af284591b2618a48fd84870c32111433283990cf2091c2e04bc197821494af44bc1851a56745e0558982ca096419b557d8746526e2698dc29bc714ec6f14bc1851a10a4a4d8bc10ca2573c9c395ec978355f43288bc12b6e2f1a5e0c4d30ca2195ca798bc10b0247ac3fe92d504b24cf417495c2aafb1944a9c8bbca93710a45a98c870ca24e1cae294bca2c308ac95f4b158272526a3e1c28d2b3a57ccac4828d0ca210a43e1813b2afa2c5429287fd267a319c8b08c5aabeb00cc13b47c38ca210a45dc8bd90f8614943fe8bc3267a4582388c4870e2155f671c957d166557ce14695f188c25792af7c1650669566613b8330ab13566409d865108524d743fe93370f9656242ef55ed8ca23884adb8e0cabd708ac9e055e9851a5792accd5990ca2579e2149386ab87570c19b55e5890e1102accc651051a10a43fe933d2b325676acb8487088956665da8bd109a6141429d8ba88fab09643ea53c7a932138a180c13b06024f1a995d32b0f811cbe328872eaaeb14dc342428d8a420a32a7dc2e30c5151c631c85dea8b318a415e836b0e9e1f449a5862b0bbd463e2d585a5077e463a9b2c33b26c92b3e2478acea8270b841ba51fb855e18a2879d4130c511e4e0f6909889db1ecc3c9878f0cbe134429b84ec9b871944a384aa58ca22a943f14c2d85c2507a567c36b057a18a2552c78f2a19298e3c886dd02c5294e17194588e43198c193c4f10ced0a362918a5314ea43cc1938a5314c62c746b4808f173a10a46e1822b0ca619fc3f187210efa0a34aba845294c743cc529842914c62a8e3298429270e30e2531cb9914ab193c9c34a538a460c9c6168a6314a62a9452a8aa321e62b3a551c22b075219443f1935d0f1e1ef48fd85a094a743cc5294a678cb242c2529c3270a4630b452986510852299c8c88a7894cf10a49c38aa294a71944214938714a5298e52390f30852298c533520b8c864db2531ca5b14c646461d486510fc64d74aa9877d0f7a1154142911e985b43cc193919124162c5609d865108522c54616808f165e1f8c3c793571bd12cbe32893d4964b0e5ca7d4b158ca22c5459783a90fc61e3c27084d1164955f6115957ca41710a487987c2a3235664905813b0ca219fc399851523220cdaaccd0f3085219449c38b48ab171c041165575857a19d2ab6c48701c5556e115911ea4170c9c243843f0066551a3e1c65115e22f345c583a9011e482a180c7c10f861ccc3c7955b0601) (q (ReplayFast.packedGroup 6 0x231623d844090231934abf45098a521422286c5330cae2f743cd881128fe4b740b2833b26c51426228813105da14244628dbf1b7637046d68d670c9a10ac3fe933d2caa059428648c58a1211447048b7d118a3614abe8d4896fb1944a9c8e06918b114409882ed0a122314328965502ca2df4a9c8d8696fb10ac1d1933e918b194468887fd2caa4cf40b296508a13114409882ed2caa05944628b7d19ae14242998d691a4e373424c864d26e1335e6da8ccf1aca1934b204b7d9ade374c6958cd7093219343c9450996fa14243528d6c8a1314cc21584990a112df668596391a512316228813105da59540b28b7d1a3635fc69f964d1c2e12644628dda9a37134c6b98787267a51fc68d4d7385da2dc4b1f84dd073a168c4b8962696fb19445be8d731b0633acb1e8d449ae72df422886511ae654e46c04d7388a22df46b983a3093223146224d738ca254e46a14b7d88a204c41768b712caa0594b1f8d7316fa55f44cd8d7dac4e46726b9c4d30a6651fc3cd879f0f321fbc9a288150f5e56d46b9957d09ba15741ce840329b64fd46ca4d73981610acaab94f31ab1346e6cd957d16fb19445be8d1a96eb194496b947e8a0f2dfc5ca8b9d0856564a228c52908a113b615f8fca88a3114462c84ed170a359c6c48d7d05da194426996551ae61ff40b2853b267a141a276c45116ea13b46b78d65198214cc2a684f503da39dc72c44ed88a219448d98d831a1e1f8c2768d70a367114462c8b3f16ea11448d9865105da59542a684f502ca482c66693f39af64d6e2978d5ea41714cca3f92b70f361e649a287af2cb6211a8d9c6511966346c701c5331abf4d2c3d78b8983da157a228c44718b211441768af92ca92df66af8b778ffa4cf4b284b7182820c2a57cc1ab061523168d9932e8e17138c096830a88a311445b88b972afa2eca228cb7d088e11445ce8b6d174610ac57c84990c5a1c2a228c8c508a22dda5becbbf172a2dbc32887e309da2e925bacc590a5258845ba8b71170a2e5c5d983a3178610ac99f816524152dd65ba8b91170614cc5bf920b2aae05945c493f328fd2dd69ad8b75118a2e7421595571c052dd65be8b770a6610ac230955716e94d6e5df8b9516de0e8c24c8ba52c624d6c9975621862256ba228c42b0ca2134c533845116f931662918c589ac70074017814898b30be458d8d6326de3162abad35b108d53663cd9345108d357e3fe933d28fe55f46af53698cbe55d26d8c3152291358e29194d91b62358cb2b865326ba4d149a5874f26d204e47099310ab9f0cecab553698efa36cc15f8b189ac7358c329935d268a0e8461e4db19b622c6cae794d926d205d46b185fd0a9e55ac19d96212caf333c66ccaa519b158863299620ac9313d4a7256419a3e58f624c87929ac74da40b286530ffa1f2c3f1879f26ba4d1429494072c2a0e846b1561588564b3431b85de9b6358546d88aa51bb55856a6c865326ba1f8c9b493450f3e0594a038da587423692ae7c52318b3555c29495cf29b2194c3f193690f3e059462c8c61280e35ecb288daa98b3194c3f1879f2696203cb0a8c59188a58de29b95b4ac5b190c33c561594ce51fc2158c20ab9f573ca6c49cd939a258aae7c6530fc64da43cf81652b9e385ca038df6ab9f30f4a3f8c5aab8f10aca6b5261866e498419955b3857e1882a6cc5290ca6148c9b4816518ce30dcb0684d318a9482e905963aa97f00ccb025369ac9216926decaa51ba933461548330978f033c2aa4baf8696585258dc52302612336242843e8937348458d8d6719a236f424d85d5057e5902098c1312b0a23345de954f1749233609888cd174214a45c78bc72b0a134c5eb8baf25b5233629481312b0a23345a68711258316ac93ac39d29351c465bf842b0fc61e7c388519daaaa526a5e0c7e30f3e595a57ccb7f2c0e2e8a466d54f174d228e45188a50fc61e7cb1683ad82ca04f21d0c139295504f6b1d85ab05e60bd4a6a41318a5204c462f813d29360e8432984d32c390e861ce86530fc61e7c1d696468453526c3f187b31c52392c6cc95b30a6649d209ec6530fc61e7c6df8dcd1ada10ac5e04131826252f432d8c44826314a41d08af909a6194c1fa87e326ba526c3c7879f266e1fbc1ce84df026204f411483ad09a64b349a494db2b9d08a61ce859715f608a41d6c1652cb108a646688cf0f2a0e0c1d687590d2a08a496051798f3251fa60cc52d0d252be661b8c21187a10ac464c6530fc61e7c95d8c328efb07b41b543a1874214a45a3877d168a2cfc59e84d32c6e1142462c4d307461264228884708561e24b1e919c8efb0e845a0470b8a66571ca6c43a18a520e82228c3a30932137422885358ef61e321d0c18f0efa1c2c1d08c5f185e526c1d18c1c874345e41d0865318221f8c1d1878f297e13721d0d17909a6194c18c934b29361f8c33f87ed07560e8c1d0878f0f3e1ccc46488c518322be426f92cd25b604c429a816d0dc64b04114869aa2f33094329934b29361fb4605839d26d2536c615477d986e31046108c350ca64d2c3f687e30efa30f4606842b09324da422891791875596e201855c8e17194c3f1878f184e304c3858c54acaf595ca4d8165073a5966b2485a6acaf51fc3ca8b9108562f62b23cd872c8e381c9668e28acab5924159801d00660f0c2d35653a8fe1e546cf842b1c95) (ReplayFast.packedGroup 6 0x290c62b82ed15de56a46148af918e210ac2308e7508860e5c1cc864b0cca31ba57cc0250f26148c29488970a9a290c62b8e0315df364471c8ded085614bc0f68b1a948733dc67e8cc719c610acad496072bca39d244bc5290f26148c5778af90c9e225c5849607189a193c9a5880f0a66290a584c64f0ffa4cf4641842b2576314a44bc897161a14cc3278d5e8a071ff499e934b101e197c9f394071612140a586c64f27e5225e327889716222c64b038b0c9633193cb03934b0cfe1ff45b38cdb101e1ccc99e822b27ce501c19d81652bf20cca588c5330c9e332466185810cbe13549e1962325aa2c2619d959095f32bbc29487930a462c24630864f15f12c263278b61198a3394584822b0d461efc88f8cce95df14a43c98aef16322c4258ec42b23212c663278e0316312c6ea2092ba9633193c9f9864f03da37cc6fb8b27085646446d54b1195de193c3c9852318c22be66af8af18a6e3112577cc0515de14a41768bf70faa2fe2577c52317f92b86a038ae127cd225e6668ce119d6225c6824aed893a4262575c64f26961ff4407933d0f9614cc2c0868b2bde1a12573c13926ba4c449a28e12959f3114521c65f0d0928de32f95230abd284632f8c48941b193c9a54a07aa0e09424fcc5332bf51c762c085e0851708ac38e828a92a74d2c72c874f12a51b7636e87b693e71e2c4f5d29705fd2776246956a939b4b5ca0347938a521e4a4e1c4850a9d26ce2438b2508892696a7685de933701a4a1849978066136a4c3d4d927a125ee9a5874f03da39644a9c52d21d255aa3eac42b0752211c99f878d02ca1f343ea83368f271e4c5d7817b2bb91e4e4a987930a4630d24a9c7930f320094291865112a61f8c612878f12f62a946eb497b8752457a4a9cbb5174a2e0c464c3a92c891e4e3cc80250f2630f4610842b11922e645c9864f112f1354b0d47938ca2225c3c9895329361f8c1d4878f2a1a37a24a9c93517991e4e44b84d30ca213fc331879302ca14d4174949f29360ea4b0d8ba8926b0ea4a4d489789a6194444b87e30f1e137c0f681392992396244bccc3154a2d6a3ccc31311c51e4e3288b768a6b0acc19b802f0a691c461ca83f28a6b00cc26d94508a1b4cf43e5961489370ea4ae244518272526209ec139278d0096291802482634b249a440258a5200942288b1b2bba114462c813117664b045cb413188a231640988b9d25822ee2098c4511636009409894e52b3a316424d8b95112e2d7444d8b7f08561c440f68e5d28b2042c0d393cb027a13b606f84c4893719449608b6126961d3c3c981ed159d11461768af92c7504c60128c5902622c6c24d8bc317662e145cb8bc509a61944aee8aef16c60afc228449babba126c5c58af1173a2f545b3849d0ca213b224dd5e509362e545ae8ae916fe2e7c15f842b093a1c447398e692872043407082e68937194424d8b8315da2eec4a98b608937194424d850d16b624d4573450d8ca210ac24e850d09da57fc575450dabfe2d7a24dc6510ffa4cf45c6413185da363429a8c670a6a04c432682ed16e258fc012850d134a36b46b3962708564d2c3fe87db0f96126ca6b830b1b7204fc2d3866729aa0ed4b02453585da3634098864d0a6a31fc2848b1d1ad2254c66945358262193429a87990a122c646b28ccf12a7127427647998a6a04c4326850d0f322c446608935857e4d2c3e7c74f0ef91e6632682ed16e258fc2158bf915fa0afc9a593810e9e0e741b585a7126a589a29acc5d026219342868d6b08561ff499e8da68a1b04c4284c2ed296e0c2a098c025026214245d7834b04520594aa48e291c0e361cb2382590f3a1f34968450982620bb42848e2b165a36fc6798651057e4d2c3fe874f267a591c0b28d7726c511469a592db0e9e14b4ae7836682630bb46c681311a2236046da8e1908a233a2098c2ed026236346888e491b9a36646818451893a0eb6328879282630bb46c6813084530c44471413185da08a40988509163d04c6114813105da2dc4b1f850919aa35b44de82bf03da10acb1385a7073a0dacaf887ce845304c468882ed16e258fc11489971af908a632882ed16e258fc215849d0f26254cb13830b0b4e04b41ce94ab0a6a1f3a098c2ed026214246e8413185da2dc4b1f8d11147635f2012c529004a08a4335813105da335cb1d89a51422261c4ee8a0702ca195c7b89650804b14a4114866b0262009466b89b313d6143451b4025845219ac09882ed16e258fc66b963b004a009c0b2962f2a920cec1d686a513f10eb61d6899b138610acb28933f0f360e745ee94db0cb228aa1d6c5330a1a4b744bd880f08561e648c5422998b20eb41148bc3140e335a114c529075a11446e6865104523852228cc5908a22ee44f58cd688a3114462c89cd19ae2f645ce88ad175604f40b2917911450eb61d68a0d026227cc66b4a0d98b234445a248a3901e4da21d6c529075a228c0988a0d19ad228e2288c591a222e5c32884d31145141e1768311060d0eb629484510a0e2f045228a431ba619443fe933d075a594a5e0cc59178234445d14bc198b219442698d11172258cc96d45078a0e04c45e089bd19ad2f0628381310a6619442698cd725b6265a283cc591a22141c3288bc09a230bb42844cd785da58fc5b896270b492df624284408a130c4c183445188a204c41768d8d0a11)))) (q (q (ReplayFast.packedGroup 6 0x368e0ad81591df13686175863c9b374c140374d95814e0a626c8c04122f51a7e296869e9b1317acaca4d8581d643526c1c6532b9912460e2849084d306fc1344d7f84be4c921e5c65107951146a8682eb08a135f609a92429af3015c99681449aef079c6af4d73857655aa6b8c04f00ed35be02b83c29ad7042c9ef4d69a6724b4a6b3c1fd1a211ffe32687ff1b9d07e62fe81f89abf134c09a84df268e4d9a6a4c3751a370abca014d11869e0d3407149eb93d62f0a682c0cd019e185267bc0dd01be1852675cf5d1e91339692c84eb248d2c660428083018e034458c4ce3849a419266dc6410c8604aa66bc3bf0b55334e07d80a8999b03ac0024c83990616aa664c0d10aa9331e2dd864a9907320c1e14cc5a1ce3d0c83e4cc380ae05220bbc03502ee58aa660d4eb0bc1320e2c585a498ff0214043833698e33f7c8d582832345319e0f0833298b7316c9018ff9050a46b262dcc5b05020a1c7f84c5b9fc20a0c8d34c59a39e405c1439234989f0cf457a4c4d867a0c82276c0cb09d930f6a4d8e1a985301148e54c0583b24b2a5f2d59708852f665ec90551d5605748134bdd85b60a625eccbd91d8e057c8614bd982b2056c77b4bd7a2fa3d7c0af908e8d3f11dc34f4b5796ae2bca1cbc39708792f569898ddf0a6e381a4e6c0cb13992f363299584978b0aec30c4bab97562cda5e1c33d06d12f0633993531b692dde5bb862896b72d6c8424b2b965630225dcc33d17bd2ede91291bb050248325dac1250c952d5e5ab825b17ad2eae725825b19612e96953952925692e762d286470b1616341858b97827e00d25c6c2ef05e200d25c5c64d170b37c48584b83819a033c30c4b77890213125b3c47f098904c632b81308fd7195c3f54b638572091239bc63309b91a2619e86890e6e0c8a5afc33d2aba0c8a5aec33d17c92d6e875815b1ea52cce334864a96570cf45f94b27823a047c3254a678cae299a590c13926c12c6e1758be89633081c0db4b1189320e8c9454b0d8a4614a413885890bda121c6e5843c868f0d1c9004b0989121092580c52700492bfe06680cb06b92be62c085de95df171c7214aeb89761092570c30f22912b3e32795a48fef0ea43fb44ef8cbe13bc3424a678cbe3142521d51d0d0d28b63328326942b197c29d84d5274a1a124e6c0cf0aad225e1a9817506651fde1d38d188fab0ea41d38d0e8ce7134c3fb450d9c22140e2e1850c873353b496640258a0600941cc8a108a6b1934aa745078c9e39621ccc5070a060e64176864f2a722732277d3ef09dd0e6628186a50a06141c1cc8523188614d459988970ce61f542948b90912f2cac44b8bbe939b2d4c44b8b048a6b310c326935d268a14d42948c308a070e640128c750732140c635471b8e361d3a281c3990a0e148c3278c871902317c2c08a670a063142283c9cd0a0e0094508c64d26ba55bc62449cd8a0e00941cc8c74912f193c8b047e58d861282339c64f257e4d2ca4d859b0ce51c2e3cf90ca8a6b0ea4385450d8c9e4d2c3fe93c10fb61f2c31082810e39141e2838c470a0e1434327954e8a0f141c29a88970b3e1f94af48c4d0c9e2bfcaf585c50b9e312c2fb8c4e8fcb2ebc0bd81650696193cad089cd17562e942c084d3228a1f443f282e9066209642f049cda0462d1244bc507175e05ec0b2839918a2193c3f1879f280e317a29ac5070c9e273444b8534939b141c2cfc2ed1b1914d65d783990b3e36a2283c5070a6a14361cc8c6a8a0f193c4e68507257e08acaa78afe8a0f141c4e695a10a1927364e685230732193c62f84d30a5258724e6c5070732310444bc64f16824afc1158afc8b3f05940bd89cd1b69142633692cf0b3d141e29185070732142429485351c52381c5968b1d1b0d14d6b09850d8c9e42c2284c5230a0e0bb43278dbb1b4636b426a85290a1a359a283c523073214a428382ed0a6a1424327889703da37cc6bc87d51be9225e6ef88c91b0114d61768509112d141e291864f07322fe4508853502ca141a29ac2ed216614d2508cda926b636d244bcce91a061f546654507986a273461943998a0e0e640128c628a0f141c1cc8c668a1b1ff4215933d0a19141e1cc864f0a4614a42838c6d18aa1ff499e8c27188e10acad6450d8a165624aa945078a460e6428381650a521e64580864f0ffa4d7499b850d04560bf431d960c8a1b2ecc2868b848f2755ac4ee854e8a0f198c291864f073214d417482ed168e4d7499b82fd04562c021ccc0250732141c291879318ee2d2450886532b52202a1ccc39914862bbc2918a150c9e4d749a28c5b1b4a4d2c4078533112e0cec3fe933d280e2b840b2808726760aa41bc81e51cb128563278581145a14a450a960714ce140c6114a158c9e1a8c3df8a1516423684aad8d70942b197c29b8a14945b193c35187bf2696203c5758acf1642377411593b7145a3762567c537159d2bbe3c985230a523184641864f2c02314a521c3990f26290c28385232c6614a45a6864f2696203c57795b5276e2eda577c64f0b02581c53385031701290e3c9850716a5285618a8db105c207941ba833b142a1a22283c5070731225e9f38c4c8d171c749c1868a8733148c0128529112e1e4c62b8399148630a457786532c062f32577d60718e1290e6c88e391bda2f4426a852f0ca64b6a1ccc0250f26148c29488970a9a) (ReplayFast.packedGroup 6 0x21e643c8a3304b62492760c0d301a2021c042833706a939960418087048e0a4c7328e871dfe2176142885c9ccb020c42e828305023a02493d4e50c02034c06880c70112020c0438e8d1e4e249c7328f05276e091c021820f050a0d541498f330632218c9bf81e7160207fc7794e65810e022479380851dba16b403c8f19054608543488e651ee5249e04480831d1a034407682391ede0dbc9e546998c0216b40108089010601e40438085143a28d42c086910bee28f42e889271dba3a3479385df1ee61f440e384790fb61a6478c82a3042a203407580ed0c451a660448083010e091c34c948e924f180451a86910bee25dc52289f70b5a020c23a838507be1d8c3b486bb2712249c942842b1d8214047498f1f048e3c2c6c28f389d83020c0428ed11cfa091c7678d851da9249e0438085124e3b4a72cce851dfa0a1c79049278bee199c8b38a35148a27dc06880c7010600a400c80851cb214942948a0f10aa059c493960f18fe255410282ed03d63b340a58e989cb3270450e8089005a00644cc83c9075210ac7ad4a4581aa031c01680190a3e14842649202804302240428edb1d823cc450e8021148a1a4472c89f70a423cf44e0520181aa03442ab4021810a3b6c0438f25004200b400c8f4d2c560c6c4934f3d9332484c9054a45810e022450e80d501a629148e28525241a26649098977074a3d62798c6650cf24edc79885ad010e3c9478b92850e0e4ee478180871e4a08540428edb01063a2c06980d1050a4a3413183191e793cc60438f250106091c79882931e060a0442e4ec181a2031c0168029003223cc9149201246a494418a831302a63b0492c8ef1040e149490683c4a4b300a400c815902923a92928c8ef0b8623ea91acf5911de166c781522981063a2c0448f65143a171c2e18977147a48a47ac8421089a12cc4cc5229873a484c4e08521293627da909c02d00320f22906c02d003212ec292920387921082522ca4501aa034450785552405482e1d48f58a4073dac29b89d6a403238c33c80d501a647f63a28618a397035406994e50dee18628d9c03300620bda8d6d1ab04da590a8d5c035030658aa1e8c08701120f428d3c271135a468e14b80ff014d290e19e8a43178546761d494dea3230a3c9ee517f890e4fea8bcd179174145eea5a88d6a2f30ea45c75161841a08ea17ec63905f9456e16b941e88cb119438a51458afe51ba88fc44b2a11445e559813914d543fe25f8628a1bb040407d84249a930c3ca094b6583aa073c5b249dd869627746a4956a81630cb405896109a9335248bf50d585224d94aa450cb964e00d285bd1fd2af542b600e9228a09b014c0564d1b891a346a81fc317049d319e0ed8c66a073016c02e80611d812b0e078861d158540de2ad81eea0630cdc18282f5029140b61b182a12651334e2999542809b0134669502989aa52b2813c45b00a648ca811c087056a35aa80dc2a70479405e2d78d9a9ff316bc15393329fe30a142268afa9fc3039c0374fb78c1e184c24686929ee30ad413e4f6988fa0fc27aecd110d2537ee1d2859c99bb173c3e14ca599ba32946fd4f499e9206540c88fcc9e933edc0cb91169d8f3b1c7cb4eb39d663e2a7a3c19320613d0e7ce903f0326415279bd03703264132763d04f032640e2759d02d0326410a45aca1d10fa08ac45a4873908a21cc14290449d570aec30a4e779e8a05748734e759e6e057486e4e73822a05ba734d45104e939762808f469cb33dac2808f649c9712143734e3982ba40a270bd0ad09d64272709c3110cf938262d785509c070e1423a83de898f032c06f84c69bef11ecb044df383be4eaa6f4d01b02ba3a5a6eec07f00fa3ec21ebc20f05020f5a6edc2a318311c967c78f890e4a3e3256bc03300620bdc1c74ac3853a0b1a542cac303da2a1254cca990ba22b5a6ebc04f0291373e08182069b974eac38480cb003601da6e0c48307220fca6cdc74707be33d60078acb80262032546cacb19ea07a45464acb83da079c5654c718716233260ccf6921fd2d9e355932e94c711bc25149d98626258eb168306917304d427148b194c6138a441c48508791f763ee859c8ea3040c100474d866a0de40e78d6a8db70b6c1bc46a588b6494234cc259050a31c231ec29f2731158606180bd017654ba274c05b2859139622489c687b7041c03181e128bd0bee23a838507b908de0e59212842f1074083856d16cd05862f59550826f12742b0405980b22362097c33b1831016602c852d12c622c44b1954f11f90166352890100b2583c44188b908a2234a02cc8e52a3222fc4ec80c901ae081c034806300b213ac778815b1b96413a02cc9d90192035c103806900ca42f427284e900c63acc47288831b82194c10c80591b9e1e2c3a8874d0db6085c0b08137025e0bec03786af272a08dc11d80bb07b6366a17dc65300ca085c03490bd00b202cc05782370e0e1a6485b838705f618f26e7c6a51202587a6e0c06900ce019485c84eb22b527664b1853511f91a966e085351b821a944ec4dcb8046005c0a44dc191fa36e64728da712c524066dc890112c623f2480cdb911ca24044ea86631b4d24066dc88fd11ca14dc33189009b7336e44414dbb9202199c4784db98caa52f26d8c5eb087d36b60b3940686430bac1904dab87f64a3a6d3c8d90a6e24026d2c13b2621)) (q (ReplayFast.packedGroup 6 0x1b4e3b886d30f4603440148153018e0064042814303fe01ac411815b02be42ba411cde920551b4e36987a3a92a1dc43d147a585d627aa3d1c0d1018e50823b9c40121991b4e3b880d1018e07fc369477181a60344043808526da0234321866314011b4ea5380190052050c0448083010a208c36592fd0da6230c06980830056079c7c380e700721b142d685af048a410a369c0d100520c540a986d28e8b411c7e3819522211b7e0f381332081176648b825b13dd150e12d89170856242a002c0052aae150c00280d30106021c01582450dbe1d1447985d90ee2217478185af1df51dc679285af1e191dbe1e880d501a618623a2c0050a860f4406a80d305ae184a36fc24d0b4a18fc33c88fe8d973ee476345d99d1616bc74145619cb2158474082811d0d158614182851dfd150e002854301a600ac12895570489150e47f80c7003201dc918841b0b5502360748560800b001404688fe87a7034c06888d706a90f1632193a8811b0354069808d06261e6433c866523f902360468019018e01dc06a83c511c619e433e86650e8a107487943c5811a00a41268315078a375c00c80c700ee03440418085036e50dc6e743c5862a092c0468019018e01dc1fa861b01a207fca5380190052050c4118083010a41147598ec70b5e4a142ec874b0e1d023606880c70112020c0148019010e0214046866329ca238c03b936d049a0c4c193841d08360a4c6e78dd708d606dca53826300422342131c083010a06dc044905d2116166c4398f988043020c9d88020822f3e242cd8f9480430224041846b010e0082046c08d0cca1d14307408d8cf20354069824b2129008682f906d1f363fc48464005800a008408b808d01a600ac12280d501a2021c0428f0d1da218640b8864714023c4c19c88ca822f023401480d101a600ac122811702a63ada08bc0d3005609140448f19070a11d40418e83010a3b440438f0d0d02018406a80d100f204540e182631e3e1a4478982a506363c741e2854f09fe05cc37493970eea1b2c21980eb01da177478781171e350f162b6856f1e363b9407681932721098e0428ed10386022478c838508ea00b400c84eb0a02150c3d287a327661db41ee842d07ea0fe422383c51e2905c604480870bd902362d788f2800b001404680d501a6022404391c4811b0f4c1318171011a001401080d301a24ffc1af94b50d324edc45a89d709d63c2a1e9c08d000a034c0688089010e021436f83d30a391b7e00288bc87a719245004171800a035406881710fe2098e002920082e351f42d68021011200b400c80851d623b24761850108f20e140b8842d0ede4ecc1ef83f507f20f1c75f417181123b0c0418e7b005a0064223844d07923afa046c0050b5a00840308089010601e40168019010e021447f947d110e23bc36f83d31d6239ec75c8ec91d8614041528479070a249c762808d086610b42ee8447089a472c75f841707890236152850106361dcc3b88775282e4e5c367950102e202340088262924f018407693b491df480445ec0d501a21fc628f855487a72374a3e88870b5a020c043808507a63a4c7708f2b06360a943f8876327724b8478547f181123dcc1c28475005a00641ef83f507f20f1c7b043d38cca16b4044802d0032021c042847909d60f4c76e8f2706360a943f883e307c20e041fa83c71eb51fc604480871e4e020c746876327724b8478243d38b5a020c04287f10ec64e4c45e83d31cfa0c6c08a9500917b1fc43b3931909d6021c04294ff1da50f4e2d687f1276611e40e4806101aa034c03c8085054a0f4c36480eb01da3b5476f82470c4e4252443c5ad011202147a78ed9110e3af41e98f54910f02247a780831d12199401680190f7628b433b83c70ada43dc7a5846b089a25623ddc0d519910f4e08a83d28ac358a485188d6800b00842b08887000a23fa074c087010a03a2002c087010a238c00280e9866a52a2002d56b11c653942fb8087010a0cd4068802902a60be42d6808900f2021c0428005048e22f40748ed31e4e3c8c3dd8f0d1dfa071423a820d054e2032074c089010602140748e891e9e3b6475e8f131e020e1408a82a3042a010c60c40e98112021418d8ed11dba11d41c288ef11f617447fc40058b5a02140748927000a3cb476a88cb863622f2002c5ad01d2249c068802902a6031c0418019010a25dc4658a2d040e05240db94a71d2a3a5c74c8e791d42070c0024977805a00641fa83fd12ee15b41e390f692ef035406880c70106021410384cb1ea23a3c76f8ef5038a00160c98004924f0184063808900f2021c0428ed31e4e3c8c7908475070a071415086c927660f7c1fa83fd1e5215b4978488791fe238c18988868ac315840448f41010a3b5c4718a1d0d2217dc51e85d112ee291472e89f68d33021c04292068ac3008434c8561069652a22b0c9270b5a034c0688029146615841aa831902a61a4400880851d0a083c7678f0b1cca3ad2742c087010a3b4c75c8f2b1ccb1fc4a2a950094675394519824701d3034404180e91d0e50a407c93cb1d1d03a607580ed01d23cd49e58ee89467199c51947bb81a2031c04180871d0a03b40748f2927923b9a2b0c691010e249c73280851da6020c742838508ea16b403080d100523cac77e804302a63ae408a84eb0ac21eea732c6671cca28ce2e086471d81) (q (ReplayFast.packedGroup 6 0x52948b281ed13fd20664c294ab12fd0da63568543004220ac294800510320da4a488afa86d3020c04281b7025a21ac41b8083010a06dc43586990a5220ec21580830a4e02140db864d26961f8c3a7878f1082269c0f6887306d1210609694aa9033524440c483b921e245c485893512351ab62a18021010620ac04281b70d3221ac09680050c9a1ab44879475122d1ab62a180210106524404281b710d604b4002864d0d5a21b4a3a88668d5b150c01080830a5202140db886b025a001432688370d5a51d44bf4837a27e268a356c25b000a1934356842b0bca15f42d2482b804252542a145d990d619ac1b081e7062e41222a1c0210a86001441585d8905f0014010882b90d619ac04180850a3e21022ecc0050c9a553c41b4543804220ac2a18871112a1764a488699000a193435187cd10322b844a789411266251ca52890690332b8443145d9804220ac2a18871112a1a64002864d01120214a4888190bb22bec43b886d1136217a2ecc5d9010e02144c2890b10b2059c0f3910e8bb3020c042808f0bb220bc49081e702ce3eba2ecc083010e17640f38fc4905f023c04480830856079c7e848199076209c422882f109e20642c0842b04b647aa44dc16703ce10ac88d48958d32001432685f10bde224c32b8ae126ea220600288810b8a246c19e89469103247c19e894a90e3150c41580e9004200140148019028622a441985c50bde22aa42cc90b04b6264a2a1c3d1105603a401080290032051441986992922150c41d886d0bb241122a1c02101d220ac00c8029028a20cc34c80d10112021c2a18827105e213c40c842b04b641ac8b2815902a643622a1c6990042020c042904510e2150c4db8993124221dc09a808f02ce3e122a1c6990a86235a419c8a1103a2254456842b10e120ae0448083105611ac292889b003200a40a28021000a19ac0428833108220ea419c089010611ac1dc8019005205141ce85250042001433580851066210627b88ae9067001442088331102211c2fb878710b24b1c669489b803200a40a2839d004200143358083010a13f4457883b293620ca415c0050a4a12cc44d848f0c9a232caec882a9197001429284b31136123c010866b0c9a17342e988cb2bb22112465c525010600a400c8085028a13f44579557109522be7c08f42913700144b285cd0ba62814aab89fe90e30224041808525fa21c488d81971f75224e0028a2f0b8a287a438c0890106021497e903a81d3008400282f9003200a40a48083010a06dca538aa2804323bc01080050a6a274a010c8cb11de03a43828871000a173c2ea85c9004226ac58a8004804300844b789610b0e168c1ce949b12b9008606880c7004212c4a8a4705800a22bc2e785d50b9222a44499581115503a647788cb000a03a445785cf0b9222a4aab88aa81d3226c06880c701d21c12452c7cd28e103a644d81fb114a03a446594a681d3006401488cb113607ec0a1887107a20224043808501d240cc834907911e60dc419a90730636245c485842b124123ce0418f91011241e4043906907a241bca49828310ee21b446bc42b15f5229600c80291196226c0fd814311de21c40448083010a235c4f8899510a204cc074903320f23e440b385010896229483f907b2c520d2c97448d7913607ec43881e5000a173c42289e50266574c988936705d231fc48d489b81a2031c10394b311de001406880c70402081c32688d72c5200941a5833b07a2226c32b937491af034406388d7040d23be06880c711de081c10094b511ae05c6a5a8c7f004a191c0b848ef91de52d446b962906e215dc31448ef81a2031c38248cb81a2031c4438e4e917b18cca5c48b5a9de52e2452c0051236173c492489d944a4d9a44dc0051482173c50f4881800a212c2e2884490e3034406385230a3e0802046c0d301a20d7c04640e986de03a2435c029003221aa36fca0f1382034406380290032255410381ed0dbe21ae29181448dbf020c04281b720aa04d442a4005800a23fa2d9c0d1018e020c0428207036e04b44e0865128e90c7621589a50a0900860448083077211aa002c00501aa00b41f9800501aa00b401083ea84c71024203908c80434edc4118021117a16cc06880c7040e00640148149010602140db94a704c61b7c17588a5103a07ac822831d20551b7e4448913154a243a2d9c88d127a24e4228890684c7034406382070106021400c8029029206dca539311113a566c44d4021804213fc34c8005117a035406880c70112020c0148019010a1bdc2088717040e052423581b70a5500860108699117a03440638083005200640428207029206dca5382630d3203540698089010e02148b39629066e185419d86910c920ba428e88a1128227cc4f042638d32034406382070106021400c8029029206dca5385f7116a2204431887110d6219c0f6936080431a6400288bd01aa03440638089010600a400c808504fe16cc37b84110e2e081c0a4846b036e529c2d1826300422634499882f112a08ac36f48c3850a0a0c82d48bd800a035401688ff07d628b41f948b585ae524a439c089010e02148b2831b2235217601c94571fc10016002885d10e5221e34c94c090e723fc06980d50626238c8fe867890bb001447f8823862623723d1c0390bb63f84369c74b0d6d001600286d311fd1dc68b5815d21bd) (ReplayFast.packedGroup 6 0x1a744c989959f3626547cb840108f213a24cac5bd08223da24c9c05b081211cc41e469d82ba3e0c7c88f89007a075c7c2807d048e3e3c0ee8f9305423e840ef8f9f01de06e406f80cb0ab2156c7cd899323921fec7c6861b0d9a12f426585ad1f2e0fd423c869c9327016c0dc87270e464f34a1a834100de3e647ca83f508ae13b24c6c0f501e226167c382171cf125fe38b8f9692ef11cc274496f88221b524b2c4eb07c125867c3815d12bb053c73c495982ba3e1a4aac2471f21253e0e981dd129724947c349479f3a1c5c7ca494181e613a249ec5bd1273122c1f9492782124c0210bc011029f092c7c840118022053c7cb40119f3a085c7cf86d11f2a3e2c7d080050206018c2d783f9070211e41ef876927664e243c192851f1a0ad40088f8303a24c046b584871f363e6444d8f8f01f208ee30e883a80233e2c7d085af1f3a1b447ca83f90702085c7cf847907be1da49c48767263208ec0088236829f3e7420a931d003e57d2005c1c900ba002c364939d279e0044a33400b801600340a748ef80fe16f47cb80611f42039406780cb019a031c4938e79020e040c47d8f9b1f0e3e3c238861d053a0a04477937a924f083c2de8f971f4216b407280cf007a100403786c50d5e1ac435a8f9927a6249c37f87291f1e0a74140826504620b0c2ee81170c3a0e2c7cd8457087d24ce2de8f96924f04247c380cb0b6a16ec490892582ba3e0a490c15302462ed248fd38b00dd246e1b6940a922f057443c491389d621e2487c761097a1b347cb85ad07c210047d0490b88e650aa3f8c1e10d221fc42ab49078bba09f247dc063020a038a479c1bf05421d5a05ac0b5018211c423784731f2e3e647cf80891b82346c2448f8e89f70a7c1518f8f28923e3210bc06302061b440ea856f0ce23e546e784fb042e3e5c7cd838108e20fdc7d08005091a038c14d82b505723e349718f8a842f14a410b44fb882a0f649db84fa91df06e40de81bb1f064ab47c248d787fa3e82465c3df115b16bc7d048758396071c43a8f82912b040c9cf8e79112a22ae01e88a887b711e41ed8f9e915303cc03748a19f1e226e1268f90894b03e430e84a4912b0ffc1fb8e791f3a1b447ca48938166128a444c07f2545220622b8df687b711d42388f991f3602241ed480d9f3616b414f8719288a11c42398f971f3e12247c3815d1f06077c4404719800600347d944898b5a075424480690b7a3e2c7d0829f000a1c6429c80e31f36040c73c840911123e6440686d4911302042379444901b3e840818e790b7a3e2c2d6880d1f260f447ca901b27160d02406c10309121a4437083d1084d1c667d085bd1f160a7c2d682b50c1a18142fd8f8d00fe0854942880d0e1e1e1444487191f3611bc446c6d51f3122260ea848907ea15542ac85711f36187423784a71f32111c5e7488182a653dc0918c6890f3054c7c1409788e23e6c249869129e212e404b487783724eaa43ad2af1f091ce639c832090e70b8c314810704ad21c6039842690db300419e8bea90d7300c19e8bec90cf2bdc6278b0490c72cac643485f90be0a141408fa890bf3e9414190c890b321645268139148d2166099813515d121462de848b0572546c1f9484fa7624232425c84b213e11347cd484b889e11247cc484581e650ec41d4841806608842d283c88297014c0a5483b8892298a0c0c18126c520de19b81d9066115a6556813914c9150e2f880d30ad2150cab1483388021e8a417c139026a29b2415c33d17d11c1609381848be7041c6b8454388fe4c2c2aa852109d9034e382814d0c521c1433b86550c86150c2f982bd0a5a17c4415851f0a4e155c633882f01a6307a417ccbf196e32245408cb902ce2852415c7050cee195432185430be618a415e852d0be24c2c2aa852118ce263c415880f0d0a307a415c7891056034c55e8d2a81a71a145ef80d3102d20ae65b8cb31976578c65a482783da3cbc2af481d820a206602880768a8717bc1ec86290a861c162b384f48bb30ffc1fb8f628a87338c33e445d88064a721e8c45d0a1e392a1b4cf7908024a7a074c2e104ad034e3aa9400804312742b240058e0a20641b48005004221ac4f885c92aae27a2010c8192922034c18c83d106d200842a1800481a71c140698699122e148c417882681a71c1440c83d106d203a4010800501aa034c45088890a46529c40e85d9111a58a41a586148e0b0084014801909fe20ac3829495028520ae415881906d2001434c89250b92555c48f47058042020c04281b710320f441b480e90e0a20ca415c82b063220640109491000a0da41e885438a861724aab8083010a06dc4258a23222a21d2415c369000a04b4415913f137520ae40c80050b92555c2d59275136120661b480051032173c47d4819800a19349a587ed13911ab6269813509bd150e0418085036e214443c904486d300840028083010a150c0db886b06d21ab44f783d10bde27942e289e88d5b00142a1802101060da404281b7025a193435683d128ea26da356c0050a860084041882b06d21a6404281b7025a1934570934b0fc6203c3c786ad295626da356c0050be217bc449865711021a1a1b4c5430042020c41585290a4e1a6404281b710d604b400286ad10760da45708819128224cc49c8b1d128d206632687e30d461e3c3e68819106e096c04480870856)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10247d046d792aa3e2a34dd34d0dc51a3e7cc85ad1b8102f62368111005e122c24684871f2e3e7c7cc85012a020e1405e4555888a148421f43e1804600a400580e50bae038c2408f9a85372b2c1f1423780164eaa092c5b70b7e192a05ec4330632241a059c02f053602cc12280bd1f06048c09280be817b0a6c05e802f01660914301860107c23e5c088868f001608dc7cf85551f3a15bc4b0468f80520a6c011800b017a00bc05982450c06038c7d086010b5a0f847cb80c30062006c36b876b09f60ff41ef896507023e7c7ca85570a42555c1e444fb9f364e7c08384319f0e057473c43e1816600c449e40bd81660a6c0178245017a122c7cb84871f320e142468f9f09023e6c05980c3022200c400d8023005216b47d083fd07be1d8c9c983e106325894a8080bf02523e121f0c0bd0c160a6c017800b04fa3e34152835f1f2502f6059829b004600a4017800b01c602f413e8f8d053a3e3c1f088ef1f110f861718612817b00a414d8023016600c400d802f2c4a02f416cc245017f16d466340bd806200a4011801b2c4a0c64059829b022200bc005812509b204a47c184451f0a3e6412285ad0b7a3e5c1998e6528ee3e7a059c29b0062006c0118029005e002c7c582a7053e0a8c7c98f8f1f1a13ec7cd80bd2836038c47d8f871cf202fcb1282d904ee0b347c492d90c2a184c01e8f9f0d1e156c0598125124902ce2d680c30166192c6348f971f420ffc36295091f32111ca7842d99f160a9c7c980bd05b21fc47cf42d99f160a8c7c685eb1f3217741538f93017e0cac7c28319017a008c27d8f9b0186044428095010dd21dd42198431070a4ec47cb87171f3902fe7c5829f1f1e002c014829b017a0a9c7c9802301c60a8c7c6802f24460b641aa40bd9f160a9c7c9829b001602f41af84871f32122c7cb8385091a3e7c01184fb1f360a8c7c682a71f26030c088831906563e14a8086e32766235c46540bd890e3e642458f97070a12347cf802309f63e6c1518f8d054e3e4c06180bf017a02ec14d8111005e1a04303827d06320cac7c48f85041a1404a8086e30dd21a6c3d5803d0a7e39e42ad83e089f7002c24084fa8dff1a3c2f4864a8d3b070448544e591f6038c73c837f8212256211ec5ad0b7a1f847cb405f853e085c7c380f5091606f402f8415047a16b41f6924f07b20dfc1c48f991f3e3e54a1a93b10eb2271c7d0423d853e03d410694670e0e4e243ad823d1f3e11cca7e8081111908f624586d52a5a0fac7cc8f9506fe13947d04117855e4f7a008cf8d00fe0a049bd400b847a004408b8f9b00163e5c06f8405128d004608b8f9b002211cc7cf869d129639e234ec1171f3600442378f9900163e5c7ce84150da90046008823d9cf2002c7cb80df01963e7420a83eb003e01da008c0111f0e08f403e8f8503ae249211ec1171f36175c11e869d1f1606e44a794448023045c7cd85d7047a1a747c581b90022073c0e98e791f0a3e4c03e82a72889175e07980f713090f8610b8f86847b16b40058f97047a39e41f084c7882a3e721f0c00b1f2e037c1f8423d8b5a002c7cb81b901be131c1f083ed249e0e247cc8f95010208f2263c69d129e3e2a1f0c5ad1f3a002c7cb81b9081a3e5401f84e90102257211ec03f09d1002e34e8f8b00163e0c0ee8f93054e045c7cd81d11f0e03dc11e8e7907fe11c42638550847b002c7c1823d1b950b1e1fb90da847b045c7cd847100163e0c0eb8f8500fa06e434e8f8b00be07447c380f703ba3e4c15386c927660f847ce400b822e3e6c238869d1f16017c0dc82c71f0e03dc00584eb1f3e07840ed8f931f0a0a9c03e86c9279e08f21f0c3f508363e84a308f94847b1a744bb8f8a8017045c7cd82c71f0e03dc238869d1f16017c0dc800b1f2607647c2807d098e08f436493b311ae0f8211ec69d1f160a7c7c782c71f0e057411e44c78d3a22b47c5400b822e3e6c1638f8708e203dc34e8f8b054e22b400542c7822e3e6c238869d1f1600440e781d503a639e47c28f9f1f2603cc27587f8822f045c7c7896f047b226c73c411792de39e408b841d1f39045e06f80cb022e132c29284c6822f25bc73c82171f0e03d434e8f8b053e3e8402f81b90196186c7c485d7041a4b9403b81170b56007c4b582c70e4e1c8c9e7875728ce08f42d692e71f2d0b1e7c380f50d3a3e2c14f87fb058e3e4c0f381d9036e2a5a2ebc61b12de39e49728fa1022e1a747c58f89041a0af4127896f1cf2085c7c380f5053e3e840658f9500960fe47cb8077003e4b9c2d694670e0e1c3c9e786ff0e961c9c11985d7058e0be43358361062d25de8538f8892df3e8434e8f8b12ee25bc0778f8703a23e0c0ea8f9f03a63e4c11f8f9701e23e3c06f80cb1f3a10442bc89958c4e132a11fc5af080213ac7fc8013047d25be4bb869d1f1606e44b78f970b5e10046cd894f854e253c7c9496f8d3a3e2c4bb81b912de3e640408995129e3e4c15394630b5a4faa4cac4111f39264ea28827c92ef252c7cf84791f2e11dc7cc896f92de3e7211ec0c30d3a3e2c2d7823c9297077c0ea894a92bb37047cc469d83721a747c38217039e07540e98e791f3a3e147cf8f9300fa3e441238fa11f1e3e2407882a1007a265420489768d3b25740dc815d1f3a03bc7c18f9103ba075c0ef82471f263e147cf8fa11f123e3c150807d007a) (ReplayFast.packedGroup 6 0x5e47c5829f131a518a060cf9d046e3e0c23682171f2e01a402f8e79001603047cf847308ee3e6c7cc84112742493c0ae85fb092a3e1a060c2371f06030410b8f970166263402f952d1f2a05cc7cd8411086212249f5417380be39e406082171f2e02cc0bc8f8b08de10147cc81731b81085e04b800b042e03040a98342842f017c73c80b3131a05e47c5829f115a085c7d04343816605e47c5829f00be39e44c68f8306ba16b47d08217100e11e47cc8f9f08620d0c7cd850f0e810d767c183431f3602cc0bc8f8b053e017c73c82bd00163e8424085af08020b7440388051f323e7c218857106ba3e3494293950d5e0d047ce8f95082e115c262435da0461a5c2f5802712da507c4664343816605e47c5829f00be39e44c683ff08e222b42a84179857205e47cd80671f42002c00293de82f3019c059800b1f420014071834309163e5c0bc824486873e8449985ad08da017c73c8409016618744c6800b091a121c3018f9f1f3250cc3b493b30e521e0c25288010ab23e1c103836115860b247c6827f09990c6e01f8405108902ce0598f8e86330ffc45440b381663e8208bc20d007a22a411887030d6902ce36b80b3000a002c2d78f97055e266a059c0b3022e23c216cd161007a247a08bcf910166045c0348067078a017c73c8f97080201947c180d9012e002c48d836d1f3e0d7423c89651226072c34087670f4e1504185855900b1045e02f8e7900ce3e2c0348f97022e025c0058f93054e3e7410b8471122e3e447cd8f8706e64f2a10bc4010aa102ce002805f1cf2002c05982af1f36038c2eb848b090e3e5c7cc86c5029f00f47c4405f91423e84002806300be3e6c083800b029e11f4071898d057a085c7c382b9056a0aec7c58f8d1f260d8c7c487251afe0f5a0a7c05f1f36041c7d08005042e3e1c031800b1f2e053c24080e305720ad415d8f8b1f1a3e4c94293cf0e4e47247c4414f820e3e840028063001616bc7c582b927bd017e0a780970016017c43c429b853e11c41fe85af094a1e0c9d993cf0e19017e14f898d1f42085c7c381bd00be3e5c23883fd202d017e7ce805f1f11087623883f728b905e62438f99091a3e7c46b8385010201842eb846d012e002c10e8f8d053a21d436493b312260f720b9c48f131a203208bc0ef1f0e26347c785d71f36002c7c8837327963e72062c1c1286902f60e488771f0502ce0868116812f00c41f98f97012e3e140938129016611b423c847508e23e7c7cc8f9b0a3611142f3864b0d1a18442b68f9c816702f47cf80b3131a05cc1578f8e816708dc7c18f9d017a3e7c05981bd03923e1c1348f9281670fcc7cb81791f160a6c06288ad016605e4a318f8a85370a6c03f82b51f190a6e0bc8f8b046e3e0c02e80b30d924f3c15a92f31f1905e611b8f8312c20a6c07080cd017a3e7c04b8f8500163e74338856f02f2153a14dc0971f0a04a4093802f05b109a624686910dc105ce0118029001603942eb80e308fe3e6a05ec0bd1f1608dc7c181cb07e63e5c27580b312aa3e3c7c8898d049605cc73c8f89007a01bc35b84c709d21dac2d6911882e7092c7d084011cf102f605e8f8f046e3e0c0e583f31f2e13ac0598111055e0f849ce80c5812e3e14018802f00fe02047c680c51f3105b62f58f70817b263411b8f8303960fcc7cb84eb016622b405e40c5890e17ac13e8183088902f63a38cf507c5025e1f98f97046e3e0c02e80b300fa070c1348f8b06863e3c062898d0b5a025c7cf84eb08f21b3c3b5829a812f02f47c980290686008c0628269046e059466d83f31f2e05b423a8f99012e17020b6c0bd1f261a4401483431f1e0c6c011800b131a05b407182371f06070c03e805d01660444a04939306be0c640b984ff139902f61a180bd1f1d0d0e11b8f83004600a400582af07c213940b6c2371f06070c03e83f31f2e0174059846d090e123424086cf1f323e7c7cd876b070a13ac46b83dc818b3e3c18d83f31f2e08dc7c180230052002c05e8f93018a11b423883db079e038a062cf8f017a3e4c4c682371f06070c03e83f31f2e02cc088800b273a13ac7cf8f9d018a399c31440bd863626341348f8b046e3e0c0e1807d07e63e5c02e80b3004600a4017800b09f650249f887f90e4605b49c9876d290213ac7c683191f3e3e7405e827d01c617742f58f99070a10cc27f89cd0a9e1a042b7834306c63e1a27dc3f31f2e08dc7c180230052002c27d43cfa73e10c218dc98d04d23e2c11b8f8303860fcc7cb80b3022200c400580e105760ad47c98f8d06361a6c391817308f211d427f8f9f1f321114304855685570aac122426984d200bc5b1433f8d222732134c70f1f4105b61f98f97046e3e0c03e81c3022202cc9ce8f9d09d63e7c02e93f1290250249c98269067e05b47c38361031e0f3a391c3f31f2e08dc7c1807d03860444059939d1f3a13ac7cf805d27e25204a049393243e0c6c987818f04d20d841e78f868e1f0fcc7cb82371f06008c014800b05721c3c27dc46d08e213ec071470f85720f842d682371f06070c03e83f31f2e02cc7c8824b284e39e20a7c14f1f15131e05986cd1f1a01fc27443f3891600c41f582371f0600c41f981c31f0a049c0948e5287e70fd411b8f83016600c401183f30b5a131c73c8f9d02ba10447c38f9b016a175c38785bd1f151c3e38c94628e0f)) (q (ReplayFast.packedGroup 6 0x40ca4bbc1670ff704ec3fd495594de2554538496f95a617445714965a92e52aa4b0d117026a04cc5d0495d867a2ce231ac33d0ffa4f0c39a86351899256672d934e92ab0cf453e494f826621dc31d93109297415c6d190c491af197452147fb9ad21fea153ccf91952235c71e42a5854e0a948e948ef91de33bc0f38ac49257086449549479c56559c571486d90da31da49ec6430c92264a499c12327b52496321864928a23dc232bc65718a5247e5338c8692372f5470d4917ac524cea43ac10b10e9235e0f688d68bb30ff42ec41c5838a3332489c4752a6922ae20488aa8fe304343f8469b80c61a6a163c471058d025e086809682e3149c0b846a585b60a422a0c0391fc111ee23d86a482c3121c0b041af835e1502487c41d0be515460d2855083af01ec6ee418d83ae0632232c10108c912460308490921734b46a285371a71241e2f6848b2a790d8628d83608827104c2f941c980ba07249f844e58c7e191c27248ef83d207b45434611875242da282c4d30fc6526c3cf86110a09235e5e193f722a1232e2bf95e30b86568ca6748ad826a4152454c2df03ee0df2450c2e521fd226e32c94b8912b14cca8f4267884e099c212468383aa1a0a446c16729092226ac586bc90f3134443bc6511af921d624080bc90bf193c1f04845941a1d3a355c1350d564d5a406c3a909a204d4a6948078c9e4d3a402c2b70d9a0cc23fdc13b0339034e06990f28ff314941e047718ee23cea3f8c48113291f8632786511a451eaeaab898f28d653d23d3cd1b0c511dd603f93d68ed7015c1e347078e0e217c7d347678212081a3b1d1b3072909ce13982268eb7015c99681488ea3455c867815d1e210ade15b8244842b08546ed439988560e642ef470d8e1a1a4a3a3c34b0e1a583a3a0c47109451cde3298ae68e4b0cf49f3472385be0df238cc15d1d211c3e291852725dd1c361bb8d1b06e91c1e045885f218e0a1c86b4703872a0faa374c01d005e051236bc02f0066593c8c783c68d9f2dcc364cb6b07522db22b4c569026a04cc5cd46c581fa02aa357c73726911a6e08194dc8d2f199c349468fa7b21a4a342c2a5054e4552142d14d1f860a148aa461188924dc22f3c2a71281175e23b938c840b031c06882048b9b51ac5e283308ae3046c0c3456d80a653422a8c11b039e061a2a0c0fd0a1f014c05344fb85e21c22272c39507dd131e5ae8bfa897b17b414b84872a0512565ea8e2c8023004471884950ba6173471744959c6238ec2cb8e3115dd12360198489856a09d2241d1530b3645f222bc271052d10ce2148bca88630b6c314440b8bea41c21f9cb8d06150f8e90e8d8c87c3079c9a743db8c66490a1ebc2d504a10f3e1e78135027229a21e7cab102662e7a1bfc135027229821b9cb35165a127458b42b98112019c15c956c8503022424293fc816702cc7fd8fe305023fd21b7cdd90a6e38021b6c1cf0ea10d860ed89c286bb3944add43438546222218cc10d25e109a673b916e827f0bc409f830a847b09c42f64237887217b210bc101014905e6328948682e72f54342414f88e607343ab40bd8576503205ac04f2941002623980ed089614040b786e9272e1dd435f842d0012024a059c0b3240a0a148d740b3850e0a0c8d44097855e189c173405f88b648cc00f8adc807f03dca4e4011a1764f848728d60801f183c30b84870bd9002e11b8f8300be39e44ac800b007e04247c782a11f260a747c6829f1f16030c11b8f8300be39e40078f9700221abc48784eb1f3a09a47cf4011807e04247c7800f1f2e22547c4400f80160a747c6829f097a3e2a005c03f0192002c00780b5273d003e11b8f8300be10c2005c00f1f16002c11b8f83007e039402f8e7900b605747c3939f02123e247c7809701663e7c05e8f971f422254275861d0d5e243c00840c185da0c2a05ec00b001e3e2c04b803f046e3e0c02f8e7902ba3e1c0848f8f1f124e7c072805b1f4212f430e80108167002c11b8f8300be39e40ae8f871f220dbca05409780be39e411b8f831f2205747c3836f0396502c7cf400f9f120834a518f8900be39e401e82371f0600fc0678f9d02ba3e1c9cf8341063225fc7ca400b846e3e0c01f805f1cf2002c1bf8f8e8017017c73c814f046e3e0c7c981c900be39e402d803f01ca003c3ab86af012e002c48b8f8701664e7a007c2bd00be094401f80bd1f0e4e7c02f8e7900fe3e34007800301ca1b347d0840900de1abc3b0823c817b017c73c8237124902ce02f8e79007e0394383806e807f085c7cb803f046e3e0c0e48f9303863e1404280690396124c7cf403f817a3e6c06082171f2e02cc0bc8f8b053e017c73c898d02e63e5401f840509d21c64040868e82e70d747c680870182085c7cb8069016605e47c5829f00be39e44c6805b00160e240b986c901023e64241953c82e7085c7cb834307d60d0c10b8f9709063e6404083ef0b5a05ca1aec0bd1f36030410b8f97016605e47c5829f00be39e44c6805b00fe222436485ad279a0d047ca838907de0d0e02f8e79017a3e6c9e683411f2a085c7cb840d1f390d0601f8405115102f606082171f2e01a405981791f160a7c02f8e79131a016c005847d1f42001407182b51f1a01fc05e86c911124f342d6834108163e5205ec2171f2e01a423e800b1f42001407182bb017a3e4a0b9c0c10166) (ReplayFast.packedGroup 6 0x55c49a8c1082af17dc69d8d4f0be235442c1842b2709018e0b780631a1e342c26987e126ba4d1447183132b862daa031c16f00c6055c68f87d511c60c4c1e5813916dd055e031823f00c6055c6938d172935018e0ab81890fc2348c6a88d3b0856134c6a9896b12ce1ff4351960b25b61cd43e5877b0d52059c0b4816b0a5a535c54b8d4f00c6149c2ef826104be351c2c293810a62420c31183ab01d64e3a0c4cc99192a08fc649416f9816055c0b78d1f1a4e08fc691416f82ae1f840b781890c4a1f840ab816f03120ea410c8d4319ba34fa10cc7e102ae05bc0c48219143a08fe2158a5484330ea43e18d5d0d461efc35541899aa2354c69d842b09a6582c351935d0fc605940b3877b268a1ecc54b85271a8e52ac0109083025a079404581b682df326464a8c931936327426985cf0935055e0ab860102de1424606860103120ea41888935031308fc0ab416f8c02086464741578c0200440ab801102de00440c482d90c791aaea678631206918f61d48d411aae54843e0878f108d189649a8d4085b30ea449a82d88c3f00bc4cb4219992a086464845099a16343c26987e11a2634542bf831f16d60bac96a86611a190c7e189830d025a493210cc3a90432326a11fc23f1a750c466a082d9948634f211fc7e109a61f8c3c787992b862dca10cca43192d055e68c81571a2906266aa8d530ffe353a0b7cd291a4a055e32c903482874a5494480db8a02450206bc2af01fe0b9a064cd290fee3552034c2f505da050a033d35f0ac9018e34b833b063e18e42f0405986560622013c01702822e5a00bc219004e018c00b8311061a016470984f1025a257cacd895a802f018c013831500c6009c0a68063149a005a02cc063004e0164032c31112c5018e47e8a3d2971008e8a791b70ab646d200bd5770432257c01380c900d201940318023002e052444880591dd6331409c81fb0ce22982013c0d70a4e019c33584f7004d036608a84ff02dd019e47e8a45004e019c52340d7903e234c522802701ae23942788651026a0364a6689d481b31aac46c40d7804e291c2ac8059062613da033c3131499009e0138625043201a4033806301ae036430086672a1e036c0ab842512e6257c4b889690cb6173c28491ff1efe438407882d882af123c06b8625004e036433380db11ee28f4a8793490fe61aa430f85cf11d5036e06b8625004e0364a7288fc81b3055c47e80d900d2019c06d90951b761fac6d388d911ca14ec28f88de81af189447840278c4a086445f806900c6009c2fb94e512da289c2128a6f091e23940f685650f621fbc96289ca804f1894523821900d2018c3ee802712f228ac211842514de17bc31388810c79009e0138a6f1489009e06b80c900d201940318207004e572c49590d3232e430c77b91870fd604c423c823e804f239431280db00d2018c0138425091e12cc42285ef087e189c31ec0d70192081c4728625043222fc0f6806900c6434c77b9187231a45a423a863c908b22fc51381ed1efa45423eec2190dee25b4537831300b1189631287dd148e08644808a6f118d1f7631294e501b216b406d86168c4b26f444d8219117e0364064806500c625d450d8625108a07b44728a6f05ce21ec73a462580c601a410c8975084a123c211839d0afe16b40338251057a0b5c51d8a7d0fba1892422ca1b00c622fc0338251057a21141b549bd913601a40318a45084629a44ea89bd0ca20e74ab24a69948a2a0403180c900d2109421183b901b613240118a470626330c0328a6917b12a065228a6f01ae032410388e5117e01a454049018cee0c4c4804a8183da434c8c385af232d29f62e785c3144d29be034806315d516662cc8dc294d301a403185770849298680e907709d641fa523c023002e2984775814500ca018c1348a4714cb149c27b4a638ae613da530c0d70192393a526c4f100b1291e4718a4525ea36e2522c219118d055e06d80d900d2019c33281569487193cadc4a418c960cb47344747869658a43a34a3d8cb62362519cd110e1917662ec8f7b1b564a82517c5ed056a39a22ecd2810bb23db2512cdf3275a55aa4f4c9e90c3d288e22587d8943f287c0ca819320a5287e00581911fa528766ad8e372ba2392250ac0852b051b3e3678b9907462e1a4f8d63313e22eca507c389081e033c1f5445d87f21172502d293254a0fdc959448580f602047dd43978a2e12141cb40c58ab60312500c64f0ca2371232bc65b0cad1b0e237844b09421b0c04a44d789b2135c01a4623893a188a38ac4690e2900ee03785410076002a4ffc271052908ee2438db081f303e4201823a8d8f01f436340c588de03dc062941893e70764194870493e32f2429d8ba693df378c71149eb8a6614bc69b49e98892177a4f2c1c1039643124f0c063009e432a461c8c30015275e7238e4d0b8638fa4e9cd1b0d25132e08684ca939301fc03d8fec938703bc0738fce9383244ca2582fa93770ea499594ce936f4ebca0e49b18c9e19fa1ccc4d502ce0e62474c2eb11d126ae06780df03fd09be2e3857f1bf5089e1378226934f07a46af49a5a682462a4d1c13912c9266e24084ca8f174d2c097c7af0e9e07b4097878a8dfb1a5437e8230825f04bc2af499585ae16ac3148465053126360e9868e86b70aec1ad498582a20a4a417c82f156a04cc5d1497f862e))) (q (q (ReplayFast.packedGroup 6 0x2316462841e93974ffc19848b587ce0f1210cc8b50b92272c508864d26961fb42c385a7073a08649628c32942322d42e78a10924b38f42e28e448c7b0c3c31e475f861e0b4c2cf8307124a0a4231ec6670c1618f21d7c0150ebe0eba526cc730b8a31e24b8c1e90ac922d64b888b48c2b120430a46698cd22c9a523c3570406078a47bd5a911ed291604f95c0947b109421383e7079128ce16b8a3329e928ee0a8825094671b344b6486b803a36520bec03100361abc2ef826b02fa038a26cc86b18f905fe26c854b02fe14724b8c9712972196e32c865a8c4700143114a2b96e2188a1b7c36f0a6637922cec64705de0bc42ce85a289a7134ca564a2785c250da50dc307061a05043084a1585c2504c1be81d30bf60d7a503c25b22c508fe177823e93bb007c05247dd86ea18a43ee837c93ab188c2d2864716e1274ea7a82d70d9a281c14c49cba972196e32d8c4a92ef023c4bb49bd82764f1a4cdc6ab1789265e2ff824492f32ddc08082948ee71dcc87b8f5908063d9a4bbc135001525d667b835e92e7051c005463d8e1a1fcc31e872292e317dc43d496d957209424b5c607087925a6593814492cf0b8c87f495fa8724d0c264495b9a0a266a49ac939084124ae0f38a8486b707641ad44b98a5e389a254c4b90952038a483d335164d2406a63804d015a108400f893889af135c28e48fd8902189c25f801706f123de4f78dfe91e3148c0a348eb9986375c21348e581962f1a46fc4ad097e038a46cd1f7101d234e1ce932e918f09b414848bf85ae50da1edc13507b50c4618884268317046c0c548bd84b648222ccc4d10b311836306889b8c16038a1ebc07507ad053e150814e9123046c0a242eb85d63072409c1d310260802447c90b0a6614ec697415780c6307c60a815710212236301860501c521de43b8bf49103187493c487b8cae52e243bcbb9183d21d68758f5302ba45ca1aec08f06b91e9e2a7868e8927124c3d34845a9ce142a40fc25b0e39207616582d501c51ffe7b882948ff714044e044498ff61ffc22584491ff91ffe91e844f1ffd1fee800924b089a48fa1e9c3d30d551f8673a91688f63180413c416f84a605bc12742df8b7a09420fec25302f32074127416f820a01da0b5d1b30e05018e0318179069658a40b583150fc105ae606806302f205ac1a5816f16ca508a0b7c06302f205ac0fe816f06960b841bc8201021618a211fc6e9061507f6031817902d60d2cb1482e106f207f40fa81f882df0b841a5962906f257f40f881f882d705ac294816f1a6a21e454e416f982a08fc0b5852905be051c27e816f215604d453942df80c6167c0bc426185be1ec20b5c23f09fa098460a816f02d6302a0c4c0ff015505e66068bf502f259240c44017802e28523f9c0171465135e00b84d68e8f005c3a347eb802e274a3f3c017120d1f8600b89dc8fbb005c43a470d802e1c323d3c0170f4d1f5600b8a5287e7005c1f94281802e0a0236bc0170dad102e00b840a817b005c05e47c3802e46b23e0c01723551ec600b945a8e9b005c7ae4743802e408a357c0172c851aae00b8d108c7b005c6b34633802e35aa0fcc01703f118c600b8d1a8867005c2194625802e1d320bbc01702ed188e00b8b9c868f005c1a34611802e2e322efc0172c55167600b94d48b0b005ca6e4539802e500a29ac017263514c600b93ba8a13005ca0d42cd802e0b32255c0170e8507ce00b81f28937005c3f34493802e14e2190c01709250c7e00b930281c7005c0714311802e12aa01ac017006906263f08311031214840bc85290fc20bac6a58a9d2bb6350a175c7e105d50c461758d3482f314940bc8c1518160ea409a83ca84bf422484884eb203d05e60bc852704bd05e63cc817885d74d74ab78c0e82f3149429381790fc21f8c9ae878f0fde0bac0648a9d026a1384269851f1a850bae35794b9075218cc43b8a8e84bf2a4c5528a58847f1f840bc825f0a4a05e43f0954f047e35840648a430c02356216cc1eb15d9098626183c1018b358468c80c9018a352a11fc7e12a9e147c6a18d19047e357212fcd352b4a34ca031c0630a3e59240318521031234a429a8d1c83131f840bc825f26ba370c9a286332972062212fc0c9075214d46864219917a370a0c4cd192bc634d20bccd550a6a34c20b5c3a90c2218c431994cb0b39031624e928a80c7018c331936d181a06240b580c517be30445fa8a7302ce304c59e81eb0ff503163cc806380c61f840628d1f1922149469087e30f3e14a45488dad1a39031660887e1018a2f7c0c4816b02f230549ae87ef29c617dc60b41898a52018a0b5c52500c503160b4936f181a05a403187e1018a238c0b587990432097c5b782eb1b4a062212fd49b0b3652bc59e42199a76268c5b9416b9926134c3f1878f0626570c5aa40c582d2018c5ef82190a5203145b79483152903162948219018a32f45bc825f1535031610c84470fc205ac0b384d30d461ff444686a9267a1cd429687952ad60ceca46862106420c8c14e8b59111e03149a7425f83ce25da10ccc1109a60c7a0bcca9d1a96059c0bc852f1a6906262948a9482d714a453941698fc205a40ab816a82df173c60d416b983a05aca77903482d71f84ad281699aaa4d2c3f692c51a61055e60d85cf1839018e605806302ae347c69185f1047e349a0abc0630fc2) (ReplayFast.packedGroup 6 0x24942e485cf1c65252ea028e0e92372acc6da8ca31ada0e646d4480d96622b7c71b8df51b9a20346cc408d861e023418648c59b3a37445718e3b101a37e21b8d47308690c4653393c2859f37f46cf8e3f1ba62034572408d81d201946c686430c8e149c4b4807313d601946c6864701d20c3c98b86430a4e25a4039888f14fa2314046837104d10236167808d06ee07d418848c5861e03a40328d8d0c8e190c293896900e60b3c4478773061e03a403282530b7a213e2b984208fe7190c33c84f6886f10dc2f6450d8a1a38aa2d3c8c51b3114366df8d871c422a8c71244958836095221ace61083d0ece6ce8e3b1c8626ec6e8436f9c2252ac6e3432f86924d8a18cc46307910ade1b78c7c83872b8c6e88e19195e269c71540e9861e4c5c18382ef01d20b846a4824f056e17dc50a40e9861e0c341838643110e03a4032807503860c643f9837d03622b0218cc1c3061e0c341978319036a567a1cdcbd5092a246c2978dfc86330c3c18c432f861e070c127839b060e190c33c84f701d20bbc5b1830f262e093c389830d060e190c443806500ea19e41d98cf70b4e28441bd832f07cb316c58143b3911a07c41be439b861e070c18cd3170631070e187830d060e190c32382ef110e03a44f0806500ea19e42ce82f10c9204b498b8249059e0b4c13a884f1296256c38687f3281e181c27b925b0a4608641f2846d07ea301421a839b07661064a348d8b03863214462842b1652143470648c59b9a39045518e36838747e490c914720224a6488292a90546070c0769016886b0e2c21a88c492b70194187830701d20c34321864705de221c4f0884f262e0b3c1698275001d252e187830d01d2019403991d8918b3704462484f87ce2872074c30f01d20c3c12b8065061e0c1c44382cf109e286c3b986430cf20f9c27b8423084a0ecc2409438909f019418783070c8619e4443884f03ca1674540864d09ee109c2478a112132256a427c30f14fa13dc134484b80ee013c186442fa1f20fdc8804037885e00da3b9c30704a60bbc1224723a3260ffc8c447199296057c71c40c589860f0406241579096213c8454065aa960c3c0ab806502824f14391807682af019429384f51c260194294815700ca2b14187852714aa1dcc56343e39f5a1c647ea415787c6055a563ca111839055e032852900ca149c56284c3018b22f40ab84c3018922f645e8ac7080610147bf4ac79eee101c9594ac580ca149c2948ae105c207dc5bb4ac39b463b2a485c90b1e212b0698f837c80cb0c3c0328307061a190c323804f12d1287612483c480cb01944f5c30f04ad01961878065059e08fc540830d2912476400f95f513d656c2274c94109d2039c80049eba76e13e467582ea92eb4ae46ce8dd1162238aa485d1df07fe478a032c06512162b8418793c50619242e032830f01d122f6949928b08123d7a447c05712d1204e2bb93bc8453118ca5d406584520c3c03284f924b6086450e4229845219ac27c8219061e496a3b9c3c309860e24832475f8062007c0a24697a3b20c322ecc0cd01ba0802053c0a7019a264a2d3c2bb12e9167e447890b13d6353223ec7730bb10c661be881306e908a6114847d0632167c114860f0b4e1a5c2e88c748d2f1a5c6204319861e0c6234bca7b0d2e31d218cc31904521d7c443863c8ebf13e4aa591d9003e015c02783ef158249022cfc22909f20c3c6e88ae3026a41f4374875f0b3e2cd4657827b117908a611493b70c1d1a5e09a84cb874e4caca704319861e0c6224fcab31b7e07a472f9572863356bc18c847d899634d218cc3190d2e56bc23e837709ea4c7c7059253093e256e5648dbf10f2379a23ec4f508fa45bc1b88ac288fb0cec27a8ac512b63aac2459253248e127c1fb8dbf08fa197c46c8686958b38b40f48ae495870df498f8eaa8d2f0c64ad78e2b15c637e46e88e4d0cf723d49ac936a863313d45618ac506320ddc98f8109040203740ea86970c250c6627a8ac30cf60d3c1b893ab22de439c23e831909972a7443c8d2888fb379c0f48aba863331ac24f925309960c6423e8ce4958b0df4910931f0996494c30e925a958719ec64244cb8996382c1be4ac19e8a0fec9234a1d9aba392450e85cb0b4e390255ec0570ed600c40a24ab1aa222a06540830c8dbb1b740b14aa38b8626ee2bf89ba8c6f18dc27045a9861616a4323964a8b53524418583f30c8e56321dbc64705e20bbc2d483b7077e00d24eec9dd08d52a6e19b88370ae1231e16b88c6952f07a45854a9583ce2a22549cdf120692a3e54789d293ab52444ea4a9191be18a2547c995027f524409f843292034c9c4804a89951207b45634a839506079caeb8cec82fb00a40be41578cd6055a543c6531b410f4e1a583d28daf00ac36b4a8581ee2a1202cc1d900b1121603e84848c9b193450045e78362051a058c32b016100f601e85e68c4b58a431248f38802382236bc01d0dad03d607a88f2807f070401f4841803a2102004c1c700111f06b1487c0950b070481b47c3ac521f0a357d6290d5d2a0e54181ed1581169e18785870b4e552c540c05723b129f608c870905e20c224e5c8371395027604e955e94e70e6c32085c094df20dc67f4a69a4de3d5c1fd926694c30a6414b82cb04f929661c794f894ab015c1864a5386a60d44298498d931a1a4a508c2192a6d)) (q (ReplayFast.packedGroup 6 0xa44488209049a01d4189808d0a4209cc2478419083a12c444682030a9a062c0f1871f1cd60cec074813117aa316458140e984062a348cb848301d109ce038858f0022012403989690a42051401486550496093403a8305011a0c4c139839d0836103c4468891025a0a7c1ab82bb0316156414d429f8666319c961857b297205ca139c071002201240398313028a149427b8434809309cc3af804900ae0c62024c071062609cc5318273011a01c4189801100920b042b6812d059e0a6415e8357054e218c14f927c859f193443d8863137605a2160c58f0962148425a84f722ce062c21184590fcd09ce038858f00220c4c3af827300ae223c1e482c10a4a13da160c5b908490aee15584c716ce218a139c0710ebe0c4c18280110842109c27b851f04e50a7e32692df053e3422153c64d0cae42c2139d2ff18d103162c78272809301241ce8071025a163c189888f0caa2b02024c011009203144278422853f299c32682bb25be18ec66a8cfb0b32337a116c4cf057505a65728b371a12079c167412595fe4e9a062c0110e3e01241f3851f018903ae1d48c40818b01c4182808d25fe0494128834d158d012638f8071060a0044189808d00920b9c12880c509ee108a074ce2300ce33f2062c04905ce080c074858f082216fc4b4805310f60a9a024c4f7084d0046062852700e20c4c1c98011011a0be40b485d52a0e093412580c100920144386807680930d5c27d91bd1ce2421c803922723de499c024828701d6083414f822d0e021af43938d91269e0b020b4c07106260e4c04683050ee6013c03b80cb019e05a455e801107e21dac2464393818a149c04680710626212c126824b072628441e280c110c60d5c60e950706160bc467b8d0500da07fc0a98fb512de421c877815922e90f1604680710626212c126824b0726013c68280768727541c14c83c701820c2c32183c50b1e0e4cafb43c7809e0c142f9807701961dac1e382eb019e13e43af83eb08b9212e06285270ba9089e2c78241044d0b9e08693a719a20b9a3f0c81d04a11c1e07082352b311586383815b0ac109ce12082728e3f0bb434c89ad04e20b5441b888c8bab175438f846307811c7e04687e106ae01c4189871f02d11756038831302d217543fc80c48fc303043b9c071062605a43af8abd0ee613e44f5477380e22af418985d502d11c7e42584f913cd1c6604b82508bab13e445e43e39b8a38346558ad31aee33ea153cf0907c61f841438b02818b01c4189808d054e00440629507049a092c38c84fd031e0be48e89019246e47fc0219479050e083444442a780e20c4c04680c5049a092c4a385d505d60d5ca8384fd15860c2c1e2871f0a520f044ba82a70ee6474491b901905320a1c4334ac389fa063c17583572a0e4f142f98529078225d4153877323a2465c91b902d2031251e04680710626031438cc5d504060bac1ab84fd109645cc93e8a83054e251a2eac2ed0182013c03b80cb24c206ac44845d38e322b0c75742a78baa174c1538e1e928f17444a340c580e20c4c04684fd018a2b2c29484fd05d60d5c101884b13ce3d4c8b98abd02be4212565c071062613f4062852901821d7c55e816919d6513445e4ac78ae249824bac9750ee24a2a10ac5af04292b1600e825694d352c49074873885221cc03b8256910f014497294fb00ed18be20d8256878f2fbc1e383c0891b0d5c096862f091a29a4487927c9097255415581350c5d10de5f0833d17ed0f1e1e3863f086d1dce27e927c80e301c4293888682df095c0b78773109527866828a0492c721ec4314887a62e258a15dd24d188108d615d95d4845f561c7204007845e001c11a448d891a221c92f840324d5123693789e124f510de246843692c7258c5624a73836a0a622c8c59114e52b1604684f706ae2844431923a958352e43fa4a05855e0b9a3f9c41f09021fca3fac3cb188116ce2d989f6898f131c62947f3899201d4211436986d21024a948f6a82e731042718787258e05cc61e445d940a117494583fd25050ffe7ab927b07fe49ba336d1a3052118be43688630556174c1d384e30f1a1e3c3df87f50c5e19b23b8c7710fe637122c9d1bb24ca166c93e42ab98862fe419e8be284af095c15582528727164c36a8393145d2a065088c7a8fe70e8c1d38d8e8ee30e941d38d6c80e34c5c03887f325ea0c3434b8073011a0d5c5088863023248ec2ba877094fb02344ebca1110c619344dd8dfd1ba621e4572429ba4fa48948f69279053649b2492c92513ad286e2e78a1a94ab14742438554948f1f543144a1d83d2079c67947f380e20c3418387f30d2d286e6528879187d062e08c818b0a9a291a50ad34b26ba203c9a2941d06dd1fce039808d040604643f982688613164c4468b3280e30c2442580710d2d27861fb9266910f0ff41fc92628ed7224493044fbaa6e218a184c76b0612221c27d8cc48ed72ac43af88870ed619f4175875f110e27844f5d44d19d5279e9328f53080e49f24f0c2eb117a221e4b184f88ee70334122470d819a033c30b463d9256300a1a6c0dd01960b9a074d2af281e0cca046c0e90a4e0232187d387249902364f3808d061e221c074863d061a3634321864705de1c344f0834d0ee5279e1878031003e051418648c5918a2cd24ddca6726e9269e71089e71bd5256e17087dc924b) (q (ReplayFast.packedGroup 6 0x2b7cab88e2882e701cc060801105ae0a640298243053e047c03883130ebe05142ca866880e70bb434c8073145601cc29480710626193429182e718ea31043538173047f52ac27183a91b0105ce09680c080e7047c0468173131e01ca0b9c2ed0b9a08fc383407381820044039811f00e21d7c0b98525286e12ec12694f9126905ce038812d06260b9c620827300e20c4c173808d025a004403982ed0bea29bc2f485eb096618a49aa852108d60e74447865502e50b9e03883130c9a047c5c24073818201cc2928071062604b4184811f171501ce06080710626023417680110bea29bc2f5811f0d9a04b455e82e700e60c266208c750fee1fd2173c2e704a21fc49aa846a85cf4f742f9846a859f3104139cc7504e630ba160c64f22890aee15982a70ae104fe50e8a8a823f01c4176801106262844aab811f027e0b5c293852301820a6432681a906660e6c19d8311190d04fe08f813f1601047e0089557011a04fc038831305da0b0415d82d729ea22fc060829904b2014c2fc820314221d7c27b8891028a321c9308333023e319c19d85550a3a0e6c63a91950d1623ba160c01105760b5c14c80c12a0e014c12885bb0b6a25a215dc08d05da00442fd8a6f027e08fc13b42a781ba09dc41b413f8bde0042033c1ed00cd029eadf813f0b56169421483bd0c8a18fc53080a70cd9009eb1a8dcc8023009c008860e84db357468c842b1a85090e136824285370234508807106263022008d5570021009e4c78011804e0044307424385da023453782cb052104c65088c08824b340c2818b0e80230044013808d00e20c4c0928c7b190e218c3269376824b01c418980271be20a6c0138011011a04940468c79180e04c42e28c7282630d6419e8bf0824b04942e48359159e21b2092c4d90261004615380710626009c63a812500e20c4c1538c41018201c4189829f00220a9c63a864d025a14a412142a7804e37c403883130c9a0a9c492866e854f009c40882a70b9e2932153cc6f0b92293214fc2ed011a09c44d682cb14dd091e101824680230044060429b924a40d2123c5d318ea049664280e98b8631ea039c64d170900460138071062600444928a93190d00460388313011a04b432682ed004e2e146208c75002204941a683330ae2148414d80e8802301c4189864d004e04b45c28c7518820bb4374880500220944039889106660cec50a8521048e0a6e6c5827387521fd2123c64d04874d743de9345185e0ea431b94ce81d319341d983cb0d460ea43548b172b66332a013c2430a4e01c4189808d004e03a4508886306ae13dc93e91bb04e6091c6434273811a0c2c84282f10e1243ac0ad81591ea645cc67b8dce848f2844431812d1882269c2cd87f484870234038831301d2275a120c24d1309078e0f38a7a81d301c418980c1025a03a42918527142213dc2a6839b239e4adc6438a6718ea166c620927309c503a607480c105da0234013801103c6272c1358cf70c2a4984448807300ae10820f1c0e9018201c40f182470b7e16dc4b480530531078e00883e90022009c07482ed01821a64aa881e2844f310428f830e83e737146f5887915a5078e19b88371122207411340e980e20c4c1208a65011a01c41898027142203a4431835703c602340388313004e2844074886306ae05a44f081f304a10906038831301d229f2113c07304a1082609a8b1e83c7091c26681e283e7164c93e922525ca220464241e3976e2c0a074c027160203a20b4ca1118e903a60468011004e0bb407480c10dd20acc448807304a2585c092833081d3090c2668a6e804f009c03881e302d1009e038816901d2023438f85290626009c431886d0556131c32b93490fda1e24af184371861009e0388169004e03a418582f100221c248b38605011a1c7c1ab86430a52180c2c7820907e60f9c2e0824704960a6451e90dd099207cc43a420980e62d6a074c16922ce03a403881e386262992074c0270616004403880e900e6092c45a861081d300440b480270616163c074864303c618441f385c108461c4c1c585ec83c70c2c2c7852905de007c302860304ea148c21e85ec831729fc1f08c8a82d3023407480710626275a0b0c3bb10e103a601380c0818b31049c38dc2817f080c024c4f717b1009e03883130092299402480c500e2009c1268a72804f004402480c522ce01c41828227004e0f9c0a080e9147a108c1c68603017e09442939438818b0314038831314ca0122062c0e9009201c41828011018a05840b484130832149c3f94169828205a41e4838b006618143018275238905a620f83e718d2148c97f4161828228f40b0824126fa108c0b483c882c3023438c40c5809201c418280110d32031401383e702c2092c2118169871a02fa0b0c01100921a640388305018a009c1f381410b1e03a404683130b8219040b4871900ea1064184859102ea0584818416987ce163c2e086410c06148c51e8075049a0134184817518ce40c4199869b0af642d41cd8c5906e64ac2074c529009301c4024824d002201cc182812d0b1e0c4c04686e912d20514448865501d251cc0a8829903c60dc420987f30c0a062c13a8c5b10ce05a20f1c12d09ee062c0b4886310da255450d953682d31934a5c937502d1062e199833b0a3e52e40b48c410d0e4e1c4d740e9802201240398071028a) (ReplayFast.packedGroup 6 0x56fc2d484f9183a04b413d42679a062b7c6568e151aee373209fc08d0a4a0a7a092c1251516322c09f8ce900e22272114c229011a009c508852509ee0a7c13382ba853713dc620829b115a29ea133d41f096609342fe82668577080c63a84f700c63024620829b14f60e9c09a917d157a415214fc64d047f0e3c0f1ccdf19aa01c4acd41678c9a30240f18166845308a432385a48453009cadf823f0b4a139450895bf09f2335c2d2863f0b56221c60e822920c908fe01395bf09f202345088141183a08fc13dc52104063214187849e847f009cadf8a11028230740468203190a13e40388521024a194424f41418a4a009a038ca8b026a3352013c027028201c2104cb0904cd05be0638076828308fc13d8a11004e0c3409682cf0412009c27b816f060e16740a0416f9422023436f85b282830824013830d028205bc183427b8a4e0822064c7710191091e32793ec847f009c471422f8782018c27984c312e908261048027047e0bbc178822e847f009c186416f85de05ba117c145009e095a104c027060d07ce9a5829b2be5070e63a864f269629ec3a78a1d06d505fe37482ba82cf0cdc642412586b2070a075cdf30d1d03a67a48f37001502ae4c789d50049009e0138523062602ac05fca11077502ae0138011017e030418580e90a4602aa074d4f50be217fc49e40ab94220c4c0558027017e0c2c178808d0182275427b87090c86004464280e9221a42ac0ac8373232d02fe0138523062628440558011011a0304185864305de0bc438484f701d617c41b9827b017d03ae0468a11062602ac18586470b4a03ac642812501d20e32075c31306160bc427b870905de190c0608011142202341ae8373017f2f64126804d07c902ae2938026814f4094a9240278626284404680ab146602fc096802702ce080c05380eb0ebe13dc18c94f9053645f48a991970b3607ca075c305002210a42d285ab100a191431f858b00ae52ec1eb88910f8619b41a985350a9253c428e40a7942202ac519831301d602340b380bf025a029c500817e814f029c6bc85aa82ff0c642868c85185e0b6453d41678a3e009e07580bf025a02ac51983131422009c3268c8526ba07cc9a2836f0b8608ba013ca11015628cc18980eb017e0c14096808d085216942d5863f073a015ca5d8b6302fe224433683d706660964287833b05320af4013874f06ce3022013c7890fa20dbc271802681d702ac5198313142232144c78c7b185e31d40758a42817f02ac1858a3302ce147c17887090626023405f824d1571059e05580c106160bbc321808d02ce05fa0c5cf71048105fe7b8824116c609441658fb706aa037c3094167862602ac0608a1106160bc438486470b4a004404682e729221b344b6824d048e096432385a50c86062c12682d5053e2f62055c16714220c4c0bf80ab011a08243af851f29f231d46178203181229ec14d8b03011e3f647e6859b1f8108260b3812d02fe0c4c508808d181231d45818c2f18824e1c1d48a7b03ce534a0b3c0c114220c4c0bf823f0156023400881670a3e13dc1018393185e29ec14d8fd520aa023c10441678be2059c1e28ab282cf0e4c0f38365101a36d458f8d6d194619cc2158167011e21121e2ca7b06cb04d40058b03011e30ba1a6c00b1cfe056c7d1417f802208fc1898a11011a263c2d285ab0c7e162c2ff839d069a04b402b8d79028a17f44b38029087e038c0bf852b286e151c15e86930676302462084e30f221d540f18364869b1694323830a86330d34683423f847e02ac5088313025a02341dd851f09ee080c18c829b1cbe0e3a1ddc12d07670c3c620423f811a284418980ab07260ecc11f8ae303ce231211fc0ab076602345088313047e0e4a1d9c313142202ac0468393018a321414d84f70406397c19b4393961e2a2c665897719a903162d5839d14220c4c28f80c4871f0d64642431984060c6211fcc750c9e078c19b40e981d231d2055c18927ba02ac0568251019a0074122422f8c9a169c2c0934b26ba1ff411787db268a1f2c11f89e91ad908be521822e871b193435183370f7e07b46178e211c5246746df41259a0e33ec0928d00862350441884373aa0a4bec4c640498e1201220d1c67f0de629ec14d81a286e32a2c6458ce9027e22720c5c64d0c860ba42b386930676514c0c5431986322c3a1aec60904e90d6614d8336869b33ec6808ccb1546335219bc67f0eaa4a4458143199516332c09f835c86234f6c349430983b61a4a173c66d0bda007c4b5429f935616143f5427382b6002a098c8c320b1047e1c78fbe80e707b40f38a50802304c408f8011131e555c03980a713a504c60468071062601cc08f898f1422218c2d286470852555c2d5835704f60a7c1398525298e04c41738b3715ca2eac6cf808f1fd10b9e5f98a7b18f6079c46b429f94562dc4311808314d221f2139c0710626023408f842900e6263c13d8a1110c60d5c101827312b20a6e0f681e7159109ce1018b0f1a06322c09f8a06823f02340388073023e0c4c4b1411f823e149c14d80710626284463a885f14f5047e0388313142231ac14d808d00e20c4c0398a1110c6047a0d4cc6d10562ffa08fc11f18e905ce0f695e0823f07b440340738022047c0398a8f011a01cc14f811f00220b5c14c80c105da05cc0d492610666037c5e242439a06))))) (q (q (q (ReplayFast.packedGroup 6 0x19f4a7286e5028e26ac0ff8643049a22f400b81d3066621dc5ad43998a4e149418083c10192051c4b0908e871301442be864720ca0a9c69a8d19153a350c6ae839919390c0629385251422147c2bd814707120c04a1b88bf05c60b44170841f084e1b1400b92eb049a4bd44b0897f02ae41e41e2907e8713149c2bd8389144e26aa1e2c5011b010e262938147142250dc1c48425049a4bd44b0907c871315ec293943705c60b840ff81d1028e0e242079309062e33121ddc53727464da21dbc4bf03f10ed628d888282571914323812a87670ecc1da842f22150ed61fc83fd21e90ece88090fd080643c215dc64f05750e565cf85cb16d90a6e2b08131853604c21c9c00716910dfe1bf839308020ff477a4393a30a1024778438f89fe153211bc5110a99059e0f085348283162458682712912059c11b8140871b07b4590437382721cb4097416f803205ba044c0892b2e0dcc221843d019e037c20543738a2a0dca1bfc7231df10dce2d295970c8a16244668a5486e32a240f48a9519e103ae3318df301d655aa1acc35911ee37b218cc31907f2101c778436f8a5229ea11ed1d50c8e08f21b5c8170e490da629b84d126d213bc40788150f121ecca98935686cf08ac0ee4365845648ba0b5c16b07d507760038b5081d70774075435d87ee1d02194c329260d0d6647b894a86a3074c0ea956a866f0e5449c4319a2ee1004777431388120ff47a6430f8b8e02ca186cb2508790ace06680cb06aa1e4a153c2a7030e0aca185c0cd24590c1e8298ef502b64302182c4810c2d0c06245841e85f3477c23c91e681d303a436583f7143e447450f8fbd20790bc69b58a032c6d0bae7a3800a85cf160c82542d986d22e92167c5370597157450195b4857719443298b98853f511ca03429b8016230c143906684f70e9c5bf426991b24da2133c5ed090e02f2121c0dd01be1862114c6a504522f72060c0c114c109061d484e0847f023c2159014845f001c81f422d81ee1a72114c34b04d61b6c5b285fd0955089e1d4830083c70b6ca1b41c3a3662c920d1c0ed0d8506760ad90bc8183014c060418b89a22a1a0c0c4e3108e0dfa0bfc3bd076a05da0b3c27109790586263887707aa13620a0d1a700aa115a062c1db01c50306336850f019a09f205fcd6d011e2c7a055c47d0842018a050c61f26e5023664f842b194d01c66658d03085633a2024c6090c0e038a013c25b20950046628866118f5001e0088799000e148c05f40078022001c2fb8011009202fc003851f09ee02340508027018a555c17683070d3228440a080c101560f5c038954904d6226a038c3d706a201c20a0c0071422009c00880490cce0bb4096822d0c95028600395570dd21d7c013805701420d443e040c586a60602060c521045d02360468a11009202fc28f829b0dd204b401382ed018a0acc0b2867f0fc61bcc3c78229143a067205fc0bf009102ae12585b70845028601382ed000e199c02b8a5911220274199835300e3182c29840498182009e003882300e2148c0248027011a0c3427b820323b20464027826880e3284401383b3025a0c32024c02714220c340968226804f009c2948a11185e009c62080070a464e1c6e191fb073a536c63a40278022001c508808d015617dc0139557140208fc2908070804f02340038011014217dc055820305e20c141778027018a062c02440c5800e180400840279422009c04681668157149404680070022028428f82e91422031432683e30c0202ac1334125800a174a055c58112364e1c8fd92d507b62a9a050c007002217dc0468a110142009c63a864f047e3104185812d0346566c66f40a18022001c2fb85250a3e023450880070022009c0b386010cce0c2c3748f7104821d7c52c812d190a4bfc05080ab18d2108a055c3e305d6174413384cb1881028600880070cce0234508802702ce0c2c3af92ff0c021ba47b8824114b2193427c80a118d21082050ca11190a123c2b68293057a3f2a013d557000f2764003802703c6009c09285210a520bb4050817f0181028600885f1000f049450880070182148c1dd4007942202346048a11014202ac0138525000e28040468125018204b41768a110fc619fc3fe86f10eaa1f2c86a825904f64d3c19d833302ca090c0ce963515b104fe9a388f48143028429480268143049417680270156115c8ea80c101422242055ca11000e04fc0134007824a009c29280ab131e049417680270d32050429295bf0b2e284404682f902c214846048a9b04b209fc10184fd053604b422381c3270e137c3c687910f9a1d5413d9153000e0a7c38080a1009e1af47ea87d91ded0a7e44890e90665070e6e38dcd0b06070a14dc651188109ee495963511dd070e8258dcc82c31a640a082ed0a4205fa0a0c3b70615049601385290022050427b81c3024a09ec0138a11011a0aec25981610d2d09ee01395bf19ae21ca092c1c3004e0494292830d156202345088a01004e04b414f422995664d5c55d41f3a6ae377a092c08d1422059c01395bf03860504290808d142213e473681248387009c11481c303c7456c4e941c3811a08a401385250406284413d8c7503c607cc096829a80e331d43278203038604b414d8070853f14840e141f38c9e068e0d181f283870dc40e181a383460af456a427b8452009c2928a11011a) (ReplayFast.packedGroup 6 0x433c06c912481eb04148eb806d028a455c8ed837b06c629c2036c05723ba05148ab83e1078e478c036912503ee041407d91d71fca011422785290e1e476c1bd8363054224bc659880908e2479420a91de80db07dc0c7805723ba01d40a29157037a191c32183c723c60394065810501f6475c7f28045089e30a408786bf0d821be4394870f23b60d8c15081ef058a125c49083e30ec9015e03a814522ae0f841e391e301ca0994788810501f601448eb8fe523ca54b420d91df00c211c40368057040e41840db8041021e024435c80f50e1e476a02bc14522ae0994788805101f63f948f2806d0836041403a83e1037e24cc02b90ce837f475c8ab91db06f650fa036c0750196063c0c98197224a41840369568837b06fc0de91db1266433a132c06b03ef0f6c0a2c0cf23ca1b842b788e309ed043e03a86470c861924066827f050629048e9405780ea015c081822d22ad015e03a80cb019a3c44087815b20c2047402b8145029207dc1768354845b05648308207800e0474661403f807e0f1c8f1844b23c2113c1e891dc80eb01d48f2408b8ae2449203ac03f078e478c072808b23be0184238822d1fca01d4082810323ae455c10391dd089e011418d91db23d218741ae87810eda1aec13284ff067d0c6e0819157020a475c03d83e1078e478c07282a1037e0f949df420780ea106c08291d707c20f1c8f191e90c3a18a460d4075845a3f941e391e30116477c238803f019e03340638f110636455c29c91d7040e08b47888fe507c20fa4223803f045a3f941e391e30896478422791dd18e2031c06780cd0636455c29c91d707c21e0c03a849d0dc217c424a8c1a80eb0f1c8f1808b23be11c41f0807486370794087426581ca032c79f809312260f5a116c03f01f603f408740f586760d8c07a837b1259043e8ab83c51e21022e04583411fc9022e067803f2a5a47741f083c723c60394227810f23ae04240828f1104ca022c6e0871123c21a3441d861b25d9022e8ee83c723c6113c04591e9007e0f840728c69045a4784235846f0942156447288e3043230ba132d1570f021aec1f383be845b145c1cb85252641043e01f952d23ba0f1c8f1808b019e47a415e861d045a1054788810f0ade4bec18d91e11b82145c634422d87b216e4381420787c20f1c8f180e523d2150430e9378807f00fc1e391e323ce156c037d1570206042412a403fa3ce081c8ef83411fca01bc8ab8103045a00fc8f0422d82063c4401c83c723c611cc1f095090212475c03d8061078e478c23980e5019e032c223844f047647748e9838b053a10fc2ee822d2772505ca0494fd038e433c9569124845b09948cc406f80f601841e391e307c201bc11683711e2204141f291d680df0f1c8f1847307c20dc4788810523ae0a8414e91db23a601bc3c1878127661db435d83eb23c20e1422582fb0bae10b4275912509fe433c195818c87d70f1c8f1823b1b0a466211dc447089e08ec1c591dc86e301ac0f280cb06e10f6e06583948397072c1ed43e58c3a47a21a0c0ff01f60952103c3c723c6479c23983e5040e47841c883eb1fca03ec07f8f1123ae0a7403791d30f0608ec9e6845f06810fae8f383e5040e47841c883eb1e2204148eb829d23a608ec2f585211b250fae1e391e308e60fac8eb810922ae0f9c0af906087d70f84037878307d34f342a043e780d6032c1f54207878e478c23980cb07ce1e0c3c093cd0eda1aec1f491d701fe04240828fe522ae112c79f820687d74be43a843e987c20f1c8f182a1053a476c8e983e91fca0fac8ee8541141e3c421f5cebb185213fc280818f00b244921f4c0fb01fa3c448ab815f0ea2503c8304341868247721f3c3e1078e478c07284a108963f9407f807523ad0f961e391e323ce11cc1f080011fca03ec07f80fd23ae01d4788805b078e478c23980e50efe1b1c3a881a3a55e4492037c3e1078e01d48f14001878e478c8f3847307c20394067807b0002433c02e81cb0eae0f92000c3c723c6479c23983e101ca033c06680c70002455c08189271e22475c01c806f0d6e1e1403ac4a523d100fe7888039078e478c23983e1223d000603d83c723c6479c23983e107ce00fc02d80011e2204148eb807523c2068c143919880eb016c78880750da90f9e1f083c723c6039406783e58efe128422791dd0e2e47921f0c3e123c90f8e02e90ce87af41841eb91e087c30f1c8f180cf07c247a4201871723b90f861e391e323be0ff48f443dba24a4abc86743d7831e064c892811b212d0f1e083810d04a90f163a8815f282a4182103c2070ea10efe79f9060872b455c78883718ea2057c103d2f920c106061a88206822f199427c409d8b560f1c1df85a50c8e263c21495bf0a522654aab827f0b2e149404e83c50a42118c23482bd052e298403b8007028e080c402839503020f3c1b88116872b051c10185690c7a045e820905320863a6482b8409022d060612c839d07ae58d43e987d1268a1f6c0c083db0ca60e5431043db84b20b9a1ebc14704062abc47790572082414c8218e990b96045a1e3c2d3078b11a414c439986960b6c2188481068e2f1408089fe871328444b043018cba321a0ffc00714220c0428f85270a4a07fc918898f0b56320c2d2955708522654998932d071107fe18085270a4a15ec1e08629055e4a1c17083990cee)) (q (ReplayFast.packedGroup 6 0x80433881d123ce433c02583f50822105c8ef82f923ba13ac01f404b808a3c440149157000200e48f18579008608040e890cf02b6418410180650bcd010e0149157036200a48ab804500863c42022c03923c600a48ab91e5083a4fe2020c02922ae06cc01c91e30052455c0008041040215e48f2404180823c4402d803923c611948ee802922ae06e40e781d503a6074489291e723b6433c03e815b20c20e7c0d791d7088e116c07882a123c20e0c23b944f0bad010601c91e32a0e10748f240398052455c0008041008a00e4788815127ba14943f482d3040500e6022802922ae000401c82010aea479201cc045008200a48ab81d303a200e4867820302b60dd47f3906080730114020804b2a0e4bd400383890071012e014915703a2433c0208f1102b6418429281ae808b010401481b322ad010e830815b0dca433a020c04523ba010406f91e50e2e3f9401491570082073c89281d523ce477c025848f1216014c86784eb00864784788815b20c2074c02780d100ba037c07681b123b644940a386e90ebe4d8c2aa816d0bba12448e9404b8052455c022804b23b9010e22587fa8083479402291dd00a6433c01491570002010c788815b20c20554000802922ae01148ee804f00a6433c0218f1102b641841a28057238e010202bc04f0052455c02990cf000201148ee80431e22056c830834524ee0802029c0290dca455a027c04523ba00a48ab825500971b448f24045808a100c8f4404584a63f940258019009e466483091e90b36113c022802922ae093c02e80530e021d744e380570761014e22780ed0052455c35e8783185212840c781950ab20db4892404b805247a4000807700963f948cc8053224a166c003806b089e01142478e6300c21c043ae89c70762004c1c0823323be04e420a90611cc223aa030c6bd185206549a586d902c50176239863123cd014e8f480050052455c00081cf00a611b440e87d504c22812029c02922ae073c8f4859b089e0114076805301b230a42ac86bd28861c043ae81a5138e0ec48308057802604e411940538052455c0e780070002063c1008559094255a43c190610eba04d41d8404ba3d2001c7f2844f01da123c8eb861d0096449402984a30f021aec614818f2ad218a41e7906080a700a48ab800108e211bc23991df23c2479c1c887e90769012e30e8005089e03b401491570002012c07c84a7094647842ac846d08e602f48f391db0502176415a818f038a474a025c7810d7630a40c781950073051c830402980723c4401490cf02b247948308043121e47748f180531fca113c02540538052433c0ac906100723c44027800123ca010c8ee890f23c602d48ef838107ee001c0299125022a01f402e8057009700a4867815920c200e4788804f0002479402191dd121e478c05a91df0702001c0299125022a01f48f4805d1cc6466402589c70eb21d8434a82c7043a0844109866109ce4b5202bd1e90002111c054827f049e509402b919923a60ea41d5820f0df9015ea12919923a6012c2cd820f075d014e08d814880534abc01c8f11023247946f980010e12006c03b841523be018420e91e308e203dc8f483f5006200a4017804323ba44948308113032206ec8f3855b01b23f9402993ad23b5014e03e833b107a4e448eb91d305520a3c8c8817704e9010e20d81788083001c0a3403f870221741ee403980d607940af906102321d42000c0cb007200047f280fb0729000602b91e70072455c1e391e30ab611cc1f080e5007e12843c086bb0002024c021919880030104830803922ae0004065818f0326022a020c3c723c6015c8f3803922ae156c23983e101ca01040cb80d923ba014c3f2809280a700041e391e3019e111c22586e723c100e601c906102063c4403a815b020a433a01cc00100ae479c2a89125038e032c06680cf09563f9403d81031e2200e408491d7078e478c02b91e708e60f8407291990a8213a414386b1053a1aec8e98a23012a08ec8f0400189fe0004034912500a63f940c9806e80a7015c03a864909fe01a4290851d224a00040c780c701fa455c0c89061023a014c826814b05da1844177843b018101a606580691fca03ec07e839480d301d4000818f024e032c0c2832d23a601fc4f991db054a015c8f381cd00da3c440819157032e01a4830406d878e478c02b91e708e60f8401c894080030f1c8f1805723ce01d41f080e500da3f9403d800122ae040c0848f1123ae016c01c80f5020a433c0a28e73224a043c091809123b6053c35c414587d21b8a091c1031e2201d44f981a502b64182082c1230d4103d602b91e7038e072a000c06d1fca0f1c8f1805723ce11cc03a83e101ca156c00091db1266433c06c822d23b9036622787e51851000602b91e7078e478c0f2806d1fca01d40658001150a0d8c8eb81050ea2048c0a9400180ae479c0e083c723c6156c03d847307c2039437a86fb0f421e1429f880109421a0430d844b1a0a47842f582a500021d5c03091de80db0f1c8f1805723ce11cc03a80e501f603fc07e8f1123ae455c02d806d1266476c1b182a1150a1bd436381a280db03f407d875080af07dc036814522ae01d406580fb1fca015c0c98197224a41843828069809e01a202bc05723ba0f1c8f180fb1fca01b403a814522ae06f461486b928f603d449989f3067e) (q (ReplayFast.packedGroup 6 0x1f4040807f161a2754082912f051e48c464193e30b55062603e808100f606244ef8c370f2a0ea490841898c9e020403d818927aa26820c4c07d010201ec8c5879d0ef611541d488d482ab01f44fe89e316ea26a206ac07d010227ec0c289c48173148c05c8a13138a06440aa40b98a4602e40c887ad01aa26840aac6510ff903564608533171102e603e808100fe250c4ef8be9186e569c8f840b7814609fc05780b7017202ec03e808100fe148c47c818902aa064c4a1898913be2fa48f880d50e7a18b4514419380fa020403d807f03221ddc8418193126106265098189133905560d6852311f2026405188e700f201f403f815523aa08f4138864708f644c419a82670642443c2ad913282ab02040aa8983253626420c9c909130626948f8419180fa01fc39a8191127e27ec8f8891483231cd499e807d010201fc8c5850b064a24a20c4c07d010201ec51f89fb13b6420c876940682ab020403d908302aa1ddc99e951682db147caf2413fa27a1c6c948408d82da149c0b6817d029a13c403288d5011a206c09a851f22e2227a046c14d09e2149409f851f00fa01ec09c9171011a20e43c886f3034104fe03e807b105a260409f81a082fb05f40a94185a42e1e520bec17d10a605b403e808100f6147c4fa8797137d05f6293816d82da001c47088d5110a05e6040807d0f2a1e6c9a283a082e3148c418416d91aa148c473882100fa01ec0f4813503360576376934526ae236a0adc94911310556040807b00fe46e48414153800e22ca085c51f1285005e08585771026005c1978202829f0b840a781530c52504c1a49149021608040b8895a82a745242bb94c4829f0b848bd87dc8297107431440a7814e0c1a0a4c0cd01962a420a2c65326224d2c3e78b1a827b07c41bc4131868e0cca093c663066d01160228a750272295a091cadb02763722090c5090fd504760038b46804301d401041198f5e440a076c6630f4d01ce0398a971491039e07380f301da39fa073cef501ce3f4a08ac64f0cfe091c39982fc821f04e439741098a421532082c28d0a462df2081d43709764bd451684f1049a03f610481fe81f753a41d283a7153e04cc5bf40f98be2009207ad465025d01de18c80768023196c00840f183b20ca2077c2872bd903963288952816710a44c78f7129e90276aab843108520b6ca5a809d016643fc21980e5131e0362072c4292aae027405982db21fe52d421884810d561eaa06cc01b09020b6c36d817d29861ffa059c431090252d418584ed273602cc36d92f707320d7a06ac67f0e7e18d462691f10a7a18ec10d960b0ee9033e115858104b633049f440c7a152101484940c1963604f2059c2db12f210c2049c0b3026253a42e883ce8123024454c8acc8123171c2e58ad080ef46248c083fb1df101a60348b0280eb51943d7407189e2053202ac523132900e628f85a50a4a16ac01c932d0e12024c2d580710a4a191c01c863f297601542c58d6f0b0e13942c6866b012201d403b898f0ba6030400580c7019e3ab474a84eb01aa16bc5b18e9a81ab37bc6ec842b1ae9033e2cb861b1065031e752904f02ba4082060c0770122161c01c84e50182031c84d8ef0818f057c0ce40c18b2e01dc2928039012201c433585ab0b1635bc323863f297601542e9861b0182057c20087a30699030603b8525007202442c685870b56162c6b785d3018216bc063815916c63b92063cb631d6d030600385870a4e15a204acfd7012a3f3a05ac9c301de039c7eb809589d63e8a049c071007218fc2d585250c8e52ec02a932d0b1635bc2c384e5131e441c335809100ee165c38485d30472186c0498095080200ec36985da812b460c0ae90fa81273bcc75381591d8502369ab915f0746303a038c091007214944c78a1100e20254136808d29b6168c23e858b07dd02364c785251422149c04a8093000e258401c839d265a593c06380b5171e36046b68965137a030404640c792c22d3470a8dcd12ca26f465680c185d2265415340b588560f2c6da4095931e1494003807117ca149c5088961028e00e404880b51a862a7468c8b7b0b560e7404a8d5c816b429484f84091d4d02564b08bcd0a4a025405a82ff0e621dec22a8995017d02d631c9384812b1ab43c688a5137901c6293898f0a4a284404a8093000e024401c8077028e258427c905517b2079c09093ad00e222bc36d9326812b14944c785131422001c01c8961028e13e4850409395be2afc2158aa6812300e429285a50b56162c02883c2807301d403b84bb03fe13c429383f50b2e186c0038a27028e022c18b907f20f642048248801043200e2045c007071101d6292898f16fa159c04585450a8e5394293899501221f540c48074812314944c78b7d0ace022c29389950bfe53942a3862909364c9c03a408b8116555c048408b811603542ab4091931e090a045c9cd287a0c7a03bc5750ad615dc0ff40759422001443e8855146a266411f89f680df0d241bc406d81fe0942034c36718e901860038b4e80bb14dc51b405b80424d64a8640578ca2194c5a0405392c225ca027c4031d45012e9f5909c808b04d40998b4080870ffc189926b08023d42020c659060100d606881db025600d201fc5eb04f100e63c187b50bb500a6291854c800347940208fe5008a3c4401c91e30052455c00085790086) (ReplayFast.packedGroup 6 0x4144375873523e21bbc3bd86f30092020403d90831362148448481411315017e02f8003009214844168141108601e4040807b02e20ea422a8779114620d202fc00300f2209402f88350e7e0daa04cc07d00fe414437586f30e6a1edc8f8936b122101e6046810b009201e429081410a3e26244fe864f010201ec351877b08aa0ea461b407980f201f403f91f10e6a49c428f811c80f3147c5f4405f8006023403e807f104a47c4414404980921484001805f109a147c50489b52bbe414202fc05f010201fc28f8c370ca25564a9d89fd2aae0b7202fc003010201fc02f8835105a14dc230817105ba228c3c495792bc60e74a6d884280bf020403f90510dde1bcc3e68078809302344a6851f128624ec04680810a6e118416e9557114625143e890be801b079c0cf40038006054c001865300fa020429189f50fc61e7c3ca89be80070234293800d0a46001c02486630006277c44f83731341000e003800300fa02040c288988007000c0068529010201ec03f865302f221944be86a30d661dec144913d08a60af433a89b88093148c470807d1206239c5ba88d4807f04e461b400d801a148c49f400d800621840068025000e01f4040807b00fe222c49b87950f361e749a286b328da251449d88d32911003645d80491206012400688c106ae020419e8e6f00fa01fc934400d9182001c4428003001a14b401f885b117601f403f868921c6197411582dd2aae23b201fc0491205003603d807f00be00fc00681ad1fe50036024800301320b7400680a3013621bc29b88688137000c024809905ba0034051809b17d214dc488409b801a026416e8049000601f403f83230e761f34057809b0bde282485f955713f902be001804901320b7400680a30a6e14cc03e807f06461cec3e6877b0d661cfc05b80af017202ec49f89510872434449840bb80fa01fc191873b0d6601ec89e89d0817301ec03f8a31227a253205bc5ef139e02be040807f00f1028e03e808100f601fc4ab887f12520c8c39d873f0d661f3489e8a3f0bde28e403cc5e50c5619fa006c04900060034481853700f10266024800300f2240c03e807f0a6e19744888b5f127501e604c8078807f000c01f405f800600fc02f409f80f601fc09f409b80fa01ec03f894314262fa44378a0b23e244dc89e405f80fa01fc89981d70092000c03e807f00be06cc88780990ab644c422d9027009a40bc0af8ed2813301f403d807f1286284c5f4886f16be47c432e873b05ba1acc2f7913d1415017e0eb807d00fe017c89880790ab606cc887407980fa020403f894314262fa450491f12916178a024c00300f201f403f80070cc601242438099013655ac01f91332436070c05e910f0aaa075c03e807f0be211ec06b91312252156c4a1886f057e282a04dc0990092121c001866300fa01fc01f809f2256026c03f807d2256075c00385f10366035c887912906c624144a4888a8137001c0e1807d00fe39540eb80790146152c46681b30136443c071860d05720abc16e8dc1224644a489683630b62412c4a640a3936646cc986409f809207842439526813301241b0956b1ae607641aa4049800601240d6808100fa01fc89780030132488c1118713224e1ec416e866300fa020419b91430b5e452a04cc0030092001c03e808100fe0264897913b04f212242f881b301ae448488d913506c62184445822b044a251204cc003035a0126331808100f601fc7f7848504f20124ab58519257a28ba024c07b010201fc7f792ab0909000e040807b00fe000c29180490132027c7f78485014655ac6b98c0501e200bc09486ff04f9028e001807b0102027c024848506b6400c0518523031a3eac04c9013001a13ac80590110e2e402405b80af29b60d6205bc48500f602049f58415035609cc74640af80f6020480a859b1fbd028e29180490006027c2428099010201ec03f8fef01c2037c965802f04fa181c03d808101c212140c68fab20265724801848b0146402a04fc487013201242918003013e075c05786630a5255ac078830c815f075c03d807f06b63fa4294807f00f6075c0c68fa71fe64bac4e480a389d6003204fc0490a46362204cc0490a46000c03e807b00fe02640ed84851b123ec204cc5230e91012629480030a460124001807b0a46020403f8fef090a0cac13881750f260264a828fd1013e08dc809409f80fa020403d807f0902403c2ad89df2a8a282204cc00300f60204242807f1fde0cac801817504e2148c03c85530132404c16680d5034e3fdc7e88363127e14cc4a1409980f6020403f95511fdd01262438079088227fc13881d702ea2072006c93b13b60cf448840038a46000c003800d00fa01fc0248099122a252444f409980fa02043858794809301f403f815b12190036001800700fa0204006891913c6229ca9f873d0f3e1e544d4400d800606b40518429131e01f4040807f2bca3dc48974003813e06b404c80a304fe02bc0068003017601e403e808100fe012429195e5225e395c14780b72242555c89a859705ba08c4380872705860b9c4c89109141102de03c81ad013e148c04c804900fa020403f80b713c6551450b40b780f2026405b804984e20cd41a98048816f193c03e808100fe1ff4aac933d136a1e544f6409f835a028c05b85230172035404f88cf0312055204fc09f0146)))) (q (q (ReplayFast.packedGroup 6 0x4cf43d784d32a5632042f88c84815f0e741d485a318e902862bf85831c6d02563318c410cc602245e0958f06dd022633181dc80ff02845b14035890e00d2021c9a3186d00f61a586252a26027c3a14035800e070c222401b94b604d45bf4003800e000c9b780e08007000c01c801b0f7623945f3831e803700f400181df01a210a401c84330a9a006c0188523028e00d42d2403d8006037caab80390212000c069854300722e0c2624003828248c416882e1085202cc33580390b2e186caab82450006054c1fa95bf018a263c2d285ab081a106c20b804329e21a7c044807f048608d4a8293ab012a4a849378f6d23ea279401e91c28113054c044956a812b176c3da8783012a3bc44008f66812b176c3a586b70f46270c8318fdc80870b649538f6b0f464032001c1412aae48c417182e1016619ac01c85970c36000c4c785ab0da2080c3b3950503022c040d981d30a4601fc0b080428007000c09f8089aaae050417080b301ae05041708235246201fe4c785ab082e43ca001c42902820b44aab824505c60b8400382bd016619ac01c85970c3655ac0a785a5049a263c91885ab0b16551c1ce815307ea56fc20b83bd01520224879876f08da4c540018523020a051c03f80c12aae090c9d590f308da0fd433585970c36029c2e9855b0bb6039c1a687b50f463bb40578ee4800755ac12193ab0ede0fd41ce80070cd6165c001812b2a8204b403f89f101820514094407f825e0aac26381a904d2209c5b480f91919000e1fa839d2ad6001c335859702ca046c04a817f000604bc15584c7035209a44c3807e80070adc05385d3018216bc2ed855b0f52039c85c91590d0a000a04ad56b079a19ac2e985db0f8e1f143da86bb0ec21e0c0aa82b7014e16bc400915d1dca02541428a2282ab19ac0aa800b0f463ab20aac0070089054e09f923080870f34021414fa45619e2021c14f012e010a0a7c59f025d05062d592310c52105c09fc03909e9025604a8fcf05f63f42097d0051eaa1e8c93f412993f22fe4646845119c10476330818a816702cc4c780548217114461b405580aa1692082c18309ad01564ca864700aa31fc2c58429148a05da02ac055009208d42c380550c8e173202ac0550b4a191c31f8c7f0bfa0414349835314a60b3431481010531041601c810480f301e40ed831e820b319c2a740ff852221ac7b840f988a22fe2077c315029d03962b9956081af035c070c039000e015c0708b4712f62cea070c737000e015c61b897b17f10366988863b2499035e2f88a11000e00e45e68c7b18822d4464085830ffa004462884d12b362a1c4b0802517e503560ed8338818330dc0608b46818b03fca3485aa817b029c2e9837f08120ff484d8ea481770d2c35740b98c7e4db205bc63f0b45000e00181c8807b000c01e40af800650ba051c003277d00560018014813b1b241d2827a813707640ed956a8133264c30f827c80f7318403183f52c91018e630807b1422018c70c8c1b0e42198c9b68e050cc6001c5dd8ce706e636ca031cc6114220264031809b0139027e5b29512813b36d400387371779026e331936d0cc60c9c5fe8007057625ec04d8b468133026404e863f0cc6168c5e0839d1b8636d204ec09d19d200e47038007177a0dcc6da409d8072001c04e8b61168e2e540f680e4813b194c01c809d186e25ec667409d8072020466c812f1b79026604e809f0be2026204fc09f22f617f445083d3014607e4170813c8147028c003809f0bee16942be936d177a31ec55f8ddf194e36d45e0866102762a1c3c381f28147198c62f409f807203e4adf852a813b4dbc6a140998bfa2284a5a843108521aac06c843280f7318403d808d9422317a03dcc110cc64db45fe8663064e01ec00382bb011a026404dcdbd186d0266331807b000e0aec0468373025e28346d7408d8cc60c9c003897b168d01ee0038b450cc60c9c003807b011a30d4331837308a23752046cbe906e6328203dc32726da186ca5f808d025a011429485ab163205fc19d813900f5023661a959b188901ee61b807b00cd01fe6db800700fe2efa040c1390e5901fe5528de080fb49742d7924880f730dc6b2849d1b6501e623f80c480bf12741dd400d971e29ac0478af28007236c00692c50005012601c809c801b1fbc4018003800602344604003801a000c42d400d800e221402f81e7001a01f403d813303321bb437893370ea60c0c47380ef0ef90036006805f00f601fc0f38133013e0a2c47c803911d900360038884800701f404080030dd64cf400687950a1613544cf400d80922382001c0070092000c03e807b00f2003441c889f0342268203cc003011a01f403d88291116068449b400d800601f403d800d000e206c0bc883080bf000c41040498092026402f809902fa000c04680070a3e206c4458b4720a207ac378875321d201e204cc51f11ce026404688c111aa414409d815c8133023400188290092215c28f883f02fa198c1b9883080f3414437987b72ad614b4af3405f800e22da024c08d00be01242908937126201e44c7894480f3020403d8b2e80bf01e4024807d00fe017c82886eb0de64b1c39a91f1013626c405780990146246204cc0790092017c0a08098815f248c0a08a18814717bc16e865d01460bb415d867e8147247419d8686813701f403f807900be) (ReplayFast.packedGroup 6 0x198c00381c31c3900be16b8291004f17c400685fd056209e4013956b0a96558404380e7020e1f82013c5210be209e404380272436148c16b80fe804f17f43558bdd020210c2006c00d0be2024200bc00702510036074800d0bee2a042c18007179a009c05e400d802e0b5c11785f70d9a0034a7a802f009217c404880071b062a0402c806502d2001c6c1803d0456014a01ec06f025a01b401e872a80df033c07d83a901b5016602485f7005e1b3400694f502d217c404880071b062a0402c806506ca1ee43e5881f01d1019604880070bee2a040a882e680b3001c6c18053825a1ff401ec7cb2b8e037a006c02f0bee17fc122801d0d9a003416b93230525003600385f70d9a01240b485ff048a17c4017801d015a2104006806926e6133c0488011007900360a8814f001a3faa01ec03d01f6029407880db0456089a01ec5f711d22a02017c5ff0bee0914024852900d208842f88091043e00bc01e84b3283e092442880ab0a42047a01ec06926e6133c2fe802b007205a4019802f0bfe001c6c185f7150202bc1f686d70b8e01642548053069e0cecadb803c80b30254314405380d21a4c254854b09b501262fb8429132d00e600f80390a4a04ba01cc5f1003e147c031809108560514223803902d2001c2fb8af915021f4c3de934504de02bc29383890482026445f8901017e014a021c499015d00f601e8c3680830d4c0fc403d97f24d4404c4017807a147c0318527002e02bc0248169296a0b6c21884b7052212bc26080c907820ad407181f506f201bc02c816701fe36242f78a810b8e050a01ec017009213f401e852901920f045ee81b3036a541c5eb403d802e019427e80490712051c01e908f078211a45ee403d815e05a41d3811c802f001c00b8091007a1a9408d85f104e217bc54082db0086149c291813d0082018a021c017012217bc35286cd17ba0b6c21884671475010619d84310082123c0218895018e04544d1810880872d1c0218be8823752d4205403da96a0b6c0a4401785b6507c00b85dd086252d416d84ad097e266c36d811b052203fc135803d28d5046e09e81b30e860a5200bc04902d21604a5a82db0bee078c218941f1142123c25685fb01c6005c291813d0676018c0a08153028a0c7409588950235005e45085fb296a10c425680e3091e0b6ca0f81e30bee01240b485810bba0a4407f8259068e01bc2f088fd03ca124c00b87d702620a343cf87b30c9214740a080630ac604dc814812a81432844050400d942200320a9ca11123d014e5088052817f284405f415194222d5a0a7ca1122f1032650880c8828b28445e0414194220e6a09fca1111fd04ee50885da826f28446f3412f942230ba096ca11162d04ae5088d86825328445a8411d9422310208dca111b3d04565088cb0821328446e940fb9422327a078ca11160d03a65088bf281b7284465140c794222f6a05eca11160502965088a7e8133284455940938b8e02ba048ca11190101b69f48af480a30e8c057404f86960cd2018c13b0e71007ea728567003e16ac00f94e5144a036c27880af000e14942ba95570eb64fac05e80511905007e331936d29ca036c278801f0bee4fac29281150c51007ea7284f10ff2149ca7280db09e202bc04c803127ba11f49f595f50b7a007c03680a480635394003814711c635cc331869301b613c405780990a3e018c04893eb0daa57d407d860108d600cc018835304ee061c0638109009e093404940918132001ca72814711c62894331869301b613c405780ab07660934961824b0a4a03c40848093257a4aac2e080e9012201140ab8e1715410426003814710b2055c57d40f181b6238c331869301564b0c29294e509e209340038147144a02bc04c851f090e0c3408480f1012603a442c8a4f1496097a07dc48b02d5036e2b994e4818f53a407d83cf155e174491c80db2529026606382d529ca031c278811b0ace147c29285270aea15cc33186930132122c3318693000e149c0a380af275a02f204cc007292202bc157866301c60d4c0b5811d052e02642f485a50782046c23e411d815e541c38a847c812302440574115822a046e12688e2822b13c41e0847d015d031e0638298821317ac0b640c7818e5392073c2b501c5031e27880af0ae6149c2928151018e0f0423e82df27d5031e28f86632aae01fc128404f818e098c0278ea8818f031c75740df8a46018a046c51f00c501ee00e801f0b29018e03d80e7011a053427a80e707ea018c62a8c4506d230d203dcbfd000e01ec5a240d78b9602ba03dc0e718aa01ec06b8c4503da14dc2838c5681af039c2cb80df0a5201ec329808d01ae315461281ed15e204da082c52709e901ee06f852700f6023207cc22b0229039e29380de81c30e9c05740df94ee311443c8c3481af315c0018c5c81a701a43a3407580ea4daa040c16301021b62062c5bd26fa00cc1f640c1841a528c83140b38a4e0112057c007167a1cdc6064095849202aa034c09500d2149404440158f0a0052044c089012b001c3318bcd2165022604a852100d302243318c41185e198c0348c750c7e5554331964518a101a63318c510cce31ec2cb857f0752578c465878d0f0e32143df811d0b422fcc0348229118e0b5c2ff8245045d02563318c51012a198c5e0863f188231ac62f8c2f0a5e02bc26e87870f12)) (q (ReplayFast.packedGroup 6 0x144616803a809319ec5a9403b800e2d3c02980550092005c0038071168e00ec52f88e306d229b201dc01711ba001c0a38071168e07a409a904911c6420434185c3007641fa02ac01700a6001c52e8315002e001c5c98071168e23745cd804105e22e8a029c01700a3053429284f4809f001c6b14049862a005a01fc03f168d011e46e801680834dbc00b402b8056046201ec139010100ee6258c650a6e31f201cc67d002d002e00580f8806f197c9399356802f005c39b811c806b312c29d84b8806701446e1401180220cca018c031249500b605688a90151009e0138007006604a406c811c804f149c03893b7062a001c0198147003b420400e9075266241dc013802d1d3e41ec0838818803b009400e907b1ed241da019c527000e00cc1c48575029900ce0198527006a0c549db801f000e20bc2b4865d22920df41bb83cf057a0cec34380d70fbd00d6293808a8067001c2938071071100c692a8501227100be27c81170cf100b61fe80ae805710240574027880202ba012c403015d00761fc80ae8033101c057401587aa02ba009c5d1015d00460bd8062801b25c49ac88b880170e940574005800a00340059560801b00e4044800b0be217fc00682f32a8e17f43148011049a19e409f801511f5004601c800b0be200942fe86290026004410281208023001c01c800b0be200940a3800d05ea0c4431482e305e6551c00886912c5200540fc4011824a0042009c00b0c5217fc2f8834b175e583c172962900f1003600585f1001a551c2fe862918fe0b8c3ea801106a60352006c00b0c520b8c0158011007217c40128041001900460208692801b00cc00e83310162177a005c00d001617dc01c86cd0be2009400885ff16c6007401982f30176004c1a983090665004e2fb8b630056189c2fe801d042e0124366803903f212a446f8633020e02bc06290ad004e01da008c0390111003600585f70c4e1b34148400b8bee00e4003800b06a600342f88055003214a444b852302ea13b4174864305760cd412c8627002600440484013802619da008ca8102d2028400881450f921c7200cc03900160d4c00680690d26189c2a5852b08ce0a62006c62700160d4c06e85f1001a026c48b401586a6037448b81db2a150036005809f045d002e006800b021a0942005c00b03f10036005810703f1002ea48800b027e198c33b841d02dd002e0438085009e1c62002c5f7001a198c002807f0cee002c313805300271074128400baac200b400686630cee17dc00180050be209e403f803900320acc30d825109ea03ac0c083f50bfa00d404b80ed001606e404d803b127224d4018903928e6111c017803d00b2005400980f71dca083477140138026028c25187810eda00dc12e8eb91dce056474e402f80720034001800500320acc2fb86630cee13d403f8251012e002c01d8939126a00c4a39839d030203ac017403b801a198c003876315ae1082018c00d0072006400286630bee01fc00380030be209442fe80ed013606e433b84f5012e002c01a83f50566060407582790c3624e449a84db073a00ec32582f7003a082c1e48447002a00be01880a7088e003400c86630cee03ac81c8039000a17dc03f85f104a217f4076809b037213d404b800b006a0fd4159818104f2186c0238471005e128c1c387830f024ecc3b683df0b0600da023c44707ea186c02391f5233647cc455846f26f1011e22383f50c36011c061846f018246fa023c0a309460a8c3c1921523424f344554015a072005201dc00d0032198c33b80eb0bee24e481c803909ea001403f80030be2094404b89350bfa03b404d81b9001600d41fa82b3030209e430d807b0b2a0f2410584470076005601e8059002a3bc47928f1701ee0a8c0514015802a3dd47938ef31e3216bc07b8342802b0e140328ee51da23bec74d80f70226011c00a84a280cb01942d785d280cb380c3b493b327121e0c449946680b33ca478d8f6f1dbe3aa47838f7b1ece0e140898047042900f601e8f6f08ea3d9a01ec47108de3d9201dc61b007200340018005003217c415985f70cc619dc27a807f04a2025c0058939126a01ec1e484470afa0e7401a83f5030203ac13c8031005e030c053847108de46fc06091f2806303cc053402f805e00c425187830f6a174c123813a806347348d2919f23820a8c479402fa0c61adc3c284a3014d00b600686630cf200e433b84f5049a052a013ca830c7a0c3c0394019a6de0032005c5f10cc6000c2fb8007120e330cad58934800b148c00685f10a4200f40018007028e009c00c802d01060014a5383c9214a2344005844d2125009e0298027076e009c2fe8a46804f003433180390bfa001c06880cb0a961d34349852306760194247802700b2019c538402780a60034331867700ca10740688627091e00e400183510be2152c2fe80cb0e9a00bc2908007007a026c29185f70a3a192409388f112021a4c19d8a2505760fd401384ff0d9600ecaa68b4717d230dc09c80310216002c97e8b23011e270201dd5330c362fec05a803b0d6a1ca4036829b059101b63a2815f05d50196006866300a6000c2f8854b0bfa0344065874d0a42001c01e809b0bee14743248127099e1a4c19d82bb11c618a415e824d08420e7496f8dc317f101665a38be902162ada029c00d0cc619dc01c84f4807b) (q (ReplayFast.packedGroup 6 0x5cc61940138016001c001801300be008a002c01d000a310c007c007001d005e003802700061cdc61c4013802e004c00e40178002005c6258c3b06d2001c00cc02f1875004e009800a802f00040038003002e372400c812301b1006600e80270016005c15d80191c4e004e02c80128033005c2ac8dc90a52037c6cb80350a09004e005803b097603f2000c0070001002e003802700260144005810500a9004e00980011875004e000801318dd002e005803100270384009400b94f2002c4a78002802b013c007c737000500060018001003a00140138c77009630e409c8c49071a318c01080368003007400280030002310c32e80051886013c3298c3300c6202c0108c36800316b4030800f00020e740094001803a507c17180010966456c2948421126a37044ee400f8006003c1d48013821e000a007caa51845000e0168013003a001400d8b47002a2d0400185291722010c1d6400380360074001800e802b004c00d8b4703da00b400a804d028e011482b801f00320094014401f83da138c45887890055006e00e8003005a149c00a852500a600cc09a801b003e297a019c3cb002900b6013801d000a00345a9800f9686004c5a381ed0a6e003c2af400d801a0072013c0030039007e2688032803b001c013801f0272011461f85270272013c00e803e804f005c0138b4716a6004c5a181ed00b9009e059801f800e007c5a1959b1681007e00f80d9004e30dc2938030804f1cdc61f801d83da194c57687370059005e00b8027003a007e06c804e803b007c00e8022804f005c00f8007168e004c5a18b4103da4d5c3c887890eaa1ebc5c4852d21d2016a00bc027003e001c01f8057002d009e09c804f003e001c01f801d80d203d200bc017002500460f6803c800309340004009800e00bc02c8c36800300040238011085216ac12b800903f900460008047007210a431785aa8013091406688188003002400e8011000201041b4804e802301243218009003a001c0328b4716822d0c0f6867b1442295c19d8027066600440b2829e80cb002400382bb003a018c011c023186d018e0b9873718650026003800916a600246298009154a310a017c03f000e03645a3401d805e001c01c8527028e0164022801c805f00e402c802e80c3024c07082c0802f25ec00b401f803e005a001c003002d017e516801680b755ac00b405989e2005a02ac677002d01463328016800300045fd404f80022fe2026c0010405012e0008c00809319e400b404180022ffa01dc6f7002d00b601680308017002c5554031801629d2016c529184100a636e8564804f00044ae8b3a804314ec046401580162972009c0011675003e3d78a0d1691002e619800b0026003c03a8c368027005c0008bf9001630dc62180070cc6015c3c5400b802e007c62180071682005c000800b145a2fe432981e702661e9461d8be3136e0cec00b83270c8656f45e9400d8206005a005c007028e00340078017000630cc0998c3900164fac61d801501264272005c0170dee002c0728afc8017005c0018c390a4a002c610400f800e2d02006c0071682000461f8c3317f2079c0998007028e003461d801501ae012a006c017000e051c33286770aea415c00995571871000600b8315001a1cdc0138c3700b20024000800d0ca6003c55a8aad1c6a2aa2007c007000200240138051186e051c02c800d026607a4824931f0bb2185a004c8e3002d000600b936f001e000429481e5001a002401480211862016c6214021801e00a400480010a52079400680211af500a6004800103f631b2004c00103f6002461b800d00472a946234009802e2374007800103f614a4004806303ca157c3d692c72b6a00a492a849d1855003e0288c3f0e6e0032004c52900a200040fd848112bd000602a80170a5223744248001009a2b140164001801e06dc29480df06fa0ddc0288001002e0ab446e804f00e2238c1c7814d0012095c247841b1fb6008c8d8844f184d002600b88e3071e0c148bf80308003005c1bb837d055a237400781b7009e0914000807111c6212429480df071e4db431f8051031e0034003814d04ae169420a841d0836375c088800924aa491492b85af0069002600b800111c645fc00b88e3071e1124615807d0012156c4f7822b162500267e49113001245b2007c01706ee00ec19580d311ba0df41568051002e02e4007403b86ee0df4156801711c64f92006c007001a00ec59f400d802e4dbc00b800d000e01540388b4700a201045d18b9f093a0b3c9db8b9a8083005c024805500e2001c0288041001a2d1c02f9489073a037c2979575093a2d3a02fc017000e0144030805f276e2d2a02fc017000e01540388b47093a003416788cb17a1012600b800d000e01540388b471682012452b405181de005a020c01700a2010400183928083005c0328007169a003402a8071168e0104030849d00be586402480df14d9019600b8051000e003402a8071168e2e640018b9f00be4dbc5d14051800e2d04464800d802e03bc00b8007172600ec5c0800d073a0ea40288ba8801b005c0038bad276e312c00b800700aa01c45a38b9300762e0424e800d14be0c544718bb10596018e29980de80a70274367403b8a5200ec02a83930772014a02cd3b7002d015600b814d004e13d2029c01700a302dc9b6403b802e) (ReplayFast.packedGroup 1 0x16000c000803b00be0022000c001000e002c00680190007001c007801500060044002400f80d6003c0098005800e005400280170c9e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34585 : (runProg 6 (evenMask 217) (s34585,get4 s34585 0) p34585).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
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
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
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
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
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
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h44 h46 h54 h61 h64 h76 h82 h84 h91 h106 h107 h110 h116 h119 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have good : Claims4 f s34585 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R Z6996 u28 28),(R u1 Z3 1)⟩,⟨(R Z806 u76 76),Z4654,Z7637,(R Z806 u76 76)⟩,⟨Z1828,(R (R Z5437 u27 27) u91 91),Z1828,Z1828⟩,⟨(R u119 Z2862 119),Z5818,(R u119 Z2862 119),(R u119 Z2862 119)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4252,(R (R Z7135 u28 28) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1077,Z4979,Z7798,Z1077⟩,⟨(R u119 (R u71 Z2013 71) 119),(R (R Z5504 u27 27) u91 91),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨Z3211,(R Z6717 u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4366 u27 27) u91 91),(R Z7276 u116 116),(R u71 Z364 71)⟩,⟨(R Z1312 u28 28),(R (R Z5215 u27 27) u91 91),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2310,Z5645,Z2310,Z2310⟩,⟨Z3491,(R Z6797 u82 82),Z3491,Z3491⟩⟩,⟨⟨Z641,(R Z4519 u107 107),(R Z7466 u116 116),Z641⟩,⟨(R u1 Z1663 1),(R Z5364 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),Z5730,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3690,(R Z6881 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4063 u27 27) u91 91),Z7046,(R u65 Z24 65)⟩,⟨(R u65 Z853 65),Z4695,(R (R Z7693 u28 28) u44 44),(R u65 Z853 65)⟩,⟨(R Z1867 u116 116),(R (R (R Z5454 u27 27) u91 91) u106 106),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),Z5841,(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z292,Z4284,(R Z7159 u44 44),Z292⟩,⟨(R u7 Z1137 7),(R Z5003 u107 107),(R Z7825 u116 116),(R u7 Z1137 7)⟩,⟨Z2052,(R Z5543 u106 106),Z2052,Z2052⟩,⟨Z3326,Z6739,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z424 65),Z4408,(R Z7314 u82 82),(R u65 Z424 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5277 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z5665 u106 106),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3534,Z6818,Z3534,Z3534⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4559 u106 106),(R Z7505 u82 82),(R (R Z677 u30 30) u46 46)⟩,⟨Z1717,(R Z5380 u106 106),Z1717,Z1717⟩,⟨(R Z2585 u54 54),(R (R Z5753 u106 106) u107 107),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3750,(R Z6899 u116 116),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4096,(R Z7068 u82 82),(R u1 Z40 1)⟩,⟨(R u84 Z947 84),Z4728,(R (R Z7744 u28 28) u44 44),(R u84 Z947 84)⟩,⟨Z1921,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1921,Z1921⟩,⟨(R u121 Z2956 121),Z5864,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4319 u27 27) u91 91),Z7197,(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),Z5036,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2076,(R Z5598 u106 106),Z2076,Z2076⟩,⟨Z3378,Z6757,Z3378,Z3378⟩⟩,⟨⟨Z483,Z4440,(R Z7375 u116 116),Z483⟩,⟨Z1577,(R (R (R Z5317 u27 27) u91 91) u106 106),Z1577,Z1577⟩,⟨Z2426,Z5684,Z2426,Z2426⟩,⟨Z3606,(R Z6842 u28 28),Z3606,Z3606⟩⟩,⟨⟨(R u7 Z714 7),(R Z4584 u106 106),(R Z7547 u82 82),(R u7 Z714 7)⟩,⟨(R Z1759 u106 106),Z5397,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2663 u116 116),(R Z5773 u106 106),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3782,(R Z6932 u82 82),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4203,(R Z7097 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1041,Z4944,Z7770,Z1041⟩,⟨(R u110 Z1959 110),(R (R Z5487 u27 27) u91 91),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z3032 57),(R Z6377 u82 82),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4339 u27 27) u91 91),(R Z7249 u28 28),(R u71 Z332 71)⟩,⟨(R u84 Z1226 84),Z5053,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2161 u46 46),(R Z5624 u107 107),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3443,Z6776,Z3443,Z3443⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4484,Z7420,(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨Z1606,Z5344,Z1606,Z1606⟩,⟨(R (R Z2478 u46 46) u64 64),Z5705,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3642,Z6860,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z751 71),Z4624,(R Z7591 u28 28),(R u71 Z751 71)⟩,⟨Z1790,(R (R Z5420 u27 27) u91 91),Z1790,Z1790⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z5795 u107 107),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨Z3830,(R (R Z6955 u44 44) u82 82),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3879,Z7010,(R u1 Z7 1)⟩,⟨(R Z810 u76 76),Z4659,(R (R Z7648 u28 28) u44 44),(R Z810 u76 76)⟩,⟨Z1837,(R (R Z5441 u27 27) u91 91),Z1837,Z1837⟩,⟨(R u119 Z2866 119),Z5822,(R u119 Z2866 119),(R u119 Z2866 119)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4260,Z7145,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4988,(R Z7806 u116 116),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u71 Z2021 71),Z5509,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6722,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4379,(R Z7281 u116 116),(R u71 Z368 71)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5239,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5652,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3501,(R (R Z6802 u44 44) u82 82),Z3501,Z3501⟩⟩,⟨⟨Z649,Z4527,(R Z7472 u116 116),Z649⟩,⟨(R u65 Z1689 65),Z5368,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),Z5737,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3708,(R Z6887 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4071,(R Z7051 u116 116),(R u65 Z28 65)⟩,⟨Z869,Z4703,Z7706,Z869⟩,⟨Z1871,(R (R Z5458 u27 27) u91 91),Z1871,Z1871⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z5848,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z296,Z4292,(R Z7165 u116 116),Z296⟩,⟨(R u71 Z1158 71),(R (R Z5012 u106 106) u107 107),(R Z7833 u44 44),(R u71 Z1158 71)⟩,⟨Z2059,Z5574,Z2059,Z2059⟩,⟨Z3335,Z6743,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z431 65),Z4419,Z7332,(R u65 Z431 65)⟩,⟨Z1485,Z5290,Z1485,Z1485⟩,⟨(R u126 (R u110 Z2394 110) 126),(R Z5670 u106 106),(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3550,Z6824,Z3550,Z3550⟩⟩,⟨⟨Z683,(R Z4567 u106 106),(R (R Z7510 u82 82) u116 116),Z683⟩,⟨Z1729,(R Z5384 u107 107),Z1729,Z1729⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R Z5759 u106 106) u107 107),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,⟨Z3756,Z6906,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4103,(R Z7072 u28 28),(R u1 Z44 1)⟩,⟨(R u84 Z1002 84),Z4924,(R Z7751 u28 28),(R u84 Z1002 84)⟩,⟨Z1925,(R (R (R Z5475 u27 27) u91 91) u107 107),Z1925,Z1925⟩,⟨(R u121 Z2963 121),Z5869,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4323 u27 27) u91 91),(R Z7204 u82 82),(R u71 Z319 71)⟩,⟨(R Z1208 u20 20),Z5040,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2080,Z5604,Z2080,Z2080⟩,⟨Z3385,Z6761,Z3385,Z3385⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4451,Z7385,(R (R Z490 u76 76) u106 106)⟩,⟨Z1582,(R (R Z5321 u27 27) u91 91),Z1582,Z1582⟩,⟨Z2441,Z5689,Z2441,Z2441⟩,⟨Z3611,(R (R Z6846 u28 28) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z722 7),(R Z4600 u107 107),(R Z7554 u82 82),(R u7 Z722 7)⟩,⟨(R Z1763 u106 106),Z5402,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2671,(R Z5782 u106 106),Z2671,Z2671⟩,⟨Z3795,(R Z6936 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4219 u107 107),(R Z7108 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,Z4949,Z7776,Z1049⟩,⟨(R u110 Z1968 110),(R (R Z5491 u27 27) u91 91),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6509,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4344 u27 27) u91 91),Z7259,(R u7 Z336 7)⟩,⟨Z1235,(R Z5198 u106 106),Z1235,Z1235⟩,⟨Z2206,Z5630,Z2206,Z2206⟩,⟨Z3449,Z6782,Z3449,Z3449⟩⟩,⟨⟨Z615,Z4490,(R Z7440 u44 44),Z615⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5351,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u110 Z2482 110),(R Z5713 u106 106),(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3649,(R Z6865 u44 44),Z3649,Z3649⟩⟩,⟨⟨(R u12 Z771 12),Z4632,(R (R Z7595 u28 28) u116 116),(R u12 Z771 12)⟩,⟨Z1797,(R (R Z5424 u27 27) u91 91),Z1797,Z1797⟩,⟨(R u119 Z2758 119),(R Z5803 u107 107),(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨Z3854,Z6973,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3883,(R Z7023 u44 44),(R u1 Z15 1)⟩,⟨(R u1 Z819 1),Z4670,Z7661,(R u1 Z819 1)⟩,⟨Z1849,(R (R Z5446 u27 27) u91 91),Z1849,Z1849⟩,⟨(R u119 Z2873 119),Z5830,(R u119 Z2873 119),(R u119 Z2873 119)⟩⟩,⟨⟨Z268,Z4266,Z7149,Z268⟩,⟨(R (R (R Z1124 u82 82) u94 94) u118 118),(R Z4992 u106 106),(R Z7812 u44 44),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,⟨Z2031,(R Z5522 u106 106),Z2031,Z2031⟩,⟨(R u119 Z3257 119),(R Z6727 u44 44),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨Z387,(R Z4387 u107 107),Z7296,Z387⟩,⟨Z1433,(R Z5258 u106 106),Z1433,Z1433⟩,⟨(R u110 Z2325 110),Z5656,(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3517,(R Z6808 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z653,Z4539,(R Z7477 u116 116),Z653⟩,⟨(R u65 Z1698 65),Z5372,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z5742,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3715,(R Z6891 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4083 u106 106),Z7057,(R u65 Z32 65)⟩,⟨(R Z887 u20 20),Z4711,Z7720,(R Z887 u20 20)⟩,⟨Z1895,(R (R Z5463 u27 27) u91 91),Z1895,Z1895⟩,⟨(R u57 Z2939 57),Z5855,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4306,Z7179,(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z5018 u106 106),(R Z7843 u44 44),(R u71 Z1167 71)⟩,⟨Z2067,Z5586,Z2067,Z2067⟩,⟨Z3352,Z6748,Z3352,Z3352⟩⟩,⟨⟨Z450,Z4427,Z7338,Z450⟩,⟨(R (R Z1495 u94 94) u125 125),Z5308,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2403,(R Z5674 u107 107),Z2403,Z2403⟩,⟨Z3568,Z6832,Z3568,Z3568⟩⟩,⟨⟨(R u110 Z691 110),(R Z4572 u106 106),(R (R Z7523 u28 28) u82 82),(R u110 Z691 110)⟩,⟨Z1738,(R Z5389 u107 107),Z1738,Z1738⟩,⟨Z2629,(R Z5764 u106 106),Z2629,Z2629⟩,⟨Z3760,Z6920,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4112,Z7076,(R u65 Z65 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),Z4930,(R (R Z7757 u28 28) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R (R Z5479 u27 27) u91 91) u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6041,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4328 u27 27) u91 91),Z7221,(R u71 Z324 71)⟩,⟨(R u84 Z1215 84),Z5044,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2086 57),(R Z5610 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3425,Z6766,Z3425,Z3425⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4459,(R Z7405 u82 82),(R (R Z540 u76 76) u91 91)⟩,⟨Z1594,(R (R Z5325 u27 27) u91 91),Z1594,Z1594⟩,⟨(R Z2450 u107 107),Z5694,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3616,Z6851,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z736 71),(R Z4611 u107 107),(R (R (R Z7562 u44 44) u82 82) u116 116),(R u71 Z736 71)⟩,⟨Z1768,Z5407,Z1768,Z1768⟩,⟨Z2678,(R Z5786 u106 106),Z2678,Z2678⟩,⟨Z3803,Z6940,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4228,Z7122,(R u84 Z179 84)⟩,⟨Z1058,(R (R Z4953 u27 27) u91 91),Z7782,Z1058⟩,⟨(R u7 Z1984 7),(R (R Z5495 u27 27) u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6593 u116 116),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4350 u27 27) u91 91),Z7265,(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),Z5204,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2285,Z5635,Z2285,Z2285⟩,⟨Z3456,Z6786,Z3456,Z3456⟩⟩,⟨⟨Z623,Z4498,Z7455,Z623⟩,⟨Z1640,Z5356,Z1640,Z1640⟩,⟨Z2489,(R Z5717 u107 107),Z2489,Z2489⟩,⟨Z3666,(R Z6870 u44 44),Z3666,Z3666⟩⟩,⟨⟨Z787,Z4640,Z7606,Z787⟩,⟨(R Z1816 u107 107),(R (R Z5428 u27 27) u91 91),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u119 Z2853 119),(R Z5810 u107 107),(R u119 Z2853 119),(R u119 Z2853 119)⟩,⟨Z3861,(R Z6978 u44 44),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4056,(R (R Z7032 u44 44) u116 116),(R u65 Z20 65)⟩,⟨(R u1 Z827 1),Z4683,(R Z7674 u44 44),(R u1 Z827 1)⟩,⟨Z1857,(R (R Z5450 u27 27) u91 91),Z1857,Z1857⟩,⟨(R u119 Z2877 119),Z5835,(R u119 Z2877 119),(R u119 Z2877 119)⟩⟩,⟨⟨Z287,(R Z4275 u106 106),(R Z7154 u44 44),Z287⟩,⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z4997,(R Z7819 u44 44),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,⟨Z2041,Z5528,Z2041,Z2041⟩,⟨Z3319,Z6733,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),Z4399,Z7300,(R u65 Z415 65)⟩,⟨Z1447,(R Z5269 u106 106),Z1447,Z1447⟩,⟨Z2334,Z5661,Z2334,Z2334⟩,⟨Z3524,Z6812,Z3524,Z3524⟩⟩,⟨⟨(R Z673 u30 30),Z4548,(R (R Z7491 u28 28) u82 82),(R Z673 u30 30)⟩,⟨(R u65 Z1704 65),(R Z5376 u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2563,Z5748,Z2563,Z2563⟩,⟨Z3735,Z6895,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4091,Z7061,(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z4719,(R Z7735 u28 28),(R Z940 u20 20)⟩,⟨Z1905,(R (R (R Z5467 u27 27) u91 91) u106 106),Z1905,Z1905⟩,⟨(R u57 Z2946 57),Z5859,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4314 u27 27) u91 91),Z7189,(R u7 Z308 7)⟩,⟨(R u119 (R u71 Z1174 71) 119),(R Z5025 u107 107),(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨Z2072,Z5590,Z2072,Z2072⟩,⟨Z3372,Z6752,Z3372,Z3372⟩⟩,⟨⟨(R u12 Z456 12),(R Z4432 u106 106),(R Z7357 u28 28),(R u12 Z456 12)⟩,⟨(R Z1499 u125 125),(R (R Z5313 u27 27) u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2412,Z5680,Z2412,Z2412⟩,⟨Z3593,Z6836,Z3593,Z3593⟩⟩,⟨⟨Z705,(R Z4579 u106 106),(R Z7533 u82 82),Z705⟩,⟨Z1750,Z5393,Z1750,Z1750⟩,⟨(R u119 Z2656 119),(R Z5769 u106 106),(R u119 Z2656 119),(R u119 Z2656 119)⟩,⟨Z3775,Z6925,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z88,Z4120,(R Z7083 u82 82),Z88⟩,⟨Z1023,Z4940,(R (R Z7763 u28 28) u44 44),Z1023⟩,⟨(R u110 Z1952 110),(R (R Z5483 u27 27) u91 91),(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u57 Z3020 57),Z6281,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4334 u27 27) u91 91) u107 107),Z7232,(R u71 Z328 71)⟩,⟨Z1222,Z5049,Z1222,Z1222⟩,⟨(R u121 Z2128 121),(R Z5617 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3433,Z6770,Z3433,Z3433⟩⟩,⟨⟨(R u12 Z547 12),Z4472,Z7414,(R u12 Z547 12)⟩,⟨(R Z1602 u91 91),Z5340,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2454,Z5700,Z2454,Z2454⟩,⟨Z3632,Z6856,Z3632,Z3632⟩⟩,⟨⟨(R u71 Z745 71),(R Z4618 u107 107),Z7582,(R u71 Z745 71)⟩,⟨Z1777,Z5414,Z1777,Z1777⟩,⟨(R Z2691 u20 20),(R Z5791 u107 107),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3823,(R Z6944 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z194,Z4244,(R Z7131 u28 28),Z194⟩,⟨Z1073,(R (R Z4960 u27 27) u91 91),(R Z7787 u44 44),Z1073⟩,⟨(R u7 Z1995 7),(R (R Z5500 u27 27) u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6713,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4359 u27 27) u91 91),(R Z7270 u116 116),(R u7 Z344 7)⟩,⟨Z1288,(R (R Z5210 u27 27) u91 91),Z1288,Z1288⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z5640,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3472,(R Z6791 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z632,Z4510,Z7462,Z632⟩,⟨(R (R Z1656 u94 94) u128 128),Z5360,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2498,(R Z5723 u107 107),Z2498,Z2498⟩,⟨Z3672,Z6875,Z3672,Z3672⟩⟩,⟨⟨Z799,Z4646,(R Z7619 u44 44),Z799⟩,⟨Z1821,(R (R (R Z5433 u27 27) u91 91) u106 106),Z1821,Z1821⟩,⟨(R u119 Z2857 119),(R Z5814 u107 107),(R u119 Z2857 119),(R u119 Z2857 119)⟩,⟨Z3866,(R Z6988 u44 44),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3876,Z7003,(R u1 Z4 1)⟩,⟨(R Z807 u76 76),Z4655,(R Z7639 u44 44),(R Z807 u76 76)⟩,⟨Z1830,(R (R Z5438 u27 27) u91 91),Z1830,Z1830⟩,⟨(R u119 Z2863 119),Z5819,(R u119 Z2863 119),(R u119 Z2863 119)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4254 u27 27) u91 91),Z7139,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1079,Z4985,(R Z7799 u44 44),Z1079⟩,⟨(R u71 Z2016 71),(R (R Z5505 u27 27) u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3230,Z6718,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4367 u27 27) u91 91),Z7278,(R u71 Z365 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5220 u27 27) u91 91),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2313,Z5648,Z2313,Z2313⟩,⟨Z3495,(R Z6799 u82 82),Z3495,Z3495⟩⟩,⟨⟨Z644,Z4523,Z7468,Z644⟩,⟨(R u1 Z1666 1),Z5365,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z5731,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3691,Z6884,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4064 u27 27) u91 91),Z7047,(R u65 Z25 65)⟩,⟨(R u65 Z854 65),Z4696,Z7699,(R u65 Z854 65)⟩,⟨(R Z1868 u116 116),(R (R (R Z5455 u27 27) u91 91) u107 107),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z5842,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z293,Z4286,Z7160,Z293⟩,⟨(R u7 Z1141 7),Z5006,(R Z7827 u44 44),(R u7 Z1141 7)⟩,⟨Z2053,(R Z5549 u106 106),Z2053,Z2053⟩,⟨Z3327,Z6740,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z427 65),Z4411,Z7320,(R u65 Z427 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5278 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z5666 u106 106),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3545,Z6820,Z3545,Z3545⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4560 u106 106),(R Z7506 u82 82),(R (R Z678 u30 30) u46 46)⟩,⟨Z1723,(R Z5381 u106 106),Z1723,Z1723⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z5754 u106 106) u107 107),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3752,Z6902,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4099,Z7069,(R u1 Z41 1)⟩,⟨(R u84 Z950 84),Z4730,(R Z7748 u28 28),(R u84 Z950 84)⟩,⟨Z1922,(R (R (R Z5472 u27 27) u91 91) u106 106),Z1922,Z1922⟩,⟨(R u121 Z2957 121),Z5866,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4320 u27 27) u91 91),(R Z7198 u44 44),(R u7 Z316 7)⟩,⟨(R Z1205 u20 20),Z5037,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2077,(R Z5599 u107 107),Z2077,Z2077⟩,⟨Z3380,Z6758,Z3380,Z3380⟩⟩,⟨⟨(R Z487 u76 76),Z4443,Z7377,(R Z487 u76 76)⟩,⟨(R Z1578 u27 27),(R (R (R Z5318 u27 27) u91 91) u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2427,Z5685,Z2427,Z2427⟩,⟨Z3608,(R Z6843 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z716 7),(R Z4586 u106 106),(R (R Z7550 u82 82) u116 116),(R u7 Z716 7)⟩,⟨(R Z1760 u106 106),Z5399,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2667,(R Z5775 u106 106),Z2667,Z2667⟩,⟨Z3783,Z6933,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4204,Z7101,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,Z4946,Z7771,Z1044⟩,⟨(R u110 Z1961 110),(R (R Z5488 u27 27) u91 91),(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u121 Z3045 121),(R Z6409 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4340 u27 27) u91 91),(R Z7251 u28 28),(R u71 Z333 71)⟩,⟨(R u84 Z1227 84),Z5054,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5626,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3445,(R Z6779 u82 82),Z3445,Z3445⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),Z4486,Z7425,(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨Z1614,Z5345,Z1614,Z1614⟩,⟨(R (R Z2479 u44 44) u64 64),(R (R Z5708 u106 106) u107 107),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3644,(R Z6861 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z754,Z4627,(R Z7592 u28 28),Z754⟩,⟨Z1791,(R (R (R Z5421 u27 27) u91 91) u106 106),Z1791,Z1791⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z5796 u107 107),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨Z3833,(R (R Z6957 u82 82) u116 116),Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3880,Z7016,(R u1 Z12 1)⟩,⟨Z811,Z4663,Z7654,Z811⟩,⟨Z1845,(R (R Z5443 u27 27) u91 91),Z1845,Z1845⟩,⟨(R u119 Z2868 119),Z5824,(R u119 Z2868 119),(R u119 Z2868 119)⟩⟩,⟨⟨Z247,Z4263,Z7146,Z247⟩,⟨(R (R Z1101 u30 30) u54 54),Z4989,(R Z7808 u44 44),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5519,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),Z6724,(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z4380,(R Z7285 u116 116),(R u71 Z369 71)⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),Z5240,(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5653 u106 106),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,(R Z6803 u82 82),Z3503,Z3503⟩⟩,⟨⟨Z650,Z4531,Z7474,Z650⟩,⟨(R u65 Z1692 65),Z5369,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z5738,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,Z6888,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4076,Z7053,(R u65 Z29 65)⟩,⟨Z882,Z4706,Z7712,Z882⟩,⟨Z1879,(R (R Z5459 u27 27) u91 91),Z1879,Z1879⟩,⟨(R u57 Z2935 57),Z5850,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z297,Z4296,(R (R Z7168 u44 44) u116 116),Z297⟩,⟨(R u71 Z1161 71),(R Z5015 u106 106),Z7834,(R u71 Z1161 71)⟩,⟨Z2061,Z5575,Z2061,Z2061⟩,⟨Z3337,(R Z6744 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z436,Z4422,Z7334,Z436⟩,⟨Z1487,Z5291,Z1487,Z1487⟩,⟨(R u110 (R Z2396 u106 106) 110),(R Z5671 u106 106),(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨Z3563,Z6826,Z3563,Z3563⟩⟩,⟨⟨(R u110 Z685 110),(R Z4568 u106 106),(R Z7516 u82 82),(R u110 Z685 110)⟩,⟨Z1730,(R Z5386 u107 107),Z1730,Z1730⟩,⟨(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R Z5760 u106 106) u107 107),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2612 u82 82) u116 116) u118 118) u122 122)⟩,⟨Z3757,Z6911,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4104,Z7073,(R u1 Z45 1)⟩,⟨(R u84 Z1004 84),Z4926,(R Z7754 u28 28),(R u84 Z1004 84)⟩,⟨Z1928,(R (R (R Z5476 u27 27) u91 91) u107 107),Z1928,Z1928⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5871,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4324 u27 27) u91 91),(R Z7209 u82 82),(R u71 Z320 71)⟩,⟨(R u84 Z1209 84),Z5041,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2081,Z5606,Z2081,Z2081⟩,⟨Z3386,(R Z6762 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z491 u106 106),Z4452,(R Z7386 u116 116),(R Z491 u106 106)⟩,⟨Z1583,(R (R Z5322 u27 27) u91 91),Z1583,Z1583⟩,⟨Z2443,Z5691,Z2443,Z2443⟩,⟨Z3613,Z6848,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z723 7),(R Z4602 u107 107),(R (R Z7555 u82 82) u116 116),(R u7 Z723 7)⟩,⟨(R Z1764 u106 106),Z5403,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2672,(R Z5783 u106 106),Z2672,Z2672⟩,⟨Z3799,Z6937,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z141,(R Z4220 u107 107),Z7112,Z141⟩,⟨Z1051,Z4950,Z7777,Z1051⟩,⟨(R Z1973 u118 118),(R (R Z5492 u27 27) u91 91),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z3071,(R Z6545 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4346 u27 27) u91 91),(R Z7261 u44 44),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R Z5199 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,Z5631,Z2207,Z2207⟩,⟨Z3451,(R Z6783 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z618,Z4491,(R Z7444 u28 28),Z618⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5352,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u110 Z2484 110),(R Z5714 u106 106),(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3651,Z6866,Z3651,Z3651⟩⟩,⟨⟨Z774,Z4634,Z7599,Z774⟩,⟨(R Z1813 u107 107),(R (R Z5425 u27 27) u91 91),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u119 Z2761 119),(R Z5805 u107 107),(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨Z3858,Z6974,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3884,Z7024,(R u1 Z17 1)⟩,⟨(R u1 Z821 1),Z4671,Z7667,(R u1 Z821 1)⟩,⟨Z1851,(R (R Z5447 u27 27) u91 91),Z1851,Z1851⟩,⟨(R u119 Z2874 119),Z5832,(R u119 Z2874 119),(R u119 Z2874 119)⟩⟩,⟨⟨Z269,Z4268,(R Z7150 u116 116),Z269⟩,⟨(R (R Z1125 u82 82) u118 118),(R Z4993 u107 107),(R (R Z7813 u44 44) u116 116),(R (R Z1125 u82 82) u118 118)⟩,⟨Z2033,Z5524,Z2033,Z2033⟩,⟨(R (R Z3260 u125 125) u128 128),Z6728,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4388 u107 107),(R Z7297 u28 28),(R u1 Z392 1)⟩,⟨(R u84 Z1435 84),Z5261,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u110 Z2326 110),Z5657,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3519,Z6809,Z3519,Z3519⟩⟩,⟨⟨Z654,Z4540,(R Z7481 u116 116),Z654⟩,⟨(R u65 Z1700 65),(R (R Z5373 u106 106) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2550 121),Z5744,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3722,Z6892,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4084 u106 106),(R Z7058 u28 28),(R u65 Z33 65)⟩,⟨(R Z888 u20 20),Z4712,(R Z7721 u116 116),(R Z888 u20 20)⟩,⟨Z1897,(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),Z1897,Z1897⟩,⟨(R u57 Z2940 57),Z5856,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4307,Z7182,(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R Z5019 u106 106),(R (R Z7844 u44 44) u116 116),(R u71 Z1169 71)⟩,⟨Z2068,Z5587,Z2068,Z2068⟩,⟨Z3353,Z6749,Z3353,Z3353⟩⟩,⟨⟨(R u12 Z452 12),Z4428,Z7340,(R u12 Z452 12)⟩,⟨(R (R Z1496 u94 94) u125 125),Z5309,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2404,(R Z5677 u107 107),Z2404,Z2404⟩,⟨Z3570,Z6833,Z3570,Z3570⟩⟩,⟨⟨(R u110 Z693 110),(R Z4574 u106 106),(R (R Z7525 u28 28) u82 82),(R u110 Z693 110)⟩,⟨Z1739,Z5390,Z1739,Z1739⟩,⟨(R u119 Z2651 119),(R Z5765 u106 106),(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨Z3762,(R Z6922 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,Z7077,(R u65 Z66 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),Z4931,(R (R Z7759 u28 28) u44 44),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R (R Z5480 u27 27) u91 91) u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6209,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4330 u27 27) u91 91) u106 106),(R Z7223 u44 44),(R u71 Z325 71)⟩,⟨(R u84 Z1219 84),Z5045,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2089 57),(R Z5613 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3427,Z6767,Z3427,Z3427⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4462,(R (R Z7407 u44 44) u82 82),(R (R Z541 u76 76) u107 107)⟩,⟨Z1595,(R (R Z5326 u27 27) u91 91),Z1595,Z1595⟩,⟨Z2451,Z5695,Z2451,Z2451⟩,⟨Z3618,(R Z6852 u44 44),Z3618,Z3618⟩⟩,⟨⟨(R u71 Z739 71),(R Z4612 u107 107),(R Z7568 u28 28),(R u71 Z739 71)⟩,⟨Z1770,Z5408,Z1770,Z1770⟩,⟨Z2680,(R Z5788 u106 106),Z2680,Z2680⟩,⟨Z3805,Z6941,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4232,(R Z7128 u28 28),(R u84 Z183 84)⟩,⟨Z1067,(R (R Z4954 u27 27) u91 91),(R Z7783 u44 44),Z1067⟩,⟨(R u7 Z1986 7),(R (R Z5496 u27 27) u91 91),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6653,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4352 u27 27) u91 91),Z7266,(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),Z5206,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2289 u106 106) u107 107),Z5636,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3458,Z6787,Z3458,Z3458⟩⟩,⟨⟨Z625,Z4502,(R Z7457 u44 44),Z625⟩,⟨Z1649,Z5357,Z1649,Z1649⟩,⟨(R u110 Z2491 110),(R Z5718 u107 107),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3668,Z6871,Z3668,Z3668⟩⟩,⟨⟨Z788,Z4642,Z7612,Z788⟩,⟨(R Z1817 u107 107),(R (R Z5429 u27 27) u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u119 Z2854 119),(R Z5811 u107 107),(R u119 Z2854 119),(R u119 Z2854 119)⟩,⟨Z3862,Z6979,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4059,Z7037,(R u65 Z21 65)⟩,⟨(R u1 Z828 1),Z4686,Z7675,(R u1 Z828 1)⟩,⟨Z1859,(R (R Z5451 u27 27) u91 91),Z1859,Z1859⟩,⟨Z2878,Z5837,Z2878,Z2878⟩⟩,⟨⟨Z288,(R Z4276 u106 106),Z7155,Z288⟩,⟨Z1129,Z4999,Z7820,Z1129⟩,⟨Z2042,Z5529,Z2042,Z2042⟩,⟨Z3321,Z6735,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z418 65),Z4400,Z7301,(R u65 Z418 65)⟩,⟨Z1461,(R Z5270 u106 106),Z1461,Z1461⟩,⟨Z2336,Z5662,Z2336,Z2336⟩,⟨Z3528,Z6813,Z3528,Z3528⟩⟩,⟨⟨(R Z674 u46 46),Z4550,(R Z7494 u82 82),(R Z674 u46 46)⟩,⟨Z1706,(R Z5377 u106 106),Z1706,Z1706⟩,⟨Z2576,Z5749,Z2576,Z2576⟩,⟨Z3737,Z6896,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4092,Z7062,(R u1 Z37 1)⟩,⟨(R (R Z941 u20 20) u27 27),Z4722,(R (R Z7737 u28 28) u44 44),(R (R Z941 u20 20) u27 27)⟩,⟨Z1914,(R (R (R Z5468 u27 27) u91 91) u106 106),Z1914,Z1914⟩,⟨(R u57 Z2947 57),Z5860,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4315 u27 27) u91 91),(R Z7192 u28 28),(R u7 Z309 7)⟩,⟨(R u119 (R u71 Z1175 71) 119),(R Z5027 u107 107),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨Z2073,Z5592,Z2073,Z2073⟩,⟨Z3373,(R Z6754 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z459,(R Z4435 u107 107),Z7364,Z459⟩,⟨Z1553,(R (R Z5314 u27 27) u91 91),Z1553,Z1553⟩,⟨Z2413,Z5681,Z2413,Z2413⟩,⟨Z3594,(R Z6839 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z707 7),(R Z4580 u106 106),(R (R Z7535 u44 44) u82 82),(R u7 Z707 7)⟩,⟨Z1751,Z5394,Z1751,Z1751⟩,⟨(R u119 Z2657 119),(R Z5770 u106 106),(R u119 Z2657 119),(R u119 Z2657 119)⟩,⟨Z3776,Z6926,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4195 u27 27) u91 91),(R Z7084 u82 82),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1032,Z4941,(R (R (R Z7764 u28 28) u44 44) u116 116),Z1032⟩,⟨Z1954,(R (R Z5484 u27 27) u91 91),Z1954,Z1954⟩,⟨(R u57 Z3021 57),Z6313,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4335 u27 27) u91 91) u107 107),Z7242,(R u71 Z329 71)⟩,⟨Z1223,Z5050,Z1223,Z1223⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5621 u107 107),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3434,Z6772,Z3434,Z3434⟩⟩,⟨⟨(R u12 Z548 12),(R Z4474 u106 106),Z7416,(R u12 Z548 12)⟩,⟨Z1603,Z5341,Z1603,Z1603⟩,⟨Z2463,Z5702,Z2463,Z2463⟩,⟨Z3633,Z6857,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z746 71),(R Z4619 u107 107),(R Z7588 u28 28),(R u71 Z746 71)⟩,⟨Z1779,Z5417,Z1779,Z1779⟩,⟨(R Z2692 u20 20),(R Z5792 u107 107),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3827,(R (R Z6949 u28 28) u82 82),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4246,(R Z7132 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1074,(R (R Z4964 u27 27) u91 91),(R Z7789 u116 116),Z1074⟩,⟨(R u71 Z2007 71),(R (R Z5501 u27 27) u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6714,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4360 u27 27) u91 91),Z7272,(R u71 Z361 71)⟩,⟨Z1296,(R (R Z5211 u27 27) u91 91),Z1296,Z1296⟩,⟨(R (R Z2293 u76 76) u107 107),Z5641,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3475,(R Z6793 u82 82),Z3475,Z3475⟩⟩,⟨⟨Z635,(R Z4514 u106 106),Z7463,Z635⟩,⟨(R Z1657 u128 128),Z5361,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2505 u128 128),(R Z5724 u107 107),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3675,(R Z6876 u116 116),Z3675,Z3675⟩⟩,⟨⟨Z800,Z4647,Z7620,Z800⟩,⟨Z1822,(R (R (R Z5434 u27 27) u91 91) u107 107),Z1822,Z1822⟩,⟨(R u119 Z2858 119),(R Z5815 u107 107),(R u119 Z2858 119),(R u119 Z2858 119)⟩,⟨Z3868,(R Z6990 u116 116),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3877,Z7006,(R u1 Z5 1)⟩,⟨Z808,Z4656,(R Z7641 u116 116),Z808⟩,⟨Z1831,(R (R Z5439 u27 27) u91 91),Z1831,Z1831⟩,⟨(R u119 Z2864 119),Z5820,(R u119 Z2864 119),(R u119 Z2864 119)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4255 u27 27) u91 91),(R Z7141 u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1082,Z4986,Z7800,Z1082⟩,⟨(R u71 Z2018 71),(R (R Z5506 u27 27) u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),Z6719,(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4371,(R Z7279 u44 44),(R u71 Z366 71)⟩,⟨Z1317,(R (R Z5221 u27 27) u91 91),Z1317,Z1317⟩,⟨(R (R Z2316 u46 46) u61 61),Z5649,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3498,(R Z6800 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z646,Z4524,Z7469,Z646⟩,⟨(R u1 Z1672 1),Z5366,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2524 57),Z5734,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3696,Z6885,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4067,Z7048,(R u65 Z26 65)⟩,⟨(R u65 Z856 65),Z4699,(R Z7701 u44 44),(R u65 Z856 65)⟩,⟨(R Z1869 u116 116),(R (R Z5456 u27 27) u91 91),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2904 u54 54) u64 64),Z5845,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z294,Z4288,(R Z7161 u116 116),Z294⟩,⟨(R u7 Z1143 7),Z5008,(R (R Z7828 u44 44) u116 116),(R u7 Z1143 7)⟩,⟨Z2055,(R Z5556 u107 107),Z2055,Z2055⟩,⟨Z3331,Z6741,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z428 65),Z4412,(R Z7322 u28 28),(R u65 Z428 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5281 u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 (R u110 Z2388 110) 126),(R Z5667 u106 106),(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3546,Z6822,Z3546,Z3546⟩⟩,⟨⟨Z679,(R Z4562 u106 106),(R Z7507 u82 82),Z679⟩,⟨Z1724,(R Z5382 u107 107),Z1724,Z1724⟩,⟨(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R Z5757 u106 106) u107 107),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u82 82) u116 116) u118 118) u122 122)⟩,⟨Z3753,(R Z6903 u82 82),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4100,Z7070,(R u1 Z42 1)⟩,⟨(R Z969 u91 91),Z4732,(R Z7749 u28 28),(R Z969 u91 91)⟩,⟨Z1923,(R (R (R Z5473 u27 27) u91 91) u107 107),Z1923,Z1923⟩,⟨(R u121 Z2961 121),Z5867,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4321 u27 27) u91 91),(R Z7200 u116 116),(R u7 Z317 7)⟩,⟨Z1206,Z5038,Z1206,Z1206⟩,⟨Z2078,Z5600,Z2078,Z2078⟩,⟨Z3382,Z6759,Z3382,Z3382⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4447,Z7383,(R (R Z488 u76 76) u106 106)⟩,⟨(R Z1579 u27 27),(R (R Z5319 u27 27) u91 91),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2435,Z5686,Z2435,Z2435⟩,⟨Z3609,(R (R Z6844 u28 28) u44 44),Z3609,Z3609⟩⟩,⟨⟨(R u7 Z719 7),(R Z4587 u106 106),(R Z7552 u82 82),(R u7 Z719 7)⟩,⟨Z1761,Z5400,Z1761,Z1761⟩,⟨Z2668,(R Z5777 u106 106),Z2668,Z2668⟩,⟨Z3793,Z6934,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4215 u106 106),Z7104,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,Z4947,(R Z7772 u44 44),Z1046⟩,⟨Z1963,(R (R Z5489 u27 27) u91 91),Z1963,Z1963⟩,⟨(R u121 Z3046 121),Z6425,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,(R (R Z4342 u27 27) u91 91),(R Z7252 u28 28),Z334⟩,⟨Z1228,Z5056,Z1228,Z1228⟩,⟨Z2200,Z5628,Z2200,Z2200⟩,⟨Z3446,Z6780,Z3446,Z3446⟩⟩,⟨⟨Z599,Z4488,Z7428,Z599⟩,⟨(R (R Z1627 u28 28) u30 30),Z5346,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z5709 u106 106),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3645,Z6863,Z3645,Z3645⟩⟩,⟨⟨Z758,Z4628,(R (R Z7593 u28 28) u44 44),Z758⟩,⟨Z1792,(R (R (R Z5422 u27 27) u91 91) u107 107),Z1792,Z1792⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z5797 u107 107),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3835,(R Z6961 u28 28),Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,Z7019,(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z4666,(R Z7656 u44 44),(R u1 Z814 1)⟩,⟨Z1846,(R (R (R Z5444 u27 27) u91 91) u106 106),Z1846,Z1846⟩,⟨(R u119 Z2869 119),Z5826,(R u119 Z2869 119),(R u119 Z2869 119)⟩⟩,⟨⟨Z261,Z4264,Z7147,Z261⟩,⟨(R (R Z1102 u30 30) u54 54),Z4990,Z7809,(R (R Z1102 u30 30) u54 54)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5520,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨(R u119 Z3254 119),Z6725,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4383 u106 106),(R (R Z7288 u44 44) u116 116),(R u71 Z370 71)⟩,⟨(R (R (R Z1340 u82 82) u94 94) u122 122),Z5243,(R (R (R Z1340 u82 82) u94 94) u122 122),(R (R (R Z1340 u82 82) u94 94) u122 122)⟩,⟨(R Z2321 u61 61),(R Z5654 u107 107),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3505,Z6806,Z3505,Z3505⟩⟩,⟨⟨Z651,Z4532,(R Z7475 u44 44),Z651⟩,⟨(R u65 Z1694 65),Z5370,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z5740,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,Z6889,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4079,Z7055,(R u65 Z30 65)⟩,⟨(R Z885 u20 20),Z4707,Z7718,(R Z885 u20 20)⟩,⟨Z1893,(R (R Z5460 u27 27) u91 91),Z1893,Z1893⟩,⟨(R u57 Z2936 57),Z5852,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z298,Z4300,(R Z7170 u116 116),Z298⟩,⟨(R u71 Z1163 71),(R Z5016 u106 106),(R Z7835 u116 116),(R u71 Z1163 71)⟩,⟨Z2062,Z5582,Z2062,Z2062⟩,⟨Z3341,Z6745,Z3341,Z3341⟩⟩,⟨⟨Z440,Z4423,Z7336,Z440⟩,⟨Z1490,Z5296,Z1490,Z1490⟩,⟨Z2401,(R Z5672 u107 107),Z2401,Z2401⟩,⟨Z3564,Z6830,Z3564,Z3564⟩⟩,⟨⟨(R u110 Z687 110),(R Z4570 u106 106),(R (R Z7518 u44 44) u82 82),(R u110 Z687 110)⟩,⟨Z1735,(R Z5387 u107 107),Z1735,Z1735⟩,⟨Z2613,(R Z5761 u106 106),Z2613,Z2613⟩,⟨Z3758,(R Z6913 u44 44),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4107,Z7074,(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),(R Z4927 u106 106),(R (R Z7755 u28 28) u44 44),(R u84 Z1013 84)⟩,⟨Z1931,(R (R (R Z5477 u27 27) u91 91) u107 107),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5872,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4325 u27 27) u91 91),(R (R Z7211 u44 44) u82 82),(R u71 Z321 71)⟩,⟨Z1212,Z5042,Z1212,Z1212⟩,⟨Z2082,Z5607,Z2082,Z2082⟩,⟨Z3388,Z6764,Z3388,Z3388⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4455,(R Z7398 u82 82),(R (R Z492 u76 76) u106 106)⟩,⟨Z1588,(R (R Z5323 u27 27) u91 91),Z1588,Z1588⟩,⟨(R Z2448 u107 107),Z5692,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3614,Z6849,Z3614,Z3614⟩⟩,⟨⟨(R u7 Z725 7),(R Z4606 u107 107),(R (R Z7559 u82 82) u116 116),(R u7 Z725 7)⟩,⟨Z1765,Z5404,Z1765,Z1765⟩,⟨Z2674,(R Z5784 u106 106),Z2674,Z2674⟩,⟨Z3800,Z6938,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4224,Z7113,(R u12 Z152 12)⟩,⟨Z1054,Z4951,(R Z7778 u44 44),Z1054⟩,⟨Z1977,(R (R Z5493 u27 27) u91 91),Z1977,Z1977⟩,⟨(R (R Z3092 u44 44) u64 64),(R (R Z6553 u28 28) u44 44),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4347 u27 27) u91 91),Z7262,(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),Z5200,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2210 u44 44),Z5632,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3454,Z6784,Z3454,Z3454⟩⟩,⟨⟨Z620,Z4494,(R Z7447 u28 28),Z620⟩,⟨Z1637,(R Z5353 u106 106),Z1637,Z1637⟩,⟨Z2485,(R Z5715 u106 106),Z2485,Z2485⟩,⟨Z3663,(R Z6867 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u12 Z777 12),Z4635,(R Z7601 u44 44),(R u12 Z777 12)⟩,⟨Z1814,(R (R Z5426 u27 27) u91 91),Z1814,Z1814⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z5806 u107 107),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3859,Z6975,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3885,(R Z7025 u116 116),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z4675,(R Z7671 u116 116),(R u1 Z823 1)⟩,⟨Z1853,(R (R Z5448 u27 27) u91 91),Z1853,Z1853⟩,⟨(R u119 Z2875 119),Z5833,(R u119 Z2875 119),(R u119 Z2875 119)⟩⟩,⟨⟨Z270,Z4272,Z7152,Z270⟩,⟨(R (R Z1126 u94 94) u118 118),Z4994,(R Z7815 u116 116),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2036,Z5526,Z2036,Z2036⟩,⟨Z3317,Z6731,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z398 1),Z4391,Z7298,(R u1 Z398 1)⟩,⟨(R u84 Z1438 84),Z5264,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u110 Z2330 110),Z5658,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3521,Z6810,Z3521,Z3521⟩⟩,⟨⟨Z657,Z4544,(R Z7483 u44 44),Z657⟩,⟨(R u65 Z1701 65),(R Z5374 u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2556,Z5745,Z2556,Z2556⟩,⟨Z3724,Z6893,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4087 u107 107),Z7059,(R u65 Z34 65)⟩,⟨(R Z890 u20 20),Z4716,(R Z7727 u44 44),(R Z890 u20 20)⟩,⟨Z1898,(R (R (R Z5465 u27 27) u91 91) u106 106),Z1898,Z1898⟩,⟨(R u57 Z2941 57),Z5857,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4308,Z7185,(R u7 Z306 7)⟩,⟨(R u119 (R u71 Z1171 71) 119),(R Z5020 u106 106),(R Z7846 u116 116),(R u119 (R u71 Z1171 71) 119)⟩,⟨Z2069,(R Z5588 u106 106),Z2069,Z2069⟩,⟨Z3357,(R Z6750 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u12 Z453 12),(R Z4430 u106 106),Z7347,(R u12 Z453 12)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5310,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2405,(R Z5678 u107 107),Z2405,Z2405⟩,⟨Z3589,Z6834,Z3589,Z3589⟩⟩,⟨⟨(R u110 Z696 110),(R Z4575 u106 106),(R (R Z7526 u28 28) u82 82),(R u110 Z696 110)⟩,⟨Z1741,Z5391,Z1741,Z1741⟩,⟨(R u119 Z2652 119),(R Z5766 u106 106),(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z3763,Z6923,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R Z7078 u44 44),(R u65 Z68 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z4933,(R Z7760 u28 28),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5481 u27 27) u91 91),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3018,Z6245,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4331 u27 27) u91 91) u106 106),Z7224,(R u71 Z326 71)⟩,⟨(R u84 Z1220 84),Z5047,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u57 Z2095 57),(R Z5615 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3428,Z6768,Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4464,Z7411,(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R Z1600 u91 91),Z5328,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2452 u107 107),Z5696,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3619,Z6853,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z740 71),(R Z4614 u107 107),Z7572,(R u71 Z740 71)⟩,⟨Z1773,Z5412,Z1773,Z1773⟩,⟨Z2683,(R Z5789 u107 107),Z2683,Z2683⟩,⟨Z3806,(R Z6942 u44 44),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4236,(R Z7129 u28 28),(R u84 Z186 84)⟩,⟨Z1070,(R (R (R Z4956 u27 27) u91 91) u106 106),Z7784,Z1070⟩,⟨(R u7 Z1990 7),(R (R Z5497 u27 27) u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3107,Z6661,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4356 u27 27) u91 91),Z7267,(R u7 Z342 7)⟩,⟨(R u121 Z1280 121),(R (R Z5208 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z5637,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3469,Z6788,Z3469,Z3469⟩⟩,⟨⟨Z628,Z4506,(R Z7459 u116 116),Z628⟩,⟨(R (R Z1654 u94 94) u128 128),Z5358,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u110 Z2493 110),(R Z5720 u107 107),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3670,(R Z6872 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z794,Z4643,(R Z7616 u116 116),Z794⟩,⟨Z1818,(R (R Z5431 u27 27) u91 91),Z1818,Z1818⟩,⟨(R u119 Z2855 119),(R Z5812 u107 107),(R u119 Z2855 119),(R u119 Z2855 119)⟩,⟨Z3863,(R Z6980 u116 116),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4060,(R Z7043 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z849 65),Z4688,(R Z7676 u116 116),(R u65 Z849 65)⟩,⟨Z1862,(R (R Z5452 u27 27) u91 91),Z1862,Z1862⟩,⟨Z2897,Z5839,Z2897,Z2897⟩⟩,⟨⟨Z289,(R Z4280 u107 107),(R Z7156 u116 116),Z289⟩,⟨(R u7 Z1132 7),Z5000,(R Z7823 u44 44),(R u7 Z1132 7)⟩,⟨Z2044,Z5530,Z2044,Z2044⟩,⟨Z3322,Z6736,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z421 65),Z4403,Z7302,(R u65 Z421 65)⟩,⟨Z1464,(R Z5273 u106 106),Z1464,Z1464⟩,⟨(R Z2347 u125 125),(R (R Z5663 u106 106) u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3530,(R Z6814 u44 44),Z3530,Z3530⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4551,(R Z7495 u82 82),(R (R Z675 u30 30) u46 46)⟩,⟨Z1712,(R Z5378 u106 106),Z1712,Z1712⟩,⟨(R Z2581 u54 54),Z5750,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3738,(R Z6897 u44 44),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4094,Z7063,(R u1 Z38 1)⟩,⟨(R (R Z942 u20 20) u27 27),Z4724,(R Z7742 u28 28),(R (R Z942 u20 20) u27 27)⟩,⟨Z1919,(R (R (R Z5469 u27 27) u91 91) u106 106),Z1919,Z1919⟩,⟨(R (R u57 Z2948 57) u61 61),Z5861,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4316 u27 27) u91 91),Z7195,(R u7 Z312 7)⟩,⟨Z1182,Z5032,Z1182,Z1182⟩,⟨Z2074,Z5595,Z2074,Z2074⟩,⟨Z3375,Z6755,Z3375,Z3375⟩⟩,⟨⟨Z460,(R Z4436 u107 107),Z7367,Z460⟩,⟨Z1557,(R (R Z5315 u27 27) u91 91),Z1557,Z1557⟩,⟨Z2415,Z5682,Z2415,Z2415⟩,⟨Z3595,(R Z6840 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z710 7),(R Z4582 u106 106),(R (R Z7537 u82 82) u116 116),(R u7 Z710 7)⟩,⟨Z1754,Z5395,Z1754,Z1754⟩,⟨(R u119 Z2658 119),(R Z5771 u106 106),(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3778,Z6927,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4196 u27 27) u91 91),(R Z7089 u82 82),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1036,(R Z4942 u106 106),(R (R Z7766 u28 28) u116 116),Z1036⟩,⟨(R u110 Z1955 110),(R (R Z5485 u27 27) u91 91),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u57 Z3029 57),Z6325,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4336 u27 27) u91 91) u107 107),(R Z7244 u44 44),(R u71 Z330 71)⟩,⟨Z1224,Z5051,Z1224,Z1224⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5622 u107 107),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3439,Z6773,Z3439,Z3439⟩⟩,⟨⟨(R u12 Z551 12),(R Z4476 u106 106),Z7417,(R u12 Z551 12)⟩,⟨(R Z1604 u91 91),(R Z5342 u106 106),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5703,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3635,Z6858,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z748 71),Z4622,(R Z7589 u28 28),(R u71 Z748 71)⟩,⟨Z1787,(R (R Z5418 u27 27) u91 91),Z1787,Z1787⟩,⟨Z2719,(R Z5793 u107 107),Z2719,Z2719⟩,⟨Z3828,(R Z6952 u82 82),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4248,(R (R Z7133 u28 28) u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1075,(R (R Z4965 u27 27) u91 91),(R (R Z7792 u44 44) u116 116),Z1075⟩,⟨(R u71 Z2010 71),(R (R Z5502 u27 27) u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z6715,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4362 u27 27) u91 91),Z7273,(R u71 Z362 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5212 u27 27) u91 91) u106 106),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2294 u76 76) u106 106),Z5642,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3488,(R Z6794 u82 82),Z3488,Z3488⟩⟩,⟨⟨Z637,(R Z4515 u106 106),(R Z7464 u44 44),Z637⟩,⟨(R (R Z1658 u94 94) u128 128),Z5362,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2507,Z5725,Z2507,Z2507⟩,⟨Z3677,(R Z6878 u44 44),Z3677,Z3677⟩⟩,⟨⟨Z804,Z4651,(R Z7621 u116 116),Z804⟩,⟨Z1824,(R (R Z5435 u27 27) u91 91),Z1824,Z1824⟩,⟨(R u119 Z2859 119),(R Z5816 u107 107),(R u119 Z2859 119),(R u119 Z2859 119)⟩,⟨Z3873,(R Z6993 u28 28),Z3873,Z3873⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3878,(R Z7007 u116 116),(R u1 Z6 1)⟩,⟨(R Z809 u76 76),Z4658,(R Z7646 u28 28),(R Z809 u76 76)⟩,⟨Z1834,(R (R Z5440 u27 27) u91 91),Z1834,Z1834⟩,⟨(R u119 Z2865 119),Z5821,(R u119 Z2865 119),(R u119 Z2865 119)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4256 u27 27) u91 91),(R Z7143 u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,Z4987,(R Z7801 u116 116),Z1088⟩,⟨(R u119 (R u71 Z2019 71) 119),(R (R Z5508 u27 27) u91 91),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z6720,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4372,Z7280,(R u71 Z367 71)⟩,⟨(R (R (R Z1336 u82 82) u94 94) u122 122),Z5233,(R (R (R Z1336 u82 82) u94 94) u122 122),(R (R (R Z1336 u82 82) u94 94) u122 122)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5650,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3500,(R Z6801 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z647,Z4526,(R Z7470 u44 44),Z647⟩,⟨(R u1 Z1675 1),Z5367,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2535 121),Z5736,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3707,Z6886,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4068,(R Z7049 u44 44),(R u65 Z27 65)⟩,⟨(R Z859 u82 82),Z4702,(R Z7703 u116 116),(R Z859 u82 82)⟩,⟨(R Z1870 u116 116),(R (R Z5457 u27 27) u91 91),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u119 Z2914 119),Z5846,(R u119 Z2914 119),(R u119 Z2914 119)⟩⟩,⟨⟨Z295,Z4291,(R Z7163 u44 44),Z295⟩,⟨(R u7 Z1146 7),Z5010,(R Z7830 u116 116),(R u7 Z1146 7)⟩,⟨Z2056,Z5564,Z2056,Z2056⟩,⟨Z3333,Z6742,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z430 65),Z4416,Z7326,(R u65 Z430 65)⟩,⟨Z1484,(R Z5284 u107 107),Z1484,Z1484⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z5668 u106 106),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3547,Z6823,Z3547,Z3547⟩⟩,⟨⟨(R u110 Z682 110),(R Z4564 u106 106),(R (R Z7508 u44 44) u82 82),(R u110 Z682 110)⟩,⟨Z1726,(R Z5383 u107 107),Z1726,Z1726⟩,⟨(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R Z5758 u106 106) u107 107),(R (R (R Z2610 u82 82) u116 116) u122 122),(R (R (R Z2610 u82 82) u116 116) u122 122)⟩,⟨Z3754,Z6905,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4102,Z7071,(R u1 Z43 1)⟩,⟨(R u84 Z1001 84),Z4921,(R (R Z7750 u28 28) u44 44),(R u84 Z1001 84)⟩,⟨Z1924,(R (R (R Z5474 u27 27) u91 91) u107 107),Z1924,Z1924⟩,⟨(R u121 Z2962 121),Z5868,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4322 u27 27) u91 91),(R Z7203 u82 82),(R u71 Z318 71)⟩,⟨(R Z1207 u20 20),Z5039,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2079,Z5602,Z2079,Z2079⟩,⟨Z3384,(R Z6760 u44 44),Z3384,Z3384⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z4448,(R Z7384 u44 44),(R (R Z489 u76 76) u106 106)⟩,⟨Z1581,(R (R Z5320 u27 27) u91 91),Z1581,Z1581⟩,⟨Z2437,Z5687,Z2437,Z2437⟩,⟨Z3610,(R Z6845 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z720 7),(R Z4594 u107 107),(R (R Z7553 u44 44) u82 82),(R u7 Z720 7)⟩,⟨(R Z1762 u106 106),Z5401,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2669,(R Z5781 u106 106),Z2669,Z2669⟩,⟨Z3794,Z6935,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4216 u106 106),Z7107,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1047,Z4948,(R Z7774 u116 116),Z1047⟩,⟨(R u110 Z1965 110),(R (R Z5490 u27 27) u91 91),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u121 Z3055 121),Z6469,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4343 u27 27) u91 91),(R (R Z7253 u28 28) u44 44),(R u7 Z335 7)⟩,⟨Z1232,Z5197,Z1232,Z1232⟩,⟨Z2204,Z5629,Z2204,Z2204⟩,⟨Z3447,Z6781,Z3447,Z3447⟩⟩,⟨⟨Z609,Z4489,Z7438,Z609⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5348,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u110 Z2481 110),(R Z5710 u106 106),(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3647,Z6864,Z3647,Z3647⟩⟩,⟨⟨(R u12 Z770 12),Z4631,(R Z7594 u28 28),(R u12 Z770 12)⟩,⟨Z1794,(R (R Z5423 u27 27) u91 91),Z1794,Z1794⟩,⟨(R u119 Z2757 119),(R Z5800 u107 107),(R u119 Z2757 119),(R u119 Z2757 119)⟩,⟨Z3837,Z6965,Z3837,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3882,Z7022,(R u1 Z14 1)⟩,⟨(R u1 Z817 1),Z4668,(R Z7658 u116 116),(R u1 Z817 1)⟩,⟨Z1848,(R (R (R Z5445 u27 27) u91 91) u107 107),Z1848,Z1848⟩,⟨(R u119 Z2872 119),Z5827,(R u119 Z2872 119),(R u119 Z2872 119)⟩⟩,⟨⟨Z267,Z4265,(R Z7148 u44 44),Z267⟩,⟨Z1105,Z4991,(R Z7810 u116 116),Z1105⟩,⟨Z2030,Z5521,Z2030,Z2030⟩,⟨(R u119 Z3255 119),Z6726,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨Z386,(R Z4384 u106 106),Z7295,Z386⟩,⟨(R u84 Z1431 84),Z5245,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u110 Z2323 110),Z5655,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3506,Z6807,Z3506,Z3506⟩⟩,⟨⟨Z652,Z4535,Z7476,Z652⟩,⟨(R u65 Z1695 65),Z5371,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),Z5741,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3713,Z6890,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4080,Z7056,(R u65 Z31 65)⟩,⟨(R Z886 u20 20),Z4708,(R Z7719 u44 44),(R Z886 u20 20)⟩,⟨Z1894,(R (R Z5462 u27 27) u91 91),Z1894,Z1894⟩,⟨(R u57 Z2937 57),Z5854,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4304,Z7173,(R u7 Z302 7)⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5017 u106 106),(R (R Z7838 u44 44) u116 116),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2064,Z5584,Z2064,Z2064⟩,⟨Z3351,(R Z6746 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z443 12),Z4425,Z7337,(R u12 Z443 12)⟩,⟨(R Z1494 u94 94),Z5299,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2402,(R Z5673 u107 107),Z2402,Z2402⟩,⟨Z3566,Z6831,Z3566,Z3566⟩⟩,⟨⟨Z689,(R Z4571 u106 106),(R (R Z7520 u82 82) u116 116),Z689⟩,⟨Z1736,(R Z5388 u107 107),Z1736,Z1736⟩,⟨Z2623,(R Z5762 u106 106),Z2623,Z2623⟩,⟨Z3759,Z6917,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4108,Z7075,(R u65 Z63 65)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),(R Z4928 u107 107),(R Z7756 u28 28),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1937,(R (R (R Z5478 u27 27) u91 91) u107 107),Z1937,Z1937⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6005,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4327 u27 27) u91 91),(R Z7217 u28 28),(R u71 Z322 71)⟩,⟨(R u84 Z1213 84),Z5043,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2083,(R Z5609 u106 106),Z2083,Z2083⟩,⟨Z3390,(R Z6765 u82 82),Z3390,Z3390⟩⟩,⟨⟨(R Z519 u27 27),Z4456,(R (R Z7401 u28 28) u82 82),(R Z519 u27 27)⟩,⟨Z1589,(R (R Z5324 u27 27) u91 91),Z1589,Z1589⟩,⟨(R Z2449 u107 107),Z5693,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3615,Z6850,Z3615,Z3615⟩⟩,⟨⟨(R u71 Z733 71),(R Z4607 u107 107),(R (R Z7561 u44 44) u82 82),(R u71 Z733 71)⟩,⟨Z1766,Z5406,Z1766,Z1766⟩,⟨Z2677,(R Z5785 u106 106),Z2677,Z2677⟩,⟨Z3801,Z6939,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4227,(R Z7118 u28 28),(R Z164 u20 20)⟩,⟨Z1056,(R (R Z4952 u27 27) u91 91),(R Z7780 u116 116),Z1056⟩,⟨(R u7 Z1981 7),(R (R Z5494 u27 27) u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6577,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4348 u27 27) u91 91),(R Z7263 u116 116),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),Z5201,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2212 u44 44),Z5634,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3455,Z6785,Z3455,Z3455⟩⟩,⟨⟨Z621,Z4496,(R (R Z7449 u28 28) u44 44),Z621⟩,⟨Z1638,Z5355,Z1638,Z1638⟩,⟨Z2487,(R Z5716 u106 106),Z2487,Z2487⟩,⟨Z3665,Z6869,Z3665,Z3665⟩⟩,⟨⟨Z782,Z4636,(R Z7603 u116 116),Z782⟩,⟨(R Z1815 u107 107),(R (R Z5427 u27 27) u91 91),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u119 Z2852 119),(R Z5807 u107 107),(R u119 Z2852 119),(R u119 Z2852 119)⟩,⟨Z3860,Z6976,Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R Z7031 u44 44),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),Z4679,Z7673,(R u1 Z825 1)⟩,⟨Z1855,(R (R Z5449 u27 27) u91 91),Z1855,Z1855⟩,⟨(R u119 Z2876 119),Z5834,(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z271,(R Z4274 u106 106),Z7153,Z271⟩,⟨(R (R (R Z1127 u82 82) u94 94) u118 118),Z4996,Z7818,(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,⟨Z2038,Z5527,Z2038,Z2038⟩,⟨Z3318,Z6732,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z405 1),Z4392,Z7299,(R u1 Z405 1)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5266,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2332,Z5659,Z2332,Z2332⟩,⟨Z3522,Z6811,Z3522,Z3522⟩⟩,⟨⟨Z663,Z4546,(R (R Z7484 u44 44) u116 116),Z663⟩,⟨(R u65 Z1703 65),(R Z5375 u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,Z5746,Z2560,Z2560⟩,⟨Z3733,Z6894,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z35,(R Z4088 u107 107),Z7060,Z35⟩,⟨(R (R Z938 u20 20) u27 27),Z4718,(R (R Z7728 u44 44) u116 116),(R (R Z938 u20 20) u27 27)⟩,⟨Z1903,(R (R (R Z5466 u27 27) u91 91) u106 106),Z1903,Z1903⟩,⟨(R u57 Z2945 57),Z5858,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z307 7),Z4311,(R Z7188 u82 82),(R u7 Z307 7)⟩,⟨(R u71 Z1172 71),(R Z5022 u107 107),(R (R Z7849 u44 44) u116 116),(R u71 Z1172 71)⟩,⟨Z2070,(R Z5589 u107 107),Z2070,Z2070⟩,⟨Z3359,Z6751,Z3359,Z3359⟩⟩,⟨⟨(R u12 Z454 12),(R Z4431 u106 106),(R Z7356 u28 28),(R u12 Z454 12)⟩,⟨(R (R Z1498 u94 94) u125 125),Z5312,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2407,(R Z5679 u107 107),Z2407,Z2407⟩,⟨Z3591,(R Z6835 u44 44),Z3591,Z3591⟩⟩,⟨⟨(R Z699 u94 94),(R Z4576 u106 106),(R (R Z7528 u28 28) u82 82),(R Z699 u94 94)⟩,⟨Z1744,Z5392,Z1744,Z1744⟩,⟨Z2655,(R Z5767 u106 106),Z2655,Z2655⟩,⟨Z3764,Z6924,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4119,(R Z7080 u116 116),(R u65 Z70 65)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R Z4937 u27 27) u91 91),(R (R Z7761 u28 28) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨Z1951,(R (R Z5482 u27 27) u91 91),Z1951,Z1951⟩,⟨(R u57 Z3019 57),Z6269,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4332 u27 27) u91 91) u106 106),Z7227,(R u71 Z327 71)⟩,⟨(R u84 Z1221 84),Z5048,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2126 121),(R Z5616 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3430,(R Z6769 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4467,(R Z7413 u28 28),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1601 u91 91),Z5338,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R Z2453 u107 107),Z5699,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3620,(R Z6854 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z742 71),(R Z4616 u107 107),(R Z7578 u28 28),(R u71 Z742 71)⟩,⟨Z1776,Z5413,Z1776,Z1776⟩,⟨(R Z2688 u20 20),(R Z5790 u107 107),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3808,Z6943,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4240,(R Z7130 u28 28),(R Z189 u76 76)⟩,⟨Z1072,(R (R Z4958 u27 27) u91 91),(R Z7785 u116 116),Z1072⟩,⟨(R u7 Z1992 7),(R (R Z5498 u27 27) u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z6689 u44 44),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4358 u27 27) u91 91),Z7269,(R u7 Z343 7)⟩,⟨(R Z1282 u91 91),(R (R Z5209 u27 27) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z5639,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3470,(R Z6789 u44 44),Z3470,Z3470⟩⟩,⟨⟨Z631,Z4508,Z7461,Z631⟩,⟨(R (R Z1655 u94 94) u128 128),Z5359,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u110 Z2495 110),(R Z5721 u107 107),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3671,(R Z6874 u44 44),Z3671,Z3671⟩⟩,⟨⟨Z798,Z4644,Z7618,Z798⟩,⟨Z1819,(R (R Z5432 u27 27) u91 91),Z1819,Z1819⟩,⟨(R u119 Z2856 119),(R Z5813 u107 107),(R u119 Z2856 119),(R u119 Z2856 119)⟩,⟨Z3864,Z6986,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4062 u27 27) u91 91),Z7045,(R u65 Z23 65)⟩,⟨(R u65 Z851 65),Z4692,(R Z7691 u28 28),(R u65 Z851 65)⟩,⟨(R Z1865 u116 116),(R (R Z5453 u27 27) u91 91),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),Z5840,(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩⟩,⟨⟨Z290,Z4283,Z7158,Z290⟩,⟨(R u7 Z1135 7),(R Z5002 u106 106),Z7824,(R u7 Z1135 7)⟩,⟨Z2047,Z5540,Z2047,Z2047⟩,⟨Z3325,(R Z6738 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z422 65),Z4404,(R Z7303 u44 44),(R u65 Z422 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5275 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 (R u110 Z2377 110) 126),(R Z5664 u106 106),(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3531,Z6815,Z3531,Z3531⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4555 u106 106) u107 107),(R Z7496 u82 82),(R (R Z676 u30 30) u46 46)⟩,⟨Z1713,(R Z5379 u106 106),Z1713,Z1713⟩,⟨(R Z2582 u54 54),Z5752,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3739,Z6898,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4095,(R Z7064 u44 44),(R u1 Z39 1)⟩,⟨(R Z943 u27 27),Z4727,(R Z7743 u28 28),(R Z943 u27 27)⟩,⟨Z1920,(R (R (R Z5470 u27 27) u91 91) u106 106),Z1920,Z1920⟩,⟨(R u121 Z2955 121),Z5862,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4318 u27 27) u91 91),Z7196,(R u7 Z314 7)⟩,⟨Z1197,Z5034,Z1197,Z1197⟩,⟨Z2075,Z5597,Z2075,Z2075⟩,⟨Z3376,Z6756,Z3376,Z3376⟩⟩,⟨⟨Z472,Z4439,Z7371,Z472⟩,⟨(R Z1574 u27 27),(R (R Z5316 u27 27) u91 91),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2425,Z5683,Z2425,Z2425⟩,⟨Z3596,(R Z6841 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z713 7),(R Z4583 u106 106),(R Z7546 u82 82),(R u7 Z713 7)⟩,⟨Z1757,Z5396,Z1757,Z1757⟩,⟨Z2659,(R Z5772 u106 106),Z2659,Z2659⟩,⟨Z3780,(R Z6928 u44 44),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4200,(R Z7090 u82 82),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1038,(R Z4943 u107 107),Z7769,Z1038⟩,⟨Z1957,(R (R Z5486 u27 27) u91 91),Z1957,Z1957⟩,⟨(R u57 Z3030 57),(R Z6333 u44 44),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4338 u27 27) u91 91),(R Z7248 u28 28),(R u71 Z331 71)⟩,⟨(R u84 Z1225 84),Z5052,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5623 u107 107),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3441,Z6774,Z3441,Z3441⟩⟩,⟨⟨(R u12 Z557 12),(R Z4478 u107 107),(R Z7419 u44 44),(R u12 Z557 12)⟩,⟨(R Z1605 u91 91),(R Z5343 u107 107),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5704,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3641,(R Z6859 u44 44),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z749 71),Z4623,(R Z7590 u28 28),(R u71 Z749 71)⟩,⟨Z1788,(R (R Z5419 u27 27) u91 91),Z1788,Z1788⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z5794 u107 107),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨Z3829,(R Z6953 u82 82),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4251,(R Z7134 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1076,Z4977,(R Z7794 u116 116),Z1076⟩,⟨(R u71 Z2012 71),(R (R Z5503 u27 27) u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6716,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4364 u27 27) u91 91),(R Z7274 u44 44),(R u71 Z363 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5213 u27 27) u91 91) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2295,Z5643,Z2295,Z2295⟩,⟨Z3489,(R Z6795 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z638,(R Z4516 u106 106),Z7465,Z638⟩,⟨Z1659,(R Z5363 u106 106),Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z5728,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,(R (R Z6879 u44 44) u116 116),Z3689,Z3689⟩⟩,⟨⟨(R Z805 u76 76),Z4652,(R (R Z7628 u44 44) u116 116),(R Z805 u76 76)⟩,⟨Z1825,(R (R Z5436 u27 27) u91 91),Z1825,Z1825⟩,⟨(R u119 Z2860 119),Z5817,(R u119 Z2860 119),(R u119 Z2860 119)⟩,⟨Z3874,(R Z6995 u28 28),Z3874,Z3874⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34585 ok34585)
