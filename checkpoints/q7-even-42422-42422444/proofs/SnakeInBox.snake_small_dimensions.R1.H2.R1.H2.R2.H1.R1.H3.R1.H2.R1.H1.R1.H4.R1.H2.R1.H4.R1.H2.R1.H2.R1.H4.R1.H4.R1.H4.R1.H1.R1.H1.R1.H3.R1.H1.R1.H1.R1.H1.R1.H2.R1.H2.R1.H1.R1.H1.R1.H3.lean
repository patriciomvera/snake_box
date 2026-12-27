import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s40214 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035913685531148316) (lf 1071957877524906022) (lf 90117)) (node (lf 53330676293657) (lf 9150395803058917769260) (lf 53330676293657) (lf 53330676293657)) (node (lf 12684992669) (lf 9150593986731289870426) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 1130522267282505802) (lf 15369789635) (lf 15369789635))) (node (node (lf 1663115) (lf 1026930675532202056) (lf 909834883848290372) (lf 1663115)) (node (lf 1433767) (lf 9150539922645040398388) (lf 1433767) (lf 1433767)) (node (lf 117111747322053) (lf 137997836943368) (lf 117111747322053) (lf 117111747322053)) (node (lf 13503521126143398363182) (lf 7010429357724455305228) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10403111059) (lf 98961818288152) (lf 10403111059) (lf 10403111059)) (node (lf 3288719403) (lf 112163071557696) (lf 3288719403) (lf 3288719403)) (node (lf 130305886822541) (lf 1103500666028621846) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056379) (lf 828753600833699860) (lf 2056379) (lf 2056379))) (node (node (lf 120407194820755) (lf 7822194192156302082076) (lf 120407194820755) (lf 120407194820755)) (node (lf 103916265447589) (lf 9150566957436944203852) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972287513) (lf 1103492970520854566) (lf 48933972287513) (lf 48933972287513)) (node (lf 3211569) (lf 7453277323980437848090) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335435) (lf 1080958477897957420) (lf 101166479114282) (lf 1335435)) (node (lf 8265006124671624773776) (lf 954857684774584364) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 864796144299262110) (lf 1117015860944126048) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1099004218327990436) (lf 5460866824533992112136) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 7526974222789667537028) (lf 14228217940) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96768164659336) (lf 8486529193584326639668) (lf 96768164659336) (lf 96768164659336)) (node (lf 15436677314) (lf 1130514566540247052) (lf 15436677314) (lf 15436677314)) (node (lf 16175177905) (lf 7453205258689818394636) (lf 16175177905) (lf 16175177905))) (node (node (lf 83418980732527781374738436) (lf 109956934729752) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452267) (lf 1116998268758081600) (lf 16040452267) (lf 16040452267)) (node (lf 123158994157712) (lf 1130511268944838682) (lf 123158994157712) (lf 123158994157712)) (node (lf 3178761) (lf 7969903248337021779988) (lf 3178761) (lf 3178761))) (node (node (lf 17594132365324) (lf 7527109337371195686940) (lf 17594132365324) (lf 17594132365324)) (node (lf 12819259559) (lf 1008922871206690900) (lf 12819259559) (lf 12819259559)) (node (lf 136354476007624) (lf 134701583761450) (lf 136354476007624) (lf 136354476007624)) (node (lf 3260747) (lf 7453250305681208459296) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630814725) (lf 1116991672963498036) (lf 101166881767472) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 9150611975841031946284) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 869299194305118384) (lf 15435907174) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500755045) (lf 7453178234893030866952) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1302667) (lf 123154631311456) (lf 1302667) (lf 1302667)) (node (lf 6862972516324592599178) (lf 9150449853951027707962) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490495625) (lf 1103478675661520916) (lf 13490495625) (lf 13490495625)) (node (lf 2023635) (lf 972878683977744396) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 1080980466318344216) (lf 1237015) (lf 1237015)) (node (lf 12953460911) (lf 1035937872303800392) (lf 12953460911) (lf 12953460911)) (node (lf 48384216547396) (lf 1130507970812559392) (lf 48384216547396) (lf 48384216547396)) (node (lf 3227925) (lf 7969741119849947774998) (lf 3227925) (lf 3227925))) (node (node (lf 1302559) (lf 9150503880653881835548) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 8855464092651374805076) (lf 16711688377) (lf 16711688377)) (node (lf 1126020317460381850) (lf 138000521297968) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3187075) (lf 999887085186564128) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271621) (lf 918839886428602432) (lf 107764488405060) (lf 13745036271621)) (node (lf 15369347237) (lf 7822320306140008218676) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 1103472077786349576) (lf 1613893) (lf 1613893)) (node (lf 60480320979018) (lf 7453367386077380771848) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 11879456905) (lf 810733698323546136) (lf 11879456905) (lf 11879456905)) (node (lf 103915460059301) (lf 119859250413626) (lf 103915460059301) (lf 103915460059301)) (node (lf 112163810721930) (lf 1103469879702585366) (lf 112163810721930) (lf 112163810721930)) (node (lf 7986798679) (lf 7969669061156398088212) (lf 7986798679) (lf 7986798679))) (node (node (lf 48930482233353) (lf 1080989262411497496) (lf 48930482233353) (lf 48930482233353)) (node (lf 3959840803) (lf 1035937872572366920) (lf 3959840803) (lf 3959840803)) (node (lf 4353854988144777773078) (lf 138001058660388) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3277089) (lf 8191264178321450680342) (lf 3277089) (lf 3277089))) (node (node (lf 12819095707) (lf 9150593952646429409308) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276699) (lf 1026943867054456918) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690018337) (lf 1130514569895690302) (lf 53332690018337) (lf 53332690018337)) (node (lf 126453166161944) (lf 7453367401470543560740) (lf 126453166161944) (lf 126453166161944))))) (node (node (node (node (lf 548871) (lf 10470121500) (lf 7969903258232626429990) (lf 548871)) (node (lf 87046201075363972919820304) (lf 8486340038001930223660) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 35738356244511) (lf 1035947768177016922) (lf 35738356244511) (lf 35738356244511)) (node (lf 1035953273856082082) (lf 1103512764146368586) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 80999653353768227677749252) (lf 1035940073810214988) (lf 8781623067663315697738) (lf 80999653353768227677749252)) (node (lf 11879637157) (lf 1026919677798563892) (lf 11879637157) (lf 11879637157)) (node (lf 125907571875973) (lf 1130484879725854732) (lf 125907571875973) (lf 125907571875973)) (node (lf 131957436235950) (lf 8191020978444014092300) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 14161240211) (lf 98963160465432) (lf 14161240211) (lf 14161240211)) (node (lf 3154468903) (lf 116561118134336) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 137998776467478) (lf 7449862223) (lf 7449862223)) (node (lf 2007229) (lf 7969759133148945661972) (lf 2007229) (lf 2007229))) (node (node (lf 8043492070650799079562) (lf 9150359765465805717532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9002857885867424759972) (lf 8486529206778466173004) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769369) (lf 134701315325990) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162431) (lf 101165405372442) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1597603) (lf 11543863340) (lf 7969876238833885413418) (lf 1597603)) (node (lf 2617548835) (lf 116559775957036) (lf 2617548835) (lf 2617548835)) (node (lf 4362584096) (lf 136354475212896) (lf 4362584096) (lf 4362584096)) (node (lf 61029942616103) (lf 6272559592575707807752) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 139275) (lf 704519) (lf 139275) (lf 139275)) (node (lf 1400875) (lf 125356405981236) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 137998105378828) (lf 1646665) (lf 1646665)) (node (lf 974899) (lf 738667311682322444) (lf 974899) (lf 974899))) (node (node (lf 117108525670547) (lf 109958276907032) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 136352327729216) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1130525562596212762) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 972858890352525332) (lf 3293449) (lf 3293449))) (node (node (lf 86322065875085) (lf 102265050841116) (lf 86322065875085) (lf 86322065875085)) (node (lf 16577454231) (lf 1080980466318360660) (lf 16577454231) (lf 16577454231)) (node (lf 52232909840411) (lf 138001058758704) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342681) (lf 972878685319921696) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13221568645) (lf 918836587893719098) (lf 7969876242132420296752) (lf 13221568645)) (node (lf 55528894275589) (lf 126455380754476) (lf 55528894275589) (lf 55528894275589)) (node (lf 869298094524989600) (lf 1117024657037197418) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 66527500755017) (lf 7969714090555602108424) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187857) (lf 15301959780) (lf 1187857) (lf 1187857)) (node (lf 837765199679471754) (lf 109963645616186) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033081294923) (lf 1103486372243030036) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056371) (lf 7453367388276404027404) (lf 2056371) (lf 2056371))) (node (node (lf 10256777031044682629126) (lf 125351037157400) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11879686289) (lf 13422477384) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530437) (lf 1130514567882424352) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277079) (lf 8781415873493153955862) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 8855392004271011168284) (lf 6375612447) (lf 6375612447)) (node (lf 16711622837) (lf 9150621005030519259220) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001999) (lf 134703731900490) (lf 53332690001999) (lf 53332690001999)) (node (lf 85771235328024) (lf 828755800930730020) (lf 85771235328024) (lf 85771235328024)))) (node (node (node (lf 9740205143286557491204) (lf 1035933476740448320) (lf 999917876880851032) (lf 9740205143286557491204)) (node (lf 99517413499013) (lf 918833285802065972) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530505183301) (lf 1103478674856214536) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177957) (lf 8781559980984648679432) (lf 16175177957) (lf 16175177957))) (node (node (lf 1450129) (lf 85767678558232) (lf 1450129) (lf 1450129)) (node (lf 97318390243469) (lf 9150611983537613340730) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1103473178237517846) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023655) (lf 7453178241490100633620) (lf 2023655) (lf 2023655))) (node (node (lf 50031738740763) (lf 1117019159478976536) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170899) (lf 1117002666804592712) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882133) (lf 1130514568150859812) (lf 66526426882133) (lf 66526426882133)) (node (lf 3162407) (lf 972859989864153110) (lf 3162407) (lf 3162407))) (node (node (lf 14966841503) (lf 125354795368476) (lf 14966841503) (lf 14966841503)) (node (lf 9224227824150619963546) (lf 15033172054) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6510280736) (lf 1130525565012131902) (lf 6510280736) (lf 6510280736)) (node (lf 1138712) (lf 1071946878650482724) (lf 1138712) (lf 1138712))))) (node (node (node (node (lf 548883) (lf 864785695783780396) (lf 972868785957175334) (lf 548883)) (node (lf 123708011454623) (lf 8412580083304722071596) (lf 123708011454623) (lf 123708011454623)) (node (lf 1432179320012783646) (lf 1117012562409242714) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 57181383442500) (lf 134704670769240) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 95118293082253) (lf 13691347020) (lf 1071978764487688286) (lf 95118293082253)) (node (lf 11879637129) (lf 1116991671688151092) (lf 11879637129) (lf 11879637129)) (node (lf 125908377182341) (lf 1130491476795719692) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040902830) (lf 7969669056758351577100) (lf 16040902830) (lf 16040902830))) (node (node (lf 29139004465171) (lf 102261695397912) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 9150566950839874437184) (lf 7449468967) (lf 7449468967)) (node (lf 16175079629) (lf 1130493676758532122) (lf 16175079629) (lf 16175079629)) (node (lf 3187075) (lf 855785094202769428) (lf 3187075) (lf 3187075))) (node (node (lf 1286173) (lf 7527082315773431414812) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424645268) (lf 125358016593996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622493385) (lf 138001058709546) (lf 123709622493385) (lf 123709622493385)) (node (lf 3309887) (lf 8191264180520473935898) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409359877) (lf 918833289358835764) (lf 8191327239711350259754) (lf 1409359877)) (node (lf 6644097059) (lf 11543429164) (lf 6644097059) (lf 6644097059)) (node (lf 106115691421857) (lf 126459138850916) (lf 106115691421857) (lf 106115691421857)) (node (lf 495453140528414758) (lf 7453151213295266594824) (lf 495453140528414758) (lf 495453140528414758))) (node (node (lf 253963) (lf 1035947770391609434) (lf 253963) (lf 253963)) (node (lf 58827831861283) (lf 1116991671688314932) (lf 58827831861283) (lf 58827831861283)) (node (lf 57730333745161) (lf 1130488178797658132) (lf 57730333745161) (lf 57730333745161)) (node (lf 64877763379250) (lf 7453250294686092181516) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 117110136348821) (lf 1117004865827602456) (lf 117110136348821) (lf 117110136348821)) (node (lf 62125695672337) (lf 8043735289215570313288) (lf 62125695672337) (lf 62125695672337)) (node (lf 14698586323) (lf 1130493677161185312) (lf 14698586323) (lf 14698586323)) (node (lf 3260685) (lf 828750302432985110) (lf 3260685) (lf 3260685))) (node (node (lf 103914654638229) (lf 9150449837458353291292) (lf 103914654638229) (lf 103914654638229)) (node (lf 1107989974287270038) (lf 8486484175180238897236) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 50033282596890) (lf 1130511270421233712) (lf 50033282596890) (lf 50033282596890)) (node (lf 3309929) (lf 7453367399271520305184) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11074183301) (lf 1008908580441292858) (lf 972874283515314224) (lf 11074183301)) (node (lf 11611185315) (lf 131952938975276) (lf 11611185315) (lf 11611185315)) (node (lf 13624713411) (lf 1130480481410842632) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642313) (lf 7453250292487068925960) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2214731785) (lf 131950724382826) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 8043735281518988918842) (lf 24741897609229) (lf 24741897609229)) (node (lf 58829979639883) (lf 1130514567077117972) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224480056518695862450) (lf 8191327223218675843084) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13745439023113) (lf 704536) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953460881) (lf 9150566955237920948296) (lf 12953460881) (lf 12953460881)) (node (lf 1098997070630109380) (lf 1130525562998865952) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195163) (lf 909828289865531414) (lf 3195163) (lf 3195163))) (node (node (lf 4228112407) (lf 1026906483659030556) (lf 4228112407) (lf 4228112407)) (node (lf 34638576050203) (lf 9150666041026793046100) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913148743045081579550) (lf 138003608961118) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 105562444922904) (lf 7453277329477995986980) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 109960827576452) (lf 12885426183) (lf 1071978769453793374) (lf 109960827576452)) (node (lf 8412526040113556504708) (lf 112162266251316) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 1130507969201946632) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676909) (lf 5534689831825006821388) (lf 15906676909) (lf 15906676909))) (node (node (lf 3422724115) (lf 10469212184) (lf 3422724115) (lf 3422724115)) (node (lf 130303739076749) (lf 12483117114) (lf 130303739076749) (lf 130303739076749)) (node (lf 5167939596) (lf 1103478675795738646) (lf 5167939596) (lf 5167939596)) (node (lf 8121139288) (lf 828750302298767380) (lf 8121139288) (lf 8121139288))) (node (node (lf 85232590957989897477251082) (lf 868376) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12550824099) (lf 136352864600136) (lf 12550824099) (lf 12550824099)) (node (lf 53332287348761) (lf 137999715991588) (lf 53332287348761) (lf 53332287348761)) (node (lf 3309863) (lf 7453205266386399789082) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293663) (lf 126454307012636) (lf 53330676293663) (lf 53330676293663)) (node (lf 12685107381) (lf 15301640278) (lf 12685107381) (lf 12685107381)) (node (lf 15101272225) (lf 1103492972534120516) (lf 15101272225) (lf 15101272225)) (node (lf 864776899690758172) (lf 7453277330577507614758) (lf 864776899690758172) (lf 864776899690758172))))) (node (node (node (node (lf 1204357) (lf 1008900883859898412) (lf 7969786166841337839658) (lf 1204357)) (node (lf 123708011454609) (lf 109962706092076) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575599) (lf 136354072559706) (lf 12953575599) (lf 12953575599)) (node (lf 125909316706469) (lf 138003608305758) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112710479093893) (lf 1080980468130512980) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416491657) (lf 8412724202890844700724) (lf 12416491657) (lf 12416491657)) (node (lf 8412670170696942895236) (lf 1103478675124649996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584202800) (lf 7453178237092054122508) (lf 7584202800) (lf 7584202800))) (node (node (lf 29138736029701) (lf 105560230330392) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819243183) (lf 9150611986836148224064) (lf 12819243183) (lf 12819243183)) (node (lf 15101141137) (lf 1130500273828397082) (lf 15101141137) (lf 15101141137)) (node (lf 3252619) (lf 101165002719252) (lf 3252619) (lf 3252619))) (node (node (lf 18143888187405) (lf 810733701947621404) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819308695) (lf 13691076684) (lf 12819308695) (lf 12819308695)) (node (lf 1117015867454554312) (lf 1103492970789290026) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3342661) (lf 999883786651680794) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2483134469) (lf 1026919680415924276) (lf 882806693846089776) (lf 2483134469)) (node (lf 15235063971) (lf 119858310889516) (lf 15235063971) (lf 15235063971)) (node (lf 106115557171377) (lf 131956697071716) (lf 106115557171377) (lf 106115557171377)) (node (lf 16577847527) (lf 828744803935240200) (lf 16577847527) (lf 16577847527))) (node (node (lf 81605370723245044590002182) (lf 1117012563684425818) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884532267569981440010) (lf 136351522422836) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1777865) (lf 1130493676355878932) (lf 1777865) (lf 1777865)) (node (lf 2007251) (lf 7453277316283856453644) (lf 2007251) (lf 2007251))) (node (node (lf 954862087519248530) (lf 1008922871206674456) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 91882494649641645491191824) (lf 9150539933640156676168) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569875) (lf 1130500274231050272) (lf 14698569875) (lf 14698569875)) (node (lf 3244303) (lf 7453223278585886048278) (lf 3244303) (lf 3244303))) (node (node (lf 846764701413228692) (lf 109961632350236) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953526453) (lf 8412724220483030745172) (lf 12953526453) (lf 12953526453)) (node (lf 120410684874907) (lf 1130522265537675312) (lf 120410684874907) (lf 120410684874907)) (node (lf 3309935) (lf 8781559994178788212768) (lf 3309935) (lf 3309935)))) (node (node (node (lf 73735) (lf 1080966174479351866) (lf 104465953521726) (lf 73735)) (node (lf 125905692565667) (lf 9150422829054728552500) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728707) (lf 1130485978969063432) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044872) (lf 972878683709308936) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 10805715085) (lf 16107266160) (lf 10805715085) (lf 10805715085)) (node (lf 24741830492172) (lf 1008908577555529786) (lf 24741830492172) (lf 24741830492172)) (node (lf 99740291233317385855918090) (lf 137998642249748) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007221) (lf 1071933684510949388) (lf 2007221) (lf 2007221))) (node (node (lf 48929945346057) (lf 1035951066443415576) (lf 48929945346057) (lf 48929945346057)) (node (lf 8855301943827497320592) (lf 8486529204579442917448) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1098997070629994644) (lf 1130494776941264932) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3326235) (lf 1071957876451164182) (lf 3326235) (lf 3326235))) (node (node (lf 10805829783) (lf 9150566931048665137180) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559979) (lf 119853881704534) (lf 105016045559979) (lf 105016045559979)) (node (lf 123160269373598) (lf 138004682702958) (lf 123160269373598) (lf 123160269373598)) (node (lf 9328836632) (lf 972878685588357156) (lf 9328836632) (lf 9328836632)))) (node (node (node (lf 614411) (lf 954873081494143048) (lf 8191264200311683235902) (lf 614411)) (node (lf 1324114368157466630) (lf 8412670159695316156468) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 125907571876035) (lf 1103500665089097736) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856929895) (lf 6124985642184786214924) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10134659219) (lf 1116987273641295896) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486540) (lf 109964048269376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 112713566560397) (lf 1130507970141470742) (lf 112713566560397) (lf 112713566560397)) (node (lf 1121531563521802424) (lf 8191075026037589147668) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 120407194837147) (lf 6641602571436743295004) (lf 120407194837147) (lf 120407194837147)) (node (lf 3557179428) (lf 116561923440716) (lf 3557179428) (lf 3557179428)) (node (lf 53332287332425) (lf 134702523793446) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244331) (lf 7453232287984164061210) (lf 3244331) (lf 3244331))) (node (node (lf 35736342732817) (lf 136349911810076) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953559213) (lf 868438) (lf 12953559213) (lf 12953559213)) (node (lf 7181475939) (lf 1130525565414785092) (lf 7181475939) (lf 7181475939)) (node (lf 85771235803164) (lf 909828290939273254) (lf 85771235803164) (lf 85771235803164)))))) (node (node (node (node (node (lf 155653) (lf 85771235967004) (lf 7453340380972290916390) (lf 155653)) (node (lf 53330676293649) (lf 98967589650476) (lf 53330676293649) (lf 53330676293649)) (node (lf 7084401006900703232156) (lf 123159932829786) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15369789603) (lf 1130525565817438282) (lf 15369789603) (lf 15369789603))) (node (node (lf 1155085) (lf 1035937874786959432) (lf 8781623064364780814404) (lf 1155085)) (node (lf 15503581351) (lf 116560312827956) (lf 15503581351) (lf 15503581351)) (node (lf 125907840344261) (lf 1103512759717183496) (lf 125907840344261) (lf 125907840344261)) (node (lf 13503516619794991923246) (lf 7231790286609372577804) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013723795) (lf 1008905279020367896) (lf 12013723795) (lf 12013723795)) (node (lf 3288719399) (lf 8043735284817523802176) (lf 3288719399) (lf 3288719399)) (node (lf 1062962225558880396) (lf 1130522263792844822) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056429) (lf 7453232284685629177876) (lf 2056429) (lf 2056429))) (node (node (lf 120409073901723) (lf 8264916049926136627228) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916265447573) (lf 119860458373196) (lf 103916265447573) (lf 103916265447573)) (node (lf 66526426865689) (lf 1130514568285077542) (lf 66526426865689) (lf 66526426865689)) (node (lf 3244337) (lf 909828290133966874) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597579) (lf 1116987273641295879) (lf 1071957877793341482) (lf 1597579)) (node (lf 1008911880453079184) (lf 8043735273822407524396) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1581121) (lf 15033253984) (lf 1581121) (lf 1581121)) (node (lf 9003074083391570215076) (lf 7453115184498247565320) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7527046280383705464964) (lf 123154631229526) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 101166211170440) (lf 1026919678201331764) (lf 101166211170440) (lf 101166211170440)) (node (lf 15436677314) (lf 1103500665357533196) (lf 15436677314) (lf 15436677314)) (node (lf 132507124990128) (lf 7969714092754625363980) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 83418980840616371454885892) (lf 1008916274136809496) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12819226791) (lf 12885770304) (lf 12819226791) (lf 12819226791)) (node (lf 131955087179920) (lf 1103492969715548186) (lf 131955087179920) (lf 131955087179920)) (node (lf 3211529) (lf 8191264177221939052564) (lf 3211529) (lf 3211529))) (node (node (lf 88521223397525) (lf 8043618171436002656284) (lf 88521223397525) (lf 88521223397525)) (node (lf 12819259543) (lf 1026937269984608340) (lf 12819259543) (lf 12819259543)) (node (lf 1117015867454554312) (lf 138000118644778) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293515) (lf 8781415878990712094752) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9463472261) (lf 12080734260) (lf 1071957878195994672) (lf 9463472261)) (node (lf 1351717) (lf 125355869110316) (lf 1351717) (lf 1351717)) (node (lf 869299194305118368) (lf 9150666050922397696102) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 57731273498697) (lf 828750301493461000) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1433739) (lf 1080987065200279648) (lf 1433739) (lf 1433739)) (node (lf 783720904639398026) (lf 105565599039546) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 119310502109321) (lf 1130500273425743892) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023603) (lf 101164465848332) (lf 2023603) (lf 2023603))) (node (node (lf 10256524826167014998022) (lf 1117009263874179096) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 16174686383) (lf 109958277021768) (lf 16174686383) (lf 16174686383)) (node (lf 48384216547348) (lf 1103489671583268896) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326229) (lf 8781397859094644441110) (lf 3326229) (lf 3326229))) (node (node (lf 2214846491) (lf 112160655638556) (lf 2214846491) (lf 2214846491)) (node (lf 2039993) (lf 9150611997831264501844) (lf 2039993) (lf 2039993)) (node (lf 1826911) (lf 1130534360165761072) (lf 1826911) (lf 1826911)) (node (lf 3219847) (lf 8781650066171335786528) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9739988966106397196292) (lf 954868683447631936) (lf 972888582535184458) (lf 9739988966106397196292)) (node (lf 12148056197) (lf 900818887292551220) (lf 12148056197) (lf 12148056197)) (node (lf 46734412128323) (lf 1130493675550572552) (lf 46734412128323) (lf 46734412128323)) (node (lf 60480320978986) (lf 7969903241739952013320) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1187977) (lf 900805692213133336) (lf 1187977) (lf 1187977)) (node (lf 95119232770189) (lf 8412724206189379584058) (lf 95119232770189) (lf 95119232770189)) (node (lf 119860459298954) (lf 1130491477466808342) (lf 119860459298954) (lf 119860459298954)) (node (lf 1684412239321022550) (lf 5903651739295679725588) (lf 1684412239321022550) (lf 1684412239321022550))) (node (node (lf 1269787) (lf 1117018059967332376) (lf 1269787) (lf 1269787)) (node (lf 1482931) (lf 8855473093253559795784) (lf 1482931) (lf 1482931)) (node (lf 1777753) (lf 1130507971080994852) (lf 1777753) (lf 1777753)) (node (lf 3178789) (lf 909809595080851478) (lf 3178789) (lf 3178789))) (node (node (lf 14966579355) (lf 123155772080156) (lf 14966579355) (lf 14966579355)) (node (lf 105015911211163) (lf 1035951066443415638) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510329944) (lf 1103500668712976446) (lf 6510329944) (lf 6510329944)) (node (lf 9329000472) (lf 7969903257133114802212) (lf 9329000472) (lf 9329000472))))) (node (node (node (node (lf 155659) (lf 810742500255236140) (lf 8191264187117543702566) (lf 155659)) (node (lf 87046201075363972919787536) (lf 837764095804915756) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11732417495893935505438) (lf 8855473103149164445786) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1876069) (lf 1130534361910591562) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 112159515033676) (lf 999917871512141912) (lf 81000833945388945089052676)) (node (lf 12416508069) (lf 1035926877187522612) (lf 12416508069) (lf 12416508069)) (node (lf 125908377247941) (lf 1103464381473275916) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957436235950) (lf 666609717644263436) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 7748434236364146507923) (lf 1080962874132037656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243499) (lf 1116998268757917760) (lf 4228243499) (lf 4228243499)) (node (lf 15101173961) (lf 1103512760656707606) (lf 15101173961) (lf 15101173961)) (node (lf 1941693) (lf 828759098391920660) (lf 1941693) (lf 1941693))) (node (node (lf 8043618172539944263818) (lf 94568469331996) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9002857885867424759956) (lf 1026932872340865100) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426767385) (lf 137999850209318) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211583) (lf 1071957876719599642) (lf 3211583) (lf 3211583)))) (node (node (node (lf 873787397950750852) (lf 837768496066019380) (lf 7969903260431649685546) (lf 873787397950750852)) (node (lf 2885984291) (lf 1035922479141011500) (lf 2885984291) (lf 2885984291)) (node (lf 4362469408) (lf 1035953265735155812) (lf 4362469408) (lf 4362469408)) (node (lf 65427989127207) (lf 6493920521460625080328) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 253969) (lf 1138774) (lf 253969) (lf 253969)) (node (lf 58827026571307) (lf 8855473082258443518004) (lf 58827026571307) (lf 58827026571307)) (node (lf 57730333745221) (lf 1130534357749841932) (lf 57730333745221) (lf 57730333745221)) (node (lf 811091) (lf 828753600296828940) (lf 811091) (lf 811091))) (node (node (lf 117110136283283) (lf 1080973869248479256) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416622125) (lf 9150503904843137646664) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839167571) (lf 134700510019610) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 8781623037976501747732) (lf 3178765) (lf 3178765))) (node (node (lf 103914386186389) (lf 7379562406379015110684) (lf 103914386186389) (lf 103914386186389)) (node (lf 16577257623) (lf 1117009263874195540) (lf 16577257623) (lf 16577257623)) (node (lf 50033349713947) (lf 1103486374122078256) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277151) (lf 999900283084193824) (lf 3277151) (lf 3277151)))) (node (node (node (lf 10000375941) (lf 954865384912748602) (lf 7969903263730184568880) (lf 10000375941)) (node (lf 10773132750418740527108) (lf 1116987273641803820) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1597507) (lf 16107044970) (lf 1597507) (lf 1597507)) (node (lf 66528037642341) (lf 7453223270889304653832) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140957193) (lf 126453166194790) (lf 1140957193) (lf 1140957193)) (node (lf 1417261) (lf 918836585679126586) (lf 1417261) (lf 1417261)) (node (lf 58829174317131) (lf 1130507970007253012) (lf 58829174317131) (lf 58829174317131)) (node (lf 1859795) (lf 7969876222341210996748) (lf 1859795) (lf 1859795))) (node (node (lf 10671546515) (lf 126450683002904) (lf 10671546515) (lf 10671546515)) (node (lf 16174686381) (lf 8265123239698251857992) (lf 16174686381) (lf 16174686381)) (node (lf 119311307530389) (lf 1103500666699710496) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293463) (lf 7453277321781414592534) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 9150539909450900865052) (lf 2080595991) (lf 2080595991)) (node (lf 16711688377) (lf 126458065109076) (lf 16711688377) (lf 16711688377)) (node (lf 52232909938767) (lf 138002266783818) (lf 52232909938767) (lf 52232909938767)) (node (lf 94567328481304) (lf 7453250307880231714852) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 9740205143287027277830) (lf 105562445267008) (lf 118759604682840) (lf 9740205143287027277830)) (node (lf 125906229502117) (lf 8412634130898297126964) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042054213) (lf 1130500272620437512) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175177933) (lf 8191327221019652587528) (lf 16175177933) (lf 16175177933))) (node (node (lf 1204243) (lf 1026906483658555416) (lf 1204243) (lf 1204243)) (node (lf 103915728511117) (lf 125356808634426) (lf 103915728511117) (lf 103915728511117)) (node (lf 5167988804) (lf 1130494776001740822) (lf 5167988804) (lf 5167988804)) (node (lf 2039929) (lf 7969687075554907602964) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707987) (lf 15435874328) (lf 50031738707987) (lf 50031738707987)) (node (lf 1532083) (lf 13422641224) (lf 1532083) (lf 1532083)) (node (lf 48934106603545) (lf 1103500666968145956) (lf 48934106603545) (lf 48934106603545)) (node (lf 3211559) (lf 8781623039076013375510) (lf 3211559) (lf 3211559))) (node (node (lf 8191210140627843104918) (lf 1035913683316555804) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224218816401005428890) (lf 125351439925334) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101321433) (lf 134702925938750) (lf 15101321433) (lf 15101321433)) (node (lf 774704907143184412) (lf 828755801064947750) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 548899) (lf 900814492802809900) (lf 8781623047872106397734) (lf 548899)) (node (lf 106113677893777) (lf 9150449846254446313516) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575611) (lf 14630600794) (lf 12953575611) (lf 12953575611)) (node (lf 57181383442468) (lf 1103512765085892696) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 112710479126669) (lf 116557561380948) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416508041) (lf 12080300084) (lf 12416508041) (lf 12416508041)) (node (lf 8412670172896167502018) (lf 1130493675819008012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1974385) (lf 5903651734897633214476) (lf 1974385) (lf 1974385))) (node (node (lf 46732801122323) (lf 1116994970222805016) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 119859653066816) (lf 7449600047) (lf 7449600047)) (node (lf 15101173905) (lf 1130494776270176282) (lf 15101173905) (lf 15101173905)) (node (lf 3195139) (lf 909828289731313684) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 810733700605444124) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416606375) (lf 8855473095452583051340) (lf 12416606375) (lf 12416606375)) (node (lf 136904298930389) (lf 1130507971483648042) (lf 136904298930389) (lf 136904298930389)) (node (lf 3350935) (lf 909811794104107034) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 954862086377865268) (lf 972870984980430890) (lf 2483101701)) (node (lf 11208532131) (lf 8412697176895033917484) (lf 11208532131) (lf 11208532131)) (node (lf 106115691389105) (lf 1117018059967381604) (lf 106115691389105) (lf 106115691389105)) (node (lf 531485236149411878) (lf 7969660047360073564168) (lf 531485236149411878) (lf 531485236149411878))) (node (node (lf 385055) (lf 119853881704455) (lf 385055) (lf 385055)) (node (lf 90067113590792198824411146) (lf 12080463924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1646789) (lf 1103469879568367636) (lf 1646789) (lf 1646789)) (node (lf 2023669) (lf 7969759128750899150860) (lf 2023669) (lf 2023669))) (node (node (lf 117110136283269) (lf 13690830872) (lf 117110136283269) (lf 117110136283269)) (node (lf 62126769446929) (lf 8265096218100487585864) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916739) (lf 1130494776672829472) (lf 14295916739) (lf 14295916739)) (node (lf 3293453) (lf 7231844335302459260950) (lf 3293453) (lf 3293453))) (node (node (lf 103914654638221) (lf 105563585773596) (lf 103914654638221) (lf 103914654638221)) (node (lf 1107986675349635222) (lf 8855419056655101018196) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 122610245066955) (lf 1103492971191943216) (lf 122610245066955) (lf 122610245066955)) (node (lf 3342697) (lf 7969903254934091546656) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13221666949) (lf 1026922978950807610) (lf 8781623053369664536624) (lf 13221666949)) (node (lf 12148056227) (lf 136350985551916) (lf 12148056227) (lf 12148056227)) (node (lf 14161584323) (lf 1103463281693196296) (lf 14161584323) (lf 14161584323)) (node (lf 13282196226605860044900) (lf 8781415865796572561416) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 3288473609) (lf 136348770959466) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 9150539925943575281722) (lf 26941055082509) (lf 26941055082509)) (node (lf 58829979607107) (lf 1103500665894404116) (lf 58829979607107) (lf 58829979607107)) (node (lf 2040053) (lf 972854492306014220) (lf 2040053) (lf 2040053))) (node (node (lf 48929945346069) (lf 1117012562409111576) (lf 48929945346069) (lf 48929945346069)) (node (lf 16174817457) (lf 119860189937736) (lf 16174817457) (lf 16174817457)) (node (lf 1098997070630109332) (lf 134700912672800) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3244315) (lf 972878684648833046) (lf 3244315) (lf 3244315))) (node (node (lf 6375596055) (lf 85769021210652) (lf 6375596055) (lf 6375596055)) (node (lf 32439015923739) (lf 131955623329876) (lf 32439015923739) (lf 32439015923739)) (node (lf 123710025195679) (lf 16443179112) (lf 123710025195679) (lf 123710025195679)) (node (lf 109960491499544) (lf 7969786163542802956324) (lf 109960491499544) (lf 109960491499544)))) (node (node (node (lf 106507) (lf 12885426187) (lf 130854232637544) (lf 106507)) (node (lf 1368103) (lf 954862082821095476) (lf 1368103) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 1103489669972656136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906480301) (lf 5682263784414951669772) (lf 15906480301) (lf 15906480301))) (node (node (lf 5570207763) (lf 954857684640038936) (lf 5570207763) (lf 5570207763)) (node (lf 6936768500368374268044) (lf 9150666026733141884986) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13758980293) (lf 1130500273559961622) (lf 13758980293) (lf 13758980293)) (node (lf 8121024600) (lf 7231844334202947633172) (lf 8121024600) (lf 8121024600))) (node (node (lf 85232590957989897410068490) (lf 1117024657037197336) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550824083) (lf 954875276960628812) (lf 12550824083) (lf 12550824083)) (node (lf 66526426882121) (lf 1130534359360454692) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326247) (lf 7969714100451206758426) (lf 3326247) (lf 3326247))) (node (node (lf 18143888220177) (lf 1116978477548781596) (lf 18143888220177) (lf 18143888220177)) (node (lf 12685107373) (lf 1117019159478976598) (lf 12685107373) (lf 12685107373)) (node (lf 123709958062240) (lf 1130514570298343492) (lf 123709958062240) (lf 123709958062240)) (node (lf 900805696709787676) (lf 8781442903887011250214) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 1335429) (lf 1026915282369413164) (lf 792726999885283370) (lf 1335429)) (node (lf 864779649745649808) (lf 918828889097732140) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12953575583) (lf 9150612004428334268512) (lf 12953575583) (lf 12953575583)) (node (lf 130307497435301) (lf 1130534363252768862) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552835717) (lf 1117009265149542484) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416589961) (lf 1008905279691817012) (lf 12416589961) (lf 12416589961)) (node (lf 8412670172896167501956) (lf 1130500272888872972) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7584153648) (lf 7969687071156861091852) (lf 7584153648) (lf 7584153648))) (node (node (lf 46732801155093) (lf 1116998268757737496) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 9150620994035402981440) (lf 16040468655) (lf 16040468655)) (node (lf 16174882961) (lf 138001058578458) (lf 16174882961) (lf 16174882961)) (node (lf 3285391) (lf 1071957876316946452) (lf 3285391) (lf 3285391))) (node (node (lf 17594132414484) (lf 8855247889082935050268) (lf 17594132414484) (lf 17594132414484)) (node (lf 12416508055) (lf 9150666036628746534988) (lf 12416508055) (lf 12416508055)) (node (lf 123159866671304) (lf 1130514568553513002) (lf 123159866671304) (lf 123159866671304)) (node (lf 3162443) (lf 7453223284083444187168) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630618117) (lf 1035926879670681652) (lf 909828291610361904) (lf 4630618117)) (node (lf 11476983971) (lf 9150593961442522431532) (lf 11476983971) (lf 11476983971)) (node (lf 106115557171361) (lf 136354743648356) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911015) (lf 7453160220494521352200) (lf 16040911015) (lf 16040911015))) (node (node (lf 1187979) (lf 14630871130) (lf 1187979) (lf 1187979)) (node (lf 102816082665643) (lf 864793388808405050) (lf 102816082665643) (lf 102816082665643)) (node (lf 1646729) (lf 1103473178103300116) (lf 1646729) (lf 1646729)) (node (lf 2007219) (lf 7969786150348663422988) (lf 2007219) (lf 2007219))) (node (node (lf 954862087049461892) (lf 1026937269984591896) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11216124835161333678096) (lf 116561655005256) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 981901281160872082) (lf 134702523744288) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3260687) (lf 7969732112650693017622) (lf 3260687) (lf 3260687))) (node (node (lf 846764701413228684) (lf 7822338307344378200092) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1515701) (lf 9150593983432754987092) (lf 1515701) (lf 1515701)) (node (lf 1126021967331868874) (lf 1103503966308384816) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3342703) (lf 8191327234213792120864) (lf 3342703) (lf 3342703)))) (node (node (node (lf 188423) (lf 1116994971498381370) (lf 909834889216999492) (lf 188423)) (node (lf 125906229436579) (lf 7379562419573154644020) (lf 125906229436579) (lf 125906229436579)) (node (lf 1859779) (lf 1130488177992351752) (lf 1859779) (lf 1859779)) (node (lf 13282196226605860028488) (lf 999900281473581064) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 11879456909) (lf 16643981323) (lf 11879456909) (lf 11879456909)) (node (lf 26391299260428) (lf 1116994970223034426) (lf 26391299260428) (lf 26391299260428)) (node (lf 99740291233317385788735498) (lf 1130534358286712852) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023543) (lf 5903633724897170210836) (lf 2023543) (lf 2023543))) (node (node (lf 18143619751945) (lf 1117015860944044056) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466419) (lf 8855464086054305038408) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1130496975964553252) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178785) (lf 7453340372176197894166) (lf 3178785) (lf 3178785))) (node (node (lf 12819112095) (lf 119857237147676) (lf 12819112095) (lf 12819112095)) (node (lf 103916399648939) (lf 1080983764853276758) (lf 103916399648939) (lf 103916399648939)) (node (lf 15034212510) (lf 1103489673596534846) (lf 15034212510) (lf 15034212510)) (node (lf 119856096296984) (lf 101166076461092) (lf 119856096296984) (lf 119856096296984)))) (node (node (node (lf 1155211) (lf 109960491614280) (lf 909831585313407038) (lf 1155211)) (node (lf 1324114368627269638) (lf 8486457135990288580660) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 117111747289283) (lf 1130522262853320712) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856929871) (lf 6272559594774731063308) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10403094675) (lf 11543085080) (lf 10403094675) (lf 10403094675)) (node (lf 8707709974640019669132) (lf 7822338327135587500096) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15906480325) (lf 1103489670912180246) (lf 15906480325) (lf 15906480325)) (node (lf 1121531563521802424) (lf 8781370836397368541204) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102814874558611) (lf 7084324429206577840156) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557179412) (lf 1008918473160179788) (lf 3557179412) (lf 3557179412)) (node (lf 66526963769429) (lf 138001058676774) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260715) (lf 7453250302382673575962) (lf 3260715) (lf 3260715))) (node (node (lf 53328528777233) (lf 7527082324569524437036) (lf 53328528777233) (lf 53328528777233)) (node (lf 12953559197) (lf 1117024657037197398) (lf 12953559197) (lf 12953559197)) (node (lf 7181492323) (lf 134703328591940) (lf 7181492323) (lf 7181492323)) (node (lf 981870490002604060) (lf 972878685722574886) (lf 981870490002604060) (lf 981870490002604060)))))) (node (node (node (node (node (lf 286725) (lf 1080949681804935196) (lf 7453367402570055188518) (lf 286725)) (node (lf 87045020344130017658339344) (lf 7084387488397454164012) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1564735) (lf 9150612001129799385178) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 134703731245130) (lf 15504007363) (lf 15504007363))) (node (node (lf 42333143932933) (lf 981896878281670732) (lf 1071964470836527172) (lf 42333143932933)) (node (lf 1892519) (lf 981883680853770292) (lf 1892519) (lf 1892519)) (node (lf 125908377215173) (lf 1130534357481406472) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507192058031) (lf 7453151215494289850380) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14161207443) (lf 1026919677798285336) (lf 14161207443) (lf 14161207443)) (node (lf 4228259887) (lf 8265096213702441074752) (lf 4228259887) (lf 4228259887)) (node (lf 6375989323) (lf 1130525562327777302) (lf 6375989323) (lf 6375989323)) (node (lf 2056381) (lf 828755799856988180) (lf 2056381) (lf 2056381))) (node (node (lf 120409073868947) (lf 8412490002516081475612) (lf 120409073868947) (lf 120409073868947)) (node (lf 101716973625493) (lf 9150593979034708475980) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769417) (lf 1103500667102363686) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260721) (lf 972878684917268506) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1335443) (lf 1116987274916986924) (lf 7453340383171314171946) (lf 1335443)) (node (lf 1008911880453062800) (lf 954857686116761644) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 35738356162593) (lf 9150666047623862812768) (lf 35738356162593) (lf 35738356162593)) (node (lf 1099008066820014244) (lf 5534689829625983565832) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 7527046286980976582794) (lf 125353654517846) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 101166882275464) (lf 8855464075059188760628) (lf 101166882275464) (lf 101166882275464)) (node (lf 1884360) (lf 1130525561656688652) (lf 1884360) (lf 1884360)) (node (lf 974947) (lf 7453223273088327909388) (lf 974947) (lf 974947))) (node (node (lf 83418980840616371656237060) (lf 1026930672914726936) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16040452263) (lf 9150666030031676768320) (lf 16040452263) (lf 16040452263)) (node (lf 131956429389968) (lf 1130514567479771162) (lf 131956429389968) (lf 131956429389968)) (node (lf 3227913) (lf 909808495569223700) (lf 3227913) (lf 3227913))) (node (node (lf 88521223397517) (lf 837755299711893532) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819161239) (lf 1035944469373567060) (lf 12819161239) (lf 12819161239)) (node (lf 1794139) (lf 1130534359763107882) (lf 1794139) (lf 1794139)) (node (lf 3342667) (lf 7453277327278972731424) (lf 3342667) (lf 3342667)))) (node (node (node (lf 10000343173) (lf 864793392365174842) (lf 7453340386469849055280) (lf 10000343173)) (node (lf 29140078338083) (lf 1035922479409578028) (lf 29140078338083) (lf 29140078338083)) (node (lf 869299194305052832) (lf 131956831289446) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 66528037642343) (lf 7231844327605877866504) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1433759) (lf 125353654567012) (lf 1433759) (lf 1433759)) (node (lf 837765199746654346) (lf 900822187169611834) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14564270217) (lf 134702523645972) (lf 14564270217) (lf 14564270217)) (node (lf 2056419) (lf 1071957875780075532) (lf 2056419) (lf 2056419))) (node (node (lf 84023517438318590189256710) (lf 14227767320) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607919) (lf 1080973869248593992) (lf 132504104607919) (lf 132504104607919)) (node (lf 46734747664404) (lf 1130511269347491872) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162391) (lf 7453250300183650320406) (lf 3162391) (lf 3162391))) (node (node (lf 2214846487) (lf 954848888681562140) (lf 2214846487) (lf 2214846487)) (node (lf 12953526453) (lf 125358553464916) (lf 12953526453) (lf 12953526453)) (node (lf 53332690034775) (lf 138001461477438) (lf 53332690034775) (lf 53332690034775)) (node (lf 131950724382727) (lf 828753601907441700) (lf 131950724382727) (lf 131950724382727)))) (node (node (node (lf 79791760533807327459983364) (lf 981890281211904064) (lf 111063023288394) (lf 79791760533807327459983364)) (node (lf 15369412773) (lf 109963242962996) (lf 15369412773) (lf 15369412773)) (node (lf 55530505150531) (lf 1130494775062216712) (lf 55530505150531) (lf 55530505150531)) (node (lf 60480320782378) (lf 8191264170624869285896) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 11879587985) (lf 918820090991050776) (lf 11879587985) (lf 11879587985)) (node (lf 103915460059277) (lf 1008908578226700346) (lf 103915460059277) (lf 103915460059277)) (node (lf 119860392116362) (lf 1103472078725873686) (lf 119860392116362) (lf 119860392116362)) (node (lf 16712130791) (lf 6272586620770541846548) (lf 16712130791) (lf 16712130791))) (node (node (lf 50029725442067) (lf 15301640216) (lf 50029725442067) (lf 50029725442067)) (node (lf 12550840499) (lf 9150620998433449492552) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348821) (lf 1103489671851704356) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195173) (lf 8781559988681230073878) (lf 3195173) (lf 3195173))) (node (node (lf 12819095703) (lf 1026906484061798428) (lf 12819095703) (lf 12819095703)) (node (lf 9224227824150620029098) (lf 123152416637014) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332622901280) (lf 1130522266477199422) (lf 53332622901280) (lf 53332622901280)) (node (lf 131950724382744) (lf 909817291662245924) (lf 131950724382744) (lf 131950724382744))))) (node (node (node (node (lf 286731) (lf 837764092583575559) (lf 909818391173873702) (lf 286731)) (node (lf 106113677910173) (lf 9150422824656682041388) (lf 106113677910173) (lf 106113677910173)) (node (lf 11732417495893935505438) (lf 126458467762266) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 55531981545509) (lf 1103503968992739416) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 81000834017446539126980612) (lf 1080976070084001868) (lf 8781650096957661364312) (lf 81000834017446539126980612)) (node (lf 11208532105) (lf 98963160743988) (lf 11208532105) (lf 11208532105)) (node (lf 117111747289221) (lf 1130485979237498892) (lf 117111747289221) (lf 117111747289221)) (node (lf 16108085422) (lf 8781316788803793485836) (lf 16108085422) (lf 16108085422))) (node (node (lf 1220629) (lf 1116991671687872536) (lf 1220629) (lf 1220629)) (node (lf 7449468971) (lf 12885606464) (lf 7449468971) (lf 7449468971)) (node (lf 16174915785) (lf 1130534358420930582) (lf 16174915785) (lf 16174915785)) (node (lf 137455329968316) (lf 7453277320681902964756) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 8043618171440365453450) (lf 7084360458003596869660) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9002839869819446395028) (lf 8855464088253328293964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103971162662587912732344344) (lf 1130534359494672422) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244351) (lf 7453340374375221149722) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1089541) (lf 864790093830291508) (lf 8191264189316566958122) (lf 1089541)) (node (lf 2886000675) (lf 94565114232876) (lf 2886000675) (lf 2886000675)) (node (lf 106115691421881) (lf 8855473108646722584676) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808365607) (lf 828743704423596040) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 385041) (lf 1008926172627337306) (lf 385041) (lf 385041)) (node (lf 58827831877675) (lf 9150620987438333214772) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933166948361) (lf 1103464382010146836) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 7453232280287582666764) (lf 811059) (lf 811059))) (node (node (lf 99516339626117) (lf 1117002666804314136) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737416605713) (lf 112163608428616) (lf 35737416605713) (lf 35737416605713)) (node (lf 6107603027) (lf 137999044902938) (lf 6107603027) (lf 6107603027)) (node (lf 3195149) (lf 828747003898052630) (lf 3195149) (lf 3195149))) (node (node (lf 103914386186381) (lf 8043645193033766928412) (lf 103914386186381) (lf 103914386186381)) (node (lf 855785096216887446) (lf 14227783764) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 51683154083914) (lf 1130507971886301232) (lf 51683154083914) (lf 51683154083914)) (node (lf 3318163) (lf 101165808025632) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 102263910219834) (lf 909823888732012592) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 11543593004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5033730115) (lf 16643981418) (lf 5033730115) (lf 5033730115)) (node (lf 62129454227529) (lf 828753600028393480) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2214731789) (lf 15436177510) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131685) (lf 9150503897146556252218) (lf 26941055131685) (lf 26941055131685)) (node (lf 50032947060803) (lf 1103489670777962516) (lf 50032947060803) (lf 50032947060803)) (node (lf 1859763) (lf 7969903243938975268876) (lf 1859763) (lf 1859763))) (node (node (lf 10604437650) (lf 131948912230424) (lf 10604437650) (lf 10604437650)) (node (lf 106114751766673) (lf 981894677043822664) (lf 106114751766673) (lf 106114751766673)) (node (lf 117112149942421) (lf 1130522264463933472) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326231) (lf 7969786155846221561878) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 116558702215196) (lf 4228112411) (lf 4228112411)) (node (lf 1531963) (lf 1117009263874359380) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 134704671424600) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 98965375057944) (lf 7969759141945038684196) (lf 98965375057944) (lf 98965375057944)))) (node (node (node (lf 9731907717) (lf 1080969471201902599) (lf 1071975470918910040) (lf 9731907717)) (node (lf 125905692565637) (lf 918833287144243252) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042086981) (lf 134702523547656) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177901) (lf 972852293282758664) (lf 16175177901) (lf 16175177901))) (node (node (lf 1543675923) (lf 1080949679992307736) (lf 1543675923) (lf 1543675923)) (node (lf 130304007577741) (lf 8855473085556978401338) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167988748) (lf 1103475377260806166) (lf 5167988748) (lf 5167988748)) (node (lf 66528373178456) (lf 8781343814799604269076) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 85231410240267290920763402) (lf 131948912394264) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1466531) (lf 9150666034429723279432) (lf 1466531) (lf 1466531)) (node (lf 53332287348809) (lf 1130525563267301412) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227943) (lf 6272613645666841002010) (lf 3227943) (lf 3227943))) (node (node (lf 1318945) (lf 8855473069064303984668) (lf 1318945) (lf 1318945)) (node (lf 9224227823600260169882) (lf 1080989262411497558) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025179297) (lf 138001460822078) (lf 123710025179297) (lf 123710025179297)) (node (lf 810733704162213916) (lf 7453250308979743342630) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857688331354156) (lf 828759099868315690) (lf 77978150488493595035746308)) (node (lf 123705863938193) (lf 105564659515436) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691405487) (lf 9150666044325327929434) (lf 106115691405487) (lf 106115691405487)) (node (lf 55531914428452) (lf 1130534362850115672) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 112711552868493) (lf 1026937272601968724) (lf 112711552868493) (lf 112711552868493)) (node (lf 12416589989) (lf 9150566944242804670516) (lf 12416589989) (lf 12416589989)) (node (lf 7822338331541218279556) (lf 1130494775330652172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129856913457) (lf 6272586616372495335436) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 29139004497941) (lf 12482723864) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 9150593972437638709312) (lf 11879702699) (lf 11879702699)) (node (lf 16174915729) (lf 1130496975293464602) (lf 16174915729) (lf 16174915729)) (node (lf 3219847) (lf 972878684514615316) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236557) (lf 8264952078723155656732) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416606359) (lf 9150621000632472748108) (lf 12416606359) (lf 12416606359)) (node (lf 136903762026697) (lf 1103489672254357546) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195205) (lf 8781559990880253329434) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4630585349) (lf 981883684142137396) (lf 8781623050071129653290) (lf 4630585349)) (node (lf 11476967587) (lf 981879283881033772) (lf 11476967587) (lf 11476967587)) (node (lf 106115691389089) (lf 15301689444) (lf 106115691389089) (lf 106115691389089)) (node (lf 16040911075) (lf 8191020976244990836744) (lf 16040911075) (lf 16040911075))) (node (node (lf 647199) (lf 119856096428122) (lf 647199) (lf 647199)) (node (lf 90068884478223274941366282) (lf 9150666023434607001652) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14564270277) (lf 1130491477332590612) (lf 14564270277) (lf 14564270277)) (node (lf 2056437) (lf 765688909446594572) (lf 2056437) (lf 2056437))) (node (node (lf 810733704834072708) (lf 116554004594712) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11215908654132681342992) (lf 8412670170690432434248) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 1130496975696117792) (lf 14295916691) (lf 14295916691)) (node (lf 3162383) (lf 7453205264187376533526) (lf 3162383) (lf 3162383))) (node (node (lf 103914386137229) (lf 7822320292945868685340) (lf 103914386137229) (lf 103914386137229)) (node (lf 1107989974287171734) (lf 9150566961834990714964) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610245066907) (lf 1130514568956166192) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244399) (lf 8191264183819008819232) (lf 3244399) (lf 3244399)))) (node (node (node (lf 13221798021) (lf 1035930178205564986) (lf 909831590682116158) (lf 13221798021)) (node (lf 15369281699) (lf 837768492509249588) (lf 15369281699) (lf 15369281699)) (node (lf 15235326147) (lf 1130484879457419272) (lf 15235326147) (lf 15235326147)) (node (lf 13282160193960349040712) (lf 7453277314084833198088) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 3288604689) (lf 1138794) (lf 3288604689) (lf 3288604689)) (node (lf 26391299309604) (lf 116560715481146) (lf 26391299309604) (lf 26391299309604)) (node (lf 99739700883462732043010058) (lf 1130525562193559572) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007269) (lf 8781623033578455236620) (lf 2007269) (lf 2007269))) (node (node (lf 18143619768329) (lf 14630469656) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174686353) (lf 9150593976835685220424) (lf 16174686353) (lf 16174686353)) (node (lf 9002984002601856041108) (lf 137999447556128) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277083) (lf 999900282413105174) (lf 3277083) (lf 3277083))) (node (node (lf 6375858207) (lf 1116978477548617756) (lf 6375858207) (lf 6375858207)) (node (lf 34088820293658) (lf 136353669906516) (lf 34088820293658) (lf 34088820293658)) (node (lf 15034212570) (lf 16845832296) (lf 15034212570) (lf 15034212570)) (node (lf 112159514787864) (lf 792723701350400036) (lf 112159514787864) (lf 112159514787864)))) (node (node (node (lf 221195) (lf 12886040640) (lf 7453367415764194721854) (lf 221195)) (node (lf 1324083581831888902) (lf 8043735278220454035508) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 97926681115943860034904068) (lf 1103492968507588616) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1080994217999302828) (lf 5903624713299868942348) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1812127763) (lf 94563771711512) (lf 1812127763) (lf 1812127763)) (node (lf 8707709976289488486564) (lf 131953878499386) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15906480331) (lf 134702523662358) (lf 15906480331) (lf 15906480331)) (node (lf 136905708437720) (lf 7453205263087864905748) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 87421711769747) (lf 16107044888) (lf 87421711769747) (lf 87421711769747)) (node (lf 1482805) (lf 8265096220299510841420) (lf 1482805) (lf 1482805)) (node (lf 48934106505241) (lf 1130496976098770982) (lf 48934106505241) (lf 48934106505241)) (node (lf 3162411) (lf 7453223280784909303834) (lf 3162411) (lf 3162411))) (node (node (lf 35736342732825) (lf 10469851164) (lf 35736342732825) (lf 35736342732825)) (node (lf 12685107357) (lf 15435874390) (lf 12685107357) (lf 12685107357)) (node (lf 1859683) (lf 1103500669115629636) (lf 1859683) (lf 1859683)) (node (lf 918820095219302428) (lf 855785095410728998) (lf 918820095219302428) (lf 918820095219302428))))) (node (node (node (node (lf 1597573) (lf 1035922481624170540) (lf 909828291207708714) (lf 1597573)) (node (lf 1008894837821505680) (lf 9150503889449974857772) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12819325103) (lf 125359358771296) (lf 12819325103) (lf 12819325103)) (node (lf 1099008066820260036) (lf 134706147213416) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 112711552966797) (lf 14227767303) (lf 112711552966797) (lf 112711552966797)) (node (lf 828759099600830600) (lf 9150593965840568942644) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15503794371) (lf 138001058463756) (lf 15503794371) (lf 15503794371)) (node (lf 132507192107185) (lf 6272613637970259607564) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 46732801187861) (lf 12885426200) (lf 46732801187861) (lf 46732801187861)) (node (lf 11745452199) (lf 126456722931776) (lf 11745452199) (lf 11745452199)) (node (lf 16175079569) (lf 1130507970409906202) (lf 16175079569) (lf 16175079569)) (node (lf 3293443) (lf 7453340371076686266388) (lf 3293443) (lf 3293443))) (node (node (lf 17594132414476) (lf 9150395794262824747036) (lf 17594132414476) (lf 17594132414476)) (node (lf 16577405095) (lf 131955086458956) (lf 16577405095) (lf 16577405095)) (node (lf 136354476007636) (lf 1130522265135022122) (lf 136354476007636) (lf 136354476007636)) (node (lf 3195211) (lf 828753601639006240) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483200005) (lf 98965375500340) (lf 972878686393663536) (lf 2483200005)) (node (lf 12013887651) (lf 123156845821996) (lf 12013887651) (lf 12013887651)) (node (lf 106115557105825) (lf 1080990361923174502) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720846502) (lf 7969669054559328321544) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302673) (lf 1026943869671735392) (lf 1302673) (lf 1302673)) (node (lf 102815948431523) (lf 8043645209526441345082) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564270217) (lf 1130494775867523092) (lf 14564270217) (lf 14564270217)) (node (lf 2056439) (lf 792710507210866700) (lf 2056439) (lf 2056439))) (node (node (lf 7822230220957683957892) (lf 1035944469373550616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11879702701) (lf 1008916274136924232) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 138001058627616) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 828753600967917590) (lf 3293455) (lf 3293455))) (node (node (lf 846763051944411276) (lf 8412634117704157593628) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16711622837) (lf 123159530176596) (lf 16711622837) (lf 16711622837)) (node (lf 1126021967331868826) (lf 1130525564072607792) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3162487) (lf 972865487422292000) (lf 3162487) (lf 3162487)))) (node (node (node (lf 319495) (lf 12483387450) (lf 972885284000301124) (lf 319495)) (node (lf 12148121765) (lf 9150449850652492824628) (lf 12148121765) (lf 12148121765)) (node (lf 14161633475) (lf 1103469878763061256) (lf 14161633475) (lf 14161633475)) (node (lf 61030076801099) (lf 101164197412872) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1187981) (lf 16644137080) (lf 1187981) (lf 1187981)) (node (lf 97318390292645) (lf 12482953274) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410282221763) (lf 1103466581167652886) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147495) (lf 828744804740546580) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233365) (lf 15033171992) (lf 48930482233365) (lf 48930482233365)) (node (lf 3959857203) (lf 9150611991234194735176) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470487) (lf 1103478676735262756) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211553) (lf 7453367393773962166294) (lf 3211553) (lf 3211553))) (node (node (lf 14966595743) (lf 8412724189696705167388) (lf 14966595743) (lf 14966595743)) (node (lf 103916399583387) (lf 1117012562409111638) (lf 103916399583387) (lf 103916399583387)) (node (lf 14967062686) (lf 1130511271360757822) (lf 14967062686) (lf 14967062686)) (node (lf 123154631229464) (lf 1071957877390688292) (lf 123154631229464) (lf 123154631229464)))) (node (node (node (lf 1269899) (lf 981894679258415176) (lf 8781560010671462629438) (lf 1269899)) (node (lf 1368227) (lf 954862084163272756) (lf 1368227) (lf 1368227)) (node (lf 125907840311491) (lf 1130525561388253192) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856897103) (lf 6493920523659648335884) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013707411) (lf 900818886352863256) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488437388) (lf 8412634137495366893632) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13758931085) (lf 1103492969447112726) (lf 13758931085) (lf 13758931085)) (node (lf 136905573990584) (lf 828752501322055700) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 120407060603027) (lf 7379472334386467536924) (lf 120407060603027) (lf 120407060603027)) (node (lf 3557064724) (lf 1117004865827684428) (lf 3557064724) (lf 3557064724)) (node (lf 53332287332377) (lf 1130507971215212582) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309867) (lf 7969759136447480545306) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293661) (lf 8412526040109193527340) (lf 53330676293661) (lf 53330676293661)) (node (lf 12685058221) (lf 16107044950) (lf 12685058221) (lf 12685058221)) (node (lf 106993846205060452603936802) (lf 1130534361507938372) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 1008892087766876188) (lf 999900283486847014) (lf 1008892087766876188) (lf 1008892087766876188)))))) (node (node (node (node (node (lf 548869) (lf 1116978478823964700) (lf 8781532975879558823974) (lf 548869)) (node (lf 87046200935750735069642768) (lf 8043618180232095678508) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 35738356244527) (lf 125358956118106) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 138002266128458) (lf 15504007331) (lf 15504007331))) (node (node (lf 42334217805837) (lf 1008918476045942860) (lf 8191327257303536304202) (lf 42334217805837)) (node (lf 15503515811) (lf 1008905279020646452) (lf 15503515811) (lf 15503515811)) (node (lf 117111478853765) (lf 1103463281961631756) (lf 117111478853765) (lf 117111478853765)) (node (lf 16108085478) (lf 7969660049559096819724) (lf 16108085478) (lf 16108085478))) (node (node (lf 12013756563) (lf 1035926877187244056) (lf 12013756563) (lf 12013756563)) (node (lf 7449485359) (lf 9150539929242110165056) (lf 7449485359) (lf 7449485359)) (node (lf 7449731147) (lf 134700241584150) (lf 7449731147) (lf 7449731147)) (node (lf 2007277) (lf 7453250299084138692628) (lf 2007277) (lf 2007277))) (node (node (lf 6862900449933387776138) (lf 774704904928591900) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103915996881045) (lf 123158993305676) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287234073) (lf 1130525563401519142) (lf 53332287234073) (lf 53332287234073)) (node (lf 3309873) (lf 999900282681540634) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 11543085063) (lf 7453367404769078444074) (lf 1597587)) (node (lf 1335331) (lf 9150539918246993887276) (lf 1335331) (lf 1335331)) (node (lf 4362584112) (lf 131956428636256) (lf 4362584112) (lf 4362584112)) (node (lf 1892455) (lf 5903624711100845686792) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 131950724382806) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101166882259080) (lf 9150611980239078457396) (lf 101166882259080) (lf 101166882259080)) (node (lf 1884354) (lf 134699570495500) (lf 1884354) (lf 1884354)) (node (lf 974931) (lf 7969732107153134878732) (lf 974931) (lf 974931))) (node (node (lf 99516339626131) (lf 1035937872303685656) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 131954281152576) (lf 16040583343) (lf 16040583343)) (node (lf 131956429357200) (lf 1103500666297057306) (lf 131956429357200) (lf 131956429357200)) (node (lf 3260681) (lf 8781559987581718446100) (lf 3260681) (lf 3260681))) (node (node (lf 103914654638235) (lf 9150422815860589019164) (lf 103914654638235) (lf 103914654638235)) (node (lf 16577454247) (lf 116555346788436) (lf 16577454247) (lf 16577454247)) (node (lf 52232909905947) (lf 134702523875376) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277145) (lf 909828290536620064) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074084997) (lf 900822189384204346) (lf 7453367408067613327408) (lf 11074084997)) (node (lf 55528894341157) (lf 9150620983040286703660) (lf 55528894341157) (lf 55528894341157)) (node (lf 869299194036617376) (lf 136354877866086) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129454243913) (lf 7453205256490795139080) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 95668115996810) (lf 1117018061242564708) (lf 95668115996810) (lf 95668115996810)) (node (lf 837764100167843978) (lf 9150485882748046737466) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1663051) (lf 138001058529300) (lf 1663051) (lf 1663051)) (node (lf 2056403) (lf 7453340366678639755276) (lf 2056403) (lf 2056403))) (node (node (lf 10256777031044749778950) (lf 123151745466392) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12953460909) (lf 1117002666804428872) (lf 12953460909) (lf 12953460909)) (node (lf 48384216432660) (lf 1103492970118201376) (lf 48384216432660) (lf 48384216432660)) (node (lf 3227927) (lf 7969759134248457289750) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 8412670146501176623132) (lf 4228128799) (lf 4228128799)) (node (lf 136902151184565) (lf 8855473099850629562452) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690034767) (lf 134703329247300) (lf 53332690034767) (lf 53332690034767)) (node (lf 85763786211335) (lf 7453232293481722200100) (lf 85763786211335) (lf 85763786211335)))) (node (node (node (lf 9740205138888510980100) (lf 1026926277485690944) (lf 1071967774337515594) (lf 9740205138888510980100)) (node (lf 15369281669) (lf 7822338320538517733428) (lf 15369281669) (lf 15369281669)) (node (lf 46734412161093) (lf 1130496974085505032) (lf 46734412161093) (lf 46734412161093)) (node (lf 58830449360938) (lf 909801898499457032) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1319057) (lf 954848888546885656) (lf 1319057) (lf 1319057)) (node (lf 130303739125901) (lf 9150593969139103825978) (lf 130303739125901) (lf 130303739125901)) (node (lf 1679437) (lf 1130493676490096662) (lf 1679437) (lf 1679437)) (node (lf 2040055) (lf 828747003763834900) (lf 2040055) (lf 2040055))) (node (node (lf 50031738724379) (lf 1080990361923141656) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170915) (lf 126457259802696) (lf 12148170915) (lf 12148170915)) (node (lf 48934106603593) (lf 1103492970386636836) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227941) (lf 8191327228716233981974) (lf 3227941) (lf 3227941))) (node (node (lf 14966579351) (lf 9150611967044938924060) (lf 14966579351) (lf 14966579351)) (node (lf 9224227824150620029082) (lf 1117015860944044118) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510329888) (lf 1103503967247908926) (lf 6510329888) (lf 6510329888)) (node (lf 136348770959384) (lf 8781623046772594769956) (lf 136348770959384) (lf 136348770959384))))) (node (node (node (node (lf 286739) (lf 837764098019508268) (lf 8781559997477323096102) (lf 286739)) (node (lf 123705863954589) (lf 102266124582956) (lf 123705863954589) (lf 123705863954589)) (node (lf 1432179870104141854) (lf 1080983764853407834) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 57731139018789) (lf 1130525566756962392) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000834017453136398098442) (lf 1117004867103031372) (lf 1071975465952804952) (lf 81000834017453136398098442)) (node (lf 12416589991) (lf 1080962874132316212) (lf 12416589991) (lf 12416589991)) (node (lf 125907840311429) (lf 1130488178260787212) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957436235950) (lf 7453160222693544607756) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 29138736029715) (lf 12080021528) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228243495) (lf 981890278997311552) (lf 4228243495) (lf 4228243495)) (node (lf 13758963857) (lf 1130491477735243802) (lf 13758963857) (lf 13758963857)) (node (lf 3162371) (lf 7969786154746709934100) (lf 3162371) (lf 3162371))) (node (node (lf 8043618172539877081226) (lf 7379508363183486566428) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9002857884217955877012) (lf 9150611993433217990732) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103972048137830297449857048) (lf 1130500274902138922) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3277119) (lf 7969903251635556663322) (lf 3277119) (lf 3277119)))) (node (node (node (lf 872488965) (lf 900818890849321012) (lf 909820590197129258) (lf 872488965)) (node (lf 3422871587) (lf 1116987273641639980) (lf 3422871587) (lf 3422871587)) (node (lf 106115691421873) (lf 9150621013826612281444) (lf 106115691421873) (lf 106115691421873)) (node (lf 65428391780391) (lf 7010429355525432049672) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 647185) (lf 1026940571136852058) (lf 647185) (lf 647185)) (node (lf 58827831894059) (lf 126455917625396) (lf 58827831894059) (lf 58827831894059)) (node (lf 57729259970569) (lf 1130485979774369812) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 828755799320117260) (lf 679987) (lf 679987))) (node (node (lf 117108525670533) (lf 13422362648) (lf 117108525670533) (lf 117108525670533)) (node (lf 62126769446957) (lf 954873077937373256) (lf 62126769446957) (lf 62126769446957)) (node (lf 6107619411) (lf 1130534358689366042) (lf 6107619411) (lf 6107619411)) (node (lf 3244301) (lf 7453178242589612261398) (lf 3244301) (lf 3244301))) (node (node (lf 88521223348365) (lf 8412580074508629049372) (lf 88521223348365) (lf 88521223348365)) (node (lf 1107989974287270054) (lf 8265123246295321624660) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 51683154083866) (lf 1103489672657010736) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162467) (lf 7453340377673756033056) (lf 3162467) (lf 3162467)))) (node (node (node (lf 13221601413) (lf 981886982677020730) (lf 8191327243009885143088) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 9150666019036560490540) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1614019) (lf 136355548954736) (lf 1614019) (lf 1614019)) (node (lf 66527500738633) (lf 7453232278088559411208) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473613) (lf 131948912394247) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131661) (lf 954865381355978810) (lf 26941055131661) (lf 26941055131661)) (node (lf 58829979623499) (lf 1103492969312894996) (lf 58829979623499) (lf 58829979623499)) (node (lf 1728691) (lf 909804097522712588) (lf 1728691) (lf 1728691))) (node (node (lf 18143619768341) (lf 136347495612440) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607917) (lf 8855419050058031251528) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307415701) (lf 1103503965234642976) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162395) (lf 8781442895090918227990) (lf 3162395) (lf 3162395))) (node (node (lf 6375596059) (lf 1008892084881113116) (lf 6375596059) (lf 6375596059)) (node (lf 34638576115739) (lf 14227947604) (lf 34638576115739) (lf 34638576115739)) (node (lf 12913153249393756454942) (lf 138003206307928) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 102263909990424) (lf 765702103586127908) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 13490004101) (lf 1080969473014235200) (lf 122058139566174) (lf 13490004101)) (node (lf 125906229436549) (lf 9150503893848021368884) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926090784102505085681668) (lf 138001058430984) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906676941) (lf 999873891047030792) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111379) (lf 1116978477548142616) (lf 1812111379) (lf 1812111379)) (node (lf 103915460010125) (lf 126456320278586) (lf 103915460010125) (lf 103915460010125)) (node (lf 42336164282380) (lf 1130496975025029142) (lf 42336164282380) (lf 42336164282380)) (node (lf 8121139304) (lf 6272613642368306118676) (lf 8121139304) (lf 8121139304))) (node (node (lf 85232590831888008332066826) (lf 136347495776280) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1466515) (lf 131954818023496) (lf 1466515) (lf 1466515)) (node (lf 66526963769431) (lf 134701181108260) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260711) (lf 828750302701420570) (lf 3260711) (lf 3260711))) (node (node (lf 18144022470681) (lf 9150620974244193681436) (lf 18144022470681) (lf 18144022470681)) (node (lf 12953559227) (lf 1117018059967332438) (lf 12953559227) (lf 12953559227)) (node (lf 15101321377) (lf 1130534361105285182) (lf 15101321377) (lf 15101321377)) (node (lf 837755301926486044) (lf 828759099599880230) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 1138821) (lf 981879286095626284) (lf 7453277332776530870314) (lf 1138821)) (node (lf 123708011454621) (lf 9150485875051465343020) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691405471) (lf 131956025983066) (lf 106115691405471) (lf 106115691405471)) (node (lf 57181383196708) (lf 134705073422430) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 95118293049477) (lf 116557561544788) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879620745) (lf 119858847760436) (lf 11879620745) (lf 11879620745)) (node (lf 8412634141899923931268) (lf 1130496974353940492) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129789796400) (lf 828747003226963980) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 46731190542357) (lf 981890277923356696) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 123158187999296) (lf 11879702695) (lf 11879702695)) (node (lf 16175079625) (lf 1103478676064174106) (lf 16175079625) (lf 16175079625)) (node (lf 3227907) (lf 999900282278887444) (lf 3227907) (lf 3227907))) (node (node (lf 15944730714125) (lf 8412526031313100505116) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819308711) (lf 1117004865827848268) (lf 12819308711) (lf 12819308711)) (node (lf 136904298930377) (lf 1130511270018580522) (lf 136904298930377) (lf 136904298930377)) (node (lf 3227973) (lf 8191327230915257237530) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1409392645) (lf 1008905281906409524) (lf 1071950177185366058) (lf 1409392645)) (node (lf 12013838499) (lf 9150566939844758159404) (lf 12013838499) (lf 12013838499)) (node (lf 106115691323553) (lf 9150666049822886068324) (lf 106115691323553) (lf 106115691323553)) (node (lf 15504007335) (lf 5903633718300100444168) (lf 15504007335) (lf 15504007335))) (node (node (lf 647215) (lf 1080983766665396314) (lf 647215) (lf 647215)) (node (lf 90068884532267570048622602) (lf 131953475846196) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13490495625) (lf 1103472078591655956) (lf 13490495625) (lf 13490495625)) (node (lf 2007267) (lf 828759097855049740) (lf 2007267) (lf 2007267))) (node (node (lf 954848892909928580) (lf 981901273039798296) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11216124826914795126800) (lf 954873079279550536) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569923) (lf 1103478676466827296) (lf 14698569923) (lf 14698569923)) (node (lf 3211535) (lf 7969714098252183502870) (lf 3211535) (lf 3211535))) (node (node (lf 720662262378037388) (lf 900805694495195164) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1107989973884518550) (lf 119860995244116) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 122610245001371) (lf 1103500667773452336) (lf 122610245001371) (lf 122610245001371)) (node (lf 3285391) (lf 909815092638990368) (lf 3285391) (lf 3285391)))) (node (node (node (lf 7231862348606289805445) (lf 102263910383674) (lf 972881985465417790) (lf 7231862348606289805445)) (node (lf 99517413499043) (lf 8412553066105004310580) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663171) (lf 1103464381204840456) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004680) (lf 909828288926007304) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9731940489) (lf 1117024658312331376) (lf 9731940489) (lf 9731940489)) (node (lf 26391299309580) (lf 981886979388653626) (lf 26391299309580) (lf 26391299309580)) (node (lf 99740291179273090748661770) (lf 134700107366420) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007253) (lf 999876090070286348) (lf 2007253) (lf 2007253))) (node (node (lf 48930482233367) (lf 1026943867054456856) (lf 48930482233367) (lf 48930482233367)) (node (lf 132504104607889) (lf 123158724870216) (lf 132504104607889) (lf 132504104607889)) (node (lf 1098995421161226388) (lf 1130534359092019232) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293467) (lf 101165136936982) (lf 3293467) (lf 3293467))) (node (node (lf 10805829787) (lf 10469687324) (lf 10805829787) (lf 10805829787)) (node (lf 32438948806682) (lf 1008926169741606998) (lf 32438948806682) (lf 32438948806682)) (node (lf 123160269373598) (lf 134706147819630) (lf 123160269373598) (lf 123160269373598)) (node (lf 116557561364504) (lf 909828290805055524) (lf 116557561364504) (lf 116557561364504)))) (node (node (node (lf 352267) (lf 954873077803057159) (lf 7969903271426765963326) (lf 352267)) (node (lf 10847144907794593103878) (lf 8265096207105371308084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111478853827) (lf 1130514566271811592) (lf 117111478853827) (lf 117111478853827)) (node (lf 1957999) (lf 6051198665889813790732) (lf 1957999) (lf 1957999))) (node (node (lf 5570256915) (lf 94565113888792) (lf 5570256915) (lf 5570256915)) (node (lf 8707655931444491223180) (lf 136351925076026) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980237) (lf 138001058545686) (lf 13758980237) (lf 13758980237)) (node (lf 136905708437688) (lf 7969714097152671875092) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 102815008792731) (lf 16643981336) (lf 102815008792731) (lf 102815008792731)) (node (lf 29140480991253) (lf 9150539935839179931724) (lf 29140480991253) (lf 29140480991253)) (node (lf 66526426882073) (lf 1130500274633703462) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195179) (lf 828753601236353050) (lf 3195179) (lf 3195179))) (node (node (lf 53328528777241) (lf 9150666010240467468316) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953559221) (lf 136347495776342) (lf 12953559221) (lf 12953559221)) (node (lf 6913040483) (lf 1103503967650562116) (lf 6913040483) (lf 6913040483)) (node (lf 954848892238331932) (lf 882806693175001126) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1204363) (lf 94567328989228) (lf 972878685991010346) (lf 1204363)) (node (lf 1008911880453079196) (lf 112161729380396) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325087) (lf 126458870415456) (lf 12819325087) (lf 12819325087)) (node (lf 1099008066820260004) (lf 138004682096744) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 6346382602072256233604) (lf 14227767307) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 101166882275492) (lf 123157382692916) (lf 101166882275492) (lf 101166882275492)) (node (lf 1638594) (lf 1130507969470382092) (lf 1638594) (lf 1638594)) (node (lf 16175194289) (lf 828750301761896460) (lf 16175194289) (lf 16175194289))) (node (node (lf 83417800140907063963435012) (lf 954873077803057176) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226795) (lf 1080969471202246720) (lf 12819226795) (lf 12819226795)) (node (lf 131956429390024) (lf 1103489671180615706) (lf 131956429390024) (lf 131956429390024)) (node (lf 3318163) (lf 7453367392674450538516) (lf 3318163) (lf 3318163))) (node (node (lf 15944663597068) (lf 98966515908636) (lf 15944663597068) (lf 15944663597068)) (node (lf 16577405079) (lf 136353133035596) (lf 16577405079) (lf 16577405079)) (node (lf 136354006204616) (lf 1130525563669954602) (lf 136354006204616) (lf 136354006204616)) (node (lf 3244363) (lf 7453232291282698944544) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630683653) (lf 1080962875944468532) (lf 999900284157935664) (lf 4630683653)) (node (lf 15235113123) (lf 1026915280154820652) (lf 15235113123) (lf 15235113123)) (node (lf 106115288670369) (lf 1117019159479009382) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129454243941) (lf 8191029983444245594120) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1433745) (lf 1035951068926492768) (lf 1433745) (lf 1433745)) (node (lf 102816082649251) (lf 864793390150582330) (lf 102816082649251) (lf 102816082649251)) (node (lf 14564270277) (lf 1130496974890811412) (lf 14564270277) (lf 14564270277)) (node (lf 2023651) (lf 909828289194442764) (lf 2023651) (lf 2023651))) (node (node (lf 954862087519248516) (lf 116555346771992) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106114751783085) (lf 1026930672914841672) (lf 106114751783085) (lf 106114751783085)) (node (lf 48933972254741) (lf 1103486373048336416) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195157) (lf 7453232285785140805654) (lf 3195157) (lf 3195157))) (node (node (lf 846764701413179532) (lf 918820093004709916) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1581241) (lf 8486529211176512684116) (lf 1581241) (lf 1581241)) (node (lf 1126021967331803290) (lf 134701986414640) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3252619) (lf 8781623044573571514400) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 900825487919087680) (lf 999906881764573252) (lf 1122313)) (node (lf 11611185285) (lf 105565196386356) (lf 11611185285) (lf 11611185285)) (node (lf 15235375299) (lf 1130491476527284232) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 7453340364479616499720) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715081) (lf 774704900767711256) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 981886980462428218) (lf 97318390292621) (lf 97318390292621)) (node (lf 981896882577490058) (lf 1130488178931875862) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8121147479) (lf 7453160227091591118868) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945329673) (lf 1035953265466703896) (lf 48929945329673) (lf 48929945329673)) (node (lf 3557187619) (lf 125357748158536) (lf 3557187619) (lf 3557187619)) (node (lf 65427317907479) (lf 1130500274499485732) (lf 65427317907479) (lf 65427317907479)) (node (lf 3244321) (lf 7969903249436533407766) (lf 3244321) (lf 3244321))) (node (node (lf 10671579287) (lf 1008892085552283676) (lf 10671579287) (lf 10671579287)) (node (lf 105015911276715) (lf 14630469718) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843297) (lf 1103492972131467326) (lf 1843297) (lf 1843297)) (node (lf 125353654517784) (lf 7453340379872779288612) (lf 125353654517784) (lf 125353654517784)))) (node (node (node (lf 1400971) (lf 1008916277022687304) (lf 8191327250706466537534) (lf 1400971)) (node (lf 15503515811) (lf 8855392017465150701620) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182403) (lf 134699302060040) (lf 125908377182403) (lf 125908377182403)) (node (lf 110620845065368920025317422) (lf 828743704692031500) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 954862082686615576) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 9150503900445091135552) (lf 1433647) (lf 1433647)) (node (lf 15906480269) (lf 1130514567211335702) (lf 15906480269) (lf 15906480269)) (node (lf 2056411) (lf 7453223277486374420500) (lf 2056411) (lf 2056411))) (node (node (lf 120409073885339) (lf 7527046286976412385308) (lf 120409073885339) (lf 120409073885339)) (node (lf 99517816152213) (lf 13690912844) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426865737) (lf 1103489671985922086) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178801) (lf 828759098794573850) (lf 3178801) (lf 3178801))) (node (node (lf 35736342700049) (lf 810742498040643628) (lf 35736342700049) (lf 35736342700049)) (node (lf 12685058205) (lf 16643981398) (lf 12685058205) (lf 12685058205)) (node (lf 15504023779) (lf 1103500669518282826) (lf 15504023779) (lf 15504023779)) (node (lf 1026906486276390940) (lf 101166210678822) (lf 1026906486276390940) (lf 1026906486276390940)))))))
set_option maxRecDepth 524288 in
private def p40214 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46646425151a3220c8c6c6916d0f0a0ba46e182e31b4a08b4180917b22a1466614c8dd8a32f0cd48768274a32b1f043b4519183da45b43c282e90e0a1c042109181877e11228b6d181018245b28c0ccab0f0a463c8c38d57019a01cc38287032322369417d916d03d207940f08e1b1a1a34bc0ca918102aa46528c0c05b227e45648c080b906120a246c6516d8f0a463c18c870122d9465614b8c84a2db45b421051938f861d428c8ccab0f0a463c8c38d57019a456418c807305961c0437f82dd059235cc0128029007245fc697819501121cac388874f232210840f481e509ca386c6868e0b01ea16a40b751918f0a45b48c7c7050e061c0417c82fd00fe0c7c8c6434d8f0a1c143818701017602f405f8421069a037417c82fd231b08d4164518b83b6462637f85dc8f431f0c39b400982de1d443aa87150e361cdc3d080b9001213528c3c1db0e020c6421b84208f0b1e146ec51858eb6081a8c0c0f500b646028b1d1630e7945d638086ff031701f40c55143a286065403d8caa8f0b459c6d2917522f2355c3c28dc307320e5c6868d8d00b608b41848295053609d46b98c850ed200cc068815522fb1c443908062a2f31c040ed843508411e168b38da50f0a0b346b982cf1956013403d830122ea1c0437f8d5722b20a64642917d0322027c05e818b07320e5c6978d0d1b1a03d41169178a2fb016406a9159060201dc8be81e903ca078470d8d0d1a5e44fc0aa918381ea02e48c0c7350e6e1ce438887150e321d6c3a88747040e05bc2e28144a2fb0c04380842107320e5c2118d0d1b1a0554116917ca2ff0784899517d81aa456402e82050eb61d7c38887190ed21c9413b80630c4e00d48618dfca2eb02fc06191671b4a1e1418c8dc3059a35cc1678cab009a027c1918d8d045a0bfc1cc8d0d053232148bd8d57034a06bc8ba517b80ba09d43b487110e42034c8ac917902aa000c031517980ba05540a1827522ef1d243db876ea2eb34bc07a81cb00ba336c14c8c8502a200c406991738286018c8b8c74522d71f04390514f8eba44ae3e1873e8f0b1bfc3c28a38904f139c26a4785a29e459c6d280770e02209c4148a0f149a0abc8b8912b084645ac05f83191b861e1489bcd57086a3762895d12b0e02459c6d2917108420c8c8a786c90d7a34341d991370786294c85188faa2e31bfc0f481e11c3634bc8b7c5a9227945ae8b5916d886637628b5c42322ce36943808a0f149a0abc413914f00ee370c8b581e903b6386c6ab913f01aa452a8b5c8290e0a0efc224916981ce031a8b3c70122b701fc8ad516589ee138a89bd16501d603d489b516580b61c0421082ff064605246c6874b045a458e13a91618e3e1dc28afc5f90cc145763b880b90e3e1cf28a6c7010dfe45328adc31f0589453e8a78d2f039645428a7d1591aae070405880ab0e021bfc03e818b034606440d28cdb195600dc044872d0e2a1e048ac8d57038202cc0558701229e10842118437066a370a8acc1c10e021bfc0e181c51a5e34348abc07d229945561168274a29f070437f80c3229e454e2ee8e1aa2a344ac686514f8e021bfc0e981cf1a1a34bc8a6c101031d452e19a91498172451e3bf91458f821cd23c2c7010dfe035419a877f0f0a1c4438d87350ec202e489f8e1b0bb2177c10481912286062c69751438322064c0ca8cdb19564506025809ea27f1bfc282913da1ea382a89dc449084144e6142863ca26f44cc69751358d8e1ad42428550a1e7099487951338e021bfc898c07d031d44be2b98a30a25b0e5c6ec512b87323762894c6c50d7a18f2893c3270d214496381841906a6448e34886a2a2431b5c2408550a2070fec881511f83ee179288ec6dd0c921bb288dc1670335445e36c9116a2331b9c37bc6d307821bda88bc363071544560f485da87971b9c1e551138da61bda888c2010bc9443e11c802aa21b080421446f98a5e16ba1e5c6d307961be2885c0e708911bd636986f486af1c041f383e906e20b0a1a2c357068a031a884c025004e1822883c093042a06ea882c23f06420b0a881c213012606ea880c31f058143fe18e82c2a1fb00640138494846f08dc11a90e8a1f70f9c874807f046a0c7c16150f9846a0b8416050f788ae137a87ac08108ae1392879c6d9078a0fdc1c450f181f204d25c4cb89171b2e3431f864b17292e365cd864117252e265c78b8d0c8a2e22877c33721db1da4875c7c10efd0fae38083f307d543a638083eaa1cf079c2eb47898f821e2231bc6d10c6e129a872c3f90e19438e06f8070a1c31edc3a450df87e20d941c44239846e08e436850dd870a04d286dc0e721b3131403850d781be43560ec821aa1a707742eb46fb8dca1bea868c0df219f076410e50cd8b4a4304863422581f204da10fc225017a087a37ec6d30df9432e2f78526a1931c0457844df8102137a863cc770b5231f2862c6d904ca189285cc08108a242e2861c4b3089e1282860c1dd0bde176285fc4bb094142f607190bb898201c285cc4f309bd42de25d849ea16b09bc12d802aa167100438650b187f61c32857c4cf0b5942b619082c4a15708ec16050a9899e1992853c6cf0d82077c0f083b0a14b133c2d845198a32031a851c6df214315dc378509f8212062284ec5330a6a00aa84dc6f121331aa41bc5097865e1a6a84ac5c50a5e16b2849c32f05a9) (q (ReplayFast.packedGroup 6 0x3274692830701ba027c8c481911c0614240e780b902da03540778d49235233428efc70123be30f28f4cd8318ee28ac06990eea3cf070c0ca80b90116479639a87c10e552bb603d8043013d27b638086ff18162bb40b389eca3c701c48eec705008601140de51db84f6367c3b681cf0e32473e39c80b8a35b0e6414f5165844e0b228a6c3991ba128ae11682768e3720a41a68d771456453405480c90e3607948ed8d8f235a010c11681e5193a346418891cf0ed61c548b291dca39f0c4402e91cea35b0e64152516580f647543bb879d185636d432f85a9056a136416584e7014530ae03d86ff22c91c6e8a680c9015628ac1a688291aee0c4402e8cf3235a476c6c7822d185631ac0688d3922f6346413a80f50ede1c6c3a4814302a236a4661843523c306bc10d4c2b90520d3451591ad23b645340648da9008635dc6c7807b0e0a1c0c36286bd0d6a0a6431e8dc11abe187c17a86291856028a8efc2ad15d930ae27e84f71b6236d4307865f185546b6679914d019202a4515834d105235dc18886c50d7a03140f081db1a3234e407a80d118d6476414c863d1b8218a48d651d98d921af41d951ad808601ec02e87050e061c046af822904ee1dac38a8713217e00a422582c9002a0bd402080a309fa36c28a6ca2b00f60d348ea88291aee0c4402e8701229a03140e081e11a3201d405c87390e321db46e0862904ee089c11682c91b1d4536515807b105235dc1a691d923b6363c8ef914d2359477e116831100ba473c64e8d1923aa0c4402e876d0e321ce405c81cf23bb46246de51db80f61c0418f82c505c610841df829ea3b31c0403a80771a32363c899831f004a0b228d6d1d50622017405c87390e321db402e870104ea45541138d8f063e0b228a6c07b229a46b48ebd17b1a7145360e181c51a32453467951cf84ee28d63148dc0945720a46bb918f22ce363c1168c9b069a4754188805d0d8a1af413a876d0e321ce451a863d145528d603981c103b602e40668d38945735dc8c791671b1e08b4188805d04ea1db438c8739193601cc8ea86ff0d921af451a80b9019203340658d3918d643048e78dbd076633cc1df82990446357c6e085f105a218a46dc855b1455475637f850723a743d46da51cf993601cc37f90c101ce36f428480b9019631ac8e7841923a3031c00f814ca39f327438290d7037a462e07c814c946b1bfc51a8c9d1a32073c0e18dbd218234e264ec07d229928d667981c503a634e48c58dbc90531c041918a35231e473c64e81c108420efc6d48705089207044144c9d869a473c51a918f064647440ed91791b5220a664e82cf105245a28e8c3230e0a1c041cb844908420e940f48da9061a01dc64e82cf019e374467b850900b602e439a87110efe0cdc34a8dd4a39f28d48c7916722b147363a38142a3971bfc28490c11b3d472607580f522fe34528e3d0f51a494716031800302850ce619c80b8a387197c6e551c181120cd439691b78f861e028cdc081018d28d651a828b146a0c8c03d8dfd069a46dc0e081e903ca07840ed828d19ee466c6d451bfa37602e28cdd1af233546e68dc80b8a37b1efc3a351bb8e8e1efc39c519b98de016c18380d31a7a346c8cd815501ea46e639d90e1028546de191912d0f0f01ec06343398e7a0ce438fc71f0f0d46d68d98d2903a6337a8d9c1cb039e34128d8c65f19fd46be03a80771a2928d6191807b146a0e5c89680c6a35b34640e58cf2a35734540e58ceea35301ec0d79140a34f1e7426b4cb98f821d1251ac7050e060c8c03d8dfd05ea0d3405e81c103d207940f081db22b201dc1868a351abe339c6888d311ada03542848cb9230605546b0829318c532e603d81910326027c0258cb8946b0d34191807b1bfa4564186807703b607940f481c1146a34e46798dbd0a1246948d38c6aa307016c8c151a7852636a28d2c05b006603440aa919f80c6451605c91450e4128d61a6832300f637f48ac822b03b607840f281e903821c1438182f5059a0e5c51a519b99ee374402d8509017128d603d86ff19ee016c51a91651b9545661cb8d90a2771a546d151378f6e1d5251ac30d00ee1bfc283865f146a0ad43bb87150e6e02e406a8d0f0b523542896c7050e0202f406c913a9bfb1c0411d82c8869b44b41a64785845601dc27e84f71bfa382c020844d00290d3689b8d731b1a08a402e878505961c143818701069a02ac05981c122b2355c8c38dc305ea0c7c21091978846465a8b6d0ed06690d366c6916d00f60d348cd8dc30632467c063878522da0b7c6d2830900ee01740f48e1b227e468e05c873923431c643b69154a33f1e148cd8dc3230e355c0688c85233a079436486bd05360eca8cec3190e020d1c210519ba26e35cc6c6822922da01ec3c287050e061c0419482f5063e0b24012917f1a5e01d48cd919901aa355c8bc8dd8a3370c7c8b6807b069a44fc06381e91c354666181805d22c7458c05c51918e321db413a5137a2da1e1417182e91b4a370c03b8301226e07040f481e503b6386c6868d57227e016c06a80b90e721c643b6912d22aa36328b5d16b0ed145460e58142a26f45b43c282e91b86466464280d300b245446ab82e31b4a0c041a68701226e108410d8323035e363466d915500621da4388872100c637640a883991a1944de8a89136a2f706948ba5151a2a2) (ReplayFast.packedGroup 6 0x65c64851fba40247ec8fc832722f2459c60491ff017a033c06a88cf192148068fd91f9064e45e48b3871523ff0c9c181805d181207a4346869303c246bc8ff9149233214146cf4c098e0230228ffc32706060174348868d0c4e1a4c8778a2aa3f747e41938701038230228fcc3290c5947a621a80df0435477e1ae8378a3b347fc66f81c319c5472605c87a10eed46ae3e08774995332a48fc8c96a3331bfc87a8d9a9b1701fc18f87010592089c8cc4d718f7e1db2684c0d3019e314258fcb1f1ad132a616982cf1ab530f63af8a518f7e1c92524c05d1b151c460aa82048c5b20a437f87110c5a1c6e87a8d828c5b18b441486c90d7a0ecc02e87110c5a0d3438d830710521c0c36286bd14920a64351863d0d0633fc63b8e070d2a18a44b381551a9245e418f8d9b23be47a2524c7110e3620a41a687050e061b1435e86a30c7a29446b48d71187a1a5431482f51ab6477c5244a518d8a1ad4381861f14a20a8261ec0810e021bfc18f82c900521392604c3bf0841294637f90f51c0e2c7c34a862914a230b48c7860f01ae010c85d8df2963f0b2c16691671b3527b607387198be2088a38ac0d501a6317a388c71b10520d3460491d90e22197c38c80d50e2a10d44f647158e323024388822d069a197c02e80790e360c1c38191550ed61c543bb82b5065a0cc43518b1e8e330d34388865f1a124764604850700f21c6c18388290e3207040e281cb23560b3c4f684350e061b1435e86a30c7a2c8c1978c3d0c5232a48bd8d2ca35708b402e8d55856a2e4e3bb87150ed645524f6c7030d8a1af4351863d23f6355238cc22d23311c4668491d9181201741a6850700f21c6c18389ed22ce48045c98d35038a02e439c87190eda1c4463382991b46356c314822904ed1c4602e81c501721ce438c876d0e6a1c44390815500c600146d1862904ed2e4e1a6871b0c5a01e42838c0923b234244f692011726459c8e4805d060e20a438186c50d7a076c8bc8435017e086c0c891ab22f6068c64b8cbf05a6356c14c86a30c7a368c63386950c5205444b351ab80f21bfc8d58d1501721cdc38a875102de16a42ee8d9ea403459c06480d501a6033c69a8c67192e076c21a804300e201ec051850b04452e4e8b39201038a46ac5c98d34a4030174183913b22912e4e8b381e1226603ec65f917503220174183917b192e00dc044872b0e5a1c4438a87690f0209ec19b8679149927b668491d9181201741a6850700f218b438d83070e0a1c0c165918f13da0bd414c8da318ce1a540699149038207148d5917b1a6927b68c7807b1a1230241a6850700f218b438d88290e061c0437f86c50d7a0c7c164862f004a089c8bf91ff2332035468786a30c7a355434a8629181627b461e84cf013a2e4a8ffc1c50396343a684cc09069a141c03c862d0e3620a43808d0919de01fc18f82c90c5e00941138ce322fe035466f81c32331342632f8d08a3fb1ddc8db83369a131c0c36286bd0d4618f468491fb8d2a18a461e51d9905218b48ec4bd98ab62f628fcc2cd192547ce02290e2981320a46048d7a9b1700c40314c09869a20a438d8405181234cc21a87030d46362c34a8429164d30261a688290e3618b46048d750cbe33ac02d850700f20c1c38180d5038a1a8c6c5869522920b346ac829918ca05544b64c0999d6016c2838079060e1c0403f831f058a0b24165802522fe344c0e5862f1a6603548a486951b1518be36486bd22f20eca316c829181220a4316862f0d06360a8d6c7c30e5945268a483368d071bfc87a462f869a1a0c31686ff0c5243d4703462d83ca32743418829069a18b468986291a5918b61a691ad03ca20a4316865f23e646246c3462d869a46b432f86830c5e18b48fc85ab0d620f4c86451f98dfe304a8f9c6ff0b52304a8d6c1e5193a46bc341834d0e360c1c41486ff1aea345402e90f5231246b46cd8d9f0a0e073c2d480b90e6e1ce438a87190ea21e743b691f304ea0b2c37f90f51b36141c0078013045205bc26a8d5b0322021c45d8c9723ef03748fac04d013d47ce02e8507060e02e439b87150f3a1cd4388877f23320cdc009867909b51a0e0f28c9d069a1c6c18388290dfe43d48c48683181235d46cf8d151b3614248edc079235a01740f2918923b547c60e791a7a34e02e28d6c0c901a6033c63388cf192d469e39c87190eda09ea604c70100fe0c7c16282c904a246b2341c1e5231232741a6871b060e20a434191a70cbe47bc6898c091b0d47be03b805d045a28ac15a876b23db1f0c3bb4c09869a20a438d91a70cbe1bfc36286bd0b5218f460451a780ee07948c486ff21ea32746928d831c06073c11685092332032406980cf18ee3284467c043116712ec038468380ee462437f90f5193a0c1c16582cd059e233c34a83310d0634946c18e03039e0174515850922b91a0e37f85070cbe469c341805d23da22ca341c5070cbe1a0c38c876d1456362a8f5c21708911a0e3da8682a34f01dc6528d6d1b0e01ec026805d01ba028c51584e709fa1dac6fc8715089a469a467d189193a0c1c8f585070cbe19fc3da87190eda233c6c38c0f80ba28aa467c7030d461bfc4678c0f145647b62d48d12a3d70b3c16682cb00ee462437f90f5060e32846c18d691c060174515804d0a121dac3b687150e321d4439c87b50cfe0ab403d86ff21ea))) (q (ReplayFast.packedGroup 6 0x31402c82ab24aa45f405c830b061a48c46f7517d80b245f2943cc91242a32d292ac16306c2075c06280d1192230ac9438d48855706440b183610382016406592550556467a92ac0cb03c2070402c808924aa1cb425487c30e6e02e4185830d1bde18ec2525275a4be09cc0eb81e303c2070402c8de91aa2367c068807706164a5c05c87350e721f043df875b0e8e49d42128dd1051e36f294bc1e30dfe4a4e9499295a1ea380a949c0c50a0e386c948c63b0d214a3e0178031192a485465e528d80b200d425780648e371bfc38d528b86263692944c28f1a714a1e32f92311aad4a16212833aa34b1bfc87a8d689ab746946ad4273993a078c682927703c233e41398ceb24be33bc18581d719c603440e0805900ee02e439d87b70f1e103c2128cf7051e33ca941c0d10e2a34e28b2c0c501821c048aa827522ca34d2940c059238a1eb43b88275001e00148b951c580b21ca43a591c4a4ff142489f4273993a078436486bd04e60eda93ed0f51a9149ee3db878ea4eb070406080590dfe1c040aa8143040a03ac93a517da2fa1cd293cd267191949de37f850521ea33fa93ac191031949ce07a81cb00ee0f440b69251237a1d4a3d0c01501721e8438952718e7a0acc937c7ad0ef946363808d5f1b1e01fc8c6526d81f249aa934d2691a5d496e11a925aa4d7079c0a6526987a23692932c1cd00ea49923cbc7bf0f2d499e03d870105be0b12932c40b02da1e443d68756a3cb479405c52638e6e02e2930cd8f07a236b292fc07f246d497623c90b4a4b71c0403f82dd058d48fe0a8923ea4b330f41024d4d872e1112681cd4d1a05488e36286bd2445495602c80cb24a9495e06880cb1a7234c491d8c90a4ab0224032925394a21cba928c0f50285493e1e882b2a49b14bc2e285aea497171460e52498e020784923c3190841491603b82b2a46f1c0491b524380b203440e28205028646f43af52418f6e1dea91fc15b19c548f63be87ad0e6548ee03d80db05d247d291cd1871a3148de11d831d059148d63be80150f5a1c72919c7b70e7535366a68ce302c231626a6c15902ae317a681cd031a9a055463d52318d3e1a32917c52d245b160c2a1521d8e7a02e2892cd1d193a33e26fed187231d355664e8d1a98830d741bd436186c231048928dfd1aa944b66f786951bd943ae1648d929bfb327490e87050d921af438183b707620a046fe828b05ea29323bac77521d60cd26aad12d188234648928d1d060a0d8436486bd0502344c1d783bb1aaa0aa48648ab324570d741eb5229a1462fe26aac05d1a2a46bc1168d54a25b31041b09229225a344a914d21d1bfa2934382870305ea0a2c68d512d988244943828273225a489e1df8440a43b1c14381807f00f60be440f512da25a343c90e88d522d148768929205225a076468752058d921af41db512d988234648928d1d084a2c8a892cc4106c21c04908862d224a34649028d1300ba0c0c8968421224e076c313868d1a1e09ec34980d521dd44b66208361224a346490291fb231e01ec9088705084648748968449244b076c063521d9a260c0c02e92110dfe30248bc81c103d2343c69480d521ea349403c8505229531061b08c40989710cc68d4c41a43a484435a86c90d8a1af43818701149a0d2c1a38c4b084207840f2922518820eca90ec6b50d921b1435e8703243a29341a58c4b244a0ebc620c289050a34b430f8c410c7e30d2912c6b50d8a1c0c14a83c31a5a187c626864b1869488e346863c86c30d84864522185120eba90ec6c90d7a32741d88c9d0d921af490dc28f076d2e4e5c982b8a24b48440f09125181236a2901cdc505160a3c6b182cd1b5944ce3418de08f4737842838dee87ab01f438082c7058a0094062913286c30f54202921b07ae0d843d18c9d24051e8e16586ff0e02345403f82c7058a006c0148235047602fc17f8315064213946888d131a3234bc69282d300ba09d403c8507191e1dc405187ad09ce1e8c26b844d09fa348290dd21b2439487e257803500cd487620286b50d8a1c0c901921f1a2248841dd921ca4431c1435a86c90d8a1c0c1c4921ca43f346c46a82cb052a0efc68c8b23059e0cbc2128c8f1896343c06c804d03b2028c2888222a43b2acc123861f1869486e64e84052405484e64e86c90d7a0ec2901c6b50d921b1435e870307620edc1e1828b050a313430f8c410dba30d432086ee87ab1c1435a86c90d7a0f541ae8ab307760e2c1c4920323fe32741d852038d921af43808d1d2422484c21081e50766480c1448828a43346a42244c9d83be327290ac07d0dfe1c0490a521780fa1bfc380802f0062327c665921581f606a40c65213877e346a908c327063218b2907cc09089144960f08c9d0d921af438083290c5a0c9c6048421224a0eca8d4c0d92351483627e80a28e7f1cfc3e18722a417345432f8d24a18f431c62d51fba3f64814194862d064e1c1436486bd0e020ecc0f2842108920a9414f80df2413011c459520786020c0c6ba52058652480c3165125850a44943445203850a449a8fdd167065247ec316832722f20e6460481c103c207a4348868d235e1a4c14286ff19d635d46998d8700b60c0406a90f5229214146c1471b8a0a1c6a900c0d715d947fe07d917ea28302f40609140996347fc6588c890326323a658c199032a32c28ffccb51a1e) (q (ReplayFast.packedGroup 6 0xb141138235059635cc019915d00ce09343218e1e992709cc69780750382016489f80b90e6e1f0c3bb8751017a030437f83d1045a0acc165914302da05c400185a91c16138c27391e7185632aa439d27719be079495682730dfe21cc6c38de91a52324c6cf83d1231a46fe2839294a31b324c6cf822d04e634a403a81c100b21bfc05c87370f861ddc15c8d6d8cbe4a52649c2731a5201d40e080c50182016437f8701059200a4113823509ca35b470180330a0e46fa439d27719be07640f287050dfe324c222925710e64ad48c68d331afa360c95d8d76a5671094589518da5661c140f281d9088a031406086ff0e02089c11490eb0592463469a8d9b257710942d48b12a56714240e0916380b201d48b152a38b5236d2439c70519be07940ec84450a1209cc0e080c501821c046898d1d1a1e346468a8425059221cc11392a2a4af1c1466f81e503b2324c222850904e6070403b92b31a2634746878d19045a10949514c938a1249dc13986ff19260d84689925721ea482a92bc2730382031406080590e020b249338029044e323c039802f237f02e48b2d15d0e6a189c3e0872124ad324e284927719be07640e0805900ea02e439c87bf0eda324c8b28d329927142493b81c100b201d405c92b3256a1cec3db87ab0e6a1f04390872b018a03043808c930b52366c1629267059646fc6504c93a4ee337c0ec81c10d8a1af42e785e11926367425c92b98c7a1292649c273018a1c1437f926724b606ec4ed81f7032a48fc64952b5818a030437f8701098e139401482c923314ace28492770382016403a80b90e761edc3c78cdf03ca1bfc87a81c10dfe4aac9588de0a5570f442084cf38dfe1c046798d40a4f3197c56f527799be07640f292ad04e6031437f870101a2034c0658d0f1a8235446ab8d391922499c6158d3519e735241e8865f0b522b7a66fd2ad055609cc0e080c5018201643808cdf19d6341403a92ab24ee4acc67782c900524ad46868311256e457406980cb24f233ca95bc627094d4ad6155827319be4ab468280c10e0203149598cef19d60b1493b92ab00ea070402c86910d1a189c95a915d06060d2c679515da2ba09da959c2ab255a341493b8ceb255609cc66f80750382031402c830925663434348868d0c4e09dc3b887ad0e7a02e495ac0d30d3e33ca959c2ab255a34141398cdf0dfe1a0c67f92b18b524abe32f8c12a55b079c0f49204a55703140608701044e08b41648ceea5531bfc283927ca54f0314348868d0c4e1a4c94fd29f04f54a9632f8d92a5470c4402c80d301721cd439c87c10f7e1dfc3b6833b04ee19e459152a186060314348868d0c4e1a4c13b929fa1da0cea681c2c91a690aae155814104e6031494f929b1a0634743178d0ea53707740f48d409a0703140a082ab253e4a8436486bd1a060eda92bc4a10952019a681d29b05560504062862f1a060c0c18483111a7234d46ab916706961a32681c05901ea1a0c6a485a90a0a01d40a081c100be45943b887ad0e7a1c743a58757017249440b7871500c2340c0c89257097208a424f844b00294a866f4862f1aa14a7e0a086c90d7a10141db529d85960aca94dc2ab0282031436486bd1a6618bc1db50dd80a2437291fc059247d4a261879280a50f0f44205528394a21e0a65ac0f500ea32d40b650eb818a03043808227045a43aa93ac1ed028209cc0f586ff095245cc6ee84ad1bca49562f585d4a39b13f40505173889e127a035c05900d532d637f87510f861d743a4c2070bbe1752155c15501a2050413981c100b232d48b98d1300ea49443a287490f821edc390873b055602e48e68d59247f00cc03151cd81a202f4060805900c600b40178c952476027c6bb82e3240d46fe017923e85571b2435e871b055545ce0aa80d104e6070490b91731a324734688925b237e34528e6c15501a209cc0e080c500b208a494091c506221eb4697877124a945ce0e0921722e60554068805924a21d143e08721239a326c0178062a42f055406883032501473602c8155038249443a487b70ede1d143e0872101a203148e6928100c60c440028033242e495613c86270d2148fe0ca8088a42f369492d8d72a39b05540e080d1237f0c249404cb5996a1c140f68273037645ce02c8155038245cc92887450f821c843a487b70ede055406881c1018a0164940806306060c2418880050066463413c92670c4e1a446d2517382aa034413981c1018a4a0418183091a32499c68a4cb58e0a07b413981bb032205540a081c100b2344c03a80f524a21d1c3df875302de32d46158d82996b1b2435e85a90557361c0f483b684e71b2435e8c9d03c20edc062925f24ea0aac1398509252244fa155c07700e601e464b8c2b1b3509ce92f827303ae07840e080590556364c69a80d102aa45cc05c8739196a1efc00191cca2e7497c0628313060a36949188d8e996b09cc0eb925f1a6a0554068917c855709cc0eb81e1193a070406080590dfe1c0492a82ab247e055469e8d41250e32d4185802f01f602e40c6873503221f043958089059e4a22155d25504e607840e080590556000c90b8143061646fa155d25504e6070406080590dfe1c04155818d01d645ca92ac1d700be034438a80cb24aa34e2155c1d700be0aac94181e105564a5c0e0929980b2467a94bc30b060236b2155c1e10382) (ReplayFast.packedGroup 6 0x2dc0b281670e0244f48a18cab09a2132416582e915960adc6b987850ef21efc38b4ce7a332141c6d24caf8e7a07a4155925f1a0632bc89f9256995f1cf40f38d0302ce064413982ab24be46bc0e080bd0182016437f80b90e6e1ce43e187bf0ea21ddc3ce8747122a43d46578d5725363524269865f09ae0adc2738087059602946484caf82ce06440f3865d04e60aac92f91af038201640c9819524fa32bc646923b19cd245613982ab24be46bc0e0805901721ce43df87470cba466469a8cef238e48ec6ad473d8cba09cc155925f235e070402c92a925261cf40f58d03069a0c3405c87390f7e1d1c48a8d0524fa354248ac9150556497c95482730e7a07ac681834d061a197494991af03821bfc2d490f51a9233fc0aa9182922b09cc155925f235e197494981c100b24aa439e81eb1a060d3418680b90e6e1f0c3bb86ff0322059c95a8167032209cc155925f235e197494981c100b24aa439e81eb1a060d3418680b90e6e1f0c3bb86ff0b5243d46a48193032a3344650923b22820b2c8d2473d85561974949925f255209cc8d781c100b21bfc0f292b107a20c2c05c89150e6e1f0c3a88777227605b4001800f05660ae4165873d1ada386a39ec2730556497c8d781c100b202e439e87ad0f721cec3db878f0e6a1f04390865d017a031435a86c50e061c042d4913d081a108c1ac82891baa1a4c033861f0d02190c5755293818a1bfc918927f252524560c882ab24be4aa40f292b106160f4413991af0382016437f80b90e6e1cec3e187b70eee1e3c89d89151c364ad66a890f5032606547018cd5194a197c8a082cb056d2456958830b07a21bfc2d4913d081a245487a8cf2922b1c040fa8914a27b1bfc89e52b18dfe37a487a85a91bc14aa68cc85a91b3d495e6c9830d1bdd1d2692b81550e91469613982ab24be46bc15982b7045635cc32f91a4a53b02e439a87c10e42019a673ccef191a339c8a0822b25394a2e02c8155028937561478dd4a4ef0aac92f827324d30d849058d2e89b7197c26d51cd817a03048e6516f84e60aac92f8d15038201648b751c78556497c69a82731a2a070402c8705192e06ec0ca89db1b3e45be0f3927d19dd276e37f85a913b544fe185928a996b055465a513ba4ee197615580c50cba44ec6d69291105144ee155925f0cba363c1398d1907a2031437f870121ea36d49488dc32267197c57844d386160f44008801302e6134c15c465d85560314948865ca25b0f445614b278a0e44ca32ec2ab24be20a466f8b2704e646bc0e080590dfe44b432e8d2f1aae49a40ec81dd1a1a386c07a913f01721cdc3e1875122de05ca32ec05904e60aac593882924be337c89686ff2276197432f91332562471a899c6ff2552142489952b187a209cc155925f235e070402c92ad81721cec8e5c7b70f1e104232ed1af038234d468a91cb03b2077405c8cef1b3e1cdc39d87c30f6e1d443d591990abf03d42d4865d02e617441e7855f0aba1ac289dc6ff06c244ec69a81dd1b3e304c901c5a9233144ee1e890c8a267077494a512da4be1bfc94d8d1d1bde364c6f492b122652c9e15580c5255a1a344148b2722761094896513ba55a0aac062868d10521c140f68445164e44ec92f8cdf04e646bc0e080590dfe1c0c38092b5240634bc6d29269140a2af455f82f9229613446158e0aa40709cc155925f235e070402c9202a56b09cc155925f235e070402c8def2407452c33d8b22a2770314346912d065e2c8c19787011586031434682730556497c93482ad22752c9e38281ed05560314956868d1052111495a9203164d490e0aa9242a407497c21292031b254ad6155925f018a4ab4346882919be1c140f68445164e10946f792b50a0e44ca95ac2730556497c8d781c100b24522956c7031a061a8a93ec15524a1495e6f481e719f143ae39a80b89a6730ac6f04d03855603149484a05884a0f445024cdfa52e0c146c94c938172452439a87c10efe4a146c982cd1ac51d8e87580b8855709cc0e080c500b24ab466f81e503b21d8c346869319260aac6898d331afa361c38d807501a202e439a87c10efe340c9428d769a0703149188762855703143b18cdf03b24ab406080590e020aac6818d5101a249dc6de84252542089c1169256a4ef031491852578592367a681cc93018a1d8c348862719be076413981c10182016437f87011a06343c068914723ce0b24014822709ca457403c8d24a3cf46bc68a822d22b9451e37f8505238d340e64980c50ec61a44313868d19be07640e080590dfe01d48a38d03231a4574282927ca31b034c34f8d389a0703140608701044e08b4681514780ea0aac64980c50ec61a44313868d0382030402c86ff0e02034487a9147044e08b416491990a0a469a8a3c69322ba09dc28287690f821a7c3bf92851b6943ae8a3833a8557324c06287630d22189c66f81d903ca4ab415581c100b244946a090eb1bd201d4068915d1c3f1bfc28290f51bc1324e06287630d1a337c0f280c10e02387c18783030612364c6498dac9c3f03143b1868d19be079406087011afa0c2c1828d751aee324e1a582c48ec7337c0f2876310e721cc18883131af921ce6c6830f1bdd1d8e93b8cdf03b2079495682730382031406080590e0221cc6c68d2f1aae37bc70d913f00ea02e439a87c10e421d8c6498da50592)))) (q (q (ReplayFast.packedGroup 6 0x5ac03a86ff21ea2b22565c0d30196326a564c321064a0c6c17f80591b3636d46c180d3045a2b243428e07218637cc01a84af00ce1c843e0876904e92b2611687010d0e189c13b876d0f7e2bd43bc878d05660cbc206478f8b52001c02c87010f1e1a3434886930d3e189c15584e31bc2366c6da842101a60c04211833b0f061efc3b68a2b2522360a562d1871b691e3e2d4816b000e1a3434f82ab2406138c003868d0d3e0aac3a480c71b6a1c14381870100f6328417c82cf101d1d266da8d9b080a1c14381870101ce03746a4844519420be432ec2cf1409138e37f84e285571c14381870100fe0b1416480c7046a0aaa2afc0eb029905ae0b3816b0e9219743c783270abe37a23c7cd05000e1c042af8de90842108c9218d5122f2374232ec16702d201d402c865d158a0bfc18d832706421e3c6c98e1f1b5a032c01782cf23ca0222562c0070dfe1a3456284e381021cf42714ac58cba16a43a4816b02ce001c38087851bc2108421192431a924a4431747498e92157c8a68de88abf001c38287030e020f442af8d9e8e93001c02c86ff0e0216a432e92b1064e10841d284230d1a1a4487a86930d3e189c6c18db501a60c0c94f473d8a2a031a32ec0070e0a1c0c38083d12552157e03f8321058a0b2411a868d018e1a7c155c0dd05f909ce313915c800f0314139800701a6032c1558d19191e30ac918927685570aac06286ff0e02157c0ed81dd0d061974948873d0e9237a47018e1b07a249e23a4c65d0dfe1c04570873d018a0aac948865d0d06157c0ed81d90dfe0f4467c8def1bc2197c3a48bd91bc91d262af81db018a0aac00392910e7a0f446f780cb0d06378432f8c9f0cba02f437f84b90be22d3429084fd1bba12bc6f6473d855619742af81dd03b2497c37f8cef1b3e2f7c2ad8d9d09722d4c24f844f1b2e12bc6d1465d800e032c341855f03ba076c0ec82ab24be1c0495892a90e7a0f4432e8e030e9238042ad8adc8e93157c0ee82ab000e032c0ed92b10d061974650925f25520f4405e8701097217c4564852109fa37cc2578e068cbb157c0ee80c50556001c06980cb0cba1d2492f92a903b64ac41e881d90e7a1c042d4865f158a383c0ac8910958b001c0ee80cb194a02f438084b90be22b1429084fd1bf212bc70c465d8cba1a323c7cde9193e16a4699473d8f0a30ac646465d8d3e326c6de8c2b2545157e00380d10556157c1cb8d3c8abf001c06880cb192230ac6a482ab24be34d42af8d570cbe1bfc3808d410cba0f442268adf1a8a133427e8aca8cbb001c06880cb192230ac6a482ab24be34d42af8d570cbe034c69c80ad04e646bc6a08cf307a235440f38ce301ea19741448d308cbb0164019822b246a0ae22afc00701a203148c6868c800f0aac06286ff000e43d49489276800f197413982ab24be46bc0e080c500b21cf400381d903b607746ad929301721cdc39d87c30f6e1d443bb879d0f564a4437f90f50abe1e3c67b80f502e60f4448ad2af1bc11e3e686878f1bdd157e37f8d93233233bc6cf8da50abe304a3c7c0f507a205ca003c73d04e60aac92f91af0382031402c86ff0e021e3c0f481e71ab644ec00390f5122a32bc3a887c30e6e35b405c4caf82de05c407a83d119f1245606282ab03d2356c139925f235e070402c8ce7195e02e2003d13b0f1e07a439e86ff0e02064448a800721ea35b66ea87a2800f064448a913b018a0aac3c781e91ab6079c39e827324be46bc0e080bd00b21bfc05c87350e6e1f043e187210ea21ddc3ce8d6d21ea33dc07a817307a235046f0927502aa136c003806499ef33e467f84d389a6136a48ad13b018a0aac3c781e91ab6079c92f8ce712291e3e155925f0f1e44ec0628d5b069a0c348ac478fa2760aac32e92930e7a09cc92f91af0382016405c878f072e07941a691431a7a1bfc87a82730556497c8d781c100b202e439b87c30f3a1cd43e087210e7a33dc0aa916f09b6372a8b7c0590896001c24f84a900c9450e155925f1b211e3e39d87b70f561cdc3e1879d0eee1d448d781c1017a1bfc3c7817102de00448a183d11bde43d426d8de0a2871cec3db87ab0e6e1f0c3ce91991a6a367c26a84e70b9e177c2f08d9d227b12e4290478f838202f406086ff03221e3c6b691331a8243d40c981951bc2332c64f865f0096136427380a0a2671bfc3808dd587a22b826b6cd571bde450c1e882cb02e6003c159478f8dfe34d46cf85cf03ee255239ec65d04e60aac92f91af0382031402c873d03b607749588d5b25524a4c05c873b0f6e1e3c9554cb587a22c9e38091328f0b34142d48cfe8e93386c2d4913c8e7b0aac0e080c50dfe1cf40f481e70f0a356c3a48d6d21ea4a443d183d11baa32d45934dd59a1a141c67f4d6da4be4a446734d5b9ab60c2c18692911bdd356e92f8d93252244fa3a4c7850e7a079c13982ab24be46bc0e080c500b21bfc05c87370f861d443bb90f5252232bc3a4816d001e03d415c91b11a191d2639e8785195e1cd43e0875b03d2170c0e086ff07a21d246a04caf8e721efc3a382ab24be45bc69a47858e7a079c657913b0f0a2c9e5938d568f0b0aac92f8ce7016e05940b381910cba09cc8d780bd00b2064c0ca87850a0e1a0c67f8cd11942055491d91411ad20b2c019822b05661de43df87170e4a00540328d03889612a424f4785832a) (q (ReplayFast.packedGroup 6 0x281a0b5c0130ba20594003816b24fe134c3b1850723121bfc94a4763800e1c1437f8ac51c36176486085eb088a355c70a842502c2245a269d1d51b8505ae00985d1000e1d248cc850502d6367a155c7491b1d004e2e880130c5a004c1938691050a004c19385d1000e1c0426982ab0602325434686930842108c33b840500ea01646a28d87039e1d8a64ac4d305560c0400380130e021e761938421084601648aa87690f821dfc159c33b0d261a32155c013064e4a4426980070ba2004c19382ab0d22189c2718d9b0cee101403a816300b235d46a29207234e476c8da401389a617440b2807500b21bfc64a82b324be337c05c87370f861d443bb879d1ab2458c8998ac521ea3784707865f09b61364008801309ce05bc15a819105960b3c64f80dd0149459638086ff02ca37528b1cd5909a61744159925f02ca1bfc3818da50d46368c34a8c169ab332d4159c2b30ba205943818d59238e36326accc9500ea01641598873234e189c03a805901721cd43e0872122c6019c570c4a90949209e16382cb22910ace64a85d100ea0164413929701721cd43e08721056635f411682732186377490f8dec856701d402c80b90e6e1f0c3bb875109a6059437f870107a2213c0b98171001e064415982cb059e0b3457080592345209e2e88007104e1d246c94827992a134c2e88075000e016418280b90e6a1f043bf91a5233235d48c884a9104e1a4c19d92851b46108c69a84b101ce1c646ce482780ea016405c87370f861e740b2868d0d0e02fc13985230026209a64ac1cd038634cc8b24ae1992a47dc6ac44d38ba2134c570862c85570c7c1554ae189a610142e88075000e016433b832705561a446c78627252235dc6a2830923e236f2269c5d102ca01d402c8dad039a2b846e1831301721cdc3e187510eee1e748d991d324be134c6c751d39b86059438191c78d461bfc60986c50d7a46fe60b8679237718f46064ae18ba2059400386ff0e021d249308ae0a3671bfc8e95163800a458a8d8c2c51b2546960038748a32301d402c80b90e721efc3b687350f821c846ba8067000a09d28c6c6ff182d460e90383091aed17462e8831702ca001c8bcc6ff01d222ec063516f8172379439b5165839a073c6f445d18ba245660b28def069a1c0418c8007084210cc37f90f501d2372c063807f116a197c6c8514d800a018a8a1c30922a944ee2ee8de88ba317440748165000e1bfc6f78ac521ea378470780c7062a4abc6c94e0f8dfe01fc95288b48ba3001c37f85d10bba1bfc6f7927f237e386a2e8c16b039a01d402c8def10e602e439d87b70f56059437f87011baa001c2e88d9f1bf303a46cb45d1839a37bc0b280070dfe1b1435e85d11176173c07480c7062a37e425492b89bf3059437f86bd16a612e46ce86f50ade30626f9c19513b537be18d92309bcb1f0c3ce4d9780fe0c540634d6d80b202e439a87c10e42019c002915c9ad3039410e4d5b887e086a6a2cac5064e001c38084210dfe1c14860920e9a7b02e48dd81449a671bfc8608d409a631bfc8604cf98dfe33de04084e499e736945648caa99cf1c843e0876922a932d61929290957f109455f427380b209ca0b2c16b02c932be113915c97b30c141878d768e930c84155416b8dfe001c2ee41658dfe43d40b587491c3601d40038e0302ca032406880d3019635446de8ca5230e01ec6f48ac91b3e197c1e88bd9191b0c5c0634bd981a636f40658ca51592367c0568e1b1b0e08b415c87790f7e1db45ec86291c312f66056805914552b2618a926682cb1d2470181651bd205ac3a4862d000e1c0418c8ac9084105960b587491c36059492f8cb51b3d2e4e15c800f02d905960b587491c36141c03a81cd00b20c4c05c87370f861ddc6c381651b3e197c1e8822d057105963a48d8702d6386c2838075039a016418980b902ca36f45c986951c312e4e03f831301721ce43df876d0e02452416582c7044e09d20b2c07f0e6e1f0c38987350f821cac3a4807500b21c0418a9267058a0b2465282cb044e00bc3c28089099a059400a4b4d81022bd607480c6958b0d346f7485d8192031a3c2c02f01191d2637f90f50b521d245c985a90f0a366c3a482ff02d649fc0e7807500b20f4442e83171b6a034c956485d8b521e146cd83d10e920bfc0e78d83045a016420891910f191e160b5927f00ea073c3a482ff00b216a418a8db501a6030c91b8d831c16469c3148e068e9305ac2d48e0b24fe073c03a800700b22d346cd830d0e92378442e80b90e721efc3a3876d0f0a2bd242ec0d101a62b146a447499b361c041e8885d018e03a43a44b4d82d616a4705927f039e01d45a680d3019636d49338ca0972748446f0478590520e948c3878524fa352257ac30d15ea360a5a6c0590e0201fc91b82c91b0600a41138235062235a405c803322c92bd602c915482d71bfc87a816a8f1f29443bc44e389c61a320b5c78f02d601d402c8e0315ea0bfc18d8325064e0c846de8d871bd2367c069822d039a2d342688b92969b016405c915d0e6a189c3e090c30e4237e490f8e1895eb1e3c701816b00ea001c02f868d0d3e36f41558d9f15ea07348d98de907320e941524af58602034c348862700b24a446c3822d145645743b684d10f7e1de415c4add867643b48aa4ac9886637423c7c78f064e4ac43c785a9039e) (ReplayFast.packedGroup 6 0x17346ce855b19de053401390b6997b033c03a819102de0a640018ca90111312e37f85dd0cbb1c14059844518961974648c043157b038c459465d8e0a1c0c38082f9037632f41e88cbf157a16a46a8865d19492af637f8701157a281c21282cf192132fe37f87011a72326c6de81950b52268a65ec6ff1b1e325c69a8d9f032a10942d489ac9897001c37f870118ce31ac62f90c707a2356256fc7050e060be437f8701193632942d48a0719520a64413c6c90d7a0eba271c0d70e0a2bb48c581b881671b2435e87010166030406280bd0382138c68e8d251a2601e402e830f1bde49a4697925b15920b142838d11191e0b2c01c882709ca03346878acb83b20eda413c00718b6139c2748d2109820d2c29144e389c6209c0038c770536372a413c6c90d7a209c1db491780ba49ca413cdef016607640f3879d09761b1435e92b88f3b001c38290c718fa317c8998c67159206ec344cdf318a11a0e02e91a689c7001c27140b39bf202ca317c52f215d13968f2808c89c731c414d8dc4816737bc059926884e70d04063418f8686031a059cdef0166063c00386ff0e0231c463b8c8507a2197c56f9189218d063e36486bd05360eba0b5c5a9000e1bfc3808dd518e102ce0038c6705363642009d2230d11001e009827302d6001c059807d064645d438084210e0a0e5c625416b816609cc009800702d502ce139882700271a0c00984e304e618b41398007193a1bfc3808327084218bc21185dd0dfe1c0403e8007031e03ac8ba8191193a1394059924303a63542059cce303923412009c4e309ca02ac05982730026001c02c87011a2634643ce807f22ce0c7c16482cb0842089c8cb479d8026139405580b304e6001c3808e150f3a3452272c68304e61394003870106460e5c2108705122e01f48ba8acb189711245a6c213018d2b2e003827302d70c8c0b5491784e61394413c3970026346a272c2730d921af42728827193a2b2c439d24908660eca413c0d301a209cc00992391a1d139613980070dfe1b2435e870109ca0bfc2108423104e01f464e9175031e18bc1d98191004a03ac21982c92306383a413c70104e6001c17f84210026344c1818c4b1a31139627182730c5a139403e800722ea09cc8ff832722c513962718273080a004c68c8d251a26139428285071a8a34a2272c0131a4a01e413980590172362c39c91a11a29138e1398013000e1b2435e8701063210842198d55076509ce00980070dfe1c041398d1d00fa063c01384e5002609cc1b084e31afa497c6c9865f196a2b12271c01304e6449427181d3038a34cc6f444e3969a09cc6d68013224a347437f870100fa001c0c780fb199605445658a490e421f0439a830300f2016405c8505227509ce37f90f500260d84139882724be385464e891704e6209c92f8e150dfe1c0403e8007031e03ec5a68acb193a44fc02c84e319fe33446cd803102a201dc8be80b924fe1c6e2ee8e0289c709cc413925f1c2a1bfc380807d000e063c07d8b4d1596327489f805900f2138c05c85050a0e454a271c01306c2497c38d80590e6a1f0439088730cbe138c65f48738e6a1f04390805909c6336a413c27310e62d3464f8013000e34bc70a8d191a4a344c03c850719e6034c03f801306c2016438080b90e721efc3b691a704ea19e41138826922b1094102471b922a3432139ccb51c3e001c37f85dd169a459403e8c9d000e45d456586ff0e02063c07d917906422f6402c82731aea4a3c6758cbd1b0e01dc0a8871b233d09ce5a6916500fa3274003917515961bfc380818f01f645e4190802717b244a42539159045a01dc02c862704e628ac28287711a0a33543d68151238945e60039163818e1c148b15129997e44a4677516597b2004c00386ff1a4a344c2ee8013000e1d2468a80791a32034c02c81651a52451c8d1516381ce03740df515999fe3344894c1512501387e009800719e71bfc2ee81649597001c06880d323ae2b2a66fd29719be363a272c4e51bc12d366f7800719e6497c18b816b169933ce37f90f51bde1b2435e8cf3000e1c0470a807f062a0b141a480c682d71c1437f870102d5385600992689c1f33bc9218d34969b004c1b080071a5e2d349054cf3993a0eda64fcc9d2409245e0e88d0d19fe245632f8cee8ba31b2435e828f076105ae03e9175031e03ec0b580c689c700c40a8806282d7036c07281be82cb07440ea8d05193a34a2009c007002603240b2816b159601ec31682ab864e031a0b5d15902cb0aac0b28013019605ac37f84e3193e2b14615891489c71c0437f81651baa0aae0b2801301a605ac37f82ab1596370c6c7807b246e35dc2718a351819138e00980d3055605ac565807b1b1e48dc89442ab800e0594155831722f10aae00980cb02d633cc003816501921bfc36286bd182622ec0638343237d05ae0038def0026034c1558dad07a205940648acb00f6031c1928d7701a234e405580ad00ea016436486bd075e45541df89170ee1004e2e8816b0c5a05ac00985d1000e1c0433b832708421a4434684230d26383c2718285080a02dc6a28e1515ba1c6c6c34add80b22b7270acdb50a0a36f2707c3270cee1014003874909c6366c2828d451b3d35662128abc82d7004c00386ff02d6387c89d4c958322086a0b5d16502d5245e3d6821b0eae06440b84763859e))) (q (ReplayFast.packedGroup 6 0x1c2e88209051631ba104c00718d61c1437f87030e02318c17a82088ba3001c86645cd82ca497c0038c6705263642199c16505220cca2afc1d9018d0cce003828f18dd07fe0ff8165000e0cc663882931b8907fe3828331088a059492f870103fe36d46a48d9b084a44b20ffc16506621c1422283330b9a17441e8855f01c6497c37f87030e6a01ec149828d03fe0bd405187570a1617523abc70502ca0cc492f8445066617342e8873501c61c0c14682f523c62bb239ac3d124be0a3459387050e060be43808dc31aae32a450245d1839a1c14222925f19be46bc3818d8f1b4a34d428380d5084a0a343518da30d2a21b464945cd996a05922afc6ff0e061c04022804323ba012465885031346269426789a08667497c0038c6b196a1732198c165000e157c0b28007066637bc19881650522497c18b80070e023214633865f07a2215c57a81e70ba10cc60b280070662157e1488c7086630594003833106670a4463b433182ca0a443ce41ff9ba216a48998d9082d7472415c41658dfe157c860855f02d6349403c80b302ca346c6978d19000e316c35a86c50e060a6439c8d110d4634b430f8d210d2a183c61c41659a3a1d5c68d8d131a3234a48a38165000e316c5ec86b50d8a1c0c14c87391a2234b430f8d210c1e07fc19880cf0ec6323a198c22900ba45748a48627059a1cd434841ff9a321c14381869303fe1a34199833106420bd450847579a26346469491471a3a05940038c5b01be01745ec87050846110414c8d110f56233c6474735864234522afc16b1a2601746928079016634745ec8d1906c21c0468781c7084a03542af875724d234bc03f850701721cd43e0877f22964a141658679195e0b1a3abc0d51a3a1094689805d254e462238dc07f2159157e059816b1a3a344c5ec8d191a1e03546928079038e0174694914701721cd43e0877f250a1a4c0ff8d2f0d2a34b20ffc05d0d1a1a1c190862723cd05ae05986ff02d637840ff90c10e3634c46f485a91b8a001c63880df0d6a1b14381870105321ce46ee86230abe358c6d687050dfe1c0c6c982f5059a28cc3078dec8e73012485e41ff82d602cc6f08d4103fe1e8c5628dad01aa070c6be830300ba01d46f68629234d1c6e6f485a9158a36b438186a31bda1a548c641ff9b8a36b46a080d51afa0c0c02e800718e21c040ff82991ac608a438d86932312030406286910c4e09dc3b487c10efe0cdc16582cd23611c6e37f868d018a17720ffcd410386001c63880750e0237a428280e303fe157e03f8321059212ec269c01b00e107fe0038c711b5a035402e830301721ce43df876d1b2607fc14c8c9283ff0c0c02e86930d0e189c515416b8dfe07fc860816b0166134c7058db51b061b1435e87031359134e40681ff02d602cc2af84d30e36361c36286bd0e061a8c31e88711c311c6e36286bd0e061c6a2afcbd9039a01d400386c90d7a32146c68e1b00ba16a44138299076e35cc0ec90d70452064413a87710f5a1d5c2af816e935b1a8c31e8e0710e31a543148c44901b02cc38292268e371a8c31e871a8f570b4c067914a8e371bfc2d4918d1826197633c8c0c89a736f42d48dc31aee1bfc36286bd146a46ea104c2cd140d07fe0b580b317b21c1436486bd088a1c6c0ff8d831b6a352402e842501aa08242688e0283ff1c6c36486bd09a21c14059844502d619746bb8d3909a636f402e81fe8e93197c70d471b8e0a02cc222816b17b21bfc3a48d831b6a352402e842501aa1c6c104c00718ee35240e680750e0a1bfc380927f01722c4c561873502ce1f044d9875b23ba06ec10480d70bc243647004749816605ac37f87490bba1972344c50b00e1197638280b3088a05ac32e8c91000e1bfc62f90c725651976382844503761a2421288710cb91a2638281bb0d121b2435e8d5113b6209c65883b7008a03e41dd81348cbb10943d5850703fe197465247ab8dfe386c65585a9032a26b2344c00718be1a2463e47498e0a111437f8d771a72134c02e81ff0bba36f22e7c05d04ed07fe5ec81cd00ea1bfc2d48b1312aa08040ff85cf017248cc3d5465d832a26ca2e6c0070e0232146338c5f0cbe0f4455f416b81661c14381870102d601fc19082c5059208d417e85cd01b2031c2e686c90d7a2b2a2e6c0b302d601fc19087010592089c01487490b9a42dc0038c6518be1c5402e8425254117360148007216e31aa0b5c0b30d921af40b585cd1b062b2c6cd822d00ba36d46a4842501aa4a822e6c16b0d921af4565816b0d921af432e84d183ce0eda0b5c0b302d6366c1e884d10b9a001c63b87638086037c45945cd9b3636d438287030e020be465082cf141d13466cd83d11b6a1c142228d49084a1c04561416b81661bfc62590c101ce173456884d1119e1bfc860800702d631f2268c3d101662f640e680750e0a1bfc381870105f21d8c56f82cf019e281c4068a0b0b5213446c380b9045a49c23b1c0070dfe1c04863876318a12b461e880e70dfe430400387050e061c043638c6b1b7a16a4413884f05320bd46af8a0705a2326c02180a3235201c485e90db2242330c6d88db90a7e2b422e6c0e70dfe43045ec81cd000e319c6c78d751b3e017428285a9104e233c0038c670dfe43046cf80e700ea325c06780b90e6a1cdc39d87c10f861edc39587510f5632f410e85df0be2) (q (ReplayFast.packedGroup 6 0x5b603a816c84eb017413a408d80e6023215ac077056905be03a816e82e701d40b9408980e6022226bc07909ad05c603a817084f3017413c427b80ba09ea0a4c05b0291051602d8144828f016c0a3414380b6050a26ac07909a9136603c84d8811701cc045408f80e6023a15cc07705710ade03b82b6802b1efc00a47678f7e1d9a3a0c7bf0e811b8e3e086e28bfb1f042fe47b18f8243aa387c7c10e1d1e6e3e0879a8f271e4c3dd47af8f261eca3d4c7930f511e663c987988f5b1eb43dc47a78f5a1ec23cac7b70f4d1d863db87608e271f0c38947658f861e5238bc7c30ec91b8e3de86e28bfb1ebc2fe40158e2e0052389c71300291c3e38780149423034402c8a1098ef0f440e6830b081531c602c81c301a6056c0188193142131be02e914298d703d402d91508eef070c3bb4c67809e4732632c1db23d130269088c0898c701fc8824c5f80fe43fa62dc07f220131662f690d28df71b4c37d4c5580fe43e2628c0e72195029e03d80a6814701ec051461f8daa187a1c6c6d907190e3e36c838e89c3020427042c980fe0b22160c07f05810b0e03f82c2858b01fc1624c4b80fe42aa163c07f058d0f9e38083e68aa71b5c2a945bd8dfe16f22dfc6ff0b7d170637f85c08b771bfc2dd40a180f6028204fc07b013d029603d80a48c3b1b5430e46258daa1892310c6d50c41188e36a86228ab31b5c2ac45558dae15522a8c6d70aa1155e36b855687171b641c543918db20e421c4c6d907110fb638083ec87d31c041f443e58e020f92622c07d213d062603e8188830f01f40c3418d80fa0632009c4c700252f6637286f497271b6486f4b2788ae127a587c00718f92bb60038c7a95bf001c63b4ad1800e31aa565c00718cd2b260038c5e958b001c62c4ac3800e315255fc00718a129260038c5a946b001c6404a33835e281a3bac775056928ae06a830300ba056c6738a48942b05841034a11a4b2018a3bbc07501de064c0b64383817a012c03d8135228202841c283830eed283e0698a48941713fc3864a0781b201ec050809f0436281433983f905e9281606c807b0142027c33989db85de1c324d9c2991f9526b602180d700f62bb4050813507fa1dde33982f484ef01743bc82770eed269607580f90e6e268e4d1819503263a124d1cea1032e3bd24d0c2991d4921ce18280d5084a0cd23bec2b50eee1df43e187ad0f021ccc19a808908463252438c2cf059a3a9239bc077039a0f4439b816c8ea301dc3b0875d0f6e1f0c3bd8751172521b68db8776904f3f7c14c90548ee33f2c14c901c8e3b0174114803904ea1dc43d6871d002a112c85b480d839a017492847459f8e0a647fc472581ea072c06987210e4a1f043df87450ebe4a2c84a82068f57034c031803520ea01ec165920c8f4b17c410f476980ea1da23cec07700f60ae415b822b059647d47e3474781ea0734069805907a201dc182874702e605b40c8875520161e940aa8f9f01b21e723d2c1cd01a601641e8830524a21d143e0872100b201dc8e287ad0efa453415c479d82b21e7480447558b9605243a5872d0821172e2e592ac8e8f016403b87530eaa1efc3db87470ef6494415b815502a20b2c7cf91a91e051e8e2f885268f3b07742f6821c8f23112c95b476d8972149a3b4c1730e6f1cdc15c474f8bda1d260ee85da8e6f49043aa472d8f5a1e42271c30f00ba073494391550eda1efc3c6401381721b2435e8013193a21ca009c0b906321b2435e87010e5a0ecc0f2842100260d1c8b340138e6e02e439691870e0a138c0dd801306c21bfc60990c902ce27d2271c0b90d7a1b241d9918709c602e40f2919c89c702e40f284e2802702e435e86c90e5a0ecc0f29189002637bc934465d8f261e92009c0b90e020c6435e86c90e5a0ecc0f284210dfe1b143a48353002618f41a6865d23191d262d48def0e911cde2e6872d85361cb405c8701063210cc21081e90652101400386ff218e109c587472d8e5a02e43808319086610840f491870732476403c873724b62b248b382cb0536001c62d8c5f218e318c62880f500720654066808902de1cac39dc7c10e9d1cde14d800718ce197c6f78c848e5b02e41cc8007053631620b2d155055a45b205cc1650172484a2e8c073019e0b4c01c8088817305942e880b9000e31dc1498c9e8173327436486bd01720a4c1db42778f7e1f0c3b3876d0f02093413b83d58c7e0cda05ccc9d00fa001c38286c90d7a31c463580b9060a111439d9237076d02e603c81d722ea068c0c8917b193a001c37f8c6b18b234246288c55060a016c0e8803707aa022439687c30e6e02e428290c118f90f5600382cb059e0f54633473b80f232740038c6b0e2a316462f805b03a210943b48c5501da053c39d81e318fa14148dc473b800e327462c805b00f21bfc8ba8191040a1d843db873b017214142ee8c7c8ed3001c6338c6b0e0a1c0c90a8c5105f20b3c50a475781da053c0a145d1800e1744147829118dd1d263a48d9e8e6b01f40f18af48ba3327c0b245cd800e31ba199d1c31bb10cc635a86c700e21ce409d84c50aa1082607d802a83ff016c02e8cea82cb001c0b281ff18b60a4c68d41ff82ca001c19881ff02ca497c38286ff0e060ccc2e6820905260a3417a8dcb21820f4437f87011b5237442d48a07059a3582104c5cd07a20ccc0ff816524be) (ReplayFast.packedGroup 6 0x76c03d8dcb1fae3724832874512da1c32675cc6f22ee31aa673c04301b20b2c051920103660b3414c87b319c7359c5054cdf807a3166116830113670ed415a47458d2a0aac83343b5845a0c041da403d807a3e7c06a81230e8a393c4d98ead059e065401780890e5e3fe4528806302aa31624d9c9b31ff1336e528806a9903070c0c98031142126ce6408f0307323cfc0aa804b01aa26cc1658ca903221c940318035200a335606e84fd014532f622784988e4b03d40aa81c30e421cec392816e9953012c649c0dd013d26ce18081c301aa05544d9478f845600cc15a878f00c5320602c80d503860c0403b819302b603bc01880630e421c8c393873b0f6244ac3b0816f0242081c29685ad8b8e16b23a2c03d1f3e03541808c911d5a0b3c0ca874518f700e41158c71811248f415a4b1f80ee0b341158774807b048c01e8b1e98b30e6479f4b1f9ff210147568b1f1f8e076c21a839905323cfc72780e7005e033c167821b04460644044872f14a2018c0ac8c7a963f033c16781ed00ee08ac502c4290ee900f6091803d1ff1246622a84530da1140602682f10a02028a47bc2f112da23dc197891892db013417880a30cd625b24d9d1c518d649bc87082b50e4e0014031403d83b6360c6c08399140e3cfc781803d1c9e034c0a880310e8f018c8b88c6a8e3b0bc4386462b8496169e3b38778807b0c0414c8fc7201a0b34115803d056a1de43b3824d0c1e1ce480241238e8e048c649438387a23202118c1971935048e1c187470172048c5029025203a3ac47d084251ef606541188fcb019e07346cc83030b4e394401787b918e2284458f8f451e0e0584165839f072a03e40288385205604d409d854b037608e436883fb18b209c22d3ceb11f4210947bd8195136608c618180cf00720b4c58f41238e8e28147bd83831d62169c812862b1ca2048c80e422f81ce1482091c02f019e048c3b59161235a1ca403384a9045e3f2c38e808b09ce039c29085f1205612c4817422f805e033c8b0872900ce1dac38b91ad04520b4c126878508d213aa091c1d9039a0c0c13a827b001e08c411782291f961c74091918b1e0d1dc62338540824700bc06787710e421c8c39d912b02da05bc8ef8ca902453166300886b00551dc665f80668e3b06440cb8cbd1e0d18ae3b880cf060600e411482d304ea1dac8ca91ad0efe022419a81910846435a2d3d025075a3d1403a81cd01ea1c74728802f019e0c0c940815102b23c1c81585a704f645842f8872900ce12a42cd854f204e12bc81745a7819e0c0c0e6807501ea1c747289281005e28cc0ac902b045e08c431383bf0f4a40bc0c8862b19aa1d4c0b785a518b240b42d386b099ab2944661cae100cd1c7618182990e3a3f2a65ec0f921b928163a3822d06060e0c5028e99195f0b3c655c2b50ef2327e6b88c6e940b08b418183b505720ad41e882cf1d8d0e0e3a3838319251eae0aa8c6a870732443a387ab1ef6409472881cd07063e842128c711e0e1ee47a2804b204a3664181807b017228140b0902b203a327c13a8229197a3f2a64fc4250ede49ec2074a058f723d14812842501a60c0c5028275000a284403181910e5232ac38f82cb10e528163dc8f45204a1094069876f232a1d843bf820510e606441658caa87070c0c069838303b201d46cc80b9140e3c1c0778c9f046208bc1148fcb009a28140c88caf02be407481580d9198533461658ccb9416028a661c1d90be20efc1114cbf8c4e2b82657c03101de40940e68303141e1c84391873b232a44ac0b7827b024232a629686b10c5640ba64fcd9903b2281c783803101a60c0c519c05d04ea1dac8b087291951281e0258a32870740940e68d9901720eb47a2928102a23c1c02581af140e0e0c013836f076e1ba425347ab8e8e0c0c648822d193e32bc72f8faf0f7228ac6378f5b1e3a1dac8b091ed0e520ad41668fdf0096377c03d80b90f56058483b9055197b03e41cf8395070a04ec2a586d10472116c01547ab81ba1eaa658c2b923da1e2a657c22d060631bc3b5876f23da49ec15c83d11ee210940e3840e995703e48a0814c993f08b403b830300ba327c72f8f8d01a631bc3b5916123da1ca415a82cb23523c74077803119531c4c6818066994b112c24f4c9f81720364116830318de1dac8f682b9056a0f4416582cd1eea0134051809f0366348c5054c9b81de1cda649d0451f02405c647c30b190b0f441168c8185720ed63bc8d7104e90eb61d686c307691d1e7bc90031fda3fc41e8830b039a1d1c75682cf056e31f68e5877a8e8f3de480181cd1fda0c2c1e88ff11922393c3a38f9f084a102c3c591ed0572003c932819101ba1e723a3cf790e8e3cfc0ec81cd07a2320463e81af1e0531f67bc83d1039a1d1c79f81d918fa320606c830b04361e74211877b24f6102a63ec0311ef203bc06c87471e7e076406981cd06160f440c8816d24ca1d4c2118a510446018c0af8c7b8be240223d5c0590f551d560ea875482cb01740b2400980f200223bac3010ee92c7e03991c089cb01cc2724add80ba4572198c04506611f0e1818adc8e6f0c2c39b47c180ee493a3dfc3052509136e03c84da8f7b076c15547bb8e0243ea3abc1c50ead1ee60e292168f0b01cc3c247b7861247ba3d9cb1f0171019e02c806680c70164031406980b201a2032c05900c9))))) (q (q (q (ReplayFast.packedGroup 6 0x26823bac3030eea32bc06a83991d1e0b3c0ca8c7b05323ce23bac22d06060174632802d157a03d403a80d51c460b3c0ca87750569319611680d5060625b471189a1045a0c0c16682b504ee3b3a4b6c0d5032a0b3c638477d807a0c0c1da812312da3dec74c8f71045a0b3c06781db18ca3904073877c98cb0a646328f75032231ea4b6c03d076a048c17b8eb11f4225b47288d331a6234d621a81db02b227b48154d3392da39440678d0d1a630e647a24d0d805e1d1a4b6c0cf06060a646328fcb032208a4169803901121cbc39987671ae21c7c12685cf066e18fc817403d9ef200f47f643b58246324456f83b51fe2405c72a896d1f4a31640688d0d0e89346e03a8cdf81ea337a686c0dd005a00d482384fd01460b2c3db8d058c4e430a66fc3090f2308b402e80630e4246543878791181d31660aa8a0787323d2a4b6d0171b660e644b68f4b1e1a0544018904d0612281c507cd1d00d1281e06c84a9095e12c4823904b09fa17c429047458612347403143b599222b7c09183b51fda366472887451e0e0e647a2896d0f723e824b6c1db140d1d160188f7b01a60e647a281510e8d0ed606e8cdf1922048c50783b51c820e643dc8f2e876b037450780d519be324456f8123076a1d141cc8c5902aa3d8c1cc804b01ba3414165809f014606d44b64d05845a0c0415a87b719ce1de4313864714a2019c86180351eb931661cc804b01aa037457082cb014613f427f8c591eba3d8c68d928c98b3012c57082cb013e064406a8c591a624202667c03500c5316602582cb013e06d406a8d1b251a37c43864ae181aa08b418082b50f6e1de43138a5115c201aa3a2cd050e8a013406e822d0602343462c82cb014613f44388cce9a6300d439280629a5f34740334d29870a153c09d802504e2186c3864d21889e125268ec7630e41346e116830110e13466369870c9a1b28ac7924d0582b605541cc8ede941f337c116830119222b7c09182f71a4639047b881db086a086c50381911dd20e640188f2f02a203b43c78a0f0e421c8c8d5912b0572477c08f4ce3860618a434a90ef0b9d337e01e8f7899a31ec48c24ccb8c1e09324d6c02504e119f6093825300550f4e29f8120876b0374091803d05ee0f4c1da8c7515be012c06a81c3045a017418080770cfa487493782b5059623de04f80a3036a282a33ecc7515be012c4d68e4b11ee06d4668822d0cf926b611682cd0cfb1edc67386270d2619f473487b3864e1a3a1dac04b053226b40da8299060208b41da82b505960b343d98ce3014526b64d69200940b17ac25c85d7093e11642e0477583861dec8f691370ec2498c0b782070b4a171c2ef8e6503d2175a1e9c3d301ae38c4502839919d638ea1e9c22d06020f4c1da82b5059a1dd47188a05829e32ba3bac2991dfe053c50243d383da08b418083b5056a0ae416582cd07a6233c725804d013e06e41ff837912110bde01e822d00ee048c20282f701a61dd468280e71995336e031802f1d7d1d8e116876299971dd417b803d0246076c116877d19963afc0ed84350732088c74781590be23b32665c22d03b61df4654cebf073233ac7474c5981a608b418087b7056a339c3bc864719b51df6069830100ee0b3c017877c8eeb1dd47d380dd0eea048c01e82f71952337c77a83991e6a05647d9804b1a8e034c0038c59036a332c11682cb013a339c34984b90a4531660258d4701a6001c1168301013e23dc1658f9b056a00cc62c4cdf82a23cd41cc8fa699531dd401e812313b73e9c1cc8ceb1e6923de65482f185e2276a3bac2f701a600f411680770246076c06c88f71a1a337c06c81db01a6001c1168f1302a2057c7a88dc920c626cc7eb871903b6013417780d900ee108c3ba870d0596028c3378cef0299344e11c82709a23019c687d16b18dd343606c81db086a088c10d81af1a070e64681815102be17c47af4d039dbe05642f88f20940b0e6479c48f783b623dc5024ccf81a6283c03180351e3d2816003822d060237245038a051e251e3e0698301059a1e3a47bc0d903b608b41808435043606bc3a2887101b223dc10d81b3035e001c5078ccf0e191d1611683010e8a0b3477f8a05941e21c63908763a32a09d23a2c0d3045a0c043c782b51dfe1de45288a0e85ef00f41168077024610143a282f71d420b3c0678a0485ef0bdc067887085ef08b403b840505ee340c71142f7880a037c90482f68e8b1d146488e468e8b1d1409181db0ec62b7c63a8a071c62395c06c81db086a088c2f88e6302a632be1cc8e3a8e8b00f465780cf0e8a21c6711887105323afa684c4ff014532be01e81230e8a32ba682cea11a070b3c5024caf845a0c046818caf1c45340e202887105323afc167822d00ee2812438c22d060221c465542f7845a10a403b8b1f0eea0b3c75242f385ee1c2c17949ad81ae012c050867305ea0ff406b804b014201c44d6813f01fe33fe262912099bf46a40d782cb0eea108c10d4745807a1d1466f8e4699cf0c048fe82b499bf337c4d98f9a99bf0a647d349b3845a0c0416689b298b309dc7db4745807a048c3a28c591cad0bbe02680d905de06cc04f4c5981b210d462c82cb059a392c026809f036631d456f80d911ee1c323a2ccdf02460b3416592010366339c3a24cf3804a0532677c02502060e2c138496d99fe33f4505474581b2) (q (ReplayFast.packedGroup 6 0x33ac4d24751904e34e46a281e50ea134e66a2807b157a0c64184807700ba33ac06391a303d23d8418c850924623d9255ec1c303963cd2413c8271a89289621083f51449209e0ed875186321e1a059c03d01d200f405985ad81ee390219fc43f1f0503de14d8f8281670adc184822d00ee017401e80b3067e346c4138abd1cbe391c1e887370ea20ae407b82070ef647b489b92630b5a05c255ec3090e8a0a5c14d8fd6934b0a5c79c482781060c241168191032a268c7238faf008a0f4415c8779237a1d9c4068f35134a0a5c09a8f9b06ea00e4168824a867f0c24116833f104e245e1c18e5e904f0c243a28c8f104d0cfe184822d03222af472f83d105721de43bd91bd24f6203463890d51c7502ce15b8309045a01dc02e80b3067e346c69c8e5f1c8e0f4448b8751057238ec103877b23da177c89b926302e216942e390e71cc934e615b803d157b323c6a0433f81660adc184822d067e397c71183d10e6e245c15c80ef1c761dec71881d924f606bc638821a867f0adc184822d067e24461c18ec6867f02cc15b803d05360cfc55e8910867f00f414d80b3056e0cfc55ec1af067b4154116873701de3c4a059c03d01660adc19e8d3918ea388c55e8d4985d60bb43864d399a72351614d8ebe9a830a6c82a4d39845a0c240c8920119570b2c6554d33868e480219ec33d03220adc184822d1222397c71183d100f60ae43bc91bd101a157c71d4911856e0c24116803d12223b1c1e882b90ef246f44068e8f03b2435c06387cf087a0fa2488c309045a480416582b50ef246f41a390d7053641544068f50867b064401e833f067a397c71183d1157a0bac1f48910867b0cf44d18d31808a22ca19ec1910679346e0e681c31f5d2af60c89201013e391c02581931c610cfe01e833f0a03031410d433d867a480219fc33f087e3afc9008e56856f00f47bc8fed011e393c2808ead056e0c6455e8d331a3603a4186900f019600bc6984d3388663fe2698c0630e4646b404482cb1a5f1a7c1ac4d1b807a3fb404785011d5a0adc7bc8d1b1c9d34a6065802f00c5346e55e80cb0e8a3f1c14a8ff8957b06440ca8f9f01ca2af262cc30d239d0ade0478e4f0a023ab40658fed1ef2400c15b8c58995f0394291879d8d421c3215bcf791fda023c72785011d5a032c017803d00c606547cf80e50322400c0e683d10616032c02c80750e421cec8d587890f620ae415b800f059605cc2d2879d18e20d6434f900f0a12402c0ee85ef044131c62118c768f3b0c6c80785092182402a280c03d01b601ec0478e4f1ef2360c7f68d810f3a3e7c0688c7118b2400c18c8caf006600d40188fc7200a3c0c91d850119bf06d43864caf81a2018c3908cb9195e333e0f280c698b3316439080630006001439b4c5987a20c2c39d91ab18b2003c15c4c7181b606440c98f030096027c17582ed18e132be3d58f3e98e3360c6c0870c8f3b1e747fc4ae18cd61c323cecae100f63fb47bc803d0f3a06bc78180ef18e21cdc8018c7b8632076c57a4c718456319614a8fc698b30f440e6816c95c306443cec03d01b63de47f6808f0f3a400c55ec4371457076c10d479d9c9e48ec7e3803301b60c2c1e8879d0ef229440348ff901b610fc80684af200a319c10d4a2586d643a2047c08f1ff1281e18c81e915e926ce0f482aa8b4f08ac15a85a70499268609b813f01fa0e22047c29b007b023c01e903a92db07941554929829a009c24f4775840e022c392d1ad0eb900f6047803d20390ed6017819514210bde18186290d2a19fa091c7410e5d00f60478f83007a08b41818123059e023c17b819512da1dd401d8e570e72416a091c08f1f06023c75f82f7007a023c0918c911cae0ed40ad815512523c4a1dac3b50e4a24a67a887a583ca462a3c8cc3d040d1c9606e83b50096035457082cb013e028c0c884fd0e4a333c82d478f89fa416a1daca2b1e2509de8448509210d023e09183b5011e3fc47c090171d7201d413b8fa5019a1e3c72a8c59005e0e6466f8f4a8f1f3ae47f883091f023e940ca80cd0e8a0a647e8474585a231ea13bd017045a3e041848eb91b6636d421a82771caa032c01787451e1a0e647a58d1b02b2412c3d2819103621dd416582d11fa201446949047209a1df618484af1a5d1d163a28151140d1dd601780cb18e11d1601780cb0e8909de21a81db202e3ae406f829904463f4417982d10e7217c413b83d5897647ca13bd04b208e3c342ac853f1449023e1da8123007a0c0c3be80d5011e3dec74c822d059e0ad43bc8a5107323cbc13b8e41005e0554031427781aa3dec11683031d320b3c15a82991eea00e413b8f92811f023c1ea83990f723d121eac303045a0f54017896c87ab28ac74283991d1e05543c78ea5070a0c0c06a80751d1e03d41ea80351d9228ac74281550f1e3a945708ecf05961dd40c8872500d612a48b9477580a204d409f80250a9e09c47668485096224a21eac1550f21023e06a808f1d6239440ca829907aa00e47e543d586060a648178fcb04520b4c044872f0e661d9c6b8871f049a0f542e7408f8eea319404789a1195d023e632802d045a0354181814f02ae26847118e311cc60b3c0ca8c7b00760ad47258e6124de0e142a787330276023c01384e7097e12524d0c9a1032a00ec06a82cf045a0c0c15a926f0e6613ac04749a19366) (ReplayFast.packedGroup 6 0x3dd2632c0e502a2057c7c18f2f056e3e3a3c3c03d01ca023c632878710e30c640ed8cb08f0f00f4054808f01ee1e1c6328871191e4152438c30918fa07646478f5b02b241dc2f8821f032206bc4384c7d81ca0c2410d8191035e323c4384c7198fa0ae2632c309045a10dc21f8c7120a91e1e0728c65134a07643c38d03863210dc658ca2504351e1e63289a503b20394116805d20aa281465887871a893196072843f18ca076c68182229aa335440a8815f1ebd354676f81591e41319621f80e5061208b402e8d75043635440c8807b052a31926bac22d038207640ee8d7501de05440af8f5b1ebe1cdc2f88191043d35d6184822d00ba01dc78e8edf1aea3c8a6a8caf519630394062831b0436088c0c885f10bde32c4077815f0e6e41da658cf1d1e4e3c8c0e68509016526964d28f50940b08b41848c70934b05447894871852a354219ec0f502a21cdc78e40f7811e08b4054803d067a03dc7208e470f1e395c720830910e2070c6478e5f073238ec0ab8e63134a10cc73380e918ea2b7c184822d00ee34245028add0c5232547344a0598ea2b7c64a8e690a1239940f48a04992b0c64074869f141e0d624d2c9a51c4521c602580511c463604725478f9c8e38c43c7814f192a21c207bc08f007a03dc0708d31052e0c2414d8cb101c2233a6c1cf131f4e05748314d81832a1d12658c9a31b010cf60478309045a02a401e80e5067a0f547208cb11b060c24116805d00ee07040ed81d903ba397c71d8e651aeb0f443aac0f50eaa1da219ec0e5045a0cf47208e311aea0644438843703b6088c2f88e6302a632526bace5701ca10fc6aa821f1c7617c4344c1531cc50cf607b868903220a6c6ba833c8d13039414d8d8b0436087c0ed8d6300861a240504d8b886e34cc6b14d83843606440d78e230e8a392c14a8e56996310dc72f8c7187a232c46384d819d7e1d147eb4d7385363902632cc651aa33b1c3a28fde98cb1cdc6a880ef0e8a3a12047c0a91b02360c0478e4f18ca3e7c0b081551ff2402479f8d498972127c69cc395073e116e22d8ca988b21b42632c08f1c9e360c6c080a9007a31940658ead195232ac7814c659ff200f4054808f1c9e32a478180e5087e34e47568d730322319480181db073235241114c6586161d146324d73887e039410f8d551a9317c479f8159201134e66c18d81195735248d44ca981ca05440af8ff91e7e402415bc43f0497076438c416b87fe0e22059c07706160f440b540a9807a0adc05980c9015a02a46cc8d9b0496394406880cb1f423ac46548f7b19563f2c14a901c995701ec63d8caa99d745ac2e74cab845240944068f45203a07647838d9b1b3210fc6aa8223036617c4386902b1a12013c81385590a7e2512406c80d22ee09d2125c03d0ec602a605980ab01920adc01e8d39000e034406580a91a463dc474c824b1dd232a602591a91a12283e175870c8497001c1258f2f1f0607646918d55036633aa125c0ed18de45dc0a140a9816634e406580ad056e02a46428ca91d8d02a60598d3901a202b406482b7007a02a41258d731f4e012c6848d47000e0a547cd803319be283a125c0a9009602cc69c80d1000e0adc11680ad019200f44ed8faf1a8e0f4468482b90ef246f43b3880d1e6a03e466f804b2476027c09a8f9b05960dd4019824a93b708b465591a8815302cc69c82b7007a02a40688d8b13b5283e18c8fb7141e319e03d84af1f62319c57a4d8b8632076c03d8af48ea3246424a40a9816634e406882b7045a02a4056805d0ea23ebc77a83d101de00c46c54751816634e405480ad056e00f43a88f1301de00c46c690549b1f10f43864751819202b4003875103b235540d98c851bbe33ae3868d09003205323a8c0ad015233ac07780311b1a1d44056907b1b1e00740279075095e01a43909195256e303a6c7cddf000e03246848d8f03661c326c7c0ad0192027c05082cb09fa169c30790749b1b08b402e83d11b170ae43bc8a511ae200540348c0f089612a431384a299d733ac76f4d39807a34e42d64d73886e35da69cc0b3056e00f469c8d729afb12e42524d7783b64782684c2ed1a1134e66be8d39053635dc6c3cebf019a3e9a6bbc29b063210dc0ed8d77144a435a6becd3901920a6c03d8319199e35de6758f509aeb10dc0ed8319144935ce15b80b3015a00f46b9822d122d35ce14d9055045a02b41c14c77a4f631da6b1d055045a35126b0c29b10e3397c64d8e308f1f38c40c98e46816700f4059878f10e240747bd83991e8a0a547e58d5f80661d1a438c0b3203a02cc15b878f007a21c48124d5b832206547d08d1d81ca3552438c30f052a3f2c1148871247d336e1b183888f1f02cc01e8e510ec70a6c80e40b3856e00f4059878f1a3a0c243b1872119b5347614a83091a3a48fc031802f1d491e3e687923f00c601ac01680350062356c06d8fd705d21e3c0514d5b89520a547f08eff1fca113c2588fe30a9e13f424a4d5988721c326abd253011535166a28ebe9aab07646ad4d519d4a08c477f4d4584623c4a3a8c2951fbd02ce15b803d01661d442d64d418a121a7c7ca475181d21d4469ccceb192b38ec1cc8e56934b06543a282951c95209e8de8c6a8ea31d444138309053626940ca8fa6904f0c2421b829b104e435c0c889a58e8a0a5c7eb482783b610dc1848c950e8a))) (q (ReplayFast.packedGroup 6 0xdac1f24dc3813a06fa503ca07089136f62fb86129b7314ac2b285429b6b0d1c2244db184ba0e226d6c6e7222504fe07d8186827304fc00c81389b531b9c37a4da58aa2367e365861c9b3b14c48904d9b8a6215426ccc0dd0a49364e22b84a089370f2437e44938926007424d4d8d8d8a1c326c5c0dd0145361e22884949b071bd46c0c6bf0c3d35de29885529aeb0d948744d738a62155a6b1c09d02fe06f26b0c3530d45356e2bd86f09aab12142ac4d4587ee09941c844538d96187c30e805508a612526a0c3f70e1934d61b1838c9a63122c3114d238b8616f268dc64b0ddd340e2b4854299cf085c2214cdf8b121bc2658c17f0b7932be1ad837a9957180c0154ca986a6112264dc31f084132562a18c8f8d4e1bc2642c2010bd131d6097855698e3180c300802a98cf14c42dd4c6587e61c3255ec51109c128ce36f86f0941f085410780c6940b04c41c749db823a067a4d2c5690de126861328388922f101421449118642233e11a82c290e301e403b87548f6f1b6c378478f868e11023b4c1ed088906760fe819c8ec7147406347558bf2199a3a2c52d0b611cde03c85070f611c9622784b5093d1c6602780a08d130664044440b860a109420545ad806a034c25780668b4f0c14212921d0e5a102a1cfc04301410e0e18d869f0d150ade0ef8101030d092e3398502847316d4622423181121c9410340f78da208e4015860104e102ce21281c7142102a60e88142811f03ec0eb81a3030d0186166822b19cd00f601e80a900c23fb43b18e51011e3e840b08155203a40ac7a28d9b1b323522047d01d0ec6394404780b31b3636640658cab1d6102ce04780e50ec639447bd8d9b1b3202cc758802f01ee3d141cc8d551ab640940d8830f052a3f2c11482750ed645848d687290116019c27384a9195d03de3b18e511ef6023c0598eb1005e01d407a80f7046234d48124231861e28ca07bc229052a3f2a059c43f01ca01d48d481af1aee0ba46aa90251f963d141878229006603d4519408f8ec63944783815102be3d1481580e5056d0186054803d011e02cc06480f701a2018406582311d423e9c125804b1a12351c0038309052a3edc7cd8cdf013e028416584fd0b4e183c7d8424b800e1d1477a815f1f66351c6a4423184623e0c118800704963afc19fd1a9035e012c17682eb05d2268419ec6d70e19092e11889a503b20cf482a824b140a1c6219ec1d91a05092e789815f20c508c621f82311d320cf4774815102be3cbc1258f8e846310fc184822d04620cf419f8e8f0732244219fc0f502b23b342f88223043e076c0c887371d8d0cf618489da846308b411881d9044617c41848399190a3c740af9076846335442f88223043e076c0c8833d1dbe326c7ad40f7807a16b407b80b3011e02a401e8231067e395c05980c91a610cfe064829b1c8e0334711804b1a120a6c63a8adf19be3424507809e846308b43c7829b046213146c14231819201c40218d8681ef08c407b83d51cad08c607b8f8301ee02cc064808f015200f419f823103b2340c72b88cf1ac50cfe2f8833f086e076c111433f9cae436c0218d6281ef023c184822d007a35cc07b83990536245a07bc0b301560324047822d015200f421f80f707aa21c41cf40f7887e0e0c19f85f10446087c0ed80f6867f0a6c344833e873f0c241168e5f07a231c20a4c55b02910e0e14d8e3a867f0a6c7184231a0c63c4c0a98f5081ef06446b040b3815203dc003833f0166348c7b8816102aa3e0c7c78d491e5d02ce19f80f7011e02a401e823101660e0c3d2839e8e6707940a6439f800e0c241168077157a1ccc0b081551ebe33f47a88f6108663d8c3aa8add0c520e7a3aaccfd0a120e7e1cf8f648e672af40038309045a01dc6a38f351f6a3e9c0ac84331f663edc1cf8fb90a1218a456e439f89720c64074869f06b2148c16586730f6e325431390c30a050e0e93681e918ca3cd40ac8fb30bd64452059c03d0152023c07b833f0462001c184805d00ee346c3b480b303d60e0c0b08c8f20ee415483c91a31bbe142483e84b9094a127c1cf83950c6a32a21c1c309045a0e0c7d745d78066019a059d18b1a3603a4184822d00ba175c1e880b3057249bc399875502c205547af8f610a123d9418d869f15ea12e403d85231d1e139c017819501151d561e88309045a017403b8f350eaa3ed23b4c33f1a3600f4054808f01ee08c463381e70bae1da40aa81e702c23d7c116830907a20ae43bc8d711961319e8c58d1b0bae1da4632c16102aa3d7c2f585da8ed308b418483d11e6a03d40ac87691f66169492a47878c6a18e436845d79f5e05547ad42318e8a31941cc8309045a01743c383d105721de452885d7018a3504077815b006208c439b8fb71d42064463380669a8308b4184878707a20ae43bc8d711dea05847908cb1981e12e463ec6270949175e68d878701660f44074874518fa056c0af82311f663a842eb807b1f6a031c284831b1f7131f63a28ef502c23c8425c89288baf17ac93585d701d616943b44c659e26056c7d347879e3a056c7d747458e8a3cd40ad8ede8e8b05440aa8ef4867f03dc0478309015200f43c38c651dd20cfc3a280e503b607640ee8f8d1e5e3e440ac8c7d1f1e35042f8876c8e8b1d147c14c7d8612017403b81d123451d16072821b032206bc14a8e990e8a) (q (ReplayFast.packedGroup 6 0x60c0634ad5a4562b5253ec31f03c2031a53cca790eaa29f28e9c543239b1abc1bd49a9a45626a28e4c3210d19295e8e4844487af2acc33386ad0bf20f5c52b51cb8af615f448651c983ae0872118c0cd046119f6131867c99df03e46774775819a1dd27dbc4691f6d398e02e8e62942b034450a51c786164aaa406c30f10190cc607183308f87034c3e1516580f64592046c039011905260e9814896c719045b14689806e1a226b1c3f51ac532060ad8c808f830c2c3e047bf81aa1efa26dc50709b5470e07387bca2a3078c8a8513f83c644fa882c037220947060ec814ca08b04048224dbd8c7e36f2756c0dd1d5935161e28d449a130374684475780b61d5a3c2c0cb0f0946361b2918c8b6b078c2da4c55863e3152135c3fd04d508e60f1823898970c7462551a9a35246cc05151bf809a09c28ddd0f709c214c42288556a37343dc270802908ba32c416351b78d5616c28dac17f0b7d46ce00e84e0a3631c2c8d7c17f0b7a1b3c87451a9817e0b0c01484e0a34f0c8406351a58bf6199a8d1c10d06f946860bf9158a33b0dac1d7519982363c728cbc6e50ded46462ca85510d821bd28c6c3f107c946260aa9288a30b1b3c1d95183a2e201928bec15b006202ca8bdc36507e20f9a8bcc0dd014945de16688729ee70c843454ea388da394274dd09b133d1f9e74d8ea31ee51f5e3f387d70ad21f628bac6e10dbe311a8b6c64d0c8e19446174b65979211b45ca4b5b8c7e19343258b6496b32d745ad8b589c3f00bc70f45b5821216d28b2c0d70555458e2629026a2bb08a41878274873f035c1cf4985808a08924c0c97f130a11b44c051598a6216f28aac1e3027d317e11d8c5e9c3f032c70f8062a2a7076406c91e0a2a316dc2ec4e15806238528a6c56b0ae215dc5dd51478dba1bba8a1c52d0a8145062de8cf68eeb00dc3ba513f8b6e062262ac3d918a944ee36b86d30b313a6e0cc81931d3544ce27990b91aee1252896c32f085544a614a861ea24b07145084791838a03443c851058332033404551018e821d4a3bac1990ee9048e01b80cd024543fe3658556a1f7367c2ab479182aa1e44031408d85a6023287cc6691f7143be1148274a1d707f42f45011845a2b727b4d0111ed21ee48284c0f8612303a009c01315bd439e3c8923ea1bf1aa41bd50dd8bfe187a86bc02f233d43563ce82a48247066409150d39b5a168282dc22920b543361fa84209ccf072c73350cb848e185a091c08b0246048283ac3f520e94326334861ca18f11c485ec7650e4542b61fc834f089142ae338870ca13f4a0c19b50819cb2055c71c507d829e38e283dd07b02aa056c76e507b9de20544798507982aa3eaa6d6c3c31b59370e2008dc2a0eb05fc0dc506587e21c32205c1c70815416e1818adca09b1b2c3678240a08f0fcc1f3504583be0532817c2290622173a816c5510275409e02180d700e1155600e8023005242742aa502581de065c0b745b58b6a44c280ec3f50e19403e02d81d32439403622f86d0a01716dc87b5009837e03ec8985005877e110a6e5c14d076d271e1f78dca91d7401480488eb0236271a804c115023a24ea802c905132e045c53c5003810e06827f8c70107de1c327f6c59522413f962358fe18bf218427efc6131faf1a943774fd18a6217bc2f885bd011e35da3d9c1db1c350d363d9834c9f971c2c7e3c1bb0372012c0514fb98bfe18727dbc6431f6b17dc3084d878c3e187402a8d869f6319e42fd86609f5f11e4244802a9f4b3fac7fc865f200109ae03d807f0ce209ac17d4fa180f601fc1a38f9f84ba0bca675cceb00cd3e6e8108ec3059e41027cac1171e393abe1698eae9f27020403e85be876b070c1da4f918dca444a7c6c7db0b8a1f727c1c5830fc53e0623686109ef719a43864f7984ca187a7bacef11dce065473f4f61810201f4294852d0b82205a7adc5910aa13d0e13082f29e6b0fe403d807f069e3b7a793c3fb00f601f479347a18a0e1a043d6921c899b132426687a09e5f17e43094eef855a3b3e03f8ecf1e5e06540cb8eee9e5f3b3c03d807f1cf6064c74e4f27842e06ea792c57b19293c8e26786609d8f15f47634ee5810201f47724f1f9e3e3c8c3e6811d0fad3c8e08b811510653c7e3e487ed02361fda78ec52b0ad6150a783c5f9055a3c0e26786669dff14b42be811b0a853bd603d807d03753b9629885c09d930ff47644edf8cda0be2767c07b00fe01f474a8f6d03323b92764c25d05f5350636c8d409b6b0fe46da4ec78a5a150a751c1971d453afe8b881429d73013c051423d847a08fc3684ead9b1610040504ea58bb602f42924e6981d21492733c0f51a79399603c85050f61398e18781d5239d398606d82df0145397e18a82dd1caf08d41604e55808e01c25b1c64f0c962d8a5adc6450c9219045ad4e518bf21852727ce1b018e01f48744e4b865e109a723ce8702b239c2720c5a909a938c6028813a9c470a3c7a14e1fa4a602221e9c03f07a5386e03f831f018d385606980628e7f12b429f873f00c9383e07680f51ce51cfe39f81209c17041c89847138e261c8a69ec05b1a79380e11582d1248918163028e018dd21b426f9c0bf0d1921b6180833510da49126f8c30104560b3415a4ded86c60ffc1c54de987c6316a6f0c08709e1377621083e114490bb61768dd581b6028a6e5c4131b8b) (ReplayFast.packedGroup 6 0xd2408e84c71436493c3808b970da60dac37384e1145b11748064a1b943628fc23685450a5628b21a4c6eb023a064494f92a1010e13bc2368348a5434a245c5529f823a286c51f846d0a8e15a4516529b898e380c4ff462b9c0618aa535c24321b918ae31582e114d54a461f78d18a51714a40b185bc94d729ac08e8b91010e276c0b1928a94d7131c535528f9b0230725c8cb912513091c1be4a6b948629ac50f462b8c56380e63284e094d711b42754085810a1d52315c2e1098e4a241e68a6b14e20216236915f061a13bc7518087010a08ac3158e0294d7131c53552898eaa29ae53589fd249f021c2764a6d94da46cc8d4924ea4b716f435c870ca49f0fd40bf9238a4470fbc1b5841307cd482e374919ca3ab043464a4aa385c213840148a5794ae0b0a16cc08705b129b601384e093ff27fc5518a6d08da021c2774af1809a02824eed22319290b861708af113ba0fcc8ea51fd823a29e28fbc16313b547561a582f505f2097c06e80a0a39b1bc435386f32136150430789e89df7117c30449dd85c2277415e84e1004e117c6c380811f5e1874312845f04da00aa776c24306f12d0e7768efb032a3a3256ac539030a16f24e8c56913a129e68e6854493bb0aa42638ad507e61c0468c89dc93eb158c6d449dd94f20aa41708af1098e27743aa89f5168627cc5cb8bf7023a11b4295854496874a242b4857f0a2e2d0a4fac75513ea047464a8b9708da151a4eeca7915e2020426389dd23ee47f42b185f301ce47528fed1fd023a279c51989d0a3fb32545f78f258a56150a4eec349055227749448beba49e306a1a4cc3317d60d244f249dd85523c944ee51f7a51e4a42792d1f718363c945f749dda3fa27728fbc11d192929e61f987011a32131c17082a914f2496c8fb8aa3151a29b490592978a564a562368540a527115c27052918b7a1b3c823528f85c20f8c945c5bd08ba1382944c57b0ad22f943aa8be095e305fc57849ab935e11ac4d5528784c20bd2942c41f07c90b8617083f309ee0d2c17c528389e649fe2a885330a6233da93ec96f0aea2da28f4c3f923d149ee28685a0a4f304a4015527783ee17a2934c08124d200aa104c0810aa2154c2288208a4eb0074934c45124d149ce2468c74a4e30efc1d6526f85c60b7c14e5269826a155a933c02719ed49860f08420a4b72ac43aa8aa6a4b315a42bd8be0a4af04342a152558b0625c2287c50f018d494e1548754a4a31b7c5f8524f8aca2fba170c2e121e9490668c8c4ca47304ec0de5237804e007409d52358c3a48ce22f8cf6a463039c0dd52278a562f6a906c11d188146de8db866698cb117c9064a57862a295a11fc23f18c9488e2bd856917c9487e2418fb8a42f118430e521583be04040c4521381ce149a907c5c50bc94836228861c93a715a44e9520b8ad22a328fec7550cce279c3528d5aa3eb192c37951e7a1be1bba8eec48323c5475e0fe81a0a39317dc31f86109ac70d1c8eb4d0387e61c0438642dd854a0b7415148f1823a046c4784c398afa477254dc1fd0bc90d262958d0285c30b8404084dd013a2a6c1a48401037a16f429c8c3905fa08d4028802a98730c54164801b02750d2626e817d02f202742008c3906920bf261cc08118710d261a48d96987308d4571c25f00552a6e04e840109ba02040bf82bd1ac606ec2de80ff0d9e411c0158c7b00a20bf21ebc0c504450b861eb85bd0d721b2c54d82e0957715bc51942e1979e1bfc15484c70e1a0b845718aba95370f5c57891f10b7a14e436586c10d72137404084c723ce47f454d91c923ea0aa431e8755187230c433c866495371374040920b153600ac11a8ae2a4170aa426385110eaa2fc44f48f251839482611a8622a40b1bb4901c6df152547f637f82a9098e1c341708ae323ef1d5455451f59536319401551e9868e0bf28f3cab309ba479c285849ea3cf2fe461189f51e4b04746dc4d03823a340a6c0c11d1e49319611a861e95e316f435c86ff18c92bae2b48a329537123c4d4c26d0c450f5e1eb89a88b731ab41bd43d787ae2a6c26382a902c62bc42dc4ae389e6188a2dcc6ff0e1a0b842dc816309ba0aa42638ae30eaa2bac6c082a902c62b8c8f38081098e08f4015810723d21b428f7c9f7023a2f42578c6d515c61d54575d22b15d52b8e9158af087af058c37f82a9098e2a6c1eb86d50e1a0b840b184c715c60f5a572c1d7018d2a6e040851323a92a66121837c935326a437f8a9b15321b5438682e115c713cc3124a99898e0aa40b18a9915c648ac5724ae38eaa48ac57151e98bea199a8f2c11d06f9478e1308624a3af098417e4a7d83fa066a4d4ca9b135229f256acbcf15771d545e24a7d82c60aa456a8a8293532a6c8f391e309ba26a424f48e18402238252bc3210d4526a6279808123ca29f437f8a57044247a44d486d50e1a0b8431249a982c60aa426383d723ae12e455d91ef135147c611d831d059147a637391e8957726a4915811d1b722aea8f7c11d03fa3bda8f4c4b90de9295e8f2834707f2295a8f3c01b00320b240628186a3cb02fc05e82c9004a061a8f1c0fb027947862bc857b0aca2d1a8eec5790aca24828edc59b0de947662b78934a3af15ec2b2922b15b508860eb8220953713dc26e808107e6061415e91d5005603a412f82fc89cb14242724a9995321d5454d51d58576)))) (q (q (ReplayFast.packedGroup 6 0x19b468151d588a213828e6c5a10aa146c61a1829c9ab71b5c33589bf1ab633da8d7c6e90c0e1b4286fc24714a5407602580db013d403662f83e49d3743a41f3831f0585356e014845d003a009c9344caf8dbe2f7a655c5510aae158c632c10d171530860fe842a978b14c42a88d7708a2014c24b4b918c06095430f4b8ba1be1bc2554c6691c052a2630182590c3d290e521850d164d296e2308e509487021429891a115aa290a482c90521462a22521d27509c128fe2b185509437043465749ff8ac6154a4fec53113f701544f5c0510aad27963348c6493c71b4c380836b0dce1b424e1c9c30585277e84a8baa93bb0dac1f649db976e2ef44e8d0951759273e296852b17b9270e3019208930f2acc5268c4d130e308a4dfc701203926f602a8498936f058c15490e8935f1b7437849ab88ce26662bc9142932f0a1490549878af625e6123909a91cb15a45f448df82363252355c5c517e1151623685448b7316e43304085810a43d21a4c2471e5d0b8608b890e810b0b84336866b0d5602144e6808505c219ac2638349249e2de21a4c66d14510216170866b0cd219b426386ab010a0d244f28999130e270c4df43498cd619a4336834913fe0474944811d14350d265c5924f147d0216263834911be403417086690cda19ac35588e5010a0d244e784c713a1239646f89eb0691237e1a4808505c219b433586ab11be19a433589bd048e0df408d88e491bf02141a482e10cd619a408e8b9086930b841a4897911bd0f061b589c708261b9c1e08c5f075d25e623684c709d5237e335866d143d0d26334866d148502161a482e10cda19ac35582e10cda131c1e686690cd625e44fe808513f51aae53691b08693131c170866b0cd229c48068aa885c30b8435588df06922b5404089cd07ea05fc31585bd0d9e0f9c18f82c30036296c4c6c41f018d237e46f808105c20d2456a86d509ba1c044ca84f30c3a1b2c36686bf04ce03da16dc42b131a0b6a4cac6250c3e123c65548df8692144446f498d83320df246fc2e106921aac46f498186a611024bdc56f14e5237e5418bcf14522f145de82471e5e394446f8bd50da614347f88b3b161212ac87548df8c9e143459d46ab869214441a4850d12f60b841a486ab09f2143446f89e3137227e42bc898121ba090c74d44f987ea2b540bf862b0b7a1b2c36787bb07ce188c27c848f0376296c3d949838d9a1eea46fc3490a22237a4bec36b11c31ba41d948df8d561b547f888df023a238458b8db91619238646f82e10692143426388e092f71b9c8ed48e191c2308c51e836b13b5238661c81fd023a066c945854291bf1aac36a8ff114be0d242868a9f1ab629923b4c5690afe2cf2355c3490a22265c3b4834905c2237c470897b17ca1aaa4bdc8e1098e4754470897d12f6091c4c186d31fe214344d58e509307020426389b11fe21ae48af85bd0cee4a824bdc70113124a444bd497d8e022674948898c91c32f944d791af13cd237e4cb876906920b8438088df11c21aac1fa92408d5726644c389f3048e1aac235850d136d23863808c3313ca0fd468c48df932e1da41a482e1098e27748ea84c711c2237c1238e5108d614341be88e38236238a46fc98312fa11ac2bc85470236237a470c99522be19dc351832911c210aa4eec701139e0fd468c8c3a939f36b44f349978ed20d241708997139e144456a89df07ea05fc31585bd0d9e0f9c18f82c30036296c3d981b9021a27724efc9df0af647324bec50d12f9273e4cb876906920b8428889ce97cb1c045f249cf898e30844e791d5a4a618aa4e7d1cd0ad215ec4e74c2195aa27a40bf862b0b7a1b3c92c83f507ce0c7c161801b14b61ecc8ea81b8932f1da4380899717ca26624cbc76906920b84263899697cb0fd40bf925a932f265c2fc866705524a7c315850d131d265e1b58ad5132e0fd40bf862b07ce0c7c20f82c31c9e006c52dc09324711da61a48a5b0ed22f946104d81848e4792610c511023a36b46108db917ed2f9608e8d81192a15a42888be48ed30b841a48a5b251e047426387690eaa0aa44e392a5251236b450952a586d604744ed8dad0a1a285c23585470af2144451d4769823a020495292a707de488c20981630306066c1a28768a54f36b458c52a586d6131c95289db823a0df41bd86ad0cce0aa416882cd13b6109c0b1840507d94a966d68a40a51f0d2452d811d251e1abe1be837b0d5e1aa42a2860f0ddd4a3e1a48a5b0a224a3a52dca5b15654a8e6d68ab0a543060c1a286a2a35f1b4c7f84aa38d9e0fb20c7c355031d296e8d78aa91546131c3aa82a9138e143452d929f8c9e3f928d7c4c71552457c33b86a30a220ca421581fd03ea240a6adc1fd0af217a2551cdad157125fe2b48a868deb165c37a4349954618ac1a4897f139927ae04384c709d925fe1a482e112fd274e02680a692ff131c5bc924f14510d26551862b05c20d248d7897f137e261c4e18e0313c9270e123846d138627cc355c6150d5617dc2a089eb0ac62f624e1c6150d56274c2a0497f9c0625fa4c0c9f113c61b746ad497f85c22a8c315834912fe131c4e1900d13d125fe263897f130213aa4e8d29f201a27448e6529f937a091c94491cd253714fc72851af92f2380c26389991322265c806c46d0eaa13bc1688ea28c570fd48d743499c060b84315929b098e) (q (ReplayFast.packedGroup 6 0x4b3a244c4890c41274623086249387046c1bd4983970e4b8c60148bb87ea13e695385da88f34a2c11b86a908f23a9427c447982fe0fd4334847911761b3c55485c0917743a41f3831f138511e6968866921923fb423c86cf0e8b13842e044f982fe13e42df46a98d521d1454a823714ea2bac5424745846e1aa43a28a81251629bc54e852d156222ec85747798b86178a3a2c6a9046e1de4541857b06d608dc94586a90e8a2a0a3bcc23714ee2bac54343738cd23fb44c1837106e63eba354d28b0d5230643bc89d1185215945ff49d18ef214b42a1810d25ca058c1b592ea8ef308dc5dd8bcd16ee133c4ef46a993a21aa200ac22b002a1de492246a9975e4be42bd8c8f0af6150423086f10d521b7460685ff1dd94be611b8bb6a5eb160c46f4baf846e2ebc5758bd693a34a2c4e892f50af64be41b5852d0a8604349758163249a42945fc52f986d615ec2968543021a4bac0b192f8a5d70fd497552f9a49a2dfa97ac36b184614b41fa8b87099e42940b190e90552199c35692f4a5ef19a486e52f587ea3a6c00d837b25e704349734b7b8ad22dea976c6690c49274697992ed046e2f3c26789d0a5e708dc5bc52f18ade2dca977c20108554bb611b8bbc8ee315e43b8474587ea14b43a2854302c60434975ce9b00364b9a3a2c74514e2133c55952e9a5a21eec74d801b0052125431052e7837206f406c80a2a5cb1d145cf84cf18994b8e29690a49387270c161801b00521252970c049054146de26791b69c031b542ff8e00a5bb2d5c60192dd0afe450a96fc2670c494b765c3846716ad4b6e30e92d98c06180495f52d78cde007404c848f229d4b4e2c48944a5a31b343018e9aa59f04ec96852a781824a9a93cc0bb0a4d478603e92c68ed31da48f09229128645345d54769a59e1da493c423f847e4afa967cba1177615cc59952cd80fa008474d527996aa159c5f35191a446104c0bb90fb829a0eb211bc2370916121438083f513c6147a7f6ce9b047e43a2481c5fb0cf2198a45dc5c5152108de1fa88bb046e464411b870107ea3694481851e94872a5c2e28a9292071c041fa8da50cde290c87d8503259e024c7f68526846f0dac9698237082604bc1fa83e700fa068c93c92d6846f08dc9698131259a2ae4097812907ea4b0496c86cf06e215442d0802b12062adc322849d155d240e55c890324094b6611b92d302622ae448183f5258204bc96c92790daa1c043db86d092074b544818577150d4b6636786cb07ea18843dd807d24814b5e3108443052a111296ac5890ade2402969c5570d960fd495692410c412a3e54790a312154b461fa925b07ce076c0dc524184ce4902967c66f07ea1b2c36785331a621eec0d4914ea59b0fd4334861d0c4a1b2c36686030c02155c3dd8129025e4b2e03e802aa593028c0df52c787ce0fa403f92b8a58b23e42b88a2ea58701f403f83e8a58302ec06082231de94afe1fa92b900564af60bd8e9aa5774aec2bb858b16794aee4918573128d4ae61b8837300554ab603e807b03794a962128fb2a4b706e40de80d90445493e2679094a29f33dc2814f7b84ce1882655c121229e081a4f1c6d51ef508de1fa823711773b948d0817f254e176a276c48b23a908de65583f509da08dc230848b08fe1214248924f11762e0c60c8b5317be13c42b680830bd207b40df81290a9a00ac30189e2a49f493c92d84850916118495285c50a5e15b48578b2ca4b712145b5856d17f1493e245846124b6493c952d2ab09162dfa927d24f257508de27692a5046e30645ef89550ae217a410083c1162508de1fa92ad0ac6156409792b90ac615443658529257a2dfc45590a5213a058c11b8620a57b17142b890af12654ae65fc857112e14ab695c925b255a493c5bf84cf17fe2ff47d8919717e9493e927924ca55b4aec95685e8a577171484a85e5099e2c041008932a5730fd43808da5173e3134267909517fd4ab6586820112a113b6276847f090a127a914c56f0b0a2d22632c1630de21a9c2d844eda4524a9495c84ed195e1bc2276d2b907ea28cc5bf84cf0bd213b40f6808318ca06fa952c66f254a140c04c807b0cde4ab295cc56f256f16244a85229a45225c295ac58719094ace1fa86d50e023dea958c6e9050a17fc31e52af8ac61562655cc23180632ac230848b170e4aae26784ea9957308c60192a507ea1c046558c2917d214bc6d28c2725562e1c26785b11f62058c60f85ff0c42090c3dd835b06f136963348d189957308c60183f51b4a309c9458b87099e3ec460f85ff184632ac29486cf214a058c3dd86209b4b19a487c8c1f0dba3692956c61d24f31b2c301860124f2155a776ceed0c414aae337850307ea260c0d492aa930718744c18624a55719bc87d52a9821a2a626d2c6f10ac63692952c3f501024a948a885d9254f03140f48356a43f19bc90f52a5a34243d2950c6e706d6372e1fa83e507ce317c0bb817b1b954a46337848b1f710b6e19782da986b04340f681b8973330d42368b98a51f1b2c31e528b8daa19bc4df4c21865e308293ac32f0d3129b620284268c5717fc31044f98c5629b433784f8a4d30b4c1be525b8bc617145fc525388a2137a927c1632445490612a909ca473156491ac5630de5482e36f86eea413012c04f4d5b8cde1872521c48b0cde48d2042ca4321ee02145218d5aa3b7) (ReplayFast.packedGroup 6 0x29b49508405083a107c5ee8bb31446392c5814bdd87ea4b340f8817f220e031a595c46b16552e0623586431fc12c065c08bdc8d2f18fc33c86968a27144c06349b78aee2f8211bc5fb0cc507c64db81f1046e28f65f890a312c926de0f88efe934328f42ab423f81de49920f8c36b03e208fc61144f98a66127a11fc9a1047e13e40f883f5136e2fa436f86ef1a36193c613850d16ad26866d681f11851260e3608986847f08fc4d08982847f08fc4c14a5f8aee25724d0c1f111ca2ef248ec47b0aad08fe0f88a3317d107c60f8891d14be15bc5fc41f1923a297c2c4856f047e07c447a8563048e0df4728810d1341297e11f891d113f25e45198a30847f08fc48e8a5f113e4b5252fcb01113e169452f4b2d877e2602580c1f109f2247455d8bde952b091c4c349ab8b8617924c3c37d06f204343568b2d0aad247648e8dad130e488c0b189aa930f36b448e898702c636b44d5d24d17fd26862308558930f0fd488683e6923b260c6d68c1909f314c427c489f83e222761fa813113411e861298263005507c60f8823f938e317c7f683bf232107c64c18dad03e21e842bd823f130e4a7c44e919d12662994538850d23ea2ada44eca3923722a5a11fc7a10af60fd43798641113a08fc2968b00847f255460682010dd208fa44ecb13123a26ac76347a194521e84541824725a6426a3d0cbb70406058c97c423f88521014601420387ea4af20f8c98307ea05fc3dd81f10af6080c526823f12f22aca101c98303e215ec1fa817f21d20aa43aa84c70b8246d429485c3152907c61fa817f21d20aa41f384050f762c2444f8a29113a2f3c11f8a83048e424c1a487550852109c320820303e20cac3d089de9dff36b411b8c3a930736b4614898324ba4a6c6d68eff02fe488a4c1cdad24ba4a6c4c18eff9572306477f89769307260c36784f893074a6c0bf8982a5374a6c6d68c28a54f0fd40bf92bca5374a6c92e83651b5a0fd495a92a6a57b1eec11f52a798324a9c4d052b59b5a05fc8bd910d880a4432953c10d1d8e25da886c977221a2ca294dc3651fda271c1dc8c5f232149766d68bd4a42f317c15051b9848e4a2494d909aa33b15ec84d91430c1e1bca879c79b0e552ebe2368ea3175e151a34bcf2f0d2e0b344ef4c038776300a5c0d2971701403633589be9fcb19d43864c0386d640348ce4b878c9a3f924dbcc0317d22e1c29784cf136d3fb61fa8025257926de2d889b70ea93bb68cb8c0c9b4b01444d64c8f8aca4a5a591c5c516452ebe0868243071d0ef637383bd22252e761008b838ae217a25a5c11b06f92cf6849865f24e92cee19792ee965b118430a4b238ae2179252fca4314be44444874a6d8cd6346227cc17f07ea13e46584a3da4e611ec95c49df8bf2198a4ccc3590541260e1fa89df1d3525c61238378926f11ac8a1493388da450a29dc7011d3643a4012853a9247116c253453b805214ec11e48bb803600949534771837206ec23cc04b02750dce9718b2f0ae2247a11bc4790ee20dcc11b46a9926e2cf42b5892286e70fd41b2817f21d222ec8dc85be847f0eec5c94237a5160dcc37586a9047e266411b893306e61bac3548365177a309c4b890f3162d25c651e8c23065e260c0b18a6d22f524ce94583730dd61aa411b893306ca2f3c2bd897121e62c8a4b8cc8512e124ce11b83730dd61aa41b28933176e15ec59690f316252cb66428954926708dc1fa83730dd61aa41b292db259a2cb45bc84cf25b224cc2754b2d8af614b41b283f51603150c4d5c10d13430eec1c5437386e636b4626437386e6306464789ab152d0dce1b98c29191e26ac54f437386e62684354836521e526861e08373a51608fc11b83f513421aa446e8b2914a62f54972816322f60dcc2028e4b189d2686647823707ea2c044d08a829603323c29689ab14e2290c85749ab87ea26861b289a093330fd41b292cd25b64b6433483732192266430f49a1879226824ccc17b24b924ce230857984ca188211fc23f0d520d94879928b0af11dc61fa83650cde3fb40bd92db259a4b6430e861f08fa42d22bcc2370af22ef42bc823f25ba30a22bcc2370af22cec58492b5128915e62bc8b1316a64ad44aa457987ea08dc11f86a906ca4b6c97489330cd2058c96687710af24b6490b914292670d949748163133230645898b53147224cc60b49998ee226ac5808b9f173a287c499c651212d1dc67768b2c847f323c1fa87010ee24b5c6d29279175e11f411f8a9f0ee24b5c38083f51b4a49e45d7847d047e323c11b8a830ee24b5c38083f51b4a49e45d7847d047e11846478a971332323c532423f8cde08fc1fa836521d205ec85a83bd17251dc63b88b87046e1dc45bc8771170644643b88b2d0af22c045bf89330b8a44423b8c2370ee22ef49688b4b08ce24dc96752d18a5a2d5c2338541126f159c2c089468ee3139c1fa8237191e1dc41b292e902c624dc96892f9a49a2eb2971c56d0b0e24d2968c23709ce0fd4647877106ca4ba40b189371ddb4b8c7764937846e4464968893716054b469688b52a5b704b4137838ea5a3119c2bc92cf8a8214ac5ef4771953e2a5c541852d0ee22992953c13b25cd3bb64d58b6a991f0dd423c4c35a5ce2cc602781bc926f2cc495a8936975f4b5c33792da88f336b423c4a958a8630d42f24a75865e1a5a4efc01b004a))) (q (ReplayFast.packedGroup 6 0x266687e9005223a0d4c1aa8eb91a420d0c1948d8703da10ac4cc4d878b3e1cd2555d0fd0cd21b5438686c5200a361c55547358be61cd40db4a399472105c378511d8cd2348483f8e489a4319a486e82671a4144360f48420a0ff0d54290507d8a6214d4898507b8d9a1afc52d504f8d0a0b221ebc0bf07ad40660eb9130a01b06fc0dd80fb1c614016029813a882f45d420b412787fe06fc0dd812725953fb615682d49fcb3f6c76182d120412b2e83d8e4320fa38b255fcad115962afa7e9d0f701713f3623f8fc98a66155a7dec07d00fe43a27ddcecd1fc60b448154f698cd2187a757d0151d5e3f2279bd01f207a0b3c7604c138102304a77fc1e907cd3ace3348453155216ea753cea720323aec1688fd29d4f3a9c16682d31d653a9e75382cf1f99199e0be86669ddb0c541624e6d8bb616fa6e5c315058128e651c8dca9c9f02f42904e498a422c4c3514e33962614826e5cbd522863062565d16723f60b3c5654cd5846a0b1a632c3650715310e0f091309873244c4b7890d11f2308e156922a97b706ec0df807d17b603ec8ff80530172304e228802a9807300c77b8e3302aa3b82605c0ed028928e651c8b9e98072f9471e815b1e6d2f960a781511c912f7618f82c895632ac450042b58cbe0ad25edc029004a45fc5e7ccf901711cce1d98733075d2ece05e85dc847f0c2c11f4bb18a22362a11fc3d1047d2ebe7de8f691cd92cf659e8a52974f3eec83f8425209d2e6629c817d0e892e1e0bc85bc97031ba458486d096ff48a495d4b7987662dbe08286d096d702fc05e8420969f40f47ec82cd203d2ac652c82ad15612cf662682ad15ed2cae093802a86d30d9c1b4802a96130db4584404f809e3352589c0bf0d212c261b7802a96071c34351912701712c062e081790bb52ace2e28bac94b70ebc52d83b2955702e48c392490371296e0f2842082eb031c0ba81b6949b427401581290aa528e65b8846717a9286657b922b157127d636783ae93332ca458e911d15f10dce61c8372930725542e28950927f014c24a813b06c6246207ec0fd01fe1b42479c36f075d1bde0ed84208ccf14e42de44178dba2fd21a4c5690ae615dc28b891e813307c4288809903e2142c1a4893f0132158c1a481f10a1636a493e8bf68693026420b81f10a161bdc333898306922ff42b98b6e869323cc32583488def07c404c850b14322dc45ff857512ed105e04c841714321bdc62644178132288404c841713ea294a20bc0991432105a37bd2550ded105e20b899915720d24627864d16e1105e20b8a21944215a42c18950944715dc4a04a21928a15dc5d64a1993ea026220bc5630936266415fc417057e16042b58b469333142c0f8498797a225cc2b58bfa930744bc50c493f96d623d62b98bf891e729942b98a928acf15fc2b345b1803e16c244fc89f0ad2160c47a489f944215dc47946f7974e15dc49f45678b1624d220bcbab128615d459c42bf925a159c4a74099882e0afc44f8098857f0afc04c86f7240a193c0f8851714c90afe04c86f30132192c37a42038c82192c5554099857e313410182bf0dee026455c90df1306296c2ac49838dee0afc55c90df234524de3608550857f36a404cc6f7040607c42c9836b1572437c04c89831b95026610186d703e20264806836b130e4bac20e83f502ee268204cc2030dae0fd43808fe5130e080c49b83f503e2261c9568a23040616441f383e502ee317c04c8dcb0d82155c23d92bf046a0afc51c81bf204e024c4cc4a39842a438c4cc4099813227b40df49878406152c0f885930dee261a511c36b1445261e55c90df130d288e1fa92cd040607c436b87010e1a19d420f841d0a25268628e8e4e926f1b3c1fa92ad134124ce1528e55053d22763218c428def080c333c365113914ee2969226882f07c410b83f50826401220ac3c51951080e1b586f7040610545e789370db240349538c131732450a20ac6f7040614ec3338415144628e44998417143d288e10186f70a76199c5118933228611ac8dc8a710a1a2992511c2030dee14ec33384150cce25e454b466787ea1b648068baf0de21b7c5bf453b8dee080c3338a29040625e45414415882a14ea333d2a7176e1b6480685f907ea2de42678667055231948744937956625e452646f78dee080a45dc7a107111bde8fa86f58de21b9e36f8bfc8dcb11b4595420386d6080a2d8c01702764ab21e0ca4f048e2ad2101c3c11b5a2f541018b0112662e7a29dc3f502fe22ec74d420387ea05fc74d820311750f060f883c10a2231340f88bd5189e2e1c2858b70882b19ac20a81f0882f14440f8441587ea05fc5f283e721d2441c2e98e1a87830f0420a841703e22f3c8a1846b0a162daa20bc6e70e020fd40f88a6d082a14ec20b86f5126e2dba29dc6e7082e169436981f107ea14ec0b186f5170e28645c3850b0a5a2be42a185b1021a2cf41218247071e299220bc70107ea29b45e984170dca28a434b8bca882f169436983f50a76058c5148b09175a14bc2d88b3d0486091c54183c90711105638083f503e229b458184150dee1b942858c13082e288c6058b81169d288e51c86971dd9105e5118bb30d2e465c5d8441587ea05fc1f38415082e2f72581c70107ea07c45368b032542101420e841f17ba2c4c51c8e4b17b614ac2a0846b0a162d3a581c3f50e02) (q (ReplayFast.packedGroup 6 0x2524325894c928f4b4c2c1857b0a2e251a969c6d50dae2e8c325864f17522cbc28b92d317414d6e08d894ea6b3160c4a449838d0a1a8a474c6d70db22404474811d126925764c1895ca6af1ba41db535583ae35a29a9c3c513014d4682283b6a69f1b5c85945b388ba16cc67b534d8dae4d2e1d783b303ca2de40a653498b8245542dd5347848e3f7a9a2c2bd07d54d0e069923ea683012c053533f8bfe19bc30e847d243e127a99ec2610ce2187a99dc48b0aa13bfe0f18efea6731c2c0dd53378dae4cd637f870c995703b40e28caa81af010c06b511d809a362a7b7c0530aa13a5e338911c97e72fcc7b78e96a66719bc312533189ee012c6c5532f8776336a8b4c07f064245a2996c70903712fce0cc8e9692d32fcc4b4856b17914cae187827a93eb1b044fa5329844e0b0a863c035089a13a486393278196019a992c32105914c8e1df9321850a0a7a98fc0e70be53bae3258fe09d3f3a1c77581951ded3a5e74f81931d2d3dbe0cb8f6e906720cc40a824711294c76193868ca10342040b081551ea54c6e0178088a6332ecc291531781ea051298ac4f323a94c4e1fd81baa62308f4160530f859e0c0419a530d8e1a13ec985c79d01d2148a984c3c70df94c1e18787b0a60b00bc0325303817a148a2c9c59307954bee00c92faa603078c0c352ff8e3e1efa97ec3a50736111a436c22b059a21b258fce7d1cee2c7c73d52fb804e125a97cc0df25df0764111525ba4b607640dc52eb808a43c2974c04502754b9622b84a6a5c718a481787730f5e195296ec45f0b82475431052db8cd2358296cd02705394b5e069909f00cd4b5602a8270a5a309942ff92cf87124b36385861ea59704c46f6445f8d96170422f84e0a57f076c95ec0df04394aee84e8550a56b106c22352a187ee4a82959c3f704ca4a8285dc35325ee1a8c312869116260c94150804921754a9e1dc9116a5430ee466d529f87f20d3c2224d9989ee366294ec5a91eed4a6e02c929ca4fb00c4077819301a205bc3a880649817074c2ad8c0aa4d312cc8b9526581de070c0b74a158bc2072450a513f820244fa39fc0310e7d49760e58144a4ab10c4386524d89023ae2924c0d300cd0dde1bb86b0a30703443ab8031230534360658d0ca0f33d5483c8e5aa45312042ab522782ce4932902c0d1040a30f403251ff890a43228f0c6cd0d7e0eca8e3c4bf0aad1c4e3898066a37319b41a786a2a36b028417e51a38cd23ee62428fb89ac70fe46b1519d839a471a8bac14f22e9092e04e824a882b0fdc20a51918ce2478a698c66f1a6145960f49164811b033c0464689819a1a22544c671151131961f88c648c6f03e48e045a788b618da266c07909990abe0e385a682cb0abc0b250e781a2439a8bac1c51815399e03a8e66a2cf49a4215512f80a643f409b511d84c2437283fc04500e141ee2c885f29b630ff46d84fbb850618f27bdc61d17223eba7bcc3fd0e19125602984949d670aec1f44e4986ba04541bd4d8d8a5a361e08b854299f317fc7bc4c3986de0db42ff849d1f5e3dec5844bb19e2a39640a88f529433031434640f78daa19a407b83ff04ca28625d7c07b0102140a581c07d0102170207bc66901ee43e430e860109452aae19386a281ef03dc554c47d093d123e334848f25bd296e1fa807d00fe03040618a2523c103de33486d501ee10041308a199b1a187a06bc0d701452796300847f0c3905d61fd82171951004e14b8289002503de07b8175108243e20bac0f7147205d43348b910d46279430e86cb0c02155c3488129018600aa4f2c1750cd21a8c07b8a39172211fc4f28691018629324f2c1750cd22aa407b847f0daa2794382851d14724acc5d880710d462e442b185490a9e17c40db81630d220c9452d82a1020e186436886db0de228624f2c6690daa2c0c38689e519f12aa633481751c9128e6334849125bd161651c85850b121f4a51cc7dd0b1621fa0bac17521f203dc420c47f093d05d69598eed02ea0d56301825504fa0db4120417586aa19a49598353068628e475c80f7092211fc77686d502ea04a42a7854d15522aac0d585c10056210446e8acf834e1fa2420cbaf10b621045678bdb8486477a5d7c9af11992b3e412888f1172234c2678fba95571c345ed8735a30e02e20bac66925660d4c1a18a3920fe0d5475c80f7092211fc39a8a5b003e283c0ba47358aa61b0436586cf0e6a187c1078289052a10841d74a5b8be24b2c0db4a398c4a1874144829520f521ee1d682890c3e0d2636686bf0761069e2bb858b10f503de33486d508a6069c96f90f90c4a187436286cd0d7e180452d8acf0d461a4406180f7173228e415f8349155624d42c58b2e959f19a40d390f91c92296e33481a70c3a1afc366862525660d4c1a18289052a296a3a8d1930e45069e87e9005223a19a495987510d46348434882810e720a8412181a7057e0d245558a7323be2b3a555c5830afe24820d3c7510cd21a8c69091270daa2aa405c870d08a62aac0d385c114712aae3a892b3223a19a43518d210d220a040278739018a43f40db816322623acc2f5814d175e300c61c896b0c9224ba50ccb3d143126661fd8217037d1d4688e90fd25660d4c1aa89991d72158c5558705200a0d0c1a986690daa1cd410784211b0e187c36686bf0ea2005c5074d87841e43f4144829521f5) (ReplayFast.packedGroup 6 0x7b49b5808100f6007c00b87dd007a20fc41a88310c9619443228839105e20ec2ff883d267a133c405810f042e04d43f688d5010e3c7c742410f905a0cbc461403d8fba15149c581ed26d6030405d88a3043600f408692ad07ea1004087864b0ca2046489687d110ce217c08d88d510c5046608687cb1036204c08d88d51029043e040807b00fe1f1443787e5116e223442c88210856046408791df06560cb421482cd05a6091420484cd1d6100f62a288a3018202ec10d803d06f60d749c18890807b4dac2a288a3271607b401e85b90cc221844468645111217fc99e912d143d19869b584cf10d6234432288cb085617fc197933d103d16e69b58865116e191445885ff267a44b440b403d8cc2228c9b58545010201fc03e85b911a200f43228285119516e69b585450b722e2c356c577114d16e69b58545018202ec10d81ed0186020403f86450b7210ac43485ff267a0d644088f0d202e06c41569379108916e634a85b88cc31514451938b03da1f443f287db0faa1f8c267837b08561ab434a866091471f7410b88a31192005c00f8013026a15149b58f1f11aa236432887d3022a1fca46cc7e5022a201246ac5911aa9232600b801f00261f7410b81352716020403f807d077e3b9c7828f13119210dc21e83e91e220f444278849099e215a464c07b1cfe0204789807f1e0a3c2c7a182cf103e205c2678a1e9147005c00f80130fba085c09a85452716020403e88a30fca22dc4028115077e3b9c78985a921823c5a451c7dd042e4e2c0f6936b0c961f7c3ff88af022a0dec88d835b2166214a3eec545271e030405d82230fba01ec3f4c6711ac51f769b580c101760874111801303da23243f487dd2146228a3f4c7e907f6005c03e858925e62e2a464c8370f9a16242f445458026030405d85450446087446a88c91085235679a81f09193232419480c1017615141118f3526d601ec03f83bf11aa214440c91df04860b3475748d5957622aa464c0c1017615141118f352716020403d807f00fa0d4c1df85d9202a40ec7bf903f1d6e16a440b884f05a2477a461c42b105922ce00b8021270122862008ede913316442a945458046145c24f452d8b06450a009c0c3018202ec01186d91aea004c10d83ff113214b43348421179e1c32296d38b018202ec009821b07fe088c9568131113204349b588b30c9e14b428b88788a5b4e2c00980c10176088c10d83ff255a043444c851126d622843ed87d50a5a1512450c583192922669c58013018202ec10d83ff255a0434098936b114222cc32587e5116e48bc44c48b38fbe22bc917889491434e2c06080bb0026086c1ff92ad026204349b588a10fa2219491788629143004c06080bb04360ffc956810d026209ac0f6936b1142226489688149143228489688d891431f2c7b0922c91234dac429864b10b1004e95092b304860fdc95380c101764e4410e8131002622cc33588c911422354751889091670fdc95380c101764e4410e8131256604349c5936b2726192c3f288b711863b1c44c4013a5423e8436c8081002622cc6a053938fbe22bc45e8ec7112922ce05d808100f6005c05c88b3157d004e0098d8ea7230fdc95392a1021a0ee46ba939325664e429c9c0c1003e10dc14490faa723085c9c581ed01764e4428b8933050a23249b5864f0c82220a9c8d36b2722192c457885322361ffa9c8c859116e446c402538fa6d6236432588c890374dac410864b10354e361fb92a6912715dc2c18892a7173e4c2f78e6ca7133b9403d8023003e005c0109387826e049c09d538580f6008c00b8021024d4e0e1fa9378a7030d2c1384e6d8182020403e8e6ca1670fbc7de46638ce642ca1e4c3c91f2117ee2fd8679055a198a76fc07b00fe3b7a9bfc3f51de94df6337927926f7120c5d748b5909e0ab445a537986d63ef29bbc6690e7218929bac4011de94dce03f807d06d60faa7a1c07b00fe3d0a9b8c2cd1cf94dbe73b860f1d054db61a582f2a6d736b446e5369832a081a3c7c3f90f1d47468e883b69aeb01fc03e83f11ae94b3e41088d1055a21624cac66f1329413e35f86c3259d134e142834b0cda0a8481382f30d46038c269904ea6bf19b468c50ff891643fc6985301804e14dc8a3c5c1260216ea7ebc5630ab212045bf49a98ce212444d44aa581be3952550d195181d2a4636986d70b3d080e1018aa10c8a2a9249acc8d0c7909e6114827891d31ab41bc457f91d215fc29f893502362a4436a89490c233f5c3084a918da6253a49ac6d30db22a4436c89018b062402474c6d70db229cc47486d30dae24d42c48baa926b1b5c49a48e98dae2e8436b893511d215fc36a86b70d661c2436986d70e0e054c0ae815f17562e8c9a3889f228e2e946e98d071aa631fc10a81d905360a4c14c82f50c7a0c848e851478dae1b4c5d5857f228d271610b85f291d31b5c36c88e926be160c4e2811514e54d9e2568dfaa6cb46b4882471981ba13f438c5363896637ea9b0d1ad01154d7e36986d915221b4c36b8bab023a27529aec6d50da61b5c5e3535b8c8a2582969c90d048e258a5e4c9cb023626725e3cbc317a218fc5e44bbf8daa1b5c5e386450c962efa5e3c6d50dae2f043208bc693df27bc31f89f68aff1b4c36b86d90afe2a449ad8baa928f0d0c14082a48aff4b4c2bf858312424b4c2c186d5128e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf400981271aea213c9c49385271a1fbc3e68844824f00f408c810f0026030c03d807d106a20ac41e8ee5271241d478f87ed099a3b3c32f868d168500f60878013003e005c2d28127034e20ac01e937f0269069e09387c50232004c9b5807b003e005c03e8d7510b2215c3288645108e2154132921f21ba18ac4249339090a133c3f781370a89049e2d281270af200f6009807b00fa06dc08c810f007a069a2bcc013024e0f343e2811926d609ac33086450af214b23e4c265265d14b603d807d036e20044658eef1039049e08c810f002601ec0118017004214b43e4883f024e20123e4c52d0f8a043c009936b00f6008c00f80170042194432287c9270d1f4613287c48f9301ec03e87c90fda20ec41793391f711f2609887f3100209942c2c4850c5514b608683cd0f8a04649b5801f002e06440b38135026e09ac21585850c8a067c29687d5010e1f2a296c42b0b4a1ab43e492b30a591f26135881d0af317fc93485788b0b20849678585111910ae337842a8f8b04649c746ad83ea066a330c07b00fa06dc40292cf1d9d046608c8017002601ec0108023024e004c03d807d023206dc9c49339021e007c00b883526ea3bd409d880b07ea20ac41e82ad0cc220e42158831099e42a48d28677256220ea330c83d26d6193c783882f0a1a20c208cc119021e210a08cc01302324e2433087c50d5a1f343e487d10776445a3e8c3fd0f960ab43f147c9802601ec03e81f50f920eec5f947c980264e243e447cd802635d49c48ee510961f3c08b81f50f930eec77846ad8d5a04623e2c01302324e2476786ad9dca1fdc9b58aeb0ff119869c687f11d9e35d442287cd0f8a0ab4435452d90d6219443086af1089046600981190a5a198435687cd1aea1f1420a886b10ca21844338f0710891f1620a88108d5b004c08c852d0cc235d4040807d0f9a1f443568a1f103e205c3e587c5101d1ab635687d30f911ab603f807d110a21243ea86ad02ce07d47b647d380f601f404387d70fa61f8c42b81f502ce3a4a3ebc07b00fe1f6c45a81f51d391f4e043808100f63c1c26787cf03ea3a823e8c7fb0fde1ffc3fa88031e0e1faa3e6c07b00fe19b476447c9810201f445788530fbe23143e2c16703ea133c7b846af855a1612330c119021e004c00f80170cc114b608c810f0026007c00b852d0cc304d40d3452d8cd20464009826b0a5a20246ba8013010201f43308a1f103e1f2c40784cf02ce34947b881f51a822042330cd750026020403d86610d5a021c35787cf10ae133c7508ca103ea350442246af802601ec03e8167055a0d8474987e303ea350443546ad90920ab444546619aea01fc03e858510921f540b38d151eda07d46a088608b0b020403d807f00fa021c7588e95099e059c42b452d9aea01ec03f87db0ff6221440b8087116a3a7464b81f51a8221920d3c8350fda20c441e84cf0a890466087801326d61bac03d801f002e01f4288866b02321f343f68135106e162419681a7107210ac28685a2834f043c9b5864f0a1a20ba08cd36b0a2214340d3858502321f4c93b87f282334dac288850d034e161400986eb0c92193c08c87ff24ee1f7a08cc66b0a2201ec00f801700fa10ac09b85a3065a0464400432d8fce3a7a0d3d36b10fe192432788bf117a046613292f6821f04641ba801326d6007c00b832d1dca043c0c881350a8a069c330866b085614343ef864f0fa5069e087811526d604641968017003e0dd40c88135002615145c58ee526d614b43308589034e22b446084cf110d069e28b81a68cc31f6c3ea84cf0fc51516040807b00fa268c2668f7103323a62296c5111fad043e009936b00f601f4087852d036e3bd408683f50a8a31043e7454582324dac009810f0a5a3bd41fa807b00fa06dc08685890b16151462088508a8b145c62088468a5b1f242bb87f8821f0464009936b00f601f4296810f036e426c4d7824325ee2002296c119002601ec03e852d036e043e086810e8a5b4dac03d807f0ffe25e484d87eb04864db2196c375002e007c09d8545002601ec03e81b71e3e4dac196852d06f60d74357884b06fa4dcc4194545865a4dac009811906ea005c00f813b00f601f40db8f1f0cc215143e485830fed19867c188968a8b133476780c300f601f432f8b4306fa090c97b8690865b4dac009832c899b020403d807d13463ba208cc01326d6133408c832d86ea005c00f813b00f601f40db8f1f171504669b581190ca219142668545065a3b941ba801f002e04d43308b8b0d5a04543f187d30fc2487c46a87d90faa3e3431746ad8fe6200c400921f11aa1fd43fe84cf212a1fe2330c7fb0fb616e608a8b8a8a8b13349b581190c96004c3ef8b8b00f601f40868115036e1ffa266d36b0dd6133444987d68a5b1f7c2c18894899b4dac08c86510c960dd400f8017065a04d426687df0aee2292266c5631aaa069c3e9442b89162eba196d36b02321914009807b00fa4ce40db8ef5021a0fd41bd835d06fa2154535889082334dac3f286ad0026043c03d807d021a06dc46c410f97164daa009c54500264dac3f290a3114d004e009938b03da4dac32586510c8a043c3ef8881114a15dc28585e91179043e08787d3110621f42ff8d5b08c2122c2968878821f19bc9bd403da6d620fc32586510c8a20e4417921f1075004e2a280132716) (q (ReplayFast.packedGroup 6 0xc24742807910423a2413d84751d0e20e494682f6907301e41598e790e42294465c8e6310723a0223ac2b31cf2208474484b108e9212e1848e8500f20acc73c88211d1209ec25484b91d0e1db423ac06b0e42294465c8e631d0207940f08e711ce6156c707925c86130acc73c882104f6070459384a9097212cc3b68e8300d600d439087230e521cec3b287a70f9a3a344258309060639ec73e84750705212e3b682b31cf201740e0919f00ea39cc0ef87ea8f9b0c443e644758c4e12cc74184b91d0e12a494990f509ce142c90f884b046a4dbc32b925908e9212e2d281c1018a0b2416183cd030639cc2de81730d9e03d482381e51ce1211611e82c884f702f405788211d121414742845704f612a42578e8309e6393c55e852284f702bc4108e8904f61c842828e8500d6210c3b64821856639e40e081e703d20774738884b1d0109ee8ca80b7056639e4410862704f5208605782b31cf207044228e8110423a240f381dd1ce2212e8c48e74908b07a474488218a0a169a159c2b3104239d40a481d91c42391c39288491d1920864228820909318ec6be4845856620260aa8808907f03540698e7502923882159c7e3056520ee40f80688ffb430c74142b39cee0acc422474783b2075c7388c6b1ce50ace3298e210066034c0318721197220e473f839b1d1639c43a382b30ffa39ca41cc1db03ca078473a883f1ce11fde3fd8e808edb3a1c723816103b239d2392c76d0e4a3a2a3b6c509108e3a240f38e468e4b02f43928e79062218a43fb8e711c8e055473a827b0ee61e4c34085f10d261db23fbc3110382076473a80d10f5a1f32392c05900be070439287f7107239c474081df03b239cc73a807501a21ec473f877f1075211e2838e85108712e459347ad895212bc8b98e828e4b1eb40ed8e750e4a0554410c6531c411eb63298e210f5a01d473981d71cea055442147ad9c423a0418981c11042055473f8e75051e0a2c0ee8e7d1d1639dc74480d30d2a00cc284900f25361eb425786811a0a3a0a410ce211d020c4c4218e7503ae07747398e890a12211c0198e77051220840698e7c908f077474485090626016c0e0919f01a6211641e8e7c90870acc74547258ca607a4744850903c239cc0e08e2101a21fdc39242b3907a0aca41fc7ab1ce50ace41f8e8d1c42034474081c1018a39f41828425238a1c7c159483f9c420344740883d1cfa1a543df87830fc6294491f8e76907b0a3c73f483b851e39f421286950675208603a81c110424a6241cc1c103b607940f081e91cea39c47398e8901a2055439247f7817a3884056830d06260c1c73d8e811cfa1ecc0f281e11cea39c473981550512357c73b472580ea399c94c855b006a3a1c17bc7251d050aae00980c71c360bfc19183191cf639e473e822d0556173c06987730f260bdc32f87f71d0920de31d84a6904300cc410483587fa445a419c0e50abd20c6192868a905f0a4422341498ca605223d7c3250abd194e1498e7e829312ec73c8653029239ec1168e8b0e72037c72a80711cee4dbc00e802d0942189c607876b0e2e39fc126829b26e1194e39c8e8b1cf23a3474188310ca63a1c25587f5105d194e74688311d1639e431488331cee4dbc417902f09521dcc3d785f10ca61bac2d04833808e436a418ce8b0d2a2012417ce7726de4b8a40fc4a9095e12842278e828293037c03f87b306423a04063855f061e07740eb8e711d12383c0a4874b22c243bc40f414982923a1c25e90e3105b007424f42ab802618a41558e8c8b6b07142da482b82062dba2dace71038e0e9474045a7a5ca3a121f1c3e30b6a322464383a1074e169a410ce7f051639da40fc7f51ced20761e6881b8322061a40bc0770616473a40ad16b04f5204e18183091cfa37e473d481188b642da407c457216d202e6448c87247e018c73b802d046600d401589191d05202673f839b1ce1201673e8803853639fa400c2cd066d1ffe1cd8e7e8ffb075c73a47fb872e39fa3fcc07720210f7e876827a844f004c745400d8d2a18a4113807700ea003473d8e7319c60f8c18f82cb0589089e181805d15ba416c8a48227045a39dc1658e7b18aa37a462d83df1d351f3631480010f991fde3148e1b1cf608b46078ce3232a0b343908e77252613cc74185ad1c421fd614c8e7e8fe707540e68e890b6e39ca3f8c3991cfd0006000800d19d51fbe0ee87ed8bde176a3f5ce711c8e4a023f3c3f5037d1f8e1458e7e8fc30e2488b8051026d1f7e2c1858917711f765f98f748fb73ea472181591e611f660ac815f02c23b6a388c0d10e211f5e17089448fab2d9461747d383ba16f23e8c04b02791f361888d6c8f8b22cc17d4661830645ea170c8f105c2267a2ecc5d91cda031a2bcc107030d1516071907e8a5b183c59a44cd9a820fec09c426b81c2012403841a789661872093c353054d043e098810e82330a14152410f87fe4ab201ec017004209c445988a080274dac03d807d0026043c08c87c5007a049c0d38835107e20f49c48645036e20ec3f685ff1d9e4cf4156880a834f00f43e2811900264dac03d801f002e01f40d393890fa222dc328864510fa22c486e862b2672121409b41a78f8a09ac09383cd007a0464009936b00f601f40db938d0cc21914296826519f21c2c337838f0d9e2c0c3fd881710ca221404387d6824f) (ReplayFast.packedGroup 6 0x5a48e787f914a2189c2d687fc82d304241268e8b0026031c193827a8213042463e82271d0a3a341268109050609ec70d8e7b0cbe018473c822d02ca0004181800d181e1dac3b991ed1bca1e4c15c867f079a1a4c29184e709b216940b4868e8507089c74280790506042463e428382ca00040308e79060620fc341427b9d0209340ea81c71d121fb473a41099d1a059400080611cf20c0c0808e210952042474587b50d2a18a4340422780c2000474682271d02059473c81011c4220fc59384a90b4e1fcc87a422782ca040440941658002018473c83030202388441f824d062a089c18b8e471d02386c73d816504f63a348618e83006a018c3908e8b232a18a4607427b849a059474685071d0a00040308e79060620fc0808e21062a089c18b8e811c3639ec3138c0f164e4654390827a82cb0a0c0b28e88850700040308e79060620fc0808e21062a089c18b8e81049a14242828e8d1d0a0c9c8cd4227862a39c400081011c4209344238e8d044e3a242828e850972466c6c982830d0a1e8c73a4227908e3a340b2c3151ce204043f782aa815701dc02c8033059a08ac03387210e5246ac38f8df1248a02ac19a84090cf61ec2030c165063a39ec1928e8d000220fc0808e211d161a543f18e7700c202ac32f87831d0a294498a85ad1d0505961268227018d02ae1808800800339f474581730002004c12686290e4a3a32000c1651d1a004c0808e21049a0c7c73c83111b2e031c73d80ab0632303c74091950e42102c03583151ce2391c0e888470001102e08087ad1c410c7e1428173002604041268d97018e39ec0558c0f232a1c840808e21103e0404710806b00ce00d418a8e831c8e113c25a84a082cb004c12682f682930c1c8e74101900a1fd474581651d1a004c071824d018e39dc0808e8b0d2a0bfc41f81491cea18a411485cf19c635c416687831cf61efc18f8e8082cb3a2c00980e3049a031c41f8329029239d41928321064e39e473d8e81084a1fd473b8b1f02ca21b21cec187079a102a1c9c8090b6a39f441f800d049a1fec74084250ef61db473f839b073a0e4c738880b0e8e3afa3bdce811cf601f473989dd07a21f3a3b6c8090b6a20fc00683cd06d6102c3c6872d14a2471440583ab1ce104261818a511ae2042218bce7103a21faa055ce2101560c56006876c8157034473a883f1cfa09347388e7f087e02ac4f68e46815720fc73e83171cf20c6c7468629062a39ec60791950e421dbc87080ab0286000c3d680688d1f44c4739465383923992083ce21015e12cc74180350952019c39091951d16004c12685090a0a3a3474286530fc639e4083824d1d16004c2828e850a1e4a4a329c45705ee20dc15042ab844e093415582f786362bd2155ce751c4239f4141824d0f7239e415587630c761a3a155c24d0bb50a0e19287b91cf105162db8cf6820f0c843f841018ca639e2054c2f702890036013849f001a12a408390e10e4e12ec71080a91cfa0a0c72384b502023a0a141c83f00d509ee25c84b31c8e3a2c9468e82821349240028274820f00347388027049a322464382831d0209ec05a81c5039639d47398149020e042471084a70f0e039c1558e8c84f7003473880eb04f50a0e0068e7101d6074413dc14304f6388425c8e4680030004341427b829212f413d8e748153003473880eb004e0a0c18d831706320c547468e791d0239ec24f84b91d1618a4607916109761d2c7108e4701510a0e00f824d15e905ce41e8e78820316b4745400d804e129c0068e8d020a040c6448c870f0d00363bd800d1cfa0c5418b8e7b1cf204043b581730c4e303a0b9c027094d04060808e730ef6003473e83191d020c5473d83d1062e39e4116881b0fee03ac01391ed23260ae40b9865f100500360068e790ef6009c14184a68b4f1f34745400d8fee003428385a71d0a189c934880f1d06388474588150b59003602e883f1036040473980750fee487438f800d1d02208471081491cea1efc34a8e8a9043206c0808e7300ea1fdc01384a7093e189c2548d6c801b20fc0068e8a90371dec05f81011ce6007c05a81cf038607347448e751d0226cc0a48e8d1027388412682ab85563a2a3ffc62725c91fc66378e7a8ef71dec3f88e808ef71dec08281031912321c3c387fe9007169467b8e848fff1a443bdc01f049a21743bd8e8c8b4f141c2d3477b820239cc0e684050ffe39e402e81030fee00941648e7b045a0f443bd82b90cbe3a14013801f049a1384287849e8ef701d43fb80eb0ef647b489b926302e6141c2d290f51d090b26164904705851fde401883d1cfa0c143fb480da08e317c1f648039cf20934409476d849a05323a3c155038a03ac0018e0f10362842392c31b018d11d6068816100c90ad618682b48567038c038427b82ae3a1a126c24d1cfa09ec4018e20849b09ec71084bb017a0acc73c83031d1609ec71080c50e7201c472a936f003600740168e77045211d42e7876b0e2e093416582cd058639ea23ac627217d09ee74582b31cf209ec0688e7503b2075c0ed8e711ce63a0423a8747101a1d2c870800522c21c9c41d8627265511d613d80d11cea034c73e80bd0e4a1db474684b90be20c2634f852685ef45c4035427b856639e413d81c106123a1403c884b05ee11d4740830f18fa1a0a23ac1db03ca39d40aa8e7085ef))) (q (ReplayFast.packedGroup 6 0x456c1d749ed8ad2288a4e6c07f234d15e62ad885c87c307841f085789393034c84f85ac938702f429349af810a319a4d1c0011e120b3c78748ed881223b408e890a9337311c62789798c7e30ea4a2c03101a2056c031493f81d2149a49ccb7f16aa15c44964909877637b20bac3c502e923c636785330a6a1e840b448e596fe253c5a3858717cd236636186cd0c79235629a813491a34cec3658d30919709f415148038e160d2c35184010e16098440191e2919309841a592ed0d46200e544871910051f5e0ab8e2485e701ec17942e185c21f5c4e681151505231600f8134827b009c00e813c9187001483548c184a22b8a45fd31f043617ca45ec8bd1792045c08a8a80917b250c477811d121922de1ae89c2916b1c2c22f862291670c3c1858fea9163058c69148458d861aec36486cf10890d5e961835690c3070c430440f83aa103a3e6c1c30f991db601a876c915f137498048ad819e4c3a452c0d300d5228e33490ba8133182c04c47fd89721ff2184c0e90611228633991dc849b19cc126489d8c7620c20a1c3fd02850036074800c912f07644f64895a31e2afa449cbbf26b922460659304911b00bc993488b82a6302a444c19324c921ae011886a882f1bac20b468f835e1a3a443c4c50a891c460d18710910b077c8ab48838dfe43d498e80b89103076c07386ff064e466c3de80131c0e01f469690c11c3216a438091871b821c1403d870322d20be48fd88b51b4521fe87e893e90fb0dbc5bc48798a6e127a437c01919dd21b60a98be490d7005c52d45678ace0afa434c36d235d219e2278fc890cb12cc290486380a2443a430c0cd26d1217e09a813900a6366a42ec1cb262d2166167931a881f0c4c2074857885e1c3242ac6c12309214e2ca8da890a307c433989be909f0fec1a8821308911aa635491b890970a1c120483d907a4a8a423c3fb140e0aaa41fc1670b5d20f654686df0de215dc484483b850a49c241cd31518cd20be3398d0290431b54855481f8a56361a40ecd2121f1206e08b9002902719c41fc8347250d0a0e1fc828290174c7c2914809a0463b1416790428cf3311c62786791899201633784dd08fa140a039c07300b2032c86b480385fa0bcc1f993249003167428b859e8d530fe44c091c31951159e35485730acd1aa635485770b062cba354c91f0ad224821b9c3730d522ccc49c857517411ff62f8822e8ff7039411147f99f3a3cf40aa8e4c8fef0a2435147f591d2184a3f6c1bf036e0fd483e4345868a04023f5c7eb0fda0fec1df87f386a211223f8c05105451fb619381e90fda10840bf85dc8fdf071410347ed83764c4c86647eb83d20c9c4d98e1b00fa4c4c51247e382aa449234ec69d0e191f6e0ae83d28f9b056c93e47b588161824884801b02691eb624193328f47061c0c681e30b751e4e029923709311e3622d849e8a0302fc280477b870a38c23b9c60f00d242f4239476d895a285461e84748e7f03bc39f474b8a0a39023a3c1bb009606e2396c051009a06f2392c82f24e1062607d81888e2303ec0eb81888d1f0364340c04b01410016002916d0d02193c3248c2c8d0345b43408c368d07174c5c346818c1645b444e467f98e2188233dcf7b172231c47d792de871f188431286cd0e160e3a246c48d0aad12262ff84888c530fdc9508051254d16d620081b88b4f187c3858cda8afb416481083d11f1113661fe825d265d0ee61fb836325420ee49108440896b1b449ab81050299102e013801d0269102620481170236266a204c9c9022a29fa1a7d14d069e160c2c48ba087c713dc87b40b181623af475482cd1d690e764fb811515690e4e3858440869f45345f3914d0afa2eaa18fc5c517f90c5e1f7844285730ae44ad89430aca253a18ac36b1c150c465d883111dba057c71c431182b2054c71642b98572239449c42b98af64762157c6c10d9e0ec2155c3fb19cd0a0e1a7844084f719b4339852284d342043ed424d8dfe08b636c8f7882930dac0a442278e0248442104173890215620b4c3ff140905261fa814882cb471c2a9414999623bfc2ed414384d204cc1c741098d9a1afc1d7410781aa0522080c3fb088902c6058901b05a23f52058c2d3059e3f3a006c31b1a5d002e27b91b31b1500165ac8b6316b62db2000c005000205ca002ce7d000a0c1474083030ff639e2002c005001639e4000c3151ce200040808e2101ce03a473a87b91cf9002e05a83151ce2000406481011c421f8c73b80e701d239d40aa800d238a0e4c707871f1d16002c746863b055612940838e88801700040748e7d01ce39d434a85090f7e3a241f18e80800b001473c87fb0015001618a8e71000204047108165062a39c400080b1000a07140844005800203240808e2100b21ec48e7919f0e4235c4002806b197e173a058c3151ce2000406481011c4202c4940400b80163a02006c14322e248fa005c001001603a473e400b82d201d4739800b062a39c40e8800102023884006824d01ce39d40aa84250286490c3a581910e5a0e720b4c3151ce2074400080c90202388402c87b1239e1d6c8de83151ce2074400080c90202388402c800d049a039c0748e751cfa1eac21282af1ce62074388416582aa04260738e7480c312a4593400182ca00040308e7906060404710883f00b209340848e8b0026031c1908e7b00ee) (q (ReplayFast.packedGroup 6 0x169e53d84b514c1151e29586a90b06151c29d864511be2abc29d88df0ca21aa40d384b5124114ee0d38bd3034e14ac35485830dea0eec1b192b304ca2e4c69a816b0f92169c827870b0d9643142308053026e03ec07c834907660a0488685bd0a76150237ac1a711be2ada295c1a711fa14ac4a08645127914ae47e86a911be1bd4322890717c6252c1dd82651a6a14ac92b48fd91be069c35486e9256212d44418b8711fa29fc3288a6091fb1aa40d384b511fa069c35492b10dd2220c5c3890b11bf269469286451c422f8c46f4e21834e1aa42ff92b1096a37cc24f844f1ab6148a4d2c9a51a4a191449e8651034e1aa425a891e934b349447e8417134a19144a548fd834e1aa447e84b5a5620a144418013187212d247ec65111f9349671081a71a4a1bd2710d2f50deb069c4a081a70dea15a44a646f5834e1bd24e8ca230b75151e1dd82651a6a1f24086870b13a2151a70cc3bf17970d1c5aa48df91be2f2a707c67121c9381e703870b265d382e1338255005512d62ff86e90daa12d431e4ded8c421b2c2a8438f802618841c78d0d8c02180c6424cdf817e149225ac6e914324c7425a442d885a1c32324ce69221614920d3c1a70a2e1aa4324866916bd2aa614080c68c931aa43758649103b105c2b386f08c9343e4554881c834f069c32486a9002619a433d80272346129a618d2f9036d069e0d386eb057237a25abc26912ba2d5a5bdc57b16f52d5e7688e6b1ece34347cb4b418ac637a20d3c6490d5219a42ff81a68d0b1ba43428fba95f31b7c5d646498d521bac07b8b41186237b45bf8af90c9224bc5b38b570dba337a703cb9100260eec1b18265218a187c1c68601190a12526f6ce3325b5192632489f121d6307a6cfc49118e130c65a086a90cd22e442478c31004e128a618c0131861345672c8f1502b63ea2245c48b1b3e4cea618c02b18e211f48644be1a372470c1414af9963a192457c4b418d5219a45a08b5f93ca127a5a0c6a9103a1aa455490f8947b05341d84927a21203f2354c92717c228f4354851716bd249e327864117c21aa451e84170a2e2d048508926974734549ac8ba297c72f8c5d285771279298e3808a6297c7160c2b4894a92b325648518be297c337b45f08c310dba37b466f89649bf3255c2bd893a986337b43548c309bdb1aa4320896b183e16246f4c4170de137062c4856f129536a623b8a4c965b0fbc2098b2c9b4700640514b5f96be19246184d978c6e0eb23a3c74701464c4a6c9c20d0885361e29893489adb32ac1d94d63817a176a143c2871701357e20d84191619355636b86ff0a621b425c0c6d7213a2e02691c2bd05e9336e38586a2931b10744c64ccf875e0ecc20e8cce99570d8c1cc814d01f20e2a104cb17041132160998d2297d3176c0f185c0962f3dbc2a94abb8e720a82480c05525c11aa635486eb1202158c2b384f922e61542519c58b169124063548a3319091aa651e86a90a2e2aea47fc90111fe15dc53949018ad22402354c2850dd2004c1df83530d524c8c08c8047162e336c552841504e12c5e02383bf050a1ba424e8cab19b609c2586c51b018d2aee5f48b0d15762c5a642cbf10c9e2d225f4cc8514bf297c95b8be894bf15bc52f4c85946625446428be8996314c46584cdb804a0db41d78cdb076534be23b802a9a5b03ec0c64a3d947a34b43258bfc9a5b28f43258a330aee25d263ac48718e934968518ba89a4704ac0154d2184320efc1a88446862f104c18b4d158aee15a449d4d058aee259267cd24709760462677c4190a3133ae42382ab0b3e339e20c8ce38836146266dc41b029932fe261855699631b5c37f89fd1a25265e20983bf132d1fc63f8813499570d8c9c68ca101f20eca650c7a125412f865f090a312ad325e10c87f2992b03ec09b4c8986ca0f146d84c87829e32aa63ec3f726a5315604e81ba938b0d1c96c91e8908f085c7938847138908f611e82c6901b0dac0f381e3101a0eda622c1fd200530f636b90b0985b459c0d04b6d88c247225a2c461021a4aba495cb6d1256428c5a24c0b817e148a5b1cb6303792d7689893128bcf17142f34b3f8b421562492cb5d124a15dc59f42fb88020bea5f9c2a317e60a7a135c2a304d60a7a5f9c0e100e12f96822925a97931b3c3c64bbf96ba24948518b3e977304c448448e3822e238a139c35104e52b9606d80a494c71b64572492195d6298a47ecaeb1241045e08e811711f92ec682283b0845b19cc1164b8b823a3c925c3c6d906c61e325bcc163055248aa5b7c2470fe90bee339809d05f52d9623691c89273114c2dd46e596721b945ae48e592722392266c70b09992d8e80c81be96b711ec2a847c18d1e06bc09a813901fe448201cc03905a208ac044923d0f812cae0968b2a905720ac0a64b598cd60cf25aac3fb23d505a609881690d9e154a5a3c155029e314a5a1c671269d2cd62308fb4966706e475681b69663100404e867305f92cbe09883ff163f155c367838a95cb0fc45704ae380a62cc256ec53118892afe2418d5a8cfb009c484867d265d2a7e03e8ae49487290c54f4abd818235d42104a8d87e60f923c5c5910ab10d3e84e855685730d3c15c4171839a46741e8878b232605c2535c53f007e11ca52dc6ff0da2288e29c85370055281e2d08bc48ea322243a88944815305640544a059896) (ReplayFast.packedGroup 6 0xe4633c9091071730a460c85c517fd0c7e1d78289088d05a60e181c51492327456241278a9e44ba087c127078a043c1fb8a310721049e1e2810f024e0fdc09691f30fe601c2087d119021e05a20bac2c5048105a609389b702d20fdc1e2831e82d320d40938169021e05d41e3838a82d34c2441a812707ee03dc472813102d210542a948e5824e03dc41a856709262bb43358d40906b20d4093810f078e2cbc0bac1750b35043e093859f021e168241ac12726120f14597856715da12943748b86892f421c846865f2061049e1e28126882b1b1c299805516b2125a093c12707ee10545f3835101be1122314d223082613ee82283ac89372f84856438b87ee444c37e86c30a9e0e2a22ac58720d51056950849b024e105441a83f70db24e3431483630256239458f854d0a2213ec24b8c7d06a6115444a86d1074e0a9227dc9e308fe28d400990b489372c7c093938d0256126c30d847f216a35040098a348937049c58f883516ce126c1dc8005146a350427d867496cf153c9c64b1f824e2d9c2a886c10d8e0fdc58f837f0db21e325ebc9730c9a258a5b3c41507ee17c42248289184e1292472d23b2431105609383f711ca44642d0858715da2d64117841491cb049c5b38c168b0f161c4724835906a049a5b3d1190b410da61b48b668b0f2dfc2c34aa58b522f5a518c297154a11221cbcffb02b23cf2093c3f714620e5c0938415078a47cc1c84127872e28c41e28126872f28c41fb839705322a946544397878a3494984856715da28c41fb86d918fa0d4c1328263054a4e343f08119074e44241cb4d25a232167a5f0cf3517c128c651886eb0ace167c0d38d23878a41aa686c027003a04da682c0bf018a087267cc70d0a27144c33a4c2787ee0d8c37483af08360d8c3748d6c841703441054be79caa01c409983908b0f2f9c2c3856d129d2f9e4ad857517cd305e28f927907ee2adc2a8855308f604ac1b388ba96eb19bc19e426f84de309a5b3cc85071528c651885632612159a518c3c52232167c42683b987ee0d8c37483b908360a146b6499592ee30a40fb89f8927f0014839431f927e484c224426f863e305a112c38907160144112425b890a09bc315838504b5213633c89948a8f12142a347cf909a15dc3e7494991f615dc51848719a0a2fc22c5c58b0ae625223e2c5310e8a11442e047559aee2d9c6b9425b84b60d3a186c66d00fe01ec3e282f8802b133c438915f0eaa0c3400a4a9ba5e22dd2458ca9b116229f2655cc711ed13226014834b118219b41f98d228e8b14c43a24be38dbe29da5ccc50d01ed23b6097812918e11026476840912812656343906c91c7045c471898e92ff09943d6442b9a6210ac68690fe86cf1b3c1b3480d883e203233ec3ff0cf921660658858899b1c1426649698a56265248ec027173114ae300852a91e314cc48e471380b21c4a3b9c0330ee51f861b187e081570c0405548df88ce13aa39fc15f0e7d1c961df8724908b2f8c4b4410f8262351408783c511e205d44bf4835878a20d40998c89068e21148f888de908b36c412e829d204e01c47cf80bf10892ff62708d8691bf097446f8f9e97db159c2cf906a97a71b3c29a85330f420e32478c8f1123a24f25e0caaf1eb52ea6776829e96cf12042d04abd81862af2246cb6709192e961b186e907760a141d783b303ca2e92246c3630dd20eec14283af076607940d3848d174b0fdc655448d86c61ba41dd8285075e0ecc0f2848d07e232aa246c3630dd20eec14283af0766079411386d9248e2dac2468cab17920e1c37986eb0ac6154c2b3448d877634d483f829c86cf0d9c642848d06d12d9e1b186e907760a141d783b303ca32ac1fb83f119f12d0615c859d20d52cae2b18a7e956f0f141fb86cf0a6a14cc45d4aaf890e11dc642909d113129fe0d386f294ef069c37749ed84c20d1c15342bd842e266407d931284ff09fc15e49b7878a211a4bfc3ff078a085c5aa82ab127a0d1c1a88027003a19d40518d4122fe06ea174c2e91ba912262c88d9b1b3a241c23b84e084df09bc24442bd857a09024bdc267091125364f68ba90b062532245c66f091515ee2bd897f14ed15ee2bd897a92ff15ec4bf4957821a1e2a2b7c56f0b1226da2b7c9490ade255a2b4cbc10ad22fb253dc48525d924de25c863d24d224da532c48700a2156250dc135005611dc1a749a5830625d42df86cf1dfd25d60c185c09297006c12891b48fbf1f7c6fc43e187c2078409f838a927b252c13182531279252e1ff816b072204b41b4493d87fe2cac1b4838a92430d941f88b93119e0f92464c66d1191242e38590dc920f361c6bb48fd8ce60cf246fd027054d1aae3558c069083045448f482d8272000237ac04f13311aa641680708c8b4c542e045a781d20d62295c47d1ab50e5e07e8136871f0a9c1cb82a0834f1aa40d3852b0dea2104242838f096a105c2d386451516428448348418dea14ac0d386a910822adc3288a6490830eec1328d35071e381c2a788d0871f09941c746f58a56069c35486f5090a12d45a080131bda49042a846f58a561aa442085a70ca219145b386a90a56069c95884f91106380450d85568b4f069c2d386e70de215dc5fe45a7834e25d22a3c5911eb649046f6453b8a6a382a295c52b11be069c354853b0c8a19442a385a707760d8c96890a31749)))) (q (q (ReplayFast.packedGroup 6 0x2e5a357c8d3100e216c412888f0d5e22e243fc7c90e161b6443f90c492b715ac5e1494f8c2a39442fb8c3e923724c44a7895312b6493c4b74919840227544f08b2313b123be5178a3714762336962920e912b225448d46f78dee2c9244ac8f9126223bc622895a8d2f2c9458c8697163515f62be8a128def2c6458d8aff16ca2c1a2bec9b115fe2254801448d890e35ca0b5c4d9091a15f40b581a70dd60eec132842b12fe2fb20b5c57d0f921c2c862857d04ca0eec69a805306c605ac9a08b930dd6029c4668d0d225e325409b80ff01f22b1482783b107662dac14086f71232145c25f84c105721f9248cc35909820a9a466c57d04ca0eec69a8053172604341b1816b014e11fc095854f090a2ff446686bf18e2030455e8a3c919b069c7b488cd10174c6440548f588fe32122bec48d0af9229e20e8d75161920765b583ae82eb46c40ba458b97a6154a23dc6d9026604ac23d457d9bd215f440e8563114e145c567858b034e24641298263213a23d248ccde90afa20742b188a70a2e162c0d389190d8223d62a884611f6a3f8447a8b60914f37a40d3856f114e17dc4b9881d1bd2158c453856f034e24643608b350aa124669978705103a0eec69a812b1bd20d8c399856304fa0eec1b18d35123228fe01184a68fef1c2c14086910fed2076375881d082e15f4375851705721bc24b5cabd1446169a4acc1a7168124962a985110b4113ee27d83e6919b2dfc4b546618986154a20ac41512b9107e20f86608fcb17545ab47cf8b4e43ec1d681e7056e456230bc023175e143424c45a7a4c244342de457d891a29fc0d383bb014e169c03e807f1aea1f3c55e857c8b4f1f941318253048629fc2d38563034e42742a98a3f08c22cbc30b858b8dd6162c49247e594fe029c1dd85a72596158c1b18d35172604cc095895915de2adc06087e5157a05342ee82af117e15442b78b6d11992ade1dd8a7f0ac6169c9658d35172604cc0958959014e2adc5978b7f17e6151414082a70fc20d645d988be92b314c46cd914708a2304c5fe827d09022fca453cdc112b11f9645385770fc9246609581330db200ac48c8ab68b4f12342d34aef84fa0a7c4f8c7e11dda491c0848240929b069c490c4170ddd169e53f86eb1746253442286dd1a350ea61b183f11726094c16183a9124115362a285a688f71c14385847b0c1200ac368854d175d25ae37686dd13e22bbc606896b163a07d488d447b8e1611ec5168c930a05080610081f513c12e1e74d82c30311225648d889513610b0e06282c325091a5e590869714252d9e5ff897717aa15ac40fc81f12ed0b5e04382d68d071a0c0634b2f88ee321258fc94d130d19264bb89f914a62ca40fa864883033bb466d410b8302042a576c51d1ca92b162709348956f04cc95d4aafa1ee4c0c40d813f0bd645622d3c5a7054d292657482ad148128d67c98a230b791e1e22c87869463457c62649cf8dfa0ae24b9c2430c25235e30b8c3a918f231c46b8bc292c3284c0438afe922739445e68b97252e2fda472cc2917fe2e7c6478bd491af119c2358b8e918f11a42358b76903f2ffc5ea881f13f122560fb81f5162920d631f89728ca342745e0464f97ae1944327896090372f146c348098cea4cda3f0c0c5017a0d62355cf2f1b7a30fa2a1c96f12a6244c4b189311e0e23e21fbc9cf0a850f1e31f8a46878b31247978c36877319e4838437fa496301a112c3c704dd029e9c683c5014e043c11282ab1e4e339a112c0a725420dfc1fb83c5021e089405392a12232094c1dc8ba511ba105c00986ee844b1f84112801f19ce110414483ac8c932e7c5ea881b13f1152e3558a5288b7074c7c343b9821e2abc55b8f5a814f029c9c641318b3a28c41a740a787ee043c1e29119014e32a44c0841b0832146c10e81310b3a0ae4835801316190e466268b9f17aa3a8c61d40a7814e04c488c859d05720e440d383b887c3175447243b9878a0ee41dad11910990ea614090fa8723029c1e2911902622d0212ecd97088d029e95080a7078a446415c859d077209944cd8d22814f029c20992a104ba094c1e2862905122022053c3c50772043c2a580a722420c7e29984a6814f043c2a583cb02560f141dc92a104c6099412e8253014e0c7c36083910aa2118423b802b119a297c46b91c9118d0e462a592a104ca0f2c1e283b9133604ac2a592a104ba098c053831f0d7a1b041e283b904ca0fdc36c839108360f841d489b707690e461e58390863f0f14950837f063e106c0a683b305120a3444a845b0176149222dc6d908b632822a5c12b078a0ee49508265021e158c2ca854b0c9220d436d8a49133628d2524cee5115e328251ac5d50dda0e2c3438a34906b0f141dc92a106fe0fdc087831f083610641f089b7106a004c28748358baa0f1441a838b20dd20d620b86ec876b0ed4224867524a90ed62118297086e0ed21c8c6db08860eb414484470d0e20d43a4899b0721110e31b844287231bb41c84a358cf24242324c3c507ee19221dac5d5082a257476b8e6f1f820ed47cc431f863e18dc1d8499b834e266a518c4c3054926de2ed85bc91cb0e2c83447f38fe6294a41ac08f0e924562404c447231a341416147f393f226548018b9e8d5719e440444159cba3eb40aa8f56878f0f1c20a863f0d55105660685c517e90f1e60f863f1839) (q (ReplayFast.packedGroup 6 0xef61df932112410eee00c812f16c50af66d182bc8767085c1fd8746875345cc315439186d60fbc20989c718be13ea1c4c36d10950e1e3748bc904790da62098bdc857b085c15e8b5c86cb079c8ac42e9841a4ad2161c3470c59059e5428167132509a62058bfc84c7078c06342579f02160c35286ec84a70244918422798e2296a0f5c953099e24c20bacb8f180a133c619416b95fe2c842678b1082971cb49734143809a0ba2095cb8502562dda099cbeb178504c60a183fd0712095c1b4412d81d21482095c56516f9007e095801f07e20d941dd86e90259007e09583c9003d04b614288e1222e029e07c8732803f04ac1dd801f014e0a141b188e10dd20ebc0f2814d208a14e44db40a7803e0eec095816b014e17541c583630dd20a1447083af0e6622140f28abd248e009400c80270cfa03e4082842119360c9c8a0812d0b160ae424b8268825b04c42d0401f825a04ac374836307760a140b58733003e19f45b3412d814e04ac374836307760a141d788e103ca089c36c934b0e66462c36580191a6a226492381eb023104ae1de812d0296298c095412d82560fc41dd9117021a1f2426c814b02d604b45dc809917de258c78e8bc2825b052c09583f1265e094c1dd911709b20d945c382631aea288c3dd80fb117613742dd82c302d619e434387c91a1a176c328893e825704cc0a5812b07fe05ac05383bb12121f24997810d025a090c12983910a224b0415c893d02ea099651184dd160216ea0bac3f717a904ce5dc812b8256052c1d4816b0a220ae440f412b8752052c36c812b02660e1c0ba86ff15c105d61d4814b0a1a14441dd816b0b0e16841f0413382560eec88b83a90fee052c129826511e21824382850d06c61b649a586c1124904ae26c83a9029614341b183bb014e34d499781330e0a04ac35f854502ea2fcc1d583b3115e3b9464243b38a1a34b42888c93043e161c2d087e482eb09f40ba43a9875205ac5b343a98752090c0a5826502d60e421d4c14b07520d8c1dd84d9014e0ecc4578ee515de32121d9c3a902d619e434380a702960ecc285821f0baa0e2c4ca8fc2876704cc1dd84d9014e2fcc140854c84cb099421543a9877605ac69a824304ca0e4661d899b078904ae1b1814b16b204ac1c38733085609f423d438d8b421152134c9f318222f346c6896e829736b40a541eb851a2074038414b82962ee41ff87c902d64cbc121839083430c9c2d3419f817601c20a5c14b07e20eec5c983651b621eec1318c65192a0eec0a58b93033e0fc41b28db10f760614132841f18ca04340b580a723160ea40d0821f03d636b44538895140e16841348c671ac62f9a0f5c14b0776067c5c983f106ca36c4132880883430eec0a58b9306ca36c40cf83f10f7606141d4841d083e35d4132826304a61c040b5865113421a1c33a8d190cf224fa0cfc14b07762e4c12983651b6231941f88b86829736b40b586d903421bfc1b1814b033e150c26c80a70c91067e0d0814b0d822b14686814b034205ac26c810d033e12243f9414b833e06841dd836302d61b6488b8d350486094c132826302961a5c28b87f7071a39b41d981eb14b50e361dd91171a6a05ac12182650342067c0a586970fee145c360838d075a0adc2de81e7136d0e3636083bb1a6a09940d0819f029605ac26c826304a6029c4b580c5071a009c27085bb222a145c37b8a530cf2266c53a8c4e871b1b048a38187098e26dc28b867914621aaa0a5c16b1a6a029c2988ee50b16155c44c84c308ee087c3d0814b04032b2c4bb414b856e052c4db41eb856e117a0cfcdad033e07ac68684a283d7067c1dd84d902d607ac37284930b3e159c69a824319aa244c403902883d7067c0d086ff07760d8c13287c9071a1c2c8978200833f068437f80a7077613641b1816b0db215f40958d870c1a206c503854303d60a041d583a71036361c0868fd1155e14740cf919a83d714c43e780c5027e17ac2de419f8bd607ac0b189f9033e258435689768d5730cc617880723491836099812b034209943e48bfd08fe22d22bec1a10a620eec69a855704ca46ec97d9146834336b4053816b09b2068432442418e720a9a100c6230d7e21fa0d0c16b09b21abc100810d0266068412982410ca21fca120c16b0342099412041a1840205ac26c810d034215f428b87f28afb05ac26c86af040204ac09981a11956090661d8b9f16e23edc62341a187760804099816b09b21abc0868363014e09040d0857d15de19422becc3b021a4d040d086790d0e00145f9880b1fd23b6462f854f206e4214168860d149628747918a368483029c997870b026604ac0b584d90d5e04341b1867b18e2188c2a788f5101609f4120838b0baa087c2c3857d13e2456c5d342019b5a0eec26c8d3504ca090c0b582010faa1aac28b88e5111d1aae12186ab0dcb231c37247d5877634d40b584d90d5e0994131825304860d3c23086ab929e30ea100c3bb1a6a0994121816b04021a5e3ea8c3a8403029c0b583bb09b234d413286970cf21a1c357826304a6090c1a786ab0ca20e2c2ea821f123608047e146ab88c2001446b43c58d560f1245ac70b116a188c03e8c70911f2e3c4f38a41100e0b623eac94f0faa36f46248b9b1d462f42403ca491865150e5fe8a2d1b0d06862a186970402246447781a1010e2e6c5ca8acd0bf6) (ReplayFast.packedGroup 6 0x213c06341f7877e16144c088c281b344642c385a1077e108c06c90271d820b7420c841b08264af47d480cd081e189c37482850b063fec0fb82cb068e40f418183de83ef0efc21182c1203e303c6b88783115a40f414b8fd920d60b440d381f6881f16842c392bd11860d4c20742dd877e161c2d090271d821614461869306a640f406782dc81b344642c385a1077e396406c88c30d260d4c81e80d305ba106420d87d5081f1fdc39e881c85bb40f42119057088e0c146828749067641a43bf8789081e1a4483640d9877e1ba414289970b06161406c901f05ba316a06cc58508360efc1428ffb132e39642118c6f1ae246543c1872101b23ea44a28f150c5a462c09f813510be012c3f240d99ad2087406c903d115a3b022c2c3bf050a3fec3748583132e189c2119057107616149959045068e372c3b78f8518ee407a457ce5b20be3eac83c88ae8fc71754565895d1cb63eac7c38c811e2d1bb62b18847057115be2b786ec879312141e4861c8007490c00187e284db2a24015826d12d1235636589a92139234e154890282eb30cc0ba8fb086d319c41fc834710261e3c64b894b06d1232e33882610daa204c4e2925f21c91bb692886ec917704e41708f28857b085c18b83fb055636b415e44b58a8e00045aa8747068214621a6c6d50969000688c88bd0272142c52989f9173e021c000920115ca274c15342bd857a19e41a68b74910721f440f84a2903722ec2ffcd5f13020fec40d45618b8a158225ac6e918720a142ff92b111064d2a246c8d30572167446586d50dd225ec61c84b50bfe160c52d848c91970e4446548d38722232c468c6e918723ee414285ff0e064d32465c679046f313459e8237188d22ee45c88ba918f19a45c8848f0a5600aa45dc35325b61a445898281126501b614286e906a6150c08c89330b0601b413848b9a2e643e245ac6ff0a6219a44f28a391612380440e487da56221f41a0868c90fb0a142ff86e90daa4ac4441887d2642382c227861d263a0e4a457c035142114ee26c88d10a764cea454cd9f0791229e1b58bb107cd227e13892d513d50eee13891bf07752256382882b0d961dca053c6e9014d110e22183ac911f429c83e487f944e04744c443c7878e293a425c82b2212053240fc40b11e120767198d6090370d4c2c28981088e34143488cda901732fc2a9480985f20bf411a836883ef28ec47c81f713111fce1c587f28fef1c2c22447f3985227e44bb8bff0ae2447a3eac0e7043911ee3a4847a8c93118400f860b133619221b8cc750dae0dc414f47c987f61b5c1a38351086e1f2483e8c4301f631d496447cf825e2b8c2ab47c9868e0d4421b8fcb10ad1f06138829e8f431b2c8f08773a08a26da37bc4810dee09f41d684190836143a3a3c3fb0836364a246c5d50716422a1d9c12f09190af65aa82ab109e0d0420d83b305791cce36586cf26951cb63969045003e2f9431686370ee10d9682283650ca11cb614281a192fa23841d688550342236237bcd730a6249cc094826500551ab614286e9003201bc243873305461b3c4f5462d86de03e431646ab956a18fc55646a7809a324a34bcb2722e6140a341ca9d23962a0233ecb9f08da2f52010c021005519263248fb5148d194629889b68c93432c7da8aac8c5b0a1447046119aee35cc2d0848708ee130c465802a8c1b2dec54d460780a209c2053c0a711c116e603f807b05f1094613e8251053d09ae13582a317e601142ab45a784224ad22c5c46b08d22bea2c2c2850dd2111c41d88f323810f7e1ef83348047005c0118499175d0bce062869084bf01fc1794057812e097c0378487025e015a2c1c02506da09f4399457d9b524aea2b9d12111aa05ca22dce5f0545072e0e5845b1e59072e0e581cf1ea913ee27d906a88cb45a48dc445581f21dc21d9c53108a90af61d982bd22610ef6230861082cf01444d68134802b007c00a41118e4601a200ac41f077a007c00a8111034e059c124c6f30c222d148f34167834e482c5344111803e00540d386110222059c8f3811d0dde1b7c5b9416794ce2bac5344111932226ec8f3853f0de5005600f8167034e160c2b981a7079a4d1c7ef91e70c220924086846108ca35cc37786df13ae22a45fc8bdf022200520b3c585034e20f42be81a71fc21bbc37984610d4e1b7c2b18d9b14aa2a140b390a48afb15f47f04585834e18448f38461021a48e42c1c1a70c2211b457c86ee8afb1bbc23686df14e515ce90186ee8a9b091c16a425794fe095c52f442b803e2a4a12bc2572542107c1dec90513d2259443885b884af069c12b83470779095e12b81a7254214e42159347131623ec4a485b888570efc2c891791406243c549842b0aee3b0229cc1a707e21bca12bc1a72542095c1a39323082e288437642578a72095a2a1c3532645095e5418a7104ae243a29cd34723ce28a408e898a881323ac8fa840889f7227c5d1934711fd00860108c8884ff181c13f43898c0e0e2226cc53316b50dc600f8d1284ff0dc413f449780961f02244c4af0ee502ae06980aa88f7075c8ac445f837e03ec62144559e4e1a0a215c99f010e29c21d4c5850751107e4a692690c55107660989d087ff0dac9a883e687fb0a841cd82a687ef232420143f187e215dc2b9892e87e328cc4a843c98d9623b42ab43c5920e35dc6cd845117f9))) (q (ReplayFast.packedGroup 6 0x3f61df806d2232015c2ce82b91e2a000c037810901fa0d1c1a982971fb241ac0d381f7187504261df9119057216740858dcd0dd2127414285850b062c2420d87a114b503f61df806d2232015c2ce82b901fa042420c841b161a446415c83bf0b3a04fc0b3c1a720d504fe1df82b90b3a2132085c5d520d22574521811b176e2acc5de41099b9a036422383ad021241140ec89b710561edc1f040fd877e01b488c80570b3a0ae478a828120d6069c45e82e9161a213202bc06d000601bc1df80fd093a0a1458480a700ad03f636b806d000601bc88c83bf00ae03f41a38353052218a406c810b075a106c42b813f047e0d0428787c8827f10dc20d8297026a04fc69980250ca2316c3f981a71f123b0c7d68fe5032a262a085d0450c6e4bac9898cff01ad03f61df806d0006015c0b3825d0832106c58683bf00da000c07e806f0396094408541cb81fa059c1df806d0006446436b80d9053e015c12e841b083218a41b88e570db6072c328931d035225342a541cb94ee086207ec167077e01b400191190dae015c12e841b23164784314806f026a04fc07e86510db629dc3f94167877e01b4001816700ad061e4a6867882cf09f403781d1021713142be40578dae01bc02b827d01b2202a02bd09d0cc20d3a001c06d223212a41df80030dd20a1408c8583068e0d4c151860704e21ab40c3400380da446425483bf0846015c1a383530216059c15c859d1cb2061c09c81910316106c21b918b1f52000c7a9418b899a110a0c3c2b90b3a396431484231e2a00c40c384371f5234541ef92050322102445e41879ff60eb482b90451f0a138c640901f1f52372c0ec8cf282cf0efc085862900ae0d4c1a3806d0dae03640c3818b0836462c0b38129187a072c11fc6f70ce9072e0c88437083644641df84230baa44c43e48393039612041dd416782ce0a8a0c5c3bf075a462c07c8747077e1fc20c3c351068e0efc0c383fb04de10dc106840e830f0d1c1df8423047e106c217843705460b740c58651030e009444f423f86a60d1c88c83bf075a0d9411f81d904ad08fe0a68557004a4b5415141f7878e091c355410b8216015c0e883bf0e8e09ca0e8c40b094d042e02b828906820d1c88c83bf0846042c15c859d1b9a41ac7ec8f15034e22f40c8817b1a2a0c4421b820d208a0eac0a690571f0a041411f92232622407a0bdd2d311f1042e02b827d00da0efc085922308260fbc45386c103a205ec2ab8c751a5d07469119355062d042e02b828906a20d4c1a3806d22320efc211810b083610bc21b83a504de2b2c0c58d730eaa005432489628217015c1a3828906a20d4c0369119077e042c1fd826f041a07dc0e8426f837206fc447924d0aad074619481d083ef19440be861083a3175410881a720de1a6c137410b80ae0a241a9806d22320efc0e881f704ae0d94308853106de042a12bc3bf0baa08640d38fad1cba41bc78c815b12b908661df821083ef01b402b8289068e074488c83bf03ee0d943aa85311596005447c8963152a24320fbc6d7077e108c0fb818a83a30d041a99119077e35a4419847b055e0844914825680af0efc02b82a481b31b04399405781b2106c20c9119077e108c1d280570572167472c8f5303a204e40c88b4d00063ea20e8d03d1ea608640e9911520d1015e06c83a5074e0e8413e841b00da44641df84230dae015c3fb8d5f03a20ee40c883fb025e04a42be802b0a9e28b415386070bb6202463381a90422072c1ddc1a7082a22ba1dcc3bf03a2036436b83a704fa102c1538607124e23021c9c5d5071641e44bb41d181b201b41df805708260e941d383a1083644640e883fb0372223c0b241d1877e2b2c211818b1aaa17d4153824312ee069c309856e8317062c3f140578dae03641d383a104fa104c20d806d22320efc02b808f0ca20744153849b00a2427436887b50afa158c6f482118d0e17541c583b883a3181c153405781b210c436b83a7074209f4209841b00da1f540e88057213a0d3c36884770c11074613e83bf054e32c41dd40d9877e0a941df844700da446414080d904220ae42ce9057207a3d4c0e882190272084c17480c684333d4c72c83111e2a38540768ebe842301b410883f9077e0e4c19e4211877e0364157827d113e0a9a06cc3bf088e446425490450c6e07640a68105136e175406c82b90b3a41a482b903d1cb23e1478a81d512ba290c069830500ea00c408d929b0a0a276a06cc3bf088e07640a681050c6e0592036c06d01b20d4435440d980da1294142851280db08441df84a501b208646da806d050a106c20c85f3085e1dbc47086bb19f11dbe1df84a5043236d41428211083617cc217814d003221bc5f945f3877e0462289c3bf01c624ca10cc0d90422106c20c8219018d084606c83bf0ede084422383410be62bd40f3883b0949084606c83bf0422144c3748285107623cc0a6451381b2084469083bf0a2601c400c814d15520eb2289c0d904220efc3c79119103a0d4c0028dd31b1e0d041a98512903b0efc3c78d2115520eb43f2c29d029a009400c82708edf03641df82ab2232167c3b7844706a612943748285107623cc0a693030eff207c24f476f8be20362207c3ad05460b76437814c83ef0eac42540d9a23216842c380d907f60b740fb43df838a070c7a990451f090b7620d8419077e) (q (ReplayFast.packedGroup 6 0x7947fa80c5009601ec7fe81c901f20dac1b68363161204d40c88a35070e3fac45983d102e22b5c2d484571ff105c61e880750b9605c21c3d26f0581040e3fc810302990dfe3e68f7686cb3e741b28e4c86e3411479e436f895e3ffa1b4c0e301d20a921b2c7f902b649b4780435194a216b47ff434f99b2335c38641818e360602136c3bf10f906f65bc81bc82d305a4564424b8802092c62a807d1b8603ec13089688497027420086710daa09b400f834f004e007423e880504961c342f8845d0e0240b45b1434f813a100433886d50e1a37f45e7426d86a20d3c295826c869f039c1a7426d86a24df41368cf70e92199a1a8c401173205ec9af434f8496120c293434d8852109c0f683291b864aa459843498a2e03da1a2cfd30e190c5e15d82f886230f2407b42e99152188216ec3bf1b690af60688cd0822f0af44c7811714c10af6471884113690ace00f883c8557010c684870d1d5a142c159429d8b6e137a144c44d09d21d2c879808a84f3153c80242738d562a9a03bc07718b109be4d9807b0fd509ae2d285d484bb21fc5004257803e0002128cb4d0689086637786df1691084684c86ee83ef36b4495419f802e067a0e8c6bf0d9a486c1a4412fa5720fb201ec1a70dd20a14108863d007a0ef40e882110d8e14cc0fb8b81025e48e20fbc4f90d8e19dc14282110d0a007c36b82190d3a07dc82682a1055212f42ac810d13be479c41e423f83e20b1210cc40107ea0b141c481f78486072a01ec28504221a1400f860b00fa01fc05d80c1007a150c51281f70d9e4742108c6cb03ef0ef40e8d2350aa1072e0d38fde83170dfc5f8417b8d8a4cf20b3c2471ca1052e2c8817282930134756871d223904fe178814a8217300c3ec810b10da057471b410b8fb21f5c71340fd818e157c0ed82ae805b042c07e800121a6129431386e90df6160c2c38ffb07c2373406c81490c5a217c0c8813f0f2604ec718847920ba00b47ec8ec10dca139c0b392e91cb1059e13c80cb26c21daa09fcb17027e47320a4c6fb0b0e0f8478a8d77117a052481381a1208a30c20a4c6fb0b0e0f846e680d91aee3c5445e81490dd2160c0b3811903420a8c396834b208a22548df87d3036d059e78a8e5900621bec6bb88bd032237347fd851f09ce198c0b391bf1d82032c04583870e5e327c80f4167853a3f643f0817b0ff6345209fc365083a44541d6410b8dd616845bf816681fb0a142524001877e015c00080fd0a2e0d3409f894d021504fe1df8bcb11420da2085c3bf096903f61df80fd0bfe0efc88c8b41034e167415c834d109903f61df848511a246440e5406f898a1542036ccd5175100061df800100ae01bc03688a306a62bb4152406d877e01b402b887d129901be03681a7077e44641c6406d877e015c36a800101b201bc88c80fd00da09ac084c0e31ca903f62cf8567108e04e445e8f1480df44641df85a10b0e206c88c83bf10fa2132036c3bf00ae000488c80fd11960a94151835306a2099c43e82bd013e27e4036840b094501b636a80d90aae186c42b8d8f075a41143ee400180ae0efc13e828500da0a44146810900de1eb44a6810b027e2d541b48000827f0a1488c83bf0572167409f849b109904fe0c5813e82171eb44a69119077e151c2428a7b213a0d3c33f821101f64b72084c28d050a409c3f48c5f077e1fa41c89119129a228c3438679167a408a036c05722320efc036810913da074409c810b034e33ac5a0410b877e12d41df91190dda16740c5810a83a30efc4f682850a8e072e0c5894d027d062e1df85fe827f44641df848c821301b402b9119077e04242cf85670272211c07b895902170efc14283b482130a144a6828500ae44641df80fd1196042407b82bc82130efc02b88cb0722312c88c806d050a04241a98289203a1a1c33c90231fba3b141688a528213015c07e8281077e169c3b183bf11960e446259119050a220c8bc86870a9503f688c83bf0b42161c29d83e1116a147a036c28500ae0efc03689ed01fa0424142894c82130efc25a9119077e0ae42ce881b109903f602b806d050a25342428d730a8e0a1488c83bf01fa0d4c10840fd84fa0efc1538267069d01b602b9119077e01b42cf85671e2a03f41df816681fb44642b3859f050a0efc45e80f7109901b602b82851f9a128a02bc3bf00da000c02b80fd021204e40c5874719dd0426001806d19ce04241df80fd0c52015c001806d2232108c155878f02160d4c17083ad208a27d46628f19027e372c434899a821701bc1df878f075a169c0a680250f81042607e8057000601b467383bf08460aac1d690450212042c170813f9e023c4477384e31e09042e1df862908b504261df878f075a169c3f240fd80ae000c03683bf050203f409c87470a3103f61408ce3077e1e3c07e8109034e13ea084c3bf0f1e0aac1428281223222f478a884502120d4c14489871e323bf431f817b12b62fba084c3bf021103f62b18a7f077e0aac1429119117a03f41a9899b1e3103f61df82810211015e1df800300da1b5c2c8884700ae03f406c8b17026a03e467383ac8213169c28c40fd800601b414283bf0b22211c0e8805791321e2c3608535090e160c50d4003a2320efc00180570572167407e92e9027203fc07c80fb02160eb420d810882170efc14882e9021341ac0d389b707c1) (ReplayFast.packedGroup 6 0xd9c09841038032040c2f78ffc808b011400f81348207023c7bb802f1ff600ec00c85df0012156c2bc874d0f52163429e8102814700ec00483691af6224475592090d0208b43e8408fa4d200bc01d81470e22023c6cd80a2828f05c47fe81d3005e3fec2ad92691fee00247ce81891c9a014c3908cb9028d062625d8b4882e349a4017803b047245542a880a3827204dc0288b9280a700d423a402f834205c40178ff700a6153c2278cbd092a19bc34b402f83820da400c803b014639340d08eab005e032c2ef80090be217ac7ce8ffd0392073c7fc8505089a13a40ca8f7703ba082c0c481d70f3d062621180fb1ff200ec6bc8d7b09aa135c2d2818d031207847fa84251fde00343f08fa507ba1e720eec0090ebe075e5288d28832b065414441cf82e22c9a0e0c2cb06d2006401d80a31c9a0684755802f0bbe00246bc85f10bd612e47ce8ffd04f607241188d03032a3ddc593849f01f611643d141a186d2006401d80a31c9a00246bc8d7b24121a0433981a11f8a00cc2f885eb09ee1c347ce8ffd1ff20bac17280d10392141403c8fef1fd60c0494c41a186d200ec9048d791af60bc20b8c0190b22052601d8102814741fc2c88102807700ec75581b51af235ec50581711fee00ec75581af1f3a06a47bb81c3036a012c0c8801906d235e46bd80a303420b2c2ef80091af235ec7f780d5040e1d7c3b381490e1a3f1417380411fd63ffc1158cca82e300ec75581af1f3a06a47bb81c3036a012c0c8801902e21ce472641718bbe00246bc8d7b01a2081c3af8a5102e23f149a18fef03433424386417189fa35e46bd8148807700ec09dd2691fed022e7f588591fdd00ee01d80cb019a39341ea8f9c8077006401d8ffb01163cf444381910bbe002472685f11f3a04ec3f7408b80763fec00c81910bbe00241b480f924d63ff40458e4d0be23e740e482070277043c3af408ba0fe164409d403b88c235e46bd856300763cf404581a11c9a05c409d41a19eee00642ef8009095a2244393876110c218dc7ce408b86e200ee2b1803b032200642ef80090382156c7fe81a103463e743f7875d235a022c27384e920163fe20d0c03b032200642ef80090342139c04587310ec21fbc2f78f9c83433ddc00c803b032200240d0808b104e1cba0d0c141108e13a47fc90f703424b920e0c03b03220704398808b09ce13a49498ff88383064400c85df001243843b0885d0fde3ddc0d18f9c836712ec72641b19122032c6ab40d98af61a0a00cc0d900323fea06cc4b901b100662b18019139d04fe726800900d104ee07c80450275043e528928d1ffd036606c801906e63fea06cc0190b3501c6038935b12c501c632088348073069c7ff4019807200646bc8d7b02e1006600c8369227900e600c836910c9006600c926909b20da46bc8d7b0aa21b0436586cf0f1a129c7ff8937002621544b689f48033139c29e8d7b0a9e006425c921316b206c410f810f0efd00667fb88871c9a3e741b780d1097200d400480650e461d94652846e801300e47ce80191c9a036425c80191c9a00e47ce83690be201c410e81db043e34140048eab1af235ec72789c309ce19ac1418d8f1fe23fbc09f8785011a0b3c7e28e571fd504fe01c8f9d06d217c4038821d1af2087c6bd80191c9a076479e81511e02043c4e18e4f0cd6363c7f781390a9e3fdc1a8872e80e300e47ce85f1003235e46bd80710362435425c83690a4d01c601c8f9d0be200647268d791af63c040a88f3d112e0fec03884bf045e2b84909407180723e7425c8070803300e47ce87390032131444380718be201be0378b3f0b4501be2f8859b22261b042ab401989763fec01c8f9d06d215140388f010032054c0374075827204d407f8550801300246488e4c801306cc27b8ff909fe139c09f80391f3a01d40d28f77035e3c0407781911af235ec0a8815f1e7a3fec44b81cf06ca49546c78ffd1fea3fbc28285a9060a034c00441b380723e7403a81af1e023244726815f0ffa3fea09fc0391f3a01d40d78f01036606946bc8d7b0be2282c3868ffb027e057c726804305da0a7a03ac0391f3a0da41b68e4d00ea08742f88ffb072e057c780868f0a16079203ac36d1c9a016438c8ff700723e746bd81c103ae07740ed81d91eee3ff47fa8f3d00ea0544780833f0d1e3fbc27384f701a60c147fc844d0a0a45bc3a5436d80723e748138043073e131400f850b1ff615cc09c90d11e02054c79e436583b20d920e7c0391f3a07640e78ffd06cb49ac08287730ba90d8e0d3865883cb012c0d79153021e43c206ccffb072e057c31b8f0080df470479e4039807239340378f3d02ae053c7fd88871e0101be82280391c9a0da40378f0102ba3fec06c801921b10366262926b1ffa3c041b481e51fee00fc7bb8193204e01c4755801d019a0a247fc926b1af235ec06c914083cb130c0248bf3052e24ca037c0391c9a1ce407c80391c9a01141b4801f25d201c43d289f500dd05c606c85508073056c0b08f011ff600e40538d7c8207007c09c403980be07b40b08ffb06ca3ff40ad8f010ff203e406886cf0d861b340818eab005e0e8c1b5836d06c63fd413c8ff701f235e46bd814d208a03047bb819505123fe422b92e510c618f47e2932500723faa09dc01f0275040e02f81ed06ca056c78087f901a2016408181df1eee))))) (q (q (q (ReplayFast.packedGroup 6 0x23a056c02f1ff201e49348ff7008a14140e48063014606ca03bc1df0b8600bc6bc8d7b093e129422c86050b760c52037c0ef032616a43ed8065a2022222031c0631c9a12ec1b486a880c70bfc022806f00ca12a400c8f0106d212e47fd8fff1116004c79e8063018d01969348ff706de49a402f8077015a00647808ff7007e00241b480650e4e1d8424f845901fe04fc2ab8191003e045a07fc52111e2166a031c02f1ff2077c94e806280ef39347fb80191e0200247fd853f095a156448f406fa1c21c9c09b404582763ff4037802f1ff20114283900100ee3fec00c8f010286393401884750e4e1d8439187650e4246ac05a83690a7e113423784e709d2132c2648eab0f9a01ec7bb81e3139a031c17b8feb01fe3fbc0c88df115e23f120a1c06f020701dc7fd80191e0212ec8b98ff70a7e129424f86fb0aaa3ffc0d38b38811f00647808ffb0a7e00bc7fc80091e7a03b481381231d5501de7fd84a922e6023c7fb4045808a12a403b91731fed01de0378ffb011e0116081900100ee3fd40e3806f1ff63ff40178ff900f200647808369008a393401880d108ea051c3918727060a22cc8d687611fde27340b781e31d563ddc16f81930e7e013c7fb40458206400403b8ff500de3fec7fe802f1ff200647808369028605c4022830511663fbc4e6829703c63f147bb80ef03261ce47ff8ff70c1e11343ed8a6b0f321d0a0b8c06f1ff6006478092690976127c7fb85550a7e21da0a1c06f1ff6006478080091af235ec06680d51d563fbc021869f1a123ffc14b873905563f1431290271fee39a430781730a7e24ea022cffd0206400403b8ff5038e01bc7fd802f1ff201e400c8f0106d2498c90e87b1235a1c7c3ad816f1d5601ec02180450322064c04f8f770596078c063831b10e63fba022c1c7005e3fe403c9263235a1ec43ad816f1d56473c3cb800919a201142ef8fef061213047ff81431fed05be0e380191e0200240cc8689008a08141658fef084600320a3c059028d040e081813a828f451423a410380ee3fd418981c700de3fec0178ff900f2006478084610a7e028c72681470206156425d8876820701bc081412389d2048a0a3c06f1ff6023c0a34149a6ca498a0a3c02f1ff201e40378ffb00ee3fd40e383130146393400c8f010a7e11840a380cd01aa3aac7f780431a123ffc25d82971f8a18942ac852c828700bc7fc844d00323c0429f803f14d611bc30784e702863f120a3c02f1ff201e40e383130146393422680191e0214fc01f8009239e498c39b87410f2e47b43ad846f09ce13a47558043073e035c0c882cb008a0f4c7f7800f1cc20ad47f540a380b212b4068914500a501de0378ffb1ffa00bc7fc80191e020da40f48e1b1fd649a47fb803f0a7e11340518e4d00b212b406880530e421c8c528879b0eca11bc2748eab00f626cc800807709b6070c0e285a51eee3cf44c6888481470064780806f1ff649a47fb853f1ffa00bc7fc800906d2028c800916513663aac03e84e9024604c60778f76814749a47fe81e906d2386c0378feb005e3fe432f80191e023fec7fb853f1ffe12ac25d8559166d01be7fe801900dd022e5f485d480df17ac25c849f094a219c7c88598805f210c017404980121f1a01cc5f1098a01ba017c02f1d5613dc949402f9ff600647808083006e00bc7ce80cd033205247fe80391eee16dc85c8ff70a7e012479e8c870bbe4542024c5b7028e44fa01cc02f1f3a0064780819902621d04051402f898e00bc01c8ffd1c9a01247bb85ef22a1012622b80191e02065c030808a805f3fec00c8f01001201247fb8fff0a7e1bf42ac802e8293131c40780399c9a032c01c8ff880c7006478081d903be0dfc7ce40399ff6393401c929300323c04018800906d235e46bd84e709ee13cc27a8eab1fee12b403281b10e4206440cc81970f1232e47ce8f7711162a7c1108f3d05fe108c92a82b71fea0f340ea840c8073177c7fd80191e023934018800900c61c9c3ca93151fee12b429f80390b1d022e04080191e0200dc00488910362139c87b829d0b4a022c7bb413f8be204fc7ce408b80323c040cb80ef0e421c8c39d91ad02de0064780819706d207347fa87b318f6022a0a3c7e7110904fe00485df0bd6081c0e48ffc826f00644a28f0081470064780819301de00247fd80a307a639340248ff68263006478080ef03861d4c0b785a521e903fe004831b064e3fbc0228ff48093114402484c12265028e00c8f0101a21cfc09d404581aa245201dc4bd125100be0d38942803349a47fb802f1af235ec00c803b0aa21b0436788110f1a39342548035027d00ee0228f3d01f249a47fb802f1ff600ec4c28e4d095a028a00cc019093e49a4017803b08b2154468640198e461d949348ff7005e00ec00c8369095212ec28585171c9a1a047ff86fd006a3aac07f844b08ae12747fc84e9171a11c207fcfff002612ec0228f3d01f235e46bd80ff0d9e1b0c43182a281ff0da401d80190a161a047558fff00261c9c3b080451e7a177c00486371f3a21847bb82b7094e1ba46674045808a00bc93480ff0aa20522081c08f1ff501169348ff7005e3fec022808f89563ffa022c03b011e3ddc0818131008a3932098cf9d24d23fdc0178ffb007600642ef800906d2014c393876110c23aac03d804b24121a0409b813509b2) (q (ReplayFast.packedGroup 6 0x2702077c1eb12dd03b628b853881ab254c5da858116a102b600f83f68147145c57693768137007c17040858a2e17ac33485dd013603dc37e8d8317b20a54042409b8a2243dc33485dd03d202e40f1809b1722007c36a88c914ae22e417980a30d464c2c89484030d9a0fb2051c66903d2079c179887b0d45026e3348d610bba0bcc93490f8810b0bcc35140218be217bc33485111c060214010809b23861b54382866924aa10140f6842910e9026e33486d50a22380c0428705004249540ed86a3063210844df88be810b19a436a870d010a220439a86a28043028c3348517263e008472a809b087a1a8c4a381190d21026e01082610136145c050801f080502866d680f68137008498f86690daa26fc8ed850101360282051c517263e36b40108669070210ec5c8880301ee295c201850101432a7c4ee40219b5a008204ac6010c45022e70189388043022c01092f70cd2145c30f80f7147e140463d883303a1022e1a980218042022c047c24125d9022e21a843b010b1b5433493350a220d12032c0c30d21008633486a325ee145c07b851d05e6086a00dc0210cd6006c03286ff02fe0fd438686bb0f750196042808b0036008437f866b011e0254021814500ca026c28a809f931a277204dc23514ad022e0428021012a006c37f866b011e010c288809b0a62022a042c01b00421bfc335808f012a010c04289af013719ac28689bd0d4e140a04ac0951f262b5446340958cd6008400d825514ae099c04a8a230a2239b204ac52b0036099c3358b032572231c0c283ed03d2063c555873c8037006c36a8f6925da123c36586cd0d7e180c5818227030a1912032c66b00c901be38686bb07c9019600b8ee50c2d006e00d806f0a2239b403283430e7a060c04d91150b7d0196010866b00de019400d85111cda1a8c04a809b0e7a0c9415092011576140a04dc183154625d204ac51513660c9c2df81830e7901960bf809b137d006e03786ff0cd6023c04084dd010a16dc04f809500360194097409f810a1b0c1f6806583d2019204ac66b00de1bfc04780850b6e026c0408095101a19ac39e818f1305026e38486bb21d1025677d86ff0cd6023c04285b306d61b42047c6d920c901be03784dd0a1a127a037c66b0dfe01bc38683db07b20f742e085310a6e025428185110a1a126400d808e812b0084335806f137e1bfc38683dd07b20f6c28a809f00361444047c5bf059203142ed406f8d7216ec4ba80658a22176a010c06f0cd60fcc37f870d13c6093418689a5004201941a586bb07e60c3433582f9151a02544d986a280ef2ca461481fd13f101be01083f30cd61bfc2db870d07e61aec77f904721d2145470d406585761cf2010c06515aa3e4c2dd86b90a6e01bc04d802080df0fcc4d2866b0dfe1e7418b873c80cb007c0424063917a20b202dc6d51c1d012636586190aad0116200809d037a0bea021c029003a09c201fc20304e500ee6d68bbb034e1bbc36f8ba08073167415c8e10805f343c4464019817e0c6c49a4009807e00242598ff6801300fc25480191e0200e472680310012044400c8f0100863fec29f8009007239340178ff9089a00fc01884a91ffe12247e2803b1f3a0da43b2912b08de139c2748eab15e206440d2813107a5010e25c803f807e49a47fb803906de393201fc009125d00e601d8f9d0032040c39c8038807701bc25c806f00c649a47fb8045039200bc7fc80191e02002401f804900863aac06684e9220a0284397872b0b8a46f4329917500b23cf472681df0075010e021803e809300fc0178ff924d23fdc00c8f01008a14140248eab008700bc1b48d791af6010a024c44d09d2441487984d48087127c22c801d004e010c38681ad0f46340c04f404389fe09ec6c5403f807e00bc7fc92691fee113402280191e023ddc2d488890eb219743a584e908ce3aac3e690271c9900fe00c8f0124d23fdc01f8045005e3fe400480431eee03bc0c985a900ca0482021d2691fee01140e4802f1ff2006478080091af235ec02485df01423aac02d80d101aa39347f780431a121c34175807680b7002400c8f01005e3fe402281c924d23fdc02485df01423aac037805b1e7a458c04740a189d21dd2047c5df00c600bc7fc80450a0a07242e180790012393402c82bd0322485443c85ba80b701242ef80191e0249a47fb803f005e3fe400483691af203b4643812303223aac24f8027003a11643d180a1105e027a024c3690a4e49a47fb802f1ff2006478080091af235ec02481df1c9e3cf407681231d56016c06880d51c9a3fbc3ce834b00ef06b4900405b80323c04076805b09ce018c0178ff924d23fdc22680450a0a072403c80091a7a498c6f284d5093e17144788bbc8093018c9348ff7005e3fe40228505039201e40048077011e028c05680491c9a016408791ce80930124755916300dd02b606a81f903f63fbc1a98b04814701dc0049269011e239a024c06324d23fdc0178ff9008a14140e4807900323c04066819909d201240a4408f80322b742ab407780de49a40f68019011e01dc2ab91630fd9023e03180191e0249a47fb803f005e3fe40228505039201e40048e4d01a24a6203bc06f24d200bc1b48d7b0a4219ac28181ad14da1662037c063005e3fe49348ff7008a14140e4807900323c047fd80a31c9a01bc7bb80ad00ee) (ReplayFast.packedGroup 6 0x66419587210e760464213830f0616002462f901482330cac17f8423059603a400683591bae1a842139073061e101c18580130012048c3bb902318963d647c581df161a26fc4dc410980e207240cc80cd128a1c9c3b082070e4646b488284e7142a1c8401b80592532194c2e481092526418a084c4b9169104060d380fda5ca189c32c4057803e015a06dc1a7117901160868044811f23f409c809d201901c601e8dad11b501b682a8fa7084a40ea032c4f71b15018e1df8b54808f0efc1c8402d965a00b200bc001002e2312016c02d00c6019424d80470a85019639c90f8808f011c37480da80c700b41a98118805b126c1a9802d054e0a9413e8063002e019496d827080c700b42e68000805b12ec24d806d1b5a0d4c211902701fa0424813849b00da36b41a98423011e0a7c0168063034e01c475788070c862b1c1568b6880c7410476190211f3622b43c091ad1fb6018c520808d0ba2280450b84e7032204542348f19024e418207ecc47034e410476190211f360c044568a09148a1e0c3c082b11ae246b42e78009051a018e7ed808d0ba20644031406d98be01b207bc02b25724d1206fc60f01ed02b65928c2523ae27da053c20d020100b614880a7051a4a841e580fd01be085c1068293015a126c2208c4b005a01ec00980b120d6209440c85890f9500b6191828d0e724bb48e18b0d105200b206fc0fd014e037c149844081bf4afc06f8517033d037e06f8323244903f639c80a7051a4a84382843b07f6336c2188325027a037c15780fd25d6156408d413d8aa2000408dc13900263c7c78c40a7851a4bf40538cdb0a86449c39240a79a9a1122050ccc5198e1c3202ec05d260d00f60d386f30ac6288408d841f048600f40d380a107e215442ac913514ca1b2c367853304221bbc36f841711562a4c12d8287014d046e438803d807a007c08d883c807b288401e81a70ac63bac37784610dbe156408691e70855046e51081a7049100f601e8a5e8217007c088403d9442158c0d38fe10dde072c23086df0dba1b9c1218559021a479c00f8a8b007a144400a40db84e20efc2c140a190e212141f84071942e190c520403f821a0014038801f007e045408d80a1034e051c09f80db027a1e2c2c884871666411408540db821a01c400f803f0236069c06d814317f62e0c612410b8e72042a0a1cc470c7e2fbc03881431706306a0a1cc470c7e0284002813d113214c40ba413f834e04fc4bc8c46827f01c4086801f007e045408d80db034e04fc0a981410142051c5fd8143184a05146b9920f182905166128c4717f61b8461b85f7003e00fc23085e50c2a15741bb41438142001400988990f16164410b86c10d9e14cc2438a4d028a2c9209fc0050142051c4498013027e050c60d88990f16164410782170d821b1c36586cf0a66121c526882b1632051613e8917076d050e5f78b8300e104fe00280a1028e311c038863f17f61b840a28c250ae204fc0a18c15090247544d58c66828b312400280a1112601c409e88990f1616441078b890d821b1c365853124a620ac60a84cf1aa212dc71d4143984a2fec6b98c15027f15c42e290950df216ac2b040db80e2007c01f811b0142224c08a810d02ba053c0ad81a7028e00140a180db028a04fc2ac4145800a12f400284bf1ae617541128e3e81b700140f6801f028a41140dc81b70b6a1c1425e81490a92120475c80bd01b60534012889f07f905262ab86c10d9e248a0a3c9ef13cd051618f85528287430c3c5413f896e38f209ec00502960282038c07112ce257c09dc64b188d04de7998e4502a23bca098c8e90c2904be08d8a78820f0724284810680eb01d42ac40ff9b5a03fc496412382a2460a08bc40104a5014e256805282232a3c55a410f80520992081cdad16e203fe0d3821881ef36b45df40ef877e1e3a076c669062103565438be31b5a2a72056c41305060e42052c24705b5028e05181a724162b62051cdad15cd02860d38bc6813f459c8eb408b822a30b2042c11513c101e6595859512ed018e273801480b7165c1e540218a2e19a4288805b00f2018c02d8b030a22008433483531ac20efc28e8e03088e26cc2dd406380b619a428880791606021403186d5266a007c5c888031b5a02b452b91790a3a380c04f85bb12ea06142f580c7031e0a040458461120200ac4f2813d014222f415f89a281432804513825d14f1022e312861d0c02382a042c0a1010a016c288891d0cd219ea042c05b004201f403d9389036d01e6298845280c7018c375834880c7018c0d385110dd619a402d801f0a2e022c2f585671175018e00f8511083e016c4fe853100c6155c2058269026a06143a2406380b6144420f8ee50f8a11fc031805b00f214442f583c480f320e402d4063830a382a02dcdad0a2e03dc28b866916be1444076810301fe03bc00f80a30a2e02140108139117a016c031859f1dee345408581f5242a0e640b5832d253e45e2031c0d50fb2058490a8ef90b523b8a02dc0ed003e22f409c8511020603fc0778079014602140108e271c6a07d40f781f30a0a05ac09c88bd1c5a2b0c28e85110cd21b54349870d00b63fc42168d59014a06047178e2b00c638a418582cf10460ce2081c6690a22380c076801f0a2e043c45e85670205043e334851716bd040e09c859f1e4103fe4f989d9099e))) (q (ReplayFast.packedGroup 6 0x36b460c8a7f12aa15d45ef40098012007c54b400992aa46645ef400780be14141658009006200dc003869f01d2007c005800d097202cc2918029003a14ac138884905450036074831b003e003402f90630102466c22b883303be3ea47c28c81106e3c5415180f926620144989813480170b2c1df800c800f002c02f800710920a92003c007009d01763b88138809f12e45488d488017001c28282cb001637fc825804f1d9a01ec06e805d12da3c8483b80611f66013481582cd1fc644741778a0a80c3141405a80b7190225148be8f8f0e4206443c482b7079a103202ec2cb009e3b3406e8dff000e012c47b404f85960b4c1678fe3122240aa026c1d922d1002e05a804d1c2236dc6e682cb21ea002c98a8ca305a603c44888d6a809b170c9728457009a1b3c8229140809b4a4c31a863921ea001c368810510f2143450c814c806f142401885c30a0a001c02682cb001600dc42190351daa0b441678fe720a60a5483640378b8614242828007009a00dc972404d80ca09da01bc6e9006e210c70940378596317c94782cb08ae001c11e800709c2450427a83dd0e1900c6282850900623d944218f6a8063141405780311ea23d7c16584b9006e3d2c7b1804d06420c947a28f3f059e3a3c0278f5d006a1df2026c2cb097200dc7a5804d1ec6233c7a282cf1d1e013c02e8f5d0d2632d42d6868b1e7e1c843138aa0809b12e41658f3905a60b347478f45009e033201bccfd000e003421c8295261a0e0c31a806c80634b9405780b70596189c31d80370062210c7a0806100ce1c848ca8c0f009a0c847a3404d981e173c9948f46806f0b2c4218ee126623a446f78f4d059e0b4c7a389111e75003e3bd83851b49002600785050a1200dc0399089164e1424039906d0a0a422405780b7059612a42599083006a019c3909195001203e49988ed5009a3f9c1699053051e43bc809404d870a49fc718400980e61424282908908ae108c1658f2b01be013476a80091f7e039c0ec82230a16138206fc50900e602bc25484b3210600d403387290f4e423c7f3860f01be414c19781a70cb5037e2848fe7015e12a42599083006a019c39091950a0a422483680b7051e404c11487ff0b9d01ce25c80070a0a14245938065a0ce38246a44037801e14247b585090a0a210c7b2400f80be14141658037001e01947a68f5f00e63d1c16782cd1d22013479d406580ca210c7a5406585960cbc42184b900ca3a3c027805d1e720b347a280cd98c601b679c8f5d0c423d8c25780de80bb013c7ae84b9223a3d8c02e84a1005214ac00f91be80cb0b2c16982cf1e7224447a2400f806e001c02f8505001e01944218423112e01b46e484b9016612941d18786816712e424f40658596418c0398f37169e01360268064801f00dc0038505001e02cc82580cd205601fc19080f301ce3ecc212839920ed03ce4b6855f254a41da066cdff05960b3c1668ecd1fc601ec06e911d12da13fc83b84251f660bbc38640b38596002c0598509019a3aea004c15b001103368289315209212bc44687290f4e49d408040b385960cbc066800b262a3b4c76581a701650336165805f00e60b3c06640f181063a9c16790291b3616b4390873b01e2268c07c877a81e3169481290451ef903368199315034e40a4059c4af0b5a1ca43d380fc80e7244490b400f806e108c44b80070a0a003c25c84a5164e0e5431c8d470f19003e0038505073212e4007849f084a2c9c6ef8d3880bb16b4257872903ee1e9c008403788460b2c00640118d26189c1b1400f89722c9c81d8db31a9100260cc80371c3e251439191ad2256441400480110a0a237c08d82d1001d004603880090952042408381c9033203344a287270ec2081c2ef8723235a44142738e1f006e284439080730656109c08c805d002204b482140118bbe0484254812c801f251439191ad0392066406687270ec2081c8828e1f006e2844004912b0e421e2402c80b70a0a171c46f8751024a48ac0938411084d002603881070392066406689450e4e1d841038723235a441450a87290f4e1c5c89587211c3e00dc5088a510012047c0928011001e03cc0788541252a49d4274824f0166109c167832b0cca4a642e4919504ea044a059c1c9142249d48ca878900b202cc16a88170b9203fc1568c6f0227044c09186f10cb618ca091c6a50dba196c31841138caa17f437986e30d6103fe1858410801307240cc80cd128a1c9c3b080090212041c39191ad220a285489587650e421e2470f8037142201640938427023203fc08982d10616477c20841138a9a0b54122811281ff13ac329830f0242388c07f828f202503fe1cd80ff097e401a090cf4f07363fca089c1210022044c239412180e2048c090412780e203340cc803705a60cac08d83790ca6044c1af84eb0247118c387410980e2041c0e48199019a251439191ad220a44ac3908e1f006e284402c810905a60b3c19586530236237c33284eb08c6048c08f871306be0de2091c1130565046e090812501e20de2084c1c90332387c01b8a1108460b2c0848009001a41042579269207104260cc89450e4e1d8450a8108823325143908cb90ead04261e18a7f12ed041e03881c90332251401b8a1114a201642848107023201ca004c1c90332387c01b8a1102120cac00481198626109a004c2cb128a) (q (ReplayFast.packedGroup 6 0xbf406e8527002a1a1c007804e803b139c00a800f0e121ad4383801d00de3dcc020804f895200ce0068c7f1b7e35bc6f58e171c3a034c019830503aa142401b4041802a003c00685270192037463f8dbf1ade37ac70b8ca71c3a0164019830503aa0b4c2724023801a034c0658c98803b003c00e80bf0a4e12a4011831d007f003415040238d0e003c011401d802a1a1c007800d058a00fc06480e701ba31fc6df8deb1c3a385c6a980b100b20c140ea8509003900fe343800f0a4e12a4011c00d18fe36fc6b78deb1b4202ac70e4015801e003436a86bb0e121b4c36b87070db21ae401f80bb0182030c581825f1f7a176401185b1002a1aba01fc00f001a430c01c8dfb18fe36fc6b780d3007e039c62885ef0a4a12a427380670e4646b43b2808d194e3664702844d08de12e438487070db2384429f8497069d00fe0068dbf18fe003c6b780d3218600e46a98cc30e521c7c150800d1b7e37ac21283050d761c248bb8873016a36841658ca7063a312c06e826307cd00e603d8c730082318200ec4250039003e02a808f0142013c01c800d0daa1b5c36c84b918f236dc6fa80d3006a16b439191ad007e334c145877b001e04e46c280f90596064468080891946125c3dc8d4a807f00d425486d50da600fc313800d1b6e0a2c02e8d84811f028402780390daa1b4c36b8107011e31cc0678c530a7e15fc8a685770a1619f45e140cf801a1b5435986bb0e121b5c38386d905161dec007813901f203ec62b811702ae31740d782f90f660eda047c1070952003436a86d702b2023c145877b001e03e41658cf119d20c0c067408f820e057c0ac84a90daa1b4c36b8ccd195a00d40d38b1f12f2023a067c0cf0f06294445285ad02b233ea067c0d300261acc35d86d3066e1a540d383b712ee05640b08d0b23863382050c04f095200e400687090dae1c1c25c936318fe36fc708803501420d3c924872119721dec07c80fb1a0e34ac0ac8c6a8143013c25c8e1118fe057c9b1853f04861b5436986d712763f7c4bb408f801a33041cd805d1975013e01c8103011e31fc07080db051636240068dbf0d6a1b4c36b804f1a0e168c2f887b91aa5023e050803902061ad425784ab18f2013c08180390daa1c2435a86d30dae1b6432785a30be2033c3bd800f0272023c07d81170a45028601c81030daa1ad436986d718e637ec0708df5009e33ec32785a302aa17c46a140398072371c02ac0550daa1b5c2598cbc80bb0c0c40a9248807300e400686d50e121b5c38386d91b4e31b46eb8307006a0a946e982330d2a12bc96b81030596181c05084b91b9a14fc0af89408073003444e82a4801b003436986d701be0174081803922e60394639403981be00e2072c4ab0b3e31e206fd26901bd0386258936681bf003408186d30dae159c2cf80db9bea01fe2578e1080f700d40198d6480bb03a400686a8807331fc14d8dd2805f1b4c01e86e4801b00bc00680131ba500be006807f002601ec254828f0536362463f8da1005e329a012c7df026500668ef80a2801b12a436986d70db20064070828f052a0a6c0068039004a04e406d8cb7197632cc629803301a2055403381010e420e648ca915d1991009600c80e1053600340128c5d00ba411406f405d81c20a6c012801918ba0034996805d01bf315c0ab84b918f1009600c80e1001a009406f805d19c2056425c8d4a81bf1c2465981b902a24114670402580320384006870902aa056c01281b9208a32b2012c01901c200340b0815501a20a6c01c8295051e12a436986d70db248dc02e8d0119ca167401985d70e421cec01280fb035209e4645850b19f6183c86384e119f9009667480d103221acc35d87090dae1b643b881bb19ba009407581c302da0f341db8d11063233b416f82c080bb1c2436b86d9208a115201cc7090dae1c1c36c8d5318fe04140ad8d07069e411402e400d85360a543698977020e037c6a98c7f007203940c8800c81cb00e42ef80330f22439c68381c3208a34aa070c0190da6374c07084bb01fa31b469d87090dae1c1c36c80f302b6077c050805d81f20172070cdd30032041c07280e101fd041e36980fd834e25da072cd3b0e121c1c63680f302b6462c050401981ca006407e80ff818e323407f40fd8d661aec0ed81d907610066147843f0032039435986bb0ff60f5c2af81db076d00661478107041e03f400c8a0e81fb00f41478107041e03f436a86d30a2e266a07ec18f01f9041e21f80e50d661aec68e8a2b076d00e636986d7007103ce0798cf4820b055414d8c7e819f041425780ce820b04dc639815b1999006635b86b30031040636986d70db2341c06d8cac81ff1acc35d8319075d03f636986870cf23872079cc6d02aa34ea078c3c106f9037e6b782951ba5033e62b8b4718b903361ae837b1846477c0868163048617ec62390dd0c5619bc61a40b79d2e204c4698c46816b033c16983348047142c01140438086129a059c60d025502be05189e1010a446c6004085810a035204acae9048e2962049c3fb0426440c049900880e70fec22f931280e311848fe406d807a311a032c03d1b5a2c1a030c47f0129017e46a825904fd01461ad83ec806f01c494d403180e20ce200ec0712295002e245802124f5002600e8c1900162d4c0048853176d00760d38caf0ddd003628580148017) (ReplayFast.packedGroup 6 0x2b440ff920723f21c541378b0f263a1a4c87b80310a0a2b7a025c1f5011501163648a051b21010e380882080834dcc1b5870100be380201fcdad007a2c2a01dd1df1882090c0224005800a476a01cc00510d100de00289be806b0014386403395720d7457b402f800a214200dce531f4605547a44001807a12040198baf10a6007c28580350baa0e2c00d83bf1ba2000200dc01f005e142c4298035071617544bb848100ee087c00d85591df2158c2f280848037007c017850b10a600d403b8481103e00cc8a7801b12ee012c03a85630716007c2f280ae806b12e46ce402f8066214c2408baf0a1600d4286802e806b007c1df80010dfe17541c58dd0805f0014429850b12ee006c2408033175e007c01786ff1ae614c41d993350cc60434094810f035619ec0158651006e21a40628a19007219e411f8ab10d5640da017c481005e12e42ac402f8a16214c2ea838b003e00cc0178035025206d419e8331161d00d6429838b0baa00cc00f84810a06453c919849d11e22afc3438679021a30ec8488069006900be240934f013a00bc587401b800a00cc681850b10a6006c004801f0e0212040198baf000207c440f914f0106143403b8977007600fc896839d015900fe51d88cd145d00ee5858b231629006e429801f0e0212040198baf0002367400d859103e201dc01d8a0101aa044452e8c21133900ee4298d9d0b2212046b9810d0ac614c401f803b164a459c056403f9476284c45889888077214c54a912d16322a643d64039821a310457980a315822cec5064037800a2a9c5208c3718362c6461089e718822144574403390a600f43378c3b007a214c019810d0ce600dc86f801f157100de00f837d157100d60788110806719cc429850b007a19bc335870b090235cc2ab85290d821b2c3678c3b006619dc89c867880670e2c00485af189a058c4ef82a921d22cf2017c503098a4a0a012c6470205008e14286e907fd007629389c3012500562348517020500460389190801b11ac0814007905e001600280e309761aa2002c6bb002a00140088517000e003435984d10bb5005600380050022145c88a400d800a003438382850502448a008c011003a00442b18103002a31cc0198c7e802b004400286d50da61b5c24985110ed1004600a801118f1005600a801122e637d200ac103000a0054288913b00fd005636b86d5005d004636b80070da60102003c011000e040c01f926901c2036a008ca91000f001436986d7100212a401f8005001a1c1c25986a3000e0044193801519f64d8c6fb8daf1bea074c009855b01a62c3405481e101ea347a00ac50d0a2e1b5436986d7002a38440118e16802b003438386a3064e1ae428685170a36004c3de8b0d03c216f487b80151b7633c46db8d371a2e36cc2ad85e1154900562d68721197200e46808d4b0f56349a008c005002200e46f14011800a12cc00880391be900460028007002a143428b86d50da61b5c0088e110047341c2ad8025016611b45d64011800a001c00a850d0a2e003436a86d30dae00446788db70ab60094059846d034e2eaa008c03f006a001400a81d50d72145c25486930daa1b6406983050b5a272401b8729059614143d3801100864b946b385bb0c1e062a00ac0391c19001e002800d0966145c28d804f007e1a4c1cc80071b7637dc70b8de701a60c142d687290e3e0cec3df842325de353a003c0050d2600fc28d8517001a1c1c35180150966001c6ed8dab1a7e37ac06985ad03b2433c00987290446094438f842305fe0cea003c0050d2600fc28d8517001a1c1c3518015028212a40ea8023006a00ec6db80d3060a4b5c00380368077001428b86d30dae0ae2011c4b3001a4d8c6d78d430026076402687af044636546bf84230f85005625984a9001a034400a93631b5e37d4009816112da01ac6ed92ff0e51005600680151b6e384400985ad12da1ca497f8de2802b003438486d70e0e1b642f0816100a61db401d80d50e4e064408e8761004600546608425069e3324009896c809f001401c80050da61b5c4008dcc807f001436986d7007e200463c403f800a00e636986d70572145c2b340238392082a00ac6d70db204e2007c03d12ed001600686d50da61b5c007801500aa01640028c6918f2013c15080230c76320c34a8569186d008e007800d002a01640028c69009e0a8436a86d3034e30dc34a88311905001602a8015000a01640078039001a00fc6db8d5d1b5e183c01187290f4e019c0068d5d0c1e0172033c4a90daa1b5c3138066807f003c00682a1050a00fa033cba30cad00fe369803f0dae2c7c00a86d300ce01a631f813a80cf005401f805d91261b4c36a81a7020e15ac5f7403f801e016400a80551ad637d4307803f00ba1a5444e8e1280bb1b5436981a7186d01662598004806712ac2578c78800b005436a86d30066001202ac4b91521013e630860f18e500fe007803e802b003c00a800d071d01062f58598802b0054019c00f001a0a1415040238952003436c806708ea01a40118d3702be125c660401d820645cc0704015803a005428584a4802b00746f5800d1b7e1c2400a85f1088a354c21286d700ca1b5486184b91bf6040c233858b15f9005600a800f18fe384486180e10d0e00ca00ec015001e007428f8cdf09521a2c019401d801e00343848707003a)))) (q (q (ReplayFast.packedGroup 6 0x23e1fa80cc8033023c0108018811f00f406e801880e3007c006806b08c2090c976803d08da091c50f8511015901ae02e85df005e11840358243048e4bb401e406b80660de2006c06b00e20034230805d003e023c02c809f00fd00360388021007a11b4006806b003e0b840518021007a0df428880fc81471434061408f803e035406080ad1b02479401e824325d901c6035801f016201c408280b280d7024c002801f00b2028c047806b1b720322047c01f00b2310400f808e8147001400f80590146023c62040a38146008401e80dd8a2e0032066c70113c6015204fc11d013d020e0178082818f0ae48e9408981120102011c023188102f60b184c7024502e6230813681372e740074097916e003a036c2ad12060334485806c804704340114095a15e01ba026d199001d008e02680228123058c2e18030809b0434029812b0aae158c23084f109d6066426380c10ef20132011c5e90bce008a020c4e10245008e02989fe800b0014008c36b0022001c01e80ab00fe01bc1f980410552277c01181868083001c055809100fd008e00781f50045004608080110a7a00140204011800e01fc00880928083024c054806f000e01fc055836b008201b448182a901232a3420280e50851023e05c8092811303ec27087a28107310404780a3018e2cec04640818bf601b2035c083023a022a031c12f001d0156003805503e1017e040812280b702f410781771f95015600f8059007a01541238043014e016c05480150261016e01e8055048e010c3fa813106fa0494230895701b90156003805c808f014c09191d50aa1010e003806a806b0f9c1f28163022e0aa48db402f800e07c2004c3f52352441c08f8e1b258d001e037801f00b200bc70c80ab0012045c04e852f02c642940538007080a0d32003c3f51b8a002408b8043007a0aa403785f9000e011a004c70107ea002433980348013010c004803d06d60fac03782a90bf2011e78180a6801300bc70c886b07ea00240dd8047042a2632023c3f507d20aec5074009805e386443583f5012e024400480470236017a023c02f1c3221ac048898c80130154004811301ed00be02d870107ea00d4023802f014e026404e8063001244543a483e905ce06ea031c043007a14a402980930aca4a5202dc02f013201bc05384cf212a0272023c117001e0264094809d0ae2178a022c3f521d20fa40f48ddc80870fd4021401780b6007c02c805b00c6007c077800f008a0efc0168047030e1a1c78d8dd9002d011e023801f008a0df4620808f011209b404a40638136018a077c05b01de104c00f8059008a3104050409b803e016c02c805b068e0d4c04d8341008a310409f868d256104fe01e9289132e023a09ec00d0079038602c805d048e04fa04dc05b003e0d4c1948045030e026c02c8c410d32023204dc347008d016e02d9197094901160708045013502e602c811d00fd011608689991c32085c09e83fb037205040b186bd06c230ac05c81e108323024022868d066505067938256827f01bc02e8fed014104f61fd821706a6460208ac00f02130efc01640e18212164c007810d077e038400f813881c3164c4cc821707f6409c0dc904501c104262c9810d0f16042400f8059022a003a09dc3bf04ae00b43438dd88273016408ac11500fd04de955806e826b090c728806e826703a4050412d821a04ae029855280d301b4034803c825302642e2809c80cf00842888517007a019c061412780a6013206cc0d501b217a2081c56d020504963268102801316f400441238b820022090c1790011047e26e80088237174c0044119830a002208bc17f0011044e29b8008821f1bfc00440b7a23202da022c7010089002e6d6800a8213386437a402d803e00b2076cdad01d9041e948806c820b012c0074101803e016207fc469020503f60618247143d03e61bc805881eb3f8403740798ac6444403c40eb81d601ba079c17d001103c601d805881d714bc85780a681d3392400740e7a3420022072c1f5001d038e123933f0079027e0fe809e807b00f461d4033807a00ca04ac03d0129033601e80cc816f00f405b40e1807a080203bc03d00ed037e01e823681bb00f433e40db807a47ba069c03d0739034601e8b3c819f00f444d40cb807a2372064c03d15b5031e01e8ac0818b00f459240c3807a29ba060c03d13c102ee01e89f6816b00f452e40b3807a2a02058c03d144d02be01e8a4e815b00f451d40ab807a2ca2054c03d189d029e01e8b9e814300f457b409d807a2ffa04cc03d1851024e01e8bd4811f00f4506408d807a2bca045c03d15a5022601e885a810b00f44d84083807a269a03fc03d13f101ee01e8a0080eb00f44ce4073807a2752038c03d139501be01e8c4c80d700f404c928b187501a6321810280cf021c081846909e1017e75980c680bb00f45294059807a2ae202ac6670011014e2988008809f35cc0044023804610a2026c5bb001100c68ac800880471014011401d803a1c0c1fd834705ea497c59882dd053e1bfc21a8fd2803b1c0c1fd801d052e16e414c84490882213c3de82c2803b173437f83fb006202e402683e3068e029c1fd844501721bfc38187011c320be487b84650039013637f90f70dfe1c04000809d24ce1dec5b140318dfe1c041658423086a01cc219828b073205a4048809d05c6) (q (ReplayFast.packedGroup 5 0x7c05080e900b100b60168033807601540018035002e00e404c801f00660164053837b021a02e43c5403b80aa000c01a80390132007c02c85910096028201cc0510136027201ac035007601a401e81250022001402680ff007202a2026c017014d00ee00b804c806b01740378101002e00f405380ff02cd00b60168050802f000c04e8001002e0264081803b002201fc87580aa802f005c00f8059002200ec002803480a300440554017803e017400b800f0076000c000803d048e14445b7837d024a034a00bc011001e00ec03a80b500f6019c00b403b820201541ba803d014200cc01d897100b9013601e80a701fe03d2025c12d188100e609a84d2806b04cc03f402d803e007603f8019801e005e0fa912d0096044200ac07f00ba029c0438017002202ac202803d002a026416c82a9033a058c1e8801f0142014407c401780ba00f412381008023005c00c8011022a000c00e810f00a600e428f8ea5024e00c425c8208803b0efc094826b1ba2095c009906e8033004408a8003000249e413681150006000493c83bf00ae16842c38dce8023003c0848187001e032c09d400d80560464020400780a60222001c01f00b2000c03f80070126006408e8db90131001e0018093003201cc08e80c6800700b400380a117b600b4006834704be3864008801d06ea000a008c00d002202dc037402d801a005c01680110d260034017804d006a033c1364035812e00d2026c0110d2600fe0c380de806b00bc050402d80aa00b40078b4b23be022a016c03d048e0172008c011077e003200cc0170019004600680a9005a003a006c00d0032042c01f8035001a006406d8c410022023201fc00d006a006405d810b015e041406240198126006401a8093007e040403f920d014100fe01a807f007e029c00f800d0022013401e8059014a0172026c01f006a024c03187ad0486142c0264063813a01642b38b8a809b4794026403f8126003401a8062803300d40428019007d018e03f80630142483408040638156004402e832f010e0b5c154836b1c9610148c683ed23ee016201ac06300ca02ac04980a700d601740378e4b080a01b405083f506d600d2036c0ab00d60174037832f079a3fb4121801f00b20384036803c80d70014050801f012e0162032c01f00ca03c4037801f00ca018c02e82ad00b201ac05580e3212501ae040806e80cb010c0504063801a02a2026c0d500ea07f406c400d8126007c006805880333e54007400d80c6007c00680b500ca013401f400d81260404006808f003201ac053866d08c211b401e862517b60282035c24b0a1a04f200cc01f001a01ac04780710031) (ReplayFast.packedGroup 4 0x1f3c02385ed02463f2c99c8009017e011200bc003002a005c7e6810d04860df402c40178006002c0298001002e03cc02040178006005400580531c16004e03e805e80030054001800125221292005c00b00ba008c00b80590032004c001801501da04140394017801601740548017013a029c7258405225a07b401280370039009629780030e1601bc31790a50b8604a40b1907b18160d5a00cc52f002a008409480188047002c02e809d002a03ac0948021212e02a200cc095014d002e005801900b9002e00a800b0005006600b80230086006405d4023a12e000c0008015004a041a00bc0150006028400b80210196027409480ed0a5e20fc03f401781420054001805923be090c1d4803e802b005c0088003013a029c0198039013201dc00a802d0bce0174002801f0142008c02c401580720264019807f0022000c04e803500a2005402e80050142489c029803b009e15440868079012229f201dc0030022005402e8005014200cc03f803901320274913805300ee00d401d819b021a059201dc051002e029c019807f00720264008801500ba00140508003013a489c0298461007601dc2148197079e0dec080403b833a02f42774015859600cc008803900ee01fc00b80a700a210a400a8de0807300d428b803300fe0044016805d000a))) (q (ReplayFast.packedGroup 3 0x2c004812100060054029801301da0164008801900360434041800e8037000c0278015000613b42ed81268033000c00580530026005400480f31152006400b861e8033000c0058053003249a42a84019800600240058001002a00642f681a3024e3f342704019801200640df80030a9e005400b800b00a6004c00480f305d10066001800b00a603cc00b80150026000406b81a9009e3f34248802b05da0a8411d83548013002c0008009002e000c00a8053002603b4018812300824754014802700c21544163926b0e161d3c00781bb1f8e035c6f983a9030e034400d40098006014c008803707ea00bc073811700b6) (q (ReplayFast.packedGroup 2 0x4400280a1000604e4620400380060054000817b1685000600f80110156005400080210012007402e4001801600040048017000e027404c807f020643aa003c00300a6004c00a91ff14f6180c300804913f6003400340178012017404c807f184202a2004c00b002e000c00a80530026002407988a9259a) (ReplayFast.packedGroup 0 0x1b5a007c007800100b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40214 : (runProg 6 (evenMask 217) (s40214,get4 s40214 0) p40214).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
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
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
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
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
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
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h76 h84 h91 h99 h104 h107 h110 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u35 := (R u99 Z1765 99)
  have u103 := (R u104 (R u99 (R u71 Z2010 71) 99) 104)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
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
  have good : Claims4 f s40214 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4104,(R Z7596 u28 28),(R u1 Z4 1)⟩,⟨Z777,Z5206,Z777,Z777⟩,⟨(R u126 Z1546 126),Z5821,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),Z6660,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4492,(R Z7806 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5380,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1749,(R Z6024 u116 116),Z1749,Z1749⟩,⟨(R Z2850 u63 63),Z6892,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4790 u76 76) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1132 7),(R (R Z5607 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1969,Z6218,Z1969,Z1969⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z638,Z4927,Z638,Z638⟩,⟨Z1325,Z5730,Z1325,Z1325⟩,⟨Z2257,Z6426,Z2257,Z2257⟩,⟨Z3546,Z7347,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4244,(R (R Z7650 u28 28) u116 116),(R u65 Z29 65)⟩,⟨Z808,(R Z5268 u107 107),Z808,Z808⟩,⟨(R Z1603 u127 127),(R Z5848 u117 117),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2610 u116 116),Z6713,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z295,(R (R Z4588 u63 63) u127 127),Z295,Z295⟩,⟨(R (R u84 Z1019 84) u116 116),Z5403,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),Z6080,(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨(R u104 Z2920 104),Z6940,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z462,(R (R Z4840 u76 76) u107 107),Z462,Z462⟩,⟨(R u71 Z1171 71),(R Z5648 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u104 (R Z2078 u103 103) 104),Z6264,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨Z3351,Z7159,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4968,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1378 91),(R Z5754 u107 107),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6486 u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3666,Z7428,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4308,(R (R Z7695 u28 28) u116 116),(R u1 Z45 1)⟩,⟨Z859,Z5301,Z859,Z859⟩,⟨(R Z1654 u128 128),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2668,Z6773,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z324 71),(R Z4660 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1070,Z5519,Z1070,Z1070⟩,⟨(R u104 Z1857 104),Z6126,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2956 121),(R Z6997 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,(R Z4865 u76 76),Z493,Z493⟩,⟨(R u84 Z1213 84),(R Z5675 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6316,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3415,Z7223,Z3415,Z3415⟩⟩,⟨⟨Z705,Z5010,Z705,Z705⟩,⟨(R u91 Z1427 91),Z5776,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2346 u110 110),(R Z6528 u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3866,(R Z7486 u116 116),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z152,Z4428,(R (R Z7746 u28 28) u116 116),Z152⟩,⟨(R u84 Z903 84),Z5353,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1712,Z5974,Z1712,Z1712⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6857,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4735 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1107,(R (R Z5565 u63 63) u127 127),Z1107,Z1107⟩,⟨(R (R Z1920 u103 103) u117 117),Z6174,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u57 Z3032 57),Z7049,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z564,(R Z4891 u76 76),Z564,Z564⟩,⟨(R u57 Z1253 57),(R Z5698 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2212 u171 171),(R Z6364 u28 28),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3472,Z7280,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z745 71),Z5040,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1485,(R Z5796 u107 107),Z1485,Z1485⟩,⟨Z2461,Z6580,Z2461,Z2461⟩,⟨(R Z4032 u76 76),Z7540,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4120 u63 63) u127 127),Z7619,(R u1 Z11 1)⟩,⟨Z782,Z5230,Z782,Z782⟩,⟨Z1556,(R Z5828 u117 117),Z1556,Z1556⟩,⟨(R Z2556 u117 117),Z6670,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z268,Z4536,Z7839,Z268⟩,⟨(R u84 Z997 84),(R Z5384 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1754,Z6032,Z1754,Z1754⟩,⟨(R (R Z2873 u117 117) u127 127),Z6898,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4795 u76 76) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1141 7),(R (R Z5616 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R Z6228 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3206 126),Z7114,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z647,Z4935,Z647,Z647⟩,⟨Z1336,Z5738,Z1336,Z1336⟩,⟨Z2261,(R Z6442 u116 116),Z2261,Z2261⟩,⟨Z3606,(R (R Z7360 u28 28) u116 116),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4252 u63 63) u127 127),Z7663,(R u65 Z33 65)⟩,⟨(R u1 Z814 1),(R (R Z5276 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5852 u63 63) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2620,Z6736,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z4617 u63 63) u107 107) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1023,(R (R Z5407 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1818,(R Z6096 u116 116),Z1818,Z1818⟩,⟨(R u57 Z2941 57),(R Z6957 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z473,(R (R Z4845 u76 76) u117 117),Z473,Z473⟩,⟨Z1182,(R (R Z5652 u63 63) u127 127),Z1182,Z1182⟩,⟨Z2083,Z6284,Z2083,Z2083⟩,⟨Z3357,(R Z7168 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z683,(R (R Z4978 u63 63) u127 127),Z683,Z683⟩,⟨(R u91 Z1386 91),(R Z5758 u107 107),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2310,(R Z6496 u28 28),Z2310,Z2310⟩,⟨Z3732,(R Z7449 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4380,Z7708,(R u65 Z65 65)⟩,⟨Z884,(R (R Z5306 u63 63) u127 127),Z884,Z884⟩,⟨(R Z1658 u128 128),(R Z5869 u117 117),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2674,Z6789,Z2674,Z2674⟩⟩,⟨⟨Z334,(R (R Z4692 u63 63) u127 127),Z334,Z334⟩,⟨(R Z1075 u117 117),(R (R Z5531 u63 63) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1873,Z6134,Z1873,Z1873⟩,⟨(R u121 Z2960 121),Z7010,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4870 u76 76) u107 107),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u84 Z1220 84),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2164,Z6328,Z2164,Z2164⟩,⟨Z3427,Z7237,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),Z5018,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1435 84),Z5781,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2406,(R Z6546 u28 28),Z2406,Z2406⟩,⟨(R Z3976 u76 76),(R Z7502 u28 28),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4452,(R Z7763 u28 28),(R Z165 u20 20)⟩,⟨Z907,(R Z5364 u107 107),Z907,Z907⟩,⟨Z1724,Z5986,Z1724,Z1724⟩,⟨(R u126 Z2809 126),Z6873,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4742 u76 76) u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1114,Z5575,Z1114,Z1114⟩,⟨Z1931,Z6182,Z1931,Z1931⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7062,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z615,(R Z4896 u76 76),Z615,Z615⟩,⟨(R u121 Z1271 121),(R Z5703 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2245,Z6380,Z2245,Z2245⟩,⟨Z3498,(R Z7288 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5046 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1497,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1497,Z1497⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6592,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z7566 u116 116),(R (R (R Z4048 u63 63) u76 76) u127 127),(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4204,(R Z7628 u116 116),(R u1 Z16 1)⟩,⟨Z794,Z5241,Z794,Z794⟩,⟨(R (R Z1579 u27 27) u63 63),(R Z5833 u117 117),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6694 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z287,(R (R Z4552 u63 63) u127 127),(R Z7852 u116 116),Z287⟩,⟨(R u84 Z1002 84),(R Z5388 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1758,Z6044,Z1758,Z1758⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6913,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z446,(R (R Z4822 u76 76) u117 117),Z446,Z446⟩,⟨(R u7 Z1148 7),Z5630,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z2070 104),Z6240,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z3318,(R Z7128 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z652,Z4941,Z652,Z652⟩,⟨Z1340,(R (R Z5742 u63 63) u127 127),Z1340,Z1340⟩,⟨Z2279,(R Z6456 u28 28),Z2279,Z2279⟩,⟨Z3611,Z7385,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4272,Z7682,(R u1 Z37 1)⟩,⟨(R u1 Z827 1),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1635,(R (R Z5856 u63 63) u127 127),Z1635,Z1635⟩,⟨(R (R Z2636 u35 35) u179 179),Z6742,(R (R Z2636 u35 35) u179 179),(R (R Z2636 u35 35) u179 179)⟩⟩,⟨⟨(R u7 Z308 7),Z4632,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1041,(R Z5413 u117 117),Z1041,Z1041⟩,⟨Z1838,Z6108,Z1838,Z1838⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6976,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z485,(R Z4857 u76 76),Z485,Z485⟩,⟨Z1198,Z5664,Z1198,Z1198⟩,⟨(R u121 Z2115 121),Z6296,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3376,(R Z7192 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z690,Z4989,Z690,Z690⟩,⟨(R u91 Z1390 91),Z5763,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6504,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3799,Z7462,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4396,(R Z7728 u116 116),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),(R (R Z5311 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1692 65),Z5956,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2683,Z6823,Z2683,Z2683⟩⟩,⟨⟨(R u7 Z339 7),(R Z4712 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,Z5543,Z1082,Z1082⟩,⟨Z1885,Z6148,Z1885,Z1885⟩,⟨(R u121 Z2964 121),Z7031,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z548,(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127),Z548,Z548⟩,⟨(R u84 Z1225 84),Z5685,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2183 u110 110),Z6340,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3443,(R Z7251 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z722 7),(R Z5023 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1461,Z5786,Z1461,Z1461⟩,⟨(R Z2427 u63 63),(R Z6560 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨(R Z4000 u76 76),Z7516,(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R (R Z4465 u63 63) u127 127),(R Z7767 u28 28),(R (R Z189 u67 67) u76 76)⟩,⟨Z915,(R (R Z5372 u63 63) u127 127),Z915,Z915⟩,⟨Z1735,Z5996,Z1735,Z1735⟩,⟨(R u126 Z2816 126),Z6884,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4750 u63 63) u76 76) u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1121,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1121,Z1121⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6190,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7072 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z623,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z623,Z623⟩,⟨(R u121 Z1279 121),(R (R Z5707 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2249,(R Z6396 u116 116),Z2249,Z2249⟩,⟨Z3505,Z7301,Z3505,Z3505⟩⟩,⟨⟨Z768,(R (R Z5050 u63 63) u127 127),Z768,Z768⟩,⟨(R u126 Z1533 126),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u104 Z2498 104),Z6606,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z4072,Z7582,Z4072,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4228,Z7639,(R u65 Z21 65)⟩,⟨Z804,(R (R Z5257 u63 63) u127 127),Z804,Z804⟩,⟨(R u91 Z1584 91),(R (R Z5837 u63 63) u127 127),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2596,(R Z6704 u116 116),Z2596,Z2596⟩⟩,⟨⟨Z291,Z4580,Z291,Z291⟩,⟨(R u84 Z1010 84),Z5397,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1762,Z6058,Z1762,Z1762⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z6926,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z454,(R (R Z4834 u76 76) u117 117),Z454,Z454⟩,⟨(R u71 Z1163 71),Z5641,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z2074 104),Z6252,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z3322,(R (R Z7135 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z663,(R Z4948 u117 117),Z663,Z663⟩,⟨(R u91 Z1373 91),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2289 u107 107),Z6470,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3641,(R Z7395 u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4292,(R Z7689 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R (R Z5291 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1643,(R (R Z5861 u63 63) u127 127),Z1643,Z1643⟩,⟨(R u99 Z2656 99),(R Z6754 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u7 Z317 7),Z4644,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1049,(R (R Z5417 u63 63) u127 127),Z1049,Z1049⟩,⟨(R u104 (R u99 Z1849 99) 104),Z6116,(R u104 (R u99 Z1849 99) 104),(R u104 (R u99 Z1849 99) 104)⟩,⟨(R u121 Z2952 121),Z6986,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z489 u76 76),(R Z4861 u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1206,Z5670,Z1206,Z1206⟩,⟨(R u121 Z2128 121),Z6308,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3385,Z7209,Z3385,Z3385⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5001 u63 63) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u91 Z1421 91),Z5768,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2339,Z6520,Z2339,Z2339⟩,⟨Z3824,Z7478,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4412,(R (R Z7739 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z897,Z5338,Z897,Z897⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5964,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2691 u20 20),(R Z6844 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4728 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5552 u107 107),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1895,(R Z6164 u116 116),Z1895,Z1895⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7036 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z555,(R Z4884 u76 76),Z555,Z555⟩,⟨Z1232,Z5693,Z1232,Z1232⟩,⟨(R Z2188 u110 110),Z6352,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3449,(R Z7256 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u71 Z736 71),Z5034,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1475,(R (R Z5792 u107 107) u117 117),Z1475,Z1475⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z6568 u28 28),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨(R (R Z4016 u76 76) u107 107),(R Z7527 u28 28),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4476,Z7784,(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z941 u20 20) u27 27),Z5376,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1741,Z6014,Z1741,Z1741⟩,⟨Z2826,Z6888,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z415 65),(R Z4782 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1126,(R (R Z5597 u63 63) u127 127),Z1126,Z1126⟩,⟨Z1957,Z6200,Z1957,Z1957⟩,⟨(R Z3120 u128 128),Z7079,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z629,Z4921,Z629,Z629⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5716 u63 63) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2253,(R Z6410 u28 28),Z2253,Z2253⟩,⟨Z3521,Z7326,Z3521,Z3521⟩⟩,⟨⟨Z772,(R (R Z5056 u63 63) u127 127),Z772,Z772⟩,⟨(R u126 Z1541 126),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2512 57),Z6620,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4088 u107 107),(R Z7591 u28 28),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4108 u117 117),Z7599,(R u1 Z5 1)⟩,⟨Z778,(R (R Z5207 u63 63) u127 127),Z778,Z778⟩,⟨Z1547,(R (R Z5822 u63 63) u127 127),Z1547,Z1547⟩,⟨(R u121 Z2542 121),Z6664,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z247,Z4496,Z7814,Z247⟩,⟨(R u84 Z950 84),(R (R Z5381 u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1750,Z6026,Z1750,Z1750⟩,⟨(R Z2851 u63 63),Z6893,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4792 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1135 7),Z5609,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1975 u110 110),Z6220,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z3197 126),Z7101,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z641,Z4930,Z641,Z641⟩,⟨Z1326,(R (R Z5731 u63 63) u127 127),Z1326,Z1326⟩,⟨Z2258,Z6428,Z2258,Z2258⟩,⟨Z3547,(R Z7356 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4245,(R Z7651 u28 28),(R u65 Z30 65)⟩,⟨(R Z809 u76 76),Z5269,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1606,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1606,Z1606⟩,⟨Z2611,Z6725,Z2611,Z2611⟩⟩,⟨⟨Z296,(R Z4596 u107 107),Z296,Z296⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5404 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),Z6086,(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6942,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z465,(R Z4842 u76 76),Z465,Z465⟩,⟨(R u71 Z1172 71),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u104 (R Z2079 u103 103) 104),Z6270,(R u104 (R Z2079 u103 103) 104),(R u104 (R Z2079 u103 103) 104)⟩,⟨Z3352,Z7160,Z3352,Z3352⟩⟩,⟨⟨Z679,Z4971,Z679,Z679⟩,⟨(R u91 Z1379 91),(R Z5755 u107 107),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2294 u76 76),(R Z6488 u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3668,Z7433,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4312 u63 63) u127 127),(R Z7696 u28 28),(R u65 Z62 65)⟩,⟨Z864,(R (R Z5302 u63 63) u127 127),Z864,Z864⟩,⟨(R Z1655 u128 128),Z5866,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2669,(R Z6783 u28 28),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z325 71),Z4664,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1072 u117 117),(R (R Z5520 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1859,Z6128,Z1859,Z1859⟩,⟨(R u121 Z2957 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4866 u76 76),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u84 Z1215 84),(R (R Z5676 u107 107) u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6318,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3420,Z7226,Z3420,Z3420⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5011 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z5777,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨Z2401,Z6532,Z2401,Z2401⟩,⟨Z3868,Z7487,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4432,(R Z7755 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z904 84),(R Z5354 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1717,Z5976,Z1717,Z1717⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6870,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4739 u76 76),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1108,Z5566,Z1108,Z1108⟩,⟨(R (R Z1921 u103 103) u117 117),Z6176,(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R (R Z3043 u27 27) u63 63),Z7053,(R (R Z3043 u27 27) u63 63),(R (R Z3043 u27 27) u63 63)⟩⟩,⟨⟨Z599,(R Z4892 u76 76),Z599,Z599⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5699,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2242,Z6368,Z2242,Z2242⟩,⟨Z3488,(R Z7281 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5041 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1487,(R Z5797 u107 107),Z1487,Z1487⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6586,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R (R Z4036 u76 76) u117 117),Z7553,(R (R Z4036 u76 76) u117 117),(R (R Z4036 u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4192,Z7620,(R u1 Z12 1)⟩,⟨Z783,(R Z5231 u117 117),Z783,Z783⟩,⟨(R Z1574 u27 27),Z5829,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2560,Z6672,Z2560,Z2560⟩⟩,⟨⟨Z269,(R Z4540 u117 117),(R Z7849 u116 116),Z269⟩,⟨(R u84 Z998 84),(R Z5385 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1755,Z6034,Z1755,Z1755⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z6899 u116 116),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨Z436,(R Z4796 u76 76),Z436,Z436⟩,⟨(R u7 Z1143 7),(R Z5623 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 Z2067 104),Z6230,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u126 Z3208 126),(R Z7118 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z649,(R (R Z4936 u63 63) u127 127),Z649,Z649⟩,⟨Z1337,(R Z5739 u117 117),Z1337,Z1337⟩,⟨Z2262,(R Z6444 u116 116),Z2262,Z2262⟩,⟨Z3608,(R Z7361 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4260,Z7674,(R (R u65 Z34 65) u67 67)⟩,⟨(R u1 Z817 1),(R Z5280 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5853 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2622,Z6737,Z2622,Z2622⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1027,Z5409,Z1027,Z1027⟩,⟨Z1832,Z6100,Z1832,Z1832⟩,⟨(R u57 Z2945 57),(R Z6961 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z476,(R Z4846 u76 76),Z476,Z476⟩,⟨Z1184,Z5661,Z1184,Z1184⟩,⟨(R u57 Z2086 57),(R Z6286 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3372,Z7169,Z3372,Z3372⟩⟩,⟨⟨Z684,Z4979,Z684,Z684⟩,⟨(R u91 Z1387 91),(R Z5759 u107 107),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2313,Z6498,Z2313,Z2313⟩,⟨Z3754,(R Z7450 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4384,Z7719,(R u65 Z66 65)⟩,⟨(R Z885 u20 20),(R Z5308 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1659,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1659,Z1659⟩,⟨Z2677,Z6800,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z335 7),(R Z4696 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1076,(R Z5538 u117 117),Z1076,Z1076⟩,⟨Z1874,Z6136,Z1874,Z1874⟩,⟨(R u121 Z2961 121),Z7012,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u91 Z531 91),(R (R Z4871 u76 76) u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u84 Z1221 84),Z5680,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2166,Z6334,Z2166,Z2166⟩,⟨Z3428,Z7242,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),Z5019,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1438 84),(R (R Z5782 u63 63) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2412,(R Z6548 u28 28),Z2412,Z2412⟩,⟨(R Z3984 u76 76),Z7506,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4456 u117 117),(R (R Z7764 u28 28) u116 116),(R Z166 u20 20)⟩,⟨Z908,Z5367,Z908,Z908⟩,⟨Z1726,Z5988,Z1726,Z1726⟩,⟨(R u126 Z2812 126),Z6878,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z387,(R Z4745 u76 76),Z387,Z387⟩,⟨Z1116,(R (R Z5576 u63 63) u127 127),Z1116,Z1116⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6184,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3071,Z7064,Z3071,Z3071⟩⟩,⟨⟨Z618,(R (R (R Z4897 u63 63) u76 76) u127 127),Z618,Z618⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2246,Z6386,Z2246,Z2246⟩,⟨Z3500,Z7289,Z3500,Z3500⟩⟩,⟨⟨Z754,(R Z5047 u117 117),Z754,Z754⟩,⟨Z1498,(R (R Z5803 u107 107) u117 117),Z1498,Z1498⟩,⟨(R u104 Z2485 104),(R Z6594 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z4056,(R Z7568 u28 28),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4208,Z7629,(R u1 Z17 1)⟩,⟨Z798,Z5245,Z798,Z798⟩,⟨(R u91 Z1580 91),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6698,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z288,(R Z4556 u107 107),Z288,Z288⟩,⟨(R u84 Z1004 84),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1759,Z6048,Z1759,Z1759⟩,⟨Z2878,Z6917,Z2878,Z2878⟩⟩,⟨⟨Z450,(R Z4824 u76 76),Z450,Z450⟩,⟨(R u7 Z1149 7),(R (R Z5631 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z2071 104),Z6244,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨Z3319,(R Z7131 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z653,(R Z4943 u107 107),Z653,Z653⟩,⟨(R u91 Z1369 91),Z5744,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2280,Z6460,Z2280,Z2280⟩,⟨Z3613,(R Z7386 u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4276,(R Z7683 u116 116),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),Z5286,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1637,(R Z5858 u117 117),Z1637,Z1637⟩,⟨(R (R Z2638 u35 35) u179 179),Z6744,(R (R Z2638 u35 35) u179 179),(R (R Z2638 u35 35) u179 179)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4633 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1044,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1044,Z1044⟩,⟨(R u104 (R u99 Z1845 99) 104),Z6110,(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,⟨(R u121 Z2949 121),Z6978,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z486,(R (R (R Z4858 u63 63) u76 76) u127 127),Z486,Z486⟩,⟨Z1202,Z5665,Z1202,Z1202⟩,⟨(R u121 Z2117 121),Z6300,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3378,Z7194,Z3378,Z3378⟩⟩,⟨⟨Z692,(R (R Z4990 u63 63) u127 127),Z692,Z692⟩,⟨(R u91 Z1391 91),Z5765,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2332,Z6510,Z2332,Z2332⟩,⟨Z3800,Z7475,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4400,Z7729,(R u65 Z70 65)⟩,⟨(R u84 Z892 84),(R (R Z5312 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1694 65),Z5958,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2688 u20 20),Z6828,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4716 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,Z5549,Z1088,Z1088⟩,⟨Z1888,Z6154,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7032 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z550,(R Z4881 u76 76),Z550,Z550⟩,⟨(R u84 Z1226 84),(R (R Z5686 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2185 u110 110),(R Z6342 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3445,(R Z7253 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5025 u107 107) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1464,(R (R Z5787 u63 63) u127 127),Z1464,Z1464⟩,⟨Z2431,(R (R Z6562 u28 28) u116 116),Z2431,Z2431⟩,⟨(R Z4004 u76 76),Z7518,(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4467 u63 63) u127 127),(R (R Z7768 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z917,(R Z5373 u107 107),Z917,Z917⟩,⟨Z1736,Z5998,Z1736,Z1736⟩,⟨(R u126 Z2818 126),Z6885,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4774 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1123,Z5584,Z1123,Z1123⟩,⟨(R u104 Z1951 104),Z6192,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7074,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z625,(R Z4901 u76 76),Z625,Z625⟩,⟨(R u121 Z1280 121),(R Z5708 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2250,Z6400,Z2250,Z2250⟩,⟨Z3506,Z7303,Z3506,Z3506⟩⟩,⟨⟨Z769,(R Z5052 u117 117),Z769,Z769⟩,⟨(R u126 Z1535 126),(R Z5809 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6608,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z4076,Z7587,Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4232,(R Z7641 u116 116),(R u65 Z22 65)⟩,⟨(R Z805 u76 76),(R Z5264 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u91 Z1585 91),Z5841,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2605,Z6708,Z2605,Z2605⟩⟩,⟨⟨Z292,Z4584,Z292,Z292⟩,⟨(R u84 Z1013 84),(R Z5399 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1764,Z6060,Z1764,Z1764⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z6928,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z456,(R Z4836 u76 76),Z456,Z456⟩,⟨(R u71 Z1165 71),Z5645,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z2075 104),(R Z6256 u28 28),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3324,(R Z7136 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4949,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1375 91),Z5750,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6472,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3661,Z7405,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4296,(R Z7691 u28 28),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),Z5296,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1644,(R (R Z5862 u63 63) u127 127),Z1644,Z1644⟩,⟨(R u99 Z2658 99),Z6758,(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4648 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1051,(R Z5512 u107 107),Z1051,Z1051⟩,⟨(R u104 (R u99 Z1851 99) 104),Z6118,(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,⟨(R u121 Z2953 121),Z6988,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z490 u76 76),(R Z4862 u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1207 u20 20),(R (R Z5671 u63 63) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2131 u107 107),(R Z6310 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3386,Z7211,Z3386,Z3386⟩⟩,⟨⟨(R Z702 u110 110),Z5002,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u91 (R u84 Z1422 84) 91),Z5772,(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R Z2342 u110 110),Z6522,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3825,Z7483,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4416,(R Z7742 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z899,Z5340,Z899,Z899⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5968,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2692 u20 20),(R Z6845 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4731 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5557 u107 107),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1897,Z6168,Z1897,Z1897⟩,⟨Z3018,Z7038,Z3018,Z3018⟩⟩,⟨⟨Z557,(R Z4887 u76 76),Z557,Z557⟩,⟨Z1235,Z5695,Z1235,Z1235⟩,⟨Z2196,Z6356,Z2196,Z2196⟩,⟨Z3469,Z7259,Z3469,Z3469⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5035 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1478,(R Z5793 u107 107),Z1478,Z1478⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),Z6570,(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨(R Z4020 u76 76),(R (R Z7529 u28 28) u116 116),(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4480 u107 107),(R Z7785 u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z942 u20 20) u27 27),Z5377,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1743,Z6016,Z1743,Z1743⟩,⟨Z2828,Z6889,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1127,Z5598,Z1127,Z1127⟩,⟨(R u104 Z1962 104),Z6202,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z3121 u116 116),Z7081,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z631,Z4924,Z631,Z631⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5718 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2254,(R Z6412 u28 28),Z2254,Z2254⟩,⟨Z3522,Z7337,Z3522,Z3522⟩⟩,⟨⟨Z773,Z5197,Z773,Z773⟩,⟨(R u126 Z1542 126),(R Z5814 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2518 57),(R Z6622 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z4092,(R Z7593 u28 28),Z4092,Z4092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4112,Z7606,(R u1 Z6 1)⟩,⟨Z779,Z5222,Z779,Z779⟩,⟨Z1553,Z5826,Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R Z6666 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z265,Z4524,(R Z7817 u116 116),Z265⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z5382 u107 107),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1752,Z6028,Z1752,Z1752⟩,⟨Z2858,Z6895,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z428 65),(R Z4793 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1137 7),Z5610,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1992 7),Z6224,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3199 126),(R Z7108 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z644,Z4931,Z644,Z644⟩,⟨Z1328,Z5736,Z1328,Z1328⟩,⟨Z2259,Z6434,Z2259,Z2259⟩,⟨Z3548,(R Z7358 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4248,Z7654,(R u65 Z31 65)⟩,⟨(R Z810 u76 76),(R Z5273 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1614,Z5850,Z1614,Z1614⟩,⟨(R Z2612 u116 116),Z6731,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z297,(R Z4600 u107 107),Z297,Z297⟩,⟨(R (R u84 Z1021 84) u116 116),Z5405,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R (R u99 (R Z1816 u67 67) 99) u103 103) u107 107),Z6092,(R (R (R u99 (R Z1816 u67 67) 99) u103 103) u107 107),(R (R (R u99 (R Z1816 u67 67) 99) u103 103) u107 107)⟩,⟨(R u57 Z2939 57),Z6953,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z466,(R Z4843 u76 76),Z466,Z466⟩,⟨(R u71 Z1174 71),Z5650,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6272,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨Z3353,(R Z7161 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z680,(R Z4975 u117 117),Z680,Z680⟩,⟨(R u91 Z1384 91),(R Z5756 u107 107),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2295,Z6492,Z2295,Z2295⟩,⟨Z3670,Z7438,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4372,Z7699,(R u65 Z63 65)⟩,⟨Z869,(R Z5303 u117 117),Z869,Z869⟩,⟨(R Z1656 u128 128),(R (R Z5867 u63 63) u127 127),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2671,Z6785,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z330 71),(R Z4680 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1073 u117 117),(R Z5528 u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z1862 104),(R Z6130 u28 28),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2958 121),(R Z7000 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z515,(R (R (R Z4867 u63 63) u76 76) u127 127),Z515,Z515⟩,⟨Z1217,(R Z5677 u107 107),Z1217,Z1217⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6320,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3422,Z7232,Z3422,Z3422⟩⟩,⟨⟨(R u7 Z710 7),(R Z5012 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1431 84),(R (R Z5778 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2402,(R Z6536 u28 28),Z2402,Z2402⟩,⟨Z3962,(R Z7491 u28 28),Z3962,Z3962⟩⟩⟩,⟨⟨⟨Z163,Z4440,(R (R Z7757 u28 28) u116 116),Z163⟩,⟨(R u84 Z905 84),(R (R Z5362 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1718,Z5980,Z1718,Z1718⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6871,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4740 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1110,(R Z5568 u117 117),Z1110,Z1110⟩,⟨(R (R Z1923 u103 103) u117 117),Z6178,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u121 Z3046 121),Z7056,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z606,(R (R (R Z4893 u63 63) u76 76) u127 127),Z606,Z606⟩,⟨(R u121 Z1268 121),Z5700,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2243,Z6370,Z2243,Z2243⟩,⟨Z3489,Z7282,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z748 71),(R Z5043 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1495,(R (R Z5798 u107 107) u117 117),Z1495,Z1495⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6588,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨(R Z4040 u76 76),(R Z7555 u116 116),(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4197,(R Z7621 u116 116),(R u1 Z13 1)⟩,⟨Z787,Z5233,Z787,Z787⟩,⟨(R Z1577 u63 63),(R (R Z5831 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2570,Z6690,Z2570,Z2570⟩⟩,⟨⟨Z270,Z4544,Z7850,Z270⟩,⟨(R u84 Z999 84),(R (R Z5386 u107 107) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1756,Z6036,Z1756,Z1756⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6900,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z440,(R Z4797 u76 76),Z440,Z440⟩,⟨(R u7 Z1145 7),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2068 104),Z6232,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z7122,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z650,Z4939,Z650,Z650⟩,⟨Z1338,Z5740,Z1338,Z1338⟩,⟨Z2264,Z6448,Z2264,Z2264⟩,⟨Z3609,Z7364,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z35,Z4264,Z7675,Z35⟩,⟨(R u1 Z823 1),(R (R Z5281 u107 107) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1633,Z5854,Z1633,Z1633⟩,⟨Z2626,(R Z6738 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z305 7),Z4624,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1032,Z5410,Z1032,Z1032⟩,⟨Z1833,Z6102,Z1833,Z1833⟩,⟨(R u57 Z2946 57),Z6965,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z483,(R Z4847 u76 76),Z483,Z483⟩,⟨Z1196,(R (R Z5662 u63 63) u127 127),Z1196,Z1196⟩,⟨(R u57 Z2089 57),(R Z6288 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3373,(R Z7178 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z686,Z4983,Z686,Z686⟩,⟨(R u91 Z1388 91),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6500,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3756,(R (R Z7451 u28 28) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4388 u107 107),(R Z7721 u116 116),(R u65 Z67 65)⟩,⟨(R Z887 u20 20),(R (R (R Z5309 u63 63) u117 117) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1666 1),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2678,(R Z6808 u28 28),Z2678,Z2678⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4708 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1077,Z5540,Z1077,Z1077⟩,⟨Z1876,Z6138,Z1876,Z1876⟩,⟨(R u121 Z2962 121),Z7023,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z4873 u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1222,(R Z5683 u117 117),Z1222,Z1222⟩,⟨Z2171,Z6336,Z2171,Z2171⟩,⟨Z3430,Z7244,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5020 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1447,(R Z5784 u117 117),Z1447,Z1447⟩,⟨Z2423,(R Z6554 u28 28),Z2423,Z2423⟩,⟨(R Z3988 u76 76),Z7508,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4457,(R Z7765 u28 28),(R u84 Z179 84)⟩,⟨Z909,(R Z5369 u117 117),Z909,Z909⟩,⟨Z1729,(R Z5990 u28 28),Z1729,Z1729⟩,⟨(R u126 Z2813 126),(R Z6879 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4748 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1118,Z5578,Z1118,Z1118⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6186,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7067,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z620,(R (R Z4898 u76 76) u117 117),Z620,Z620⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5705,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2247,Z6392,Z2247,Z2247⟩,⟨Z3501,Z7295,Z3501,Z3501⟩⟩,⟨⟨Z758,Z5048,Z758,Z758⟩,⟨Z1499,(R Z5804 u107 107),Z1499,Z1499⟩,⟨Z2487,(R Z6596 u116 116),Z2487,Z2487⟩,⟨Z4060,Z7572,Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4216,(R Z7633 u28 28),(R u1 Z18 1)⟩,⟨Z799,(R (R Z5246 u63 63) u127 127),Z799,Z799⟩,⟨Z1581,Z5835,Z1581,Z1581⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6700,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z289,Z4568,Z289,Z289⟩,⟨(R u84 Z1007 84),Z5395,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1760,Z6052,Z1760,Z1760⟩,⟨Z2885,Z6920,Z2885,Z2885⟩⟩,⟨⟨Z452,(R (R (R Z4825 u63 63) u76 76) u127 127),Z452,Z452⟩,⟨(R u71 Z1158 71),Z5636,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z2072 104),Z6248,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3320,(R Z7133 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z654,Z4945,Z654,Z654⟩,⟨(R u91 Z1370 91),Z5745,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2282,Z6462,Z2282,Z2282⟩,⟨Z3633,Z7387,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4284,Z7684,(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R Z5288 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1638,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1638,Z1638⟩,⟨(R u99 Z2651 99),Z6745,(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4636 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1046,Z5415,Z1046,Z1046⟩,⟨(R u99 Z1846 99),Z6112,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u121 Z2950 121),(R Z6980 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4859 u76 76) u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1203 u20 20),Z5666,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2119 121),Z6304,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3382,Z7196,Z3382,Z3382⟩⟩,⟨⟨Z695,Z4992,Z695,Z695⟩,⟨(R u91 Z1392 91),Z5766,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2334,Z6512,Z2334,Z2334⟩,⟨Z3821,Z7476,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4404,(R Z7735 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),(R Z5331 u107 107),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1695 65),Z5960,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2689 u20 20),Z6833,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5550 u63 63) u127 127),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1893,Z6160,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7033,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z551,(R (R (R Z4882 u63 63) u76 76) u127 127),Z551,Z551⟩,⟨(R u84 Z1227 84),Z5691,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2186,(R Z6344 u116 116),Z2186,Z2186⟩,⟨Z3446,(R Z7254 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z725 7),(R Z5027 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5788 u63 63) u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R Z6564 u28 28) u116 116),(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨(R Z4008 u76 76),(R Z7520 u116 116),(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4468 u63 63) u127 127),Z7770,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z938 u20 20) u27 27),Z5374,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1738,Z6006,Z1738,Z1738⟩,⟨(R Z2821 u117 117),Z6886,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4775 u76 76) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1124,(R (R Z5585 u63 63) u127 127),Z1124,Z1124⟩,⟨(R u104 Z1953 104),(R Z6194 u28 28),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7076,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z626,(R (R (R Z4902 u63 63) u76 76) u127 127),Z626,Z626⟩,⟨Z1288,Z5710,Z1288,Z1288⟩,⟨Z2251,Z6404,Z2251,Z2251⟩,⟨Z3517,Z7314,Z3517,Z3517⟩⟩,⟨⟨Z770,(R (R (R Z5053 u63 63) u117 117) u127 127),Z770,Z770⟩,⟨(R u126 Z1536 126),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2507,Z6614,Z2507,Z2507⟩,⟨Z4080,(R Z7588 u28 28),Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4236,(R Z7646 u28 28),(R u65 Z23 65)⟩,⟨(R Z806 u76 76),Z5266,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u91 Z1590 91),(R (R Z5842 u63 63) u127 127),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2607 u116 116),(R Z6710 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z293,(R (R Z4585 u63 63) u127 127),Z293,Z293⟩,⟨(R u84 Z1017 84),Z5401,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u99 Z1794 99),(R Z6064 u28 28),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2908,Z6934,Z2908,Z2908⟩⟩,⟨⟨Z459,(R (R (R Z4837 u63 63) u76 76) u127 127),Z459,Z459⟩,⟨(R u71 Z1167 71),(R (R Z5646 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z2076 104),Z6260,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3325,Z7139,Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4950,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1376 91),(R (R Z5751 u63 63) u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6480,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3663,(R Z7413 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4300 u117 117),(R Z7693 u28 28),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),(R (R Z5297 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1646,(R Z5863 u117 117),Z1646,Z1646⟩,⟨(R Z2661 u116 116),Z6760,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4652,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1054,Z5513,Z1054,Z1054⟩,⟨(R u99 Z1853 99),Z6120,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u121 Z2954 121),(R Z6990 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z491,(R Z4863 u76 76),Z491,Z491⟩,⟨(R u84 Z1209 84),(R Z5673 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2136,(R Z6312 u28 28),Z2136,Z2136⟩,⟨Z3388,(R Z7217 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z703 u110 110),Z5006,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u91 Z1424 91),(R (R Z5773 u63 63) u127 127),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2344 u110 110),Z6524,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3850,(R Z7484 u116 116),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4420 u63 63) u127 127),(R Z7744 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z901 84),Z5350,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1703 65),Z5970,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2731,(R (R Z6846 u28 28) u116 116),Z2731,Z2731⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4732 u63 63) u127 127),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1103,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1103,Z1103⟩,⟨Z1902,Z6170,Z1902,Z1902⟩,⟨(R u57 Z3020 57),(R Z7043 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z559,(R (R (R Z4888 u63 63) u76 76) u127 127),Z559,Z559⟩,⟨(R u57 Z1242 57),Z5696,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2202,Z6358,Z2202,Z2202⟩,⟨Z3470,Z7266,Z3470,Z3470⟩⟩,⟨⟨(R u71 Z740 71),Z5036,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1481,(R Z5794 u107 107),Z1481,Z1481⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),Z6572,(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨(R Z4024 u76 76),(R Z7530 u28 28),(R Z4024 u76 76),(R Z4024 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4484,Z7786,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u91 (R u84 Z945 84) 91),(R Z5378 u117 117),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1744,Z6020,Z1744,Z1744⟩,⟨Z2831,Z6890,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z421 65),(R Z4787 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1128,Z5602,Z1128,Z1128⟩,⟨(R u104 Z1963 104),Z6210,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7085 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z632,Z4925,Z632,Z632⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5723 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2255,Z6416,Z2255,Z2255⟩,⟨Z3524,Z7339,Z3524,Z3524⟩⟩,⟨⟨Z774,Z5202,Z774,Z774⟩,⟨(R u126 Z1544 126),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2530,Z6628,Z2530,Z2530⟩,⟨Z4096,(R Z7594 u28 28),Z4096,Z4096⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4116,Z7611,(R u1 Z7 1)⟩,⟨Z780,Z5227,Z780,Z780⟩,⟨Z1555,(R (R Z5827 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u121 Z2548 121),(R Z6668 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z267,Z4528,Z7837,Z267⟩,⟨(R u91 Z958 91),(R Z5383 u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1753,Z6030,Z1753,Z1753⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6897,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4794 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1139 7),Z5615,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1993 7),(R Z6226 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3204 126),Z7112,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z646,(R Z4933 u117 117),Z646,Z646⟩,⟨Z1331,(R (R Z5737 u63 63) u127 127),Z1331,Z1331⟩,⟨Z2260,Z6440,Z2260,Z2260⟩,⟨Z3550,(R Z7359 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4249 u63 63) u127 127),Z7661,(R u65 Z32 65)⟩,⟨Z811,Z5275,Z811,Z811⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5851 u63 63) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2613,Z6733,Z2613,Z2613⟩⟩,⟨⟨Z298,(R Z4612 u107 107),Z298,Z298⟩,⟨(R (R u84 Z1022 84) u116 116),Z5406,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R u99 (R Z1817 u67 67) 99) u103 103) u107 107),(R Z6094 u116 116),(R (R (R u99 (R Z1817 u67 67) 99) u103 103) u107 107),(R (R (R u99 (R Z1817 u67 67) 99) u103 103) u107 107)⟩,⟨(R u57 Z2940 57),Z6955,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z472,(R Z4844 u76 76),Z472,Z472⟩,⟨(R u71 Z1175 71),(R (R Z5651 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u104 (R Z2081 u103 103) 104),Z6278,(R u104 (R Z2081 u103 103) 104),(R u104 (R Z2081 u103 103) 104)⟩,⟨Z3355,Z7162,Z3355,Z3355⟩⟩,⟨⟨Z681,Z4977,Z681,Z681⟩,⟨(R u91 Z1385 91),(R (R Z5757 u107 107) u117 117),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2308,(R Z6494 u28 28),Z2308,Z2308⟩,⟨Z3729,(R Z7447 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4376,Z7706,(R u65 Z64 65)⟩,⟨Z882,Z5305,Z882,Z882⟩,⟨(R Z1657 u128 128),(R (R Z5868 u63 63) u127 127),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2672,Z6787,Z2672,Z2672⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),Z4688,(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,⟨(R Z1074 u117 117),Z5530,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1871,(R Z6132 u28 28),Z1871,Z1871⟩,⟨(R u121 Z2959 121),Z7003,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z518 u27 27),(R (R Z4869 u76 76) u107 107),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u84 Z1219 84),(R Z5678 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6326,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3425,Z7234,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),Z5015,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1433,Z5780,Z1433,Z1433⟩,⟨Z2403,(R Z6538 u28 28),Z2403,Z2403⟩,⟨(R Z3973 u76 76),Z7495,(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4448,(R Z7758 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z906 84),Z5363,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1723,Z5984,Z1723,Z1723⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6872 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4741 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1112,Z5570,Z1112,Z1112⟩,⟨Z1924,Z6180,Z1924,Z1924⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7058 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z609,(R Z4895 u76 76),Z609,Z609⟩,⟨(R u121 Z1270 121),(R (R Z5701 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2244,Z6378,Z2244,Z2244⟩,⟨Z3491,Z7287,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z749 71),Z5045,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1496,(R Z5800 u107 107),Z1496,Z1496⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6590,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨(R Z4044 u76 76),Z7563,(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4200,Z7622,(R u1 Z15 1)⟩,⟨Z788,(R (R Z5234 u63 63) u127 127),Z788,Z788⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z5832 u117 117),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨Z2576,Z6692,Z2576,Z2576⟩⟩,⟨⟨Z271,Z4548,(R Z7851 u116 116),Z271⟩,⟨(R u84 Z1001 84),(R Z5387 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1757,Z6040,Z1757,Z1757⟩,⟨(R (R Z2876 u103 103) u127 127),Z6911,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨Z443,(R (R (R Z4798 u63 63) u76 76) u127 127),Z443,Z443⟩,⟨(R u7 Z1146 7),(R Z5628 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2069 104),Z6236,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3317,Z7124,Z3317,Z3317⟩⟩,⟨⟨Z651,Z4940,Z651,Z651⟩,⟨Z1339,Z5741,Z1339,Z1339⟩,⟨Z2268,Z6452,Z2268,Z2268⟩,⟨Z3610,Z7384,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4268,(R Z7676 u116 116),(R u1 Z36 1)⟩,⟨(R u1 Z825 1),(R Z5283 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1634,Z5855,Z1634,Z1634⟩,⟨Z2631,Z6739,Z2631,Z2631⟩⟩,⟨⟨(R u7 Z306 7),Z4628,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1038,(R (R Z5411 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1834,Z6104,Z1834,Z1834⟩,⟨(R u57 Z2947 57),(R Z6972 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z484,(R (R (R Z4848 u63 63) u76 76) u127 127),Z484,Z484⟩,⟨Z1197,(R Z5663 u107 107),Z1197,Z1197⟩,⟨(R u57 Z2095 57),Z6292,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3375,Z7182,Z3375,Z3375⟩⟩,⟨⟨Z689,Z4985,Z689,Z689⟩,⟨(R u91 Z1389 91),Z5761,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6502,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3765,Z7455,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4392,Z7727,(R u65 Z68 65)⟩,⟨(R Z888 u20 20),Z5310,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5872 u63 63) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2680,Z6812,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z337 7),(R Z4709 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1079,(R Z5542 u107 107),Z1079,Z1079⟩,⟨Z1879,Z6146,Z1879,Z1879⟩,⟨(R u121 Z2963 121),(R Z7025 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z547,(R (R Z4874 u76 76) u107 107),Z547,Z547⟩,⟨Z1223,Z5684,Z1223,Z1223⟩,⟨Z2177,Z6338,Z2177,Z2177⟩,⟨Z3441,Z7247,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z720 7),(R Z5022 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1459,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1459,Z1459⟩,⟨(R Z2425 u63 63),(R Z6556 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨(R Z3996 u76 76),(R Z7510 u116 116),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4460,(R (R Z7766 u28 28) u116 116),(R u84 Z183 84)⟩,⟨Z910,Z5371,Z910,Z910⟩,⟨Z1734,(R Z5992 u28 28),Z1734,Z1734⟩,⟨(R u126 Z2815 126),(R Z6881 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4749 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1119,(R (R Z5580 u63 63) u127 127),Z1119,Z1119⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6188,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7070,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z621,(R (R Z4899 u76 76) u117 117),Z621,Z621⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5706 u63 63) u127 127),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2248,(R Z6394 u116 116),Z2248,Z2248⟩,⟨Z3503,(R Z7297 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z759,Z5049,Z759,Z759⟩,⟨(R u126 Z1530 126),(R Z5805 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u104 Z2489 104),Z6600,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z4068,(R Z7578 u28 28),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4224,Z7637,(R u65 Z20 65)⟩,⟨Z800,Z5256,Z800,Z800⟩,⟨Z1582,(R (R Z5836 u63 63) u127 127),Z1582,Z1582⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6702 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z290,(R Z4576 u117 117),Z290,Z290⟩,⟨(R u84 Z1008 84),(R (R Z5396 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1761,Z6056,Z1761,Z1761⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6922 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z453,(R Z4830 u76 76),Z453,Z453⟩,⟨(R u71 Z1161 71),(R (R Z5637 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u104 Z2073 104),Z6250,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨Z3321,(R Z7134 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z657,Z4946,Z657,Z657⟩,⟨(R u91 Z1372 91),(R Z5748 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2285,Z6464,Z2285,Z2285⟩,⟨Z3635,Z7392,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4288,(R Z7687 u116 116),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),Z5290,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1640,Z5860,Z1640,Z1640⟩,⟨(R u99 Z2655 99),Z6749,(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u7 Z316 7),Z4640,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1047,(R (R Z5416 u63 63) u127 127),Z1047,Z1047⟩,⟨(R u99 Z1848 99),Z6114,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u121 Z2951 121),(R Z6982 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4860 u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1205 u20 20),(R Z5668 u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2126 121),Z6306,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3384,Z7198,Z3384,Z3384⟩⟩,⟨⟨(R Z700 u110 110),(R Z4998 u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u91 Z1393 91),(R (R Z5767 u63 63) u127 127),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2336,Z6518,Z2336,Z2336⟩,⟨Z3823,(R Z7477 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z87,(R Z4408 u117 117),(R Z7737 u28 28),Z87⟩,⟨Z895,Z5334,Z895,Z895⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5962,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2690 u20 20),(R Z6842 u28 28),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 Z361 71),Z4724,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5551 u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1894,(R Z6162 u116 116),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7034 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z553,(R Z4883 u76 76),Z553,Z553⟩,⟨Z1228,(R (R Z5692 u63 63) u127 127),Z1228,Z1228⟩,⟨(R Z2187 u110 110),Z6348,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3447,(R (R Z7255 u28 28) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5789 u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2449 u103 103) u107 107),(R Z6566 u28 28),(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨(R Z4012 u76 76),(R Z7525 u28 28),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4473,Z7783,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z940 u20 20),Z5375,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1740,Z6008,Z1740,Z1740⟩,⟨Z2825,Z6887,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4780 u76 76) u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1125,(R (R Z5586 u63 63) u127 127),Z1125,Z1125⟩,⟨(R u104 Z1954 104),(R Z6196 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7078,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z628,(R (R (R Z4903 u63 63) u76 76) u127 127),Z628,Z628⟩,⟨Z1296,Z5715,Z1296,Z1296⟩,⟨Z2252,Z6408,Z2252,Z2252⟩,⟨Z3519,(R Z7322 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z771,Z5054,Z771,Z771⟩,⟨(R u126 Z1539 126),(R (R Z5812 u107 107) u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2509 57),Z6618,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4084,(R Z7589 u28 28),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4240 u117 117),(R Z7648 u28 28),(R u65 Z28 65)⟩,⟨(R Z807 u76 76),(R (R Z5267 u63 63) u127 127),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u91 Z1591 91),(R (R Z5846 u63 63) u127 127),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2608 u116 116),(R Z6712 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z294,(R (R Z4587 u63 63) u127 127),Z294,Z294⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5402 u63 63) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R u99 (R Z1813 u67 67) 99) u103 103) u107 107),Z6068,(R (R (R u99 (R Z1813 u67 67) 99) u103 103) u107 107),(R (R (R u99 (R Z1813 u67 67) 99) u103 103) u107 107)⟩,⟨(R u104 Z2914 104),(R Z6936 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z461,(R Z4839 u76 76),Z461,Z461⟩,⟨(R u71 Z1169 71),(R Z5647 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u104 (R Z2077 u103 103) 104),Z6262,(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,⟨Z3326,Z7146,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z4951 u63 63) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1377 91),(R (R Z5752 u63 63) u127 127),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6484,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3665,Z7417,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4304,(R Z7694 u28 28),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),(R Z5299 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1649,(R Z5864 u117 117),Z1649,Z1649⟩,⟨Z2667,Z6761,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z321 71),Z4656,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1060,(R Z5517 u117 117),Z1060,Z1060⟩,⟨(R u104 Z1855 104),Z6124,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2955 121),(R Z6995 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4864 u76 76) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1210,(R Z5674 u107 107),Z1210,Z1210⟩,⟨Z2151,Z6314,Z2151,Z2151⟩,⟨Z3413,Z7221,Z3413,Z3413⟩⟩,⟨⟨(R Z704 u110 110),(R Z5008 u117 117),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5774,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R Z2345 u110 110),(R Z6526 u116 116),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3854,Z7485,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,Z4424,(R Z7745 u28 28),Z141⟩,⟨(R u84 Z902 84),(R (R Z5351 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1704 65),Z5972,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,Z6850,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z365 71),(R Z4734 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,(R Z5562 u117 117),Z1105,Z1105⟩,⟨(R Z1919 u103 103),Z6172,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z3021 57),Z7047,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z561,(R Z4889 u76 76),Z561,Z561⟩,⟨(R u57 Z1244 57),(R (R Z5697 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2208,Z6360,Z2208,Z2208⟩,⟨Z3471,Z7279,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z742 71),(R Z5038 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1484,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1484,Z1484⟩,⟨Z2454,Z6578,Z2454,Z2454⟩,⟨(R Z4028 u76 76),Z7533,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4488,Z7791,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z947 84),Z5379,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1746,(R Z6022 u116 116),Z1746,Z1746⟩,⟨Z2848,(R Z6891 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z422 65),(R Z4789 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1129,Z5606,Z1129,Z1129⟩,⟨(R u104 Z1966 104),Z6212,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7089,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z635,Z4926,Z635,Z635⟩,⟨Z1322,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1322,Z1322⟩,⟨Z2256,Z6418,Z2256,Z2256⟩,⟨Z3545,(R Z7343 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z775,(R Z5204 u117 117),Z775,Z775⟩,⟨(R u126 Z1545 126),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2535 121),Z6658,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4100,(R (R Z7595 u28 28) u116 116),Z4100,Z4100⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40214 ok40214)
