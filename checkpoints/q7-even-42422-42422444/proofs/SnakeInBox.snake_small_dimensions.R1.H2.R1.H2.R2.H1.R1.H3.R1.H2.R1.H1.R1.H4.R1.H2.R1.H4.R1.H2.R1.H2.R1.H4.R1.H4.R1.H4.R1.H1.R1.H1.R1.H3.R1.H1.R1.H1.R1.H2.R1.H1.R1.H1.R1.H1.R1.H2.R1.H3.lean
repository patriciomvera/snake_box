import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s16352 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 14227947604) (lf 155653) (lf 155653)) (lf 1400875) (lf 7584096337) (lf 3252619)) (node (node (lf 1187975) (lf 7453178234893030866952) (lf 1187975) (lf 1187975)) (lf 12148170915) (lf 1008928926708908190) (lf 116558702215196)) (node (node (lf 14563860617) (lf 828753600833699860) (lf 14563860617) (lf 14563860617)) (lf 35738356244527) (lf 60480320979018) (lf 8412535051706494795828)) (node (node (lf 10625756950164884652048) (lf 91266445082662) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 4765294601) (lf 3227907) (lf 9150539925943575281722))) (node (node (node (lf 1597603) (lf 1080989262411497558) (lf 1597603) (lf 1597603)) (lf 26391299260428) (lf 46734747664404) (lf 1026919680147488820)) (node (node (lf 3288473609) (lf 101164197412872) (lf 3288473609) (lf 3288473609)) (lf 12148056213) (lf 6913040483) (lf 1035913683316555804)) (node (node (lf 85232590957989897410068490) (lf 972878684648833046) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 12953575609) (lf 62129856913489) (lf 1080962874132316212)) (node (node (lf 11476967587) (lf 972881985465417790) (lf 11476967587) (lf 11476967587)) (lf 468422745127436356) (lf 3162383) (lf 116561118134336))) (node (node (node (lf 13221798021) (lf 8855473106447699329120) (lf 13221798021) (lf 13221798021)) (lf 7449468967) (lf 5973401685) (lf 126452897726550)) (node (node (lf 12013723795) (lf 74773770665992) (lf 12013723795) (lf 12013723795)) (lf 1515703) (lf 15369781444) (lf 100067101294636)) (node (node (lf 17594132414476) (lf 8191210137324945391642) (lf 17594132414476) (lf 17594132414476)) (lf 1613893) (lf 811059) (lf 131953475846196)) (node (node (lf 15369347237) (lf 118759604682840) (lf 15369347237) (lf 15369347237)) (lf 1679437) (lf 3162395) (lf 1008918473831350348))) (node (node (node (lf 614411) (lf 9150666050922397696102) (lf 614411) (lf 614411)) (lf 11215908654132681342992) (lf 51683154083914) (lf 774704904928591900)) (node (node (lf 14295474325) (lf 909828289194442764) (lf 14295474325) (lf 14295474325)) (lf 12550758555) (lf 1108016365720846502) (lf 11543429164)) (node (node (lf 4228112411) (lf 7453250308979743342630) (lf 4228112411) (lf 4228112411)) (lf 1026937276964839556) (lf 16712130743) (lf 9150593966940080570422)) (node (node (lf 8486322024707295297670) (lf 8781623061066245931070) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 7449747535) (lf 3178801) (lf 14227783764)))) (node (node (node (node (lf 286739) (lf 1026940568519524438) (lf 286739) (lf 286739)) (lf 837765199746654370) (lf 5839167571) (lf 810733698323546123)) (node (node (lf 1302663) (lf 720650714149552136) (lf 1302663) (lf 1302663)) (lf 12282388627) (lf 122610177917086) (lf 1080949679992782876)) (node (node (lf 14564139157) (lf 891794095449096212) (lf 14564139157) (lf 14564139157)) (lf 106115691372703) (lf 62129856929895) (lf 864790091615698996)) (node (node (lf 12953329823) (lf 7453340383171314171946) (lf 12953329823) (lf 12953329823)) (lf 7047159879) (lf 3326211) (lf 123157785346106))) (node (node (node (lf 2483101701) (lf 136347495776342) (lf 2483101701) (lf 2483101701)) (lf 97318390243469) (lf 118761551708356) (lf 1008906381149601846)) (node (node (lf 5436219409) (lf 855758702970912776) (lf 5436219409) (lf 5436219409)) (lf 34638307581975) (lf 15369789635) (lf 1116978477548781596)) (node (node (lf 120409073885339) (lf 6272613645666841002010) (lf 120409073885339) (lf 120409073885339)) (lf 869299194036617376) (lf 62129789796432) (lf 8486511179185817124916)) (node (node (lf 12013887651) (lf 108863999836230) (lf 12013887651) (lf 12013887651)) (lf 58829979623499) (lf 3293455) (lf 123158187999296))) (node (node (node (lf 319495) (lf 131956428636256) (lf 319495) (lf 319495)) (lf 12819243183) (lf 8120901719) (lf 1026943867054456843)) (node (node (lf 29139004465171) (lf 7305586270103599759372) (lf 29139004465171) (lf 29139004465171)) (lf 16711622837) (lf 1892455) (lf 9150449846254446313516)) (node (node (lf 10805813403) (lf 84669375315994) (lf 10805813403) (lf 10805813403)) (lf 55531042086981) (lf 2023635) (lf 918834386655871030)) (node (node (lf 125905692565637) (lf 7305793463174249873470) (lf 125905692565637) (lf 125905692565637)) (lf 43985633099788) (lf 3211553) (lf 8855464088253328293964))) (node (node (node (lf 81000833945388945089052676) (lf 16643981418) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 132504104607919) (lf 122610245001371) (lf 810733701947621404)) (node (node (lf 117108525670533) (lf 7305766414088694906892) (lf 117108525670533) (lf 117108525670533)) (lf 1532085) (lf 9076870067985174806694) (lf 1008900881645305900)) (node (node (lf 6375858207) (lf 891813892429758502) (lf 6375858207) (lf 6375858207)) (lf 5839118407) (lf 66528373178456) (lf 9150611981338590085174)) (node (node (lf 12416589991) (lf 972886377069412422) (lf 12416589991) (lf 12416589991)) (lf 7449862223) (lf 3227975) (lf 8486511196778003169364)))) (node (node (node (node (lf 1204357) (lf 14630469718) (lf 1204357) (lf 1204357)) (lf 102266259726498) (lf 14295916739) (lf 1116978478555529244)) (node (node (lf 1695903) (lf 747672311913824264) (lf 1695903) (lf 1695903)) (lf 1482805) (lf 53332622901280) (lf 8486511165991677591580)) (node (node (lf 828750302433935496) (lf 7305649325995941199894) (lf 828750302433935496) (lf 828750302433935496)) (lf 864796144299262110) (lf 132507192058063) (lf 8412634130898297126964)) (node (node (lf 123705863938193) (lf 93465468338218) (lf 123705863938193) (lf 123705863938193)) (lf 7047094341) (lf 3227913) (lf 1116994970223198266))) (node (node (node (lf 9463472261) (lf 16643981398) (lf 9463472261) (lf 9463472261)) (lf 3288719403) (lf 52232775720983) (lf 12214255627)) (node (node (lf 11879587985) (lf 891787498379329544) (lf 11879587985) (lf 11879587985)) (lf 9076653869361651925142) (lf 1035953273856082082) (lf 7084360466799689891884)) (node (node (lf 981886983818403986) (lf 828753601236353050) (lf 981886983818403986) (lf 981886983818403986)) (lf 13624713411) (lf 16175186096) (lf 8486529193584326639668)) (node (node (lf 55528894275619) (lf 1071965575314260038) (lf 55528894275619) (lf 55528894275619)) (lf 99740291233317385855918090) (lf 3227925) (lf 126456722931776))) (node (node (node (lf 1368199) (lf 126459138850916) (lf 1368199) (lf 1368199)) (lf 16040452267) (lf 8120967257) (lf 1080990363466727526)) (node (node (lf 10182836931262867980292) (lf 7305604284502109274124) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 2039993) (lf 61029808136231) (lf 8265096202707324796972)) (node (node (lf 10805813389) (lf 891800692518862880) (lf 10805813389) (lf 10805813389)) (lf 125908377247941) (lf 1728691) (lf 9150539923744552026166)) (node (node (lf 10846928735012479320070) (lf 882809987549134910) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 13758972100) (lf 3309861) (lf 9150621000632472748108))) (node (node (node (lf 918820095555379332) (lf 630578721601978376) (lf 918820095555379332) (lf 918820095555379332)) (lf 132504104607889) (lf 120410617757850) (lf 819740901202378780)) (node (node (lf 10256777031044682629126) (lf 8191246158425383026700) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1581229) (lf 66528037642343) (lf 9150611975841031946284)) (node (node (lf 14966579355) (lf 999900283486847014) (lf 14966579355) (lf 14966579355)) (lf 98531217821735768159698950) (lf 136905775325369) (lf 126456051843126)) (node (node (lf 11879620745) (lf 999907975907491910) (lf 11879620745) (lf 11879620745)) (lf 14966972615) (lf 3342667) (lf 123159530176596)))) (node (node (node (node (lf 1335431) (lf 1117015860944044118) (lf 1335431) (lf 1335431)) (lf 24741897609229) (lf 1744981) (lf 1008900880973791243)) (node (node (lf 2214731789) (lf 792708306576998408) (lf 2214731789) (lf 2214731789)) (lf 29140413874196) (lf 15101313240) (lf 8486529180390187106332)) (node (node (lf 1269787) (lf 7305703369191469744150) (lf 1269787) (lf 1269787)) (lf 35738356162593) (lf 131957436039342) (lf 8265096207105371308084)) (node (node (lf 2885984291) (lf 96764003221552) (lf 2885984291) (lf 2885984291)) (lf 7047159889) (lf 3195149) (lf 9150503900445091135552))) (node (node (node (lf 11074117765) (lf 9150666044325327929434) (lf 11074117765) (lf 11074117765)) (lf 3154468903) (lf 65426780905495) (lf 1116998268757737483)) (node (node (lf 1812111379) (lf 909801896888844296) (lf 1812111379) (lf 1812111379)) (lf 12416639157) (lf 57181383442468) (lf 9150395803058917769260)) (node (node (lf 18143888236557) (lf 8191120065332397817882) (lf 18143888236557) (lf 18143888236557)) (lf 14161600707) (lf 974947) (lf 126455917625396)) (node (node (lf 12148056227) (lf 122058139484240) (lf 12148056227) (lf 12148056227)) (lf 113263389532354) (lf 3227927) (lf 1008918473160179788))) (node (node (node (lf 1187977) (lf 9150666049822886068324) (lf 1187977) (lf 1187977)) (lf 1450033) (lf 16711950553) (lf 16643981319)) (node (node (lf 14295408787) (lf 828753600296828940) (lf 14295408787) (lf 14295408787)) (lf 34088820228122) (lf 135805726941383) (lf 1008900880974135340)) (node (node (lf 2214846487) (lf 972878685588357156) (lf 2214846487) (lf 2214846487)) (lf 1026937276964839618) (lf 8121147479) (lf 12214517814)) (node (node (lf 15503515811) (lf 972881979022901310) (lf 15503515811) (lf 15503515811)) (lf 1695823) (lf 3309863) (lf 1035944469373567060))) (node (node (node (lf 385035) (lf 7305586267904576503816) (lf 385035) (lf 385035)) (lf 3959857203) (lf 52232909938767) (lf 918820093004709916)) (node (node (lf 819742003734659206) (lf 76972793921548) (lf 819742003734659206) (lf 819742003734659206)) (lf 1417373) (lf 7584161893) (lf 1116987273641803820)) (node (node (lf 1318945) (lf 882796791798988838) (lf 1318945) (lf 1318945)) (lf 126457663250566) (lf 136905708208312) (lf 136351656640566)) (node (lf 96768164659336) (lf 7583965263) (lf 3318163) (lf 125358553464916))))) (node (node (node (node (node (lf 286725) (lf 9150666041026793046100) (lf 286725) (lf 286725)) (lf 58827831877675) (lf 6510223377) (lf 3187075)) (node (node (lf 1302673) (lf 693629114774667272) (lf 1302673) (lf 1302673)) (lf 12148170899) (lf 123160269373598) (lf 1008892084881113116)) (node (node (lf 10805747849) (lf 101165002522644) (lf 10805747849) (lf 10805747849)) (lf 35738356244511) (lf 60480320978986) (lf 8486322028001467220020)) (node (node (lf 10625756967207516225552) (lf 101166478917674) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 5973352519) (lf 3260675) (lf 116560715481146))) (node (node (node (lf 873787397950718084) (lf 15301640278) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318390292621) (lf 48384216432660) (lf 1116991671687872523)) (node (node (lf 5435957257) (lf 7231979435594699227144) (lf 5435957257) (lf 5435957257)) (lf 828761849185206420) (lf 7181475939) (lf 8855473069064303984668)) (node (node (lf 87421711769747) (lf 999900282413105174) (lf 87421711769747) (lf 87421711769747)) (lf 12953575601) (lf 62129856913457) (lf 1116991671688151092)) (node (node (lf 12013838499) (lf 104465953521726) (lf 12013838499) (lf 12013838499)) (lf 1663051) (lf 3211535) (lf 12885606464))) (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 7449600047) (lf 66526426882133) (lf 136348502523990)) (node (node (lf 14161207443) (lf 972852293282758664) (lf 14161207443) (lf 14161207443)) (lf 16711622839) (lf 15369781412) (lf 9150422824656682041388)) (node (node (lf 15944663597068) (lf 7305793443383040573466) (lf 15944663597068) (lf 15944663597068)) (lf 5704884293) (lf 679987) (lf 136351522422836)) (node (node (lf 12148056197) (lf 1071975470918910040) (lf 12148056197) (lf 12148056197)) (lf 44535388921925) (lf 3195163) (lf 9150593979034708475980))) (node (node (node (lf 1155085) (lf 131956831289446) (lf 1155085) (lf 1155085)) (lf 11216124826914795126800) (lf 51683154083866) (lf 9150359765465805717532)) (node (node (lf 12147925125) (lf 101164465651724) (lf 12147925125) (lf 12147925125)) (lf 105015911211163) (lf 1071983720075411622) (lf 119858310889516)) (node (node (lf 6375596059) (lf 828759099599880230) (lf 6375596059) (lf 6375596059)) (lf 1630279) (lf 16577781943) (lf 123157516910646)) (node (node (lf 11879637157) (lf 1071961172301643838) (lf 11879637157) (lf 11879637157)) (lf 5302214727) (lf 3211569) (lf 9150566961834990714964)))) (node (node (node (node (lf 548899) (lf 1035947767908483158) (lf 548899) (lf 548899)) (lf 95669055742114) (lf 6107603027) (lf 954848891969896476)) (node (node (lf 1433735) (lf 828753600028393480) (lf 1433735) (lf 1433735)) (lf 12550824099) (lf 1843297) (lf 1116978477548617756)) (node (node (lf 14563942537) (lf 891794097059708948) (lf 14563942537) (lf 14563942537)) (lf 7084410014100092207262) (lf 62129856929839) (lf 9150449850652492824628)) (node (node (lf 15100813471) (lf 855777393057972266) (lf 15100813471) (lf 15100813471)) (lf 5973270537) (lf 3350935) (lf 9150611983537613340730))) (node (node (node (lf 1409392645) (lf 868438) (lf 1409392645) (lf 1409392645)) (lf 11879686285) (lf 118761551708308) (lf 1008906378532012043)) (node (node (lf 9731940489) (lf 7305793433487435923464) (lf 9731940489) (lf 9731940489)) (lf 531458844581576726) (lf 15369789603) (lf 10469851164)) (node (node (lf 120407194820755) (lf 7010483408616565243930) (lf 120407194820755) (lf 120407194820755)) (lf 5033730115) (lf 62129789796400) (lf 1008905279691817012)) (node (node (lf 15235113123) (lf 972886383511928902) (lf 15235113123) (lf 15235113123)) (lf 58829979607107) (lf 3326223) (lf 1026926275271098432))) (node (node (node (lf 581639) (lf 136354475212896) (lf 581639) (lf 581639)) (lf 16040468655) (lf 6510288981) (lf 1117015861950873696)) (node (node (lf 29139004465157) (lf 8781325796003048243212) (lf 29139004465157) (lf 29139004465157)) (lf 16711622837) (lf 61029942616135) (lf 105564659515436)) (node (node (lf 10537361557) (lf 828753601639006240) (lf 10537361557) (lf 10537361557)) (lf 117111747289283) (lf 2023603) (lf 9150503894947532996662)) (node (node (lf 125906229436549) (lf 7453367415764194721854) (lf 125906229436549) (lf 125906229436549)) (lf 42336164282380) (lf 3244321) (lf 9150611993433217990732))) (node (node (node (lf 81000834017446539126980612) (lf 136355548954736) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 16174686381) (lf 120410684874907) (lf 9150395794262824747036)) (node (node (lf 117110136283269) (lf 8191210129628363997196) (lf 117110136283269) (lf 117110136283269)) (lf 1532077) (lf 62129454243941) (lf 9150593961442522431532)) (node (node (lf 14966595743) (lf 909828290939273254) (lf 14966595743) (lf 14966595743)) (lf 6912925767) (lf 8121139304) (lf 125356540198966)) (node (node (lf 11879637129) (lf 108858631127110) (lf 11879637129) (lf 11879637129)) (lf 13893198023) (lf 3293511) (lf 1008922871877861460)))) (node (node (node (node (lf 1335429) (lf 1026943867054456918) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 14295916691) (lf 1116978477548142603)) (node (node (lf 1695919) (lf 7305676339897124077576) (lf 1695919) (lf 1695919)) (lf 29140413874196) (lf 53332622835744) (lf 1008892085552283676)) (node (node (lf 972865490509791368) (lf 828753600967917590) (lf 972865490509791368) (lf 972865490509791368)) (lf 864796144030826654) (lf 132507192058031) (lf 918833287144243252)) (node (node (lf 15100813457) (lf 1071950177185366058) (lf 15100813457) (lf 15100813457)) (lf 5436383241) (lf 3260681) (lf 9150666026733141884986))) (node (node (node (lf 11074084997) (lf 125358956118106) (lf 11074084997) (lf 11074084997)) (lf 3288719399) (lf 48934106488855) (lf 1008908580172857402)) (node (node (lf 792721505079361672) (lf 7969885227341442498568) (lf 792721505079361672) (lf 792721505079361672)) (lf 9076626847213796245654) (lf 1876069) (lf 8264952087519248678956)) (node (node (lf 981886983952621714) (lf 7305658335394219212826) (lf 981886983952621714) (lf 981886983952621714)) (lf 14161584323) (lf 16175186096) (lf 9150611980239078457396)) (node (node (lf 55528894341157) (lf 111063023091786) (lf 55528894341157) (lf 55528894341157)) (lf 113813212455107) (lf 3293461) (lf 136352327729216))) (node (node (node (lf 1630343) (lf 1080989262411546724) (lf 1630343) (lf 1630343)) (lf 12819226791) (lf 136904298930389) (lf 15436144742)) (node (node (lf 10182981046450943836164) (lf 7010483400919983849484) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1531963) (lf 4353927054535982596166) (lf 8412670155297269645356)) (node (node (lf 720662262378037388) (lf 891800694129475616) (lf 720662262378037388) (lf 720662262378037388)) (lf 117111747289221) (lf 135255098540210) (lf 116560447045686)) (node (node (lf 10847144907794593103878) (lf 8781532989073698357310) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 13758972044) (lf 3162407) (lf 1117004865827848268))) (node (node (node (lf 918828891648401540) (lf 7305577260705321746440) (lf 918828891648401540) (lf 918828891648401540)) (lf 8855301943827497320592) (lf 1826911) (lf 9150404801462079504412)) (node (node (lf 10671546515) (lf 891789699013197836) (lf 10671546515) (lf 10671546515)) (lf 1581213) (lf 7584161895) (lf 125355869110316)) (node (node (lf 12819095703) (lf 101166210678822) (lf 12819095703) (lf 12819095703)) (lf 127007486173379) (lf 16712122584) (lf 1116992771199942710)) (node (node (lf 12416491657) (lf 111057654382666) (lf 12416491657) (lf 12416491657)) (lf 16040714439) (lf 3244369) (lf 8486529211176512684116)))) (node (node (node (node (lf 1597575) (lf 15033172054) (lf 1597575) (lf 1597575)) (lf 26941055082509) (lf 46734814781461) (lf 11543085067)) (node (node (lf 3288473613) (lf 891813890416492552) (lf 3288473613) (lf 3288473613)) (lf 3557064724) (lf 15101313184) (lf 1026906484061798428)) (node (node (lf 50031738724379) (lf 891813891356016662) (lf 50031738724379) (lf 50031738724379)) (lf 4362584112) (lf 1080995317645164718) (lf 8855392017465150701620)) (node (node (lf 2886000675) (lf 891817192172601406) (lf 2886000675) (lf 2886000675)) (lf 5973352457) (lf 3244301) (lf 112163071557696))) (node (node (node (lf 13221601413) (lf 131956025983066) (lf 13221601413) (lf 13221601413)) (lf 4228243499) (lf 4353854988144777773126) (lf 12885426187)) (node (node (lf 1812127763) (lf 909801898499457032) (lf 1812127763) (lf 1812127763)) (lf 12416639157) (lf 55531914428452) (lf 98967589650476)) (node (node (lf 15944730714125) (lf 855785094605422618) (lf 15944730714125) (lf 15944730714125)) (lf 15235342531) (lf 974931) (lf 1116991671688314932)) (node (node (lf 15369281699) (lf 12348883024) (lf 15369281699) (lf 15369281699)) (lf 119860593524939) (lf 3277079) (lf 1080976068271849548))) (node (node (node (lf 106507) (lf 131956697071716) (lf 106507) (lf 106507)) (lf 62126769446959) (lf 136354476007636) (lf 16643981323)) (node (node (lf 117108525670547) (lf 7010510422517748121612) (lf 117108525670547) (lf 117108525670547)) (lf 32438948806682) (lf 135805726941351) (lf 94565114232876)) (node (node (lf 4228128799) (lf 7231979450987862016036) (lf 4228128799) (lf 4228128799)) (lf 954875284410613892) (lf 8121147447) (lf 8486484158687564480566)) (node (node (lf 12282355879) (lf 104460584615998) (lf 12282355879) (lf 12282355879)) (lf 5436465227) (lf 3195179) (lf 116555346788436))) (node (node (node (lf 385055) (lf 675614716265152520) (lf 385055) (lf 385055)) (lf 3557187603) (lf 123710025195727) (lf 9150503880653881835548)) (node (node (lf 10134659209) (lf 8781650055176219508748) (lf 10134659209) (lf 10134659209)) (lf 864793395117523100) (lf 8121032805) (lf 11543593004)) (node (node (lf 35736342732817) (lf 891803991053746214) (lf 35736342732817) (lf 35736342732817)) (lf 1035941177349128326) (lf 16711876792) (lf 9150449853951027707962)) (node (lf 101166211170440) (lf 6510223437) (lf 3285391) (lf 8855473099850629562452))))) (node (node (node (node (node (lf 286731) (lf 131955623329876) (lf 286731) (lf 286731)) (lf 90067113590792198824411146) (lf 101553901350691461298487312) (lf 3219847)) (node (node (lf 1433745) (lf 7305631303900850290696) (lf 1433745) (lf 1433745)) (lf 12550856883) (lf 1008928926708908190) (lf 1026906483659030556)) (node (node (lf 12416360585) (lf 7231979442191768993812) (lf 12416360585) (lf 12416360585)) (lf 35738356211759) (lf 58830449360938) (lf 100067638165556)) (node (node (lf 10805829789) (lf 972878685991010346) (lf 10805829789) (lf 10805829789)) (lf 7047094343) (lf 3293443) (lf 1116994970223034426))) (node (node (node (lf 872488965) (lf 1080990361923141718) (lf 872488965) (lf 872488965)) (lf 11611234445) (lf 119311307530437) (lf 12080701492)) (node (node (lf 3288604689) (lf 7305766411889671651336) (lf 3288604689) (lf 3288604689)) (lf 1499191) (lf 7181492323) (lf 9150620974244193681436)) (node (node (lf 120407194837147) (lf 891795194960723990) (lf 120407194837147) (lf 120407194837147)) (lf 106115691323553) (lf 62129856716849) (lf 12080300084)) (node (node (lf 15235063971) (lf 1071961177267748926) (lf 15235063971) (lf 15235063971)) (lf 50033081294923) (lf 3244303) (lf 1008911876761583680))) (node (node (node (lf 73735) (lf 1117015860944126048) (lf 73735) (lf 73735)) (lf 11879702699) (lf 6510288983) (lf 136347495612427)) (node (node (lf 7748434236364146507923) (lf 999873891047030792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16711622839) (lf 125909249589412) (lf 8412580083304722071596)) (node (node (lf 17594132365324) (lf 7453376403172240179226) (lf 17594132365324) (lf 17594132365324)) (lf 6778626117) (lf 64877763379250) (lf 9150422830154240180278)) (node (node (lf 15369412773) (lf 122058139566174) (lf 15369412773) (lf 15369412773)) (lf 44535388921869) (lf 3326235) (lf 8486529206778466173004))) (node (node (node (lf 42334217805837) (lf 136354877866086) (lf 42334217805837) (lf 42334217805837)) (lf 12953460911) (lf 50033282596890) (lf 94568469331996)) (node (node (lf 14295408773) (lf 972878683977744396) (lf 14295408773) (lf 14295408773)) (lf 855786745484361882) (lf 1108012517094375590) (lf 8412724198492798189612)) (node (node (lf 4228112407) (lf 855785095410728998) (lf 4228112407) (lf 4228112407)) (lf 5839052867) (lf 136356019617974) (lf 8486529194683838267446)) (node (node (lf 12416508069) (lf 7453376426261984362564) (lf 12416508069) (lf 12416508069)) (lf 6375989323) (lf 3309873) (lf 119860995244116)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080983764853276758) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 102266259734699) (lf 6107619411) (lf 85770967367708)) (node (node (lf 1695879) (lf 7305658325498614562824) (lf 1695879) (lf 1695879)) (lf 12550824083) (lf 53332689952801) (lf 10469687324)) (node (node (lf 14564139169) (lf 81370840432660) (lf 14564139169) (lf 14564139169)) (lf 864796144299327662) (lf 13503521126143398363182) (lf 105565196386356)) (node (node (lf 10805813393) (lf 7969849217236121141290) (lf 10805813393) (lf 10805813393)) (lf 7047012361) (lf 3178761) (lf 125356808634426))) (node (node (node (lf 2483134469) (lf 1117024657037197398) (lf 2483134469) (lf 2483134469)) (lf 11611185293) (lf 117112082825364) (lf 1080963975187660854)) (node (node (lf 10805715085) (lf 882780299124572168) (lf 10805715085) (lf 10805715085)) (lf 7010591510958326464662) (lf 15504007363) (lf 9150666010240467468316)) (node (node (lf 120409073868947) (lf 7305631313796454940698) (lf 120409073868947) (lf 120409073868947)) (lf 5033746499) (lf 62129386946608) (lf 9150593965840568942644)) (node (node (lf 8338730055520019054755) (lf 999907981276201030) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 99739700883462732043010058) (lf 3178773) (lf 9150611986836148224064))) (node (node (node (lf 1122439) (lf 8855473108646722584676) (lf 1122439) (lf 1122439)) (lf 11745452199) (lf 66526963769429) (lf 1117015860944044043)) (node (node (lf 46731190509573) (lf 6272586616372495335436) (lf 46731190509573) (lf 46731190509573)) (lf 1581241) (lf 61029942616103) (lf 918828889097732140)) (node (node (lf 10537361549) (lf 7305703374689027883040) (lf 10537361549) (lf 10537361549)) (lf 125907840311491) (lf 1859795) (lf 8265096208204882935862)) (node (node (lf 8412526040113556504708) (lf 882809985938522174) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 43985633050636) (lf 3277089) (lf 125358016593996))) (node (node (node (lf 112711552966797) (lf 7305541231908302716936) (lf 112711552966797) (lf 112711552966797)) (lf 16174817457) (lf 122060489244874) (lf 98966515908636)) (node (node (lf 7822230220957683957892) (lf 8781505939988143390732) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 1532061) (lf 66527500755045) (lf 123156845821996)) (node (node (lf 10671579287) (lf 101166210482214) (lf 10671579287) (lf 10671579287)) (lf 56630687883331) (lf 8121139288) (lf 1035927976967716918)) (node (node (lf 12416508041) (lf 8191327255104513048646) (lf 12416508041) (lf 12416508041)) (lf 14966972619) (lf 3162443) (lf 8855446078252865290324)))) (node (node (node (node (lf 1597573) (lf 123152416637014) (lf 1597573) (lf 1597573)) (lf 26941055131685) (lf 14698569923) (lf 10469212171)) (node (node (lf 927837191354318982) (lf 765686708812726280) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557179428) (lf 53332220182560) (lf 9150593952646429409308)) (node (node (lf 972878685320429716) (lf 7305676347593705472022) (lf 972878685320429716) (lf 972878685320429716)) (lf 860289795624386718) (lf 131957436235982) (lf 9150503893848021368884)) (node (node (lf 15101075617) (lf 101166881570864) (lf 15101075617) (lf 15101075617)) (lf 7047159877) (lf 3293449) (lf 136351925076026))) (node (node (node (lf 13221568645) (lf 1117012562409242714) (lf 13221568645) (lf 13221568645)) (lf 4228259887) (lf 47834326425623) (lf 12482723851)) (node (node (lf 1204243) (lf 8191246156226359771144) (lf 1204243) (lf 1204243)) (lf 9076653869361651826838) (lf 57731139018789) (lf 8412526040109193527340)) (node (node (lf 1286173) (lf 7305676349792728727578) (lf 1286173) (lf 1286173)) (lf 15235326147) (lf 16175186096) (lf 125356405981236)) (node (node (lf 55528894275589) (lf 972888582535184458) (lf 55528894275589) (lf 55528894275589)) (lf 120410416455883) (lf 3162391) (lf 9150539935839179931724))) (node (node (node (lf 1188959098322862084) (lf 1117018059967381604) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 16040452263) (lf 15101272277) (lf 15435874315)) (node (node (lf 10537312403) (lf 7305631306099873546252) (lf 10537312403) (lf 10537312403)) (lf 34088820293674) (lf 131407143526599) (lf 9150539918246993887276)) (node (node (lf 1302559) (lf 87967910199328) (lf 1302559) (lf 1302559)) (lf 125907840311429) (lf 2023543) (lf 1008906378532274230)) (node (node (lf 10847144912193109417990) (lf 891817185193279550) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 112713499443340) (lf 3227943) (lf 136353133035596))) (node (node (node (lf 918828892453732493) (lf 666607517010395144) (lf 918828892453732493) (lf 918828892453732493)) (lf 1466419) (lf 53332690034775) (lf 100066027552796)) (node (node (lf 12282159251) (lf 8781541968785162420236) (lf 12282159251) (lf 12282159251)) (lf 1482925) (lf 8121032807) (lf 8855473077860397006892)) (node (node (lf 14966579351) (lf 1071957877524906022) (lf 14966579351) (lf 14966579351)) (lf 113263053914246) (lf 16712122552) (lf 9150666024534118629430)) (node (node (lf 828759099600830600) (lf 118754235842640) (lf 828759099600830600) (lf 828759099600830600)) (lf 16040845519) (lf 3260753) (lf 8855464092651374805076)))) (node (node (node (node (lf 1335443) (lf 1035953265466703958) (lf 1335443) (lf 1335443)) (lf 26391299309604) (lf 48384216547396) (lf 954862086109429812)) (node (node (lf 5435957261) (lf 101164197216264) (lf 5435957261) (lf 5435957261)) (lf 12148170917) (lf 15101264032) (lf 9150611967044938924060)) (node (node (lf 85231410240267290920763402) (lf 909828289865531414) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 4362584096) (lf 131407076245678) (lf 9150539922645040398388)) (node (node (lf 6644097059) (lf 909831590682116158) (lf 6644097059) (lf 6644097059)) (lf 7047094281) (lf 3260685) (lf 954868679890862144))) (node (node (node (lf 11074183301) (lf 136354072559706) (lf 11074183301) (lf 11074183301)) (lf 7449468971) (lf 1777753) (lf 1117009263874179083)) (node (node (lf 10403094675) (lf 972852292208951304) (lf 10403094675) (lf 10403094675)) (lf 12953526455) (lf 57181383196708) (lf 8486322023603420708908)) (node (node (lf 18143888187405) (lf 909828290133966874) (lf 18143888187405) (lf 18143888187405)) (lf 14161633475) (lf 974899) (lf 12080463924)) (node (node (lf 125905692565667) (lf 130854232637520) (lf 125905692565667) (lf 125905692565667)) (lf 119860459299010) (lf 3293463) (lf 8412724216084984234060))) (node (node (node (lf 221195) (lf 136354743648356) (lf 221195) (lf 221195)) (lf 62126769446957) (lf 1794139) (lf 8412490002516081475612)) (node (node (lf 117110136283283) (lf 8191102043237306908684) (lf 117110136283283) (lf 117110136283283)) (lf 12819325083) (lf 131407143297191) (lf 1080958476085805100)) (node (node (lf 6375612447) (lf 90166933454884) (lf 6375612447) (lf 6375612447)) (lf 1026932878448541828) (lf 7986798679) (lf 119858981978166)) (node (node (lf 15503646887) (lf 1071961172301447230) (lf 15503646887) (lf 15503646887)) (lf 5436465223) (lf 3309867) (lf 1080980466318360660))) (node (node (node (lf 647215) (lf 675614717875765256) (lf 647215) (lf 647215)) (lf 3959873587) (lf 123710025195679) (lf 112160655638556)) (node (node (lf 14563860629) (lf 7010456383720266088468) (lf 14563860629) (lf 14563860629)) (lf 1564735) (lf 8121098345) (lf 9150666019036560490540)) (node (node (lf 53330676293661) (lf 909818389563260966) (lf 53330676293661) (lf 53330676293661)) (lf 5436399685) (lf 3162371) (lf 9150503897146556252218)) (node (lf 101166882275464) (lf 7583965261) (lf 3309935) (lf 126458065109076))))) (node (node (node (node (node (lf 548875) (lf 136353669906516) (lf 548875) (lf 548875)) (lf 90068884478223274941366282) (lf 1728595) (lf 123154362793995)) (node (node (lf 1695889) (lf 720650712538939400) (lf 1695889) (lf 1695889)) (lf 12282388643) (lf 123160269275294) (lf 85769021210652)) (node (node (lf 14563844233) (lf 8191210134026410508308) (lf 14563844233) (lf 14563844233)) (lf 106115691372719) (lf 1957999) (lf 7527136372163099492404)) (node (node (lf 123705863954589) (lf 7231979454286396899370) (lf 123705863954589) (lf 123705863954589)) (lf 5436399625) (lf 3318163) (lf 12482953274))) (node (node (node (lf 1409359877) (lf 15435874390) (lf 1409359877) (lf 1409359877)) (lf 11879686309) (lf 119311307415701) (lf 12080021515)) (node (node (lf 5436088337) (lf 855758701360300040) (lf 5436088337) (lf 5436088337)) (lf 30239992635415) (lf 15504023779) (lf 126454307012636)) (node (node (lf 120407060603027) (lf 82470352060438) (lf 120407060603027) (lf 120407060603027)) (lf 12953526449) (lf 62129454063665) (lf 119858847760436)) (node (node (lf 11476983971) (lf 107764488208452) (lf 11476983971) (lf 11476983971)) (lf 50032947060803) (lf 3260687) (lf 9150593972437638709312))) (node (node (node (lf 188423) (lf 15033253984) (lf 188423) (lf 188423)) (lf 11879702695) (lf 66526963769431) (lf 1117012562409111563)) (node (node (lf 1220629) (lf 7010429357724455305228) (lf 1220629) (lf 1220629)) (lf 1515701) (lf 15369535652) (lf 864785693569187884)) (node (node (lf 88521223397517) (lf 891797393983979546) (lf 88521223397517) (lf 88521223397517)) (lf 6778691653) (lf 2023651) (lf 8486421108292781178934)) (node (node (lf 15369281669) (lf 130854232637544) (lf 15369281669) (lf 15369281669)) (lf 43985633099844) (lf 3178785) (lf 1026932872340865100))) (node (node (node (lf 80999653353768227677749252) (lf 1117024657037197418) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 16174686383) (lf 122610245066955) (lf 8486313007608072929308)) (node (node (lf 14295670933) (lf 7231979437793722482700) (lf 14295670933) (lf 14295670933)) (lf 1581243) (lf 1108016365720617126) (lf 8486511174787770613804)) (node (node (lf 6375596055) (lf 882806693175001126) (lf 6375596055) (lf 6375596055)) (lf 6912794691) (lf 2039929) (lf 1026920777712959542)) (node (node (lf 11208532105) (lf 107759119499332) (lf 11208532105) (lf 11208532105)) (lf 7449731147) (lf 3350935) (lf 8412724220483030745172)))) (node (node (node (node (lf 1106053) (lf 1117012562409111638) (lf 1106053) (lf 1106053)) (lf 102266125508770) (lf 14698586323) (lf 1008892087498440732)) (node (node (lf 1433759) (lf 747672310303211528) (lf 1433759) (lf 1433759)) (lf 6863008549520194945170) (lf 53332622901328) (lf 8412724189696705167388)) (node (node (lf 14564139145) (lf 7305604289999667413014) (lf 14564139145) (lf 14564139145)) (lf 864796144299327646) (lf 13503516619794991923246) (lf 8265060178308352278580)) (node (node (lf 15100813469) (lf 891806190077001770) (lf 15100813469) (lf 15100813469)) (lf 5973352517) (lf 3211529) (lf 126456320278586))) (node (node (node (lf 2483200005) (lf 16107044950) (lf 2483200005) (lf 2483200005)) (lf 1433647) (lf 118761551593620) (lf 1116992772206690358)) (node (node (lf 11879456909) (lf 882780300735184904) (lf 11879456909) (lf 11879456909)) (lf 9076653869361651925158) (lf 15504007331) (lf 136349911810076)) (node (node (lf 837756402579759250) (lf 7305649328194964455450) (lf 837756402579759250) (lf 837756402579759250)) (lf 13356277955) (lf 1974510) (lf 123157382692916)) (node (node (lf 1351717) (lf 108864000032838) (lf 1351717) (lf 1351717)) (lf 99740291179273090748661770) (lf 3195157) (lf 125357211287616))) (node (node (node (lf 1237127) (lf 9150621013826612281444) (lf 1237127) (lf 1237127)) (lf 12819226795) (lf 8120901717) (lf 15033171979)) (node (node (lf 46732801187861) (lf 7010456379322219577356) (lf 46732801187861) (lf 46732801187861)) (lf 16711688377) (lf 57731273252903) (lf 9150503889449974857772)) (node (node (lf 88521223348365) (lf 101165807829024) (lf 88521223348365) (lf 88521223348365)) (lf 125908377182403) (lf 1859763) (lf 8486457137089800208438)) (node (node (lf 30239724199971) (lf 7969876249829001691198) (lf 30239724199971) (lf 30239724199971)) (lf 112713566560397) (lf 3326241) (lf 8855473095452583051340))) (node (node (node (lf 774704907479523460) (lf 630578719991365640) (lf 774704907479523460) (lf 774704907479523460)) (lf 16174686353) (lf 122060489244826) (lf 8486322014807327686684)) (node (node (lf 10256632915856606773254) (lf 891789697402585100) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 1581237) (lf 7047274597) (lf 1026915280154820652)) (node (node (lf 12819095707) (lf 972878685722574886) (lf 12819095707) (lf 12819095707)) (lf 56630687948871) (lf 8121024600) (lf 8855473083357955145782)) (node (node (lf 12416589989) (lf 972886378143219782) (lf 12416589989) (lf 12416589989)) (lf 16040714443) (lf 3195211) (lf 9150593983432754987092)))) (node (node (node (node (lf 1204359) (lf 1080987063388209238) (lf 1204359) (lf 1204359)) (lf 26941055131661) (lf 14698569875) (lf 1008900883591462956)) (node (node (lf 1140957193) (lf 7305703361494888349704) (lf 1140957193) (lf 1140957193)) (lf 3557179412) (lf 123710025179297) (lf 123155772080156)) (node (node (lf 972878685320413320) (lf 7453250300183650320406) (lf 972878685320413320) (lf 972878685320413320)) (lf 1581121) (lf 131957436235950) (lf 112162266251316)) (node (node (lf 2617548835) (lf 1071957878195994672) (lf 2617548835) (lf 2617548835)) (lf 7046995977) (lf 3178765) (lf 8412634137495366893632))) (node (node (node (lf 10000375941) (lf 14630600794) (lf 10000375941) (lf 10000375941)) (lf 7449485359) (lf 52232641372183) (lf 1008911878707740736)) (node (node (lf 1543675923) (lf 891787499989942280) (lf 1543675923) (lf 1543675923)) (lf 9076653868811560468630) (lf 57181383442500) (lf 810742498040643628)) (node (node (lf 18143888236565) (lf 765696604417376282) (lf 18143888236565) (lf 18143888236565)) (lf 13624729795) (lf 1974448) (lf 8855473082258443518004)) (node (node (lf 10773348923200854310916) (lf 118759604551760) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 120410282221763) (lf 3211543) (lf 116561923440716))) (node (node (node (lf 1122437) (lf 15301689444) (lf 1122437) (lf 1122437)) (lf 16040583343) (lf 16711885013) (lf 16107044875)) (node (node (lf 12147925139) (lf 738667310071709708) (lf 12147925139) (lf 12147925139)) (lf 34088820293658) (lf 131407143526567) (lf 116559775957036)) (node (node (lf 2214846491) (lf 101166076264484) (lf 2214846491) (lf 2214846491)) (lf 125908377182341) (lf 8121147495) (lf 1026920777310191670)) (node (node (lf 12282290339) (lf 891817186803892286) (lf 12282290339) (lf 12282290339)) (lf 13758922892) (lf 3260711) (lf 1008922871206690900))) (node (node (node (lf 918828892453707908) (lf 666607518621007880) (lf 918828892453707908) (lf 918828892453707908)) (lf 3691421747) (lf 53332690001999) (lf 9150449837458353291292)) (node (node (lf 12282224791) (lf 999876089399083020) (lf 12282224791) (lf 12282224791)) (lf 1482909) (lf 66528037642341) (lf 9150620983040286703660)) (node (node (lf 14966841503) (lf 7231979452087373643814) (lf 14966841503) (lf 14966841503)) (lf 126457193447558) (lf 136905708208312) (lf 131953610063926)) (node (lf 101166882275492) (lf 6510223439) (lf 3342673) (lf 9150611997831264501844)))) (node (node (node (node (lf 1597587) (lf 125351439925334) (lf 1597587) (lf 1597587)) (lf 26391299309580) (lf 48384216547348) (lf 1008905281637974068)) (node (node (lf 2214731785) (lf 972878683709308936) (lf 2214731785) (lf 2214731785)) (lf 12148170901) (lf 1859683) (lf 125354795368476)) (node (node (lf 85232590831888008332066826) (lf 101165136740374) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 4362469408) (lf 1974385) (lf 116560312827956)) (node (node (lf 11208532131) (lf 104465953325118) (lf 11208532131) (lf 11208532131)) (lf 7047159817) (lf 3293453) (lf 9150539929242110165056))) (node (node (node (lf 13221666949) (lf 125359358771296) (lf 13221666949) (lf 13221666949)) (lf 4228243495) (lf 53332287348821) (lf 123154362794070)) (node (node (lf 10403111059) (lf 999873890375827464) (lf 10403111059) (lf 10403111059)) (lf 12953526455) (lf 125909316706469) (lf 819749697295401004)) (node (node (lf 17594132414484) (lf 972878684917268506) (lf 17594132414484) (lf 17594132414484)) (lf 15235375299) (lf 811091) (lf 9150666023434607001652)) (node (node (lf 125906229436579) (lf 999917876880851032) (lf 125906229436579) (lf 125906229436579)) (lf 119860593516738) (lf 3326231) (lf 8486511192379956658252))) (node (node (node (lf 352267) (lf 1117019159479009382) (lf 352267) (lf 352267)) (lf 62126769446929) (lf 52232909840411) (lf 8486276978811053899804)) (node (node (lf 10537312389) (lf 828755799320117260) (lf 10537312389) (lf 10537312389)) (lf 12550824091) (lf 135805189808295) (lf 1116987273641639980)) (node (node (lf 2080595991) (lf 828755801064947750) (lf 2080595991) (lf 2080595991)) (lf 1026937276495052932) (lf 16712130791) (lf 8486511180285328752694)) (node (node (lf 127005875364007) (lf 8191327250706466537534) (lf 127005875364007) (lf 127005875364007)) (lf 6376005711) (lf 3326251) (lf 1117009263874195540))) (node (node (node (lf 81605370723245044590002182) (lf 7305604282303086018568) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12282405043) (lf 123160269373646) (lf 8486457122796149047324)) (node (node (lf 14563942551) (lf 7010483405318030360596) (lf 14563942551) (lf 14563942551)) (lf 35738356244535) (lf 61030076604459) (lf 136350985551916)) (node (node (lf 10625612834976808796176) (lf 999890383050244134) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 7047012421) (lf 3195139) (lf 8412670162993851039802)) (node (lf 101166882259080) (lf 62128917192781) (lf 3342703) (lf 1117009263874359380))))))
set_option maxRecDepth 524288 in
private def p16352 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x23fc09d88d2918f231c49542d782360b5a463c8fd027a233a09cc1370272231a16ac20305a906ae0d481ab0aa52aee02481970af92ae611f81690b4905ae058816b01292ade1f98378956b128c25d45e7804a0f1403445df8bce177a0afc15f01760472559c57f0b1d291e0238a469563066410c8204955f021c042851882db05b405f80f886f70fac1bd43cd80ca0f32556c4590af506560ca849c9557102421f841e95530b3c2bd4aa78a9a130228dc3f50a350dee19b837a86c3150425d435986b200541b04aa580760f3c551c33106b515ce2b9854709852a86207842a953f103c216421f80b6017c10f4a9d8a9a130c260804106660d6a54dc27f05452a661a884c4952f10f424c4a958886107a549c34108512a462558022951f107c29d856c951b12ac2548022832315642b641878322061c04a4a8b88aa1262544c43d0ad92a1e070842a843f097410f4a85819e050a16dc27905b528e602e805b0bd705f40a0431589461412171c24f05c60c522f1c0490bd6178c51c80058b4a00140e94a8387760efc19883d6806300c40384a8182da02fc0974a33858203e24cec165055203ba26ac4d509b2154a19dc33b0672154a2ddc2a9016e28cc2dd80ee8be317c44ce4a7f8c060d6a53ec5470ae929ee0278173012928460bb8a1094f3060403485990b91284612b8a108b6316c42cd4a4f949e060253bc32f07e20dd253ac2a50615160e0788a190b0529ce0428083062129c6197837494df0cbc1ad4a4584fa0b5a2ebc5a10bad28fe12b851a947b0b4c18541a383460732518c2570621286e0a8806e8d3328cc2dd8a4280cf019c302c59b0b2229aa02ac157026e009c02a4603866a0ccc2a942b594d628f4521426184ae0c4a04dc277052900b604d802d04360982156c2ad0a960ad2130c05b04c118060248a3083ab01240ea45ff81321a622fec1591489169e0ac85a68bf7056451f45e582b217922fcc39b1435047602e811c83a301240e8406b80b601aa08fc05d023d048602e812080cf016c03343af80c20eba1b8c04b06e103c602380f081df011c07743ad80c20eb21d8c061076101a602d80688b0318042c045b18c0216c22d0c6030b4115f6301857c8bdb180c2f645e78bce17fa2fbc5e70bed17462fc85fc8b9b17e42e845898bf617322bfc6050afd00362c4800c8b07160c00645818b0200322bfc57f001915f62be800c80ab027c0228054946701245194a438176011c5214a5982ae29620f0c05103c103e602780f886ef014c1bb437980a60de252dc55f0ae5285e19b8a1693f701444fd405594b6015252cc05d017204dc08e4a4d8142293248ec16100920aa452c437b80a60dea24bc49702d6121a2f8c96b055224722ecc5e70be1170630185c08b0b00342c285d88b4f02dc07740bd817a008a26ec3f309b9074e02481d280ff169c03f4a6d84ce0252535c04500a907560ea807e946708e451945ef8c0a17ba534c03b00e1291e03f8a4701e1137612a84dc94cf0aa40004a6587ea1222531c251042128d651a83d294c300ec0374a3f808a03c251ac331077d05fe17f817e8b43168403f4a31946a074a014c045005201522f2c09f046600022cac0451461137626e851c8003011400085f90bb207440048003147d000602285950b7a00020eac5e503a92906006807f148215fa52fc24b0a39168e2d1807e94bb092c2974a5b949e05fa52cc0bb01dd292e206847508c517760b7824984920c42102c05f0409167e2ee85f90b3d08a605782291495162e2c585f694af069c12682108b0b17e42c245a98b5201fa52ac279052d294e16082ae862b05bc18a414f815a053a528c27905ad17a605585e88bb709e414a4207840e01fc52085da8bab18042ea4a4f8b9616463008590949b012401380548b3318142cc45e18bc2098a525c03900dd292630285da8bcb17942ea469982ae04e403f80690b42180c2cb465f807601ca2f4c03100dd16ae32f866703661a622c5c07f0b1616aa2d2c5a500fd178e30085e88003015400080ee84c3019c13085990c0a178a2c3c58700fd16e630085b8948f16e42f2c6010b49161e2d38a1901dd0c3e2c385e4829f053c18745b58c0616d2522c0470052027c518c05500fe28c42c64a4382be03ba2e9c6030ba5170e30285c2948318142d145d78b8e06022ddc5bb0bf6175a51fc0ef00aa28f62da86030b1928ee2e485af8c0a16ba51cc5870bb128de2518500946b176403f85870b5128ce0cd81d08bc301fc2f08a318c061682187c03700dd0c36187808f061928be13685368527031c0d78292945b0d041eb4a2b8aae13d42b44a2984b20c6a513c409083d2896049848684e305f418e426984e209a404a4a23849a082a510c441143f102420e4a1d8022007c1ad48bd943a22f41c288b2943b286c46083891161286e1cc8383116d0dd60298374943317ec2dd41a5811a008a0d1c1a3034a154a50bc05307d60dd250ac3ed077d284e2978537049628461fa8094941f157c2bc4483838a131a23fc483012211fa230c3a908c12836128820c9417069c1044a09875211923f6ca090fda110c40b4a09888e11343ee4a078ab615b2502c4110826008a501c56d140314f414a49ff84ba14b24fec27d05fe0b524fdc1a7049a07824fcc475081a11823aac44908a21d5210ec25d043927de1fe84010f85) (q (ReplayFast.packedGroup 6 0x6029804f0002249203fc43d08aa1164305860d0c2210242ac843a80ab002c084809f004e022c044805300a20c3c131805500c604f403f8261033625ec4a382cd058229ac15a858d055217044ea8a3d02bd015618782630016042404f8027011602240298051009e010c535858d0b2616d42e0858907ee02e44bd8925128e169c09b815f00aa247415282d3062e0c2c4ea40b98016042404f802714d616342e08053009e066c16682c705820b4431b861f0c52192c13b83f9121e0aac0ab80b9026e0bfc08e43f9813e009c535858d0b6a02040298051001e02dc0ac8a4f026a04dc037893305d62674528863287ef098c0058109013e014c03f88d111de05640cd818084c7002c029820504c623bc1ce88f28643022c04482dd06150c3e08480c7009e01340884263821204f4102807f02b2002c04f80270112014c028801704c2066c4bd8001025e0b8416e898f13aa08e4533400180a2014c4bd8159013e022c044801905da0be41798209131e08e4533800114ea2752130c159013e293a03fc10900a6013c48d89251192066c03f42058112020400b800f029a17fc037407f8116014c0278019027a183c17682f90412185c48a8217043224640f789108017014c026810911360984442800b1162122c053832080170134029804f10f2042444d800b04c222140ac80b701e216e42e588b1014e066c0c08135027a01fc436419b891a15e203fc0a7009a014c027887902b202dc07885bd061e2864028888d0102010c007806f0426066c4498263044610041fc88970c0e08cc03f419b814e0134029804f10f2056405b80f10b72172c2db8a4900a22234044801700be08e40cd8a47040a0fdc1698181025e04dc43f42638102003c037821300a2014c026888d0446225c11980a504c50dc609e83708b8700ac1b8c09900d10986029804d04c20434459426180a601342fc88b08017013402988b1001617e4459400b809a014c005889b08b20434084804d00a6226c00588af04c10c860268053009e21e40ac80b700a22234045808900860dc40c085cb0b9216e42e185a7133a0a94452832106160b4c16e8a5910fd0dc6029804d10e509860288053009a22340278879011222dc31784f509fa194416082cd09c618b41308370915f013402988b1110a029c027887902b2122c2978537064e22bc2dc85cb030221ce09e887310d922be0268053009e21e405b8051111a022402185a7133a0a9413088a490e702240408053009a005c0078135026e21cc03748ad827a29e2317c053009a0144446804f10f20b0431782a9118a22922d8c02b013216c22f1c35108632a9c216400b809a014c458889b009e21e400588b3021a221445a848d00a2014c026888d009e21e444d808b01120b0416683130c520dc615488a4801710c422284490866192a003c4cf046602942f18371000e002c57148ab80a601344568af1115522b645688af06fa2302578c8b1072222da456c3851159293e5278a6a8b17162c2024aed840627f24fac45506b527a627d856e8c8715bc321487d809a27d443e89e9113921f64fa838710f927d602680531136242e48589a8921305f424a438b80a6013448485f9071627ac458438b87120e2c4604909921227d44f5490980a6013445e88c2821324240848aec8c03066c3004aef83660a6a4fac38d070e27d2576c90d13d7014c43a490d870e0e341c589f492130424029804d117a22dc029804d117a230c029804d117a0e0c460487390fe17fe175812e821321cc48689090bfe013408488a08bff01341c285fe921324344848872921b21cc0298109121a26a44f4c38d13752436029838712170e744d7490980a60134084889a90ef14f414b487590ea0e6c1ce89ee90eb27a41cf89ea90e7014c026887510e624241ce890a90eb21d41c3838d121921d6026887710e922b61bf88ac95d7129c26145ff82122272273c05d0bfd138e273854709c52ba6069841908b524b60138a6a91ab009430280688b6304f42d848d191a224b409d88d491a304f409b88d093e3150c29e843a916b01340298ae711691216234848480db01b41eb492388161072462c08b01120c841894889836612f22d8c0690b62034a43ec053009a226c1c288a090ef014c0268877070a21ca329c053009e013443e838510f11906029804d11120e144424433886615e65738053009a15e44f8839d116915e61c38385118910ce168865315ce013c0298051137e26b44918971086615e42af8641099e2712573c08d0112121a329c2d1131202240468487087a2b9c329836b091e18fa573c05313592b9625384e495c708cc30044478d0a111c3474ae1810e021428e4adf85da01ba090c45f024116a602381670b512b7619f855295b70fbc19f83b8830f061c24d44638236118a56cc5570ad12b5e1a38ad5894612da569c53b083d2b461a284fb096d2b3e25c85390ad5106e29f841b09752b3625384c0959713bc564c4a1096d2b1e26184c100822a8a562c45515412b0e01d80769583257c4b584ff12e92afe228856c957b116455449898abe15d24b0c32d148124ae1668574922f071426148ff84ee0a5a47ec50d0ba216a21d3c1b30bb50e961d283a71481234e25184b8919f113454748c784060ea44c489170552258216bc27d05ad04e609c88c68557156c15541398272) (ReplayFast.packedGroup 6 0x61404a406d868201b22bec40910190b6e08d82da8a2b033c52a433f867e1452128c24504a115e61088021077d15de27e856a8a8b107428bc3410981145619884c0890b110c343448190ee15aa0a2c17d028911ce25084eb096d117642389f910550206135853280a7014c040443b907a2194418836b08ea27b221cc17d09210dc62048370886714243fe441986d6134a1fcc34714410fde21e85768777033c467438b945a10721b8c0cf152907260e484c486cf14fc20e4327819e0a6a190c34715690c3e0e084c285970d5415ac00100450aae2008494854f05f409f425184a214c2131c0cf084509861358536849b107c120c543052d08b65038704844b05d407c409989da0012006c099001908261a28aca840b012455c412182c60482026c1710099005e057801683a7093450541cf87760ee42078331085906de02e805f05b5069e070842c825304a403d419f85a215ea0cec2d10ae9066e2af892a815b02b450d41098a9e1392068c34915690336501866c817315742ac8864815713e427984fd109d014e02988bc8103014c46085f91185014e4868874804b0094029407d832e08fc0e84031815600c203dc40f08dd01e62a9860300cf12bc0114055834e288a029c09700cd01361f6848480870b2c2ba4029833e078200cc5150126145a00bc22314c100162ab856a8003013c02680050002194c43d4001800200140278387071a249a006c02b11590016000810910fa0e2c002802900fa00641c28051009a2244084800110fa0e2c002802900fa006408686410052006c007838b002e11541ad8109000221f4002807d00320f4c22c848b070a10f4026864306d610e421a800d00a6010c030805d040a2202021c0a702b20f7405b80430b0e0a9c571819d0a89014e084800110fa0e2c002802900fa00640538159070a0f7405b804300a6018402a858703060aa418d4053809a22ea006c001021202dc1c5843d10fa0014014807d00320e1400b84590036003c22a835b0c860d9405381590916010c03c82330482014c2df85cf0b4e06040e7800d019a032c163861c80a7000405383c109160e141ee85f70a56101200bc001021221f41c58005005201f400c810d0c820424000887d07160014014807d0032005c31f843708720004084887d07160014014807d00320e1421e8017086615a43254019821a02dc028804d0086006c007801900b600ac45c888f110e0f8c1968159027a026402983c106b6106422a845701a601ec2d685b50afa073c2d340538056016c05b81590132014c1b84019821a0134443886f01722264086804d110e0564028888f0116022400c8327045602041608209061622542dd88a68173056402688b907c60184028888f016e010c0528233017201542c38437054a0aa445f88a715ce122c0c08183026e0c5c190888280fb023400d83b9071600a4002887d021a042405b800100a2013402183c1079e066c06881b7111e221c0ac813d0132170c029c59b0b3216e402980f100fa0d940af41b7821200ac002838b10fa043404e864102b2005c45640d1800a000402680d08337013402d80d190de0e1443840818102003c1758ade817305640528a4680a716dc02985a280f702dc2d085ad15d101562e585c70b721684029c36901e100a6455800580020424013838b10fa043405c819b013e00a40028a6b070e0e040288979004e02dc04680890b1a163c2da85ed0b5e002c2fd805512fe0d941b483c1079e12044be845d07590016002809f071a0e1c1c08027016e010c4f3895d14d6065c2c6858f00a616d41e785fb13e60d94030857e800b010c0028387071a07bc4cc400582b2027c05b8a4d046616342c885b50ba617ec1b58369000900a61c3838d005223e41c6838700a226040d7809f004e0342014c09f071a0e1c01380b700a2010c014898100f62572014c09f070e023404488d7005216342da800b090e23da068ca6b027a009c05b80430b1a163c2da85af0b4e0344153829480f7016c03d419b870e0e344aa407b832e01ec0148365156501ee0cb805b012e00a42c685b50ba62aec078836700f6074a05cc45509160e041c3838d021a066c4cc89e7070e0e340408051001e26044aa81b7026a04f447c8aa500de07bc4f9822312ba01841f180b9132106de0ac809f004e293a0cdc2cd0142122c1c68387004e043405b805114d616342da898112aa26740ac85e5149e276c1528137064225220afc02b00b602dc0ac83710132166c2cb85b90b0216840e780ee80a7020400d800f06ba01cc02a84b3042616cc2e681b68017059c21b80f08003002c029890b000227ac00540558102006c007807106b604d402a4001821a00020abc16701dd01fe20c835a8003002c000805312a2014c1ce895280ab106406940178916066a000c00b0212014c0408051009e003c0008055026a04dc03f8393073a005c4688933128601c403783cf044a08b44a28935125e01841ed890f017308e42fe407f80a623bc102894680ab0154245800b0212027c0138053009e01fc4928159149d01fe005810900aa0004245809f004e014c027839d002e29ac2c98589030205640ab890e802f014c10288f28003015424d8473093a002c08480c70112006c00b800f00c604f403f82ed02a604cc23483d300020e4c4fa813d013e014c4f283c511a9))) (q (q (ReplayFast.packedGroup 6 0xd0431742179516103c23781190a0a031c215843d042d14160a182a705360a5c37285410432141210bc56d0de620fc29c817d0bd6141410b831e888f018c09482eb00f22a2c28684470bbe10f42fd45df940606cc3324447888e16fa286c2eb00f20e8c031840f08de0464545850d0bbe128c568879a8bbf1e5c32e86c48a1b018c1d1850d146e141c24285fb087a177a2fdc40f08522a84198803f06b9177e50181b30dd912160be8485063d1436207846f02320e8c28687bd0cba1b92286c40f08de04640be85eb054e0c7c063842b087a280c10d86f280f3018c094866d05d6018c207846f05a61434386807915161cba03cc40f08de04642e382a7018e10ac216843d06820d4c503862f0c421c04515828500f21cc2286c1190a3e0e8c54586750cf217ac1538651018e28dc18a842b085a073c11e843d06820f642fd8ab50a1a177c55846798e0e197435846758d661c3c32ec0650796050c329c341018e10b2328c71100ca1ad2056c2a7018e10ac21e890907f61f5203cc56300f100f62078041007a10b2031c063015a2002312c33f077917f620687de896b1024407415f8092057a031c0630bfa0bb4355436186c20a52031c5fd00c6170c25a461f868e1072307c6630c061a72306c04106bd182e1a1844b124517f603185c3015a0bac39e80cf10ae2bbc37d40ad80c6170c17580630c6e17f42e680ac8c0706cc46945fd874616b2056c3bf150602b424d45e5871616ea056c0150159170e19f85878b9a0efa1b8c4490ad9077e137853680c7018c0ef82ed0d01077e1b883b503be018c1b885e505ce0bac2e387a10b0e170c3f54587874617f430183b7000217e40d7853f052a09642a085870a61180e2e186d08bfb1c642e1c17d0b8514fe18f853f044117e626384c306aa2a422f2c0630746200430587f88a7f04f414d43bb82fa0c7a031c371076a018c0efc49b0a7e062c0ef438b94ba14da0efc5370a5e092c066c0010129018e1c5806305da077c1dd80cc8a87297c29b43bb8d1a18cc5108675068217b404d40cd80c60bb40ef86970d5e112c2fe8aeb035e03321c5c2ed0cda077e1c5849b093205e421e83bb06e20e2c1da849b03be126229fc0b10a6d14f62b182b283bf10f43128459021a064c07f818b0e8602545038a2b0e0a1ce4142856303be0aca221c1af09850e2e173838b019e110c3d48aab0f45110e1c582eb0746033c22188470dda23fc3b182850a85110e225817d0777033c09f861f083d0e2e1b88063076a0e8c09a872f0e7a112c29785370a0e092c280851d0a7e2bac114838a80c7110c1dd837105d614f42f282ed0cd2198435481b30c1e0d0429b83d704b2018c11045e585da1a6a29ec3bb096b18dc29e4443877612d422185f909320bb421e85e48bf30bb4349844d0bc9110e25a83bb0746110c24c843d05da182c2df45c38c060c7a221c2ed0bca110c22686828a7b0bb434f44b587760bb433643bb85d6183425a83bb0a7a033c2e1862911fe1afa29ec53d0bf218a60d983268bf318cc37c453d8c6621521ddc0cf07762a3c21e84430932205225ac2eb0c1a033c25a853d0bf22bbc06788ff0d8117e629e80cf11fe1daa29ec3a30c1614f417386330f5914f614283a30a7a150e067829b052e1504282820104320854542831b02320bf4172453d8c661bc225ac60d019e17e414d82970a8614f421084b50ad517e630680cf0bf218a2306c60d0e79192e0bc831e8c87281c3814641889e281a31fc26f14d918de1d1860a8c1b0e8c30646338ac20b0c2ba462f89f62b5230bc1b30529161e283850086e30bb41b8868106e22004316837105d60e8c38f87b70dae1fe403281b3146e0884283848584b214ca1b8c2ed05d60dc433685870cf21984242862d0d3512160d98349090a1aa4307c4bb0a7e128420e86a1087a296a242c4bb0a7e121420e45878c5a161a2fec6a70bfa1a5a2c3c2eb05da0dc430783a30cfa161c34f460f8746183a308c1b30135183e305865c8b0f0d2418a83cb043203421b8c62d05d6185c30883a306e2033c1d1862f0c1e1f1c3e98587050a15842e683b9067a2b72317c6cd0dde0d2421084090db50dc62b380cf026a18bc319806507960d241b8463395de1f1a317c0cf0d9a1bbc1a4842308861b6a308c6110d6d185e30b862d867e174a30ecaeb09c6078c29946178c2e0bac30e461f880e0464237461d8c3a033c30f8065150a0464237833d0ba518761d1861c8c530eec41f461f95de1f3230ec60b0de5185e17586bb0c230e8c38b860f80ca0d0c1e5460d8e6a182e51b86078a0e14ba301c2590a6d161e36687490366161a128c3ef0129082e128820a8bff1adc3898065028117f62268a2a8bf713b456c45f9952e2a3a2f6c1af098d090606782408bcb15b429d856f1406107425a869e8ba70ee42e6c3ef0a5d171e20b812d08dd170e47f87668483090421045bf83221a121b8c855103e0dc434d45bd87f60f1a1f5c17d07f6125219bc33707d60ee22ddc3ef0a3916de16081f68b6715642ad87588627024418945af87de14ca05ec42908560cc405e45ad907e208c4fc88328b470cc42d145a788ae10aa2d1c4570851166600e801f0422024c1df4579811e02442bc4593849e05be0b7831088bb20dc1d1845c8b1f031c52a45818b021cea2c3c2770531160618a87328aff) (ReplayFast.packedGroup 6 0x11b42d783b88cbb049c32e4245848a08321dcc33f07711996332868681bf2b8429840898022037c0444687900e248c41e46858342083a340c331004515de4038577109503c605b80f08ccb19943ea46798cf21bfa278c45109e1122604184888ce719cc37f467d8f2a0bfc3bc467b882e049c2ef859f08e1177e236846f0772049c0d244b58bbe12d43f1443b88fe10ea33cc7790f2a21a43ea88c7107919d62b1808b0aa517c63bc88690faa20f41d485f0844b089408840c38566030c2a9467390d2080c3ca466d870a0e7444d448585020a0c0114287890a15b2045c2870cd9013e028808b009d19c6375844b0da919b614480228cd711fc2388125090e0fd42994669855e0acc0b98310830b048c06a818502a5199e502802301b610aa21dc43b109519961a188068cc3227c01288e48a0b14143a8457f8f6628ac3d8418d831a15fa044c13302a5013e027808906220ab232ec41708dd194e04c856a8aaf155c4134651887a182a31bc03900e518b631688688c5f11243ee43b387a62a0c1d98a148c5b113c22487da8c4311243ce461f8ada156c3bb461d8a4a162a307c549150d182e0c7849c8c0f0cbc1bb460389de21822ffc1f3022515f6205857c8bfb281c3ae44198a1210622fdc6fd03661cfa2f5c4090c3d122604384888bbf102c2fe45d3835e234a2e6c4a50a0512b62a6841105bd019e256806686970d2c21645bd8bee173a14dc1b305360a5406385410b7a10b22e1c1b90386008a2dfc25704a6138a0c8c1910ead16f61a084ba8b5b128c281445d88ba11c22d5c55f159a2bac2ba8041094e0d6c19781e509c9168e2a585748a570974295459f87da0ee22c0c3430a7515de41e860b0fa91566009802106b5150e27e88048a7715b429d841c8a7f071c263450d88a21fa2282c44b0ec11406280872d08961c72280c451089e1c62278c44f0e9912be278844b08a212ba278c501089e13c2280c7d708921fba278c441103112be22287de890b156c2ab877088bb0fb4243428b85160a3401140d381a628ec0c04447875216f2221c56303ba129c27043bd9096206c1b8c55906e10b7e27284e1054f0fcc1ba421b8ab615da094c3511599046612e853e800b13c400240ad894e1312035c21b0535018e19883bc807b13f427d8852806f018c545806b08ba018c5458063006e00f4042c457155100f6031803705d6103c042846f023204a403583a30c5a00f438486690e5605f42ff403d881e11bc08c80ad007a1a6c33081b3013618cc3384085806e018c1da845714b60f2a01ec085081e1eac01e86c703660a642a084bb08ae2a4a042c2a7007b031c22b8aa0806f0b9c035873d00d6018c09480370b8e00f404240ad8f821a4c32e86e8807b0bac01e800106620d5c01184ab081e0a2c2a98555068202b43e986a9108a0b7c37c40ad957e02b216fc3fb079902b63d280ad0d2500f619f83b9011a0b7c01e84c688630d44260403780d6018c09483b5006e0216423886910ae13ec228856e806f103c1a882eb159a10b41eb803700de0214057851d0a650b7e0a0802280d70b7c031806b0b9a0efc19e85a285bf018c207806b05be168c2e942df80c6103c237806b05be0e8c1f7855f0aa6127c303850087df0ed41e5c5430a5d053e01b80af00dd050625584c08197156440840bd81c210c204cc5570ab2209a035c63700d6018c54583a30b8616b203cc449102501ae1738063081e11bc08c85c7025201ac04c80cb151602f4357884b00f21eca05ec7d510961bfc3d980bd0d5d032e031809900d60bac09487b30d5e0d44207842d0196031c2378119054e212a09fc4ab0376130a04cc06b00c602640a08351159a103c09f84288283018c2078351085a031c214843d028221dc2b6414180c60d44566840f085a031c214843d025211bc08c82eb019605041538a2b0ccd050651587288197126c0a783d6813301ac04c8063081e04a42e3833702820cfc1dc83ef0c3a032c2b685570d4d050603181290cd90266031840f0b8e11bc545833700d6046404c80ad05d60cfc1dc83ef0c3a04fc55080c702861e6c03286ca827f1ec42ab8a88815b0cdc207833f07720fbc30e8485015a032e21e842915420d5c06381a5053612ac22140ad8ada155c421409980c6103c2e3846f151601ac08c870d0746026433a85eb0e2e019435d40998e5e01e615380c7085a073c1ab8331034a12ac0de84c280d7018c09482eb081e11bc03c813f07460504056806b0cc606cc3078a3709de141c352809b0ce6077450b84e280d71ecc1d1840f08de2a2c1e0811905a601ac37581b3081e0262035ca37062a08f42f582a7018e032c215842d087a0d044848ab5013a06cc558859f00d502b60a0806302520bac207846f00f204fc056867b0cc6085e0d98345156902b60a082eb00f20e8c0568799042e1b22056c063151605041758079074602b437587c3042f01941a283ca815b103c23781190159050603c885c827f04641d186b9151619ac399870b0e5a16040be813f0282031c10c842d06822ad205ec0650bd5026655a8653053501e6175806300f2111c10b80630252103c23783a3000214142ef8315013210f4100842906820d4c55a80bd035e16ac14581d9095e06b2282c5bf087a114424c868e842f085c3d786cb09f6180a10bc40f0746085c4f4843d0852)) (q (ReplayFast.packedGroup 6 0x38c1514251946a0f5a028c05104aa094211cc23908bd0cae0bb848685a7153c2a382ae805b04f4016407d816e0aa403e412185a6048200dc4d7003508461f082430b4907a60d58210822307a408841d187b60cac1d7400980120742164c3ed0591117e02f860088771ec43c782ff0ee1109e3b587af05fe1e32014c02903fd10963cf8677019e1c2a076c03f01d91066198835e877f0d141e643b98ea61e0c17f87a082ff1e1c3ac82ff0f4504762e182a2817702ec2cd85970b3a16e42e08589148605fc08e43b1940e0e641e64117822e28cc08943ad83ba07f21d2c2bb15350d5625285090406140a19fc3e312c104262a58108867b158c19ac1dd09ca153c157429783ba09ac2db427b803e10540edc47103b611b20e4c357039106f625581bd1531032613d80c9052d0ca62a08294863307840fa4309835e176a05ec0bd0a5d0ade2b182b685930cf423383be856306cc567428f86a210a205ec3f5017908d62798418805b0c6411a802c81a702dc0ac80d2850f266c267896484df0af4133c1dd03ed08b6097818d802206320edc171025d069622a849c831f017c02e88cc831b007c1ae41898662167a0c2c3e90a1d05e628884e082db0b240e28a7d098505ae16381c5027e120c26182a3066a00fc06b802282c7062418483288297134426689ae828f0c0418d41238236292a03ec1970b0a01f208fc061074903c60ac80f080d701ac18f40f583822baa06ac03f06b502fe22a842a817b092c0b540b5894e245a027c08f01221462007c2f705f2003c05a8001009d02d61c5852f159a16ec1e8404f801e013c059813f069a008c29b826f071614bc0c780d50936284c1fa812301e6052c28e8aeb094e078c16f404f801e013c04ac3510179013e000800f016604fc04a84c10a9a153c2548163012a1304254854f0a9a04fc00780b300460354257804f018a03d426084a9159a02d2027c0d507ae131c05f814708b6013a04ac00f016604fc1a680950a9a153c08f81638046035432e8127018a11c407983b5090d047e257811e829303d4159411f801e025425f834d0bf20354253854f0a9a047c06280f50169047e0078095097e0d342fc84a70a8e153c1768a2f017e02d416082b30562076c0b740b588b60ddc21d4095801e02cc09f834d0046130c176820f016a105c0938471154a0ed41c58094816b02d41e081350b0e116c257847f029205b44c289bf136a24fc1f2816308be047c2e285d9075a0ec419684ff13560a9c4e1416d83de14da0a4c0d5017e0524027414b8a92152c06240b386aa14fa04ac681030a02540c6826f0165003e17c800e8283129c092c56303ba0b7a060c4a9069e130205cc8310882201a046c4c7098612a41ad40898002199a007c00f0a6d014e1ab853e801f003c0448acd15d6129c1a781e300a6183c16f405381122b340078427084a2bac0f781e303e206ec137865f06ae0d3c25382df0a96158c0008053029203fc062802281130bb413682670112023426384c103c607bc349408d81120bb41228267001e02e41ab834f04ce09b4046809101160c44060834f06ae069416080f501c30ab40f184c30a9e151c15840c1895606ec0eb81ac8113003c05e800f069e022400081bb038e030421e86668183003c1a78377011207bc0f880c1084a05e2060c267001e09b404481c7037607bc1a784bf0aca1a3c0f182ed061a154c2ef828f0182189414385f08113003c261854d01c210ac21e826d04ce130c25581e10a9a09bc263865f001e0d5c1a782ed061a0914070842b0d1e177c312808902a605b414386788113043408581fa801f003c29b404f8bfe0452007c00f098e07bc0f1826704da13042a3854f05da19a4007853f04de01cc26381ef03e2099c26084a9035e0504566804f011203540d280b98a3a14ba027c501009d02260c7805382a605b4088404f8002022433d8022801f003c29b401b89b6154a007c0530ca20bb4029826d04de197c00781f904ce2874160804f024a0d6c254833f098607c400d814b0171006e0c7801a824b063c01a803f003704440a980f7024a04ca007c26f04ce09b40298a1d05da2a7400781c7097e06ec0f181ef06b62b1c147801b065e154c3288555061a15942718511031e025424d817508fa15b42f8400f84de197c133805315d6130c2a7854714fe003c01a803f031e054c0b68113024a10f405cc665017215b2092c125012a11ec24d40898cca280c11640538a6e0224176826f0cbe091402941f995d6129c0ee8661038e29ba029c053026a130c2a7854714fe00d42bf4089943a2a74176808903f212fc0dd8ac7051e154c2aa84af0cd60ee42bb41f995d6130c2a78547095629fc01a81f903c209542994089811206bc0e381f103de14041ad832f08b605e64e089ab071a227a044c2ed04de197c136826704b22a7457584c30a9e151c53f84af0a5e2b6c28e868f012211b404481790a09014e0e381f100a519862b184e480a70d6c197845b00a515fe22d82c1095e2394330898504322562280c501013613c22bbc56d0aed141618f857e88770a1c21d40b380b202ca278c4f10a091a4e2a785470cd11a3e29783f50a3919f633e87b28aaf12ac26140b98172155a199c2d51051052e01f814b06b60ccc2384621889e1882343c4f50e7116be1b58830842b085418d43b9953a) (ReplayFast.packedGroup 6 0x2072044c1290459007627a84fd025200cc00e876f0ab615b42248824803b022c06c84170116036409480790182014c04a801d087a04fc044401d80a6030427a8033027e0ad406d801d00020d04503875f0eda1d1c223875a81b30984045816301b2014c12740d982c613d4094818701b20e541cc84510d221b9c1e687be81b3022c0b18129140e03620c3c26d0115036606084f5006619bc3af876d0d7a014c09f82b501b209b43a383fb00ca0f341e4834107522a7c3ad4163825213ec0c3408b83d204a427e84f502c610f4227808b0ff507a609484f50576058e27a81290066058c32184f5025200cc503874f140614ec0c8c1af0682131a0b1c4f509f600cc5038764825313ec27e819102520eb422480f5104104a61ab819109fa13ec0b183ad089220840f4819102c613ec27e83ad089220840948399072a1eec36e83cd0d1107a626d80c1082607a21abc19109fa0d5c1d6c4fd032200cc30f43578892114440b419184c20642183c66d113a0e344d4419182c606441838acd06ae093e060813f022d06461838163094e10c41d684510892159c5668341001e00cc12787550d060ec43dc407980f20642183c191087a022c03c4191940e13ec019819082c7058c243854282c7058c21e8567011612ba0b1c16315d607140b18aeb090e06bc1834487889e058c56683410a75058e0b183ad806618fa19ac3430f910b7604382728497129c572832f05bd02663078536806713f427a809910c60264019856303ba110c5728aaf009e0fcc066824b0ac6077457284a7058205240fb81f982820cbc26041e995d6050609f81c70569045e2ef82dd017d035623e849a813300cc06a80c100a604fc2ef814101320b74544842a81ab09840198567001e07e41168117035e03540f483350d0e0c9c27a87fc866b13d4227867e83d300cc0fc81e8822f14dc0198567001e07e411680d5145e09642b3800f07960244263808d006a150450e81e9087a1884325811683f3158c56684a703ba07e41a682de860f280c38f40d5827e0ae413f81c50906130c15184a901ba035215dc44f0a19072e0e582ba855b0d5c3004289856a1804142c34d098109be263834d0bf109b606083510bc6130425582dc806713ec0198186845b14bc2f2858483d302642b6418789ea21420bcca9f045a01ea075c11b1411037607580dc82df0cbc15341258822177c16e8353085d0396243817108e1022e24c80bd093900ce0b785d500660a1409285d50066022c21e80e502c7113c14440e5858207742b1814901c904962ea8033011607742b182c103d20bf4092866708aa040402c82b30afe144428985ff05122a3c06781870a7d00ce15e826d075a09bc01981dd0ac605240f4816300b2019c1838179019905be0b784fb0e690a2627d87f88117022c142c4fb0f5d022e2ea808b00f3114427d8078811707a417e82c10ace158c0ee81250cce116c083810100ae0acc0848505011507a616081dd0ac6294c19a82ad0afe0fcc07b8513019a183c02c83ac82df0b040ee856302920a22092c2c103ba25bc2b18149054a0bf4333805900ae019c092866109c20dcc19d851314f60a140f4816f1242261434c893e8ccf28a41d643e182ee0332144c27f0cca019c33340e587c202fc21480e500ce0494197866081bb037415a414985120522333c66106760492332c1c3057519461ff83cc8c7f16cc2b646258356083a08ec4550239182e07383a487c315341f0441788aa182a000c001082d105600084148047000401142dd80020b7205ec0010179183e000863e823b000408e44678002119a0c3c001030d019e00080668c07000433a460180022a320b5c00102d5121600084848117000404545c38002170a145c001051517e600085f88bff00045084269800209a22f8c0011425177e0008a048bbb033c51344a583660ca211ac4a50469085617f821513f9176628485288bab13f427d885a8b8b12cc4f1424f88921b620f4c24f03d116ee4d785b793760e1c450403187a200c22cfc4f90f2500f601e885509f2219a2cecaeb06bd165e05480a71299105e502842c882b154c011c417082a008a2c7c80304c61cfa2c3c0870106121a0a5c9c7029625ca04fc027013e29aa2c2c53707a602bc2bb457f8a96153c270457787a629841e8455988aa163c215455585f21aba272c4fb09c9032e065856a8a832874076453f89f61a7a29cc2ff148908ee11f823b12bd14ce225884483d3152c2a881e88a1f153c2a585510356295c53184e085bb0364072802284f70edc13d401d803a143a0e8c3c303a10afe19182dc82c70afc0b1418f80b6063a061c2890185065622a81948a1f004433d4505865e0ce42164029805207f2004c5b90baa00244ce450380760cc41e7835c8a0311a450a44ff82d223f222fc5470a9e117a16ec2dd0bb913962b4853915a107962af8aeb03ca2b9226dc455150d135e2538a98897311640cf41f983f22b3212ac25503f912ce432886b0a1221a2110c065044102f605e8536840f017c103425384a60782194c329097111b61a38422826305640c0412f825e04c40b8846c88cf007401085590bf20d7a19fc061067d047616380e70856154420884130239117e19d8376815702ac22f84fb09ea213222fc0ab10b212cc055860287c3104409243af86a610b215dc27f0576)))) (q (q (ReplayFast.packedGroup 6 0x4ec1d180d910d2217410d84d906290256177828105d2036433e82f515d6091c04a8341055e0a8c13a886910ba2b5416a8410855f0d641a082f705d20ea413d886910ba2b5427c82d6812b2bac140824705de0ba406c867d05ea0abc151827510d22174254809515ad0abe1578aeb0502091c17782e901b219f417a830d05ee0c642f483d50686272c47384e5078a273218cc28105ea0ba417b8aeb07a20d0c0ff88a3139a053c122839d04320cfa157c31905de0ba417b82f505022bac12385e9066a0a8c13a80d90cfa0c341eb8343066e27244e6827d095212dc1c182ae866b0c64044803c86330a0417782e901b219f41868a170701091e01e80e70546154405f4225825210b20b1c225093504ee08e803c812b13ec27c886a807b0bbc17482f5027606bc15081b9038a070c01e8281048e058c19a8319012a106c21e857a866b0c3400c836686330d1c04a42478bbe169a01ec2f50276071417482ef01b206bc123886b10ba13e401e88d30995091e17a813b038a0ba40dc82ef03860a840d780010682086e06c885d007b12f401e81db956a09f20b1c42707720d1c243413b8276058c151854f048e058c15182750276037410d80190a960ba417780d9061a076c2ba846683b719f424283f703b5086e17482ef01b20bd41408aeb10d6217433e84f909522b5c29982ae839f19f4213841713d1058e17782e9061a058c07380d90032073c0b684af08b612cc33e89e0839f058c17480e7018e04ec17782f505ee073c1a083a904f60254210840b081215f440584731011073e09d82f505ee073c2f483d6839f0bbc174816301ce0bd421d830d039d076e21382af0771058e17782e90502039c18684af08b62bac06384e8827704ec0b182ef05d204ec140816d01ce10ec1ac82f5061a073c083857a839f0e041bc83770126021c010831882c7168c151413b85de0ba418682f505ee086c15185510a960a0c06c86250cfa13b45758335085a2b0c031812f83b604bc09d406380c606240b181ce866b0cd4435421b85de0ba418680d90cfa13b4575821a89db036400c84b313ba104e4fb886a8437031c17782e9061a039c257845b08260d6410d8343139d1396272877c8433261c4ad821911cd13ae51b886889d3104c4d0431381260c4a272c7990e961b3c57687d289b712bc22d89cf131a13661a382ba89a72b2456a885e86cf216c1b389a485771ffc15d878089970d1c3ff44c5898a12dc4e4839113a913164eb84c513b5106e211841b083911b63c487a905fe1d8a04ac0950ea510ce4028433100110ee21383b9087612141a38ac88113041c044446781561712218c45b095e11fc21889de8827109c1dc841708d90d0e26c83430fed019627d84ef09b2239c3e886f700ca1a9213ec0d90cfa09f216ac2d50825105e33e844f07710d9e233885686af2adc297423583fe08d40fd427d8f161da442a827d09a50c861ab885d0642201a183c9cf060e263219ac35913ee27344c5830786ce13641a1830684370d6410d89cf13b2132c19a8401082d0d0e1a183470f9513661a283470f69086e278821b0fd90cce3c283330dbd134e3c582d50de112a625486d4899713ec27282af0f6d04ee218847f1282241c475813b0d5d01e621380790cf913161be89d0896f0e141bf89cc89531ffc16a8780893b006406c867d09662692243c427090a12f216ec09305b9121621d84ef084d020e047808304e50c661398318856b09ec15a446f90d621a442e844711a50b5e3ba86ad10720b5c3c940d190d21f5440380d110b9119e284885088bb1174237444789d613dc4324431909620f423a8830866b0cd43fa44178fce0d0c3de44138de213e437e44118b3e1e2a1abc3570ee50f2648f899f055225b21c0c41107920e041c989d488232734451838713910cfe19f86f887d30a9c29743c9914a0df445343ad875a222a1d8c1eb02110ebe1d784cd099e26c21d7c969099625d21d6c969070e25b21d2c3a5156d0ea601f835e874b0a9c26c833a86cf1ffc1a187d286af1aa43c882d710690d362b18a5286971424269433f8daa2b5c37843078efe080c36942cb8156271a15dc2030da90ace18385ba855f0d1c142c367096d0a062af8042849f2b4c2b4424785060a04262834d059504960de8125051d03a607480db0c0108d612381e083eb0d4426341e986ee0ce4214418789520a120bcc411069501f6024807c82c3012c19f40bb82c202ea009c01308cd05ae0b5867082e7157411a416b889e11443684163812205e207dc2ef01f60362094c551082610442e182a281f709fc2b182b903ba0abc159817302520ba41d2824901f607d2094c6650572158c0ee814904fe0abc03382b302e6170c19d82e9146213a2081c449089e1f8206ec55106960a0406e83af0909036600e85b30ad5025640087830f422bb436b40898206127203cc4ed0875014e1f484fe803b007417a801d05ee13f402984f502521bd42b380ab003a1a8c044884100f204743fd407989fa014c27a8129003a159c05580790f9e113c2c0408989fa13d403c87cf07f60f341a0848280f313f401984f50ede071426383510c821fea029c01d05ea0bdc0298089023a0072029c089003a01e40608053090a05aa044c01d0112022e0e284c30a9e05aa044c08909ea13ec09487f30f8a113c1a1841d0812) (q (ReplayFast.packedGroup 6 0x5220bcc39b12dd05ce083816a82db0e3c4b7416b911625b41ce897282c714bc1fa8989079505260a4896e82af25bc4b68149873225ca09dc393111504be1c88972825303fc48940c392da149c4b9408792da021c03a8973072229c44b3407592da25a41c2897280cf0404489403f857a030a002c1c1098e03d4187854703ea0984000819d000a10f401f843d068221942aa806702520d0408981730ffd019e4018a1f1059001617581c103ea131c07a800100ce001400e88650aaa13cc0978441100500160e081f501ea131c187849f00ce000409d8075089e112400287d8827718b417588650aaa04bc2ae836b08820d2c40140678c0e00040338341003a21942aa84f30b1d019e175800113de019c06c855510ca0dac097c7850fbe1454391412b880e11c425a41298fbe098c391411d940215aa062c2d10189045e05b8156822710f450f40fb85160b9207bc2ed041902e608180b881e715340e485de81d3115408b85df069e10a2008c06f002200e413740e390d219cc2e6886481bf04fc05982888187129c22181dd0cc20fcc06182650a31030e0ee84a70ac6030c33081f904cd037622f860709810196156806481af1a7c39a80cf0ff103462d78864818b115c50740b5811e024428e40a991a61cf2050c0a901422272004c2a90011018e1688062815700040d140538486014a03ec02f00f9002611f8008812f08dc30e408d95d6022e00e865281131504089406785822702032c54d01d210b2021c451008501662b181dd049602b2021c449103500fe00e856e807b180420a400185d2000417782c7007a09fc2b181dd0a7a0d34332814901ee0c44033825709c10006000803d0ac2010a000c2e905ea00040448059007e022c01e805905ea0bbc13f82b900ca083c2598019015619cc4c9403f835e0714237401b845214da000c2c7003618cc02c8097000206bc0e280d0800301640468097000200fc241409781ce0002046c85d0faa08244324001858e006c31982c700362a6c0e28059000206bc1a1808c80030b1c00d8a9b00b207140e181b9035e00041a0808d90ba12ec55a84a110bd00fe01f808c81130bdc1164083815e037a03cc4491021016607d805880eb113c317406583ae07dc041824504920b4c0d64059807a00cc329403d858e006a014c09303c1009621585490959006e04582ef05d200f40148aad05ee0bd400d80650bd2015c02c807506b2073c186802506ae131203ac3d7083215da032c03d00522ab401282ef05d20bdc17a801b039e0c341ab8381045a0d62012c2ef05d20bdc17a803d003600a455681cf061a036401285e900ea076c34283d70686019203ac2e905ee0bbc01e801b00522ab417a81cf004a0224151850f00ea14dc2c28a17076101d606c830d06860d64032c673130d009617782e9061a00f400d8029155a0bdc17a81cf01b21324012829d03b61a141c08a1707d201941e8833906e607f41a1807509aa183c47388a3130e272c4bb89d302aa025c1f38238804b0bbc174830d007a006c0148aad05ee0bd40e780790546077c0fd82830a1e0094297858502c6062c028402583fe096406c830d06860d6403a88e71146086448280250d9204f418f407985ea0bdc14f82a101c607ec032838106b204ec2ce406589be0cec1f44029807a01942ba854b00f20a8c12782e9007a01942ba854b00f20a8c0e182ef05ee0a040b6801b08760c340148229016a03141af833107a503161c0837b07a902d61ac8381074a14ba03cc2ef05d20194140816d003610ec01e857b061a0a8408382350042004c1f4821b1345019617782e905ea006c17b80d900f2091c18681cf10ba019405a81af03861a14190827b06be136a05ac2f505d20a8c13a84a907f20cca03cc08b018a0bd417b80790bd20bbc174803d00360a8403b80e300ca0c3405a80d910ba035c2ce827b0861035e1ea83a309d6136c28382450a6901e6150807901ae04fc11a40d780f2031600d80d910ba201c4328347159501e617782e905ee006c150807701c6035c032830d03f603640ec82b5086101de06c867c80cb0ba417a803d00ca091c177801b039e0d64186853701b209f412284da80cb0bdc00d82ef007a0ba417a82a101c601dc0468065020e0d64186853701b2091433e8343060e08640b54065818a0bdc17a80e300ee031c00d82ef05d20c341ac807901b209f41a1806509a5031615080c700360bbc174830d05ea02d40fd80d906b2074c33e8343114627444c3839f08460aea00dc01b00c7115c2bd401b80c6039c01e801b01ba093c151401b81ce091c03181790036159409480dd0546154c0dc84b08037039c0318179007a0bdc09480dd0546170c2978511003607f4307822901e6094409580c480c7039c12382f505ee0ba41778225025204742158457031a2b0c18680d900c619f4097422581ce0892127c1f10a6d091e0e284c30a9e0a8a014c53104aa00a203ac1df00e9086e10d88a3071a272210dc39706fe22920edc1c503860d641af813b8662161203cc3b90cfa01e4226846c80f30ee403c824f0cf902562ef80be807b00f4556809505de0ba4186849c812b0bbc06c828105ea0ba404a81af038a04ec1a081db10d104ee17782e905ea0a0404a81af038a04ec10d824707a1086e06c83430435091e04a82ef05d20bd414081af038a) (ReplayFast.packedGroup 6 0x741b88037011a06bc08e872501ce072c0df8094806f040c21e801d1056208c56a88d3068206bc217860b018e1204392403583260692018c0010e81009e528813714a9006e2af857101ba0aca00ac1b3023100460358144800b0014018849b08f6035404c4005800a00c424d400580360044002800f0af615cc52d81ef002900160088005016a14ba002c00504c204fc1058a2f003600040188aeb159a071c008817102ee05d40138035018203ec17d40358a820452013c1c7000207cc07480888037006c29783f5000a114c2d583ca803704fc29b826b041614bc1fa8a2f0002299400783cb02e205dc5758acd03c629dc17d810905c9005605a8530802312242f840058062126c002852f02c60e2c1fa80270a390016007801515d6006c04180050021006e00a803109362bac1e983ed07950056018849b00360f4c1eb83b306620b2428083ed097e010406a80150a6e17c41e5822704d229cc30182fb01b219f415081390d5d00c629b803103de07c4058852f0716062c06683f3056500c601884590ae500c629780bd0316064c24c810b021a03fc22a8499087a02342ab8aeb0a6e07ec263823501c201441a082bf025610744034023875e052a00ac2ed006a00dc164803105d60ba401180150a020ed401d8067015600e402083d680770684105403785d6161201ac2eb05d200dc2c240238046171c06f402385d600c40dd820b038e008c0c38031038e0a2c06f812d006900c61758031098602cc2a6854f0a8e12ac105803d025a171c01ac47105ca0ed402a4031806200ec17483b5006e11a401a8067806e152c172805582ee026201ac03b05d200dc23482ed076e0ed417583ef017a02640bb817505ca03ec2a7828d0a6e019c1a980ed006a0152033c17507ae17a40a7854f00ab044416f403b85c200c41da803b00aa11f404c405585d600c401d82c9041606a402a83b5040214bc1e5850708ba0cac0ba82b7035603642af88690b5a217201dc2e9006d00c61e982eb05da15dc057853680571ecc425817d0d5d009e25384c114e2079200ac021002a073200bc3290151003614389a2801725b409d8017111625b40bc8075065e0dd415386070016252c03480ff00ea0fc44b88017111625b4051897507b213240b98901004e00344b580611226059c018802b12c608dc2ca4031802e222c0518975001a25ac030895f158208f42d485d1030900ae03a83f112e2244c0b380171116028c4ba809101260114005894b001a25ac0308173120200ac2c685910b6a1704108811712ca0a9419282e306160484498402b802e222c0518173125a240200bc96d029204c4005c1731202021c015815d12da0274053848d11b201c44b3800b078229a409a81810b9616e400b89690062019a00bc09d11b201c44b3808700160f0401d8073065e0d7407a8606801725b40058047008a244c03f888a801700ac4b6848d014e00344b583e502ba01840b98901001616942eb858b0b7204d409b8931013a23640388967010e00ec037896d002e244c04589750a4a08ac4b14017810e027446c807112ce00ec03782eb1501002e04e88d900e2259c015896d091a029c006896b07ca05740058913006205bc4ba8237047a258c4af80bb002e147c09a84050b7a0602018c96d12d20eb41c180308017027446c807112ce00ac4b6848d014e057404b89630016147c05d8975011616e42e58181030604d400b823b0635022e0b98901016e01c44b3808b005502ee117809d11b2021c121823d12ca257c111832304e5002e0b98901016e01c44b3802b12da1234053800d12d60f940ae84050be617d42dc858901de002c0c182a512d20c5c1828a710626259204bc173120202dc0388967005625b424680a7001a25ac1f2815d00c2025c4ba80c3080a17cc2dc808b801605bc4b44071825e25b2018c10112dd00ae4b8807500620fc41ba8339001a039423f400d92da00344b3837d005501a60b98901016e04a2006c06902e6240403888d9142e003409e894b02160eb2038c03b010e0f3c038865f00d20cc41ad850308aa115c07a800f0116104c4b6406992da01a44b7409d82e6240409e800d82d605cc480800d016e244c4b6807f92e604041cc896e80d30e0c015ca1712d100360ab896d013a05cc480802b001a222c034896b0c0a179a034c00d142e0eb2006c43d02aa0d044b6809d02e6240401a810b12960404489816d12d20f74078896b066201a40ac802b001a034c1e0807e80d325b404e848b091a25c41f6804d12620fec0238173120200ac043806909ce02ec11783e112c903c604e802b078a01a42d8859b0b7203c421a841c82db0554085894b0202244c0ac896d02e6240453b8971142e12344b583c5001905564b6813b825e259a098c10b1295019e48980b7001500c64b68031065e0a9c297897512e62ab400e852110d500c64b6896702da019c09d815512ce122c4b681731202285c4b5806107b60f0c085894b0202029c006891311b2011c01881350262175c2e485cf0bde17dc0e884050a16147c027897480cf05b44b3896d00ce0e4c085888a80cf05b44b3896d129604ec50b806712ce25b44b583c307b60184053848b02e62404043804702b2003446c8031026a04c42eb85c90b9e08bc2f785f7019a074420283f30a1625d20b6c96702da25b20b9c96d02e6))) (q (q (ReplayFast.packedGroup 6 0x72018c127003900660188019003a028c08140318032007427c837f00ba000401880f106c1017600e852f0b0a141c1d18a370111006600c801d09f20984058404f86020c0c00e80b1004b0ca40d881b5016a032402e401986c6005c17580ef01ea006417e807705820cf200cc36301de03d40088019134601e4027810f020a009203cc1ed009f22a41c389da8033005c175801d061a16fc0ee831109c6013c04485d3052d005e00881950152005c0238a2f077a02c4200807e802f0b9c00b8a2f0032000400882f1015a0224041809700f20d041a88111003901e60088079018e0a640d784d7026502b617982e700020bc40088017145e006407680af0162020c04b80c3068201e406682930159030e06180870ca20252061c0cb0185033600e8a2f015e021c08c83bf0129005e173801680ff1114247403f88c2022200bc019145e00fc178801d010e28bc00080830366005c2ed80e8803328bc166801901ce01fc16580bd84da004203fc0bd01ce0064166807e817b065400840a3894a021a047c08f144900460818011012a0a44051401185e6004205dc0e701c502e62258347025902d612f817b063d004600880b5012900560418015010d02d600080a3814602a404180b90bb901be17c801d0262176c037401185f20224000806f0022021c1018083016a02cc094821c816b02241aa80f480df0bb4055406d89e626ba008c0b100da004405180a9143e10fc1de406d814600040418005003a004403682410bb602540d982f9010d01b600880ab04820bb404a40118002004405e806f016a0bac06c806d01ca2952036c001002201bc05a82eb017a1e840368135019901be0088001017a0d0403782ed01b202ec2ed406f800200443d080e50f462aac08b80d48023028c081801105da01bc03680af026b0d041a4801d098e0c24055406f800201bc0084133803a04c60d9808680df021c176834100de02ee0d781b3098e0072037c06f0529004613080a302620d0404380010176020c00880948263045c05140bb80021cbc06180bb0c520c9c2f6801c822f001408b4011819e0042097c36b09e60e82096c4f9050904ae2db838d070a2272094c1af03662bac00e4127956a0222086c3a70039032e08680ca824306cc081411d84ba13e4296411981620ffc1de4117868e007208acabd022a0bcc0008083019e025208ac1950145034e3a083fd01a5044625184bb15aa13e4078410d879a02ea084c07b0855011e1de8475015100ce2388032801f006c0074029808e00a2081c0010105025e13c8277012d03de07b808881f7049c01940f7881a1184057401182fa004200ec01d10b901be00e806e8057007401540f5803a2192068c01d01a1038e00e80e281e300742fd40ef803a16ba076c01d082503a600e859e81cf007425940e5803a1092070c01d0cb1037e00e881881b300743bd40d5803a1e9a069c01d0e29033600e8798819700743e140c3803a1a52060c01d0cc502f600e870a8177007437540b5803a1b22059c01d0f6502c600e886a815f00743ea40ab803a1e52054c01d1061029e00e877881470074403409d803a1df204cc01d0d85025e00e8744812b00743574093803a1b7a046c01d0d71022e00e868a811300744344087803a1bfa041c01d0e8501fe00e8413137901f632e803280f7103c0194079953e00ca03ac07b006501ce12d814680e308542ed406f8e8609e43ca406b880201a6222849480cf05f421c83990925006e29b819d0a8e130c0f7857503e2006c2b981ef0af5018e0fa845a805300a42c140538052014a030c02900f9017e014859480bb00a4520405b80522b8a02ac0290409014601485a0809b00a42d240418052075201ec0290bc100ee189832a806700f4019883d00760104419404385a2262201dc033007620f2020c81105a2018c2ba87e50a8e10242a24033807a032c01985fc807b10f403c819f107900ee01d80630fc900ee01d804100021c9c0d9803c8083010c020883c80870004319872701361d72020c03b01b200cc0008727056200f613086e2807720ec27c8ad7106d00e601c89970a4e26f201cc5210a46265201bc9c5099e26b2014c029003b007401b856e805300a401d863a8053010c01e8029009a28e430c4029809a0004020803900521cba01cc03905a20134021805500a2018c0cf85750c221fc421e854704c6145c32440559472010a028c6330c55013625c8038807b00f417586348087010430a403d836e00043134039807a00ec31c80410c26017402d81431472031c3268ac50c7a2a1401c40418cb600ec25c82ed00860b0c020805d00c2016c470814d1279010e31a863b00ba14e431840418082013431986350c760c3431882ff00ba0b4449d40418082017402f82d90c6901060208055029a0144034404180aa0be402d81d3141a164c07b8041011e049c23586250ac2157c07c837b0caa0534021806700d2236c26888e880d318ec31a82ff0c61019e47688f5119610dc0bf405585f2015450682f900ce14bc32b40678c36087c31d405580ba017c49c864f00ba017c0c78937091a0544494405180b6017c16288de8087237447d84d111e101062bc8599026500f6323805d00c21194206864480770b9c0008635036e189a01cc0010c4500a651c860880430ddc1bc8021005100de06c81030086) (ReplayFast.packedGroup 6 0x2c119802700b6010400183c900be040444e4029802a004c0f3889d008a00a426481dd03c6265405089bb00220e5c26e89a7137a00e45388a77062626e4029899e8053001431981e700420042009c005004e2624319802b0202041c085891f1206253c0ac80b70052004c0f589948053001400a80270056040448f8107120602dc4ab802f0216253c0ac8633131211640058197005a26cc01889a9065a0184014899f006710dc01d89b88063001400a800b004e00ac08089bb0c66262455b8379137a0c4c26683c90ee100ae01581fa805b00140138a171352115c4dd812b005a133c1bf8101020e042c02b88e3104e269c48f8903129e2a8c1b483650782057a016c005004e115c5528a17134e0dfc4d44013800a02944ab802f1376009c22b89fb0042260c4d4819904620dfc0b089a71366004c552825311c600b44cf402b800a2274319801100860082013c005141e009c4db8607134e0e544dd4027936e26a41c489ba804b0014012801b107e000439786330ec6184413086ec804b00044248027002f005c424802500560d0417c86ed159a210c279801510921ea42958509108d00ae3f88a21103500963f88849107e0d1c27c8ad5108d005e3978697004a005c067824d0882206a013c00508ae206c06282d11086009c1b5806c804f181c0f44025800a031401280051092206c06282d110860dac279802701ba26ba013c84909e620fc564838f0bb2211a012c0051092210c279845705a2270200bc00505a200543f080170fe200643a980010e3e09dc3d0817d004a1fe401386170dad009e002806b100a02044c48ab70ffa0dac27789ae804b001400a84450f4205f400d82ab100900663198004802f12e40024015800a0b3c00b8019068e0d04013801505e6000401880d71556208a00cc027145e0054012801908021ff427984330a510066517802a802f006400a8017145e2012015c0151009006600a80170fc200140138401002e00540128aa9087a04bc3fe401780320bcc3468017000900660028019155210f41314027800a009c00a87f100662aa421e8423083e0d041a38409102600140158574806704541798019002a1fc40678696804b066c00240198002005438f802506820064000873500630014495802b8a8e1302013cabd000900960028aa9087a000450f8724803b00144c48357135d006651780050002005455e872f003202e438f40198002005438d8347000a0054000871b0e42005e0898aa8802b021400240118256242a007c0050abe092c5664005801e0ef40008015002e001400882eb012a02ac0418455024a02bc0088031080e01ec0758088802f0be4002400f800a0be42458015000a004400780af037a03cc14781c100c5003e00b848b07f602a40158068800b000400b80b3003a005400c8005001e02bc043809501620ff412e80348033007400780af01520ef404a844507d5003e00780190022005401280fb00ca130a012c00f003a004403d8075006606240d340198022003c03d801500320d3c0d340198022003c03d801d004a042400c80fb00fa00cc1f6849702a618dc05f8586804b004406d801982820052007c015003a009c00c8005008e009400a800f000a037c033808a8033007404380b104ba006400a80af07fa0bb404a8035844206441e64025881a005400280470049009e00e80870152005407b8047015e001405883fd13fd009601f80ae803b02f400a4019810e00540558019000a02a4023800f081a118c04a40198156005404180710bb6029c0d780590175005600c801d002e005405480af077a11141a283fb0002020c24a80250055005600a8261010e02240818019003a085c057402586c20be402e4015804a0bac1768015009500960008025006a009c02e85da806b012c00c801d011a034c08e8740804f006400e8099013a03a41a28888804b020c17c80190096007400880950192038405780ab01620d142ed802700620ff403980b5036206d4181807b023e0f1a00cc0170166013c0128035011600640604035809e00040418035007a011c00e806f010e00660008083006a00f40238019003a06cc2528361052a0e544f8406f8126037c03384a4809f0094054809505d600d401e83bd024602aa01ec001007a0bac0378082807b040c00b8035004a02cc04a83bd04e202a401a83bd088a009400b802b0156025407080b300de084c027851f06060c0424883bb121211dc201803c80df0074008807b0536021a027c017004a00d405480b1077a00ac0354035820601dc0378025006a007405884f905d6012c1098079012a02d4054840d009e118c055404f82d2007419481b1081a11e407080ab02360b6c180804f08ca0eac103407985d6012c04a8027015501de01a80110002020c175807b006202aa037c261006b0004041808700221154012801d15de126401a8577018e0b2405f402580de040a00cc01905f2006417680ab010e043408140198002005c05980950032020c0128079002e0bac2ed8027035e01dc14b80d080f3006417580aa804b0064175804b0002020c04a80ab003a005c1b180a9016201cc01382fd00ee0c0c160833d0049009e013831c8097005c05940318ab2004200ac001012a007400a80b0804b012c07a844706de0db4012401980320074057805d068a00c202ec0870242)) (q (ReplayFast.packedGroup 4 0x5e00e8011001e079c0028027002e00ac011802c802f004400781e7001600740028027006e00b2007c2b3003a00440e0800500420de400781fc8023009c0098011003a131c1a08025000a10f40008003002e100450f8804804b00740028027103600e4417401d8066004c00e882300221f843ac8347002610f430886e105f2098c346401d80260044013803106d600bc3fc84ef003a009401c8804805f009c0128035005e00e62008002805f00bc42d403580620dac00e8013087a287c1c880028067004c21e80010e6a004438f85eb0e4900c60148013087a214400887fd0bd6209a017c013087a17aa013c027002500b6421840110c500ae047851a80371cbc2008736800b006c00240299312001200ac0150625009e22c8004802715ec002401188ae0012007c01505b9001e16880048007001431980050086001400a80270022040448f810b129e05644dd800f132a00ac0178029001611640168379136626a41f184cf000e00cc0014011801e00a40fe400f800a00a4009802708ae07c444e89bb00220e5c4d38607065e003c306402f802a0f644ca802f0626267a017c02b0052002c1198049004e00bc028804d0b1a002448f810101fa03fc44e8903013e253a017c02702ca056c48f80ff129d00ae01380a1014a042c4a740038052) (ReplayFast.packedGroup 2 0x700320004014800305660004080801280070ddc1bc801f012203e2000c029003a037400780130022042c0f381f1004a002c001801707be0054000836b001a246c2cb800900a9000600881af004e0074002800100350056008800f03ce06bc013801d000a000400a8a3f0046006e00d809b0ee1)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16352 : (runProg 6 (evenMask 217) (s16352,get4 s16352 0) p16352).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h76 h84 h94 h104 h107 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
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
  have good : Claims4 f s16352 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1023,(R u36 Z2047 36),Z3854⟩,⟨⟨(R u71 Z319 71),Z6773,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1270 121),(R Z2449 u107 107),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u76 Z581 76),(R Z7097 u28 28),(R u76 Z581 76),(R u76 Z581 76)⟩,Z1555,(R (R (R Z2740 u54 54) u61 61) u181 181),Z5321⟩,⟨⟨(R Z780 u12 12),(R (R Z7625 u104 104) u116 116),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u36 Z1822 36),Z3321,Z5549⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5804 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z2161 u46 46) u58 58) u170 170),Z4290⟩,⟨⟨(R u7 Z340 7),(R (R Z6846 u28 28) u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u94 Z1331 94),(R u57 Z2509 57),(R Z5047 u117 117)⟩,⟨⟨Z625,(R Z7253 u28 28),Z625,Z625⟩,(R u94 Z1633 94),Z2884,(R Z5387 u107 107)⟩,⟨⟨(R u65 Z843 65),(R Z7737 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R u36 Z1839 36) u164 164),Z3382,(R (R Z5616 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5844,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u7 Z1148 7),(R u36 Z2244 36),(R Z4602 u107 107)⟩,⟨⟨(R u65 Z427 65),(R (R Z6876 u104 104) u116 116),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u84 (R u76 Z1428 76) 84),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z7367,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1712,(R u57 Z2946 57),(R (R Z5416 u63 63) u127 127)⟩,⟨⟨(R u84 Z903 84),(R (R Z7764 u28 28) u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,Z1924,Z3441,(R Z5734 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5866,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R Z1203 u20 20),(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4933 u117 117)⟩,⟨⟨(R u76 Z479 76),(R Z6995 u28 28),(R u76 Z479 76),(R u76 Z479 76)⟩,(R u94 Z1481 94),(R Z2661 u116 116),(R (R (R Z5284 u63 63) u107 107) u127 127)⟩,⟨⟨(R u7 Z719 7),Z7572,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1764 u100 100),(R u121 Z3048 121),Z5492⟩,⟨⟨Z969,Z7793,Z969,Z969⟩,(R u7 Z1987 7),Z3545,(R (R (R Z5760 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5790 u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1070 u69 69),(R u57 Z2086 57),Z4059⟩,⟨⟨(R u71 Z327 71),(R Z6791 u116 116),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u121 Z1277 121),(R (R Z2453 u107 107) u127 127),(R Z5026 u107 107)⟩,⟨⟨(R u76 Z588 76),(R Z7153 u104 104),(R u76 Z588 76),(R u76 Z588 76)⟩,Z1585,Z2826,(R Z5348 u117 117)⟩,⟨⟨(R u76 Z790 76),Z7654,(R u76 Z790 76),(R u76 Z790 76)⟩,(R u36 Z1826 36),Z3327,(R (R Z5571 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5812 u107 107) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1114,(R (R Z2183 u110 110) u122 122),Z4342⟩,⟨⟨(R u7 Z344 7),(R Z6854 u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1358,(R u121 Z2541 121),(R Z5052 u117 117)⟩,⟨⟨Z635,Z7295,Z635,Z635⟩,(R Z1657 u128 128),(R (R (R Z2899 u54 54) u64 64) u184 184),Z5398⟩,⟨⟨(R u65 Z854 65),(R (R Z7749 u28 28) u104 104),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1879,Z3388,(R (R Z5637 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5851 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1163 71),(R u36 Z2250 36),Z4651⟩,⟨⟨Z446,Z6910,Z446,Z446⟩,(R u84 Z1435 84),Z2613,Z5245⟩,⟨⟨(R u94 Z681 94),(R (R Z7390 u104 104) u116 116),(R u94 Z681 94),(R u94 Z681 94)⟩,Z1729,(R u121 Z2956 121),(R Z5460 u117 117)⟩,⟨⟨Z909,Z7769,Z909,Z909⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3470,Z5740⟩⟩,⟨⟨⟨Z269,(R (R (R Z5871 u63 63) u117 117) u127 127),Z269,Z269⟩,Z1217,Z2336,(R Z4948 u117 117)⟩,⟨⟨Z484,Z7002,Z484,Z484⟩,(R u126 (R u94 Z1533 94) 126),Z2665,(R Z5294 u117 117)⟩,⟨⟨(R u7 Z725 7),(R Z7590 u28 28),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u36 Z1770 36),(R (R (R Z3092 u58 58) u64 64) u188 188),Z5497⟩,⟨⟨(R u84 Z1001 84),(R Z7823 u104 104),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u7 Z1997 7),Z3645,Z5769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1075 u69 69) u117 117),(R u121 Z2117 121),Z4114⟩,⟨⟨(R u71 Z331 71),(R Z6816 u116 116),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1288,(R (R (R Z2477 u46 46) u64 64) u176 176),Z5037⟩,⟨⟨(R u76 Z593 76),Z7208,(R u76 Z593 76),(R u76 Z593 76)⟩,(R Z1603 u127 127),Z2857,Z5367⟩,⟨⟨Z799,(R (R Z7680 u104 104) u116 116),Z799,Z799⟩,(R u36 Z1830 36),Z3353,(R Z5582 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u7 Z1132 7),Z2196,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u71 Z368 71),(R Z6864 u104 104),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1390,(R Z2556 u117 117),Z5195⟩,⟨⟨(R Z650 u69 69),(R Z7322 u28 28),(R Z650 u69 69),(R Z650 u69 69)⟩,(R u65 Z1692 65),(R (R (R Z2926 u116 116) u118 118) u128 128),Z5403⟩,⟨⟨Z873,(R Z7753 u28 28),Z873,Z873⟩,Z1895,Z3415,(R (R Z5646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5856 u63 63) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u71 Z1171 71),(R u36 Z2259 36),Z4698⟩,⟨⟨(R Z461 u12 12),Z6925,(R Z461 u12 12),(R Z461 u12 12)⟩,(R u84 (R u76 Z1440 76) 84),Z2632,Z5270⟩,⟨⟨(R u94 Z692 94),(R Z7469 u104 104),(R u94 Z692 94),(R u94 Z692 94)⟩,Z1755,(R u121 Z2963 121),Z5471⟩,⟨⟨(R Z938 u20 20),(R Z7774 u116 116),(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R (R Z1971 u104 104) u110 110) u118 118),Z3495,Z5745⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z6729 u116 116),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1228,(R (R Z2346 u110 110) u125 125),(R Z4962 u117 117)⟩,⟨⟨(R Z515 u12 12),Z7019,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u126 (R u94 Z1541 94) 126),Z2671,Z5301⟩,⟨⟨(R u71 Z746 71),(R Z7594 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1791,Z3107,(R (R Z5502 u63 63) u127 127)⟩,⟨⟨(R u84 Z1008 84),(R Z7830 u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u71 Z2021 71),Z3670,(R (R Z5773 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5800 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1082,Z2136,Z4227⟩,⟨⟨(R u7 Z336 7),(R Z6834 u104 104),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2501 u104 104) u110 110) u128 128),Z5042⟩,⟨⟨Z599,Z7241,Z599,Z599⟩,Z1614,(R (R Z2875 u117 117) u127 127),Z5375⟩,⟨⟨(R u1 Z817 1),(R (R Z7725 u104 104) u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u36 Z1835 36),Z3373,Z5606⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5835,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1141 7),Z2209,Z4463⟩,⟨⟨(R u1 Z392 1),(R Z6869 u104 104),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1422 84),(R (R (R Z2582 u54 54) u58 58) u178 178),Z5206⟩,⟨⟨Z654,Z7340,Z654,Z654⟩,(R u65 Z1700 65),(R u57 Z2939 57),(R (R Z5411 u63 63) u127 127)⟩,⟨⟨(R u84 Z892 84),(R (R Z7760 u28 28) u104 104),(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R Z1920 u69 69) u117 117),Z3425,(R Z5718 u107 107)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z5860,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,Z1182,(R u76 Z2287 76),(R (R Z4729 u63 63) u127 127)⟩,⟨⟨(R u76 Z470 76),(R Z6961 u28 28),(R u76 Z470 76),(R u76 Z470 76)⟩,(R (R (R Z1471 u30 30) u61 61) u157 157),Z2656,(R Z5278 u107 107)⟩,⟨⟨(R u7 Z710 7),(R Z7527 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1759 u100 100),(R u57 Z3021 57),(R (R (R Z5480 u63 63) u107 107) u127 127)⟩,⟨⟨(R u84 Z947 84),(R Z7787 u104 104),(R u84 Z947 84),(R u84 Z947 84)⟩,Z1977,Z3505,(R Z5756 u107 107)⟩⟩,⟨⟨⟨(R u7 Z309 7),Z6757,(R u7 Z309 7),(R u7 Z309 7)⟩,(R u57 Z1242 57),Z2412,(R Z5008 u117 117)⟩,⟨⟨(R Z545 u107 107),(R (R Z7029 u104 104) u116 116),(R Z545 u107 107),(R Z545 u107 107)⟩,(R u126 (R u94 Z1546 94) 126),(R u36 Z2678 36),(R Z5308 u117 117)⟩,⟨⟨Z758,(R Z7607 u104 104),Z758,Z758⟩,(R (R Z1816 u100 100) u107 107),(R (R Z3121 u116 116) u122 122),(R (R Z5508 u63 63) u127 127)⟩,⟨(R (R u84 Z1019 84) u116 116),(R u36 Z2036 36),Z3756,(R (R Z5778 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5786,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1032,(R u36 Z2048 36),Z3866⟩,⟨⟨(R u71 Z320 71),(R Z6774 u104 104),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1271 121),(R (R Z2450 u107 107) u127 127),(R Z5022 u107 107)⟩,⟨⟨(R u76 Z583 76),(R (R Z7132 u28 28) u104 104),(R u76 Z583 76),(R u76 Z583 76)⟩,Z1556,(R (R (R Z2741 u54 54) u61 61) u181 181),Z5322⟩,⟨⟨(R Z783 u12 12),(R (R Z7647 u28 28) u104 104),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u36 Z1823 36),Z3323,(R (R Z5550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R (R Z5806 u63 63) u107 107) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1105,(R (R (R Z2162 u46 46) u58 58) u170 170),Z4307⟩,⟨⟨(R u7 Z341 7),Z6848,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1338 u122 122),(R u57 Z2512 57),Z5048⟩,⟨⟨Z626,(R Z7254 u28 28),Z626,Z626⟩,(R u94 Z1634 94),Z2885,(R Z5388 u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R Z7739 u28 28) u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1871,Z3384,(R (R (R Z5624 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R Z5846 u63 63) u127 127),Z88,Z88⟩,(R u7 Z1149 7),Z2245,(R Z4614 u107 107)⟩,⟨⟨(R u65 Z428 65),(R Z6879 u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u84 Z1429 84),(R (R (R Z2608 u116 116) u118 118) u122 122),Z5233⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z7370,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,(R u36 Z1723 36),(R u57 Z2947 57),(R (R Z5417 u63 63) u127 127)⟩,⟨⟨(R u84 Z904 84),(R Z7765 u28 28),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1925,Z3443,Z5736⟩⟩,⟨⟨⟨Z247,(R (R Z5867 u63 63) u127 127),Z247,Z247⟩,(R Z1205 u20 20),(R (R (R Z2318 u46 46) u61 61) u173 173),Z4935⟩,⟨⟨(R u76 Z480 76),(R (R Z6996 u28 28) u104 104),(R u76 Z480 76),(R u76 Z480 76)⟩,Z1487,(R Z2662 u116 116),(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z7578 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1765,(R u121 Z3059 121),(R (R Z5493 u63 63) u127 127)⟩,⟨⟨(R u84 Z997 84),(R Z7796 u116 116),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u7 Z1990 7),Z3546,Z5766⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5791 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,(R (R Z1072 u69 69) u117 117),(R u57 Z2089 57),Z4082⟩,⟨⟨(R u71 Z328 71),(R Z6808 u28 28),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1279 121),Z2454,(R Z5027 u107 107)⟩,⟨⟨(R u76 Z590 76),(R Z7156 u116 116),(R u76 Z590 76),(R u76 Z590 76)⟩,Z1600,Z2829,Z5350⟩,⟨⟨(R u76 Z791 76),(R Z7655 u104 104),(R u76 Z791 76),(R u76 Z791 76)⟩,(R u36 Z1827 36),Z3328,Z5575⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u94 Z1116 94),(R (R Z2185 u110 110) u122 122),Z4343⟩,⟨⟨(R u71 Z361 71),Z6856,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1364 u28 28) u155 155),(R u121 Z2542 121),(R (R (R Z5053 u63 63) u117 117) u127 127)⟩,⟨⟨Z638,Z7298,Z638,Z638⟩,(R u1 Z1666 1),(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z5399 u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z7750 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z1888,Z3390,(R Z5639 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5852 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1165 71),(R u36 Z2253 36),Z4666⟩,⟨⟨Z457,Z6916,Z457,Z457⟩,(R u76 Z1436 76),Z2619,(R (R Z5246 u63 63) u127 127)⟩,⟨⟨(R u94 Z684 94),(R Z7413 u28 28),(R u94 Z684 94),(R u94 Z684 94)⟩,Z1743,(R u121 Z2957 121),Z5462⟩,⟨⟨Z910,Z7770,Z910,Z910⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3471,Z5741⟩⟩,⟨⟨⟨Z270,(R (R Z5872 u63 63) u127 127),Z270,Z270⟩,(R u84 Z1221 84),Z2339,Z4950⟩,⟨⟨Z486,Z7006,Z486,Z486⟩,(R u126 (R u94 Z1535 94) 126),Z2667,Z5296⟩,⟨⟨(R u71 Z740 71),(R Z7591 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u36 Z1773 36),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z5498 u63 63) u127 127)⟩,⟨⟨(R u84 Z1002 84),(R (R Z7825 u104 104) u116 116),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u71 Z2016 71),Z3649,(R Z5770 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5796 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,(R u121 Z2119 121),Z4115⟩,⟨⟨(R u71 Z332 71),Z6822,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z5038 u117 117)⟩,⟨⟨(R u76 Z594 76),(R Z7217 u28 28),(R u76 Z594 76),(R u76 Z594 76)⟩,(R Z1604 u127 127),Z2858,(R Z5369 u117 117)⟩,⟨⟨(R u76 Z802 76),(R Z7687 u116 116),(R u76 Z802 76),(R u76 Z802 76)⟩,(R u36 Z1831 36),Z3355,Z5584⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5827 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1135 7),Z2198,Z4394⟩,⟨⟨(R Z386 u104 104),Z6865,(R Z386 u104 104),(R Z386 u104 104)⟩,Z1391,Z2560,Z5201⟩,⟨⟨(R Z651 u69 69),Z7325,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u65 Z1694 65),(R (R (R Z2927 u104 104) u116 116) u118 118),Z5406⟩,⟨⟨Z882,(R (R Z7754 u28 28) u104 104),Z882,Z882⟩,Z1898,Z3418,(R (R Z5652 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5857 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u71 Z1172 71),Z2280,(R (R Z4706 u63 63) u127 127)⟩,⟨⟨(R Z462 u12 12),Z6937,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1447,(R Z2634 u179 179),Z5271⟩,⟨⟨(R Z700 u110 110),(R Z7472 u116 116),(R Z700 u110 110),(R Z700 u110 110)⟩,Z1756,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5472 u63 63) u127 127)⟩,⟨⟨(R Z940 u20 20),Z7775,(R Z940 u20 20),(R Z940 u20 20)⟩,(R (R (R Z1974 u104 104) u110 110) u118 118),Z3498,(R Z5748 u117 117)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6741,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1232,Z2401,Z4964⟩,⟨⟨(R u76 Z520 76),(R Z7020 u116 116),(R u76 Z520 76),(R u76 Z520 76)⟩,(R u126 (R u94 Z1542 94) 126),(R u36 Z2672 36),(R (R Z5302 u63 63) u127 127)⟩,⟨⟨(R u71 Z748 71),(R (R Z7595 u28 28) u116 116),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1803,(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z5504 u117 117)⟩,⟨⟨(R u84 Z1010 84),(R (R Z7835 u104 104) u116 116),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u71 Z2022 71),Z3691,Z5774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1088,Z2145,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u7 Z337 7),(R Z6841 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z5043 u117 117)⟩,⟨⟨Z609,(R Z7250 u28 28),Z609,Z609⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2876 u127 127),Z5379⟩,⟨⟨(R u1 Z823 1),(R Z7734 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u36 Z1836 36),Z3375,(R (R Z5607 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5836 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u7 Z1143 7),(R Z2210 u171 171),(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u1 Z398 1),(R Z6872 u116 116),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u76 Z1423 76),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z5207 u63 63) u127 127)⟩,⟨⟨Z657,(R Z7353 u28 28),Z657,Z657⟩,(R u65 Z1701 65),(R u57 Z2940 57),(R Z5413 u117 117)⟩,⟨⟨(R u84 Z894 84),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u84 Z894 84),(R u84 Z894 84)⟩,(R (R Z1921 u69 69) u117 117),Z3427,(R Z5722 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5861 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1191,(R (R Z2289 u100 100) u107 107),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨Z473,Z6962,Z473,Z473⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),Z2657,(R (R Z5281 u107 107) u117 117)⟩,⟨⟨(R u7 Z713 7),Z7531,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1760 u100 100),(R u57 Z3022 57),Z5483⟩,⟨⟨(R u84 Z948 84),(R (R Z7789 u104 104) u116 116),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u7 Z1981 7),Z3519,(R (R Z5757 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z6759 u104 104),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u57 Z1245 57),Z2429,Z5010⟩,⟨⟨(R u76 Z574 76),Z7035,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u94 Z1547 94),(R u36 Z2680 36),(R (R (R Z5309 u63 63) u117 117) u127 127)⟩,⟨⟨Z772,(R Z7613 u104 104),Z772,Z772⟩,(R Z1817 u107 107),(R (R (R Z3123 u116 116) u122 122) u128 128),Z5519⟩,⟨(R (R u84 Z1020 84) u116 116),(R u36 Z2041 36),Z3823,Z5780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5787 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1044,Z2054,Z3868⟩,⟨⟨(R u71 Z321 71),Z6786,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1274 121),(R Z2451 u127 127),(R Z5023 u107 107)⟩,⟨⟨(R u76 Z586 76),Z7137,(R u76 Z586 76),(R u76 Z586 76)⟩,Z1558,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z5326 u63 63) u127 127)⟩,⟨⟨(R u76 Z785 76),(R Z7648 u28 28),(R u76 Z785 76),(R u76 Z785 76)⟩,(R u36 Z1824 36),Z3325,(R Z5557 u107 107)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5808 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u94 Z1110 94),Z2164,(R (R Z4310 u63 63) u127 127)⟩,⟨⟨(R u7 Z342 7),Z6849,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1341,(R u57 Z2518 57),Z5049⟩,⟨⟨Z629,(R Z7273 u104 104),Z629,Z629⟩,Z1640,Z2888,(R (R (R Z5389 u63 63) u107 107) u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z7740 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1873,Z3385,(R Z5634 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5848 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1158 71),(R u36 Z2247 36),(R Z4615 u107 107)⟩,⟨⟨Z436,(R Z6881 u116 116),Z436,Z436⟩,(R u76 Z1430 76),(R (R Z2611 u118 118) u122 122),Z5241⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z7377,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R u36 Z1724 36),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5429⟩,⟨⟨(R u84 Z905 84),(R (R Z7766 u28 28) u116 116),(R u84 Z905 84),(R u84 Z905 84)⟩,Z1928,Z3449,Z5738⟩⟩,⟨⟨⟨Z267,(R (R Z5868 u63 63) u127 127),Z267,Z267⟩,(R u84 Z1213 84),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u76 Z481 76),(R Z6997 u28 28),(R u76 Z481 76),(R u76 Z481 76)⟩,(R Z1499 u125 125),(R Z2663 u116 116),Z5292⟩,⟨⟨(R u7 Z722 7),(R Z7588 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u36 Z1767 36),(R (R Z3069 u107 107) u127 127),Z5494⟩,⟨⟨(R u84 Z998 84),Z7797,(R u84 Z998 84),(R u84 Z998 84)⟩,(R u7 Z1992 7),Z3550,(R (R Z5767 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5793 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R Z1073 u69 69) u117 117),(R u57 Z2095 57),(R Z4086 u107 107)⟩,⟨⟨(R u71 Z329 71),Z6811,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u121 Z1280 121),Z2463,(R (R (R Z5028 u63 63) u107 107) u127 127)⟩,⟨⟨(R u76 Z591 76),(R (R Z7165 u104 104) u116 116),(R u76 Z591 76),(R u76 Z591 76)⟩,(R Z1601 u127 127),(R Z2850 u63 63),(R (R Z5351 u63 63) u127 127)⟩,⟨⟨(R u76 Z795 76),Z7656,(R u76 Z795 76),(R u76 Z795 76)⟩,(R u36 Z1828 36),Z3351,(R (R Z5576 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5814 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u94 Z1119 94),(R (R Z2187 u110 110) u122 122),Z4358⟩,⟨⟨(R u71 Z362 71),(R Z6858 u104 104),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1388,(R u121 Z2547 121),Z5054⟩,⟨⟨Z644,Z7300,Z644,Z644⟩,(R u1 Z1672 1),(R (R (R Z2904 u54 54) u64 64) u184 184),Z5401⟩,⟨⟨Z859,(R Z7751 u28 28),Z859,Z859⟩,Z1893,Z3412,Z5641⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5854,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u71 Z1167 71),Z2254,Z4667⟩,⟨⟨Z458,Z6920,Z458,Z458⟩,(R u84 (R u76 Z1437 76) 84),Z2620,(R Z5264 u117 117)⟩,⟨⟨(R u94 Z686 94),Z7437,(R u94 Z686 94),(R u94 Z686 94)⟩,Z1744,(R u121 Z2961 121),Z5466⟩,⟨⟨Z915,(R Z7771 u104 104),Z915,Z915⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3472,(R (R Z5742 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,Z6724,Z293,Z293⟩,(R u84 Z1226 84),(R (R Z2342 u110 110) u125 125),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z491,Z7008,Z491,Z491⟩,(R u126 (R u94 Z1536 94) 126),Z2668,(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R u71 Z742 71),(R (R Z7592 u28 28) u104 104),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1779,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z5499 u117 117)⟩,⟨⟨(R u84 Z1004 84),Z7827,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u71 Z2018 71),Z3661,Z5771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5798 u107 107) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1077,(R u121 Z2126 121),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z6824 u104 104),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R Z2480 u46 46) u64 64) u176 176),Z5040⟩,⟨⟨(R u76 Z595 76),Z7231,(R u76 Z595 76),(R u76 Z595 76)⟩,(R Z1605 u127 127),(R (R Z2872 u117 117) u127 127),Z5371⟩,⟨⟨(R u76 Z803 76),(R (R Z7692 u28 28) u104 104),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u36 Z1832 36),Z3357,(R (R Z5586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5833 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1137 7),Z2204,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨Z387,Z6866,Z387,Z387⟩,Z1392,Z2576,Z5202⟩,⟨⟨Z652,Z7336,Z652,Z652⟩,(R u65 Z1695 65),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R Z5407 u63 63) u127 127)⟩,⟨⟨Z884,(R Z7755 u28 28),Z884,Z884⟩,Z1899,Z3422,Z5715⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5858 u117 117),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u71 Z1174 71),(R u76 Z2281 76),(R (R Z4707 u63 63) u127 127)⟩,⟨⟨(R u76 Z467 76),Z6939,(R u76 Z467 76),(R u76 Z467 76)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),Z2651,Z5275⟩,⟨⟨Z705,(R (R Z7481 u104 104) u116 116),Z705,Z705⟩,Z1757,Z3018,(R Z5474 u107 107)⟩,⟨⟨(R Z942 u20 20),(R Z7777 u104 104),(R Z942 u20 20),(R Z942 u20 20)⟩,(R (R Z1975 u110 110) u118 118),Z3501,(R (R Z5752 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6743 u104 104),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1235,Z2402,(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u76 Z522 76),Z7021,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u126 (R u94 Z1544 94) 126),(R u36 Z2674 36),Z5304⟩,⟨⟨(R u71 Z749 71),(R Z7596 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1813 u100 100) u107 107),(R (R (R Z3119 u116 116) u122 122) u128 128),Z5506⟩,⟨⟨(R u84 Z1017 84),(R (R Z7844 u104 104) u116 116),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u71 Z2023 71),Z3692,Z5776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5802 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z2157 u46 46) u58 58) u170 170),Z4274⟩,⟨⟨(R u7 Z338 7),(R (R Z6843 u28 28) u104 104),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u94 Z1319 94),(R (R (R Z2506 u104 104) u110 110) u128 128),Z5045⟩,⟨⟨Z620,(R Z7251 u28 28),Z620,Z620⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z2877 u117 117) u127 127),Z5380⟩,⟨⟨(R u1 Z827 1),(R Z7735 u28 28),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u36 Z1837 36),Z3376,(R Z5608 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5837 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1145 7),Z2242,Z4583⟩,⟨⟨(R u65 Z418 65),(R Z6874 u104 104),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u84 Z1425 84),(R (R (R Z2586 u54 54) u58 58) u178 178),Z5217⟩,⟨⟨Z663,(R Z7356 u28 28),Z663,Z663⟩,(R u65 Z1703 65),(R u57 Z2941 57),(R (R (R Z5414 u63 63) u117 117) u127 127)⟩,⟨⟨Z897,(R (R Z7762 u28 28) u104 104),Z897,Z897⟩,(R (R Z1922 u69 69) u117 117),Z3428,Z5732⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5862 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1197,Z2295,Z4931⟩,⟨⟨Z476,Z6968,Z476,Z476⟩,(R u94 Z1476 94),Z2658,(R Z5282 u107 107)⟩,⟨⟨(R u7 Z714 7),(R (R Z7559 u104 104) u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1761 u100 100),(R u57 Z3032 57),(R (R Z5487 u63 63) u127 127)⟩,⟨⟨(R u84 Z952 84),(R Z7790 u104 104),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u7 Z1984 7),Z3524,(R Z5758 u107 107)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z6762 u116 116),(R u7 Z316 7),(R u7 Z316 7)⟩,(R u57 Z1248 57),Z2431,(R (R Z5011 u63 63) u127 127)⟩,⟨⟨(R u76 Z576 76),Z7059,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1553,(R u36 Z2683 36),Z5310⟩,⟨⟨Z774,(R Z7618 u104 104),Z774,Z774⟩,(R u36 Z1819 36),Z3317,Z5540⟩,⟨(R (R u84 Z1021 84) u116 116),(R u36 Z2042 36),Z3824,(R (R Z5782 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5788 u63 63) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1046,Z2083,Z3947⟩,⟨⟨(R u71 Z322 71),(R Z6788 u104 104),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1276 121),(R (R Z2452 u107 107) u127 127),(R (R Z5025 u107 107) u117 117)⟩,⟨⟨(R u76 Z587 76),Z7142,(R u76 Z587 76),(R u76 Z587 76)⟩,Z1584,Z2825,Z5341⟩,⟨⟨Z788,Z7652,Z788,Z788⟩,(R u36 Z1825 36),Z3326,(R (R (R Z5558 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u94 Z1113 94),Z2177,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u7 Z343 7),(R Z6851 u104 104),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1355,(R u121 Z2535 121),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z632,(R (R Z7285 u104 104) u116 116),Z632,Z632⟩,(R u94 Z1643 94),Z2897,(R (R Z5396 u63 63) u127 127)⟩,⟨⟨(R u65 Z849 65),(R (R Z7743 u28 28) u104 104),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1876,Z3386,Z5636⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5849 u63 63) u117 117) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1161 71),Z2248,Z4643⟩,⟨⟨Z440,Z6892,Z440,Z440⟩,(R u84 (R u76 Z1434 76) 84),(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z5243 u117 117)⟩,⟨⟨Z680,(R Z7378 u104 104),Z680,Z680⟩,(R u36 Z1726 36),(R u121 Z2955 121),Z5459⟩,⟨⟨(R u84 Z906 84),(R (R Z7768 u28 28) u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3469,(R Z5739 u117 117)⟩⟩,⟨⟨⟨Z268,(R Z5869 u117 117),Z268,Z268⟩,(R u84 Z1215 84),Z2332,Z4947⟩,⟨⟨(R u76 Z482 76),Z7001,(R u76 Z482 76),(R u76 Z482 76)⟩,(R u126 (R u94 Z1530 94) 126),(R Z2664 u116 116),Z5293⟩,⟨⟨(R u7 Z723 7),(R Z7589 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u36 Z1768 36),Z3071,(R Z5495 u117 117)⟩,⟨⟨(R u84 Z999 84),(R (R Z7810 u104 104) u116 116),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u7 Z1993 7),Z3613,Z5768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5794 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1074 u69 69) u117 117),(R u121 Z2115 121),Z4094⟩,⟨⟨(R u71 Z330 71),(R Z6813 u104 104),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1282,(R (R (R Z2475 u46 46) u64 64) u176 176),Z5036⟩,⟨⟨(R u76 Z592 76),Z7181,(R u76 Z592 76),(R u76 Z592 76)⟩,(R Z1602 u127 127),(R Z2851 u63 63),Z5366⟩,⟨⟨(R u76 Z797 76),(R Z7668 u104 104),(R u76 Z797 76),(R u76 Z797 76)⟩,(R u36 Z1829 36),Z3352,(R (R Z5580 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1129,(R (R Z2188 u110 110) u122 122),Z4362⟩,⟨⟨(R u71 Z363 71),(R Z6861 u116 116),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1389,(R u121 Z2548 121),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R Z646 u69 69),Z7313,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u65 Z1689 65),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R Z5402 u63 63) u127 127)⟩,⟨⟨Z864,(R (R Z7752 u28 28) u116 116),Z864,Z864⟩,Z1894,Z3413,(R (R Z5642 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5855,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u71 Z1169 71),(R u36 Z2256 36),(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z459,Z6923,Z459,Z459⟩,(R u84 Z1438 84),Z2623,Z5266⟩,⟨⟨Z689,(R (R Z7448 u28 28) u104 104),Z689,Z689⟩,Z1746,(R u121 Z2962 121),Z5468⟩,⟨⟨Z928,Z7772,Z928,Z928⟩,Z1957,Z3475,Z5744⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6726 u104 104),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u84 Z1227 84),(R (R Z2344 u110 110) u125 125),Z4961⟩,⟨⟨(R Z514 u12 12),(R Z7017 u104 104),(R Z514 u12 12),(R Z514 u12 12)⟩,(R u126 (R u94 Z1539 94) 126),(R u36 Z2669 36),(R Z5299 u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z7593 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1782,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5500⟩,⟨⟨(R u84 Z1007 84),(R Z7828 u116 116),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u71 Z2019 71),Z3663,Z5772⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5799 u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1079,(R u121 Z2128 121),Z4226⟩,⟨⟨(R u7 Z335 7),Z6832,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2487,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u76 Z598 76),Z7232,(R u76 Z598 76),(R u76 Z598 76)⟩,Z1606,(R (R Z2873 u117 117) u127 127),(R (R Z5372 u63 63) u127 127)⟩,⟨⟨(R u1 Z814 1),(R Z7696 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u36 Z1834 36),Z3372,Z5602⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1139 7),Z2207,Z4442⟩,⟨⟨(R u1 Z389 1),(R Z6867 u116 116),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1393,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z5204 u117 117)⟩,⟨⟨Z653,(R Z7338 u104 104),Z653,Z653⟩,(R u65 Z1698 65),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z5409⟩,⟨⟨(R Z887 u20 20),(R (R Z7759 u28 28) u104 104),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1902,Z3424,(R (R Z5716 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,(R u71 Z1175 71),(R u76 Z2284 76),(R (R Z4727 u63 63) u127 127)⟩,⟨⟨(R u76 Z469 76),(R Z6954 u104 104),(R u76 Z469 76),(R u76 Z469 76)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),Z2652,(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R u7 Z707 7),(R (R Z7526 u28 28) u104 104),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1758,(R u57 Z3020 57),(R Z5475 u107 107)⟩,⟨⟨(R u84 Z945 84),(R Z7780 u116 116),(R u84 Z945 84),(R u84 Z945 84)⟩,(R (R (R Z1976 u104 104) u110 110) u118 118),Z3503,(R Z5754 u107 107)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z6746 u116 116),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 Z1239 57),Z2406,Z4989⟩,⟨⟨(R u76 Z525 76),(R Z7028 u104 104),(R u76 Z525 76),(R u76 Z525 76)⟩,(R u126 (R u94 Z1545 94) 126),Z2677,Z5305⟩,⟨⟨(R u71 Z751 71),Z7597,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1815 u100 100) u107 107),(R (R Z3120 u122 122) u128 128),(R (R Z5507 u63 63) u127 127)⟩,⟨(R (R u84 Z1018 84) u116 116),(R u36 Z2035 36),Z3696,Z5777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5803 u107 107) u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z2159 u46 46) u58 58) u170 170),Z4286⟩,⟨⟨(R u7 Z339 7),(R Z6844 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u94 Z1320 94),Z2507,(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z621,(R (R Z7252 u28 28) u104 104),Z621,Z621⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2878,(R (R Z5381 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),(R (R Z7736 u28 28) u104 104),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u36 Z1838 36),Z3378,Z5615⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5842 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u7 Z1146 7),Z2243,(R Z4594 u107 107)⟩,⟨⟨(R u65 Z424 65),(R Z6875 u104 104),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u76 Z1426 76),Z2596,(R Z5218 u117 117)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z7358 u28 28),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,(R u65 Z1704 65),(R u57 Z2945 57),Z5415⟩,⟨⟨Z899,(R Z7763 u28 28),Z899,Z899⟩,(R (R Z1923 u69 69) u117 117),Z3430,Z5733⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5864 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1202,Z2310,Z4932⟩,⟨⟨(R u76 Z477 76),(R Z6972 u28 28),(R u76 Z477 76),(R u76 Z477 76)⟩,(R u94 Z1479 94),Z2659,(R Z5283 u107 107)⟩,⟨⟨(R u7 Z716 7),(R Z7568 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R Z1762 u100 100),(R u121 Z3046 121),Z5489⟩,⟨⟨Z961,Z7791,Z961,Z961⟩,(R u7 Z1986 7),Z3525,(R Z5759 u107 107)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z6772,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u121 Z1265 121),(R (R Z2448 u107 107) u127 127),Z5016⟩,⟨⟨(R u76 Z579 76),Z7073,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1554,Z2735,(R (R Z5312 u63 63) u127 127)⟩,⟨⟨(R Z779 u12 12),(R Z7624 u104 104),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u36 Z1821 36),Z3319,Z5545⟩,⟨(R (R u84 Z1022 84) u116 116),Z2044,Z3825,(R Z5784 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16352 ok16352)
