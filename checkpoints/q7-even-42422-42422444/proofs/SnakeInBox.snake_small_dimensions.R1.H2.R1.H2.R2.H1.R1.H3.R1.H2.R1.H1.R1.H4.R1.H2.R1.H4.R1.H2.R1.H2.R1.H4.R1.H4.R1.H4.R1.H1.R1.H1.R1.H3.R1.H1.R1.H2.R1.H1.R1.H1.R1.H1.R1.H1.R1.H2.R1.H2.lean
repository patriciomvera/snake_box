import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s29764 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864790093561856052) (lf 57349) (lf 57349)) (node (lf 56628540203047) (lf 112162266251316) (lf 56628540203047) (lf 56628540203047)) (node (lf 1035941177416278150) (lf 137997836353544) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2040009) (lf 882806691430170636) (lf 2040009) (lf 2040009))) (node (node (lf 1155085) (lf 981896878281670732) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 136351656640566) (lf 7449600047) (lf 7449600047)) (node (lf 6375989323) (lf 1103503964563554326) (lf 6375989323) (lf 6375989323)) (node (lf 2023669) (lf 7969876227838769135638) (lf 2023669) (lf 2023669))) (node (node (lf 5704425491) (lf 8633850931400998748188) (lf 5704425491) (lf 5704425491)) (node (lf 531458844581576726) (lf 1026930672914841672) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 66526426882121) (lf 138001058758704) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 909835988728627270) (lf 3178761) (lf 3178761))) (node (node (lf 10537353356) (lf 98967589650476) (lf 10537353356) (lf 10537353356)) (node (lf 35738356162593) (lf 131955623329876) (lf 35738356162593) (lf 35738356162593)) (node (lf 17181712606) (lf 693629111553441800) (lf 17181712606) (lf 17181712606)) (lf 3244369))) (node (node (node (lf 1335431) (lf 12080021511) (lf 1335431) (lf 1335431)) (node (lf 1450151) (lf 8634085131775761973300) (lf 1450151) (lf 1450151)) (node (lf 119310502125705) (lf 1103500665089097736) (lf 119310502125705) (lf 119310502125705)) (node (lf 1126030764498763978) (lf 855768595756695572) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 7526974222789667537028) (lf 119852807929867) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124835161333678096) (lf 8486484160886587736122) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7583932489) (lf 134701180551200) (lf 7583932489) (lf 7583932489)) (node (lf 2040053) (lf 1071947978161569824) (lf 2040053) (lf 2040053))) (node (node (lf 100065692762246) (lf 7527109337371195686940) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653868811560468630) (lf 8855491107652069310536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930377) (lf 134706147819630) (lf 136904298930377) (lf 136904298930377)) (lf 3326223)) (node (node (lf 12819095703) (lf 8633995055385167888428) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 1117024657037197398) (lf 5033746499) (lf 5033746499)) (node (lf 6778798148) (lf 1071931485487185928) (lf 6778798148) (lf 6778798148)) (lf 136348770959367))) (node (node (node (lf 4630618117) (lf 981886979388424203) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 8633913996089433210934) (lf 58827831877675) (lf 58827831877675)) (node (lf 120410416455883) (lf 1130514566540247052) (lf 120410416455883) (lf 120410416455883)) (node (lf 110620845065368920025317422) (lf 104465953177620) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695883) (lf 1117012563684425818) (lf 1695883) (lf 1695883)) (node (lf 8855301943827497320592) (lf 109964048269376) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698569875) (lf 1130500274499485732) (lf 14698569875) (lf 14698569875)) (node (lf 8121139288) (lf 828759099465662500) (lf 8121139288) (lf 8121139288))) (node (node (lf 50029725442067) (lf 9150503880653881835548) (lf 50029725442067) (lf 50029725442067)) (node (lf 34088820293674) (lf 123158993305676) (lf 34088820293674) (lf 34088820293674)) (node (lf 122610245066907) (lf 1103500669249847366) (lf 122610245066907) (lf 122610245066907)) (lf 3211559)) (node (node (lf 3422904355) (lf 8412724198492798189612) (lf 3422904355) (lf 3422904355)) (node (lf 55531042054213) (lf 8855464099248444571744) (lf 55531042054213) (lf 55531042054213)) (node (lf 531485236082262086) (lf 8191246156226359771144) (lf 531485236082262086) (lf 531485236082262086)) (lf 85771235803164))) (node (node (node (lf 1237127) (lf 954873077803057163) (lf 1237127) (lf 1237127)) (node (lf 130303739076749) (lf 1008906378532274230) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336164282380) (lf 134706147213332) (lf 42336164282380) (lf 42336164282380)) (node (lf 7584210993) (lf 82466190917654) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288604689) (lf 15301959780) (lf 3288604689) (lf 3288604689)) (node (lf 6863008549520194945170) (lf 9150639008433912496192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106488855) (lf 1130514568285077542) (lf 48934106488855) (lf 48934106488855)) (node (lf 17249018097) (lf 101166881308714) (lf 17249018097) (lf 17249018097))) (node (node (lf 8043492070650799079562) (lf 8634103132980131954716) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732417495893667069982) (lf 14227783764) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195679) (lf 882780298318872584) (lf 123710025195679) (lf 123710025195679)) (lf 3277107)) (node (node (lf 15369281699) (lf 9150404814656219037748) (lf 15369281699) (lf 15369281699)) (node (lf 8412634141899923931268) (lf 131956697071716) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175128805) (lf 999876089398591500) (lf 16175128805) (lf 16175128805)) (lf 954857688331354156)))) (node (node (node (node (lf 548875) (lf 954862086109429812) (lf 548875) (lf 548875)) (node (lf 88859811120685952352403462) (lf 8855392017465150701620) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 1130494775062216712) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076604459) (lf 7969849200743446724620) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 13690830859) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 105565599039546) (lf 12819226791) (lf 12819226791)) (node (lf 7449862223) (lf 137999044313114) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 738675003700281370) (lf 2007219) (lf 2007219))) (node (node (lf 5704491029) (lf 7379508363183486566428) (lf 5704491029) (lf 5704491029)) (node (lf 105015642841255) (lf 13422477384) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526963769429) (lf 1130514568956166192) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 972888582535184458) (lf 3326217) (lf 3326217))) (node (node (lf 2214846487) (lf 8855256905078282829868) (lf 2214846487) (lf 2214846487)) (node (lf 4362469408) (lf 14630469718) (lf 4362469408) (lf 4362469408)) (node (lf 6778806339) (lf 792708304429383688) (lf 6778806339) (lf 6778806339)) (lf 3318163))) (node (node (node (lf 1597579) (lf 900819990092513334) (lf 1597579) (lf 1597579)) (node (lf 12416589989) (lf 9150611980239078457396) (lf 12416589989) (lf 12416589989)) (node (lf 13490495625) (lf 1130534357481406472) (lf 13490495625) (lf 13490495625)) (node (lf 15906726061) (lf 96760244731924) (lf 15906726061) (lf 15906726061))) (node (node (lf 253969) (lf 125351037157387) (lf 253969) (lf 253969)) (node (lf 12953460911) (lf 9150593969139103825978) (lf 12953460911) (lf 12953460911)) (node (lf 12396644405983100600336) (lf 16844668960) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 8121147495) (lf 118759604551712) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675913) (lf 102265050841116) (lf 1543675913) (lf 1543675913)) (node (lf 12953526455) (lf 131954818023496) (lf 12953526455) (lf 12953526455)) (node (lf 136354006204616) (lf 1130512370872401982) (lf 136354006204616) (lf 136354006204616)) (lf 3326231)) (node (node (lf 53330676293663) (lf 8043735273822407524396) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161584323) (lf 123159932829786) (lf 14161584323) (lf 14161584323)) (node (lf 15369789637) (lf 909828288926007304) (lf 15369789637) (lf 15369789637)) (lf 774704907143184412))) (node (node (node (lf 11074084997) (lf 1116994971498381370) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267570048622602) (lf 900819986804178998) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 129207314784459) (lf 16441933844) (lf 129207314784459) (lf 129207314784459)) (node (lf 132507192090855) (lf 122058139484180) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433759) (lf 1053965465221333003) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 8412670166292385923136) (lf 3557187603) (lf 3557187603)) (node (lf 48933972254741) (lf 1103490771363348516) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018041) (lf 8781505953182282924068) (lf 17249018041) (lf 17249018041))) (node (node (lf 85232590831888008332066826) (lf 8634031075386093895708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 137451705688242) (lf 125358016593996) (lf 137451705688242) (lf 137451705688242)) (node (lf 1126021967331803290) (lf 1130534361910591562) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3326247)) (node (node (lf 15235063971) (lf 9150593961442522431532) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 126458870415456) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911047) (lf 693631310173995020) (lf 16040911047) (lf 16040911047)) (lf 1053928084040663068))) (node (node (node (lf 9740205138888510980100) (lf 1008916276754251848) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 129753983254668) (lf 119858981978166) (lf 129753983254668) (lf 129753983254668)) (node (lf 130305886822541) (lf 137998775877654) (lf 130305886822541) (lf 130305886822541)) (node (lf 17248952559) (lf 891795194289324054) (lf 17248952559) (lf 17248952559))) (node (node (lf 11879456909) (lf 1080992560946429959) (lf 11879456909) (lf 11879456909)) (node (lf 29140413874196) (lf 918844280918343752) (lf 29140413874196) (lf 29140413874196)) (node (lf 52232641372183) (lf 1130534359494672422) (lf 52232641372183) (lf 52232641372183)) (node (lf 17248952513) (lf 891813893100847152) (lf 17248952513) (lf 17248952513))) (node (node (lf 1286173) (lf 8634112140179386712092) (lf 1286173) (lf 1286173)) (node (lf 106115691405471) (lf 119860995244116) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008928926708908190) (lf 999873890375335944) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227973)) (node (node (lf 11611185285) (lf 7527172400960118521908) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 9150666050922397696102) (lf 1630279) (lf 1630279)) (node (lf 16175128777) (lf 693631311247785996) (lf 16175128777) (lf 16175128777)) (lf 1008900883591462956)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981883680853491723) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 1053941275965440052) (lf 15503646887) (lf 15503646887)) (node (lf 48933166964745) (lf 1130500272620437512) (lf 48933166964745) (lf 48933166964745)) (node (lf 60480320782378) (lf 792716001010696212) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 95118293082253) (lf 1026937269984591883) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 8043699252721969889338) (lf 1450033) (lf 1450033)) (node (lf 14966972615) (lf 1130500273828397082) (lf 14966972615) (lf 14966972615)) (node (lf 2023603) (lf 855768595756744730) (lf 2023603) (lf 2023603))) (node (node (lf 46732801187861) (lf 8855247889082935050268) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 119860189937736) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901717) (lf 138001461477438) (lf 8120901717) (lf 8120901717)) (node (lf 3260685) (lf 7969876249829001691198) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 8043618180232095678508) (lf 4228112411) (lf 4228112411)) (node (lf 106115624272048) (lf 1053967664244621398) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789635) (lf 909801896485847048) (lf 15369789635) (lf 15369789635)) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 981884783653765174) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1515685) (lf 126455917625396) (lf 1515685) (lf 1515685)) (node (lf 58829174317131) (lf 137998104789004) (lf 58829174317131) (lf 58829174317131)) (node (lf 15906676941) (lf 108856349032468) (lf 15906676941) (lf 15906676941))) (node (node (lf 81605370723245044590002182) (lf 136348502523990) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879686289) (lf 8855473085556978401338) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 16845832224) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 972885277557686304) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972877321) (lf 105563585773596) (lf 5972877321) (lf 5972877321)) (node (lf 136902151184565) (lf 9150539935839179931724) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232909905995) (lf 1130534361105285182) (lf 52232909905995) (lf 52232909905995)) (lf 3293467)) (node (node (lf 4362346513) (lf 981879282807259180) (lf 4362346513) (lf 4362346513)) (node (lf 15235342531) (lf 8855473103149164445786) (lf 15235342531) (lf 15235342531)) (node (lf 1892455) (lf 7231979435594699227144) (lf 1892455) (lf 1892455)) (lf 819740903416971292))) (node (node (node (lf 13221798021) (lf 105562176667712) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 109963377180726) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634004080183119200394) (lf 134701314785300) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411994799) (lf 891820483057057812) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187857) (lf 15033171979) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 8265123235300205346880) (lf 12550840499) (lf 12550840499)) (node (lf 48384216432660) (lf 1130534359360454692) (lf 48384216432660) (lf 48384216432660)) (node (lf 2056411) (lf 882806693175001126) (lf 2056411) (lf 2056411))) (node (node (lf 102815008792731) (lf 1026906483659030556) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 128656551526476) (lf 1564735) (lf 1564735)) (node (lf 53332690034775) (lf 5682227753418909384712) (lf 53332690034775) (lf 53332690034775)) (lf 3260715)) (node (node (lf 1351717) (lf 125355869110316) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 131956428636256) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526599) (lf 76968632680460) (lf 131407143526599) (lf 131407143526599)) (lf 10469212171))) (node (node (node (lf 1138699) (lf 1053952273028038728) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 8855464076158700388406) (lf 3288719399) (lf 3288719399)) (node (lf 1062962225558880396) (lf 137998775959574) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153054011731837104) (lf 909809593067323414) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1543675923) (lf 16643981319) (lf 1543675923) (lf 1543675923)) (node (lf 134152566751396) (lf 954873077937373256) (lf 134152566751396) (lf 134152566751396)) (node (lf 1777753) (lf 138001460477994) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 8781505959779352690736) (lf 3195139) (lf 3195139))) (node (node (lf 18143888187405) (lf 131951865233436) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309471) (lf 8855464092651374805076) (lf 105015911309471) (lf 105015911309471)) (node (lf 6510338137) (lf 675614713715015688) (lf 6510338137) (lf 6510338137)) (lf 3293511)) (node (node (lf 15369281669) (lf 8855337974269622157364) (lf 15369281669) (lf 15369281669)) (node (lf 56630687948871) (lf 131957099724906) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175112393) (lf 76968632778764) (lf 16175112393) (lf 16175112393)) (lf 1080958476085461003)))) (node (node (node (node (lf 1335429) (lf 1053941275965161483) (lf 1335429) (lf 1335429)) (node (lf 11208532105) (lf 8634058110177997701172) (lf 11208532105) (lf 11208532105)) (node (lf 119310502125765) (lf 1103489669972656136) (lf 119310502125765) (lf 119310502125765)) (node (lf 9224444023324234498250) (lf 738675003700232212) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 112710479093893) (lf 1117009264881107028) (lf 112710479093893) (lf 112710479093893)) (node (lf 11215908654132681342992) (lf 116560715481146) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510207053) (lf 1130512368456482842) (lf 6510207053) (lf 6510207053)) (node (lf 1859795) (lf 891813891624452122) (lf 1859795) (lf 1859795))) (node (node (lf 5838921751) (lf 8043600157037493141532) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925158) (lf 8634103157169387765832) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901705) (lf 138002266783818) (lf 8120901705) (lf 8120901705)) (node (lf 3211535) (lf 8781560015069509140550) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 105564659515436) (lf 6375858207) (lf 6375858207)) (node (lf 140750441873584) (lf 1117019159478976598) (lf 140750441873584) (lf 140750441873584)) (node (lf 15772442819) (lf 7969732104954111623176) (lf 15772442819) (lf 15772442819)) (lf 3187075))) (node (node (node (lf 2483101701) (lf 1116992772206690358) (lf 2483101701) (lf 2483101701)) (node (lf 1450121) (lf 131953475846196) (lf 1450121) (lf 1450121)) (node (lf 99739700883462732043010058) (lf 134702523580428) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1957999) (lf 101166210138132) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 1138774) (lf 1433745) (lf 1433745)) (node (lf 132503030833297) (lf 128655343566906) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698586323) (lf 138002265882656) (lf 14698586323) (lf 14698586323)) (node (lf 16577781943) (lf 999907975236206624) (lf 16577781943) (lf 16577781943))) (node (node (lf 5972959241) (lf 8855337961075482624028) (lf 5972959241) (lf 5972959241)) (node (lf 1531963) (lf 119860458373196) (lf 1531963) (lf 1531963)) (node (lf 51683154083914) (lf 1130525565414785092) (lf 51683154083914) (lf 51683154083914)) (lf 3195173)) (node (node (lf 2885984291) (lf 1116987273641639980) (lf 2885984291) (lf 2885984291)) (node (lf 55530505150531) (lf 131956025983066) (lf 55530505150531) (lf 55530505150531)) (node (lf 65428391780423) (lf 7305793433487435923464) (lf 65428391780423) (lf 65428391780423)) (lf 954848891969896476))) (node (node (node (lf 188423) (lf 12886007872) (lf 188423) (lf 188423)) (node (lf 24741830492172) (lf 8634031089679745056822) (lf 24741830492172) (lf 24741830492172)) (node (lf 1679437) (lf 16443179028) (lf 1679437) (lf 1679437)) (node (lf 1080995317913600174) (lf 693636808805924886) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 139277) (lf 1117018060974129252) (lf 139277) (lf 139277)) (node (lf 12282388643) (lf 123158187999296) (lf 12282388643) (lf 12282388643)) (node (lf 134154714497220) (lf 138001058676774) (lf 134154714497220) (lf 134154714497220)) (node (lf 2105589) (lf 999900283486847014) (lf 2105589) (lf 2105589))) (node (node (lf 120409073885339) (lf 119857237147676) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576148527) (lf 1008922871206690900) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913153249393756454942) (lf 74768938336264) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3244337)) (node (node (lf 10773132750418740527108) (lf 9150666019036560490540) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 117111747289221) (lf 126459138850916) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805726941351) (lf 882782497342128140) (lf 135805726941351) (lf 135805726941351)) (lf 900814492534374444))) (node (node (node (lf 614411) (lf 13422878792) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 9150639002936354357302) (lf 4228243499) (lf 4228243499)) (node (lf 647239) (lf 1130507970141470742) (lf 647239) (lf 647239)) (node (lf 811091) (lf 891813891356016662) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 6641602571436743295004) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 8855392028460266979400) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973401685) (lf 138003205521450) (lf 5973401685) (lf 5973401685)) (node (lf 3285391) (lf 909834889216999492) (lf 3285391) (lf 3285391))) (node (node (lf 17594132365324) (lf 8412526040109193527340) (lf 17594132365324) (lf 17594132365324)) (node (lf 864796144299262110) (lf 126458065109076) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 141302345490649) (lf 7305586267904576503816) (lf 141302345490649) (lf 141302345490649)) (lf 3244363)) (node (node (lf 125906229436549) (lf 8412634130898297126964) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007486189767) (lf 134699301371912) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876169) (lf 828752500785184780) (lf 1876169) (lf 1876169)) (lf 11543085067))))) (node (node (node (node (node (lf 155653) (lf 900818890580885556) (lf 155653) (lf 155653)) (node (lf 10846928735012479320070) (lf 8412670159695316156468) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1035941177349128326) (lf 1103472077786349576) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664420122824) (lf 909828289194442764) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 42333143965709) (lf 1053954470104891403) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702695) (lf 7379562422871689527354) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 1130525562327777302) (lf 7449731147) (lf 7449731147)) (node (lf 2056437) (lf 8781532967083465801750) (lf 2056437) (lf 2056437))) (node (node (lf 29139004465171) (lf 8855211860285916020764) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091751) (lf 1053952271081717832) (lf 105015777091751) (lf 105015777091751)) (node (lf 5973401673) (lf 1130507971886301232) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 972886383511928902) (lf 3211529) (lf 3211529))) (node (node (lf 1286284) (lf 7379517379178834346028) (lf 1286284) (lf 1286284)) (node (lf 4362584112) (lf 136353669906516) (lf 4362584112) (lf 4362584112)) (node (lf 17181712600) (lf 828747002958528520) (lf 17181712600) (lf 17181712600)) (lf 3342673))) (node (node (node (lf 1597575) (lf 12080701492) (lf 1597575) (lf 1597575)) (node (lf 12416508041) (lf 9150593965840568942644) (lf 12416508041) (lf 12416508041)) (node (lf 13490512009) (lf 1130522262853320712) (lf 13490512009) (lf 13490512009)) (node (lf 16175177963) (lf 891797393312530452) (lf 16175177963) (lf 16175177963))) (node (node (lf 7527046280383705464964) (lf 119856096297046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702701) (lf 8634058113476532584506) (lf 11879702701) (lf 11879702701)) (node (lf 7584096333) (lf 137999715434528) (lf 7584096333) (lf 7584096333)) (node (lf 2007269) (lf 130849266024480) (lf 2007269) (lf 2007269))) (node (node (lf 100066162565254) (lf 8043618171436002656284) (lf 100066162565254) (lf 100066162565254)) (node (lf 106115288719541) (lf 9150639012831959007304) (lf 106115288719541) (lf 106115288719541)) (node (lf 1117015867454554312) (lf 138004682702958) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3227927)) (node (node (lf 14966579351) (lf 9150503889449974857772) (lf 14966579351) (lf 14966579351)) (node (lf 6644359235) (lf 16107044950) (lf 6644359235) (lf 6644359235)) (node (lf 6778798116) (lf 7969786148149640167432) (lf 6778798116) (lf 6778798116)) (lf 136348502523915))) (node (node (node (lf 2483200005) (lf 981886982677020730) (lf 2483200005) (lf 2483200005)) (node (lf 58827831894059) (lf 102266795671606) (lf 58827831894059) (lf 58827831894059)) (node (lf 129206509478091) (lf 1130525561656688652) (lf 129206509478091) (lf 129206509478091)) (node (lf 13503521126143666798638) (lf 107764488110100) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1302663) (lf 14630871130) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 8265060184905422045248) (lf 1466419) (lf 1466419)) (node (lf 981901281160872082) (lf 134702523777060) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 991320) (lf 972878685588357156) (lf 991320) (lf 991320))) (node (node (lf 50031738724379) (lf 112160655638556) (lf 50031738724379) (lf 50031738724379)) (node (lf 34088820293658) (lf 8486529206778466173004) (lf 34088820293658) (lf 34088820293658)) (node (lf 122610245001371) (lf 1130525565549002822) (lf 122610245001371) (lf 122610245001371)) (lf 3227943)) (node (node (lf 6644129827) (lf 8486511174787770613804) (lf 6644129827) (lf 6644129827)) (node (lf 55531042086981) (lf 9150612004428334268512) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911075) (lf 8781559980984648679432) (lf 16040911075) (lf 16040911075)) (lf 981870490002604060))) (node (node (node (lf 1368199) (lf 109960223178824) (lf 1368199) (lf 1368199)) (node (lf 96768634421388) (lf 1026920777310191670) (lf 96768634421388) (lf 96768634421388)) (node (lf 130305886871749) (lf 138004682096660) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584202800) (lf 792716001010778134) (lf 7584202800) (lf 7584202800))) (node (node (lf 270353) (lf 1053968763756265479) (lf 270353) (lf 270353)) (node (lf 1482805) (lf 128655746220096) (lf 1482805) (lf 1482805)) (node (lf 52232641470535) (lf 1103503965637296166) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249018081) (lf 118759604551722) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618172539944263818) (lf 8855464061865049227292) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 11732412989545260630046) (lf 8486484175180238897236) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123160269373646) (lf 891787497707831304) (lf 123160269373646) (lf 123160269373646)) (lf 3244351)) (node (node (lf 125905692565667) (lf 100067638165556) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670170696942895236) (lf 136354743648356) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711999717) (lf 1071933684510261260) (lf 16711999717) (lf 16711999717)) (lf 94567060389932)))) (node (node (node (node (lf 286739) (lf 954862082686615563) (lf 286739) (lf 286739)) (node (lf 11745419427) (lf 9150539922645040398388) (lf 11745419427) (lf 11745419427)) (node (lf 40136939708425) (lf 134699301552136) (lf 40136939708425) (lf 40136939708425)) (node (lf 58830516477995) (lf 693636807732150292) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000833945388945089052676) (lf 116557561380948) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 900822185827434554) (lf 16040452263) (lf 16040452263)) (node (lf 13893198023) (lf 1130493676758532122) (lf 13893198023) (lf 13893198023)) (node (lf 2056439) (lf 84665214173210) (lf 2056439) (lf 2056439))) (node (node (lf 5704425477) (lf 8412526031313100505116) (lf 5704425477) (lf 5704425477)) (node (lf 105015642841239) (lf 8412697192288196706376) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288981) (lf 1130525564072607792) (lf 6510288981) (lf 6510288981)) (node (lf 3178765) (lf 999917876880851032) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 9150404810258172526636) (lf 4228128799) (lf 4228128799)) (node (lf 106115691389105) (lf 1053965465221333078) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 101164196823048) (lf 7181492323) (lf 7181492323)) (lf 3342687))) (node (node (node (lf 1335443) (lf 918834388870463542) (lf 1335443) (lf 1335443)) (node (lf 11879620745) (lf 125356405981236) (lf 11879620745) (lf 11879620745)) (node (lf 14564270217) (lf 134699569807372) (lf 14564270217) (lf 14564270217)) (node (lf 16175177957) (lf 12348293140) (lf 16175177957) (lf 16175177957))) (node (node (lf 253959) (lf 126452897726550) (lf 253959) (lf 253959)) (node (lf 16174686383) (lf 123157785346106) (lf 16174686383) (lf 16174686383)) (node (lf 12396716463577138528272) (lf 134701985955872) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 8121147479) (lf 122058139484192) (lf 8121147479) (lf 8121147479))) (node (node (lf 5972877333) (lf 7379562406379015110684) (lf 5972877333) (lf 5972877333)) (node (lf 136902151184567) (lf 136352864600136) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354476007624) (lf 1130514569895690302) (lf 136354476007624) (lf 136354476007624)) (lf 3162395)) (node (node (lf 4362346525) (lf 8634031084182186917932) (lf 4362346525) (lf 4362346525)) (node (lf 15235326147) (lf 8634103167064992415834) (lf 15235326147) (lf 15235326147)) (node (lf 15906676933) (lf 972878683709308936) (lf 15906676933) (lf 15906676933)) (lf 810733703893778460))) (node (node (node (lf 13221568645) (lf 12483387450) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267569981440010) (lf 8043681236124437119030) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129207314800843) (lf 16844587028) (lf 129207314800843) (lf 129207314800843)) (node (lf 132507192090831) (lf 130854232637460) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695903) (lf 1117015861950873696) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 8634031095177303195712) (lf 3959873587) (lf 3959873587)) (node (lf 48384216547396) (lf 1130512369127571492) (lf 48384216547396) (lf 48384216547396)) (node (lf 16711884985) (lf 101166210170918) (lf 16711884985) (lf 16711884985))) (node (node (lf 85232590957989897477251082) (lf 9150539909450900865052) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 137451705688218) (lf 126457528238156) (lf 137451705688218) (lf 137451705688218)) (node (lf 1126020317460381850) (lf 1130534363252768862) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3162411)) (node (node (lf 12013854883) (lf 123156845821996) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311491) (lf 9150639026026098540640) (lf 125907840311491) (lf 125907840311491)) (node (lf 16040911015) (lf 76967961591820) (lf 16040911015) (lf 16040911015)) (lf 1116978478555529244))) (node (node (node (lf 9731907717) (lf 1026930675263766600) (lf 9731907717) (lf 9731907717)) (node (lf 1062946280693858444) (lf 8855446061760190873654) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 129756131049668) (lf 1130493676490096662) (lf 129756131049668) (lf 129756131049668)) (node (lf 16175194289) (lf 972859988789952534) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456905) (lf 1080992560946429963) (lf 11879456905) (lf 11879456905)) (node (lf 3557064724) (lf 8486421118188385828936) (lf 3557064724) (lf 3557064724)) (node (lf 65426780905495) (lf 138000520839210) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248821441) (lf 972878686393663536) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143888236565) (lf 9150638988642703196188) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372719) (lf 8634085149367948017748) (lf 106115691372719) (lf 106115691372719)) (node (lf 123160269275294) (lf 675614713043927048) (lf 123160269275294) (lf 123160269275294)) (lf 3162439)) (node (node (lf 15369347237) (lf 900818887292551220) (lf 15369347237) (lf 15369347237)) (node (lf 56630151028807) (lf 131956831289446) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974503) (lf 828747003226963980) (lf 1974503) (lf 1974503)) (lf 1008900880973791243)))) (node (node (node (node (lf 1106053) (lf 1008905281637974068) (lf 1106053) (lf 1106053)) (node (lf 8486322024707295297670) (lf 1080962874132316212) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5973286981) (lf 134702523547656) (lf 5973286981) (lf 5973286981)) (node (lf 58830449360938) (lf 101165136265236) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 112710479126669) (lf 1035944471588290644) (lf 112710479126669) (lf 112710479126669)) (node (lf 62126769446959) (lf 112162668904506) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714439) (lf 138001058578458) (lf 16040714439) (lf 16040714439)) (node (lf 2056419) (lf 891797393312579610) (lf 2056419) (lf 2056419))) (node (node (lf 1237015) (lf 9150395794262824747036) (lf 1237015) (lf 1237015)) (node (lf 135802505322647) (lf 8412724213885960978504) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526963769417) (lf 134703329247300) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 7969885257028256448574) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 9150422824656682041388) (lf 6375596059) (lf 6375596059)) (node (lf 1153027620231119024) (lf 1080989262411497558) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15369789603) (lf 972852292208558088) (lf 15369789603) (lf 15369789603)) (lf 3309935))) (node (node (node (lf 1089541) (lf 1008906381418037302) (lf 1089541) (lf 1089541)) (node (lf 1351817) (lf 9150639001836842729524) (lf 1351817) (lf 1351817)) (node (lf 58829979623499) (lf 1130494775330652172) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676909) (lf 118753161642004) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187979) (lf 136348770959446) (lf 1187979) (lf 1187979)) (node (lf 16174686381) (lf 126456320278586) (lf 16174686381) (lf 16174686381)) (node (lf 5839167571) (lf 138001460477984) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 999906875724562464) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214764553) (lf 7822320292945868685340) (lf 2214764553) (lf 2214764553)) (node (lf 16711622837) (lf 116561923440716) (lf 16711622837) (lf 16711622837)) (node (lf 52232909905947) (lf 1103490773510832196) (lf 52232909905947) (lf 52232909905947)) (lf 3326235)) (node (node (lf 6510092321) (lf 1026915279752052780) (lf 6510092321) (lf 6510092321)) (node (lf 14161633475) (lf 126458467762266) (lf 14161633475) (lf 14161633475)) (node (lf 61029808365639) (lf 7305766411889671651336) (lf 61029808365639) (lf 61029808365639)) (lf 837755301926486044))) (node (node (node (lf 882795696314450053) (lf 1026926277217255488) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 24741897609229) (lf 112162400469046) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478226456714) (lf 16844668948) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1080995317913796814) (lf 972886377069330452) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1140957193) (lf 15033524320) (lf 1140957193) (lf 1140957193)) (node (lf 12148170915) (lf 8634058116775067467840) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530437) (lf 137999849701414) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056379) (lf 891813892429758502) (lf 2056379) (lf 2056379))) (node (node (lf 120407194837147) (lf 1053928081825906716) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244535) (lf 9150666036628746534988) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034767) (lf 630578716770140168) (lf 53332690034767) (lf 53332690034767)) (lf 3309867)) (node (node (lf 55528894341157) (lf 126455380754476) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377215173) (lf 136354475212896) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526567) (lf 792710503452540940) (lf 131407143526567) (lf 131407143526567)) (lf 10470121500))) (node (node (node (lf 106507) (lf 1080973870792310856) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 9150611981338590085174) (lf 4228259887) (lf 4228259887)) (node (lf 129756131000460) (lf 1130500273559961622) (lf 129756131000460) (lf 129756131000460)) (node (lf 974947) (lf 972859988790034454) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 16644104312) (lf 1812111379) (lf 1812111379)) (node (lf 134152768102564) (lf 8265096218100487585864) (lf 134152768102564) (lf 134152768102564)) (node (lf 53332287348821) (lf 138001863180330) (lf 53332287348821) (lf 53332287348821)) (node (lf 3219847) (lf 882809992917844030) (lf 3219847) (lf 3219847))) (node (node (lf 17594132414484) (lf 136349911810076) (lf 17594132414484) (lf 17594132414484)) (node (lf 7084410014100092207262) (lf 9150611997831264501844) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6510338081) (lf 6493929528659879837704) (lf 6510338081) (lf 6510338081)) (lf 3342663)) (node (node (lf 99517413499013) (lf 9150485879449511854132) (lf 99517413499013) (lf 99517413499013)) (node (lf 98530627489893313900199942) (lf 136355146301546) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974501) (lf 101164465258508) (lf 1974501) (lf 1974501)) (lf 1116987274648551468)))) (node (node (node (node (lf 1597573) (lf 1080962874132037643) (lf 1597573) (lf 1597573)) (node (lf 1368229) (lf 9150566944242804670516) (lf 1368229) (lf 1368229)) (node (lf 13490512069) (lf 1103490769484300296) (lf 13490512069) (lf 13490512069)) (node (lf 1126030764565946594) (lf 84665214124052) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 112711552835717) (lf 1117009263874179083) (lf 112711552835717) (lf 112711552835717)) (node (lf 11216124835161333678124) (lf 981886979388653626) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 7583948873) (lf 1130514567479771162) (lf 7583948873) (lf 7583948873)) (node (lf 1859763) (lf 999900282681540634) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546408279781031942) (lf 8412535038512355262492) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 125357748158536) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123709622493385) (lf 134704671424600) (lf 123709622493385) (lf 123709622493385)) (node (lf 3244303) (lf 8191327255104513048646) (lf 3244303) (lf 3244303))) (node (node (lf 10671579287) (lf 900814489246040108) (lf 10671579287) (lf 10671579287)) (node (lf 1597507) (lf 15435874390) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 747672307753074696) (lf 15772442787) (lf 15772442787)) (lf 3219847))) (node (node (node (lf 4630585349) (lf 1116992772475125814) (lf 4630585349) (lf 4630585349)) (node (lf 1515657) (lf 136351522422836) (lf 1515657) (lf 1515657)) (node (lf 99740291179273090748661770) (lf 1130507969470382092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929895) (lf 1071947978161569812) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695889) (lf 1008926169741606923) (lf 1695889) (lf 1695889)) (node (lf 12953460881) (lf 9150666026733141884986) (lf 12953460881) (lf 12953460881)) (node (lf 14295916739) (lf 138003608223776) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 999917870841004064) (lf 2039929) (lf 2039929))) (node (node (lf 48380659286036) (lf 9150485866255372320796) (lf 48380659286036) (lf 48380659286036)) (node (lf 34638576115739) (lf 8412724216084984234060) (lf 34638576115739) (lf 34638576115739)) (node (lf 51683154083866) (lf 1130534361507938372) (lf 51683154083866) (lf 51683154083866)) (lf 3227941)) (node (node (lf 2886000675) (lf 11543429164) (lf 2886000675) (lf 2886000675)) (node (lf 55531042021443) (lf 136354072559706) (lf 55531042021443) (lf 55531042021443)) (node (lf 65428391780391) (lf 7969876220142187741192) (lf 65428391780391) (lf 65428391780391)) (lf 954848888546885643))) (node (node (node (lf 319495) (lf 12885426187) (lf 319495) (lf 319495)) (node (lf 26391299260428) (lf 9150539923744552026166) (lf 26391299260428) (lf 26391299260428)) (node (lf 5167996997) (lf 16845832212) (lf 5167996997) (lf 5167996997)) (node (lf 1080995317645164718) (lf 828747003898052630) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 2214731785) (lf 1117018061242564708) (lf 2214731785) (lf 2214731785)) (node (lf 12282388627) (lf 9150611986836148224064) (lf 12282388627) (lf 12282388627)) (node (lf 134154915848388) (lf 1103486373450989606) (lf 134154915848388) (lf 134154915848388)) (node (lf 2105581) (lf 1071957877524906022) (lf 2105581) (lf 2105581))) (node (node (lf 120409073901723) (lf 8634085118581622439964) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576148511) (lf 1035944469373567060) (lf 34638576148511) (lf 34638576148511)) (node (lf 12913153249393488019486) (lf 747672307484491784) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3260721)) (node (node (lf 10773348923200854310916) (lf 131952938975276) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311429) (lf 9150639028225121796196) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143297191) (lf 891789696731086860) (lf 131407143297191) (lf 131407143297191)) (lf 918828891043889196))) (node (node (node (lf 1155211) (lf 13422911560) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 128655075131446) (lf 7449468971) (lf 7449468971)) (node (lf 778319) (lf 1130511268676403222) (lf 778319) (lf 778319)) (node (lf 811059) (lf 972878684648833046) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 7527046286976412385308) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 9150539933640156676168) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 138003608223786) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293443) (lf 972885284000301124) (lf 3293443) (lf 3293443))) (node (node (lf 10537353356) (lf 8633886968994110799916) (lf 10537353356) (lf 10537353356)) (node (lf 864796144030826654) (lf 9150639019429028773972) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140752589668568) (lf 7969669054559328321544) (lf 140752589668568) (lf 140752589668568)) (lf 3342667)) (node (node (lf 8412526040113556504708) (lf 8633995059783214399540) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 927851487757353094) (lf 137997836255240) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16712081609) (lf 828753600296828940) (lf 16712081609) (lf 16712081609)) (lf 11543863340))))) (node (node (node (node (node (lf 286725) (lf 900818886352863243) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 8486457135990288580660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1646665) (lf 1130493675550572552) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 972878683977744396) (lf 1925227) (lf 1925227))) (node (node (lf 42333143932933) (lf 1117004866834595916) (lf 42333143932933) (lf 42333143932933)) (node (lf 12819243183) (lf 8043645209526441345082) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 1103512760656707606) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 7969885235038023893014) (lf 2007267) (lf 2007267))) (node (node (lf 46732801122323) (lf 9150359765465805717532) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091735) (lf 1080973869248593992) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120901719) (lf 1103490772168654896) (lf 8120901719) (lf 8120901719)) (node (lf 3227913) (lf 999907981276201030) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 8043600165833586163756) (lf 1302559) (lf 1302559)) (node (lf 4362584096) (lf 1053962166686400598) (lf 4362584096) (lf 4362584096)) (node (lf 6913040483) (lf 738665108095631368) (lf 6913040483) (lf 6913040483)) (lf 3162463))) (node (node (node (lf 1204363) (lf 12080021515) (lf 1204363) (lf 1204363)) (node (lf 1515687) (lf 123157382692916) (lf 1515687) (lf 1515687)) (node (lf 14564270277) (lf 1130525561388253192) (lf 14564270277) (lf 14564270277)) (node (lf 15906726117) (lf 909811792090447892) (lf 15906726117) (lf 15906726117))) (node (node (lf 7527046286980976582794) (lf 123154362794070) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 106114751783085) (lf 8855419042361449857082) (lf 106114751783085) (lf 106114751783085)) (node (lf 7584096329) (lf 134701314785312) (lf 7584096329) (lf 7584096329)) (node (lf 2007253) (lf 101166881308704) (lf 2007253) (lf 2007253))) (node (node (lf 819742003734659206) (lf 8855274910680699322396) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416639157) (lf 128656283091016) (lf 12416639157) (lf 12416639157)) (node (lf 123159866671304) (lf 1130511271360757822) (lf 123159866671304) (lf 123159866671304)) (lf 3277079)) (node (node (lf 14966841503) (lf 112161729380396) (lf 14966841503) (lf 14966841503)) (node (lf 13356277955) (lf 16643981398) (lf 13356277955) (lf 13356277955)) (node (lf 55531914428452) (lf 882806691161735176) (lf 55531914428452) (lf 55531914428452)) (lf 1105931))) (node (node (node (lf 4630683653) (lf 1035930177937129530) (lf 4630683653) (lf 4630683653)) (node (lf 90067113590792198824411146) (lf 7379562420672666271798) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 1130534357749841932) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503521126143398363182) (lf 108863999754260) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1433735) (lf 1026943867054456843) (lf 1433735) (lf 1433735)) (node (lf 3691421747) (lf 9150503900445091135552) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 138001058660388) (lf 1744981) (lf 1744981)) (node (lf 16712130777) (lf 999900283352629284) (lf 16712130777) (lf 16712130777))) (node (node (lf 50031738740763) (lf 8412670146501176623132) (lf 50031738740763) (lf 50031738740763)) (node (lf 32438948806682) (lf 8634103159368411021388) (lf 32438948806682) (lf 32438948806682)) (node (lf 1126021967331868874) (lf 1130534361642156102) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3260711)) (node (node (lf 11208532131) (lf 8634085127377715462188) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 125359358771296) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007367) (lf 8191327221019652587528) (lf 15504007367) (lf 15504007367)) (lf 1008892087498440732))) (node (node (node (lf 1630343) (lf 109956934729739) (lf 1630343) (lf 1630343)) (node (lf 129754184655012) (lf 12214517814) (lf 129754184655012) (lf 129754184655012)) (node (lf 112713566560397) (lf 1130488178931875862) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175194349) (lf 101165136347158) (lf 16175194349) (lf 16175194349))) (node (node (lf 401425) (lf 1117019160485757030) (lf 401425) (lf 401425)) (node (lf 3557179428) (lf 131954281152576) (lf 3557179428) (lf 3557179428)) (node (lf 47834326425623) (lf 1130525563401519142) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249018049) (lf 122058139484202) (lf 17249018049) (lf 17249018049))) (node (node (lf 8043618171440365453450) (lf 9150611967044938924060) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405495) (lf 8855419056655101018196) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008928926708908190) (lf 909801896485748744) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277119)) (node (node (lf 125906229436579) (lf 9150449850652492824628) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 8855491124144743727206) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 5682272791614206427148) (lf 1892581) (lf 1892581)) (lf 94567328825388)))) (node (node (node (node (lf 548883) (lf 954862086377865268) (lf 548883) (lf 548883)) (node (lf 12282290339) (lf 116560312827956) (lf 12282290339) (lf 12282290339)) (node (lf 5973286983) (lf 137997836435464) (lf 5973286983) (lf 5973286983)) (node (lf 60480320979018) (lf 82465519747092) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 81000834017446539126980612) (lf 981901273039798283) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583343) (lf 8043681238323460374586) (lf 16040583343) (lf 16040583343)) (node (lf 14966972619) (lf 1130494776270176282) (lf 14966972619) (lf 14966972619)) (node (lf 2023651) (lf 792718200034033690) (lf 2023651) (lf 2023651))) (node (node (lf 5704687637) (lf 8486313007608072929308) (lf 5704687637) (lf 5704687637)) (node (lf 100617327796375) (lf 8855419050058031251528) (lf 100617327796375) (lf 100617327796375)) (node (lf 66526426865737) (lf 1130534360165761072) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195149) (lf 1071975470918910040) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 100067101294636) (lf 6375612447) (lf 6375612447)) (node (lf 141300197744825) (lf 1117015860944044118) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504023779) (lf 882780298318970888) (lf 15504023779) (lf 15504023779)) (lf 3211631))) (node (node (node (lf 1597587) (lf 954863185889493046) (lf 1597587) (lf 1597587)) (node (lf 1450149) (lf 8855473082258443518004) (lf 1450149) (lf 1450149)) (node (lf 972888033719779464) (lf 137998104690700) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175177933) (lf 104457765650452) (lf 16175177933) (lf 16175177933))) (node (node (lf 385055) (lf 128649974693899) (lf 385055) (lf 385055)) (node (lf 132504104607919) (lf 125356808634426) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396716473472877428752) (lf 138000520839200) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 8121147447) (lf 882809985133166624) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214780937) (lf 864776896133988380) (lf 2214780937) (lf 2214780937)) (node (lf 16711622839) (lf 8486457149184428113996) (lf 16711622839) (lf 16711622839)) (node (lf 1117015867454554312) (lf 1130522266477199422) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3195163)) (node (node (lf 6509830173) (lf 9150539918246993887276) (lf 6509830173) (lf 6509830173)) (node (lf 13624729795) (lf 125358956118106) (lf 13624729795) (lf 13624729795)) (node (lf 15369543845) (lf 999900281473581064) (lf 15369543845) (lf 15369543845)) (lf 810733698323546123))) (node (node (node (lf 11074117765) (lf 900825487650652224) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 8412616117599299239990) (lf 1417261) (lf 1417261)) (node (lf 129207314768067) (lf 134701180551188) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090799) (lf 882809985133166612) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695919) (lf 15033171975) (lf 1695919) (lf 1695919)) (node (lf 92484965266054652776169490) (lf 116561118134336) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48384216547348) (lf 1130514568150859812) (lf 48384216547348) (lf 48384216547348)) (node (lf 9445854497302812229816) (lf 828759099599880230) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85232590957989897410068490) (lf 116558702215196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 137451504287898) (lf 8855491109851092566092) (lf 137451504287898) (lf 137451504287898)) (node (lf 9224371956382669815962) (lf 630578715964833800) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3195179)) (node (node (lf 15235080355) (lf 8634103141776224976940) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 128657893703776) (lf 125908377182403) (lf 125908377182403)) (node (lf 16577781959) (lf 738667307118788620) (lf 16577781959) (lf 16577781959)) (lf 1116978478823964700))) (node (node (node (lf 13490069641) (lf 1026930672914726923) (lf 13490069641) (lf 13490069641)) (node (lf 1433647) (lf 9150593966940080570422) (lf 1433647) (lf 1433647)) (node (lf 112713499443340) (lf 1103473178237517846) (lf 112713499443340) (lf 112713499443340)) (node (lf 141303419363505) (lf 828753600967917590) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 96766755176584) (lf 1117021359777448042) (lf 96766755176584) (lf 96766755176584)) (node (lf 1098979476296319140) (lf 9150503904843137646664) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 4353854988144777773078) (lf 16443179050) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 1157561459784024256) (lf 999900284157935664) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 18143888236557) (lf 128653330300956) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691372703) (lf 9150593983432754987092) (lf 106115691372703) (lf 106115691372703)) (node (lf 122610177917086) (lf 6051207670890045292552) (lf 122610177917086) (lf 122610177917086)) (lf 3211591)) (node (node (lf 12148056197) (lf 8412616116499787612212) (lf 12148056197) (lf 12148056197)) (node (lf 56630687899719) (lf 136354877866086) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040039) (lf 7010456379322219577356) (lf 2040039) (lf 2040039)) (lf 1053936877918584843)))) (node (node (node (node (lf 1138821) (lf 1008905279020367883) (lf 1138821) (lf 1138821)) (node (lf 11879637157) (lf 1116991671688151092) (lf 11879637157) (lf 11879637157)) (node (lf 4899512329) (lf 138001058430984) (lf 4899512329) (lf 4899512329)) (node (lf 131407546245347) (lf 891795194289242132) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 112711552868493) (lf 1053958870097805396) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446957) (lf 954865381355978810) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040845519) (lf 1130507970409906202) (lf 16040845519) (lf 16040845519)) (node (lf 2056403) (lf 828753601236353050) (lf 2056403) (lf 2056403))) (node (node (lf 3691241495) (lf 98966515908636) (lf 3691241495) (lf 3691241495)) (node (lf 135801968320663) (lf 9150593976835685220424) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510288969) (lf 134703463465030) (lf 6510288969) (lf 6510288969)) (node (lf 3326221) (lf 7969885260326791331908) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 102266124582956) (lf 4228112407) (lf 4228112407)) (node (lf 140750441922744) (lf 1117018059967332438) (lf 140750441922744) (lf 140750441922744)) (node (lf 15772475619) (lf 999873890375434248) (lf 15772475619) (lf 15772475619)) (lf 3342703))) (node (node (node (lf 872488965) (lf 1035927978913873974) (lf 872488965) (lf 872488965)) (node (lf 12416589961) (lf 128654940913716) (lf 12416589961) (lf 12416589961)) (node (lf 58829979639883) (lf 137998104870924) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906480301) (lf 122052099178516) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187975) (lf 1106006) (lf 1187975) (lf 1187975)) (node (lf 106114751766673) (lf 8855491099955487916090) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 134703462531104) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 1071964470836232224) (lf 16712130791) (lf 16712130791))) (node (node (lf 5972959253) (lf 8412616103305648078876) (lf 5972959253) (lf 5972959253)) (node (lf 16711688377) (lf 13690912844) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 1130512371275055172) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 87046201075363972919820304) (lf 1053936877918928940) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8338874188302428700867) (lf 8855491117547673960538) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808365607) (lf 7969849198544423469064) (lf 61029808365607) (lf 61029808365607)) (lf 900805696441352220))) (node (node (node (lf 1105927) (lf 1053947873035026439) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 954863182332723254) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058123378647646346) (lf 134701985955860) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1080995317913796782) (lf 999917870841004052) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 2214731789) (lf 1053967664244621323) (lf 2214731789) (lf 2214731789)) (node (lf 12148170899) (lf 119859653066816) (lf 12148170899) (lf 12148170899)) (node (lf 1098997070630109380) (lf 1130500274633703462) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2105595) (lf 909828290939273254) (lf 2105595) (lf 2105595))) (node (node (lf 102814874558611) (lf 10469687324) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244527) (lf 131955086458956) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690034719) (lf 675614712372822024) (lf 53332690034719) (lf 53332690034719)) (lf 3178801)) (node (node (lf 55528357404677) (lf 9150638997438796218412) (lf 55528357404677) (lf 55528357404677)) (node (lf 117111478853765) (lf 8634112179761805312100) (lf 117111478853765) (lf 117111478853765)) (node (lf 127008828350631) (lf 101164465160204) (lf 127008828350631) (lf 127008828350631)) (lf 810742500255236140))) (node (node (node (lf 221195) (lf 1117002667811340360) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 125356540198966) (lf 7449485359) (lf 7449485359)) (node (lf 1695823) (lf 134702523662358) (lf 1695823) (lf 1695823)) (node (lf 974931) (lf 999881586956910614) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 16643981323) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 8412670170690432434248) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 138001997414442) (lf 48934106603593) (lf 48934106603593)) (node (lf 3252619) (lf 891817192172601406) (lf 3252619) (lf 3252619))) (node (node (lf 17594132414476) (lf 7527082324569524437036) (lf 17594132414476) (lf 17594132414476)) (node (lf 864796144299327662) (lf 125358553464916) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 6510288929) (lf 828744803935240200) (lf 6510288929) (lf 6510288929)) (lf 3162443)) (node (node (lf 125906229502117) (lf 109963242962996) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217785703672605851654) (lf 136355548954736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711983305) (lf 855760899175350284) (lf 16711983305) (lf 16711983305)) (lf 1116987274916986924)))) (node (node (node (node (lf 1138823) (lf 1116991672695062580) (lf 1138823) (lf 1138823)) (node (lf 12416589991) (lf 119858847760436) (lf 12416589991) (lf 12416589991)) (node (lf 110514274869385) (lf 1130512367248523272) (lf 110514274869385) (lf 110514274869385)) (node (lf 1126030764565946570) (lf 792718200033984532) (lf 1126030764565946570) (lf 1126030764565946570))) (node (node (lf 112711552966797) (lf 1117009265149542484) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914795126800) (lf 12482953274) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7584096335) (lf 1130525562596212762) (lf 7584096335) (lf 7584096335)) (node (lf 1728691) (lf 101166075904032) (lf 1728691) (lf 1728691))) (node (node (lf 819742003734659206) (lf 8855256896282189807644) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076626847213796245654) (lf 8855473093253559795784) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930389) (lf 134705074077790) (lf 136904298930389) (lf 136904298930389)) (lf 3260687)) (node (node (lf 12819095707) (lf 8633977040986658373676) (lf 12819095707) (lf 12819095707)) (node (lf 4765294659) (lf 1117021358502264918) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 828753600028393480) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9060401163))) (node (node (node (lf 1409392645) (lf 12214919222) (lf 1409392645) (lf 1409392645)) (node (lf 828759099600830600) (lf 8043618185729653817398) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 99740291233317385855918090) (lf 1103490769752735756) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929871) (lf 12348375060) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302667) (lf 1080983766665396314) (lf 1302667) (lf 1302667)) (node (lf 16174817457) (lf 131953878499386) (lf 16174817457) (lf 16174817457)) (node (lf 14295916691) (lf 138004682096672) (lf 14295916691) (lf 14295916691)) (node (lf 8121139288) (lf 828753601907441700) (lf 8121139288) (lf 8121139288))) (node (node (lf 48380659286024) (lf 109961632350236) (lf 48380659286024) (lf 48380659286024)) (node (lf 34638576050203) (lf 8634085144969901506636) (lf 34638576050203) (lf 34638576050203)) (node (lf 51683154018330) (lf 1103492972668338246) (lf 51683154018330) (lf 51683154018330)) (lf 3309861)) (node (node (lf 3422871587) (lf 8634058105779951190060) (lf 3422871587) (lf 3422871587)) (node (lf 46734412161093) (lf 8486529217773582450784) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808136231) (lf 8781532959386884407304) (lf 61029808136231) (lf 61029808136231)) (lf 954848892238331932))) (node (node (node (lf 581639) (lf 918844284206678088) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 116560447045686) (lf 97318390243469) (lf 97318390243469)) (node (lf 5167996941) (lf 134703462531092) (lf 5167996941) (lf 5167996941)) (node (lf 1076488969238724782) (lf 738672804677025814) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 3288473609) (lf 15301927012) (lf 3288473609) (lf 3288473609)) (node (lf 12550824099) (lf 125357211287616) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 1130507971215212582) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007277) (lf 7969849215037097885734) (lf 2007277) (lf 2007277))) (node (node (lf 120409073868947) (lf 123155772080156) (lf 120409073868947) (lf 120409073868947)) (node (lf 96111964126363120197550110) (lf 1053958868151484500) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913148743045081579550) (lf 792708304429285384) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3309873)) (node (node (lf 11611185315) (lf 136350985551916) (lf 11611185315) (lf 11611185315)) (node (lf 125908377182341) (lf 128658162139236) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805189808295) (lf 909804095509004300) (lf 135805189808295) (lf 135805189808295)) (lf 918828887084204043))) (node (node (node (lf 1269899) (lf 112159246434380) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 9150666024534118629430) (lf 4228243495) (lf 4228243495)) (node (lf 909391) (lf 1130512368188047382) (lf 909391) (lf 909391)) (node (lf 679987) (lf 999900282413105174) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 7822194192156302082076) (lf 12013756563) (lf 12013756563)) (node (lf 65425170161703) (lf 116561655005256) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769431) (lf 138004682096682) (lf 66526963769431) (lf 66526963769431)) (node (lf 3318163) (lf 999906881764573252) (lf 3318163) (lf 3318163))) (node (node (lf 1286298) (lf 8855247897879028072492) (lf 1286298) (lf 1286298)) (node (lf 860289795624386718) (lf 128657088397396) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15101313240) (lf 8191029983444245594120) (lf 15101313240) (lf 15101313240)) (lf 3178833)) (node (node (lf 1368103) (lf 8855355988668131672116) (lf 1368103) (lf 1368103)) (node (lf 8486430125394151096454) (lf 1130485978969063432) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2040049) (lf 101164465340428) (lf 2040049) (lf 2040049)) (lf 819754097556504628))))) (node (node (node (node (node (lf 548869) (lf 918833285130780683) (lf 548869) (lf 548869)) (node (lf 10847144912193109417990) (lf 8634031088580233429044) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4899528773) (lf 1103473177297993736) (lf 4899528773) (lf 4899528773)) (node (lf 61030076801067) (lf 999900281742016524) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 42334217805837) (lf 1117004867103031372) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 8633941019886220738618) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 1130534358420930582) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 8781559988681230073878) (lf 2007251) (lf 2007251))) (node (node (lf 3557007381) (lf 94568469331996) (lf 3557007381) (lf 3557007381)) (node (lf 101717107859607) (lf 1117002666804428872) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332287332425) (lf 1130512369932877872) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 1071965575314260038) (lf 3293449) (lf 3293449))) (node (node (lf 2214846491) (lf 8412535047308448284716) (lf 2214846491) (lf 2214846491)) (node (lf 35738289045536) (lf 1117012562409111638) (lf 35738289045536) (lf 35738289045536)) (node (lf 7181475939) (lf 747672307484590088) (lf 7181475939) (lf 7181475939)) (lf 3277151))) (node (node (node (lf 1335435) (lf 837769595577647158) (lf 1335435) (lf 1335435)) (node (lf 1368201) (lf 8634103146174271488052) (lf 1368201) (lf 1368201)) (node (lf 119310502109321) (lf 1103512759717183496) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906726093) (lf 2818834452) (lf 15906726093) (lf 15906726093))) (node (node (lf 7527046286980775231620) (lf 123151745466379) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030849709) (lf 119859250413626) (lf 132503030849709) (lf 132503030849709)) (node (lf 7583899665) (lf 137999849668640) (lf 7583899665) (lf 7583899665)) (node (lf 2007221) (lf 108863999754272) (lf 2007221) (lf 2007221))) (node (node (lf 2214780949) (lf 9150422815860589019164) (lf 2214780949) (lf 2214780949)) (node (lf 136901614297269) (lf 9150666034429723279432) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354476007636) (lf 1103490773108179006) (lf 136354476007636) (lf 136354476007636)) (lf 3293463)) (node (node (lf 4362346527) (lf 954857684774584364) (lf 4362346527) (lf 4362346527)) (node (lf 13624713411) (lf 8486511200076538052698) (lf 13624713411) (lf 13624713411)) (node (lf 6778552356) (lf 891813890416492552) (lf 6778552356) (lf 6778552356)) (lf 774704900767711243))) (node (node (node (lf 9463472261) (lf 1053944576715079738) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 105565330604086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129206375243971) (lf 137998775795732) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503516619794991923246) (lf 118759604551700) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695879) (lf 1035951068658057312) (lf 1695879) (lf 1695879)) (node (lf 3959857203) (lf 112163071557696) (lf 3959857203) (lf 3959857203)) (node (lf 46734814781461) (lf 1130507971080994852) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249018073) (lf 7969849213937586257956) (lf 17249018073) (lf 17249018073))) (node (node (lf 85231410240267290920763402) (lf 8486457122796149047324) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911276699) (lf 9150611993433217990732) (lf 105015911276699) (lf 105015911276699)) (node (lf 1126021967331868826) (lf 1130525565817438282) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3309863)) (node (node (lf 12013838499) (lf 8855446056262632734764) (lf 12013838499) (lf 12013838499)) (node (lf 112713432342723) (lf 9150621011627589025888) (lf 112713432342723) (lf 112713432342723)) (node (lf 16577847527) (lf 675616911396077580) (lf 16577847527) (lf 16577847527)) (lf 1026906486276390940))) (node (node (node (lf 1122313) (lf 981894678989979720) (lf 1122313) (lf 1122313)) (node (lf 129754184654988) (lf 8634058111277509328950) (lf 129754184654988) (lf 129754184654988)) (node (lf 130305886871693) (lf 134700240994326) (lf 130305886871693) (lf 130305886871693)) (node (lf 132507192107185) (lf 882787994900365334) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9731940489) (lf 15435874315) (lf 9731940489) (lf 9731940489)) (node (lf 3557179412) (lf 136352327729216) (lf 3557179412) (lf 3557179412)) (node (lf 65427317907527) (lf 1103512761730449446) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248952545) (lf 1071965570347876394) (lf 17248952545) (lf 17248952545))) (node (node (lf 8043618172539877081226) (lf 125354795368476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405487) (lf 9150566961834990714964) (lf 106115691405487) (lf 106115691405487)) (node (lf 123160269373598) (lf 972852292208459784) (lf 123160269373598) (lf 123160269373598)) (lf 3350935)) (node (node (lf 12148121765) (lf 105565196386356) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172896167501956) (lf 128658296356966) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16712081639) (lf 693631310576697356) (lf 16712081639) (lf 16712081639)) (lf 981879286095626284)))) (node (node (node (node (lf 548899) (lf 98961818288139) (lf 548899) (lf 548899)) (node (lf 12282355879) (lf 1026919677798563892) (lf 12282355879) (lf 12282355879)) (node (lf 4899528713) (lf 1103478674856214536) (lf 4899528713) (lf 4899528713)) (node (lf 60480320978986) (lf 82466190835732) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 112709673787525) (lf 1008922873824018516) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071961176731410598) (lf 109963645616186) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16040714443) (lf 137999044395034) (lf 16040714443) (lf 16040714443)) (node (lf 2023635) (lf 101165404782618) (lf 2023635) (lf 2023635))) (node (node (lf 29139004465157) (lf 8633886960198017777692) (lf 29139004465157) (lf 29139004465157)) (node (lf 105015642742935) (lf 9150566955237920948296) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973385289) (lf 134702926594110) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 7305793463174249873470) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 7084387488397454164012) (lf 2080595991) (lf 2080595991)) (node (lf 141300197744817) (lf 15033172054) (lf 141300197744817) (lf 141300197744817)) (node (lf 15772459235) (lf 891787497707929608) (lf 15772459235) (lf 15772459235)) (lf 3244399))) (node (node (node (lf 1597603) (lf 100064886964278) (lf 1597603) (lf 1597603)) (node (lf 12416491657) (lf 9150620987438333214772) (lf 12416491657) (lf 12416491657)) (node (lf 1663051) (lf 1130488178260787212) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 107756703186964) (lf 16175177901) (lf 16175177901))) (node (node (lf 647215) (lf 131950455947350) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 8634112156672061128762) (lf 12953460909) (lf 12953460909)) (node (lf 12396716473472877395984) (lf 16443179040) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 7986798679) (lf 972881979022753824) (lf 7986798679) (lf 7986798679))) (node (node (lf 5972959255) (lf 8043645193033766928412) (lf 5972959255) (lf 5972959255)) (node (lf 12953526453) (lf 8634031101774372962380) (lf 12953526453) (lf 12953526453)) (node (lf 1794139) (lf 1130525565012131902) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 53330676293661) (lf 116559775957036) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161600707) (lf 8634112174264247173210) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 1071957875511640072) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 810733704162213916))) (node (node (node (lf 13221601413) (lf 954868683179196480) (lf 13221601413) (lf 13221601413)) (node (lf 26941055131685) (lf 8633977046484216512566) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043708269824413548682) (lf 137999715434516) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407411994831) (lf 972881979022753812) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 7600842271574581133446) (lf 15033491552) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282405043) (lf 12885606464) (lf 12282405043) (lf 12282405043)) (node (lf 46734747664404) (lf 1130525563267301412) (lf 46734747664404) (lf 46734747664404)) (node (lf 2056427) (lf 855785095410728998) (lf 2056427) (lf 2056427))) (node (node (lf 87421711769747) (lf 1008892084881113116) (lf 87421711769747) (lf 87421711769747)) (node (lf 1126004372998078618) (lf 9150639015030982262860) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1826911) (lf 5534653800828964536328) (lf 1826911) (lf 1826911)) (lf 3244331)) (node (node (lf 1017911383462019235) (lf 9150611975841031946284) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 117111747322053) (lf 9150666047623862812768) (lf 117111747322053) (lf 117111747322053)) (node (lf 15503777959) (lf 747674506507747340) (lf 15503777959) (lf 15503777959)) (lf 10470088732))) (node (node (node (lf 900799099506311300) (lf 1035937874518523976) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719403) (lf 123157516910646) (lf 3288719403) (lf 3288719403)) (node (lf 129756131049612) (lf 1130494776001740822) (lf 129756131049612) (lf 129756131049612)) (node (lf 17248952497) (lf 8781397859094644441110) (lf 17248952497) (lf 17248952497))) (node (node (lf 1204243) (lf 16107044875) (lf 1204243) (lf 1204243)) (node (lf 134152768102578) (lf 112163608428616) (lf 134152768102578) (lf 134152768102578)) (node (lf 4353827965996922093590) (lf 16845832234) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3187075) (lf 7969849220534656024624) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 9150666010240467468316) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309487) (lf 123159530176596) (lf 105015911309487) (lf 105015911309487)) (node (lf 1843297) (lf 6124994647185017716744) (lf 1843297) (lf 1843297)) (lf 3227975)) (node (node (lf 15369412773) (lf 8633977045384704884788) (lf 15369412773) (lf 15369412773)) (node (lf 56630687883331) (lf 9150666053121420951658) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892553) (lf 7305604284502109274124) (lf 1892553) (lf 1892553)) (lf 1053936880133685292)))) (node (node (node (node (lf 1204357) (lf 1026919677798285323) (lf 1204357) (lf 1204357)) (node (lf 12416508069) (lf 12080300084) (lf 12416508069) (lf 12416508069)) (node (lf 5973286921) (lf 1130507969201946632) (lf 5973286921) (lf 5973286921)) (node (lf 131407411962059) (lf 972859988789870612) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 95118293049477) (lf 1053958868151468043) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446929) (lf 9150539925943575281722) (lf 62126769446929) (lf 62126769446929)) (node (lf 1071978770998051014) (lf 1130511268944838682) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 2056371) (lf 101165404864538) (lf 2056371) (lf 2056371))) (node (node (lf 5838725143) (lf 7084369465202851627036) (lf 5838725143) (lf 5838725143)) (node (lf 7010591510958326464662) (lf 123158724870216) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967257) (lf 138001998348358) (lf 8120967257) (lf 8120967257)) (node (lf 3162383) (lf 8191327254005001420868) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 9150449846254446313516) (lf 6375596055) (lf 6375596055)) (node (lf 140750441922736) (lf 15301640278) (lf 140750441922736) (lf 140750441922736)) (node (lf 15504007331) (lf 738665108498317320) (lf 15504007331) (lf 15504007331)) (lf 3252619))) (node (node (node (lf 1409359877) (lf 1053942377691824182) (lf 1409359877) (lf 1409359877)) (node (lf 1515697) (lf 9150666023434607001652) (lf 1515697) (lf 1515697)) (node (lf 58829979607107) (lf 1130500272888872972) (lf 58829979607107) (lf 58829979607107)) (node (lf 8855504637150434525356) (lf 101166075904020) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1302673) (lf 704523) (lf 1302673) (lf 1302673)) (node (lf 132504104607917) (lf 9150639005135377612858) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107619411) (lf 138001997414432) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 972886377069330464) (lf 16712130743) (lf 16712130743))) (node (node (lf 5972860937) (lf 8633977032190565351452) (lf 5972860937) (lf 5972860937)) (node (lf 1116998273120780468) (lf 9150566957436944203852) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 50033349713947) (lf 1103500669115629636) (lf 50033349713947) (lf 50033349713947)) (lf 3277089)) (node (node (lf 2617548835) (lf 1080958476085805100) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 128657491050586) (lf 1613893) (lf 1613893)) (node (lf 56631493189671) (lf 8781505937789120135176) (lf 56631493189671) (lf 56631493189671)) (lf 918820090991050763))) (node (node (node (lf 73735) (lf 1116998269764829248) (lf 73735) (lf 73735)) (node (lf 26391299309580) (lf 8486457137089800208438) (lf 26391299309580) (lf 26391299309580)) (node (lf 8634058124478159274122) (lf 138000520839188) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 6051225692985136201750) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3288473613) (lf 1080989262411497483) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 9150593972437638709312) (lf 12550856883) (lf 12550856883)) (node (lf 134154915848402) (lf 134702523793446) (lf 134154915848402) (lf 134154915848402)) (node (lf 2056429) (lf 972878685722574886) (lf 2056429) (lf 2056429))) (node (node (lf 120407060603027) (lf 9150566931048665137180) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244511) (lf 136353133035596) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690001951) (lf 693629111150739464) (lf 53332690001951) (lf 53332690001951)) (lf 3211569)) (node (node (lf 55528894275589) (lf 128654404042796) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377247941) (lf 8855473108646722584676) (lf 125908377247941) (lf 125908377247941)) (node (lf 135805726941383) (lf 855760899175251980) (lf 135805726941383) (lf 135805726941383)) (lf 819749699509993516))) (node (node (node (lf 352267) (lf 1117002666804314123) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 126456051843126) (lf 3154468903) (lf 3154468903)) (node (lf 647243) (lf 138001058545686) (lf 647243) (lf 647243)) (node (lf 974899) (lf 1071939182068580374) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 16644137080) (lf 10403111059) (lf 10403111059)) (node (lf 34638307680295) (lf 8486457146985404858440) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426882133) (lf 138002265882666) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260675) (lf 891820490707484740) (lf 3260675) (lf 3260675))) (node (node (lf 15944663597068) (lf 7822230229749414133804) (lf 15944663597068) (lf 15944663597068)) (node (lf 864796144299327646) (lf 9150621005030519259220) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332622901280) (lf 7231799291609604079624) (lf 53332622901280) (lf 53332622901280)) (lf 3195211)) (node (node (lf 125905692565637) (lf 8265060178308352278580) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768226848774) (lf 1103458883646619656) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2040037) (lf 891789696731185164) (lf 2040037) (lf 2040037)) (lf 11543085063)))) (node (node (node (node (lf 1204359) (lf 1116991672963498036) (lf 1204359) (lf 1204359)) (node (lf 11879637129) (lf 8412724202890844700724) (lf 11879637129) (lf 11879637129)) (node (lf 14564270279) (lf 1130514566271811592) (lf 14564270279) (lf 14564270279)) (node (lf 1126029664987136202) (lf 101165404733460) (lf 1126029664987136202) (lf 1126029664987136202))) (node (node (lf 6346382602072256233604) (lf 14228185172) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494649641645491191824) (lf 8265123232001670463546) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 6510190665) (lf 1130534358689366042) (lf 6510190665) (lf 6510190665)) (node (lf 9224480056518695862450) (lf 101166210138144) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 86871553228934) (lf 100066027552796) (lf 86871553228934) (lf 86871553228934)) (node (lf 9076653869361651826838) (lf 126457259802696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136903762026697) (lf 138003608961118) (lf 136903762026697) (lf 136903762026697)) (lf 3293455)) (node (node (lf 14966579355) (lf 109962706092076) (lf 14966579355) (lf 14966579355)) (node (lf 5033730115) (lf 15704342614) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 7969741112153366380552) (lf 1876069) (lf 1876069)) (lf 126452897726475))) (node (node (node (lf 2483134469) (lf 918836587893719098) (lf 2483134469) (lf 2483134469)) (node (lf 58826892337187) (lf 8264979114614571089974) (lf 58826892337187) (lf 58826892337187)) (node (lf 99740291233317385788735498) (lf 1130512367516958732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 61030076833871) (lf 101166881308692) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1433739) (lf 1117012563415990362) (lf 1433739) (lf 1433739)) (node (lf 132504104607889) (lf 136351925076026) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698569923) (lf 1130494776941264932) (lf 14698569923) (lf 14698569923)) (node (lf 991350) (lf 101166075953188) (lf 991350) (lf 991350))) (node (node (lf 1269787) (lf 8633995046589074866204) (lf 1269787) (lf 1269787)) (node (lf 32439015923739) (lf 9150593979034708475980) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033282596890) (lf 1130514570432561222) (lf 50033282596890) (lf 50033282596890)) (lf 3162407)) (node (node (lf 6644097059) (lf 119858310889516) (lf 6644097059) (lf 6644097059)) (node (lf 55530505183301) (lf 8634103170363527299168) (lf 55530505183301) (lf 55530505183301)) (node (lf 65427854647335) (lf 7969885227341442498568) (lf 65427854647335) (lf 65427854647335)) (lf 85770967367708))) (node (node (node (lf 1122439) (lf 954873081225707592) (lf 1122439) (lf 1122439)) (node (lf 130304007577741) (lf 981884780365398070) (lf 130304007577741) (lf 130304007577741)) (node (lf 5167947789) (lf 134705073340436) (lf 5167947789) (lf 5167947789)) (node (lf 1974385) (lf 747680004065984534) (lf 1974385) (lf 1974385))) (node (node (lf 139273) (lf 15301640203) (lf 139273) (lf 139273)) (node (lf 12550824083) (lf 126456722931776) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 1130512369261789222) (lf 52232775720983) (lf 52232775720983)) (node (lf 140754267570412) (lf 8781505954281794551846) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 6862900449933387776138) (lf 8486529180390187106332) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732417495893935505438) (lf 1117009263874195540) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025195727) (lf 101164196724744) (lf 123710025195727) (lf 123710025195727)) (lf 3326257)) (node (node (lf 12148056227) (lf 7379517383576880857140) (lf 12148056227) (lf 12148056227)) (node (lf 8412670172896167502018) (lf 9150666049822886068324) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9076870067985174806694) (lf 972854491231715340) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 954857684640038923))) (node (node (node (lf 1663115) (lf 112155958018059) (lf 1663115) (lf 1663115)) (node (lf 7449468967) (lf 131953610063926) (lf 7449468967) (lf 7449468967)) (node (lf 5302214727) (lf 1130514567211335702) (lf 5302214727) (lf 5302214727)) (node (lf 64877763379250) (lf 1071957876451164182) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 14161240211) (lf 8412490002516081475612) (lf 14161240211) (lf 14161240211)) (node (lf 65424633159703) (lf 1008916274136924232) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510288983) (lf 134702523875376) (lf 6510288983) (lf 6510288983)) (node (lf 3350935) (lf 1071964475802632260) (lf 3350935) (lf 3350935))) (node (node (lf 10537353356) (lf 9150395803058917769260) (lf 10537353356) (lf 10537353356)) (node (lf 1581121) (lf 9150666041026793046100) (lf 1581121) (lf 1581121)) (node (lf 140752589668568) (lf 8781325793804024987656) (lf 140752589668568) (lf 140752589668568)) (lf 3211601)) (node (node (lf 56628540137507) (lf 9150503893848021368884) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035937878814244998) (lf 1130488177992351752) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1974473) (lf 828759097855049740) (lf 1974473) (lf 1974473)) (lf 837768496066019380))))))
set_option maxRecDepth 524288 in
private def p29764 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6147f54fdf99aa33ac0dd827f00b60bd410187430dea1c6c61b80731fce3f7c7f5c0b11fd303546564fe78da21b3c24184871fcb34247a68d069fbf3f7c7f18c91030e32b27f1c07d1f453f86368856c9fbf31cc0c48cac9fbb32b4608812d18e53f6e7a68d428fef03bc07a87f7191d3f6664c8f4d19353f367e680b09faf182468c4fd581120a643868fd38f361d5a7e8c7231f9f1e5c38d4fa584363e927e6c71f053e1d7637e875c9f973f2464e819718c93f260c7819319053f1e00383f49f8b182463f4fc180ea01dc6474fa585121b543698fc11f493316662824f19dd3f060d08fc118d6328c0968cc5044630127e0c1a11f8232b4639812d1822088c6804fc1845e3efc0d081a5030a093c11280e51f813f0e274811a9f8309ec03b8fc10eaa1bbc38b8c771a3e016424480b09f8309ec330829c9f7f08946774fb98f221cba1bbc6d50da602dc7c6422f8dae0ddc11782650456348c7dbc6d307163eb6181837484573eb41178cd119d206dc02d822b00f63edc3698fbf1a1a0a1467e807704ee3f047dc837d06f20bd41c582030e861e5c3a2871b019e11d40584fb999fa09dc03b805b0da606946a58f9701621c6c37a87431f4e0bd47dc4fc186ee3efc6868cbd0da6036c6148fc103423f0c7dccfb906e93f0e34b868b046a0c727e0c2850da60abc1bc4fbf845e0ddc36b8f7b8522099212ec27100b61b4c0588fa10e360dfc37a83750e860bd4101422f84560ddc12686d304ba33f4686807704de08bc0c281a50342352c6438cbd1f2e016407080b10e361bd43a18f7b19d23e847d5cfa706fe0bd41ba4f7b845e0614115837719fa01dc12e8d0d04de06946a58f970342321c02c8cbd01c202c438b86ef0eaa093414c86d306fe3dec1ba422f84560ddc12e86d50da608bc1448fa586fa0de41818398845f32f4115837704ba34341178c2919fa33a402d826f00ee09343698fab1f4a0dd41bf875a9f4b04b47d2422f845e348a7ddc7990e7d3ed636a86d306fa3ed41bc422b86ee3eec65e86d704d23efc0d08c87025a08aa7dfc3771f760a143698fbe845708ac6144fbf9f720de27dec79b0e593eee36b82669f6f0ddc36b86d3016e02e41bc82b504ce0ddc36980b701720de415a8d0d06fe3e4405d80b3049a1b5436886cf012a039c2298cbd073230a46a48fab0606015c03c8ce904e21d6a7c9c48d0ad91dae3cc876a9f1f11e402e819301621c5c38d86ef0dea1df43b784a90aa20fca7c4c79b0e310dde1bb8d2298c71b543698f8e8ff71b4c368816380fa058a3a2c6970d160184031831d1f250dde3698cbd06ee34341c58375060a321c11a812d18510dde67e8377049e33443a28cbd045e30a463181a10ff5318e369837d060a1fee0968c868fef06747c3474586ee33f41428d0d049e334465e8745045e30a23a2c13318c51c9e0968cbc8df31e443a243778da226fc7d68cfd00ee1b4c36787f70ff626544eb82431f120ddc1bf8fb7019a0a1468686f919790dde369837506ee1b4c67e8f8906f20a241ba8fad0d2e1a2c643831d0e4e0cb479489dc9f131b4436781a5034206746a58c87193e14d46a48f4d1f1235127dbcfb71f730e2c6914fb786fe33f436989950d9e275c12187f71f5a01dc6868fb7034a352c65e8f9701c23e827dbc6d30daa0df47dac32907313e2627489ba8e4f1c9c07780f51f113cfe03f8f3e8e4f0164369837506f20bd41368289023633a439381bb04063ece37e87469f63161c3064faf8e8e02c437e871e9f471b4c3688fa29f5b32f47d5c1850da61b440c38189193e321c7d4c07d1f4502ae05680ab1f4f06ec1014fa586ee321a7d1c0f702cd3e8614c8f9f81623e763aa87990e2d1d6e36886cf01ca0a643aa86ef0e2e02c423b84791f291be636986d101c20a643aa875b0dde1be438b873701623e5c6a585690ade06d40b48f9902c6327a7cdc22d07313e660b58c629f2f1b44367848509023e566a28f4d1a913e4e36980c3018a0df27c8c6d3016e02e41be4f8f817203ac7c6c39906f13e2e27886bc9f133e1c64f4f4b83de3d2a7c3c6d30da23e1603e81669f0712442b64f8193a63dfe35486be9efb14044dd4f7b8606348a1bbc3051a450dd61bb80c906e93de636986cf051a197406583789eef1a941e784d4839b072c0e6869e9eeb0aec1cc4f738d521af27b6c6a71ed93dc614883828d8313f43604f6f896613327b6c2cf05dd3dae0d28379019a15aa7b4c6b70d421b9419586cc9ecf06cc2bb4f6583660e127b1c1af07093d86365858286971b4c1a54f5f9eba1a7a156c2bf055a033a332c6650dbd3d76015802d0b393d6e35984ff1eb304642764f578d261a1436f4f558c620f5c2354f538c4e11242354f5189ea3d3e25984ca9e9b01fc24583ad08ad3d2e353832f05d93d2639f8f478f321d521a6c6d306990fee03283fa8b8b17142e6869e9e8b0b441764f438182031c01841c9838e072434f4f4180ca122c1fd4f3f891a115a79ec495019d3cee23b84ac8f0b1e643c24f398d9e1b4c55c4f378ed63cd63cc877c9e670a1c32d4f31983e14d461245678dd61b7a2b1c5670196158a797c4330a713cb631a86de9e5710cc29f4f298d56141436040ff81fe0582793c6ad0d813c9625d84bd00613c8e360867705c93c86165835306813c7e2a884b70a713c7625084a5167d) (q (ReplayFast.packedGroup 6 0x31fc5f28c1e85ff08ec02d829b045e1d1413a8fa50dae1b54349868b0bbe1bcc2dd8ccb180a039424385bd0ce219842078b1d0dfa18041038be905fe1afa5f2c12d197116ee117874505361bcc2dd85bd17c916ee3a280e5036e3e9434586930bbe016c1178275040a16ec5f2cc1d0f1f04b465b46ef874e11ca2ddc22f090e1cfc37787550b7608bc3a282750dae1b54338866117ca3032379c05b04ea31ac5fe8c7d036e037424385bd040a16ee20786fc85f331bc2dd8ca684bb1d146668f9f045e404c304878f199a32fc24180790e8a09d412e818905f2093c37946f58d9e2b8a379c23119450be60dd805b0da6091c3a5874d0dde1bcc3aa87411f560a6212ec1bb00b609d436986cf04ba02c4127871b0dea1d0c7d382f505f20dd419782e51469404e3c78ccd195204b411d8c0c9f3f038406e823b1801063e0c4818f19111e3e666822f05361d1463886d70d9e18241188c6b04ca1e3a7c8cfd3053933367d2829b1fb932fe7d28cd9045e3e943a28cd30c121b5c367823104ca32fc3c7c24f13ad16ee11d812d181116d667085bd1a7d0a6e3c781a11fc608bc3a282751f4a1b5c36a86d10d9e3f047c885b51fce0a6c6708f4d1fde337c24380e50b7618ec3388ccc8e1b1e6c3864ccd8da61b445dc8abd0482051455acf9f053916ee3a280e5045e19841178fa50d9e1b447a68cdf090e3fbc3a282750dae1b5455a829d0eaa1bbc2dd867117692ad61278cbf0462336214dc22f1f4a06847f1878f0b6a3f9c7c88fc1053518fe1278ccd0462346214dc22f0376016c3a282750da62ad431f82470e961d3437786f30eaa1d047d382f506ea0dfc330829a8c7f08bc31f863b0e8a1b5c36a86d30da219c45dc8abd01ca051412e4ab5845e1d1413a86d70daa1b4c33880e508fa198455a824115792ad60dd805b0da61b443678bb5156a40540a286ef01621d5438d82a10dea0dfc3a18375201f0bd47d34fe78da21b3c6468c9b0b7a3d3464c45b59f2206847f18fc10e8a3e9411786d70daa1b3c30485b5191a3f9c1278c8b0462403c3388bf0a01f1b54367829507322b8a7f3c1a11fc606ec02d82750da61b3c123874b0e9a1bbc37987550e823e9c17a837506fe0a6406e89d7201e2ffa2dac22f1f2206843c78fa50b6a18247f38ce52016337c2dc85b30c12404a2ddc7170e96091c12481b9028a32fc058823301ba30222dac22f1f2218243c785bb0b6a404e80985370cfe0cfc79c50158e2e1d2c05881450495404e36886cf176d3f9e36886cf1fcd3e460d08fe31f821e3c117874504ea3e9436986d10d9e334c647805b0b7a33d47a6900b01ca33dc67d8483032614d405887170e321c6c37786f30dea1d543bb87431f22080c17a837506fe0a84803c63b176d3e4636786d10b7a33d47a68cf709061b5c36a800f087e18ec3388bb88f1f06847f1822f0e8a09d47d286d10d9e401c7a6900b0f1e334c67d8c8f19ee122403c80e500b606848058cfb0da6064c7c880b11f421c6c1bf86f506ea1d0c17a82069f2306848058cfb0a6a064c03c805b1f22404607280b09f23093403c805b0da61c6438d86f30dea1cb43bb8743040e081417a800b001e3e441be8149087202fc0b48459010e029461a500f8dae08cc132500d80ee016c0dd8feb048e40263a08fcf8f361d323c7c22f1f4a1d1480381a10cc21e3a471cfcf0e851e3e8058fe304ea402424186090c821e3c37a874311c63394474c05b1fd5238e36886cf11d217ac471900d175d23a636886cf11d22ed4806cfeb0a6a3232804c07720161b3c3688f4d1fc609d464d8ce11a8e016c7f5848903261d0c37a871b201202c2805c4911fc140260708cb8a00f1b5c7d2868b0d26177c11787450daa19c43308beaa00b061c0b680b10116400e38b87990e15400602780a29fff01ec023809e9ffb011c0c04ffb8906121c69f4fc78ee61bfe05886ff0e411bf639f87470dde1bf438087711f8d3fe637a8bb18e3602c2558c0e504ea1b4c3688fc1191e33d460684870cc22ec455881451fef02c438b871b0dde1bd4380876f1f8f3f1c0344ff58f2e1dba7f9c061060a048a7f8c7470f121dc25f2c6d30d9e2f94558824105393fbe02d805d19bd3fb603b82750da61b44367847d0cc22f945d88ab104820a743aa86ef0e2e1cfc0588feb028a32327f5c1bb04091d163a28fdf9fbe304406d8cac9fbf08ec6804fdd8daa1b4c34b868b063a33061cc83748e8b1d140d08fdc8e8b3e9466a822f1fbe33ac3a280cd1fba06ec13f805b0da21b3c7f18c91198208142de8d071e9a34243048fe11a163f9e29a8bb699833f8c6488fe704fe016c3a186f50e3602c40c98fe11a151d167d28cd5045e330467581bb00f63f7c7f3827f00b61b4c36886cf0d2e1a4c345837906fa0ca417a874506ee0c7410180cf1fc61d0c64886f50e3602c40c98d0b092212342ef8d071a1216f43048aaf028a2eba7f4c5bd07e93f7e03b8cea9fbb340411d8fdc9f47016c7d38cea998308bc7f38fa519aa09fc02d86d3186e01cc6758fdf1fd233047f580b106fa02fc6568187031232447d18c72998306ec039827f00b61b4436787190e361bcc37a874d0e8608142de8d071e9a3424304824704a633041188d009fd33fa461b4fdf9f4a335467581bb186e08bc7f3827f00b60bd410187430dea1c6c7ef8feb80e6) (ReplayFast.packedGroup 6 0x1b4436780df08f602c438b87190e361e643cd87970e021bc439687770e8608142d8865d1a6216f46948f4d1a5614d40a481691e720e6c00383fd080a01a279cc0b7017a015c0088439006600d422c80a118751be683f812d0da60dd417a86f90e4b09dc65446f980ae03d437c8cb9090201d40c2908c8df3061436886cf1e9a32dc274811b19521c9413b86f91f4d044e83f812d022640e434b868b06a20bec19090611e72422c6445091846e347a845c2fb04fa422a847c1bb067a0934122508b80ea423c65b818500ae037c23c908aa11f01d40c280570da21b3c7a68cb9086a423606f908b81621c6c3cb874320d1422636886d320c20d4c55350878da22b521aec33d06b942163798758a10706ec67850818ade158a83bc6d500ee01e46548b1d09d216042b988a6a0df09e41378d028bb7176c32e5039a0ee40e4837907f825a329a17cc6d10d9e0be283ec48920be3e5a83dc28119f941e61c082a0a0ef41bc0968225196141d63049073825a32a2837d039027e1a0c0cf819d1fc6061402b8c6f18d231e464180db20ba31c403b827901621c6c3cb876f20de0bd48398c7f0c12417c64350738196032406180bd00ae1b443678f4d08ae31f4017839b074e084c63d85b120e3102c1fa506f9fc6067c641905d033a31e481c8c6f18e209e463480db030a015c03b80b10e3a1e443b28361070231dc10e8c72a0db15cc257505f81960324367903b8b96197281cc19f033a3f8c0c28057207640e46348c791906036c13e905d20be02c438d87970e863e9c638506b81b6039465650399fc640e40968c4aa0d33e9c6545067825a32ea832c4891f2d238e4718206a0c719ac65e50618da229a282dccb91e9a32da81dd05b1fc640ea82fc07718e1417636886cf0902121463f8f4d18f9416e0ce82fb20b304b4659505784ee33c2645c6d3050a322a82acf39150d3e2600880b11f121bc23a9c7890ea5414e1828f90a09f413c64f505180c2068c08f504f867a33f23b4c7970ed11dce3b38772a09b0a1c825c66b0cb141263c48730a007400c05850478e3202c279ac0b1095e3cd438b504599d60cf46814fad8da63eb281cc1292071410e25b85510a754106369819d207f0a141bc503d80ee09123a8c7910ea13f0e7f18fc32077311c81cc13318d115fe278857ea06f1e0c3b38714a06b1d4c3c487128dff1bfc3c1501b820e04344a4500d8f121bea7c8c6d307160dd27bcc71f01613d1e64a8fe318f133067f18c928fdf0b1c17346838d06406c6608f791fc63d1c6818c7900b232cc0c487ef0192032c0cf8d2f19e20384367807704de3e4469886590cba197c2d88ab5201a121466e85db1a513e4624490368fdf3f8c7a38c791966062402c8d030fde1b4436786d302ce00b46788f91206a34c481b84750906115c695503784de01dc07080b10e3234443cd874d044a091c0dd8cdca06b32cc63c86d50d9e405424a84931a5e1604694857309d22e2a819c5eb0cb93e466818cf104de01dc07086cf019a40cc1458cdd201a06ec2d882470ca61d3432f8f90a0670a3c818c2251a2140ae68890298476305a813c2171a213d1e7f186d51e8e409c1cb902ea04f1a5c34586d706420c6c10b826520513d1e34b868b0dae40a479c832120560c6a79cc37f204e3ce23a5c74b1e8e0a62817c6cf0da640ba1a2c2c706893de6660901b0daa0e5c7bc502fa04e2a1a3f7c6d70d9e01ec13387ee9ef33de4644502d80b63e9c6474f79a03632446608c950d9e0e045714cc1a0363de46608c90a057085c1324f79a02e1a5c3458fe32032067417f8f790639406e341901aa04b0e2c649501ba036405c34b868b0d9e1b4c4eb82af06ea0de40d0823704420c7280dcf390d2e1a2c8128c9520520abc8138237203540a636789d6a04f1b3c813835315c5409e3678a7aa04b08dc7f186cf204a0abc4eb50258d9e2b8c34b868b06363ce43678d1106a629ea341c6831e71085610a8318a047068418e50219a22085c10e8cc7049e340a80cc6d3202e322e0ce837c8d071a0c1a88c8b068a0b2c6478fe3203140763308bf0a037088418c4c8ba036322c1188c929917322c1278c91046e324a80dc3510d9e406c1a98ae3203a1b5480fc237072d407636a8394a0373f8c1a890198d2e1a2c3678a7b0636089419046838d061a5c367834305960b1c53d8a35064a0bba7f1c19b1fc5405e1468fd1850a09727e1c12d0252312a7c6cc8f0c12326a631c0b718c53cc67988bfe99833f4414886d50da633047e88fc30522097414686970d161b54369831d03423e3280ac6cf1f99404e137827119a53f0e1488f7984ba1b541cc8f788fef016467d8cf50fee065c7e14f798da60dd41088f7885f3121424082f89fbb1b4c0d0830506f9313e627812718d53f467cf828d0d9e0bfc0658fcd8cba17ac32c42ff8da60bfa08ec061034204727d5c6cf0caa197432f84751f993e7e148825c999b32e40c48c7e823b0c1408e4ccb858e0b920c7c18f18ca061c6344cbf830a32a40c38189191e3f8c6384c0581623e243a64be98f321d2a58ec6d10d9e33dc7a68cf48e8b238c7d347058f2e1d0a379c7970e0916ee3048ce085f333847a68cde853701640588fd10235097612e8fa505360be47ee425d85363e947ee823104b90bfe1bc832906f9097612e829b0da21b3c11d82ff1e9a))) (q (q (ReplayFast.packedGroup 6 0x14d46955097963a14d467d509599e209ec698455d8da21b4c553833d18e233ec274855ca0fb02c438b87990e0201a283dc45908a5417e654816b18a5139e22c84a885f3139c33f41138226088417c403380ae00cc03450398da21b4c5538a9d0a6a409e2748c7ea0431a0c7c68c9e9ff7182421f4ff784f241ea7dfc03b081601a27cec45719ed3cd62b98f349333420425749959f6e347a2edc6cf0bb51d6e13c833d001a003c0a6843704950be617c8113044a340217cc11320be0be237ac0571fed18f619e8a8885f340e408982f91f4a32cc6548c89067a0be408986d70da632c410b8ca304ca093c4ca435f89d20a6a17cc1130196032436782f90cb23e941af838120610d7e17c811301961b3c06486591f4a1b541cb835f0dea0d8481c8fc1030a015c3ad90391f82061402b8fa10d9e18f457146f5852a1bd414a86d31512044c1208fbe86bf1b5408980cb0d9e032417c86591f4a0e5c1af8ae507024084678435f8226032c36780c905f219647d283610daa0e5c57283811a6211f481c8fc1030a015c55a42f982261b5436b835f05f23e941cb899904360992667cffb1a8a11fc6a44999825a04cc7ce8c531332093c6674f9d9a5e068c63c4999870226627ccc16d070224c279cc7170161333e0898f390346333c10b8d1e9e7304b4635821718ed31ee0028068931f0e0419e898e86bf044c83e865f2072044c7e0818500ae0be47d2836101620d7c38b87990eaa41e48134361a0de09cc678435f81622ad438b87990eaa41e4678824f198d0be682f8113a072061406580c900ae1b3c1af8361034231ec32c865f1f32044c6468ca719ba339417c807501b602c438b87990eaa3ce483c8cd49e73418463d411398f60d7c02b81131f3a32ec06d90611a160e0479c81bb19f53e767cc80cb01921b3c63d865d0b6240e40c280571f3a322406d8fd921273f04647905b83761be27ecc6d10d9e12042428fd89f3b3e6406580c90d9e31ec32e85b1030a015c36880751f3a422c06f86f90902121482d508b837632a27cec0db00ea044c7cc80cb0d9e032463d86590cbe061402b90612126422c05883811f3a0a82849c0cb01921b3c32e8481090a42341c08f3903762c72846c5c91a0d422e81c8c7b212601d431c80cb0d9e032432c908d1f32061402b86ff2115424e8308c90a11b418c656508b81961b3c0648c7b0cb2197c32e90610b92341c2b99083881e12ba838c33d153d044e7cc80cb01921b3c63d865d0b620d840d0835f0226061402b8f471966420c697807501b611ec37c4f9986c206847cc827d20ad3e661b081a119ba09e46694c7b86c2068463d8f979f2e09fc1408cdc9f2f33a413e8d3098f7037c1b081a106be31ec65e8d311a9633f481c8c9f00ea061402b8f9701621c643cd872d019602f436886cf067a3e640a3814b001a14d46a48f4d08a6115c6a28459074e34ec2058f8e98f7037c1b081a106be40e436886cf18f633946978c9d19f60cf48388483090e3f6e7ed8d46a0e333ec0dd9039193a01d40c280cb017a015c36886cf01621c6438d879b0f2e1d343b7824b0c12351c7a684571a860e6c1d385bd20e234e263dc48901be40e40c280cb017a015c36886cf18f61a0c7e08c8f1f1a02c43048f4d08ae1c6c7f38c9907360e9c3cb8c970ede41c263dcc7b1952122406f818500ae01d4058871b0f2e1dbc63d908b0e3a1e443c3908d0a6a33da846c1850ae61562271c4e30cfd422e06580bd00ae1b44367842f08ae0e6c1d38cf319a63ebc58e4c7b81be31ea7f4c5bd1fd53ebe2de907098f702f406586d10d9e0d840d08489030a015c03a80b10e3a1e443b28c7b08ae0e6c7a6871b0f2e1dbc7d78ca7196e103c7f44faf86be0d8436a85810d9e02f436880cb034212240c2805700ea02c438e87910eca31ec22984591e9a1c5c3cc877d0da63ebc19e905d8ae62aaa7d7cd290ae6103c2544c7b830a1b44367872518f634aa392c6d10d9e1b4c19e8aa706c62ae429a85330c0e338417ec2fd05ee19fa1b0c11306c231c237ccfaf04090d86089835f1906417463783612072319403a81850196032402b86cf04ee1c94643865d0b6208143a387890e3e1be2392c11318de09dc1af8c8320ba40e463286d10d9e1c9463f8c7b8a6a1d8e3048bb68e4b40e46328075030a032c05e80570da21b3c7a6845718fa0e6c1d385bd18f6102c1fa876f0f2e1c6c37cc0b101b631a21afc1130346069463c8c6906be31dc1c0823718e50d7e08981a318de0d8481c8c6500ea069463c827d18d2036c0c280cb0192015c36886cf06be08142d8865d190e16f463e8f4d18fe120c05887190f361d34638833d0c12092a1b0c1bb18e10d7e0d181132072319463781a518f209f40c287430f2e1d8c638833d06bd044e0c28057025a41fc08986f904fa0bec1b090690e861e5c654876306b9081e392820686c309f481c8185205a1d0c3cb876306c11be637c9058a0c3032c36780c920953ce613880cb01921b3c32e86590b62197c10287259e920a8237cc12d20c232ec089907f2072322437c87250196032402b86cf19620e2c65680dd1e7232f432e86590b62197c15087590f2e1d0c7f58ca89e7318e412e4113825a40e408990611e723222830c1a519653ce6096811319760dfc83f86f920ae420c07a8075030a032c06480c300ae) (ReplayFast.packedGroup 6 0x16f415f4d3985ea0df22d9c6d31a520de41bf81b5196d0cee00e809305f2064c03a833d04f20cec06f86d30d9e2ae434586d11e9a1a4c2ef8ab30c762af436a86d70ce2419402b80b10e2e1e643be85b29a630e9c07484728b671b4c367868b0da23d3434985df156641942d982371a2d16ce36786d3157218ec20785b3095d0cee06f8ce9037609e436786d11e9a01fc832805701621c5c38c87990f361c043a682450b72343419d8251074e311423284548b7308dc69142f982261b4c17c85b919e20a241be830f17cb41cc638472587163362303c22f1a6116e617c86cf0da2024c7a6801d20ca064c03a805719fa334c678827f0c0e037c7fc85b88c0f007467e8cd304fe425c049807f0da21b3c0668be48b731c8c08986d306fa0bd43fb8c711fba33ba2d9c55115390cee02b8d451f7e34ea17cc01d01be0be484b853319fa1b5436b86d306760884338860719d50cee83280750326015c7fb80b10e361e5c3b78cfd06760afc1d1c5b306c716e433f42f9803a0be467e42fd8b7a1bd217cc01d20ca01d40c983511f2e015c058871b0f2e1dbc34586cf0da2024c7a686930bbe14cc369909719a616f4559833b057f015c2078f9d07ee0e8c17c4093803a14d4832819300ea015c06f82bf04da02c438e87910eca33dc04990171a55024e29a8d490daa1b5c369833d01260a0c39240938a6a024c6a442bf8a6a037c00e8d490a6641940c980750226015c3698cf704f602c438c871b0e3a1e6c3cb87910e9a1d0c3b282fd06c634ac1be830f057d0d8e19e83628e4b19c468486078cc22af21b1c6d50da6160482e8cb885fb09ec08986d319c20bf4695837d05ea0dda17ecce1037609ec0c98075067a092c1b1860705f90dde02b8fa68127064c13d8724803b1b443678093003a01fc7a6848f08a6115c6a1845907360e9c69c803b08160dda79bc6f30e9d0dde03a805701be11e41bb826d051a34bc0c8907c86ef11e406f86cf0cb2197432f85b109563cdc7ce401d8126351c29b801d00ea015c06f847706ee09b4145828d19ca34bc67d81bb032202c438c871b0f361e5c3a6874304963e9c30582fc86ef0ddc80a4f4985423d247d34c4188ee015c1d08c409f3b015c620c40f07e90dde0498d47018202ec2498d431f3a34bc67d8c4106ee3f2239fcfa70e7e1bf449bc7990b621d5449b865498831b4c089837906fa103c0498d47074211dc06f801d00ea015c367900107ea16c432a865f188209bc68590398716347a620c47701621c5c38c87990f361df43a68c40a003351c23b80df00ea015c3b787970e3602c413b8ce5061e32ec096909a9f3b024c2498d43081e0e8405d80c108ee037c00e807500ae1b3c0c88cfb04f202c438b87190e361e643cd87970efa1d343b783f50b62195432f8c4189561164219845b08ba092469c8c4315270934800409395260a3413680cd017e14d436886cf012642646958be588a6115c22c839b214d024e549828b04da033405f85330a6a064c00e80750da21b3c0498be51e9a114c22b845907360e9c62085b10ca6197c0c9807500ae037c23d90a7016234d438b84150f3231ee3be84aa9883064c03a805701be11ec853905b19bd2f9602b8ce101be11ec0dd80b10df21c6438d879b0f2e1d343a1824b0406162c17e4093952603140494a93a02a007454985350926123c69f90ad20712a4e5f2906704f231ec29a8193003a01d402b86cf213603d406f847b01621c5c38c871b0f321e6c3cb87010efa1cb43a6876f0e86051c54986590cba197c2d88f9d1a7e176c67082fb03760822549c0df018202ec2498d3f081e31045498244a0cf14d436886cf19ee024c03f848f0046115a4c7c251131d31ee030801d012609e45f28535032601d402b86cf01be11ec05887170e361e643cb877d0ede1d0c63d86590cba197c2d88f9d1a7e176c7f58ce09f3b11ec06f8057081e12bc2a883f698f701d429a80df0326015c23d80b10e321e6c3a6872d0e2e1e6438080610226030405d84931a7e103c62082451526051c077811e9883015c63d4a9382d21b5c1268a93013e0294027846a95271b5c369846f1882021c54940938a6a429458e401d812600747c7d067190524de32f82a0803b007403a86d10d9e24dc03f848f08a6115c22c839b1f3a09b41468f8f21313e7649b8be5891e405249bc53501260afe5f2909a803b14d436886cf067a42a400e8023018e3e72049c093057e34bc14683779fba347a15fc33d19f5024e36980612152024c84c828d02260de47ee85350d9e42b403f848f019e196415f8376812714d403090a9215e1b4436790ad00fe123c229845708b20e6c049826d214d024e36b86cf0a6a42b403f86d1091e114c22b83a708e60e6c22c806102261964067865d012617a40a1840f214e090c49b50ad9a560a3485650af80c2044c36886d70d9e33dc03f848f08a6115c67883a7051a3f7423980cf01d20dda856cfdd1a3142a619e90a9212d42ae2d886f8a1530cf4852c53502261b4436b86cf19ee01fc247845308ae11641cd83a708e64294853c0751f1f037c2078f8ea14b09b413980cf01d233aa851c33d154d42863688c7119f6427e2748b888227037c08947218e4202c284ec33d0d9e1b4c3048ab8a137320c29a8c7ea12b3fdc84a4f958da21b3c7ca50998da21b3c6948d2f1e9a)) (q (ReplayFast.packedGroup 6 0x64402b80b10e3a1e443c3801d0ab93fb602b87190e361e6c3cb872d0ede34e41f94fb5832211e403a80571f6a02c47f4c2791f7f09f46694fb5891e033423c86cf0e321c6c3cd87970e5a1dbc69c8f9d0cd716c433586549f5f031c6a2c11f032201d4077814d02920cf482f4d398322007403a800d0742053419e8cf6803b037c00e42078c0e0a340898fb48383044c02b86cf0da60a341bc837d0cb219741bf82f50cbe16c42e4908d040e337a00ec01d0da2044c0e0856c996f0c3c1be47258da21b3c0e1c07f08ad07060e0801d092212540e18d2904ba044c06686d3038200742488ff90387070400e84950c0e123436a86d70d9e32dc392867103863e946958d030c1240720e1c01d092a1b5436b87250ce207043038cb704f61234248847500ea04fc02b86930d161b3c36985df1a7218240e180b1028a2ae269cc0571a1216d47f641c38e361e5c3b787170f321df420786d1188216f466a85630cc2070a392c2210382007465b848d019a044c3698d390e4a34ac1bc838b1a311c9600e84950d16124434985df0382181c06681130d9e1b4c3048aaf0b7a1c9269cc1c1003a12543038cb704f6123423a80cd00ea044c02b86d3028a02c438d87970ede1d0c7df81bb0b7a31041048d391a5532de00e8495038232dc6a28fa519e1351600e84950daa1b5c65b8671081e07043038491027e1a4c34585df00cd2ac613a827f19a9019e02b806719d6334c2de8ab0996f070406681130da633c455ec379071633ba543c2fb1483182452041c181be07024ccc0630506033a0e0c6d1003a044c7c981c0932b105425441c1803a044c36881c108ea15b22edc28b0bb521161c08a868deb1b3c82641c18dea007408986d10382211484e8fae908b070400e81130da209242b6463f8d9e211229bc0572155092624884951a89070637a8249213a070431c833d04422af4684436380ae001c03441c38ade12ba0e0c24907d21bd413c80750322015c05887190f361d340e08ce10b6a416a0e0c6390d160fa434985df067a09e403a86cf0da614dc304824b155e070c0e0836284930074367863f0492352424a8845851640ea31fc8450dea09e403a819100ae02c438c879b0e9a0cf44ca8ce11a1206ec31f8244908b1bd413c80750322015c05887170f321df400e81130da21b3c4cc82830492352424a86590ad2197c2b7908284931bd413c80750322015c05887190f361d3438b87990efa1c0419e801d02261b4436786d3081e211422c843308ba00cc42382490ada093405d8495014631124ccc01d0d9e26546a484952099265637a827900ea064402b80b10e321e6c3a687170f321df419e801d02261b444228433049615b40dd849519d12116368840f210212a237ac01d108a1bd2495c3811255211636881131f251bd600e8113057e1bd442282810322007403a811300ae1b4405887170f321df44ca8cb70da208846758661081e26627e8c1131fc12656422899500393ebe7c18d3e932b0a0403a819100ae02c438d87970ede044c3688cf719a6265465bcf8319e926562de8c40908b007415f8cfc8deb402c667464384e609f466a42bf8da2044c14dc4950ad9024e17d829a803b1b44367801d01260afc7a68d43132a1bd44228d2f05f2352c321827b090e01d402b81bb0b7a1be2422c6f500ea064419e8d4b108a342c55ec6d50dae1b4c33086711579211636786d11e9a352c6a1848704f6015c058871b0f2e1d0c1108d4b04f6350c08980570d261a2c3698ce50bbe06ec2de8209108a0bd417d8123190526560498cfa8deb03748488d0a8b6716f455742bf8126351c15f85b31a5d190e67289951f4916ce00e809304ba0cee08986d3050a40e41bc42f9830e32ea15fc01d0126352c84e8cfa85571acc33f409381be0be400e809305560cec303827b20ca064c03a805701621c5c38d871f0f321e5c3c4877d0ede1e4c15f8fa51a064264299c66109ce190a15fc01d20ca01d40c982f901260aac19d860704f6015c058871b0f2e1dbc38b87990efa0afc36786d11e9a1b543698ab9196e139e03f80570da21b3c20783a30c761bd21d1c40f00fe015c36886cf09cd0afe03a819304f614cc0a1833f0506015c05887170f321cd436786d11e9a044c2d983a3057d1bd625784ab0aa211641f9839b08a90cee0c98075067a037c13c906500ae02c438b871b0f321e5c3be876f04420cec36786d315721b447a6807f20ca015c36a86d70ce22af431d86611a0e103c273cf9d07ee0e6c2a884e708a90cee1128d22857f103c37a42ab81be007404982f9057e0aac03f86d10d9e033422b83a7073609b4832819300ea015c058871b0f2e1dbc7e8801d0c0e015c84c8cdd1f5e3492155c6d10d9e3d341a8833d051e1a2c34985df0d9e1b4c2dc8ab3157218ec1558abc857f037c17c801d06761b3c36880931e9a0afc800906500ea064c303827b00ae02c438d87970e863fa412e8cdca003097469442bf803a419403a819305f20cec303827b00ae02c438b87990efa1a2c36786d101263d3434985df0daa1b4c15f8ab3157218ec8008cb7996e160482e5001881e16f48368ca6857f01d40c9827b00ae02c42998143067e0afc7df4ff99a520de41c58d16857f1c5c3cc873502260afc2d9c5b30ae632da7dfc1130da61c9666e872506f10afe38d87970ede) (ReplayFast.packedGroup 6 0x19c40338cfc86ef033420782490226015c36786d3092a0ddc056819315423394685837906fa0dfc17a873f19f50dde24a80cd049201d408980570da62a341be82f506ee3394685827101621d1463b4377849224dc1bb8faba026351613b8cd486ef24dc08980cd0da62a341be82f506f20dfc247840f049201d402b80b10e361e5c3b787431a8a3e8c1bb8ce09f4701d402b80b10e361e5c3b787190f361ddc00e83a1188210fc2d88d499f56090469a4d45819a015c68483a107e634042748fdd18e524de36980cd02262a341bc837f081e092403a893698ef0334369840f02260de41bf89369527044c06686d306fa0bd47d18cd4926f015c3678ceb19a609c40588ff9126e1c5a546c495019a103c00e80750da21b3c3698a9319ca34bc13e8ff919f616c419e86550bfe2a32549c40f18ee123c05d80cd0182103c124807500ae1b3c83780b10e2e0be43cc85b10efa195432f84ab11c611646958d0308ba116c55a8c3b1526349263bc48f0492007403a811300ae33ac678827301621c647f6879b09d21cb47d78c70910315b4550433b88ba2202124c2490506044c369833b06fa3edc1878c77025a32c269cc4931a2d046e1d08ffa801b0fcc00683a1023631fa69ac6d10da62a9a61fccb9025a31fa5d3c14d000601a255ecd351a512a860c881931a5d0cee19d8cef1a22238e00e87878da21b4c851433b843a092217cc71b0f2e1dbc38c879b0e5a31047ce8d391a550926089824908ea11e47f08d3a84930be412481131fc20cea17cc2f904921b4c142811306f20e2c19d900b1a2d0cee47186d50b021e1c19d48e382260a143698379071632c23c3c01d0da215cc5d442f98492044c14286d306f20e2c17c818719610be617c8249045e1b4c142811306f20e2c66c811304920a14369837d05ea01d402b827f0b7a16d647180b085f3092424a82f909261b4c142811306f20e2c2da8d1685f3064c17c45b584921b4c142811306f20e2c66c849504921b4c142811306f20e2c2da8d1e8edb09dc7d345b5849201d42da82770da60a140898abc8b6b103c08982850da60df417a805701621c5c38d87990f2e1df43b787430b6a3e7400782088b6b18e414286cf0b621954831865f20d90fe6367866a84930fe412484751fa109261248cdd07f2044c368856d003a01d42488495091a34a43038d2b0b7a0e846208c3f0eda15763cd87768493092423a847908fa11dc37a8f9484930fe408986d1049215b21b1c07f08a50bf602b840f1a8909260c883f9003a01d402b8491092a12347cb80b10e321e6c3bb824919be338467483a1174d092603a819100ae02c438c879b0eee1d342468491003a0bf420782491a7e16d421e860919e90bf603a819100ae02c438c879b0eee1d3438b87990e021a2c24a86930922177c24680c7003a0bf469f85b506c610e217ec0750322015c05887190f361cb400e81130da21b4c17e833d029a2a8407780f50b7a047c64342fd80ea064417e8cfc87f3007403a80570da21b3c2ae83f91a761e1c6978cdd1a52064c0328f4d1a561bd47cb860701621c5c38c87990f361c043bb8c3f0736003c1b18405200d34ee36886cf08f611dc7ed478783220fe42ae801d00ea015c37a8f9701621c743c887871a9234ec36880750322015c058801d0da6400481c90a30e3a1e443c387190f361ddc0c8801d00ea405281cc40500ca01d40c880570736003c803d0ab07f94006368801d0da6400485186d10e3a1e443c387190f361ddc0c8801d00ea33ec2ac8b110ae2401a80ec4a31771401e58e8cf90872106422d8cf29ff3015c05887170f321c0403480050df11d8e15c80ce87f3157400e86d10d9e0fe46948f4d092634ac303876319e130fe7fd8cf087f311d42ae801d00ea015c36886d3032230fc7cb80b10e321c743cd87910eee1e1c7fc83f9200e428c80accfb0ab2127c21c8b1ca00f157402b801d187e11d403a81911f2e02c47fc871d0f221e1c80383f9080a1c6c3cb8743018e0e6c00783ff0b620812803c19108ea34ee67285590ae6329a1fcc6cf0da200748008d3b176e2c441fc8bb30c7617fc5dc4d3b8e321e6c3bb872d032211d405d80c1003a01d47ca8cfd08720cf422c845b08ba052c69d8c4502d2013c05050018e2e1e6438083629ff300746a4c6d10da634d6553833d19e930fe0c8847500ea123c2498d3f19be09f405887190f361cb43a687770b6a10e43ad8cf48b6b09f405d80c100ea116422d845d1a6a30fc0278cf5211e028a2aec01d0da21a4c34583e90aba1bd42ef85b519ba3ed430345b58aba1bd47cb847900ea015c0c885b501612e9e7fd8cd28b6b015c23c840f07d21bd438d87970ede351438c879b0eee1cb438b87990efa064434586930bbe007436886cf1a9216d403f845308ae11641cd84ab200e3e722dac6d50b02103c23c83e9003a01d45d38f9d0b6a16f421f8ce5194e18ec8364d498daa160400e86d10da6352c65e8cfd0ae641c25d3c01d00ea1b4400683a107de052465c81ad174d35161f483f307ee0e6c1d087250b6a35222aec3e9003a1b44349868b0aba34bc66e81931a8a181c2ef8fb58b7a2eca6a2c0cd08f201d402b86cf091e34ac6a2866b188135163b787970e36415c058455d88f201d402b81911f6a3e5c05887190f361cb42ae80c7003a044c6a2455d80ea)))) (q (q (q (ReplayFast.packedGroup 6 0x339464185bd0e89024e7fb840f01be000c341805707461fdc03b80b10e2e1c6c3cc87970efa1dbc25484e70aa2321c0498ce88fef33f42de8cd287470fa434586930bbe3fdc06f80570f1e01dc1d1478f99a631c43a2c2fb14ed19ae1108003193e0fa434186d10d261a2c2ef8c8d0b7a3e342468bb30006327c64685bd07d21a2c34985df0502037c23a80570332125c64e88e7074702c438b871b0f321e5c3be876f07450afe3fb82bf0de90be636886d700fa01ec03f8c2f08de0cec64d42bf857e124c3c742bf8006125424782f90da20afc64d8d471fc6427c63f42bf8cd6000c24a819908ea031c06080df050e044c36886d3057e3f8c0b3802b0e8a16c4124827917c91d1634b868b0426087418d42bf800612540cc84750176030406f82870d9e323c13c82bf0492116422d845d0b62325c6178655009e0acc051466b800612540cc848f08ea030406f81130da21b4c3358ce119ee326c6a3827d00ee1d12335c003092a066423a8fe901be0a1c367866b04910be617c87f780061cfe82c8f468e5301f43fd8167003e1cfc06742f981be1bd400184950332124c24784750e5209e414382f90f1f000c3bbcc991fc61dae3c78c7c85f3000c17c8c9b1fc630fa3adc003092a066424784750182044c36886d305f2326c6a38ce10e8b3f8c0b38c7f01de0d7e17d835e8e7f03a40c147298006323c391cfe317c916ee3b5870085f3000c3418433057d06660ca819919063f8c64e42bf80f2103c02b86cf049202c42d887170caa1e6432f8c7a8493015c03c8fc71881090e66e86070da21a4c34586cf0bbe34a42de8bae8007037c001422b80ae3d220e0c3811509052e844908682371b443678fda806716ec6744003800611e423e84771a760afc7ca401d867a0bec51e400d8da21b3c7f240038492000c12e82490daa1b5c0018671003a00cc0338003212a01d402b801d001a092436a86d70ce200cc0a5819101621c643cd87770e9a1cb438b87990e0204fc36886d30235052e36886cf0c0e34a467886611e9a0be208dcf9519fa413c3ad8729154a128421c4003801a044c3698003051a0df408d863f060634e208dc2490236052c80981c08297044c369828d06fa0bd403a8057092a124c66f8d4304e2064c058874519e9046e68384930bb607046a28cea8007003400e86d10da6000c31f84931579000e006803302261b4408d8881001a00cc08d801d00ea015c36886cf000634a466e8f4d04e234ac67880b103761c6429b879b0cba194c3968777017e02e432f8ab5049a09441278c3b198e0134051809f08b205a421e82410295000e00e86d10da6428c006803304e6046c67a800300ca1724202841507fa0e94679411b803a01d402b86cf019a12542498aa119be34a413e80b10e2e1c6c3cc87970eaa1d0c08d85b10caa197c150908905ea3e9c67a411b99be015c7f58cf48067092400e8722801b092400e86d10d261a2c36a86d707d200cc338800d1f4a08ac2ef80671f6a3352006c00d02261b444408033212a007412486d50dae19c4391800d081e01d402b86d10d9e02c438b87190f321e6c3be87770486181c6788661023622f4255907b1a55090e019909500ea015c05887190f361cb438b87990e02007412486d50dae19c4391840f04860cf439442438da2090a033c661151900ce006840f003a1b443678033051a196432e85e9162100ce006863f02261b44440800d081e092403a811300ae1b3c019906f01621c5c38c871b0f321e6c3cb87010e5a1dbc3a18729067a33747fc8fa700d216c417a80070cba0fcc0628119024631e2019c2490066019c321827119b9019e019800d081e000e03a805701621c6c3cb87430e321e6c39687170f321d54380801d0d9e334c6788ff900d216c400180050ca60534101865f06a60a82019c24919d50036124801d0da21b5436b86cf00ce00347d286710e4600cc0c88aa10c0e33c4246866105f334ac3048bb4806700741248067001a3e9436a86d70ce21c8c84a840f00ea015c36880b10e2e1c643cc879b0e021cb417c8729067a00cc3034729803a01d402b8ba68e471b443699045154d0be636a86d70ce21b44675824399fa00ce3308bb8801b019c06681130da612540068aa1196e3f22006c48f092a019c066840f0492007408980570da21b3c369803306f20df41bf82f506060c3c17c800d04de0ddc5c2824315350036207824900ea015c058871b0f2e1dbc391800d06ee347c7d1902686ef342c2748c7285f30fa467d8cf718e20e843fb84e90e521dcc1f94033891e125405d80cd0182103c124801d00ea015c367873f20de02c438b871905f21e643cd85b10e021df439686550066197c25784ab08b20ddc6a38d2f08ba0cf4621814b02d202821bbc40f003a1b442b888e31a5a34ac22d83771a491cfe2478495081e092400e807500ae1b446788cfb19d633dc13983a101621c647f6879b09ba1ddc67c843908b633cc1bbc4251621019e2078249003a1b5436b83770ce21cfc03381910c0e2a3433089371a052a363688bb8926f015c66a8a930b7a1bf2033c24906ee09741bb8067081e092439f801d126e1e1c66e493780ea015c05887190f361cb438b87990e02007409f8ff900d216f40018607209e053239fcf97156208aa033c249027e103c1bb83e90d161a4c2ef86d50dae) (ReplayFast.packedGroup 6 0xc08986d305120df418183790daa0e64033800d0006044c369828906fa0c3c39483a3057e12541174067801a000c08986d305120df418780931f9600cc3fd400382261b4436786d3015601fc0018167005a115c24682be8007000c64780670006324464680ab001a097404980a9015a003408986cf0da60a34247837906fa19641bf82f50cbe08aa055c0ab00ce00341bb825c8747024c0018683197e1824666437782261b4414d82bf9fc6024c15f812d032e32ea15fcc69031a320a055c0670006323464880031936024c05480ad001a044c36786d30ff6323c146837906fa0dfc17a822b0156197c3a386590caa1e2424985b10ee2310464c4207892a1bd206dc4811f49024e7e18113001a036c7e1809300ce00340018c8d192209c41bb825c81273f0c00680930226036e369828906fa0c0c0018c928127003434b868b0126036c7f1906b02374104645838b0639036e06d80031911024e00681130d2e1a2c369809304da0de41be811b1fc60c741c58fab17c9046e369800d022609b41bc8003191a09c48128c9081273f0c033800d06a2000c64d8c8d0126120c10340938006326c03c800d0226015c36980b10e361fec6478797051a1d0c807837c80cf003400181130d2e1a2c369828506f20df41c58cc106390036001800d0e7d00ce24a863e801b024c00181130da20afc019806306c212041d186cf0da23d3403f842f0006044c02b86d50dae1b4c2738f95001a326458e80dd02ce01dc016845708aa11d42468459016219c408d87170cc2019c3cc8ba30efa154425644e78d9e1b4403f811300ae1b4c29884e702ce41ac016845708aa11d424684590a661d1429b80b100ee31c483b8cfa8a6f1c5c3cc877d081e12ae33084aa8a6731cc0948c5689cf000c08980570da232446328fc1193e037424380b10e2e1c6c38f87990f2e1e243be876f0f26139c392839b074e325c20583f309d215b464e45318006044c02b8fe319223f0464f80dd090e02c438b871b0e3e1e643cb87890efa1dbc3c984e70e4a00b408f44e78006327c2438c9101ba1b5436b848d0ce2327429980668903123c31f40338da20afc001811300660e8e7c9819880671b3c36882bf1e9a000c3bb8093057e190c1bb86cf0da201fc08986d30746059c016803308ad114e2748a648747190c1bb842f0006015c64f8c91191a3f9c24380dd21250dde36786d11e9a000c0898057091e1c9401683a71f0e325c6488c991f8200ec20580dd00d21c043cc871708f202c215fc2bf0ff63f8c61f82bf0ff63f8c001868305fa41d439342fd89ce321a17bcd0919d6182468642bf857e18fc15f8453057e044c368856d01260afc17b8fe30746024c15f82fd05ee01f47f1811320d61b443698167003e00b43218be50ed6100c61f81bb00ee14dc2408f8e85ef190c00181130da2326c646856d0006323c0dd86830c1601e464880dd00ae1b4436786d3033232747ec86f9016214dc38d86530f2e197c3a18ab51f4e090435882f7154e14c433f42fd857e18fc15f82fd1fc6114c049906b06ee30fa229c00302261b442b6819886ef0e8423f80790c863f8c02b80b10e321c6c3cd87970de21d0c3918377074741fc63743778da21b4c03e811302ce03bc7f180570376004401b8c4705f63e9a17ec2bf0006326c31f80930006324408986d10ada000c6468c8f037611fc03c827301ba1a0c02b86d10d9e1b4c0cc80b10df21c5c2d887990ca61d543be865f053a090420784ab08662a9a15fc09309260afc7f1876b01261b4c06680c10da2044c15f816700563f8c06382fd0b960dda1b0d06f06c233aa1bbc6970d16084c112831a85fb024c15f8fe3187e0e8423a80930c86000c24a819901be015c06682bf1fc62f9403b80b10e361e5c3b786970d160c84341840f0cd61d6c1f985b1211235241bb42bf800612540cc80df092611d406680570d9e324464d8c9d193209cc03c8249081e02c42d887170caa1e6432f877d20da3222049c0030e7e0afc08986d10dae1b3c04982fd05061ca43fd807f08a6115c698899885fb024c00181130da21b3c36982fd074601fc7a68457193200b40b343a3857e1fec7f183a3187e3f8c00186830c122f921d1cfe30e890bf604981130da215b434582bf0d260fa42ef8f970126000c08980570da21b3c0cc82fd085e01fc22b802d07360e9c7c38c97193e3f9c205848707ea239c3b787970e36037c05842fd857e0fa4667800303323e5c049868300ae1a5c34580df11023f8c190878f074601dc058871b0f2e1dbc17e874509d23f12440c0df07d2333c0018c9f191a326c2de82488e531b4436987288ff7000c810478f8d161a4c1f485df0fee1e3a049c093057e1b4436787fb1fc622047a6876a9103000c3418be50e8a182461f47fb80061a0c36886cf1932327c7a68f8c8cd7037c23a8249187d024e15f866b044200ce7f180030d061a5c3458321012612340198195190e31fc273c60918e100ce7fb80030d06139c3fb80330b7a1d163938c8689cf0fa434586930bbe037c23a824919c21d1463f40939fc61a5c345832107d21a4c2ef86d30d9e0304368811302ce3fdc077802d081e037c23a80030d06015c0cc849708aa11641d18093214201dc05887170f321df425584a90ae6139c31d8cbc89cf1b445d943a387d21a2c34985df1a96)) (q (ReplayFast.packedGroup 6 0x1e5c3a18033041206ec6064033850e0fe2005c003001600cc5ff8223192500ce0199031001500ce36a822b072e1b4c0198d09197233dc1c0863c8067002c11586d5072e089c0018c11038200cc0cc422b8016000c122800b0006090c115800b043e000c614909d181908ae00582830d9e08ac24a904a8457002c001822b048b087c60b4243843e307a115c00b043e090a0b3cc05049502b624985da8017002c649800304762ffa005c00b0159044e0019028815b000c81540678922177a005c0670016190c34b868b0daa0e5c0b380ad19c2342465c805b070203841158d4703460c8415f8c7e815b059c0058067015a068c34b868b06421b541cb86430d9e1b4c122828f194e32a465e8c6905f6044a147c14b032201d41c080e1205e10d417e805901621c743c88765051e182466982bf85f6291a147c19119d233f417d835c848b1b3c36982f7208a41520b3c00b02ce0c3a115ccb9032201d436886d320ca02c456a8a890e2e050c3cc8735040f15cc0da420580b608120b3c6d500160e5c0338643032201d436b828f06be02b40cc805f040e01ec07380cf092219c47f7822b067a059c38c879b0e9a09140dd909d19d10916122824b049e18241198cd0845733f465483810cc22b92103c00b00ce1b541cb835f0dae1b4c133817f040e0cec00580670daa0e5c1af817f040e06ec02d8643032201d415f879b0e3208aa15fc33d00ea1d3484e824504a23112103cca91f3230d20ccc0030d9e1b4c6148c0d1802182419e8844815b002c36a839703320afc0e08643040e02b21afc6cf0da60bdc8228ab880cf019c06586cf01923f3219dcca7131e30ca0ccc6d500160e5c0cc40678016019c187ccf7067a342436a839719720e043698a8885f31c7405842bf8dae1b4c133817f057e0cf417c830f0a6a32ec4c78c42861f1b443698a8513220e041288c3085f31b443698cad186e342c0b6853512450afe3688ceb186a32a467d816d070214d449741c180061b443698c0d18223004798833d038102b619e80ad19c9019e0338cd3067a002c66a86d10daa1b4c1cb8ca707022a1429a829b19c9059e23b901080cf002c03386430da21b541cb81670536081e02d819100ea066419e81bb04561c643cd874d048a0934103422b88ee02c40728fde840f039c0be8ffe83331b542c086d119d632a467d83810a6a15cc56841678daa002c1cb86d10dae11bc0bf829b0dae099c36886d50da616040b3833d040e14d44918a91153e2a144c88087035e30c20b3c6d50b0233ac61a8ca919f611741c085731585019e0018c0d067a1b4414d81988017002c03390612041019e0b380670006307c11a8d1880cf1a5c34582bf064208ac03342bf8016068c11c824380063cc43c38c0c8457418400542078da6310c65d816d08ba24820ccc6d50b02000c36886d31e6230946008573153d059e00180a880cf08e40334113867a2902033c003181a0cf403340ab896e3cba00ec4b30cfd0036801808c80171a4c34586cf0da6002c006902103222a846958cdd19e2181c80586090bbe34a412185bd028a2aba006c00d192a081c0cc400d840e2a82005c00300160034810801d01521a5c34583210da60cf40558ce118fe0bec52140ab8d2e1a2c190833d0472019e00186cf0da630245fe8a871851007600690210d2e1a2c00583210da233c46698c7105f600741f48f830da2425c534401d8d261a2c67a85df0fee29da006c6970d16002c19080030dae0a1c0068683192a326c5ff8c8d18ca017c07582fb003a124c067807b01560be200ecc8d18ca0bec1038c9908a63272006c00b00ce003403283e90926402c14386970d160c8436886d7003a03ac067807b08de044c6959099067630ea089c6d10d9e1b4c19e88271086211c41f909b08660bec670400d8d2e1a2c190800d1f82081c00e8113046a3442089c2070dea0cf423a8fef0daa160469a909b02ce03d46708d3f1a8e044c1af416788ea1b4c29a909b19ca32ec07a82fb01c628fc05887190f361cb40d68146803b1a5c345832100061b443698c0917fa305c798801c80cf0a1c34b868b0642000c36886d70d9e30346788cf719a631c402f80eb05f6019c24980cf00f620dc41880ab88de10cc415406798e21b441038cf519f613a429a8a5e8017019c00580ab2041036e15480ce815708e400186d10d261a2c36786d31812305c60f8c29067a18245518f312016177c2d98c1c801700340558c8901c6002c37a40ab8dea019c0068495001602ac08980db01c632ea089c0e31971036e19e80ad8a6a34d2055c0e31965024e00180e31801019e0018c0d046a33ba006c00d04f209dc66e400d9f7e33c2005c4931fde125423a8fc1000602c400680930016019c5ff82351925019e24a800300ce02a611c8c1680cf0bd4001814b1e6208d468c85351a3d002e23a84931fde02c438d87970e86002c8168c8c801711d42498fef01621c6c3cb8743092a1a5c345800b06323e9c66e8ce119ca14d40a5400b88ea124c7f780b10e361e5c3a187190f361cb424a800300ce0cf4005823504063022005c00b03760534670853519c9024e36a82370729019e0018235182d003638c879b0e5a33c467b8c8f19f614d47d740038da6044c006809300060a241be830f00ce02a40c782bf091a1ca2054c0670006036c0064067801a) (ReplayFast.packedGroup 6 0xa82602c19b01ee0492558c48b1561300635b832707fd2ffe1a8834884bf097c07480a297fb0d945fdc2d706912f96142837c976b12547994baf896613cc2664ba78b0a19fa5c2c5850b452c76157839895cb0ccc1774ad38dca1b7a568c3cf08ad2b0e25c8f76957b12e42294ab98c461b7a558c3ad07f92abe36886de954b1b8436f4aa380e601dc1f3c1d304b10f7e1ef801b07cd2a8634d8480953f12e426b4a9b85a20d32549c4b9086d2a4616882f0951b02740c14a8987ae10da543c5090d792a160f782f294bf1b9c36f4a4387ae1202520c4f7099928fe2c78400947b112426a499982b214c24cac07500f21e624c8c6e9057a0e624c7c6e90dbd24de266892f8cea1af2491c3b70b4124862c985910061238e25c84d48ec70a9c3b148bd852a095a440c11102ed215627b86bc908f1aac35e48458d4a1b7a421c07900ee1e6a41fc2af07251fee03a80730fef06bc0ba479b8b0e184a3ccc4b50a7d1e5e1d2841907f51e5602780a08ddf0d8c37781c28b770fd42dd80688f2705c40444541808e028207fc54101fd1e4607e82d102bd1d3e312874e851f0a3c102478f8342047a2ebc03900d109162cd82448ba317442eb869e8f1714bc2b643b18b3a1a7a13cc3b1075e1a7a0b3c07704f20cf40b34789859e0bb23c3c47b0c151d4e31384e686e709dc0dd807700b62ec47bc87050ea60dca3c1c5850b491dee1bc877786f61dd616b834c8ee318bc134436986d2033a3b7c1a50ea91db62ca84e68ed715d425447678c96033a3b2c4950e791d86189830b0d3d1d6e24881988eab0a3479e475189220e8a3a7c58f09cd1d3631184e68e9712441fd471b84a61c6a3a3c45f01151d1605c80b706f11d0e13086de8e7f0e941fd473d851a196a39dc1a50ac90dce101824b05ea0ce41b947398342048a39bc1c903f51cbe37980688e5b0e941fe472b8d4e1a8419b4729873a0fd2393c62904c91c8e31386de8e3f00ac07c82ef03f51c761d283e28e3700fc0dc8089206a091a17bc077049e06e417b43ab9e6e01a21d4c3ab07521a7a38cc1930c151c5e146837a8dfb0b1417246fb83b218643a746f984e21bc606b803f04aa1bc218fc70504050c5e18b8691063d1bde126845901451bd67f883f485ef09bc17b46f180e63f52006c07300191b3602d86f88b6b016c2da466b81aa4012124c47f0491190e02e86fc8c7f1bac7b0463d81be2652310c47b20d9187e2a790768c3b09cc83c461b88f23e72001c0031e6101a602b8068828f01d40a3420380b6080a046c0730119091e03b8246829301d40a4414d80ea05321fac05d07e902260398088887701e421d43f380ba0fca1fbc05d07ed082602d8208887301e421c443d80f210f2045c0730115092e03b824a887f01e421f46198f2e1cea305c7991e71181e3cc87748bb71d9c3ca45b38ece1e2a2d7c7670f0515363c487928a971e2439e42cd8f220b322a4c7910e6d15163cd85448a8f1e6c39c42cd8ec20b32008c6f70021151637880108a6f016c3b642ffa02e0bfa227c07f089d029e03d80a6814701ec05142f18d4e0bc2228c07f08a1115603f84548a671b3c30d421380c6084a26bc6a509ad14c6368854689cf1b3c30f44db8da2152226cc6d10a951356368854487fb01941fe412580c20492037c05f00dd028603d80a0813f01ec04f40a580f6029208fc061023d120635185ae88af1a9426d44538d4a135221bc6a509b110d6367861c88071b3c31044018d9e1862177c6a705dd0bce35382f285db1a9c17643ff8d421b321a7c6d3069d0d26369834881ff01f407f416180fa05820afc07d02bd059603e816487f31b442a643e980ca0ffa1d1c065080100ce217803287171a9c7a24377875a3d021b0c00318490d7e0018c2286bb000c60f433b80063042190c00318190c6e0018c00861f000c5fe42fd8006305a17bc74b048d0afe31886de848b1664018412180c20482091c0610245090e31a8264846b09cc0708381053108667e9874c838318d4235411b80ea046a0ccc0650805046e0a6811b04950656365852a831f02ec2b5414b8c52099a08dc7510e5d02c682487468067002c34b868b00663f8c08d4033801600cc7c88198815b1d9c3bd4033847202a411a82f50066002c369828507160de40d2829106a2000c36886cf1e620e0c56940938f321caa019c00b20a6063c11a80031812303413b8609006630a2005c1c11a320704688800b012607040548079027e1a5c3458fe306361a0c36a8393029610d4058821906c202b41b08d011962065402c80e1070233147d040ad80f23f8c6348c7304860e0405640b18016070404980a9046602c2115c07301ae095401f80888383002c11d822a81631b541cb8fe301621a5c345832100f204fc3418643029610d421b8243048a329c65182fb211641a43a387890df6312c07881c0851f00448068746848b06543218fe30162091407083811f42049c627824f18a509160938c5684873f8c6348c7318d6062c07083811f42093c63840ad8d9e017442a8c7d015a0bf2115cfe300062ff4600812717f5024e0018093043a087c60a41c1808600420ccc2390153000c60a4093800602a40058239012502c602c805b18dd024e09f86831fc6000c6048c1f18022ff413e818b05f600cc6148609181900ce03c805b0006024c23b80b10e36))) (q (q (ReplayFast.packedGroup 6 0x1a8c1f1403380660d7244ec40f1d4d0afe35182be8cef36fc20a8f1489d719dc17344e59196211c45241bd837a06fe02f80651ac6018470a812d1c6106f6207805f1ad2017c0318d5b00c235546af80c71ab2324423c80e3116a0fb427284eb037a32e40df807300f201d46a68d651aae150c44e4cb980be018c6ad8271196f08dc6ae41bd80be018c0de8d5a837f062436641bd837e06f433f48578f9606bc42b466b80ea19aa659c6e910651fce36187f2996339ec0968ea89947144c3614c7f98fe3a4c0b78df698ff05c40b58dee909b328c20b8405109a031c061852b0ad631fa656c06500c239a40948e30880311242004ca39946017c0328c831b8132a62a18568994f18d404e84729947103c2068405109a031c061805f0ad614ac6e24c9f874210e264ec4b50995326e3f9881d03a6236264ccc991aa605bc6c04c9982e205ac6a84c9783a6169a64acc8f1b4d213642685bb8d9631e2002c00f000a16ea3d4c2c50f51324e1e084d099230194648840f082a3942648c06500be358c2038d6098f3018402f8c78991f103c20a8ef699130434268484d991221346418c7f80ca017c6e2840f1e3521363008c8900c231fc19a832d109a20a4735811910c532263008c88991b421414e4c899912229428a8862991313fc2818868990f18044314c83818e030c2b54c7f818e030c0308c7f190604c42b58e7c9907031c061856b1e1531fe06380c300be15ac6d64c7d9b5604bc6ba4c7998ee31e46af806100be31ee0938d7498f3018463b805f1b1531de63b812d0266384a63bce2b02523992639c62508a1213643481b3109907d631981f515432a841764c6b84e21b32321c6430409312e0cd811e987706dc501c27f04091cbe254872f0f01242e02380e700dd1de623b845b08720f143b4877891833d0c1fe48b989260ff2459c289196d228e05d80b90cb92276232888b874e113a443c5350299212e02c81971ef1082613b820890770ca41ca4837906e041c0868944906f242c0848a02901320243d5810d0f7120260848107101120ce36986de90631adc19683fe905f0f04416c5870b4120ae1df85a0904f168c406c6730d7d1ffe367822f051a1952263c679098e16923fec5850b411f9e16a82f08fcb18ec2c5860c8fc318d404e8266814f013c053476d80fe1db23ebc07100f60abc3eac1e704c51ec60f382f280e301c4425408382120d0a038c08300e223da3d4c6b10b1619fa3d0c2551bf908a603f807d09b501c63728071017e02f41be8394810701c43d082290f52313c3e087b11066020c416882f02871aac42a40838dd61a940418831028601ec03e8e971bd6090404388370e4620aa3e9c3c30b411f2631586de8f5301ec03e817f0f521f4a3e1c4331e3d1ea63d487c3105a020c4188143208620ba3e1c7a90f863c9c27e888a8f87020c35687c302861f223e1c0830d5a1f0c3e4c6c111451f0e82188b88f53142479385090d7a1aac41742298fae08a43d447af9c56387c0b68dd48f531f243f042298fae01c462580830fce01f462787a902861f9472d407198960cd403882290f5e1f0c3eb832f0faa0b2c3fe87e1021a0b9a3fecc4f01061f9c19787d500fa1ea408381431c161f9608c87e48f931ab435e84f70fc91f0e157807b0f86098a3e3c51b08a51f0e0e8832f0d7e1ab466587fc8f831ab435f47bd858a0d623d9c2c505cd08a611487af904e0cbc3ff82c5189e1ecc1acc10705cd08a6627832f189601fc11487b10f5e1ef41ac82410f921d3c3e3856583a6332a1acc3590f82383a1acc0c1017a02cc03f801506b2020c3e185651cc21f0608c87c08acb049c09981351ce235c4739853500de39d428d85648f7b01fc03e87bd0e9e1f241208e591c36049c74547bd8f5e093400a802700fa07ec3e381d31c323a240938e568453312c03d807d0f7a20ec40682291bca049c6f3483b8f7a02fc05e807b067a0df461d422984a2094c0b88e8d04523a22406c07b00fa372412882531c3a08a470c47bd98d61ef40b6816f1c4d1ef6635807b1ba205ac6f847a1817e02f403f837d001510c6284893686b710cc306408380fe01f4041435986b20424083880c86b31ebc08687bc868712cc27c84cc80e321240388c4f0f9a050c460883b00fe01f426d84d91166153c25884b9113a1acc08c84f909d901c603d807d00e205fc3e6408389721362038c071010601ec03e832f103e041c6e48e1904a6386a041c07b00fa08a4197881f020e372470e82511c3501c641d82cb06860d641ad87f500f631cc3fa87a106fe01fc03d807100fa08a40f38267103e18a431a810711da221c6e48e251c3a020c2188fa098e70abc1314c6f8a9e14ea2e1c5c30d3d31ae03d807d1bd23a2c0b88e1a98d3161c2d14c6580f601f461fcc3f187730ec716816f1be930fe61f8e9098af1a9c36f4c5385960b9a627c07b00fa05fa625c025017a0492623c5091e4d31162848c43896a133261fce2102e237b261dc16b02da375a61bc04f01450d061208340986b16f41fb4c33836e0762618cc310ae215d47594c319e2e15cc7584c2f882a3bea614c49307450126024806e984b12d429d4c238b0e169260fc295070530766ef81311b8d305e20b84151d0130560dc82532079304605d80b90cb108661378299043240f2606c26f0372093c1234c098cc2) (ReplayFast.packedGroup 6 0x1e7600d8a9308a9184612b873b00e601dc3ce88eb0c2218ac1f388d48f3b1cec12b879d00f201dc2f588e70b16184a3cec7a50fba116431b807900ee184c2c5879c8fbf12443cb47dd8c6618bc42188d68c2323ac31787ec84af1cec30882570f4a1b6c25187dd100e160a308c6db0e761e94312807300f2118412b84a30fba12843f586290b06201430888910fbe226c407c1d3104d1fae3d2825709461f7436d87eb0b05201e12b87eb100e225a402c3c31009201e3f188ac900b1f8c45447f3878611823f5c4f10f4a146c28e84a110ee211c43247dd80e601dc46486290c4a1fac1f388c48fb70564272425784ae210c3fc863311bd1846290851d10da0f0c430425780f201dc308807300ee198412b47a58f4a18c444447a591be2a8c3ed86290c6a1e923edc7dd0c4e1f6a3f4c2d706311f8e08683428fb7210c3f647a59086220a39dc73b0f491d5628e83fe8e771cec40287550942206a3cec5e511cd1cee2fc88170fb61d5440d807900e61cec40384a3102a11841db83c30f3a202a3edc81100ea01e429f84b7101d1e96403873b8c62189c39d479d8a362af23aac6230c561cee40c8843102d190e168834e800b0014321470f892a1cea104c1bb04111bfe1e18c228cab31dc6d5465398ee35d463b8cc08c332c7c31d8b248b2f017c07387548af306dc13e82028a83039c2a044e991f623fc1e188fc89cb12e429844e18d3e0ea42cb803089bf1ba433844a7873e116c21c4485869a0df2231c5c911710fae2468ca8823b03dc08e435d8dce32fa18fc1a106f50a3e32980cd0ca90656027809e822f13e427f850516d90456025842900dd030e2de8a028087030c0218c91081e018402f840d1af503c637186de8187018402f80431922030c2078d6a8187030c2788c79109a1b2c272408982e20222061c4f100c2017c0218c791922101401180130186186436582371ae603c42d583e108d218d41188d4f1ada09543f940f180c2010c02f8619080a31e41878c9101860d7411b8d7300c635bc1188d6d036e1b7c072847900be01840318d6f0dce15e46be848501e216c43d28c6a81e3017c03080631ade031c062865b094e35fa061c40f09bd010e648840f0086030c093887c8087030c093840509c231e40ca81151922138463c80c3080a11e4207835d016a018c02f80230026361c18d8d53046e3624072827101e20f84051859f0b5616b41268d850dbe010c0db857903b636542a584e90f3a212a078c40f00be03c40218cc481e3017c2078d5308ca36441d08469080a0d7436580f1022e3d54294411780f2017c0318d87063608dc6c4827114be017c0318d8700aa180c2d88231051e361208acc9108f2103c0618c7900be020401e80d9022e364422e811508de18d411b8d8904620c7a08ac05f00c6361c20280550046004c1f085ad1b0a045437f431f80be015465e8cbb0fc5045e0618c9118f200f420283eb063e116406c840f046e08c402f8d8900c6361c04080551b0a09ac08b431f880a0fac18f8c9118f2103c009840500460f84040805f0b5a08dc6c2826b1b1209543f4849f0fb50fae06380230026118c63983e0863f13846488c790046031c040840f080a017c009831f07c2113c2d585ad07d61bac2bc86e7046e21446ca43eb9922103c02f80c3010216042a18c9902f61f3a18fc40f0046031c3928081080a0d742318cc70dbd04560db827108220fac3878115063d331e02f86eb0af21b9c11b8d95046221461358d8909d22142147c1b7051d33161188d8489c332442078cc51922138445a4cc580be030c0938d928c33103c648433784aa06dc13886f101120dfc38786190e0a30cc10182e305ea0cda044c255011132e627886c2996f08c41784cad852a0e22648ccb7195a324265bc0c302663242426c56f0ae62132658c17101aa022a648c05f00ca030c0308d79024e363a457c699086d030e0618c9090fb019402f8d8d080e363a37fc2371b11137e030805f080e35da208c255011906fe2d88602837b0bd42da40c3837e103c06184df0d961014295841100be06fc0de854f00c2355427486ff0f3f1b9c2c046ff90fa128445744a784e216f43cf86cc890b018402f818d032e35aa208c1bd037e121426f806100be103c6aa84e91962017c6628cb900c235540cb845900aa104425380e5196d129e37f84ac8823129c2084cc580e601e46a684651ac9104602f8cb900c235540cb805508221c82658c5731ab116ce0db82028ab7090479044df80ca017c6af840f1c8910462d9855a818706f42a7806300c2017c2088cc71962137c2428cc51b4635ec6cf80e504e213a43ce8231109636647d981b704060bd417d8db519a6030c2bd4cc5881a137e032805f0a9e01846df8d790ae2137c2be88a49963103c20b806500c23a140968eb68187031406186eb06f51046030805f046e3314032806108223c0c0988e78882301842088cb0998f0194663840f1999334e030805f1b2635ec2b984e9114933460dd86cc999f074c175411784aa045c1f548e984ee23a2666c4171e051f8e0068117822e1f8a663c06500be369c2068daa998b35d46d58cc1825e362a3abc5470ead32fe31786de87d709c40db8255001a02341f5870f0e0a081265ec06300be09c41378d9a9977094412a8d9690a322bc42882950fc50d7601180130d4a)) (q (ReplayFast.packedGroup 6 0x44437386e90dc21f7409f8881010e2b144598b3e93db215421789ed02222b240438461078616042188bc49593333c5a449ed8dce1f7409f8881010e044421882eb03a62cea42ac9d1186a269237dc5f30df6220c42a85870fa6280242ac42f145227e44bc808708c20ef42fd89ec810b02143cd46fb885e215419c8a2b140202161e18fb104f6118437f8087010a06e437d8c1494430b5c1b2834e8fd31ae43f448fb92f6289c4fd83c3010e118246fc04d0141220e2fe87eb11be253444187eb11be23ec5068acd0f3e2882520c1af126a0e24161829114820b92510ca2105860b940e8826505220e240d78b6e944324d45b749f7856609922bfc57f0d85237e3cf88830fd623ec4fb88de91f71ba415b895704ca099c02680a1017223ea4fbc2b3109d24d60d7834d069204fc1a887f7070e0204148826691bf220c3f5842f11be24d45df895b167a28841e18111110d24d649a8bc315922cfa49ac9f7126a1b0a4fbc9f702220bac17381d1058609a41a68081027e22024fbca1f159227da46fc8830fd630cc65e8bdb14662d3c4b581110786237c2684c3391061fac2178cbd186625945648940986730cc56d8ac9158930ce0d78c4b022222cc0bc813f01020d2c13383511865312e51489ff15930f0c2308ac9184530d62c387d298670a441c34ac983a202041344abd8dfe2a8e1598a4183a20992501c1d105c9263e373883292af123c3384945898205742984887910e133a48ccbdb172230d44b048d5896623261e184ca90ab1e6c3098a0f0ce62152447c50d1ee5220e3f581c78be6071a427c1eb04c91dde1d388d4854f05843bb41c78f3e071c21782a716de31cc5b442a7854e071c06581c3074e1b4c552842f109e223c52086d3154a23242398883010224640ce834d058628fc2c38945096a3c7c33f8d07174925165348f2717752466464834b027e2464520493589ee253a48cc88311021e6448c8f2712ad223e44788c985ae0dc41a4488f8da62a94501484f838e10bc44742a78da62a940e3884f11920d2c1a682d706f60a9c13281d1126a2df46348b74926b24d46348a3e91931b4c55281c7109e058416f834906a210bc7a6888f15462254159826503a217fc2f58c6918952256159826503a231a456e488f957a2892427c6d30dd20adc132826718661d0c0e18689005a1f161a683490f7306740b041c780fe111422087dd02ba056c0e386a310661b9c3dc85f110121f1442f4809808621a23e2c6a300fe111422087dd02ba056c3dc85f110661b9c3698aa51192148c40447b98ec634440f18264838f1f740ad815d027e1104222807f131e1e7c3e281c7111e342a0e3c07f112a071c42787b91a3234aa0e3c07f0ec6344413281c703a20d241a88c69128a3d8c5644895912a342a3e2c7dd0f3e04fc6928d2b010211943e288831a5134ae15982669a531b4c55288090bfe148a692c07f08821f740ad815d088a342a68cc0810fed34463b180311a1b026c1334d0b8ec60994133809b03ba00c24c7c4410da6263c344834906ce23ee81988fa9647140c5914d098bbe180a683c6ad14c9340e065837a9a030edc21b4cfd978a2e5c78f8bac99f3058406581c299eb0f6421b4cf38d4a2aba678c4fd1e4d33ae021887899d3010c43a4ce5808621c2670c3cf086d32a65db842f195121f643e8a3299bf17f45f14cdd9ee628c2174c2c505d133160118cc481e31a840784cd58dce15ea669c13f0f3133365528bf2998f0edc4164cc5818e070a660c19b01ee058265fc5510aed254e27b8952997b14243614cbb89d61afa658cf1f174532a65e68f1f173d2dae4b68b7d16d62e7a64ccea50ae63bb2648c2b30ce129065208b6e98e73c7c5b04c4b978a2c6c5d68967172e2f642a881af07da3ae2520cba917a62e3c520895c957b287478f8a1695472a8c5db84b51579311e0d78576948312d45204c3589662902617cc2f1b552a963508aa49867123c26f4ad38d422b4a618c63b16f11b0635586c08b830fb42e04c0987823d425b5c111175d2b2e290857a886304442184a418222290255ecabd022225b255ecb9f14822fca551cb6b12923d8c5654a8582221eca51fcbe3178a311c53a4a0396fa24d65f98bcd188e29ea0fbc1f7090123ee15b84de91d70f6c23948df89e62e7246bc11105d523560f584809007010c40148c98a1213cc45848c58782308a3dac0430f69217e021885e9013202444b48b3835e05ca456c3ed1269226e283850909e62c1a3e2c8130f8a220444748979c6615cc72a4891899a221e33e82e6910713c42b885751862132471a487d8c26161c51448779e4e278a397c0df0e5d21b60d1812482cf06440b3408981c202223bcc39f0ef121961df87fc90c30394604424981be09222cbc07b0b2d104601f841090a3064c443484d807230ca425c48718691d1e06c87468f2700f43c9462181c6188230ec0e10c39129e23b84a687d7067c1f54843807a32c240dc1a11165206607b8c4a902f0cbc54247f18da21b4c0b2802d0d9e058c06581c3033a002a3cec2d1069118463128a3e81ff067c07f42598142013c3ce42578c22188c12b862511ae1cec31487f103a6096240ac04d03f50966039807704b21fc2403c36308a212e41d38436900b16f400247ed82b2136a3f5c1590fbb14c43d2c69d06990d1603a80770689) (ReplayFast.packedGroup 6 0xf0c64e4085802218b431580850bce14241568011010a18b4317862b085e133c1b185e7019603342178105028212d446b8bfd0bf6071c3f98a530f522d2a082c3bb1789021615680110c5a18ac11f82ad002218bc315862d0cbe10bc2678363019a032c22a802d010a0ce44108bfd147e05040b08105111d05864e587f3168105064df87f31671021619c816902c202140a0888e810b28040428a2a802317f400845098bf62f745a88be710ca2c92008c79f002214242f98bdd146a275c5f988fb179908fe5db823f17b914262f982ad00222f742f88bb7047f2fcc5e68b51096a142446440118bfa00420e3c99f13a621944d240118be60ab400881c70a721b9c2bd84f1047d1bbe1e084ca8c8b241437d8964847f17ac11f82a717c5184e37d89968aab184c4b3453980221b9c156857b09e228ac50e84b509960f041c341c780221b9c15685391922123c377809d038d154e02883e28a731b9c1b182b312ad122609f834c847f10bc24486bd0d521ab411f8a7689133dcc5d940118be60042166c3bd0a0e32720a3c2110fd1041628484b51f621e6c13d8f73099a14e43cc81050aa6155432281471f7a1e32008c2cd00220ab42178877120212245f189dd03a61bf43cc890f1501122625a865f067224647d8879b197609ec08285390f3212240c981470e6215347bf864492332f1428486bd0d5a1e6453a890f827e1dd2480cba917762eb44df88fb8a12074c7914877943a28ec43b823f85ae08fa410c363019a032c217882111af1e6409f877b0695223e5f189dd0fe62d5a410cb39175a1fcc4df44cf91ae2602166c2ad059a133c2f8c1d5038d133e217836308ea133c5f18abd16ad133e32f8339099e2f145a08ba9096a232427b8b8e899f133c1dd44df821a24da267c24d0a121e6c7d8827b1ee619143c68fcf207a06e479143bb975a2d2425a8f2f0aa22e5a166c011055a24545158a1d1476289425a8509119228040eac2b30fc100462f9801103aa28d40888bdd199e275a0eac5f3055a05a40e38011176e2f7451a8b51096a04441e184ce828304440a087b3199e29d45d68cd3144105064df8c45139500462f981d502d205040e3801119be31a441781d3133e17ec4ee42a78df627720eac9cd00210506156836308aa123c01684df019603340b48160802327b4156842f00220dfc0a0858713f6075211fccd30699075650e89e3096a1e64356867f027e0b0c1a64141945617842f88a31111e27d2008c169055a0ce421788fb054e071c41780110bd227d2008c9810f3608fc03b8587143a208451884b50f321aa44d0867f028231a441682cd03aa0eec00842a782d20d8c22a80cd019600b40b0c161054d23ee2f98a2a854f0a9c1a542ad91f60ab4316862f0fd624044878b2f129226ac04387dd027e406c0bb490f920223ec156862b16ea1bec31789ae9203283447dc2ad0c5a18ac317842f0fd6250c47d8961121e240448c893e91f718b4315862f129e23ec0888ccf022225ea4a7ca2702222e445d7879f177d250e217897512861fcc156862b0fd6259c4a1894f12ea021c440813f0fb9250e15687eb159218b44a14ac9929e25d4156862d0c5604445644975855a25d461a862d0c5e26924bac62b0c5e27424a7c94f0fd60ab4317842f067218ac31688f912f202144ba49698d6e0cac18c494f885e0ab4316862b11af28043f98a2a855b17cc156457f871215fc12d488386a23dc22bfc17105d50ab644182ad141a254c5be42ad8be60ab2274c4f70a1a2bfa156c4e90da6333427482ad110615fc3f589150c271bec483457f8da62a945f144e9855a13a4373857e89d31fac36184f70a12253a218c15902f90e1e2ff89f4855b220c1c382ad086225a427481d311ad13a62fe89d488630444218893709e213dc66a8b8a89bf0af426f42ad910613a41c3811116320ab43098ccf02221ecc4c64613855a04443d98a74855b044421782ad17fa184c66785fd132d184e16b86130bfa2772156c11108821b4c03f8b3b168a2d3c5108365154a056c46c82ad072d2d3e2fe8ada968b0b5c2178b450c27044417582e70cf6184c129824f11020e0c09f8351069d2d162fe89ce96771b9c3708bc3175e2e5258cc883070e27360888cba870f28d41c389cd0dce1b8451d8877944a142443b4387870e27324fdcbfd13cd273651589cd13db17f451d49cd939a17a441789f4939b2734512857b09e233724e6c50919b90e1e37489e7085e28ac3cd87dd027e0b5c1a483510dce260451281af0fee09441c349b583a60b924d0c6b10d7d1e0e0e9878292d317f45ed44e989d22df42f984e9110628344a9c9af16ea1bee0e98c6889d31fac44186fb122a13a449f8901123217cc4b0491983a60f0c48c896b0b4a16142f389689233169433c8953099513a62f988830fd61bec274842f12861fcc4b344e991fe13a4416485583a61bf23f9c3c30f36118412986fe8df717cc44186fb10aa10bc48c8111085e25ec4d080870fe62f6c23083bd0bf62c624d0c5fd169d25ee4d089cd0786133c25989b492331aec088816912f627b40438461078624624f6cccf168925ee08889a1139a0f0c26884f71369215621789fb12f6021c47d8461077a17c44f746fb8be61bec44189ed10aa044459d8ac9010e30d44408179027e14c42c084b1099a15d42fe8bc29677))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf4c36985e10c5609ec42945e18f5619bc1ee83d3079a0f5c2f082d1189e0bc40f2881300862174438886910ce10cc78f88628cdf12e43ed815909b2123433745e184f61eac1e983d70bc2214e512887d094612944f445e184f61eac1e98a251166178442948b39166144c27d8a14916727cc27e89ea912b162c31d860e911f12342b5487d93fa127c4f847ab8bee1eaa43bca1d0aa2285a3d5c7ab08ad214e66e8a3a904301f41a547e58fee1f92409c2dd006220060aa834c8fef141428c8afe816b313c0c1817d186e055405a803085bb0b7416f80308fcb1f9435e47f39b8a04cc75d47e58d561ab4530427b84f612e43ed81590f9f13643c6c48d0c8a15aa337c3d7074e11421d9c6a30da60b742c9869e84f71e3413d86d3076619bc59c8bbb0c564072337c7cf0cde1fa459a8433174a2e8c3f285e317351fa6821813f02f919be3378bf08f9f1b4c3158b5717e610cc78f8ba487670ecc7aa427b84f60f4c36184fd0a262c223dcc4f108ad1ea625884368f1b2f345d483b30da61e6c5e9862b17a23d545a084330fca1e32315c62b15491e6e7948b8e8ad312c422943b3876612341f585690c8b06941a543b385c60eca29cc6a30c6220ca1d9c79b0fb614e4087842f0f72043c29c879b0c8a1f6c21783b31e3e2eec6788a6887671f6c087842f17461f941d9863107ae1ea424081d10dfa179453b46458fb610bc32287b98bc61ee43f28bb31e3e2e6a3dcccb1177119165fe86448f37043c29c879b17fa10bc3dc85e317a21f945e447b997a61f0453747ab8bf214aa3d4c69915111e6e3ed85f70c891e362f18bc88c8b1a8c36986ed0dbe18c41d9457f852a15fa1c3c295070d14e65e686450a722daa398c2950cc519163f58ca88c27074c5c244e18da600c416e84e08bd309541754539995212e429c8437076e2f7464b89d68a73043c65487db097210bc29c85e90c260f4c322866f89462d42322cb4d093e2c82309ca93195114e625c8a8888ab0e9c22a43bb937a2eac42a8a6684f732e422b410f8f3e043c654879f04f505ce0d6817284f717f4008810f04f60eec3ed896d0d4a32cc31784b9085e2d4429c89d68777043c1dd8a348bf718bc41943bb821e004425c85310fb625b45e683bb15c517a659e895b0a7227122aac85514f109ee08780110972338413d8bcc854f325c4ea427b97e6328c592410f8bfa1e7c08785fb0bd209ec511810f143610bc78f8a1484f709ec0ea80110bd2043c153869d096210bc244853f177511860e989dc854f17cc5f1858713ba074c19c427b802217a40878555054e118413d84368bd3043c2f485fb80220ece22a83a7076610da2f4c5e90022043c2c385fb124610da2fdc42f09621a741a6813f0a7e17c635f86ab1711118634e84bd08c21ee41a645e98022155431686a5131d1556087842f0be633f2275c6a90d562e6a230c69d097612f467c834e870f06bc1c4427b8c5a1194695423f8d360d22087c0110d4a10bc25c87db021e32cc317862d047e09ec48989ff0a7225fa13dc23f002212e408786a5196618ac31787db04f624144b281d30bf509ee11f8011021e09ec3528cb30c5e277213dc011021e08fc37d827a867334042d2427b897214c43528cb30c5a18ac317813f139e2d1c0438259820e05da11fc0110fb608fc48a823f021e004425c86a5196618b4315862f085e09643168a010b0e20ac1c3425984b211844fc423f821e004411f86a5196618ac31787db0aa908fe087801109721a94659862d0c5618bc217827b06722ff42c3823f0df620ac2f4899e86731a94659862f0df63e0213dcb490a72274211fc7c114a505d627586bc821f17cc00887db047e12e429885f102ea19bc39886450c2610bc25c85310f3e116409f8339021e27240e984b90bf5043e7d8879b04f61fdc459810f086e0edc61180d903a6305481a808c8e6300443ed823f097214c42f881750c8a004425c823f0be210bc3988ac50a72265a398c01109721f6c298879f047e17c40ba842f0e62272429c8b3e8e6312e429883bb827e0eea337c5f117c505d609f842f12fe1e7c4898a2913ca288c43e81af02ea094c2fdcd01184517c600884b91972135a2f3cf29141d14e604384619a02118212cc9f9010e25e211fc23f0882111400884b90a62056c4a287db04b214e431786a51066179c337862f0a11179e317807f10a6342a29cc62f0d4a1104222898f097214c40ad89450fb601fc29c85e70c5e1f3c68545398c5e01fc46785391789179e3178a4084b31104222862f00fe09644008d0a84b31104222862f00fe09643d58d0a84b318bc3528441131e01fc12c8813143e14e63b1850984ca133e0e88c6884b31104222807f0c5e208c68882dd126908fe31780110d4a263c25c8531027e1f6c11f825915ce2f4c4b983bb820e22ca12cc23f002209641dd862f148e0b1455182e4877718bc00886a5131e1f6c7bf83bb0bd62f221ddca41123e3c9c27e895484b30964317889484b318bc3ed82d706920d441c1829104ce096405d8806847f00443ed86a50c5e263c11f42ad80a210da11fc62f1476279c48a8a25126a0b5c2f589e3134228c2008c5fd0021050635086d305ae1adc34f4011802205045c141c786f60d220a0c0110281058625b8b5e828317ac7bf8b78810b12cc5c3401180221b6c2c08084820b) (ReplayFast.packedGroup 6 0x10c43e1810516ad21764ee8ae7183e2fd2377c0110da62174078467d90fa19f2322c1510c8919f633e80110dd62e945c185810a9e1bbc5fe8a808ddf12cc3598f588cfb2fcc5d28b830966225c33e86ef165519f600886e70c5a19f41a681510f3e160c2b6848d084a11aa44bc9dd15ce2fd433e8bbb02fa04fc29f889703a2074c1788a3a90fb004443e894317fa253c4aa8b7d173e29ec59284b50d66046427783ed0bda2f9a4a7c011128625544a98011105e253c58487e313e9254e0088953129e28324a1c87d128600445be89550fe62c924a1c6d30022219c43e895b128625543f98b2892b7250c008834d027e2554417899f096a20bc371895b18de2b2a4adc4b5158214fc44b81d103a60bc44fa49438da6219c5c0834d027e26bc5668b61096e14fc44b81d103a6283419982ec90fb1b4c00888670cfa25545db894310fa20bc58649558dc614842c1487d90fa26fa4a1c9431351253e37183311f360bb24a4c0bb0ad921f649f887c92872d9449f85ed16c51f0e3e18b8682c312d40b0493f8c7623523cdca0714b221544d5467b858626d2008c0110cf61e6a2b4c3b70ad124d61e484368cf7004428b867a925f24bc611467b8d86004219cc1d305ca19ec19c4919947624644ee492f876e115a491c1191cc9133e0ef81ed0061122637d8a0c8023122400884cf17c5246642a8a80899f12244ee848917e61224267890f8df628ea480c62d08e523ee168832f05dd02d616880b4899f12245f984cf152123ae7b28ae691af40dc25445558aaa28ca46acc690cc6093c307489b81ca198413a8ab490e3074c61184c905d51f0e46a8b368c8718b44194327864e0bba244c4890c8600445e244898c862f34321848917fa226c3e184898862190c43888d705ae2ea45c78b41096e10cc24448d78c86235c44d48718c86235c218889b05ae1b4c4338ad91752272c5c78871096e1226244853e9137272c5378855144921c65128bd103a6225a3e7c0990305190e3218bfd00221f3c2188b97175a19bc53a47cf8f9e190c5fe843110e22edc5cf866f14f521f62f68bb290e3161c438887d096e1fa437d898c90fb26ec42a8a6490e326fc42a8a688fd30b14155401d858a1acc00e47cf90e2285c3e787e914391f3e0ac87a50f9d21c632187c385a20cc417742df85be0d32321c431002221c43218bad16922f743e18b968c8721c432188d710fa226a463c3c1166521f6463887d11d617f45f848eb88663c7c37d8a16918f280459a88c71349235e1688ae49137190c218888f8bfa2ee2321c8710c86223c44d84a314022cd4463c1d320861bf409f877514a5223e2188643111e26fa321c8710862231c4388431119e190c44dc9a510fb275c3e189ba8c87197c43e813f1136190a467c4a31671231e5638acf15aa1f0c57148b3821a224244dc351183d225e217829504b6020461183b708d9223e50e86fb176d21c60be813f0da6219c218888f10fa21c2447c9bb208626fa43ec87d036632b243ecbb920862e8a438cad520862b3a434c5870cfd219e3168aa48f9f05643e789988cfb05641a6446788ce05fa29dc53b0cfa0b9242fc1d305ca19ec2d1460f8b0e183a42ec5fd0c6d204e527899d10aa27ba283c5070fe70f0464e47e5821a1eca3ccc2c5096e0aaa289c51509fe2bc2261c50f09f22bfa008c43100210f6e44784d887a332dc17742cd81f6048205ac32505dd00462fc85f700220b447a585f70fca02d41668b6f059a17dc1e842cd816a1e642fb82cd16722eec58883bd0a26130a166c5f70fe60b341ed8b568fe70f6c59547999666127c57e466f896e15447ad46558c761cc22f0c6db073113a6246845089bf144426f40118bf20042261c92f09950f461e88bd28023004426180b5170605f409f84e9166e2c3c1de8f51170d13a63cc8b5708662fca270c4b51e55130e05a827b0d850f6e65e83d1962e2ea41e8850d19390f465a083bd162d0f2e1e58480876718c404c88ea802318c400880b50fd60564322856b071a110426c83d109620edc13d86c309962e0a1c6c44108d5004605a801107a209ec291838d144a21dc2b18e550cde08ec3f9438d989e1a8c31887e5196600441ed83d1079614e4270838d07661a441a443b38b52158c05a85230766130c40985e110be09ec086889689c30044274865489870ecc409801f098613821d9c02b09860eca429c2dd0691195605a83d104f6148c0be8183180a242c32a44e18d460ecc2708f4300c6019406286590bbd13a65fe87e484f709ec42984e917a5214e5ac8b6d0a022bca3f2c5390be61bb23edc07d069919be2b18a2510ee3c2a008c5f9002117864658f7f118d004605a85e1002209ee44d851716be13ec57d40118ac6004413d85390dda18c42c884810462086c11980b50a4600b433781210ca91eae35e86538d5a1aa453b427b8ac6004429c86ed0c6211cc03d8099121609ec5fe881305ba00ac1a48121071a194c318847300f602642b1801104f6204c16e85390dda0d241c680b517fa00ac090890b0a4619522f0c563002214e437686310bc200b42c884810462086c33787e517a519be510836502a218ae08f83168bc318c4239807b013209ec0f2881284f7331423541e58b2607842404011816a18c4008846a816b1eac1eb83cd07ba09ec16882f103ca02d213dc7ab07ae)) (q (ReplayFast.packedGroup 6 0x16544d0416f963205bc46d400f84aa003c00387410e1a151c20881db0b120ee42d04789864a1e2258cc17111b513e65cc84f916ed20162438804961f062c0718720961b376c718816d1c45236e6f9816b1bd505be0b78e8e903f236c3fa81d3103d1966146865895ff31f409c812d1cf52bc601483e095cb12344454acb84a209bc14c4ac98dd60e5a524c6ad0d562922563c15f157b005c55e4ac3805a005c313862507c127360d1812286030c044e68d5c843306e41278218957b00b41f04aa3805e00b417083a8951318a40784a798c02242a533c6e30b0529860918121016e005c0374a5989160eb40cc4a5594aa2b640d6893094ab06cc0d5895c8ed710343b544e9874e13a2529c6db04c9293e31782649497112426c4a4381ba3234034405180a207ea520c48d089d28fe367862715a528ce0f78a229453113426a4a2786463db2511c3230f11287e072847b1f41286e3688c56916b01444bd44c980c20d2c07b803089570394255440980ae41f21f9c47f07420fca079c0f3030e05221e2c39d081213241e24301826604b470842cb85960c0244fc0dd00d121e64728b8511b1208e45a8822907b16544f84823904622c40218c869047208c50d8061107a046402188f310f2147c44f810d0d96384a41ec8f3107a0cb463c48b5916a1b044044a1b916a2024030805f09fe25d22f4c487036e17a2452c3ef07e23e22404c809114928460e88b8491971a6c346831c9013202446586ab10121afc4654a07897227f621284369013180440449fb847e27c63148532811300f4044486184ea21824d0c62313411e4e37585808deb18c45214597834a165a208c0d70821035606a8792866f034c19b45e98b7a1bd406142b58bd20e22152c2b5054a033a4f7c2d505dd133608484cc93db0324065865893d33bac7618e050df23b5a238c07b00fe11c24efc07d00fe13623bdc07d017a02fc3bd882093af039c05149cd8266049c6b949c5817a15aa2ecc5d90d3d26f625c84bd1f0926d616d8f8492ab2554573492f806205541a548a3914619c20fcc1f9125d26c663b8d8b18f6357a4d5c3d708e526a612783829343192429947a19dc21e8475f499d9dc63bac1288e0492f701fc4bd4467834a0d3a0abc15708cd26662b584da931f0a1c299498d9d86381412a8eea8e8f01043a3498585a20bba4bdc3a7006125d64ba8e331ace04b470b497592da35ec0998e6a92db049c0948d9292c31c9400541c5886e1a3c34e84bd1e4a07144adc31d0f1e0c624a4c0b71291255e146865c829f053c0be487d90fa27724aacabf06a62a024a9c44508d5227644e8d8a810b05840428b6682a7054c298494f92ae0d8a497c2d305dd24661d282d28fef145c3fb490f863a231607d869e90fb2fcc1208abe85a70b4c16a803090e30b6416d80308fd315445b047e78fce0bc416980308fbb054c0be479b813a11ba289c50b0a251dde594849f16a91bbe35b864585b60c620b3c1bb02cd1406048817e88cf1304298436989d61afa153c58f0c5214cc153836902b21f741a5828d034a1dea153c58f0c5214cc273807f0d460c9c153836986d218a404e82690b5a11ca1b4c58f0c52139c299848f0eee113a1b3c36706d10a9e15381590fba0d2c641876e864f18a43678566854f024415a8266816b20c45b0850315f9007600e84f10fd2007427880110c8a118405a8501003a13c423380b50c8a004423082d7064e1bbc5198457076e0a9a193c32716462e7205ac01d09e2119c322801108c221c405a887d0f3521c600e84f108ce21c437789dc90fb1bec462487190e2119c4878953003921c605a84668c8b0074438892f0c8a2fca438c01d08ce24644a7887d12aa13dc4388a1692ab3ca45b0494f803a119c4a789dd12a713c4377494f88ce0074497894e8c8b1444322494f921e246648c89438a2214145b0492f803a13c43778466923313c40088919170613e45d249198dc630023cdcf7d133d119e00e84f108ce1e6c0088461123214065928501173d24662788cc708ad23164fa8501142d1e6e233879b0039225e28c851115f921f62888505134d1e6e28884888c8b14145ae44899e521f0452a44678c8a1e6c23384888f37007427880110da61e6c0784461958611823f9c7f31063143c27c8b088fe72d7c2818afa8c8b007427882d1002215f4322834d02b215b4066837b0f391fa6008867b8dd6160a25ac6ad14fd11861e78f770976160c36d846b1e7e15f200ec6c300390f460ac84d8803b19ec5f9801d0cf60f4425a8a3b08c224ba3cdc6db0b051bbe008867d8dc620c233dc0110dc612d42c14555817202dc1bd44b5803a004428e83d117e6004428e8466891315544ea4467921e2772218c3a507d10f4616883d087770cbc4c842ed850a0dea00ec6c300390aae26782ec803b10c400e82d705a2246200ec6ef003a0b5c16886010f360aac23384890775119e233801085570b5c16882aa891312d433e42ab942212cc33e401d80220b5c16882c30912119c00e8601055619ec3f4401d8b0e28744aa87f3136200744c247f383a623140e986fd1495119e36980f10d3a056423384d88fd312d42c38c9d0782266c3f48982855712d42c387f313d60aac4ef45c18c761702244c2d1091226ba409d03709591f0e4ec81d3146d19f626583c1102510c633e86ef1706) (ReplayFast.packedGroup 6 0x6ec23a80f71b92087400b80c30b7a1d245d7877303260c1c6f083a1091a3772183c47501760fd430d840500de35320decddd1bc611d403a821d00b61c840568bb11fea3de42a686050c22068429a8de10922376c2de83a10c820fd4250843a834311d40168017087e10f41d0839f08b2376c6ec83e1083a10640d08d4c82cf03dc6e480ef037a0c1c7dc8167092a123c2e98de082cf0c1c7dc81bd07ee03dc6e482231b9e03ec07c8c2d1856059c2d885d11bb637440c8c191043a03bc01681bb067a2ebc474814d08fe1d042978ddd1f9e070c302824a82cf0c1c7dc81bd07ee03dc6e481910446373c077802d081213742ea8ddd02ce3cfc6e8852f1869175601681bd09ba312c6ed83f701ee372403a821d0322088c6e7805b08121c8405683a10cba0014302878b087d13760de83f701ee37241118dcf005a03ec20483071f7203bc6f084dd0ba73774428833d1ba1172e21f83a1090513766e48167094f14c40e1416780b618140b38dd08907312c6ed4409989611e46ed4307837a0fdc07b8dc90322088c6e7805b00ea03ec07c821d185a30ac17c847908ee376c6ee85d114b106f61fb8de3081203dc6e48075043a06441118dcf00b6120c39080ad005a06f46f083070b7a376c52c83e91bba106c29a84a71bb106f6241802d0eb6376c4e682231b9e16f407b8dc900ea08740c881bc8907121c2418c328813378c2d8830781ee37240c882231b9e08746e8847d175d088e18380fb01f200ac6168c2b0426088c6ed85d50bba1a7a111cc2b185a03ec07c802b042613746f182231a9a08844024303830e372a10ec26d0ba6378c0158409043a172c109421d881208746e982730605174e62284088af3103c37b44dd8ba61762204cdcf04ee37420d0c005183a3fcc6ea4185831a308a002c6f7030a00146ed80cb082e10546394185830a11ec6f081a1191a35320d0c18508ee37740028ddb0342377c21083768343061423d8de1034632c46e34185830a35340028ddb019602dc0d0842107f60ff600d806e834331f46ef41859b96061403a8dc9033632420c2c3f703422eac6e7818508123fe21fbc0df0ded06862d880051bb606846a68423000a376c06583a2834316c40028ddb030a032c26e83f707fa2ac41d28ddd1bb201e40d044dd9756373c204c27d1946375a1fbc5b118f600146ed81850832376401d840900f2320a0d0c03b081100165d58dcf1966371c0d08dd704fa372c07183f71a9a103c23c80050b7a378c6598dc71b96038c0cd8dc900ea06145d58dcf00b606846eb827d034637841fb8d4d081e308c32f80cb019232a21fbcbab1b9e016c6598dc71b96038c23c819b1b9201d40c281a11bae09f45d8870507ee15e417a8a6087ef11e46598dc70336372403a81851756373c02d8dcb01c606846eb827d17623fd40d18de1019603242028c230cbe10ac6ef84dd07ee212c2d8865b1bc515e65d58dcf016e01242bc4cb39b9604b437b4cb1825e372a654c5b10cb515e62bc8dcc994706846434c91825a371a646c1a3190f371c0968dca990729646ee4c7f81ba1bda181c3031bad1bde37b8d4c98fb372c6ea81390476353263dcddf0272372a63bc3af086d311613a8c44843b08746ea4c739bbe1e5c6ec4c6f81be1022625c493033104960d08124988b08846e942238446375261ac33d0299231607c88c49867377452c8dda984711ec79a42179baa085c6e64c15831609cc3054c018b9229625dfc0df00d10c1e1838dd486070c0c6ea4baf80ee3342402cdd304ea039420788051b9e2eae1128dd4973f030c6ed46f7847637522e3c0e508fa198425686f70539170e2e385c288c7106c2314ab3880e103c6dd47af8c5e0acc132416f82de1eba556cadf15660d4c53b48fd94ea2b741a98aac82633aa46c581311cc904de09881370272383247ccb9f11fa043447c4b9f820e04244bb49f9821a27e25cec4790aea103425743e5809e1a8c35283a707c926664cc82688e3b013c38e4b99874e0f8a4a3c34d033a0d22486c947021a24325c8c10d021224525c5c69b090903f607e815e9533297454c835315992a7654e8a6506a62b3a1adc58b06b52e1e03f874c96ff18c45bf4175820e05d25bfc3d708e11dc603d877093330054013899896db146c26b4999856607ea05ec0c1017a01fc03e899896d709043074b678c521db23ebca9b0fad1dd603e8774961b31fc58649c58182271254dc07d15350b86017802d05c12a963178aa496cb0f5c45786f496c70a141a6819d019d1d3e03f874e83ef18cc1ee81f696bb1c9c13480e901410b262c981e30de909960f3826482070b2408182e6968b2d145054a378d421a943538a37021a2dfa5aac40f19912d461088602969f1a2436e807b0fb6099c0384b4d891e13525a5c40f1a812d161e189fe901b20342d04b3d81ca0a6259dc22107252cde11c8398966b09c41024b33812a09aa597c23118250f9623283e4964717fc35086a504f51c7635186a50e392c864a5810d122528be0868a14878b04345174045808a0f1258cc3531ef60e0a4ebc09104d5268614885088fdb0c6418e81a1121e047a3abc3d708a51bc622487ec88cf067c23341b981ba09bc0dc8039049e0a643ab81d880430e0413986f0803300bc01380210032214a023c04713ad236e4b083a70015162624a86588773))) (q (q (ReplayFast.packedGroup 6 0x113420147418182112c26d84d90ede1a6420147298dd60e4a392c6010a4d0f1e1e389528e4301dc1378bb08e3f1fdc27f8b14800f3c347618f03000e3b5a267c69d097612f426782f08def1fdc583851517191bd60cf848d1f0e00b4392419588de065423546cd876e1ea2346c7570d321bd233bc01515e119b6247844e8cd304bc6aa466798ca1f32332cb91129a041c506465d835604dc6ac41dd83ba07a401846418c8224c2324cb210212041c505464186a6247a0afc0fd1ebe057a056c1b7001e02b2092c0f90249185e27888471a0e1af22e2c6b3150109f62a585c4815b09f405645e981c62e722eec0d7159512ae23e84aa803b167c00e44618a36118223fc47f193d174634285d087ef1ba41fb44018d9e10022e3c63514351196316846a862b1b3c54442b7856e293a079c16b01e5066e0cd8fa8861b0b6c487427988fa226a0fec0170e3d04ae095896c83b7225c3f941a9874a31da0c8c37708dd059e0168121061a0c5413c40c383b6160a003c0c3000e3812061c1b701863eec380803f02ce36ac007811b84723baa003c1b701861d243b985bd02363bec382875904fe07440fe81a91e1211940038eeb047a03943308191008d06a60db80c30e921dcc2de811b1df6013c2f487050eb216bc13f8487074231042ee8dab1dd6039c07288610b8e1b340d48ea88bd306dc06187490ee616f403980790012239c7028f090bd21794202811b1df6176602783a708ca0f82003c5bd18763eec38085dd000e059c2ec45dd8b7a30ec3a487730c36176611c8daa871f0e3c36f45d58a863cfa2e9c5d3081a2aca2e9c6770826105c6dc45d18d1a1a6c34983f48b970d4c16545c58b6a00422dfc6351a1a0b722dbc6a30f9116362c686f48b6b18d4419457989661332165c6b302320b2a2b6c6351089151e31982af109d08ae1ef83e303b3013c237410397da2fd431d8bf2801f06dc02d8255007e01cc3a0800f0e1a151c2a2822b020607622b0c6eb18ad144e28984c315e6140c5ac42e185c209e209dc1190275153674f8e6d025a3672109c23d0512084a2a5c627106503de31280f68a2f0edc3fe450b937218044cd44e384061a6452544dd848a1d32249c42707bd122e2b6815906f9121633686670dbd120e032891882cb057c0b2819f09a9118e04082510f4110fe13c83fa887b24340848107140910661a98ac08813090444a44018c522b4a1fbc62f19e504ee083813a87eb09e41f443f394aa3aa20a9c56102a50e7e313840086e718a4134433f8d9e2ae219ec64910790c8e3268766860f18d41354215859e288c1918215072507ce0f98a9086073ec422d882c822f045c18185110a2e2d62181c117171a045c2858b5e85f70b5c4da429d8dd60e52145c5950b1e180a142c6e5167625a2117c6cf0b1208ba098caff02610a0e369901706f1092e29584d6844706942b5421d8c52139a10cc031042f166c101c4490ea5076e36d846a837b18d43cd41a188ca11520bdc19d02f50666071878681630a3c32d848f09cd001600280b0807700ec20a8bbe803f17246144005803e001408f41938cd219920c8c24d0539059e2078bbe829b06dc01c8bbf03b605162a58706823711e4203872881ef163c24040ef874a118a058ccb31b8d007e37b801f190d02b617d8202803f00b408d8de30162120c00f811b1bc60a2c6e780ad1ba214dc17a8005024502b600f811b1bc60a2c6e7805b01ee37241468dd71ba20cf40dd82871ba631fc05680cd00ea0874077802d0e821c147e78fbd1762092c0a6847f0c0a0512058c01f0236378c1458dcf1ba206ec1438dd318fe0a346eb80cd01ee372407d80f9043a30b461585b10ba2376c0c880b10409046e00f811b1ba60a0c6e88dcf02ce1d040c985b111d1064e0b38741003e046c6e982831b9e37440dd8b9f003e0334016819882cf03dc6e4801f0236374c1428dd71ba20cf41418dcf037602b4066821d01de00b47e78fbd049605343028609028b14bc0e18ddc8237046c6e780f71b92007c1448dd71ba20cf40a283811b95051663f8219042d046e23e8c7f0dee02b407b8dc900ea087400f80cd005a001408d8ddb0b7a16d417a8122823706641fd85b1080a3fe2056c0f70606372200fc0fb01f200b46168c2b015a007c6ed85c50331007e08d8de3004a007c00280ad019e03440b38dd70446373c07b8dc9043a16f424381a08237009400f8005015a033c06881671bae088c6e7805b01ee372403a80fb01f208740168c2d18560c1c302833f1bba06f408d84090d3e2e2c6e882f5037614dc3a087051f9e15745d8824b028a064a08dc00501ee03e40b3811b1bad06f66158c2d000a03dc07c80fb02ce375c183833f1bba16c42e881bd1bb50cfe30b811b0d3d0c1e05681671bae03ec07c8c2d1856170c4ab41bd804a007c00280ad019e03440b38dd70446373c07b8dc9043a11fc0d0c30300ea16d417a8738832718142ca85ca82370c4c24240ad8446373c1fb8dd1037611d40b38dd700b603dc6e4807501f608740778005060e376c248848b092637841fc8ddd1bc6064c29a86091ef21c840de811b06e63ecc05685370342205c6298a18860f088c6e783f71ba206ec23a805b01ee372403a821d01de0c1c6f18495091e37846ee81930af20be45d886cd1f723fd42db85bf10a20fcc19f84e2860f) (ReplayFast.packedGroup 6 0x1ab2455c46903051ab667a82d28ceb13c42c181168aaf1af433a86ad14ba155c48f41ff865e1a7425e84bb03fd19ce1db867287ab0f543318b6c8ce71afc33986ab0d5a168453147f38fe61afa452c121097a135a0cec19d0e2d136e0aa803088cf056c45284db0d3a119a452c15b09b1226e0ae82de913325242c0437d93da0df2381c3bd16910ed61da8702910b12f444244c1898213523c4c1ef0f1122561578100912718cc2b3488583e2078401848799b56391c0998ea890eb15445e445118a2214145ad4873831e0652438c017014521be5498ac709c9215e42b831c90d7198c34f418f816e063a431c6a50da212e434f485986de0dc40674857859e0c1417748538cc60f6422b48518ad6067c26c48478a322c2241cc365072920d62af8792828f0d941948146899f313c2674829989e20a20bfc09d02fd20a626784d68f630cbc3d84651904e2caa327c64f0ca2033a20cc829148a20a420c8a8290532a3c1a98a50827706b427f813a904f292435f42a385460ac40674823809e097a152c1510549207640e845d08b6380240ecef908be380a404c26f1d95200e02781828fcf2a8c1f047d9903205f23e9c90b03051f2e0ce817c81b70aec06d47c981d202923e0c1ab0275004e00987c88983004c26044cf8026133a0eec01303b91d0600987408b7f004c2df44dd80261372191c01306451efe00988b48f47004c5b147998026248206dc01301b51de60098852854b004c152476f802624ba3b1c01312f5071600981c483f3004c0fc436780260d9a169c01305a51c7e00987e68e07004c43842dd80260b7237bc0130ec51ac6009876e819f004c0674031802600c2331c0131e49195e10089f08b832c9c57684a31629152e2da854b003916ee353833e8aef18d456945578a2213322a2c1db0d8509a631a809d04d1145e4d0866284330f6410c44ef8026292c0ae8a3d0892188c26e84350ede10b6047846e847f08fc10e43f18c4e112410184350b2a1d921f7ca3d0d32080a155c4950ad5091600984c1145200c210cc01307c2292c0ae82188403004c12241ff80260aaa0ebc091029506c638f86f6834f0f242294149918a047a009cceb0c02004a07ac58b0b81019612f8182802731e411b801280c70cbc02fc22d05e5010e27586bc8027019402180f50026018c02f8149065208f42fc81d1104e23720a4c5ef121903d63e080658086004c032805f029220740d383291072075c46c81b1193617bc472858503fe10b447388990fa6221465380f483ff23642f7851711c9075e2fc80428363010c0a48013034e0ca441c86fd1039069e031805f047a17e42f781d110f105262fc85ef11b22394009832f00c6017c508823c827b1ba4422404399d2010c32b410b8a5a04c2080c6eb073103d654287ca818f3a742b98ec4818b214417840619f761c0444f402381ea008a02ac52f089d008e29781488027018402a80c5002613c401140618026031c02ac3f10b76004c0eb80550a362024458817d027e410c50388be80ab216400985bb18f203142bb81d70aae22640858101021a20741928839034e018c03088b10232397c63c8013018a16ec2bb81d71132155c086881d064a20e4458811909661ac427884ef18f2004c06285bb0aee075c44c8557021a2074192883903fe046442c810b0202069c3d184f1008601541f785450e062efc09e41a78f460194031806100be015409981270362069c6bc8d6f03fe080445288b083af16ec00981d718f115de0eb88e48aaf16ec0098c7903ae226c44c43f18b76004c63c83f10aae075c3e5455787e23ca43df43f187e216ec00985571012148406284f10aee224c7b988988aef0fc42dd80130aae202429084f10212226c08489368aaf004c63c856f10460ccc29343f18b76031400984f118f2147c473832507e220d479388e487e3004c2dd851b1012239c28f84f118f2010c032806300c2017c192877910721e8c45888570232397c6b58e6904020fc41188e5d0aee00e42ab8c6e8ef31aa47c580128cbb0bc434e84368b770314021886f002616ec0218875018f13c47b940c58086031406341d786662252062ccb90027010c00981d710de031406346579e52218a0ebc0130c0217bc06288e4818f17b42f78874818b010c0098f29115617bc4314023908e22aa009cf7f11e6180448c8f7f0b6231e402180c7018a0184011801319d221ac2fe8333065a08dc118858510e6200c4148b8503a6075c3ec892910c6208c08c865d062a0c1c672865708a20f8431d8e871d061e643bc465d90062164030805f0cb924a63f2880292333dfc2fc85f719d11ed61a989a91e4119763da81070cba25d2183c09d060d243e0e88a90921b3dfc41a48e78a36208a44dc3431161225e21b869d05dd225629088228d6b1ad41ff4877869a0d2c34d82d7034a1c5c4f848518d3a135a427c8771449212e1278df8874b0e9420e80bb07f520167558e0702da3a6a3f9c6ab1a0d023623b845d095240dc04647cd8a36115a3e4cf25086d130626084bf00611ea623c847d08ee3c623cdc47d0cc212ba117c22f00151e2e10e848f13e1091e1f68b0c837706ec13b8246832f065c50f471980ea1c62397c0390e5d1e1e0ce834701f91dce5758b2d07822d0a320c64112511d9e2a88b088eb7043c47144f7942e13dc50647498b32)) (q (ReplayFast.packedGroup 6 0x2aac56c835314dd0eee05c80bb0cb502fe14782010c2a02fc1dd42c18b321d32143c28705811ad639285248c332e046188b7c8b830f0447e87fd1559122647e8a990912324a286c5c10c322dca244c9550a1a122230cc3bd07822d1a2e0c3bf07822cc2120c7f5048221221a0c3411359158678e85c0888f3dcc55643db8852114a1bec6e307fd0d065bd8341152d0cbe367872283db36d42078f12829b05346da41df91722ac421a4071824226c202fc32f00e21bac02f4071865e289c031837d03ce01c40f681df11b218041ed8527084a004a1edc23302610cc62b183308087158c02183308777166442b8f430cb50e2e223875286c7123421a433f8c762f6219dc3db0a610cc678582cf97a62eec2a88ba4851b1b4436b86cf0016236c1b141ff8d9e1b4c564833b051a3e7a0fcc8b105e1053620a8f10816b053420a80b4829b36c42078f0e80cb00b41f1406380ca1f4c031406580c605340fc8065066207fc29288dd06620bca0ffcc4f11e6225a032c06303f21b9419882ef0d2e315c45a8065102d07e60a680630d4e0cbc2958c4f02020a7429488971eda060c0be88b51916159c479825e829b24bc0a641f5982e35ea0a6c14d065e07d419783bb0c060b3c46c813083eb16b4179414d83fe1e240ff832f03ea01c40fc8591029a1b6c0f78480829b115c33d827b06be07fc19f81ff065e07d403881f9003600bc22b867b04f6167c1c581ef0bca2a84109825f044236ac7618ee31c0a3b5c129814c87170cbc22b867b0ecd0cfe3188c568517209c2e041ff88ae076c1dd8603065e0b3c617865080c70cbc03140f58d3a0bc205ac4071b65018e35380f5067e018a041ca2106ca206418b406385e6018c07a81ff016a020c0f7838b0fae1862041c28b0d9e14ac2b082f31586077c11687bf010507fe17980b500c607bc1c587d703fe114c46e852a8c230ddc49a45d386ee30a430840f581ea0bca236c6eb04420e62201c9291b390b3e10882ce80e32a6c03840f591ba03d21c5c60304360b3a07ac2f307760e2c07a8402871722fc2e98579165622fc1c541b188da06c22e9c0f50a5515e637286b488db1fdc46a438b86fe11b41c54063865e0bcc119806281071784273406381061a9c031833f8dd20cfa031c32f00c60bca201c1ef0c05018e0f7840300c6205c3014403865e0bcc2f681db0106289c2f281ed0ba6100c41385788ba716541ef83e3074e1d4a201c5ed0a52020c2e983770b2a172420149359852100a426cf1d16a6127c5e74145828a2132494c40f1da502c605885329237215c79980b10b323d0a42bc533086a01fc100481786621ec2041c3bb01051d9e13d8c2e8107020c1bec32f05e5020e1bf82e3010607bc1be893486c711cc1b1408381061aec0ed837d117e28cc3d545cd8b9a10fa1bec6bb117e180a167c2cf0d720c6416786b910ad0a36146837c87272c443b38b16820b2bf458d8aef020a2c42109c21307251ec6372839888db020c07a832f08d913363758f7488db13343758b37099a1bac0548c570f62246c47d8377125211b440b8636925301ec0ff8436923716ac4c28f6d0c6e01c447948fb926e3252479c3c911e5133626688d58a2a140c5c6461983fe135a266c32f0a561e8c2d884cd1e06103c6d5890b0466089c11c8e051d863b5c7758609836e003c59a44cd86ee17247848f0d0c123b8a10ac631108903d619880b58dca017e02f8398810702d40418579065e24a404185290dd61e8c2f280f5059e1ae410a821110ad03d646c8e7b01ea2d7c08c8a5a81eb03d408c896881eb20bc53940838bda03d40418331144e236414786191cfe18642fb87b111f6133408c8b0115162dac4cd44cd9306235452640f5810617b414785f70662289c46c80f5099a20bc5cb44cd8bee12cc49c882f099a246a49cc5f7023239fc31d882f17b103d619888fb0bda289c46c893b1272046407a493b851e30c473f4939952a17b43d88b5b0812269a07ac0f514ad020e49d8939160a020c57c493b970224ec2fb882f172524ee4b88083170124a619789288af315e458349299252144c2928ea917a606b44b949298a4a24a22bcc93b0af22bea4b4c82f1729254e24f8b52926f323c2038da4926b28d41c5c38b0c022fca3d1c1030f450e2e5718bf317e22c941c584a5179924c61e08679899619e42d0492f866224a637283ff0d220bba1c5ca2706621b941cc8395045a0e2c5f28921834a160248fc505137524662828b968ca7194c35f46738ce6115a429c62f00f6266413347718ee21bdc4eb80ce8cff18c45bf83d70eae079442945698b0e16842b4867e921b00bc15981dd149d23ce35682ee91cf07445b248e5994e1d8c0de47b58f6a2e123d1c28f1e191e6e3538a5e899f133c21b414f8242053c091476b8ea21602356c69d0d591716072879a866f1aac2e2430b81c61daa103c0e3040d04961858124865712ec49a428586560a1201ac035066d118e03d87a285230a4423140e181c230520ccc18d033114463148b5c89f3144427c476b88f21daa103c18d040d132641084c88ef320843bc40f58d5e03d20fcc1f905e517ee37385fa91bb08b408048d993de04820e3c947038d21be065886e87ab0f543e348c58132014a45fc8bf059e1ae4192821110ae0c6245fc5ef104e146436148b583da0bca458c69d126a) (ReplayFast.packedGroup 6 0xc063938373071601ec04d82dd0ef2196c180432587161b3c4fd834906961214192421984323d4a1a0c449043a08fc34c834087630d244418726810f0ec42f7808700bd0ec636183b109fa3dfc5cd43b1810e3dfc5e44175877e2bda043c0870762288c14585e712ce24640ba408787de0ec414586bb010e0fc420cc5ef06d1021e20c83b114460b04043880f120e247c0ba40878652146c0538981142e021c2828e0485830b043614419883217bc27589430d79106635d854487e30ca415783f116a208f21f8c2af0a82098a1f7c5eb0bfe13ac16086bc87630ec414586c309e219ca1d8c035076200d43328cba876313dc36143ad804e24321afc6a5065d069e25d81a6843f1b3c14180cb0da60dd410889571f4a087c7d680a882bf1fc40af419780b2065a0c2c0350e6d038e071818486a71b6c4904245845209121a0c4ef07e20fba199c0bb0e810c9603e85be860303a423142fd905a1ff45f340c5989e20d406241e78a22079c00b801b15260bcc34d87c485e708743c5844e85e31a9419342a5847e0d2c4fd848f0549099631489f1128e193c05840a7814e0294549826485a70f0c1df8afc810f24540438a0081b31d8c260408d81b20232160c505108d0a5e28d8582851717941b440fd897203f4431427b90e2060a132c6eb1131092e3229051062d068e0d184e4840b189436786a30acd07e6212858283df0abc12e41ed962e12845a040fd81fa0cea0f3c511009e0dca0e4c3a9039106ee29b9009037507260e483b082cb18bc3b840b3816601ba038cb5f16ee0fb457d4035806a3db4038414d860238a46c481291cc5051619185328187030c5c341138062113426e40c38d32277a02fc7f70d8500d619280350be6017c0618165006a01c419989550bd617fc3288519088d030e061805f02ca0dd401a8071028a18bc0894145806a030c373805f02ca01c419985bb0ab5044e089879a818701c4199816501861fcc01a814d028a1ebc43e40c3806a1ebc0614145957e3c8454040c380e20ccc02f816501860d4c4aa86c11539030e03883330186017c0b280350bd623ac5548a6d15ae2f0c5e387b51391030e06180710666079c2788829022d030e038833300be059401a80c30bfe19442f5865312aa05145f1886517d9030e01a85ff00e20ccc0d880c3006a188c16081ef00be059403883330ca20dd42e0852d047607b20f7c05f02ca01c419982310cce0bc20f3c0c30f5506e63818b1a828b2cfc4a08f631589030e2f5803580e20ccc3f98bf500be01c419980c30fe6051401a81ef0ab618cc13d4145829a030c3f9807106660514081873104ca27720a6c05f0fe601c41998ae6828b179401a40c380e20ccc0dc805f028a01c411b8333029a25545738c1f018627720dccbf5029b00d42f28652828b00d40f78a90806b01c419987f317ea053402f81f90fe601c41998103040a0dd44aa828f006a092c0f38ec9049a101417181b9046e089411d8ef11dbe36dc14b8039028a01a20dcc33300be0b8c5708adb0c1e08dc11d8ef1037236da125c7f3049509960f38a9083f3059402f8071066609940f3862903f209ee55f8ae716322a02132c0710666059402f81f90497255442e4205829a01c419981f917da2f8c2c2890f0b4507e60a6865282cb01c41188a9082a71bb4197414d8bde00d2062c153019d00d60388333006a180a061c62904c902d62e88610806b01c411d8035018a01c4199805f0462313c54882f1016a20a445884f10ca21b0c13d40b58ca20dd41ef87f312aa313c3e784830aad00d6062803500be133c038833304622a4417887f312aa19441ba8c4f016a053446282d3075a14a4061414d92aa19441ba850d03f10316038833300be1a9c11b8231044a03145488375029a08144aa82fd0496197426981650c72170c4f68c110f220a2c3ca87d5187e2fcc493896516d62412145c32b05e61ab20b2c65d0516134c5488abd0cee11540b28a9112aa0dd417886910d36177c241804f187e25ca145c32b05e60f6438f424b80e208c41998205029a194432e824b04f72fd42508b5684970cac31383d90eda1c7a102c617018907e67268db102663ab20a6c071066614a406240f583f22e92062c071044a08c411b805f0666031407a8a910ca2122420c40f595220bc416180f50486194424487f3068103d634d85b10c4e139c328848906ea053428c80f4829b3b747778ec704e206dc102800f1c1217640a641f982322a0207ac50f170500d6038823b00e20ccc02f82370462089407a81f9152209ec296835f0dda0dd4328824b02d2315c3f989551dba3bbc7638db5006a3824234814c84970dd42448eaf1b6a04cc72741f985e607e207ac071066603d413d828b0d86213207ac07104620ccc07a824a85832ac416081de8ccf0dd445887f312aa199a392cb9908dd170654c85c111f91906025806e817f166c05f455b8fe627743f98bf3157e2b9c2ad8a808aaf14a40ed81ec86832fcc5f1882f068110661ef84190ca112263208a990212122220cc375083214a40ed8f108833143428c8556848f190420c8a9d048e2ab2274c3c315d102fe05f885688ab1154274886f100d1c8e215858280e301c417742f38fe623da16ac7f3150101c6179823305aa01c232dc0cd1a0518565f187fd17d9131e26884c709950e2e2cc838a86a7)))) (q (q (q (ReplayFast.packedGroup 6 0x46c1b6816301b611d415783290ade180420281750cca357c1168e37010e1164397417588ea10143248e391abe38ac4d88819023e07f470f8e3700ea061c71e803904ee31ba0b1c329020201420abc051065211b2069c0510066019e375829680a3014411c8329006618040698527022e391c68d805100ce03f41c88601022e0ca4293836d02ae01b41b580cf0cca05a41bf8233084627a400385971699055e2b18f0b109e04345b487e916dd034e194803300a21a9403380fd018f10ac1ed4067844e014601986010652014408b852710f10146019806706520142033c22100661804202806701a6055c08b8527065236ac775837f0262391c189803705b2227c84280c682af00cc19480d300a31a9402880fd8d1e122207dc3690205034e033836501f9019e194839080a327f426b4033806608e4194810100a100ce0ab832901a61ae402886eb04220db40af80db0066232c2c0849500cd00ce194805102ae0db4019815f023e03ec0b184d703b621e20b1c15706da047c19480510dd62c7407d8819006614a43528437071e05f41db8abd08d205bc4838967192e2452069c0510066034a0afc3290201034e19480d30201055e028811b8dd620ea08ac02b002e07ea069c2bd0c05031e76b8eeb04e236ac11e80dd0532093440a899c80a300cc0d8852b065201444858e05018e16c41088ed706520dfc17a8ee304121c143ac85dd0235014601981b10a560142063c9910c0502d63328e4680a30ca443c4033816a1adc35085ed06be0db4194805100660854142837f018e29e411c8233044e13ac0af86651c7e38e470f8e37000a38ac0b686f8818f0ca405a86b70d4217b41af836d067626c205ac5fd0652014401982150bda0d7c1b58401016a031c53c8239044e178405888cb103205bc069883712a2257c4568e4481a70ca410a85fd0d76034a063c05106be0ca4200836d06d60454275815701b6031c2af844b09a9031e1948401006614441af836b06da0a1408a85ed016a055c3e4821507be058c0b788fb065217f47b48401042a13c435d80c712662424086817482af0ca435b82d90bfa17b411e85e103f602c400b811f119504561af828501fb206c19489b081a719940ba40c795ea20dc6218b0a80a30ca435b85ed0dca3da4350852506be0dac1b6848509d601444228f75019e0294063833b163a0ca435b831d05b617f47b4852505b2141431b40c786da3da429283290d6e28fc31484c702ae08f2028c329090a1adc1af836d0d4217b4028833b075e08e44d840a5822a10da028c4010c0a0a141b683291ed2149435b80fd02c6158c1b585ed016a014406382bb047228fc13d80a511f60e4c76c8dad1dca381c762880504ee034c38d40c78c0a0a141948f690a4a1adc07e81630ac617f42f6837f047a29e42f080b10d36256c00b816f00de257406880c719320bdc3d08906890b08841d7c3290f610d7e194848484830904476432b892216020f1c1e303ee1f1a0f1c6330b26078c24041f78d3207dc33142f196260fb45de42b18ea229641f483af09a90aa652c843108d5085635b82b0838b1bac41c829d0bee0bc40e240338cf60aa40198528838b13bc08187ff042903162fb85e517fa0cac1f480c502060a3c5958ba517da21f41f68ee6818b0f5c07b81f1038900ce062803285530d7c17882a883cb0f5c5b281e503e2004a0d3c1a70d1a22143ab40518d6e0b642758051086d131e35b82d9102a060a0cdc19b02f912163728394876b1d8c237436f931e246a158c6e30ea909961e084c6828b0b5c159862f02960d241a6809106e20ed40a241d785ae0d241a6836f076a099415881d6876b16640aa820103ba025c1b9403389fa00ca062c6eb163a1b3c51f80c482eb3da428e84f10c0217b401a8175076a24c47b7848516061bec4f543b5876a333c4d741759ed213c430081750a2224c47b784e909a112164988f6f0a1505d67b4851d09e218042f686a1006a143c0ba89af03a61212288c6a10a1f1bac19744f7821a27ca1daca351412281449f897682eb169c2d1858502e90cee0a48f5d023d0a1616b8365050909ee55e811f136103f619d80fc82af0b640be822110320c7417d815710062a4a04cc6ef0c5500ce3758bfd0d6e17b43508101053a3dd427b82af044208e406d818304f602643c9848d092200cc2b384eb08d2143c46583b50639143e350811f1eba1d8227ec6eb09f90cee34c88cb10320cea282c32b19ea3d0a154c6eb1322040433d829d09ee20e4157851b0306036c27787930b12124430186eb0d7208442ef86991eae11a421b40c58dd604047ba84f710720aa4110827b09d6031227ec10109ee20d406d435f8a3a3da2178c2f10dd620e41af84ee89ef0db41ca415782ae1f742b5849515261d241f044ef8dd6040414e8f7505520db41f7827a89d71adc35084898d321a743f641a39032068c24444dd96ae0f0c5c144cf85a6231a143c3bb050d05d62cf8773078605d2260c561179e254c59343ad875a00c2244c4b9067512165068483926227d2231c0970305115611c8233060d111e00a802907c611c216cc02b05b208344ad439f8a362b42155c2b3029509161cf86990555055e0ab8244854b0a940a5439f88920f42155c449073e1bc423382aa823b04740be43f18a5219ea1f7c4b9018909ee0be827b1f09) (ReplayFast.packedGroup 6 0x3440e1845908ba3b541d38ae5039614bc74a81871c7203cc7dc880905f1070e0468dfb00123b4c00080e39d3e11e401f80d1031e15bc25480d38efe1c34101408d81ce07f2044c56f031d002600080bb19ae336420f85cd0ea100060008ed90ae63a7a000ced900023b4c0048dfb1d3e01cc02e847b007e034405d818d01120664823877d03de3f3c2548d9d08b2117422f80eb1daa3b44766804b08520842044c1ef01a500260008ed300ba3b6401f80e91d9a3a7c0048ed500f2022476d82750cc2038a044ced91daa01e474f818d01d23b340738d9d00ba00fc765826f0492038c2d8865f0775002674f818d01d23b3402e847b007e034404484a908b23b2c137872100123fd404640099d3e03a476680e71b3a017406880bb00120e7482381391da23f3c76b804f084a0842046c03f01d23b342e28edb08f60344257865f01ce367430d85b107750226073805d08f603443be808901d20232000c00100da034e6ce80eb011b2024766406d83de3a7a000ced9007e00046fd80e701d23674766808d0b8a01b476d8ed501de034c768408d9b3a015c23d80d10efa022638c854d10323a52036c03f0b8a300476d40019d3e01cc76c847b007e02240cc8057000236740758ecd00da3b5404680d584a23b2a036c0571b3a01b41bb4089807e034405d877d0952117c22e8ed11daa1e5c1bb8ed7083a04e46ce403f8176101401f8ed708261034768873f1da5016602c8e6c807f00fc202801f007e02ec76d80890f2e3b42044c0891db211f406884151b3a03ac0738ecd1bf63a7c330845f041615cc409408988fa00fc20280d1017602dc3ef83771da23b541fd841500f2116c0168d9d01d6039c08f8e9f1d9a37ec736820b04ea01640c49002807f101406884031da603ac073805d08f2101c7668dfb1d3e3b4403980890e1a00fc76d8275208e061c0c48e95103239b201fc0eb1d9a017423c8e9f01ce37ec03980890e16038476787150b5e181c5f4804b01a2087406a8ed9007e3b541d0847f087614bc302870f0b1215bc32f8f3a807f03ac7668e9f01ce37ec1d38ecb007e082206ace9f031a035201fc03f17d201cc05d826f181a19ac0cc86051d2a3b642a181c2843b02ec22c845d1daa08461d3845107c23b2c30285ad181a3af2044c04b0416117476a83a7011238e2105c411041308cc75e40d588f2017406a4089841202242d68ebc81ab039c6fd80731d3e03ac76682331d7a0954105870b01aa38e2105c0d11012182a104c3e108b2080e4218e3883fb3a7c6ce81ef826638e20f0c15903f906861228010801718cc34a86cf0d161a4c34b86d10bca17cc0f5828f03c207bc00581a104d608e411b80a883df1a5c34586d303de09741418375043e08dc8114179856a05e20fec8770fd507d616888008227057408941f186522c720f0c6a309021b5c34f41db8fe619220e5c5431481071e202808308620fa4016812103e9071610581cb038d06c62cb818283531fcc53e41a78a5e158a0cdc3b30335068e35f86ab1611066e318879907961dba0bac32d042905be5ff8c1e8167005405941678d7e1aa458f41638b7a121c635415f84e216ca0abcda91b5a14d46c141418fe60b3a09bc34d0d360872098c689069904ae31d851681fb074c07e411b8dd60afa07ec03513c1034e23b845b0c79031620d8430816b25d409b80b5025604d46b540b5826e19a46ac40a7865610fa04ccb1b05a62bba032c01700c9020e1d183e901760ff2038c6b706f9017e0d483e880a7017c028400f84e2003a028c05100a617b40d883311c8e2a7c32487d30bda06c443c405380a2014c04181b100e20cc2041c6b709d60ffc36d84d70a26391c041890b047208cc0c1898d04d623e2041c4d7014e144c05a40518a5617b40288053008614ac29284eb0d6e0b643508437009601bc36380b701321d1416b814112b60ea42ce832f1579014602180530a56149402886b705b213ac35084370fb20c5c465831d0f960504186817d1ed640fc17d88e30f7e08f2028c04300a614ac275852500a21adc0d1831711960c743c381411ed614c2028c04300a614ac27580510ba20e8c0a080cd01960de404c405380a61aec2958227014e1aec29587f700860fca029c0530bfa06c42958331042201c61588f03153e01c472384f7078a0fb451740538086089c04382270422031430186a10106014c028c56300a2295444e40c58a4a144c43c40a78fb204c2043c7d91361020e1f481671361014e0d189b080a30e4c6d68e4902663aaa021c0330bf200cc145803300a617dc1f8832900661a8c02180fd00a6014426680a480a717dc194852b036217942f984c106621e8c2c7820280a30ca4019804300a217dc2a385e50be60714062897300a607840f885ad0025014e19485e50be60714053823d0d4603f421b85ab071e0c5c40c816e8087089c02140518bee14ac0d385f30981010e01985f9006617dc02181db0d8617dc0ed85290422083c19485f30f46163c31280b0808708441b483290066010c2a3821100a226440e240518066010c2a3820d0442014418483110d46086c5b280a700a616a41ee886a80a7014c0094051865200cc3948043842217dc194852b03622a7c021403380a200cc11c815e801f003c2d940338652055c0418051006613f40cd89b0806700cc02880d302ae)) (q (ReplayFast.packedGroup 6 0x57c0b2c2590f75057e01e852100c605a2084c03d0a42018c350810902be1cec3d685670fa605920afc07300ee0f9c0af41698fa605940b3c25701e1057e01e84f1021a265429086a10dd602341a1815e82cb01dc190415f914222a443f8631155d042603a8073021205da0a4c15f029223d401a816500f23c7c45b4165914220440b288110fc6223437286d304ae21120b2c3451081057e0a488bb114e12dc03a80790a7d05260a488f482b700d412b4149806a095c3688ad2827304dc2ec87bf06e504de314823f026e067421a4135897a12e425d802f08c600c2098cc550cc23182097c51d114a071c74240ff81fe2892092c941158a06bc59f402f805e18a42cd85330cda139a08fcee91dea0e04753411398b2316c36f410b866e2e9201ec335006a00f47b489e3007a044c08585791ed2180450b89f502320fb428181c71ca500f62fe811f007a17dc5f0411f807a042c7b481250bfa047c6678988807b04942fb8f69007a0edc08987fd14e900f637283ff0d1e3da40928a65007a29d4097860114a104be604812e807b04943728f6914ca197c08983ff0d1e15e42fa8a5107da00f427a812f88a6297201ecf031852174c01e8f0c824b042c3d941138bee1b941ff868f0cf6049408985790c0204bc58e89d2825f2e6c5ec8bc9163e074c27d826508a62de2092c11f076e044c2bc85f717b2325c4e9411f8dca2c72089c0350af228c2085c6e50c0217f408583ff0d1e19ec26b8b6f15fa12945c0410b821a1b941ff869105de285c30085f713ea302451540ff8fde2aaa07ece831b7a04b475a40f39cce36340948e2e81d3043444340518d6e1aec300832d0bee014436a83fe81c707440b240d987a6078a05fc595017d0356083817281a702f458d40d18fb6136c1a64061807201840af40bd8bee02f2061c1a3165502f659585e502cd026e42c8bfa812b074c2bf409392fe04344d6408f885e1832045c08b131502361a18c89077a2c22036c29b0ce101662c88480801b00d4046805905ae0d340068543021d0036006846480b301b402c86e7034200343168093011e065403686e70126016401a81a10dce043c00d85d50dc21ba43f98bd3012a0d441a540958fe625cc7b18ae6811f023c4804093806a0034316809308d5003602c806d0dce02f400683c909720f5c1e7821907b2068431680350eb6024c439400d811a18b404a81d9012a01b437380bd00b2226c2f981a10c5a17fc0ca83e3017600bc25f800d01b1025601a806d0be61b841db8445021e17541a682d70fe617ac30a409380da1b9c08780bd0892110422285d504460b741a7406d80da023631684490186138c10b84350226056c216832280db17ac03680590c5a11bc046819510661a1c1e8408d81d2228a045c0fd14e501b631686d118ae043c2a181310c85016631686d100da1b7c2db85c700b20acc34488530c5a099c1a480950d6219c2036c08b0dce01b402c8093013a023407f800c81270acc045862d071a0334373806d0136023423386e90da2219c121823301260dec6028779078e0f24118810a812718b436886e7017a090c1c685ad006a17fc1188052811b1e9426c408b80b218b4368854302621b7c159808b088a01fc0ee8a52811701642a182de80b308a402c89450452135425f806d01360eb2036c62d08dd01661a08035021d0126327883c808b069424540418d46224a01fc0dd181a00e41d5403d94fe29dc31d8a7a8047025c133400d90a2158a004c5ed0ea1000674f8009103207bc6ce80011c7204d476b800d002e10ac037400d885638e40008e9502d601244858ebd1bf608e476680210f1e3b3a000c0231c72003476c8e9f0ae611ec01f80d1007a05c40228ed10002235c0454001800202ec22c845d11163b52000c52f0002008e0468dfa8003008c74f800100823b3c0928009801239b2022c45f11ae1d1a020c00d1db2000405b8041040e0e0476680eb0a9a03e408f4041801a3b640c6857308f61cd43c28558801b00340fe4023808a3a7a006ce9f01ce37ec022806d1da2039c6fd800d00023a7c07987470e16024c02081250f0e252473680231d2901060758ecd001a000474f869b0d2202dc66b8cd91d9e0e441c0892d0292092c7368119122d00360fe816900da3b440008e9f01e61a6c348803f01a202dc66b8cd901d6039c7668dfb0082117c3a380d50e221c4c38a85490eba16bc2558edb03623b3c1c08273036a0a7c24e814900b20032036c06d1b3a039c0c18e9f00da36740738dfb01c63b5c022842701d6000401f812f024a034c736412f9d9a3a7c7678391125503ce0c581891d9e049473640e39d3e000434d8691016e335c66c812f029239b2069ce9f0013049c71c40019d3e00046ce800902723b5a000c0e71bf63a7c000804582e238e2000c0e71bf60114768845f00023b4c0758ecd007e1d1c38a85af09563b6c211801e808b00041d28ed28003039c6fd80731d3e03ac76680091dae000406880451da2034c22c845d1daa0e9c57281cb0a5e3a540b6818701c603cc71c40e388f201742ba87331f72024c2d782f90e6a17a414981b481a73a7c0738dfb00123b5c069830a808b3a7c0738dfb08be0c2c3c08769008a38e2004c00100123b4c0468dfb03863b4422f80e2838707f474f80eb1d9a02346fd807300123b4c23c805d0002) (ReplayFast.packedGroup 6 0x860468021082a01a4046402182ea350435286a10a4600dc08286d90dba19c435286a3088e02340308cb500ae34f41d383e50aa603b461e8c5d16aa1ac40b8802080af018465a856f006e041436c86dd1a0a037435186a508b2015c32f842f08ee3cec115877f0efa0e6c2ae80e10872349c29781a500d901d62ff803680c3018401b81050db21b7433885ff011a007c0448b4b0db21a843528074811300dc2ff80610db21a843528c2100eb160429140699a66103c60c40618db213c42bd8b23006d00e62ff808c806f02bc04480e9017a02340588039022a08c42f7810501be00dc034870100ae1a8435286a70cc204cc6528ca104e2018417a807503b604740948112822b02bc11880af011203a405e808d016200e42f78c51020a037c02b82710262312462685d700c21c0417a815f00ea1d9462f411398ce32140af8765190102be08987070eba1c0401c80b1017a03a40448105047a02342f786611a42000413880df00ae1a8c34086890d4e02bc657829902be093468e81150eca0c64436812d18e9044e05e80e901be1b6436e8069006e044a057c293052a1c1c3ae8701195e19840af82351a4234743b28d0e811303a40448143195d022635086a7147203a406f80bd016200e40448271015e0dfc19482a103521d6437985d700d200dc17440af816200e405e80e901121cac3538a3905ea018435280af09be2e02057c6a7147228dc175408981be3294044819700d21c1c3ae861d19b61cac182812d18d9022665281050db20dfc1948397169e065c03487070e121d742d782a110c218840578ce719c612bc04486b0832f00dc62840e997f21a9c0748a390d4a04345c040e9832e02f404680b10bde19846138c0b165e300c1278105007208f4603872b05ea03a40dd4197965e300c05e808d016217bc3308c27181603941bf80e905ed02f605880390d461a843528405017a301c0cb8c190332300c30185b10c122fdc38e8c1b081a14a46104199817a2cba0cbc0bd080a104c0c8c197184102f62078417082a101435086a5017a14a469b40bd8d421a9401f85291a8100fe35286a307be1b7401f40b1820a303c0828c55026632aa01fc71d032100e6112821b020a066405e86a30d42180c20280b119fe330c6768039007e3484074c605051d02c60b4820f0d0a1b7405886a101d102f60cc85cf017900e601c86a10d4e198451c82750d461a94521889f03a61c245ef8b710b5e12d454385c4817b17bc11280bd011906661128c12804304146828d27196a008461e41978d421a942944195882a02320bac40f0119041611b8239195e1b6436e81051825050e36c86dd020b04cc08940e9851e040c69040d397ba18ec5f040c397aa0cfc5eb40bd881e345204cc035008502360ca8b1f01a60234592817501d2030c2fe812b1651023608280bd163621ec0ba8b850ffa07441db814304d2023404c4143806a050c4fa4105818600f427886e5017a1b3c07486a1032e2abc4228104832f28fc0614175817a2c6c0cb803513e903a601a89f501a603a442f899e81d318d406186d7154a03a45948aef09462c5a074c0c30c6a0664577817501d1066631a8aef0186066428e8a510fca2bf20ccc1990b0e29440cd82d30b41066e1628b090d6615a2074cafd05a603a20ccc6291649065e309899e832b17b406140978122025c5fd82d710b20d343c581550401062e0c1817d0102055412d81d10032066a0c3c32d00a505de2de800080ef1e8403b884b1bfd05ce18f84c882db0ae4599416b96ca148a02cc335132101061e680588017002c020416988320b020b3c6311355058e34286a31a1101ce039816282cb01cc0cb40e180e603820afc0730331056e0398b0e829f01cc13c414980e62ad20a1cac1127a041c17387ef05860ec454741358176318c146412f8cb6088a084c6cb11f502fe28e803c811b04d421b40798be22eec03c8601162101e603c8bbb011a1b0a03cc0bf16d201e42fb8bac817f02fc0848ba9066a26442528bb8817f02fc44741098a3a042205fcad5017e14742528ba8817f197c01a8a1d17121a8404688c302122ea40288a69017e04642e5813b0cfe2a9c4ac8bad0a96053c3648e7a821317b433e8b8917660fb40468a69023204ba05fcba9119e2ee2046c503171101e603c8bbb02862e2203cc5fd006a02345dd84c5143a01e440789bf101a0f0c5468b38811b18040468035143902365dc8b110782169c0e989bf094a2ea418a882f176d01e65b48959143a044465d8bba80ef1e8414882531d8101d636c83970e5501ce03986bf0d5622da039c07700f201d442d87fb11a20b8c47a807302d6059a03cc0730fa101de01a882480e723d403a808d00f2216c3fc807300ee17f445e88ee80f301e40c1402f8122025c04e81e102a205543938049005e02fc1b7407980f21b8404e88d11112128c47740798d4201e40ad86de80f33f047f1807900ee31c467b861f0dea33ea046c6e300f201dc0468fc119ee1bd42c0408d806a059a03ac14911ea00f4290806302d2052447a803d0a42018c0af816b00ea1cec569407582d6042401e852109e201d42bb808d02c901d603a807311021e9a0b5c7f11f810236086808c82cb01d403988810f6d057e0a488f5007a1474290806300ea01cc0b2880a821300f429080630a3a01d403981091016))) (q (q (ReplayFast.packedGroup 6 0x18bc32d8555055601ec0928109026e006c227412591be079a00dc6d3005a006c096885680d300fc1dc81c9004e01a40e885f3170a05a2006c62f001a27da081c49f0119003600681030be60ee40e481690b0a07440e385a48207044c01f81d1006a00341a880fd0be6040c092813f02b201e40b184e1030904961a682c30395040e0b481250dfe040a006c1d50bfe00342f98168801b02340068079022600fc0ed80fd0772068c0e440698c5e05b4034830083470d442c2859f0b420f040d18b6e83b7044c1a8803f105e040e0818b6e834705a42838103959a3d8c0814125824a0e140d141d9998208c44d841d7905a03f20e5c2e5019d00fe01f899082f705ec1cb41c182e207042a7875b037507060e081d7153e072a0ebc4f11ecd072e0dd817700f2072c07e41c18be603f40b4800d0ac6043c66381c080732a3401c41cd9056023201cc5f301fa05a40c280391059072e25b8f2f030905a60b48be2821705a4085412582d20492045c1690115024e0b48092839305a45f641c782d213720e1c1690f8506fe0b48b44837705a4167416182d205820dac16911ed06c60b488f0835f05a450a41a982d2268a0d2c16913fd068e0b48ac4834305a44b7419d82d2282a0cdc16914b506660b489d8832f05a44e4419382d22b9a0c8c16917e906160b48b5682f305a455f417782d22e920b8c16917a5058e0b48b8282bf05a44c9414d82d22a5a0a2c16912e504760b48912820705a44a5401d82d2007429c8be281fb05a45f940e1894a0232069c16913b9033e0b48a3a819b05a426040c381a6030a05ec4b900f1026e0a281d6810b12e425d869905e501a631a8775067a026c070838b03be110c32584968077135403c403389ca01e2004c03d011a1b5c06887d30011002e1de808c8007002c01d8067112a0cd437581f10fe600ec54680bd0006033405d83ef00f21e4c2a78bf316ae1fcc0558ba4800722541578003012201a2001c03b055e2b2437581f1112a2a3405e87d3006604141fb862f129e406417f8079034a000a019c895066a1bac0f887f3055e2b241a88c4f06ce1f4c08e80bd049a07fc32c80e906a6033c1368289037e00ca034c23104c500ce1bf814d167a1d643828069006623a47508e3b024e39ba034cabf0cc206a41658ba08077225419a83f10dd607c43f986eb03e217fc157815f03fe01a4564826301221e4c0d280bd0b12101444a811d066a313c2b7824d06fe02142af817d019e150c05a814d04da039414c81f90bde107c3d487590ebe040c37985af01fa00ec254845b1b85021644a83350dd600d43c9854f017a2a3403c80850cea05c40b1810d147505c65bd8f2f1661058e621807882bf08ec44a41538356041c0bc410982b207841a5850106660d9a004c6e30b021014004810880d7242c035872508e501a6034818282871484046801b0e960422010c0210fcd050601081c882630084170412d8042064a053c021014d04a60108324822f00841fa411580420cba089c0210bf50416010835c81eb008413e40ef80420e3a076c0211e5903a60108566818f00840e6406980421d0a021c0210d3d009e300839f079e10dc258845709e2009c02181410fe6042c5d280f509d9010e1e78a9280673684751812d1ced009e0b4839f006a00cc36783cf004e11c402186010bfe00840a94033879e009c238860108c201a42ff803280d300d419480430da2158c1678d1e806700843008461004e1bb455784610c021bb42b182cf004e211434a80c706c1009e0b485ef0c6a189c36d82970c5a18c4300803517da01a4013803301de03b400880e917de2f2c1c3896a81d318c4316865501d103be0778a35081228e2077c0ef0c262f6a077c4090df62f7a076c62d0c4e2adc32a8aba80672b6c57086fb13c9009e31386350c621b5c3008035065200cc5fe8027002a207c12081fb1d7d01a631a86d70c0200d43fa80690086265a034c6350c021b6c14b89c91eca0d445fd86350c4e18044ea85ef17da101428586af0c62273c01a897f13260b1c03440e997be1bec51c40e18c521dd45fd809b0d620d8a06fc4cf0119037601082ad0309034601088ab0acd02f60108326816323ec04640af8dae0aa468b40898a2a023201cc3bf007101d6250808c80db0f040464069905a1b345d340618c4a079202ec0210b6900fe11882b6806f22bc2c8859307ba0342010c021007e018401b86a10d4a08ec21185ef044e348468a817709f100fe02e808d00c210342098d15007e344a030c06100da00dc01081050db21b742158671006e008434086a100d101b601086a10d4a10842944069844e058a030c0210476346a01bc03700bb08ec01040378d421a9401b85271a361a843528116806f01740828cff006e008435186a10c06089c11985b10002330c304890b1871017601086d90e4500de01086d9006e10ac02e8d150b921daa02ec105004200dc215808d19fe039432f856f0d461a9436e805d08f2101c689849300960f8c22c879f195e0e9c256846f0efa165c0708d0e806f346c03080371a29018601080ef0846344c02bc413011900de2068038804301d4010808d082e00840468037020a1b6436e8671081a104c60d80ef183100860c88021006e041436c86dd003e19c2010c08d0d461a84352802100ae1b0c2864057811a1a8c35283df00d1) (ReplayFast.packedGroup 6 0xe2427f80e5094632fc24c80bd00f60ce40a4406b8366019a026cf6500cd00fe00e8169007e17ac0e4804d030901260248066807f00740358184803b00fc01a80cf00260074001817900c2051200ec01d00f501ae03a819080d31f3404283b703ad019e009819280c30b1c1ac4049806a05a4024885f023901260b48049032101760d58cad02a628e2022c0d3008a05a2009c0090026015402e802702e203840c8405d8026024a027c0e1144900fe0b480d3006a019a009c5eb002600fc069804f0be6004a027c03502d2072430980ce8027017407e80fb0026013c0b483030309013e0098009009d004e02e80fb00aa072407e858b00260f5c318808f08d5004e02a80270012017407e81c9006a05a400982af0c6a1422009cc69038624fc009405d801201742ff805d00aa009c049405d80c2189402e406180aa0184367813c80c301a402a80610c0501a60348009019901a62f981690392161401f81a480bb188c301405580f6058c3f18176809f17e40664049819e0254069404183a600dc0b4401d951a05a400e81d301a500766658179001b007400640378bf201d2018c13f0a9e00ca017c15702ea3c1474c85351e01006643a8b9a800700d40678003028a064c171801905ae0d241a881ab0709006600180cf038a028a009c19901c2065a008c0c704790036369801101d2022c006816302fa04fc00940118022313c01c80190326064414a838306a217e40c58075030900462f98038801b05f43698003007200340e88041189e00dc24083dd16ca022c0aa802f002203a401882dd0212073a01bc69b006d003601a86d3009203a40be813f011606a429d8a25001a06ba024c0390be60064067819303221bf416a82d702dd01160e9807a807300d40438018805f215c2738023891e015200ec6db0006189c00e40198006034a009c1a91849003609f90430249000e006800302fa05440aa8013003203f404d86290ef60bb438b8022803305f40928177096e04fc7958a8d0309004e0be812500720034001804502fa05543bd86d3020a013c0b4834900321a7416182d707aa042c43480fd005e04e41568012808b0d240be812502c20b44067817d0586049409f804501fa0b9479581d104d20612022c00d05a2033c161817d00061b4c0828a03005f18a43bd802f06e500e625b8176801b01140068039030a05c40bb8049026e1e3403c4049809e05a425880bd02c613cc4644045807205c402e80fd030a10cc78f8176801b00340da8151008a1654024878b01220a8c0a54045824a00e40c280fd035202ac0bb403982fe04fc0228171208605da006c039024a00340bf8184801b00e4092806b001a0d2a01cc03901fa017602e8069001a0d244fd834b0586192c326815101c6072a02ec05d012701ac0c240238046195a02ec6290da6027407a805d0fc21bb407780968073072402781690072061431a805d0256064201cc605009e10cc01c860502d207242c280fb0c19013e04585f3054e03f454685e5009e0722045c12502f901ae0c884a302e1017602e86e1001a006403581f503e62392035c05d0dc2003409481bd021e0fac0bf4045824a05fa004c04500120ca416a8035008a024c0674009820200d402280cf008a0abc03580090f6600243f782eb0bca05a40458ccf028e057a051c7b305a9024e00487b280d701ac02282bd0126028c10280fa8147028c11b85f9047216ac6d781951dfd028e2dc80e881272ed43c9406b808a0abc01a81c9019e05a430980d2808b17dc02240479abe068c72240458c0217b419a8009008a390c04681951c8a020c6af4045817e0cd400485ed0c020f7c2188e4502ea357c11c86410bc201aa004c009008a00d433240098dd61604053817d027e1bac0cf80470012407c14e4047989e0ca408080db091a0264341822f1fae33ba004c17d203203a40048c050006060c0518047016a13c401a8045012614a401a85f902d202ec08681af037e3d3a05dc19d10aa066a051c0e900121bac01a8003008a024c08a811b003a05a406781d3021a332c0a640098dd6000c0c18335007a18047ba80091216028c61b8142814f1bac15e8399008a19ec31f85ff0a51021e0b4806790be033a022c067017e01140e381831216021a022c6eb008a1602027c0fb06b60612022c04506522732022c6eb00ce011421b868f0d2a1a74053823b009e03cc0ca808d1b1d013e09981271aee02346bc4045847607340c1817d008a0c6c093830e808b013c00186eb108a034412f80a3159202e405d83290089073605f81c7806a07160678107028906a60b8855102ed069601a81cd034a217c0d4408d880e02320e0c49b011906ee206808c8347102c046418f882e02320b6c503011905761f6808c82b313ec04640798a6201e209bc4d900f104d61fc8078825b112403c412582b201e2089c6d100f101863a7806080932d9c024409b8eea026a073c0e70269042610681c4812f2084152407b806a033a034c00d0f390136432808c80373a9c3658eb6801b003400d8113006a00fc0e081928037044c317801b0eea0dc416b834d027e01340a582b90dee0c8c21a842f089601e40dd853c809b044c006806900360b5c1a68775012e079c092804d031e01ec471815d089a0eb203dc00d00d2006c3ba809703ce150416b81d90699006e0068069007e)) (q (ReplayFast.packedGroup 6 0x13c00d8121005a1ce409180cb12c2005c05b809f014218d4422807b0d6900e600d801114c1006e008803b0072006c0d980411246004c00d80e114fd010601c801100260122018c031003500ee033805f003a00e401a81190006016402a80450cde1f8c0318069017a057401d8e7880730074001804d006a00e43328041000601e47208e13010a0e8c7228e2b0312012c48582330472089c00280131c6e38fc00080d70e7a06dc0398e4a8097000c0208e4100f202141d18018808300d4001804d007201e43328e130082357c01b80350006013401c866500f2384c00c8041921600141198239044e38dc71f80ad000100e64d8800d800601e43e940079de6023477a40038022000c010801d002600d402b800d0862023c00381bb031e15d46d38239044e3ba4000805b0082047c0288f05031a00e4042873d1e0d00e63308039029d01060208066800f007402b843100263c0c049804b0466089c00383bb00dd015e00e80571df63aa40468f030ea23c2c2be85730035015e00e805703763bdc1d187510afa0252001c0710022007401a8003018202cc04840838096020c1da409583763bdc2488efd0ae2006a049c1bb02ea36aa048c0911b5606540ba8efb0e5a3c0a048c057031e06ec6d2872d1b4d00ee1bb87510075023e75481bb1d4d00260048246811700240b94051801204ba001c0510005022610a800280e301c4001408780120a1a042c0090cb5020e53c800281030c54001407b81e2000a03cc521000501de371800280eb1b14001406b8d6e000a034c51f0005019e0048ace80c7002456640618d96000a02fc009148d01760048adc80b3002456f405580122b62027c6c70005013628e80028083056400d403181c21dda00dc0030bfa00d400d803100422f145e88a2503da0edc2d381d103a609a44e5403180122f440108bc515b2289446680311396074c3988295195a0e0c14081c102b6176c2d185850b0e191a018cbd10036329c0f6401b944a257400d803f0222130c448401b8012257456c80090082295400d80311792000c46981070f7a03fc53786d30bc6061a018c04d01c22e8c06a8c47197e00c2026c16d009d006e0048a550b62017c00d804d02ba013e0448b8e809b002452a85b100be006c3dc804d0006002427880b30c82014405c80b701d60dec11d811e809b063c6c7401b80360574024cba301c22e3a00dc01b0005010600180450356285c00e8a31002205b40ae8040808b00244f3404180be006a01fc003007e2d843008035141a29740048acd02da1f0201fc009000600d41968acd141a06ac0838e2a807b0cb40014037818a0654721402780da1ff2011c06d09a1002600480118c02000a004c003002200f400485248033357c0ba8e448023000c19a80030dca2c740018011007a147c03180230032009c2fe804512fa041c48140278006004401e851f00c602fc02c8989136e271c4be813b1205006600180230bda009c2fb8003007a0064008851f00c602fc01b89c112f2261c47f813b136500de1db80e10ffa270a013c0230022011401f8107120d008e0018011007a147c0318037050a17dc2fe8045004e008c0204045800600f428f80190bda10c462d8e45013205d40598d5e8083258c48885651249009e00185f7004d00fe001803d0a3e018c05f804e806f000c2fb800300b200f428f8063003217b42188011017e00dc01c803f122228b450981ad02ba3a9a01fc03f14e2258c09d8b92807f21546678107123900e65128a6b10aa2f0201bc003004f00f428f8063003217b42188011017e009c070895c804f013c0838e45199e03841788b8e8047041c51c40218bee000a00cc003007a006411c86cb0f61006600185ed007a1b2c28f805f0161004600186e5007a1b2c01085ed0022147c05f8f75004e02cc48580a5047208cc113806f010602640bd84bb059a02f47fe89bd01ea000c13180bf034e17b401e86cb0a3e0dfc03b8001006e008c01c827f007e16f404680191df900fe73c8ee902ca3c1201cceff011a3c1a01bc81d1349009e0018027007a147c00886cb0bda1b14372802100c602c41f4811702620e541a3817c804f008462780988043004434a84368023000c01e851f0dca004456986cb1eea19040544011800617b401e86c50d961b5c62784d30a3e1b947ba80990c82008400881831156208a010c003007a1b5c62780990b5617b436286cb09a6147c03186e501ba07a413084010ada20fc0108181068e0502008c0030dca0044109401d8bda000a009c5fd000500365338003806a00340678013000605e400e81c50fdd0076013800d003a2a340c281b502e217cc0c88055003a003406c8074804f015401b8027030a128c03540378ade00740068055020606145bf82c903ee1d5c0f5816a801b00d4033800d0072064400e80370309003601c800d01a500e62f9801c801b00e401f800d00ba068201fc01d00aa0f5c01f81d10b1a03dc0e4865501f900fe14a801d00aa096c04081668073034c00e85f302f2033c0c88ccb007201040c24039803a01544738cca803b00fc2ff801d028a004c01c80d3000600d40bc8061019d00e600e824d0091007601c8055007e00740268171006a033c0bc8169199601140348b6c80d717fc0c8404d80ce00e40bc805502d200740c28177036201341ab835500d6) (ReplayFast.packedGroup 5 0x88035004200740028003000100160038003000a2f62000c00116f1001608688310045000e0068009000a004400380030002001c01088b316e9000e00180270002002c42a8a5c801b00440038831000200845ba8613000200845ba8009000a0044005c001002a26bc18380df0ff9001e0008011004228ac5068831090500060038003114a02d411d8000801308c4000400780c20002002c2370001000e01e80018026001400480210002000c03c800f006a001c086800309e200d433c84cb0966283a003c06d001627e2002c003001201e40038021011200041ef802b001d000601a8003001201e40038089003a0084007800d002e00040024017906e009c21e4005800601e46af80370031000601a80030012001c0448079121608e4119822700021994002400d80120034004800f000601dc03c801700da04540048021003a000c03c828f018606546d74017802e008400e803500362fac5f089db0f0628e200dc017001e002400e800300f2006c043801f0052043400e8029004200944e987fd13a100960048021003a000c03c8ccf172e2f64012805c805300240018079006a01145188981142e009614a815d1dd1006e00b800f006a009400d8daf1c9604340998045195a2602012c00f000613c464e8627025a10d200dc021003a00b200bc00900ee009400b84550035005e004801d01020a3c0078021000601e40148017005b0bf40614025801e001c00480210112000c03c80350cca00941ef802b9c8600a603681b8804b001c0048089000600d4332800f00d60b64010801d00f218d415480251c8601940418018804b00d400180070112008403c806d106e011c48582390466089c0028000803702a40764017800e0224001807900ee348c77f80ed07bd003e0038009011200d4506800f000e002403b8021003a0224001807916c22dd45bc815d01020a3c30c8d231e0e03b421880df1dfd005601f894c801f001c0048089004200745ba89af0c262de2004c01d0011001600382f51c7e00140078e368013004400185250056006c2cf800700d600d416c800900a6005c03e8015004a00a403f80b3118200ba015c6950152039c052401b804200445ec8007006a2e5c470815d0026014c0578030802f000c2928007006a044c019807d00a500260038035034e27140898052800f006c602817d003604840168123019600441fd80f90e72258400182cd00ea010c4e68c050072001c2ca84a7005e04d2003c01b024200b409180cb00220fec01d801700560324001808b01f21ce44b082cd00ea010c0278c05001200847ae800700ca2b0c422403b8006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29764 : (runProg 6 (evenMask 217) (s29764,get4 s29764 0) p29764).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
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
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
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
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h46 h54 h58 h61 h63 h64 h74 h80 h84 h85 h94 h104 h107 h110 h116 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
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
  have good : Claims4 f s29764 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4262,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z935,(R (R Z5372 u63 63) u127 127),Z935,Z935⟩,⟨(R Z1816 u107 107),(R Z5972 u80 80),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6993 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z247,Z4524,Z247,Z247⟩,⟨(R u7 Z1149 7),(R (R Z5508 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1992 7),Z6222,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2949 121),Z7268,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u12 Z444 12),Z4933,(R u12 Z444 12),(R u12 Z444 12)⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5674 u107 107),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2250,(R Z6496 u28 28),Z2250,Z2250⟩,⟨Z3351,(R Z7748 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z5207 u63 63) u127 127),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨Z1614,(R (R Z5787 u63 63) u127 127),Z1614,Z1614⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),(R Z6764 u80 80),(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4309 u63 63) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5399,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1853,Z6014,Z1853,Z1853⟩,⟨(R Z2771 u85 85),(R Z7059 u74 74),(R Z2771 u85 85),(R Z2771 u85 85)⟩⟩,⟨⟨Z295,(R Z4591 u107 107),Z295,Z295⟩,⟨(R Z1207 u20 20),Z5561,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u40 Z2042 40),(R Z6294 u80 80),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7422 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4968,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1393,Z5702,Z1393,Z1393⟩,⟨Z2285,(R Z6566 u28 28),Z2285,Z2285⟩,Z3390⟩,⟨⟨(R u71 Z748 71),Z5264,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z5814 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z6828 u85 85),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,Z3966⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4391,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,Z5427,Z1032,Z1032⟩,⟨Z1899,Z6080,Z1899,Z1899⟩,⟨Z2848,(R (R Z7128 u28 28) u74 74),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z326 71),Z4644,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1232,(R (R Z5597 u63 63) u127 127),Z1232,Z1232⟩,⟨(R u121 Z2128 121),Z6360,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7512 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z606,Z5010,Z606,Z606⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5737 u63 63) u127 127),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2334,Z6638,Z2334,Z2334⟩,Z3500⟩,⟨⟨(R u1 Z828 1),Z5292,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1726,Z5840,Z1726,Z1726⟩,⟨(R (R Z2634 u52 52) u179 179),Z6866,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4475,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1121,(R Z5474 u107 107),Z1121,Z1121⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6166 u74 74),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u40 Z2888 40),(R (R Z7190 u80 80) u85 85),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4692 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1282,Z5648,Z1282,Z1282⟩,⟨Z2198,Z6428,Z2198,Z2198⟩,⟨(R u126 Z3301 126),(R (R Z7633 u28 28) u85 85),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z647,Z5043,Z647,Z647⟩,⟨(R Z1578 u63 63),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2431,(R Z6740 u74 74),Z2431,Z2431⟩,Z3559⟩,⟨⟨(R u84 Z894 84),Z5325,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1761,(R (R Z5861 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u116 Z2693 116),(R Z6898 u74 74),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4274,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z943,Z5379,Z943,Z943⟩,⟨Z1820,Z5980,Z1820,Z1820⟩,⟨Z2735,Z7005,Z2735,Z2735⟩⟩,⟨⟨Z268,(R (R Z4551 u63 63) u127 127),Z268,Z268⟩,⟨(R u71 Z1172 71),(R (R Z5520 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1997 7),(R Z6236 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),(R Z7293 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u12 Z453 12),Z4940,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1378,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1378,Z1378⟩,⟨Z2254,Z6512,Z2254,Z2254⟩,⟨Z3359,(R Z7755 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z710 7),Z5219,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R Z5795 u63 63) u107 107) u127 127),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2515 57),(R Z6782 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4322,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1007 84),Z5406,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u116 Z1860 116),Z6028,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 Z2807 126),(R (R Z7071 u74 74) u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4599 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1213 84),Z5570,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u40 Z2052 40),(R (R Z6304 u80 80) u85 85),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u57 Z3020 57),(R (R Z7449 u28 28) u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z4978 u63 63) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u84 Z1425 84),(R (R Z5706 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6576,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3430⟩,⟨⟨Z768,Z5269,Z768,Z768⟩,⟨(R u65 Z1694 65),(R (R Z5822 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2589 116),(R Z6842 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4416,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1047,(R Z5445 u107 107),Z1047,Z1047⟩,⟨Z1905,(R (R Z6110 u74 74) u80 80),Z1905,Z1905⟩,⟨Z2852,(R (R Z7134 u28 28) u74 74),Z2852,Z2852⟩⟩,⟨⟨(R u71 Z330 71),Z4659,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),Z5611,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2151,Z6374,Z2151,Z2151⟩,⟨(R u116 Z3115 116),Z7538,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨Z621,Z5017,Z621,Z621⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5742 u63 63) u127 127),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R Z2345 u110 110),Z6672,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3506⟩,⟨⟨(R u65 Z847 65),Z5296,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,(R (R Z5846 u63 63) u127 127),Z1743,Z1743⟩,⟨(R u116 Z2645 116),(R Z6885 u74 74),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4108⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4486,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1127 u85 85) u94 94),(R (R Z5487 u63 63) u127 127),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨Z1969,(R Z6176 u80 80),Z1969,Z1969⟩,⟨(R u116 Z2909 116),(R Z7195 u80 80),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4709,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5654 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2207,Z6448,Z2207,Z2207⟩,⟨(R u126 Z3305 126),(R Z7690 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z652,Z5047,Z652,Z652⟩,⟨Z1582,(R (R Z5767 u63 63) u127 127),Z1582,Z1582⟩,⟨(R Z2451 u127 127),(R Z6745 u74 74),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3635⟩,⟨⟨(R u84 Z902 84),Z5352,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,Z5866,Z1765,Z1765⟩,⟨(R u116 Z2698 116),(R Z6920 u85 85),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4283,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z952 84),(R Z5386 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1827,Z5988,Z1827,Z1827⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7042 u74 74),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z287,Z4567,Z287,Z287⟩,⟨Z1182,Z5534,Z1182,Z1182⟩,⟨(R u71 Z2021 71),Z6252,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2957 121),(R Z7298 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z459,Z4949,Z459,Z459⟩,⟨Z1385,(R (R Z5686 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u12 Z2258 12),(R Z6536 u28 28),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3376,Z7772,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),Z5227,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5803 u107 107),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2541 121),(R Z6787 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4340,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5411 u63 63) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1874,(R Z6044 u80 80),Z1874,Z1874⟩,⟨(R u126 Z2815 126),(R (R Z7075 u74 74) u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4614 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1220 84),Z5578,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2083,(R (R Z6312 u28 28) u80 80),Z2083,Z2083⟩,⟨(R u57 Z3033 57),(R Z7464 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z4990 u63 63) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1433,Z5715,Z1433,Z1433⟩,⟨Z2306,Z6600,Z2306,Z2306⟩,Z3447⟩,⟨⟨(R u12 Z775 12),(R Z5277 u107 107),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u65 Z1701 65),Z5829,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2613,Z6848,Z2613,Z2613⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4434 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1079,(R (R Z5453 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1920,(R Z6118 u74 74),Z1920,Z1920⟩,⟨Z2864,(R Z7145 u74 74),Z2864,Z2864⟩⟩,⟨⟨Z334,(R (R Z4671 u63 63) u127 127),Z334,Z334⟩,⟨(R u121 Z1268 121),Z5625,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6400,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7589 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z628,(R Z5023 u107 107),Z628,Z628⟩,⟨Z1553,(R (R Z5749 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2402,Z6715,Z2402,Z2402⟩,Z3522⟩,⟨⟨Z864,(R (R Z5302 u63 63) u127 127),Z864,Z864⟩,⟨Z1750,(R (R Z5851 u63 63) u127 127),Z1750,Z1750⟩,⟨Z2651,(R (R Z6889 u74 74) u85 85),Z2651,Z2651⟩,(R (R Z4119 u63 63) u127 127)⟩⟩,⟨⟨⟨Z194,Z4498,Z194,Z194⟩,⟨(R u7 Z1135 7),Z5496,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1975 u110 110),(R Z6188 u85 85),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z2928 u104 104),(R Z7232 u85 85),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4729 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1339 u74 74) u94 94),(R Z5663 u107 107),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2242,(R Z6460 u85 85),Z2242,Z2242⟩,⟨Z3319,Z7704,Z3319,Z3319⟩⟩,⟨⟨Z663,(R (R Z5055 u63 63) u127 127),Z663,Z663⟩,⟨Z1591,Z5776,Z1591,Z1591⟩,⟨(R u40 Z2459 40),(R Z6752 u85 85),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3649⟩,⟨⟨(R u84 Z906 84),Z5360,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1782,(R (R Z5870 u63 63) u127 127),Z1782,Z1782⟩,⟨(R u116 Z2704 116),(R (R Z6934 u80 80) u85 85),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4299,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z999 84),Z5393,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1846,Z5998,Z1846,Z1846⟩,⟨Z2766,(R Z7054 u74 74),Z2766,Z2766⟩⟩,⟨⟨Z291,Z4582,Z291,Z291⟩,⟨(R Z1203 u20 20),(R (R Z5550 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u40 Z2032 40),Z6268,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u121 Z2961 121),(R Z7355 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u12 Z503 12),Z4958,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1389,Z5694,Z1389,Z1389⟩,⟨(R u12 Z2262 12),(R Z6548 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3384,Z7822,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5246 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5809 u107 107),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u121 Z2550 121),Z6802,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4362,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5416 u63 63) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1893,(R Z6062 u28 28),Z1893,Z1893⟩,⟨Z2825,(R (R Z7097 u28 28) u74 74),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4620 u63 63) u107 107) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1224,(R (R Z5583 u63 63) u127 127),Z1224,Z1224⟩,⟨(R u121 Z2115 121),(R Z6328 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3059 121),(R Z7471 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z564 12),Z4999,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1447,(R (R Z5731 u63 63) u127 127),Z1447,Z1447⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6620,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3489⟩,⟨⟨(R u1 Z817 1),(R Z5283 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1718,(R (R Z5836 u63 63) u127 127),Z1718,Z1718⟩,⟨Z2630,Z6856,Z2630,Z2630⟩,Z4082⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4466 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5469,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1924,(R (R Z6130 u28 28) u74 74),Z1924,Z1924⟩,⟨(R Z2875 u127 127),(R Z7176 u85 85),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4686,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u121 Z1276 121),(R (R Z5637 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6412 u28 28),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u126 Z3200 126),(R Z7594 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z635,(R (R Z5035 u63 63) u127 127),Z635,Z635⟩,⟨Z1564,(R Z5754 u107 107),Z1564,Z1564⟩,⟨(R Z2425 u63 63),(R (R Z6733 u74 74) u80 80),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3547⟩,⟨⟨(R Z885 u20 20),Z5310,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1756,(R (R Z5856 u63 63) u127 127),Z1756,Z1756⟩,⟨Z2657,(R Z6893 u74 74),Z2657,Z2657⟩,Z4206⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4510 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z5504,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6200,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z2945 57),(R Z7250 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4921,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1355,Z5669,Z1355,Z1355⟩,⟨(R u12 Z2246 12),(R Z6480 u85 85),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3324,(R Z7742 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5202,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1603 u127 127),(R (R Z5782 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2486,Z6757,Z2486,Z2486⟩,Z3665⟩,⟨⟨Z910,Z5367,Z910,Z910⟩,⟨Z1797,(R Z5958 u74 74),Z1797,Z1797⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6949 u28 28),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4266,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z938 u20 20),Z5376,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1817 u107 107),Z5974,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u116 Z2713 116),(R Z6995 u28 28),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z262,Z4539,Z262,Z262⟩,⟨(R u71 Z1161 71),Z5509,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z6224,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2950 121),Z7271,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z446,Z4934,Z446,Z446⟩,⟨Z1372,(R Z5676 u107 107),Z1372,Z1372⟩,⟨(R u12 Z2251 12),Z6500,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3352,(R Z7750 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),Z5210,(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5788 u63 63) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),(R Z6769 u28 28),(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4310 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1004 84),Z5401,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u116 Z1854 116),Z6016,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u126 Z2800 126),(R Z7061 u74 74),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z296,(R Z4592 u107 107),Z296,Z296⟩,⟨(R u84 Z1209 84),Z5562,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u40 Z2044 40),(R Z6296 u80 80),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7433 u80 80) u85 85),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4971,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1421,Z5703,Z1421,Z1421⟩,⟨(R Z2289 u107 107),(R Z6568 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3425⟩,⟨⟨(R u71 Z749 71),Z5266,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1675 1),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6835,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,Z3967⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4392,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1038,(R (R Z5430 u63 63) u127 127),Z1038,Z1038⟩,⟨Z1900,Z6092,Z1900,Z1900⟩,⟨(R Z2849 u63 63),(R (R Z7129 u28 28) u74 74),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4648 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,Z5601,Z1235,Z1235⟩,⟨(R Z2131 u107 107),(R Z6362 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7527 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z609,(R (R Z5011 u63 63) u127 127),Z609,Z609⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5738,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2336,Z6644,Z2336,Z2336⟩,Z3501⟩,⟨⟨(R u1 Z830 1),Z5293,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1729,Z5841,Z1729,Z1729⟩,⟨(R u116 Z2640 116),Z6873,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z4092⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4478 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z5475 u107 107),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨Z1956,(R Z6168 u74 74),Z1956,Z1956⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7191 u80 80),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4693,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1288,(R (R Z5649 u63 63) u127 127),Z1288,Z1288⟩,⟨Z2200,Z6438,Z2200,Z2200⟩,⟨(R u126 Z3302 126),(R (R Z7648 u28 28) u85 85),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z649,Z5044,Z649,Z649⟩,⟨(R Z1579 u63 63),Z5763,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6741 u74 74),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3609⟩,⟨⟨Z897,(R (R Z5326 u63 63) u127 127),Z897,Z897⟩,⟨Z1762,(R (R Z5862 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u116 Z2694 116),(R Z6900 u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩,(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4275,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z944 84),Z5380,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1822,(R Z5982 u85 85),Z1822,Z1822⟩,⟨Z2738,(R Z7037 u74 74),Z2738,Z2738⟩⟩,⟨⟨Z269,(R Z4556 u107 107),Z269,Z269⟩,⟨(R u71 Z1174 71),(R Z5523 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2016 71),Z6240,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2954 121),(R (R Z7295 u80 80) u85 85),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u12 Z455 12),Z4946,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨Z1379,Z5681,Z1379,Z1379⟩,⟨(R u12 Z2255 12),Z6524,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3372,(R Z7763 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),Z5220,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1637,(R Z5798 u107 107),Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R (R Z6783 u28 28) u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4328,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1008 84),(R (R Z5407 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u116 Z1864 116),(R Z6030 u74 74),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u126 Z2809 126),(R (R (R Z7072 u28 28) u74 74) u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4602 u107 107),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u84 Z1215 84),(R (R Z5571 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u40 Z2053 40),(R Z6306 u80 80),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u57 Z3021 57),(R (R Z7450 u28 28) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u12 Z550 12),Z4979,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1427,(R (R Z5707 u63 63) u127 127),Z1427,Z1427⟩,⟨(R (R Z2293 u76 76) u107 107),Z6580,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3441⟩,⟨⟨(R u12 Z770 12),Z5273,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1695 65),Z5824,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2598 116),(R Z6844 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4420 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1049,Z5446,Z1049,Z1049⟩,⟨Z1911,(R (R Z6112 u74 74) u80 80),Z1911,Z1911⟩,⟨Z2854,(R (R Z7136 u28 28) u74 74),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z331 71),Z4666,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),Z5613,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6376,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u116 Z3117 116),(R (R Z7568 u28 28) u85 85),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z623,Z5019,Z623,Z623⟩,⟨(R (R Z1497 u85 85) u94 94),(R (R Z5746 u63 63) u127 127),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R Z2346 u110 110),Z6708,(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3517⟩,⟨⟨(R u65 Z851 65),(R (R Z5297 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1744,Z5848,Z1744,Z1744⟩,⟨(R u116 Z2646 116),(R (R Z6886 u74 74) u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4114⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4490,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1128 u94 94),Z5491,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6180,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u116 Z2911 116),(R Z7198 u80 80),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4711,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5658,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2209,(R Z6452 u85 85),Z2209,Z2209⟩,⟨(R u126 Z3306 126),(R Z7693 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z653,Z5052,Z653,Z653⟩,⟨Z1584,Z5770,Z1584,Z1584⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6749 u80 80),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3642⟩,⟨⟨(R u84 Z903 84),(R Z5354 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1771,(R (R Z5867 u63 63) u127 127),Z1771,Z1771⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6922 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4286,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z969,(R Z5387 u107 107),Z969,Z969⟩,⟨(R u40 Z1829 40),(R Z5990 u28 28),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z7043 u28 28) u74 74),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z288,Z4570,Z288,Z288⟩,⟨Z1191,(R (R Z5541 u63 63) u127 127),Z1191,Z1191⟩,⟨(R u71 Z2022 71),(R Z6256 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2958 121),(R Z7300 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z493,Z4950,Z493,Z493⟩,⟨Z1386,Z5687,Z1386,Z1386⟩,⟨Z2259,(R Z6538 u28 28),Z2259,Z2259⟩,⟨Z3378,Z7778,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),Z5233,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1654 u94 94),(R Z5804 u107 107),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2542 121),(R Z6789 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3824⟩⟩,⟨⟨⟨Z35,Z4344,Z35,Z35⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5413,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1879,Z6052,Z1879,Z1879⟩,⟨(R u126 Z2816 126),(R (R Z7078 u74 74) u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4616 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1221 84),(R (R Z5580 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2086 57),(R Z6316 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R Z7465 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u12 Z557 12),Z4992,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u84 Z1435 84),(R (R Z5716 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2308,Z6602,Z2308,Z2308⟩,Z3449⟩,⟨⟨(R u12 Z777 12),(R Z5279 u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u65 Z1703 65),(R (R Z5831 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2625,Z6849,Z2625,Z2625⟩,Z4068⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4446,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z1082,(R (R Z5463 u63 63) u127 127),Z1082,Z1082⟩,⟨Z1921,(R (R Z6124 u74 74) u85 85),Z1921,Z1921⟩,⟨(R Z2872 u127 127),(R Z7154 u74 74),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4672 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1270 121),Z5628,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2164,(R Z6404 u85 85),Z2164,Z2164⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7590 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z629,(R Z5025 u107 107),Z629,Z629⟩,⟨Z1554,Z5750,Z1554,Z1554⟩,⟨Z2403,(R Z6716 u80 80),Z2403,Z2403⟩,Z3524⟩,⟨⟨Z882,(R (R Z5306 u63 63) u127 127),Z882,Z882⟩,⟨Z1752,(R (R Z5852 u63 63) u127 127),Z1752,Z1752⟩,⟨Z2652,(R Z6890 u74 74),Z2652,Z2652⟩,(R (R Z4120 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4502,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z5497,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6192,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u57 Z2939 57),(R Z7234 u85 85),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4730 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1340 u74 74) u94 94),Z5665,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2243,(R Z6464 u85 85),Z2243,Z2243⟩,⟨Z3320,(R Z7733 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5056 u63 63) u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1600,Z5777,Z1600,Z1600⟩,⟨(R u40 Z2463 40),Z6753,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3651⟩,⟨⟨Z907,Z5361,Z907,Z907⟩,⟨Z1787,(R (R Z5871 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z6936 u28 28) u80 80),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4303,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5395,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u116 Z1847 116),Z6002,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2767 u85 85),(R (R Z7056 u74 74) u85 85),(R Z2767 u85 85),(R Z2767 u85 85)⟩⟩,⟨⟨Z292,Z4583,Z292,Z292⟩,⟨(R Z1204 u20 20),(R Z5551 u107 107),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u40 Z2036 40),Z6272,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R u121 Z2962 121),(R Z7359 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z519,Z4960,Z519,Z519⟩,⟨Z1390,(R (R Z5697 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2279,(R Z6554 u28 28),Z2279,Z2279⟩,⟨Z3385,Z7827,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z742 71),(R Z5249 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1659,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1659,Z1659⟩,⟨(R u121 Z2551 121),(R Z6806 u85 85),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4364,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5417 u63 63) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1894,Z6068,Z1894,Z1894⟩,⟨Z2826,(R Z7106 u74 74),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z322 71),Z4623,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1225 84),Z5584,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2117 121),(R Z6340 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R Z7483 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),Z5000,(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨Z1459,Z5732,Z1459,Z1459⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6628,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3491⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1720,(R (R Z5837 u63 63) u127 127),Z1720,Z1720⟩,⟨Z2631,Z6859,Z2631,Z2631⟩,Z4083⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4467 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5471,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u40 Z1925 40),(R (R Z6132 u28 28) u74 74),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R Z2876 u127 127),(R Z7178 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4688,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1277 121),Z5641,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2188 u74 74) u110 110),Z6414,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u126 Z3201 126),(R Z7596 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z641,Z5038,Z641,Z641⟩,⟨Z1565,(R Z5756 u107 107),Z1565,Z1565⟩,⟨(R Z2426 u63 63),(R Z6735 u74 74),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3548⟩,⟨⟨(R Z887 u20 20),(R (R Z5311 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1757,Z5858,Z1757,Z1757⟩,⟨Z2658,(R Z6894 u74 74),Z2658,Z2658⟩,Z4210⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4512 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5505 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6204,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z2946 57),(R Z7253 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4926,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z5670,Z1358,Z1358⟩,⟨Z2247,(R Z6484 u85 85),Z2247,Z2247⟩,⟨Z3325,(R Z7744 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z5204,(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨(R Z1604 u127 127),Z5784,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2501 u104 104) u110 110),Z6760,(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3670⟩,⟨⟨Z915,Z5369,Z915,Z915⟩,⟨(R Z1813 u107 107),(R Z5960 u74 74),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 Z2709 116),(R Z6961 u28 28),(R u116 Z2709 116),(R u116 Z2709 116)⟩,(R (R Z4252 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4267,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),Z5377,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1818,Z5976,Z1818,Z1818⟩,⟨Z2719,(R Z6997 u28 28),Z2719,Z2719⟩⟩,⟨⟨Z265,Z4546,Z265,Z265⟩,⟨(R u71 Z1163 71),Z5513,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z6230,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),Z7274,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z450,Z4935,Z450,Z450⟩,⟨Z1373,(R Z5677 u107 107),Z1373,Z1373⟩,⟨(R u12 Z2252 12),Z6506,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3353,(R Z7751 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z705,Z5214,Z705,Z705⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z5792 u107 107),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2509 57),(R Z6779 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4311 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5402 u63 63) u127 127),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u116 Z1858 116),Z6020,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u126 Z2803 126),(R Z7062 u74 74),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z297,(R Z4594 u107 107),Z297,Z297⟩,⟨Z1210,Z5563,Z1210,Z1210⟩,⟨(R u40 Z2047 40),(R Z6298 u80 80),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7434 u28 28) u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4976,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1422 84),(R (R Z5704 u63 63) u127 127),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6572,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3427⟩,⟨⟨(R u71 Z751 71),(R (R Z5267 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5816 u63 63) u107 107) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6840 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z3971 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4402,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1044,Z5431,Z1044,Z1044⟩,⟨Z1902,Z6100,Z1902,Z1902⟩,⟨(R Z2850 u63 63),(R (R Z7130 u28 28) u74 74),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z328 71),Z4651,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1239 57),Z5606,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,(R Z6364 u28 28),Z2136,Z2136⟩,⟨(R u116 Z3105 116),(R Z7528 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z615,Z5015,Z615,Z615⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5739,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2342 u110 110),Z6652,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3503⟩,⟨⟨(R u65 Z840 65),Z5294,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,(R (R Z5842 u63 63) u127 127),Z1734,Z1734⟩,⟨(R u116 Z2642 116),Z6878,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4094⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4479 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1124 u85 85) u94 94),(R (R (R Z5480 u63 63) u107 107) u127 127),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨Z1957,Z6172,Z1957,Z1957⟩,⟨(R u116 Z2905 116),(R (R Z7192 u28 28) u80 80),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4702,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5651 u63 63) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2204,Z6440,Z2204,Z2204⟩,⟨(R u126 Z3303 126),(R (R Z7649 u28 28) u85 85),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z650,Z5045,Z650,Z650⟩,⟨Z1580,Z5765,Z1580,Z1580⟩,⟨(R Z2449 u107 107),(R Z6742 u74 74),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3610⟩,⟨⟨Z899,Z5350,Z899,Z899⟩,⟨Z1763,Z5863,Z1763,Z1763⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6901,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4276,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z945 84),(R (R Z5381 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u40 Z1823 40),(R Z5984 u85 85),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7038 u74 74) u80 80),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z270,Z4559,Z270,Z270⟩,⟨(R u71 Z1175 71),Z5524,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2018 71),Z6244,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2955 121),(R Z7296 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u12 Z456 12),Z4947,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1381,Z5684,Z1381,Z1381⟩,⟨Z2256,Z6532,Z2256,Z2256⟩,⟨Z3373,(R Z7765 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5221 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1639,(R Z5800 u107 107),Z1639,Z1639⟩,⟨(R u121 Z2535 121),(R Z6785 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3820⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4332,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5409,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1866 u104 104),(R Z6032 u74 74),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u126 Z2812 126),(R (R Z7073 u74 74) u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4607 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1217,(R (R Z5576 u63 63) u127 127),Z1217,Z1217⟩,⟨(R u40 Z2054 40),(R Z6308 u80 80),(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u57 Z3022 57),(R Z7453 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z551 12),(R Z4982 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u84 Z1429 84),Z5712,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2294 u76 76),Z6588,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3443⟩,⟨⟨(R u12 Z771 12),Z5275,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1698 65),(R (R Z5827 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2602 116),(R Z6845 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4422,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1076,Z5448,Z1076,Z1076⟩,⟨Z1914,(R Z6114 u74 74),Z1914,Z1914⟩,⟨Z2855,(R Z7137 u74 74),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4669 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1256,(R (R Z5616 u63 63) u127 127),Z1256,Z1256⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6380,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3120,(R Z7578 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z625,(R (R Z5020 u63 63) u127 127),Z625,Z625⟩,⟨(R (R Z1498 u85 85) u94 94),Z5747,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2347,(R Z6713 u74 74),Z2347,Z2347⟩,Z3519⟩,⟨⟨(R u65 Z853 65),Z5299,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,(R (R Z5849 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u116 Z2647 116),(R Z6887 u74 74),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4116⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4491,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1129,Z5492,Z1129,Z1129⟩,⟨(R (R Z1972 u104 104) u110 110),Z6182,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2913,(R Z7217 u28 28),Z2913,Z2913⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4716,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R Z1336 u94 94),Z5661,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R Z2212 u171 171),(R (R Z6454 u28 28) u85 85),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨(R Z3315 u127 127),(R Z7694 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z654,(R (R Z5053 u63 63) u127 127),Z654,Z654⟩,⟨Z1585,Z5772,Z1585,Z1585⟩,⟨(R (R Z2453 u107 107) u127 127),Z6750,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3644⟩,⟨⟨(R u84 Z904 84),Z5357,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1773,(R (R Z5868 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6923,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4287,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z997 84),(R Z5388 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u40 Z1831 40),(R Z5992 u28 28),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2746,(R Z7046 u74 74),Z2746,Z2746⟩⟩,⟨⟨Z289,Z4574,Z289,Z289⟩,⟨Z1197,(R Z5542 u107 107),Z1197,Z1197⟩,⟨(R u71 Z2023 71),Z6260,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2959 121),(R Z7322 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u12 Z499 12),(R (R Z4951 u63 63) u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1387,Z5691,Z1387,Z1387⟩,⟨(R u12 Z2260 12),(R Z6542 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3380,Z7799,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5234 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z5805 u107 107),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u121 Z2544 121),(R Z6790 u80 80),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4350,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1013 84),(R (R Z5414 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1885,(R Z6056 u85 85),Z1885,Z1885⟩,⟨(R u126 Z2818 126),(R (R Z7079 u74 74) u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1222,Z5581,Z1222,Z1222⟩,⟨(R u57 Z2089 57),(R Z6322 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z7467 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u12 Z559 12),Z4996,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u84 Z1438 84),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2310,Z6604,Z2310,Z2310⟩,Z3469⟩,⟨⟨Z782,(R Z5281 u107 107),Z782,Z782⟩,⟨Z1706,Z5832,Z1706,Z1706⟩,⟨Z2626,Z6852,Z2626,Z2626⟩,Z4074⟩⟩,⟨⟨⟨Z88,Z4453,Z88,Z88⟩,⟨Z1088,(R Z5464 u107 107),Z1088,Z1088⟩,⟨Z1922,(R Z6126 u74 74),Z1922,Z1922⟩,⟨(R Z2873 u127 127),(R Z7167 u74 74),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z336 7),Z4679,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1271 121),(R (R Z5631 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2183 u110 110),Z6408,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3195 126),(R Z7591 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z631,(R (R (R Z5028 u63 63) u107 107) u127 127),Z631,Z631⟩,⟨Z1555,(R (R Z5751 u63 63) u127 127),Z1555,Z1555⟩,⟨Z2405,(R Z6731 u74 74),Z2405,Z2405⟩,Z3545⟩,⟨⟨Z883,Z5308,Z883,Z883⟩,⟨Z1753,Z5853,Z1753,Z1753⟩,⟨Z2655,(R (R Z6891 u28 28) u74 74),Z2655,Z2655⟩,Z4192⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4506,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5498 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1977,(R Z6194 u28 28),Z1977,Z1977⟩,⟨(R u57 Z2940 57),(R Z7235 u85 85),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4731 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z5666,Z1341,Z1341⟩,⟨Z2244,(R Z6468 u85 85),Z2244,Z2244⟩,⟨Z3322,(R Z7734 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5197,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1601 u127 127),(R (R Z5778 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u40 Z2472 40),(R Z6754 u28 28),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3661⟩,⟨⟨Z908,(R (R Z5362 u63 63) u127 127),Z908,Z908⟩,⟨Z1788,(R (R Z5872 u63 63) u127 127),Z1788,Z1788⟩,⟨(R u116 Z2706 116),(R Z6937 u80 80),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4306,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1001 84),(R (R Z5396 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1848,Z6004,Z1848,Z1848⟩,⟨(R Z2769 u85 85),(R Z7057 u74 74),(R Z2769 u85 85),(R Z2769 u85 85)⟩⟩,⟨⟨Z293,Z4584,Z293,Z293⟩,⟨(R Z1205 u20 20),(R (R (R Z5558 u63 63) u107 107) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u40 Z2038 40),Z6284,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u121 Z2963 121),(R (R Z7401 u28 28) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z540 u76 76),Z4963,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1391,Z5699,Z1391,Z1391⟩,⟨Z2280,(R Z6558 u28 28),Z2280,Z2280⟩,Z3386⟩,⟨⟨(R u71 Z745 71),Z5254,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1663 1),(R Z5812 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,(R Z6808 u28 28),Z2556,Z2556⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4366 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1017 84),Z5423,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1895,Z6074,Z1895,Z1895⟩,⟨Z2828,(R (R (R Z7108 u28 28) u74 74) u85 85),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z324 71),Z4640,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1226 84),(R (R Z5585 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u121 Z2119 121),(R Z6348 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7491 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u140 140),(R (R Z5001 u63 63) u127 127),(R (R (R u12 Z571 12) u28 28) u140 140),(R (R (R u12 Z571 12) u28 28) u140 140)⟩,⟨Z1461,Z5734,Z1461,Z1461⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6630,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3495⟩,⟨⟨(R u1 Z825 1),Z5288,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1723,Z5838,Z1723,Z1723⟩,⟨Z2632,Z6862,Z2632,Z2632⟩,Z4084⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4470,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,(R (R Z5472 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u40 Z1928 40),(R Z6142 u74 74),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2877 u127 127),(R Z7188 u80 80),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4690 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1279 121),(R (R Z5642 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,Z6416,Z2194,Z2194⟩,⟨(R u126 Z3204 126),Z7601,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z644,(R (R Z5041 u63 63) u127 127),Z644,Z644⟩,⟨Z1574,(R Z5757 u107 107),Z1574,Z1574⟩,⟨(R Z2427 u63 63),(R Z6737 u74 74),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3550⟩,⟨⟨(R u84 Z891 84),(R (R Z5312 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1758,(R (R Z5859 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2659,(R Z6895 u74 74),Z2659,Z2659⟩,Z4211⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4518 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),Z5506,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6208,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z2947 57),(R Z7254 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4927,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1359,(R (R Z5671 u63 63) u127 127),Z1359,Z1359⟩,⟨Z2248,(R Z6492 u85 85),Z2248,Z2248⟩,⟨Z3326,(R Z7745 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),Z5205,(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R Z1605 u127 127),(R (R Z5785 u63 63) u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),Z6761,(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,Z3689⟩,⟨⟨Z917,Z5370,Z917,Z917⟩,⟨Z1814,Z5964,Z1814,Z1814⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z6972 u28 28) u85 85),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4256⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4271,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z942 u20 20),Z5378,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u40 Z1819 40),Z5978,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2732,(R Z6998 u28 28),Z2732,Z2732⟩⟩,⟨⟨Z267,Z4548,Z267,Z267⟩,⟨(R u71 Z1165 71),Z5517,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z6232,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),Z7282,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4936 u63 63) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1375,(R Z5678 u107 107),Z1375,Z1375⟩,⟨Z2253,Z6508,Z2253,Z2253⟩,⟨Z3357,(R Z7753 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z707 7),Z5216,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z5794 u107 107),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2512 57),(R Z6780 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4316,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5404,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1859,Z6026,Z1859,Z1859⟩,⟨(R u126 Z2806 126),(R (R (R Z7070 u74 74) u80 80) u85 85),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z298,(R Z4595 u107 107),Z298,Z298⟩,⟨Z1212,(R (R Z5565 u63 63) u127 127),Z1212,Z1212⟩,⟨(R u40 Z2049 40),(R Z6300 u80 80),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7446 u28 28) u80 80),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u12 Z547 12),Z4977,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1424,Z5705,Z1424,Z1424⟩,⟨(R (R Z2291 u76 76) u107 107),Z6574,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3428⟩,⟨⟨(R u12 Z764 12),(R Z5268 u107 107),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u65 Z1692 65),Z5818,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z6841 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4408,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R (R Z5442 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1903,(R Z6104 u74 74),Z1903,Z1903⟩,⟨(R Z2851 u63 63),(R (R Z7133 u28 28) u74 74),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z329 71),Z4654,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1242 57),(R (R Z5607 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2145,Z6368,Z2145,Z2145⟩,⟨(R u116 Z3114 116),Z7535,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨Z620,Z5016,Z620,Z620⟩,⟨Z1485,Z5741,Z1485,Z1485⟩,⟨(R Z2344 u110 110),Z6664,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3505⟩,⟨⟨(R u65 Z845 65),Z5295,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1739,Z5845,Z1739,Z1739⟩,⟨(R u116 Z2644 116),(R Z6884 u74 74),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4100⟩⟩,⟨⟨⟨Z141,Z4482,Z141,Z141⟩,⟨(R (R Z1126 u85 85) u94 94),Z5484,(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨Z1960,(R Z6174 u80 80),Z1960,Z1960⟩,⟨Z2908,(R Z7194 u80 80),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4707 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5652 u63 63) u127 127),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2206,Z6446,Z2206,Z2206⟩,⟨(R u126 Z3304 126),(R Z7672 u85 85),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z651,(R (R Z5046 u63 63) u127 127),Z651,Z651⟩,⟨Z1581,Z5766,Z1581,Z1581⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6744 u74 74),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3613⟩,⟨⟨(R u84 Z901 84),(R (R Z5351 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1764,(R (R Z5865 u63 63) u127 127),Z1764,Z1764⟩,⟨(R u116 Z2697 116),(R Z6917 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4279 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z948 84),(R Z5384 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 Z1825 40),Z5986,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7041 u74 74) u85 85),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z286,Z4562,Z286,Z286⟩,⟨(R Z1177 u85 85),(R (R Z5531 u63 63) u127 127),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u71 Z2019 71),(R Z6248 u85 85),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2956 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z457,Z4948,Z457,Z457⟩,⟨Z1384,Z5685,Z1384,Z1384⟩,⟨(R u12 Z2257 12),(R Z6534 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3375,Z7769,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z5222,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1641,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1641,Z1641⟩,⟨(R u121 Z2538 121),(R Z6786 u80 80),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4336 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1010 84),Z5410,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1871,Z6040,Z1871,Z1871⟩,⟨(R u126 Z2813 126),(R (R Z7074 u74 74) u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4610 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1219 84),Z5577,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u40 Z2055 40),(R (R Z6310 u28 28) u80 80),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u57 Z3032 57),(R Z7457 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u12 Z553 12),Z4983,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u84 Z1431 84),Z5713,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2295,Z6592,Z2295,Z2295⟩,Z3446⟩,⟨⟨Z774,(R (R Z5276 u63 63) u127 127),Z774,Z774⟩,⟨(R u65 Z1700 65),Z5828,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,(R Z6847 u28 28),Z2611,Z2611⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4430,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1077,Z5450,Z1077,Z1077⟩,⟨Z1919,(R Z6116 u74 74),Z1919,Z1919⟩,⟨Z2863,(R Z7141 u74 74),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4670 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1265 121),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6392,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7588 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z626,(R Z5022 u107 107),Z626,Z626⟩,⟨(R Z1499 u85 85),Z5748,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2401,Z6714,Z2401,Z2401⟩,Z3521⟩,⟨⟨(R Z859 u85 85),Z5301,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1749,Z5850,Z1749,Z1749⟩,⟨(R u116 Z2649 116),(R Z6888 u74 74),(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4494,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1132 7),(R (R Z5493 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6184,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u116 Z2922 116),Z7226,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z387,(R (R Z4727 u63 63) u127 127),Z387,Z387⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5662 u63 63) u127 127),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨(R Z2213 u171 171),(R (R Z6456 u28 28) u85 85),(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3318,Z7701,Z3318,Z3318⟩⟩,⟨⟨Z657,Z5054,Z657,Z657⟩,⟨Z1590,(R (R Z5773 u63 63) u127 127),Z1590,Z1590⟩,⟨Z2454,Z6751,Z2454,Z2454⟩,Z3645⟩,⟨⟨(R u84 Z905 84),Z5359,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1779,Z5869,Z1779,Z1779⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6925,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4291,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z998 84),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u40 Z1836 40),Z5996,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨Z2757,(R Z7049 u74 74),Z2757,Z2757⟩⟩,⟨⟨Z290,Z4575,Z290,Z290⟩,⟨Z1202,Z5549,Z1202,Z1202⟩,⟨(R Z2024 u104 104),Z6264,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z2960 121),(R (R Z7333 u28 28) u85 85),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u12 Z500 12),Z4953,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1388,(R (R Z5692 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u12 Z2261 12),(R Z6544 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3382,Z7812,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),Z5245,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R (R Z5806 u63 63) u107 107) u127 127),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u121 Z2548 121),(R Z6794 u85 85),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4356,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5415,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1888,Z6060,Z1888,Z1888⟩,⟨Z2821,(R (R Z7085 u28 28) u74 74),Z2821,Z2821⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1223,Z5582,Z1223,Z1223⟩,⟨(R u57 Z2095 57),(R Z6324 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),(R Z7470 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z561 12),Z4998,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1443 u76 76),Z5730,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2313,Z6614,Z2313,Z2313⟩,Z3472⟩,⟨⟨(R u1 Z814 1),(R Z5282 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R (R Z5834 u63 63) u127 127),Z1712,Z1712⟩,⟨Z2629,Z6855,Z2629,Z2629⟩,Z4079⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4462,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5468,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1923,(R Z6128 u74 74),Z1923,Z1923⟩,⟨Z2874,Z7174,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z337 7),Z4683,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),Z5636,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z6410 u28 28),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u126 Z3197 126),(R Z7593 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z632,Z5034,Z632,Z632⟩,⟨Z1556,(R (R Z5752 u63 63) u127 127),Z1556,Z1556⟩,⟨Z2408,(R Z6732 u74 74),Z2408,Z2408⟩,Z3546⟩,⟨⟨Z884,(R (R Z5309 u63 63) u127 127),Z884,Z884⟩,⟨Z1755,Z5854,Z1755,Z1755⟩,⟨Z2656,(R Z6892 u74 74),Z2656,Z2656⟩,Z4196⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4507,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5502 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6196 u28 28),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z2941 57),(R Z7237 u85 85),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4732 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1352,Z5667,Z1352,Z1352⟩,⟨Z2245,(R Z6472 u85 85),Z2245,Z2245⟩,⟨Z3323,(R Z7741 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5198,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1602 u127 127),Z5781,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6756,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3663⟩,⟨⟨Z909,Z5366,Z909,Z909⟩,⟨Z1790,Z5954,Z1790,Z1790⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6939 u80 80),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R (R Z4249 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4308,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1002 84),Z5397,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u116 Z1852 116),Z6008,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2770 u85 85),(R (R Z7058 u28 28) u74 74),(R Z2770 u85 85),(R Z2770 u85 85)⟩⟩,⟨⟨Z294,(R (R Z4586 u63 63) u127 127),Z294,Z294⟩,⟨Z1206,Z5559,Z1206,Z1206⟩,⟨(R u40 Z2041 40),Z6292,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u121 Z2964 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4965 u63 63) u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1392,(R (R Z5701 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2282,(R Z6560 u28 28),Z2282,Z2282⟩,Z3388⟩,⟨⟨(R u71 Z746 71),(R (R Z5257 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1666 1),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6814,Z2560,Z2560⟩,Z3955⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4380,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1030,Z5424,Z1030,Z1030⟩,⟨Z1897,Z6076,Z1897,Z1897⟩,⟨Z2837,(R (R Z7118 u28 28) u74 74),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z325 71),Z4642,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1228,(R (R Z5586 u63 63) u127 127),Z1228,Z1228⟩,⟨(R u121 Z2126 121),Z6352,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R Z7502 u28 28) u85 85),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z599,Z5008,Z599,Z599⟩,⟨Z1464,Z5736,Z1464,Z1464⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6632,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3498⟩,⟨⟨(R u1 Z827 1),(R (R Z5291 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1724,Z5839,Z1724,Z1724⟩,⟨Z2633,Z6865,Z2633,Z2633⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4474,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1118,(R Z5473 u107 107),Z1118,Z1118⟩,⟨(R u40 Z1937 40),(R Z6158 u74 74),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2878,(R Z7189 u80 80),Z2878,Z2878⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4691 u63 63) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u121 Z1280 121),(R (R Z5646 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,Z6424,Z2196,Z2196⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7604,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z646,Z5042,Z646,Z646⟩,⟨(R Z1577 u63 63),(R Z5759 u107 107),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2429,(R (R Z6738 u28 28) u74 74),Z2429,Z2429⟩,Z3551⟩,⟨⟨(R u84 Z892 84),Z5315,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1759,Z5860,Z1759,Z1759⟩,⟨Z2665,(R Z6897 u74 74),Z2665,Z2665⟩,Z4215⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4519 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5507 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1990 7),Z6212,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7256 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z431 65),Z4931,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1361,(R Z5673 u107 107),Z1361,Z1361⟩,⟨(R u12 Z2249 12),(R Z6494 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3328,(R Z7747 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5206,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1606,Z5786,Z1606,Z1606⟩,⟨(R (R Z2503 u80 80) u110 110),Z6763,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3690⟩,⟨⟨Z932,Z5371,Z932,Z932⟩,⟨(R Z1815 u107 107),Z5968,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6982 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z4260⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29764 ok29764)
