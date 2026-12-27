import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31389 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008922873824018516) (lf 1071975470918910040) (lf 90117)) (node (lf 99517413499013) (lf 8265123228703135580212) (lf 99517413499013) (lf 99517413499013)) (node (lf 1026932878448541828) (lf 1130500272620437512) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856929871) (lf 7010501413119470108680) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 81000833945388945089052676) (lf 7822284261949826400280) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719399) (lf 12482838586) (lf 3288719399) (lf 3288719399)) (node (lf 16175079629) (lf 137998775877654) (lf 16175079629) (lf 16175079629)) (node (lf 16712130743) (lf 999876089398689804) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840616371656237060) (lf 8412553052910864777244) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638307680279) (lf 1080983764853276744) (lf 34638307680279) (lf 34638307680279)) (node (lf 136903762026649) (lf 1103500666968145956) (lf 136903762026649) (lf 136903762026649)) (node (lf 3162395) (lf 999903577189629972) (lf 3162395) (lf 3162395))) (node (node (lf 10537353356) (lf 8265096202707324796972) (lf 10537353356) (lf 10537353356)) (node (lf 11732417495893935505438) (lf 128657088397396) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6778798116) (lf 1103500669249847366) (lf 6778798116) (lf 6778798116)) (node (lf 954846692946640920) (lf 891809487940616224) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 1335431) (lf 1008926169741606923) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 128654940913716) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166964805) (lf 1130534357481406472) (lf 48933166964805) (lf 48933166964805)) (node (lf 925806) (lf 882806691161735176) (lf 925806) (lf 925806))) (node (node (lf 647185) (lf 112160387203096) (lf 647185) (lf 647185)) (node (lf 35737416622125) (lf 126456320278586) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569923) (lf 1103503964563554326) (lf 14698569923) (lf 14698569923)) (node (lf 2056427) (lf 7969885229540465754124) (lf 2056427) (lf 2056427))) (node (node (lf 18143619768341) (lf 8634031075386093895708) (lf 18143619768341) (lf 18143619768341)) (node (lf 100617327796375) (lf 8634031101774372962380) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610245001371) (lf 1103503965637296166) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 7305658333195195957270) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 9150611975841031946284) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 15704342614) (lf 1581121) (lf 1581121)) (node (lf 16040911075) (lf 5534653800828964536328) (lf 16040911075) (lf 16040911075)) (node (lf 1053928083772227612) (lf 828753601907441700) (lf 1053928083772227612) (lf 1053928083772227612)))) (node (node (node (lf 4630814725) (lf 16643981319) (lf 4630814725) (lf 4630814725)) (node (lf 12416589961) (lf 9150503894947532996662) (lf 12416589961) (lf 12416589961)) (node (lf 120410282221763) (lf 1103490769752735756) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 675616911396077580) (lf 811059) (lf 811059))) (node (node (lf 1140957193) (lf 123155503644696) (lf 1140957193) (lf 1140957193)) (node (lf 16174817457) (lf 9150539929242110165056) (lf 16174817457) (lf 16174817457)) (node (lf 52232775720983) (lf 1130534358689366042) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 972862187813158932) (lf 3162371) (lf 3162371))) (node (node (lf 118759605084310) (lf 9150611967044938924060) (lf 118759605084310) (lf 118759605084310)) (node (lf 136902151184567) (lf 126457528238156) (lf 136902151184567) (lf 136902151184567)) (node (lf 15034212570) (lf 1130525564072607792) (lf 15034212570) (lf 15034212570)) (node (lf 3260743) (lf 7969876227838769135638) (lf 3260743) (lf 3260743))) (node (node (lf 87046201075363972919787536) (lf 8633913994989921583156) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033746499) (lf 128657893703776) (lf 5033746499) (lf 5033746499)) (node (lf 16711999717) (lf 792708304429285384) (lf 16711999717) (lf 16711999717)) (node (lf 1026919677798285323) (lf 7969876236634862157862) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 1630343) (lf 774702704563159064) (lf 1630343) (lf 1630343)) (node (lf 128655344107682) (lf 123157516910646) (lf 128655344107682) (lf 128655344107682)) (node (lf 15906480331) (lf 134701985955860) (lf 15906480331) (lf 15906480331)) (node (lf 1859763) (lf 7305586270103599759372) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 94568469331996) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 1080976068271767624) (lf 12282388643) (lf 12282388643)) (node (lf 48934106505241) (lf 134705073340448) (lf 48934106505241) (lf 48934106505241)) (node (lf 3260685) (lf 891803990382395412) (lf 3260685) (lf 3260685))) (node (node (lf 837756402579759250) (lf 8043600165833586163756) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 34638576115739) (lf 9150566961834990714964) (lf 34638576115739) (lf 34638576115739)) (node (lf 6913040483) (lf 1130511271360757822) (lf 6913040483) (lf 6913040483)) (node (lf 3244399) (lf 891813891624452122) (lf 3244399) (lf 3244399))) (node (node (lf 55528894341157) (lf 8633995059783214399540) (lf 55528894341157) (lf 55528894341157)) (node (lf 46734412161093) (lf 136355146301546) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040943819) (lf 693629111553441800) (lf 16040943819) (lf 16040943819)) (node (lf 12885426187) (lf 8191327243009885143088) (lf 12885426187) (lf 12885426187))))) (node (node (node (node (lf 155659) (lf 1080980466318344199) (lf 7969885257028256448574) (lf 155659)) (node (lf 1368103) (lf 8412724202890844700724) (lf 1368103) (lf 1368103)) (node (lf 47833655337027) (lf 1130507969201946632) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076833871) (lf 7010510420318724866056) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 112710479126669) (lf 918817891968155672) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468967) (lf 8634031091878768312378) (lf 7449468967) (lf 7449468967)) (node (lf 16107962572) (lf 1130494776001740822) (lf 16107962572) (lf 16107962572)) (node (lf 8121139288) (lf 7305658327697637818380) (lf 8121139288) (lf 8121139288))) (node (node (lf 84022336846697872777953286) (lf 8043645193033766928412) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424633159703) (lf 1117015860944044104) (lf 65424633159703) (lf 65424633159703)) (node (lf 1117015867454554264) (lf 1103478676869480486) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3293467) (lf 909835981346619412) (lf 3293467) (lf 3293467))) (node (node (lf 2214846487) (lf 116559775957036) (lf 2214846487) (lf 2214846487)) (node (lf 106115691405487) (lf 14630469718) (lf 106115691405487) (lf 106115691405487)) (node (lf 15906676933) (lf 1130534361642156102) (lf 15906676933) (lf 15906676933)) (node (lf 1008889888475185176) (lf 108863999754272) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 1597603) (lf 1026943869403299936) (lf 1597603) (lf 1597603)) (node (lf 12416589991) (lf 102266795671606) (lf 12416589991) (lf 12416589991)) (node (lf 48383411142724) (lf 1130485979237498892) (lf 48383411142724) (lf 48383411142724)) (node (lf 1974511) (lf 999900281473581064) (lf 1974511) (lf 1974511))) (node (node (lf 385055) (lf 8486457120597125791768) (lf 385055) (lf 385055)) (node (lf 11215908654132681342992) (lf 131953878499386) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734814781461) (lf 1130493676758532122) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056429) (lf 738672804676943892) (lf 2056429) (lf 2056429))) (node (node (lf 48930482233367) (lf 1026906483659030556) (lf 48930482233367) (lf 48930482233367)) (node (lf 7010591510958326464662) (lf 1080976068271849548) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1126021967331803290) (lf 134702523875376) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244337) (lf 7969786155846221561878) (lf 3244337) (lf 3244337))) (node (node (lf 18144022470681) (lf 9150638997438796218412) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362584096) (lf 8634085152666482901082) (lf 4362584096) (lf 4362584096)) (node (lf 16040911015) (lf 6493884492663606050824) (lf 16040911015) (lf 16040911015)) (node (lf 954857684640038919) (lf 8191327236412815376420) (lf 954857684640038919) (lf 954857684640038919)))) (node (node (node (lf 11074117765) (lf 7084252369413516525592) (lf 11074117765) (lf 11074117765)) (node (lf 828759099600830600) (lf 8634031089679745056822) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 119860459299010) (lf 1103503963892465676) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056437) (lf 747674506507747340) (lf 2056437) (lf 2056437))) (node (node (lf 3288473609) (lf 125354526933016) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 12885606464) (lf 3691421747) (lf 3691421747)) (node (lf 4353854988144777773126) (lf 137999849668640) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3252619) (lf 12348293140) (lf 3252619) (lf 3252619))) (node (node (lf 50031738724379) (lf 126454307012636) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526453) (lf 981901273039814740) (lf 12953526453) (lf 12953526453)) (node (lf 14967062686) (lf 134703329247300) (lf 14967062686) (lf 14967062686)) (node (lf 3195211) (lf 8191246163922941165590) (lf 3195211) (lf 3195211))) (node (node (lf 3422871587) (lf 105565196386356) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 8855473108646722584676) (lf 15235326147) (lf 15235326147)) (node (lf 2040039) (lf 972852292208459784) (lf 2040039) (lf 2040039)) (node (lf 12080701492) (lf 8191327237512327004198) (lf 12080701492) (lf 12080701492)))) (node (node (node (lf 79791760533807327459983364) (lf 6715425574329711493144) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3221594148) (lf 9150611981338590085174) (lf 3221594148) (lf 3221594148)) (node (lf 130305886871693) (lf 134702925594644) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007269) (lf 7231817308207136849932) (lf 2007269) (lf 2007269))) (node (node (lf 12013756563) (lf 8412526031313100505116) (lf 12013756563) (lf 12013756563)) (node (lf 6863008549520194945170) (lf 981901273039798344) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332287332377) (lf 1103473179177041956) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244303) (lf 882802288551657492) (lf 3244303) (lf 3244303))) (node (node (lf 981886983952621714) (lf 100067101294636) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325107) (lf 9150593983432754987092) (lf 12819325107) (lf 12819325107)) (node (lf 106993846205060452603936802) (lf 1130522266477199422) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3252619) (lf 747687700647411744) (lf 3252619) (lf 3252619))) (node (node (lf 10773348927598900822020) (lf 8265096207105371308084) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 55531042021381) (lf 134699301371912) (lf 55531042021381) (lf 55531042021381)) (node (lf 15906726117) (lf 747672307484590088) (lf 15906726117) (lf 15906726117)) (node (lf 119855827861576) (lf 972881985465417790) (lf 119855827861576) (lf 119855827861576))))) (node (node (node (node (lf 548883) (lf 119852807929867) (lf 8781650082664010203198) (lf 548883)) (node (lf 10847144907794593103878) (lf 8486529193584326639668) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 56630687899719) (lf 1130512367248523272) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192090855) (lf 8191102041038283653128) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 112711552966797) (lf 1026904284635660312) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040468655) (lf 12482953274) (lf 16040468655) (lf 16040468655)) (node (lf 16107962512) (lf 138001058545686) (lf 16107962512) (lf 16107962512)) (node (lf 17249018103) (lf 855785093665898508) (lf 17249018103) (lf 17249018103))) (node (node (lf 100615582834835) (lf 1116978477548503068) (lf 100615582834835) (lf 100615582834835)) (node (lf 531458844581478422) (lf 1080989262411497544) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 1794139) (lf 1103486373450989606) (lf 1794139) (lf 1794139)) (node (lf 3244321) (lf 999917870841004052) (lf 3244321) (lf 3244321))) (node (node (lf 4228112411) (lf 11543429164) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309487) (lf 15033172054) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892455) (lf 1103512764146368586) (lf 1892455) (lf 1892455)) (node (lf 774704900767711243) (lf 891817184522125344) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1409359877) (lf 15033491552) (lf 1409359877) (lf 1409359877)) (node (lf 1515687) (lf 100061330079798) (lf 1515687) (lf 1515687)) (node (lf 50033081294923) (lf 1103473177566429196) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105585) (lf 7453340364479616499720) (lf 2105585) (lf 2105585))) (node (node (lf 1187975) (lf 1035911484024733720) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 1008911876090298432) (lf 12953460911) (lf 12953460911)) (node (lf 46734747664404) (lf 1130500273828397082) (lf 46734747664404) (lf 46734747664404)) (node (lf 140754267570412) (lf 882787994900283412) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 48929945329673) (lf 8634058096983858167836) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653869361651826838) (lf 119860458373196) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034775) (lf 1103489672657010736) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277119) (lf 891813891356016662) (lf 3277119) (lf 3277119))) (node (node (lf 53328528777241) (lf 136350985551916) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115624272048) (lf 126458467762266) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407143526567) (lf 7453115184498247565320) (lf 131407143526567) (lf 131407143526567)) (node (lf 864790093561856052) (lf 855785095410728998) (lf 864790093561856052) (lf 864790093561856052)))) (node (node (node (lf 1105927) (lf 8486204919017992585240) (lf 1105927) (lf 1105927)) (node (lf 15772000419) (lf 1008906378532274230) (lf 15772000419) (lf 15772000419)) (node (lf 128657491845314) (lf 134700240912404) (lf 128657491845314) (lf 128657491845314)) (node (lf 2056439) (lf 882782497342128140) (lf 2056439) (lf 2056439))) (node (node (lf 1187981) (lf 9150638986443679940632) (lf 1187981) (lf 1187981)) (node (lf 3959873587) (lf 9150611986836148224064) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348821) (lf 16845832224) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178761) (lf 118753161642004) (lf 3178761) (lf 3178761))) (node (node (lf 102815008792731) (lf 136349911810076) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622837) (lf 1053958868151484500) (lf 16711622837) (lf 16711622837)) (node (lf 53332622901280) (lf 138002266783818) (lf 53332622901280) (lf 53332622901280)) (node (lf 3342667) (lf 101165404782618) (lf 3342667) (lf 3342667))) (node (node (lf 12013838499) (lf 1035926877187407924) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 128658162139236) (lf 14161633475) (lf 14161633475)) (node (lf 136355549855972) (lf 6051207670890045292552) (lf 136355549855972) (lf 136355549855972)) (node (lf 981886979388424203) (lf 891813893100847152) (lf 981886979388424203) (lf 981886979388424203)))) (node (node (node (lf 10268844169) (lf 9150395792063801491480) (lf 10268844169) (lf 10268844169)) (node (lf 11879686309) (lf 9150639002936354357302) (lf 11879686309) (lf 11879686309)) (node (lf 130305886822541) (lf 138001997414420) (lf 130305886822541) (lf 130305886822541)) (node (lf 8121147495) (lf 747674506507845644) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801122323) (lf 98966515908636) (lf 46732801122323) (lf 46732801122323)) (node (lf 29140413874196) (lf 1117009263874179144) (lf 29140413874196) (lf 29140413874196)) (node (lf 66526963769417) (lf 134702523777060) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178773) (lf 104465953177620) (lf 3178773) (lf 3178773))) (node (node (lf 15944730714125) (lf 94563771940908) (lf 15944730714125) (lf 15944730714125)) (node (lf 1126004372998078618) (lf 8855464092651374805076) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15369789603) (lf 1103492972534120516) (lf 15369789603) (lf 15369789603)) (node (lf 112159246352395) (lf 891802890870751264) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 125905692565667) (lf 9150539922645040398388) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311491) (lf 1130488177992351752) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177933) (lf 882780298318970888) (lf 16175177933) (lf 16175177933)) (node (lf 1105992) (lf 999906881764573252) (lf 1105992) (lf 1105992))))) (node (node (node (node (lf 1204357) (lf 131950455947350) (lf 8191327255104513048646) (lf 1204357)) (node (lf 12282290339) (lf 8855473082258443518004) (lf 12282290339) (lf 12282290339)) (node (lf 13356253318) (lf 1130522262853320712) (lf 13356253318) (lf 13356253318)) (node (lf 131957436268718) (lf 7231916385199915925512) (lf 131957436268718) (lf 131957436268718))) (node (node (lf 918828892453732493) (lf 1116976278525247512) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12819226791) (lf 8634085135074296856634) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 1130512368188047382) (lf 6107619411) (lf 6107619411)) (node (lf 17249018041) (lf 1071957875780075532) (lf 17249018041) (lf 17249018041))) (node (node (lf 819738705199775878) (lf 9150503880653881835548) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 101717107859607) (lf 1117021358502264904) (lf 101717107859607) (lf 101717107859607)) (node (lf 51683154083914) (lf 1130512369261789222) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162407) (lf 972859988789952534) (lf 3162407) (lf 3162407))) (node (node (lf 6375858207) (lf 8634085127377715462188) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299327646) (lf 15301640278) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 531485236082262086) (lf 1130534362850115672) (lf 531485236082262086) (lf 531485236082262086)) (node (lf 954848891969896476) (lf 909835981346619424) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 2483134469) (lf 15436144742) (lf 2483134469) (lf 2483134469)) (node (lf 1450149) (lf 1053942375476953142) (lf 1450149) (lf 1450149)) (node (lf 58829979607107) (lf 134702523580428) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 7969885227341442498568) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 9150566928849641881624) (lf 1433735) (lf 1433735)) (node (lf 16174686381) (lf 112163071557696) (lf 16174686381) (lf 16174686381)) (node (lf 134154915848402) (lf 1103490770692259866) (lf 134154915848402) (lf 134154915848402)) (node (lf 17248952545) (lf 101165404733460) (lf 17248952545) (lf 17248952545))) (node (node (lf 119307280507017) (lf 9150593952646429409308) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107974297) (lf 8855464088253328293964) (lf 101717107974297) (lf 101717107974297)) (node (lf 105784551419033653416149022) (lf 1103492971191943216) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227973) (lf 7305766419586253045782) (lf 3227973) (lf 3227973))) (node (node (lf 53328528744465) (lf 9150404814656219037748) (lf 53328528744465) (lf 53328528744465)) (node (lf 140750441873584) (lf 136354072559706) (lf 140750441873584) (lf 140750441873584)) (node (lf 131407143297191) (lf 693629111150739464) (lf 131407143297191) (lf 131407143297191)) (node (lf 954862082686615563) (lf 972878685722574886) (lf 954862082686615563) (lf 954862082686615563)))) (node (node (node (lf 581639) (lf 6641602569237720039448) (lf 581639) (lf 581639)) (node (lf 15772115107) (lf 12214517814) (lf 15772115107) (lf 15772115107)) (node (lf 5167988748) (lf 16844587028) (lf 5167988748) (lf 5167988748)) (node (lf 2056419) (lf 999876089398591500) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 6641602571436743295004) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 128655746220096) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348809) (lf 138001997414432) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293449) (lf 101166075904020) (lf 3293449) (lf 3293449))) (node (node (lf 120409073885339) (lf 9150395803058917769260) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184537) (lf 8412697198885266473044) (lf 136902151184537) (lf 136902151184537)) (node (lf 17248821471) (lf 138003608961118) (lf 17248821471) (lf 17248821471)) (node (lf 3277151) (lf 972862187813208090) (lf 3277151) (lf 3277151))) (node (node (lf 1859747) (lf 12080185396) (lf 1859747) (lf 1859747)) (node (lf 46734143692867) (lf 128658296356966) (lf 46734143692867) (lf 46734143692867)) (node (lf 7382851682) (lf 7231799291609604079624) (lf 7382851682) (lf 7382851682)) (node (lf 981890277923356679) (lf 7305793455477668479024) (lf 981890277923356679) (lf 981890277923356679)))) (node (node (node (lf 614411) (lf 819738700836945944) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 136351656640566) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 138003608223764) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 882782497342226444) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 8412535038512355262492) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152566751396) (lf 128649974693960) (lf 134152566751396) (lf 134152566751396)) (node (lf 103971162662587912732344344) (lf 1103489671851704356) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3211543) (lf 118759604551700) (lf 3211543) (lf 3211543))) (node (node (lf 15944663597068) (lf 8633995055385167888428) (lf 15944663597068) (lf 15944663597068)) (node (lf 35738356244511) (lf 8855473099850629562452) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772442819) (lf 1103512763743715396) (lf 15772442819) (lf 15772442819)) (node (lf 136348502523915) (lf 891803990382395424) (lf 136348502523915) (lf 136348502523915))) (node (node (lf 15369347237) (lf 1053941275965440052) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311429) (lf 1130493675550572552) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906480301) (lf 999873890375434248) (lf 15906480301) (lf 15906480301)) (node (lf 13690830859) (lf 999907981276201030) (lf 13690830859) (lf 13690830859)))))) (node (node (node (node (node (lf 155653) (lf 1026937272333533268) (lf 1071978769453793374) (lf 155653)) (node (lf 125906229502117) (lf 8412697181293080428596) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026937276495052932) (lf 134702523547656) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129856929839) (lf 7453223270889304653832) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 81000834017446539126980612) (lf 8412580072309605793816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228259887) (lf 9150503897146556252218) (lf 4228259887) (lf 4228259887)) (node (lf 15101173905) (lf 1103472078725873686) (lf 15101173905) (lf 15101173905)) (node (lf 16577781943) (lf 7305649320498383061004) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237015) (lf 8633913981795782049820) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 1117012562409111624) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930329) (lf 1103503965503078436) (lf 136904298930329) (lf 136904298930329)) (node (lf 3195163) (lf 891820483057057812) (lf 3195163) (lf 3195163))) (node (node (lf 1286284) (lf 8634031084182186917932) (lf 1286284) (lf 1286284)) (node (lf 11732417495893667069982) (lf 131955623329876) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 55531914428452) (lf 1103503967784779846) (lf 55531914428452) (lf 55531914428452)) (node (lf 954846689523597323) (lf 999895880608120864) (lf 954846689523597323) (lf 954846689523597323)))) (node (node (node (lf 1597575) (lf 1117012563415990362) (lf 1597575) (lf 1597575)) (node (lf 11879637157) (lf 131953475846196) (lf 11879637157) (lf 11879637157)) (node (lf 40136939708425) (lf 134699569807372) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584202800) (lf 891813890416492552) (lf 7584202800) (lf 7584202800))) (node (node (lf 253963) (lf 954846689658306584) (lf 253963) (lf 253963)) (node (lf 62126769446959) (lf 9150639005135377612858) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569875) (lf 1130525562327777302) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 8191246158425383026700) (lf 2056411) (lf 2056411))) (node (node (lf 13745439023113) (lf 8855392004271011168284) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 8855392030659290234956) (lf 105015642742935) (lf 105015642742935)) (node (lf 120410684874907) (lf 1130525563401519142) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326247) (lf 7969741119849947774998) (lf 3326247) (lf 3326247))) (node (node (lf 14966579351) (lf 125355869110316) (lf 14966579351) (lf 14966579351)) (node (lf 35738356162593) (lf 16107044950) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007367) (lf 5682227753418909384712) (lf 15504007367) (lf 15504007367)) (node (lf 10470088732) (lf 855785095276511268) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 9463472261) (lf 16643981323) (lf 9463472261) (lf 9463472261)) (node (lf 1515697) (lf 112162400469046) (lf 1515697) (lf 1515697)) (node (lf 129206375243971) (lf 1130512367516958732) (lf 129206375243971) (lf 129206375243971)) (node (lf 679987) (lf 693631310173995020) (lf 679987) (lf 679987))) (node (node (lf 2214731789) (lf 8486529178191163850776) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607889) (lf 116561118134336) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106488855) (lf 134701180551200) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 90162369658900) (lf 3187075) (lf 3187075))) (node (node (lf 972878684850667656) (lf 125354795368476) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416639129) (lf 9150639015030982262860) (lf 12416639129) (lf 12416639129)) (node (lf 123160269373598) (lf 1103512762401538096) (lf 123160269373598) (lf 123160269373598)) (node (lf 3293511) (lf 8191237156723686408214) (lf 3293511) (lf 3293511))) (node (node (lf 87046201075363972785569808) (lf 102266661453876) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 13356277955) (lf 131956428636256) (lf 13356277955) (lf 13356277955)) (node (lf 1892581) (lf 101164196724744) (lf 1892581) (lf 1892581)) (node (lf 1053941277911760948) (lf 8191237165519779430438) (lf 1053941277911760948) (lf 1053941277911760948)))) (node (node (node (lf 1122313) (lf 8412490000317058220056) (lf 1122313) (lf 1122313)) (node (lf 128655344124066) (lf 8486529194683838267446) (lf 128655344124066) (lf 128655344124066)) (node (lf 13758980237) (lf 138000520839188) (lf 13758980237) (lf 13758980237)) (node (lf 1728691) (lf 7969669056758351577100) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 6715425576528734748700) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 1117004865827602504) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882073) (lf 138003608223776) (lf 66526426882073) (lf 66526426882073)) (node (lf 3293453) (lf 972868784883023892) (lf 3293453) (lf 3293453))) (node (node (lf 981871590655615122) (lf 8264961094718503436332) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4161232946) (lf 119860995244116) (lf 4161232946) (lf 4161232946)) (node (lf 7181475939) (lf 1130512370872401982) (lf 7181475939) (lf 7181475939)) (node (lf 3285391) (lf 8191210137324945391642) (lf 3285391) (lf 3285391))) (node (node (lf 55528894275589) (lf 9150503893848021368884) (lf 55528894275589) (lf 55528894275589)) (node (lf 55530505183301) (lf 136355548954736) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772442827) (lf 828747002958528520) (lf 15772442827) (lf 15772442827)) (node (lf 112159246352456) (lf 8781623053369664536624) (lf 112159246352456) (lf 112159246352456))))) (node (node (node (node (lf 286731) (lf 1117009264881107028) (lf 8191246185913173721150) (lf 286731)) (node (lf 30239724199971) (lf 8634085131775761973300) (lf 30239724199971) (lf 30239724199971)) (node (lf 56629748359235) (lf 1103489669972656136) (lf 56629748359235) (lf 56629748359235)) (node (lf 110620845065368920025317422) (lf 7231871349203642138632) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 112711552868493) (lf 954846689523990552) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449600047) (lf 9150539925943575281722) (lf 7449600047) (lf 7449600047)) (node (lf 15034056848) (lf 1103478675795738646) (lf 15034056848) (lf 15034056848)) (node (lf 991350) (lf 8191102043237306908684) (lf 991350) (lf 991350))) (node (node (lf 84023517438318590189256710) (lf 105563585773596) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 279253416822489110) (lf 15033172040) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 136354006204568) (lf 1130500274633703462) (lf 136354006204568) (lf 136354006204568)) (node (lf 3326235) (lf 972886377069330452) (lf 3326235) (lf 3326235))) (node (node (lf 4228128799) (lf 981879282807259180) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405471) (lf 1026943867054456918) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906676901) (lf 1103500669518282826) (lf 15906676901) (lf 15906676901)) (node (lf 1026904286984699928) (lf 118759604551712) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 873787397950718084) (lf 1035951068658057312) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11879637129) (lf 864791188845625398) (lf 11879637129) (lf 11879637129)) (node (lf 48383411142664) (lf 1130488178260787212) (lf 48383411142664) (lf 48383411142664)) (node (lf 16175194289) (lf 1071957875511640072) (lf 16175194289) (lf 16175194289))) (node (node (lf 647199) (lf 9150539907251877609496) (lf 647199) (lf 647199)) (node (lf 11216124826914795126800) (lf 136351925076026) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 1103473178505953306) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105589) (lf 747680004065902612) (lf 2105589) (lf 2105589))) (node (node (lf 48929945346057) (lf 1053928081825906716) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651925158) (lf 1117004865827684428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 138001058758704) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260721) (lf 8781442895090918227990) (lf 3260721) (lf 3260721))) (node (node (lf 35736342749213) (lf 128654404042796) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362469408) (lf 123159932829786) (lf 4362469408) (lf 4362469408)) (node (lf 16577781959) (lf 828739306377019400) (lf 16577781959) (lf 16577781959)) (node (lf 94567060389932) (lf 828759099599880230) (lf 94567060389932) (lf 94567060389932)))) (node (node (node (lf 13221601413) (lf 702645109585575960) (lf 13221601413) (lf 13221601413)) (node (lf 12550791341) (lf 8855392018564662329398) (lf 12550791341) (lf 12550791341)) (node (lf 128656552321218) (lf 1130525561656688652) (lf 128656552321218) (lf 128656552321218)) (node (lf 2007267) (lf 792710503452540940) (lf 2007267) (lf 2007267))) (node (node (lf 3288604689) (lf 8855473066865280729112) (lf 3288604689) (lf 3288604689)) (node (lf 3959857203) (lf 119859653066816) (lf 3959857203) (lf 3959857203)) (node (lf 4353854988144777773078) (lf 134701985955872) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3260675) (lf 104457765650452) (lf 3260675) (lf 3260675))) (node (node (lf 85231410240267290920763402) (lf 9150638988642703196188) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115288703129) (lf 1008922871206690900) (lf 106115288703129) (lf 106115288703129)) (node (lf 1843297) (lf 134703463465030) (lf 1843297) (lf 1843297)) (node (lf 3244363) (lf 8781541974282720559126) (lf 3244363) (lf 3244363))) (node (node (lf 6644097059) (lf 954862082686779444) (lf 6644097059) (lf 6644097059)) (node (lf 13624729795) (lf 9150621013826612281444) (lf 13624729795) (lf 13624729795)) (node (lf 1974501) (lf 999873890375335944) (lf 1974501) (lf 1974501)) (node (lf 12080021515) (lf 8781623047872106397734) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 9740205138888510980100) (lf 810731500642664472) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3221594124) (lf 125356540198966) (lf 3221594124) (lf 3221594124)) (node (lf 15906480325) (lf 138001460477972) (lf 15906480325) (lf 15906480325)) (node (lf 2007253) (lf 7305604284502109274124) (lf 2007253) (lf 2007253))) (node (node (lf 14161240211) (lf 8486313007608072929308) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 1008922871206674504) (lf 1482805) (lf 1482805)) (node (lf 66526426865737) (lf 1130494776941264932) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 891809487940616212) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 9150422824656682041388) (lf 1286173) (lf 1286173)) (node (lf 105015911276699) (lf 123159530176596) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 1130525565012131902) (lf 15504023779) (lf 15504023779)) (node (lf 3187075) (lf 792723697592205344) (lf 3187075) (lf 3187075))) (node (node (lf 11611185315) (lf 8412670159695316156468) (lf 11611185315) (lf 11611185315)) (node (lf 97926090784102505085681668) (lf 137997836255240) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15906726093) (lf 792708304429383688) (lf 15906726093) (lf 15906726093)) (node (lf 123154362794056) (lf 891820490707484740) (lf 123154362794056) (lf 123154362794056))))) (node (node (node (node (lf 548899) (lf 123154362794070) (lf 7969885260326791331908) (lf 548899)) (node (lf 10847144912192639614982) (lf 8634103146174271488052) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98530627489893313900199942) (lf 1103492968507588616) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411994799) (lf 8781397851398063046664) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 774704907479523460) (lf 1035911484024619032) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433767) (lf 8412697184591615311930) (lf 1433767) (lf 1433767)) (node (lf 1728595) (lf 1130507970141470742) (lf 1728595) (lf 1728595)) (node (lf 16712130777) (lf 882806691430170636) (lf 16712130777) (lf 16712130777))) (node (node (lf 100615985504407) (lf 10469572636) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107957911) (lf 1117018059967332424) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909905947) (lf 1130507971215212582) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277089) (lf 101165136347158) (lf 3277089) (lf 3277089))) (node (node (lf 6375596059) (lf 8265123224305089069100) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309471) (lf 1053967664244621398) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029808365607) (lf 1130534361910591562) (lf 61029808365607) (lf 61029808365607)) (node (lf 810733703893778460) (lf 891820483057057824) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 2483101701) (lf 15033171979) (lf 2483101701) (lf 2483101701)) (node (lf 1368201) (lf 981884780365283382) (lf 1368201) (lf 1368201)) (node (lf 50032947060803) (lf 1130494775330652172) (lf 50032947060803) (lf 50032947060803)) (node (lf 17248952497) (lf 7969849198544423469064) (lf 17248952497) (lf 17248952497))) (node (node (lf 1302673) (lf 1053925882802651160) (lf 1302673) (lf 1302673)) (node (lf 132504104607919) (lf 1116998268757803072) (lf 132504104607919) (lf 132504104607919)) (node (lf 48384216432660) (lf 138001058578458) (lf 48384216432660) (lf 48384216432660)) (node (lf 17249018097) (lf 891795194289242132) (lf 17249018097) (lf 17249018097))) (node (node (lf 48930482233353) (lf 119857237147676) (lf 48930482233353) (lf 48930482233353)) (node (lf 9076653868811560468630) (lf 9150593979034708475980) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034767) (lf 1130511270421233712) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309887) (lf 972878684648833046) (lf 3309887) (lf 3309887))) (node (node (lf 35736342732817) (lf 819754093060210740) (lf 35736342732817) (lf 35736342732817)) (node (lf 1153027620231119024) (lf 9150639022727563657306) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 127008828350631) (lf 8190984947447971807240) (lf 127008828350631) (lf 127008828350631)) (node (lf 98965106786356) (lf 882806693175001126) (lf 98965106786356) (lf 98965106786356)))) (node (node (node (lf 73735) (lf 8855139800492854706200) (lf 73735) (lf 73735)) (node (lf 15772115117) (lf 1026920777310191670) (lf 15772115117) (lf 15772115117)) (node (lf 1679437) (lf 137998775795732) (lf 1679437) (lf 1679437)) (node (lf 2023651) (lf 891789696731086860) (lf 2023651) (lf 2023651))) (node (node (lf 1187977) (lf 128653061865496) (lf 1187977) (lf 1187977)) (node (lf 3691405331) (lf 125357211287616) (lf 3691405331) (lf 3691405331)) (node (lf 48934106603593) (lf 138001460477984) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211529) (lf 122052099178516) (lf 3211529) (lf 3211529))) (node (node (lf 120407194837147) (lf 7822230229749414133804) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614280857) (lf 1080980466318360660) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510329888) (lf 134704671424600) (lf 6510329888) (lf 6510329888)) (node (lf 3178841) (lf 855768595756744730) (lf 3178841) (lf 3178841))) (node (node (lf 15235063971) (lf 1053941275965325364) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 131956697071716) (lf 15235375299) (lf 15235375299)) (node (lf 1925227) (lf 6124994647185017716744) (lf 1925227) (lf 1925227)) (node (lf 954868679756480519) (lf 909828291610361904) (lf 954868679756480519) (lf 954868679756480519)))) (node (node (node (lf 684626317392527492) (lf 98966247473176) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879686285) (lf 128655075131446) (lf 11879686285) (lf 11879686285)) (node (lf 1062962225558880396) (lf 138002265882644) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121147479) (lf 792710503452639244) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004497941) (lf 7822239228152575868956) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557064724) (lf 14227767368) (lf 3557064724) (lf 3557064724)) (node (lf 53332287234073) (lf 138001058660388) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195157) (lf 107764488110100) (lf 3195157) (lf 3195157))) (node (node (lf 18143888187405) (lf 1053936877918814252) (lf 18143888187405) (lf 18143888187405)) (node (lf 1564735) (lf 9150611997831264501844) (lf 1564735) (lf 1564735)) (node (lf 15772475619) (lf 1103500669115629636) (lf 15772475619) (lf 15772475619)) (node (lf 116557292929035) (lf 792724797103849504) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 125906229436579) (lf 116560312827956) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182403) (lf 134699301470216) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177901) (lf 891787497707929608) (lf 16175177901) (lf 16175177901)) (node (lf 954875280248963148) (lf 1071964475802632260) (lf 954875280248963148) (lf 954875280248963148))))) (node (node (node (node (lf 1335429) (lf 136348502523990) (lf 8191327257303536304202) (lf 1335429)) (node (lf 15503515811) (lf 9150620987438333214772) (lf 15503515811) (lf 15503515811)) (node (lf 126457193447558) (lf 1103503963624030216) (lf 126457193447558) (lf 126457193447558)) (node (lf 131957436235950) (lf 7453277314084833198088) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 918828892453707908) (lf 10201137176) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16040452263) (lf 123157785346106) (lf 16040452263) (lf 16040452263)) (node (lf 14698586323) (lf 1130514567211335702) (lf 14698586323) (lf 14698586323)) (node (lf 141303956054201) (lf 8191210129628363997196) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 819742003801809030) (lf 112160655638556) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 135802102669463) (lf 15704342600) (lf 135802102669463) (lf 135802102669463)) (node (lf 51683154083866) (lf 1103492970520854566) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211559) (lf 7305649325995941199894) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 9150593961442522431532) (lf 10671579287) (lf 10671579287)) (node (lf 864796144299262110) (lf 1080990361923141718) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 531485236082262054) (lf 1103512765488545886) (lf 531485236082262054) (lf 531485236082262054)) (node (lf 954848888546885643) (lf 972886377069330464) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 4630618117) (lf 15435874315) (lf 4630618117) (lf 4630618117)) (node (lf 12416491657) (lf 12214403126) (lf 12416491657) (lf 12416491657)) (node (lf 99739700883462732043010058) (lf 1103486371706159116) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 8191246156226359771144) (lf 974931) (lf 974931))) (node (node (lf 1433759) (lf 119856968712216) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 954868679890862144) (lf 106114751766673) (lf 106114751766673)) (node (lf 134154714497220) (lf 1130512368456482842) (lf 134154714497220) (lf 134154714497220)) (node (lf 17248952513) (lf 855768595756695572) (lf 17248952513) (lf 17248952513))) (node (node (lf 119309428007063) (lf 123155772080156) (lf 119309428007063) (lf 119309428007063)) (node (lf 136901614297269) (lf 9150611993433217990732) (lf 136901614297269) (lf 136901614297269)) (node (lf 12913153249393756454942) (lf 1130514568956166192) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162439) (lf 7969849206241004863510) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293657) (lf 100067638165556) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 9150612004428334268512) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 74768938336264) (lf 135805189808295) (lf 135805189808295)) (node (lf 981883680853491723) (lf 999900283486847014) (lf 981883680853491723) (lf 981883680853491723)))) (node (node (node (lf 1122439) (lf 6715389545532692463640) (lf 1122439) (lf 1122439)) (node (lf 102266259734690) (lf 8634058111277509328950) (lf 102266259734690) (lf 102266259734690)) (node (lf 42336164282380) (lf 134701180551188) (lf 42336164282380) (lf 42336164282380)) (node (lf 2056403) (lf 1071933684510261260) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 7822194192156302082076) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 9150666030031676768320) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769431) (lf 138002265882656) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 792724797103849492) (lf 3178765) (lf 3178765))) (node (node (lf 120407194820755) (lf 98967589650476) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622809) (lf 8486484175180238897236) (lf 16711622809) (lf 16711622809)) (node (lf 17248821465) (lf 134706147819630) (lf 17248821465) (lf 17248821465)) (node (lf 3318163) (lf 828753601236353050) (lf 3318163) (lf 3318163))) (node (node (lf 1351717) (lf 7822338320538517733428) (lf 1351717) (lf 1351717)) (node (lf 46734412128323) (lf 131956831289446) (lf 46734412128323) (lf 46734412128323)) (node (lf 7382851658) (lf 7305586267904576503816) (lf 7382851658) (lf 7382851658)) (node (lf 1026926277217255488) (lf 7969876242132420296752) (lf 1026926277217255488) (lf 1026926277217255488)))) (node (node (node (lf 1155085) (lf 100065759117336) (lf 1155085) (lf 1155085)) (node (lf 130304007577741) (lf 864793387868880954) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 138004682096660) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 891789696731185164) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801122309) (lf 8633895967397272535068) (lf 46732801122309) (lf 46732801122309)) (node (lf 134152768102564) (lf 131948912230472) (lf 134152768102564) (lf 134152768102564)) (node (lf 103972048106303450790821912) (lf 1103490771363348516) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3227927) (lf 122058139484180) (lf 3227927) (lf 3227927))) (node (node (lf 10537353356) (lf 9150503889449974857772) (lf 10537353356) (lf 10537353356)) (node (lf 35738356211759) (lf 9150621005030519259220) (lf 35738356211759) (lf 35738356211759)) (node (lf 8634112179769926238370) (lf 1130534361507938372) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 702645113813434392) (lf 999890383049900064) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 12148056197) (lf 1080962874132316212) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182341) (lf 1103473177297993736) (lf 125908377182341) (lf 125908377182341)) (node (lf 8855504637150434525356) (lf 1071931485487104008) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 116557292945492) (lf 1071965575314260038) (lf 116557292945492) (lf 116557292945492)))))) (node (node (node (node (node (lf 286725) (lf 1035944471588290644) (lf 7305793463174249873470) (lf 286725)) (node (lf 125905692565637) (lf 8634058110177997701172) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276964839556) (lf 138001058430984) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129856897103) (lf 6494001586253917896712) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 81000834017453136398098442) (lf 8855301930079440338968) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449485359) (lf 8265096210403906191418) (lf 7449485359) (lf 7449485359)) (node (lf 16174915729) (lf 1130493676490096662) (lf 16174915729) (lf 16174915729)) (node (lf 136356019617974) (lf 828753600296828940) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 30238650343447) (lf 9150422815860589019164) (lf 30238650343447) (lf 30238650343447)) (node (lf 65425170161703) (lf 14630469704) (lf 65425170161703) (lf 65425170161703)) (node (lf 136354476007636) (lf 1103512761596231716) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244315) (lf 972885277557686292) (lf 3244315) (lf 3244315))) (node (node (lf 1302559) (lf 8855392013067104190508) (lf 1302559) (lf 1302559)) (node (lf 11732412989545260630046) (lf 136353669906516) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6778552356) (lf 1130525565549002822) (lf 6778552356) (lf 6778552356)) (node (lf 83571944112152) (lf 104465953177632) (lf 83571944112152) (lf 83571944112152)))) (node (node (node (lf 1335443) (lf 14630838362) (lf 1335443) (lf 1335443)) (node (lf 12416508069) (lf 136351522422836) (lf 12416508069) (lf 12416508069)) (node (lf 48933166964745) (lf 137998104690700) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584202800) (lf 909828288926007304) (lf 7584202800) (lf 7584202800))) (node (node (lf 385035) (lf 8265096191712208519192) (lf 385035) (lf 385035)) (node (lf 62126769446957) (lf 128655343566906) (lf 62126769446957) (lf 62126769446957)) (node (lf 981901281160872082) (lf 1130534358420930582) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2056379) (lf 8191327223218675843084) (lf 2056379) (lf 2056379))) (node (node (lf 48929945346069) (lf 9150539909450900865052) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802505322663) (lf 9150539935839179931724) (lf 135802505322663) (lf 135802505322663)) (node (lf 1126021967331868874) (lf 1103512761730449446) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3178801) (lf 8781397859094644441110) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 8634112148975479734316) (lf 14966841503) (lf 14966841503)) (node (lf 35738289045536) (lf 16643981398) (lf 35738289045536) (lf 35738289045536)) (node (lf 16577847527) (lf 630578716770140168) (lf 16577847527) (lf 16577847527)) (node (lf 10469212171) (lf 972878685588357156) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 11074084997) (lf 6346382606463792283672) (lf 11074084997) (lf 11074084997)) (node (lf 1450121) (lf 8265096208204882935862) (lf 1450121) (lf 1450121)) (node (lf 129207314784459) (lf 1130514566540247052) (lf 129207314784459) (lf 129207314784459)) (node (lf 64877763379250) (lf 76967961591820) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 3288473613) (lf 8855464059666025971736) (lf 3288473613) (lf 3288473613)) (node (lf 8855301943827497320592) (lf 1008911876090413120) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641372183) (lf 137999715434528) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 91262015504404) (lf 3195139) (lf 3195139))) (node (node (lf 118759605084296) (lf 8634112140179386712092) (lf 118759605084296) (lf 118759605084296)) (node (lf 16711622839) (lf 128656551526476) (lf 16711622839) (lf 16711622839)) (node (lf 123160269373598) (lf 1130534360165761072) (lf 123160269373598) (lf 123160269373598)) (node (lf 3342663) (lf 7453376400973216923670) (lf 3342663) (lf 3342663))) (node (node (lf 1335331) (lf 864790089333997620) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 136354475212896) (lf 13624713411) (lf 13624713411)) (node (lf 16712081639) (lf 882780298318872584) (lf 16712081639) (lf 16712081639)) (node (lf 1053941275965161483) (lf 8781532975879558823974) (lf 1053941275965161483) (lf 1053941275965161483)))) (node (node (node (lf 13745036271621) (lf 9150359763266782461976) (lf 13745036271621) (lf 13745036271621)) (node (lf 1417261) (lf 8634103147273783115830) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 16443179028) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224480056518695862450) (lf 828747003226963980) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 810733699665920028) (lf 12013723795) (lf 12013723795)) (node (lf 12550824099) (lf 13690830920) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 134706147213344) (lf 53332287332425) (lf 53332287332425)) (node (lf 3162383) (lf 1071947978161569812) (lf 3162383) (lf 3162383))) (node (node (lf 981886983952629915) (lf 8855256905078282829868) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34088820293658) (lf 8412724220483030745172) (lf 34088820293658) (lf 34088820293658)) (node (lf 6778806339) (lf 1130514569895690302) (lf 6778806339) (lf 6778806339)) (node (lf 3309935) (lf 7305793443383040573466) (lf 3309935) (lf 3309935))) (node (node (lf 10773132750418740527108) (lf 112162266251316) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 55531042054213) (lf 1103458883646619656) (lf 55531042054213) (lf 55531042054213)) (node (lf 9224444023324234498250) (lf 7453178234893030866952) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 116553870278663) (lf 882809992917844030) (lf 116553870278663) (lf 116553870278663))))) (node (node (node (node (lf 548875) (lf 14228185172) (lf 8191327250706466537534) (lf 548875)) (node (lf 56628540203047) (lf 9150593965840568942644) (lf 56628540203047) (lf 56628540203047)) (node (lf 47834058006599) (lf 1130511267736879112) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503521126143398363182) (lf 7453232278088559411208) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 95118293049477) (lf 83568655663128) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450159) (lf 116560715481146) (lf 1450159) (lf 1450159)) (node (lf 16107798672) (lf 1130500273559961622) (lf 16107798672) (lf 16107798672)) (node (lf 8121139288) (lf 7231916387398939181068) (lf 8121139288) (lf 8121139288))) (node (node (lf 84023517546408279848181766) (lf 954848888547246108) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 531458844581576726) (lf 1035953265466703944) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 136354476007576) (lf 134702523793446) (lf 136354476007576) (lf 136354476007576)) (node (lf 3178785) (lf 999907975236206612) (lf 3178785) (lf 3178785))) (node (node (lf 6375612447) (lf 1053936877918928940) (lf 6375612447) (lf 6375612447)) (node (lf 106115691372719) (lf 1053965465221333078) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369543845) (lf 1103503968053215306) (lf 15369543845) (lf 15369543845)) (node (lf 1035911486239457304) (lf 122058139484192) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 1089541) (lf 1053965467167572064) (lf 1089541) (lf 1089541)) (node (lf 1450151) (lf 8412580088802280210486) (lf 1450151) (lf 1450151)) (node (lf 48383411126280) (lf 137998104789004) (lf 48383411126280) (lf 48383411126280)) (node (lf 1974509) (lf 7231979435594699227144) (lf 1974509) (lf 1974509))) (node (node (lf 647215) (lf 116558433779736) (lf 647215) (lf 647215)) (node (lf 11216124835161333678096) (lf 954868679756546112) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48384216547396) (lf 1130494776270176282) (lf 48384216547396) (lf 48384216547396)) (node (lf 2105581) (lf 792716001010696212) (lf 2105581) (lf 2105581))) (node (node (lf 18143619751945) (lf 1116978477548617756) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925142) (lf 13690912844) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 1103486374122078256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309873) (lf 855785094336987158) (lf 3309873) (lf 3309873))) (node (node (lf 35736342749209) (lf 9150666019036560490540) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691389105) (lf 8634103167064992415834) (lf 106115691389105) (lf 106115691389105)) (node (lf 15503777959) (lf 7231754255613330292744) (lf 15503777959) (lf 15503777959)) (node (lf 1053936877918584843) (lf 7231916401692590342182) (lf 1053936877918584843) (lf 1053936877918584843)))) (node (node (node (lf 13221798021) (lf 7822122132363240767512) (lf 13221798021) (lf 13221798021)) (node (lf 15772016813) (lf 9150539923744552026166) (lf 15772016813) (lf 15772016813)) (node (lf 128657491853515) (lf 1103512759985618956) (lf 128657491853515) (lf 128657491853515)) (node (lf 2007251) (lf 101164465160204) (lf 2007251) (lf 2007251))) (node (node (lf 9731940489) (lf 9150620972045170425880) (lf 9731940489) (lf 9731940489)) (node (lf 3557187619) (lf 9150593972437638709312) (lf 3557187619) (lf 3557187619)) (node (lf 4353827965996922093590) (lf 138000520839200) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3293443) (lf 107756703186964) (lf 3293443) (lf 3293443))) (node (node (lf 85232590831888008332066826) (lf 128653330300956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184565) (lf 1026937269984608340) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690018337) (lf 138001998348358) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260747) (lf 8781559988681230073878) (lf 3260747) (lf 3260747))) (node (node (lf 11208532131) (lf 98961818452020) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 126459138850916) (lf 14161600707) (lf 14161600707)) (node (lf 2040037) (lf 1071931485487005704) (lf 2040037) (lf 2040037)) (node (lf 864791188308672523) (lf 855785096081817648) (lf 864791188308672523) (lf 864791188308672523)))) (node (node (node (lf 9740205143287027277830) (lf 8412526029114077249560) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3020193804) (lf 8855473083357955145782) (lf 3020193804) (lf 3020193804)) (node (lf 13758931085) (lf 134703328296980) (lf 13758931085) (lf 13758931085)) (node (lf 2007221) (lf 7969687071156861091852) (lf 2007221) (lf 2007221))) (node (node (lf 29138736029715) (lf 8633886960198017777692) (lf 29138736029715) (lf 29138736029715)) (node (lf 3557179428) (lf 1053958868151468104) (lf 3557179428) (lf 3557179428)) (node (lf 48933972287513) (lf 1103478676735262756) (lf 48933972287513) (lf 48933972287513)) (node (lf 3293455) (lf 909823886718533652) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 9150449846254446313516) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325083) (lf 8486529211176512684116) (lf 12819325083) (lf 12819325083)) (node (lf 15772459235) (lf 1130534361105285182) (lf 15772459235) (lf 15772459235)) (node (lf 3219847) (lf 855774093314916384) (lf 3219847) (lf 3219847))) (node (node (lf 12148056227) (lf 8486457135990288580660) (lf 12148056227) (lf 12148056227)) (node (lf 97926681115941660810297348) (lf 1103464381204840456) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726061) (lf 101164196823048) (lf 15906726061) (lf 15906726061)) (node (lf 125353386082376) (lf 909834889216999492) (lf 125353386082376) (lf 125353386082376))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151745466379) (lf 8191246189211708604484) (lf 77978150488493595035746308)) (node (lf 10847144912193109417990) (lf 9150611980239078457396) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 98531217785703672605851654) (lf 1130514566271811592) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131957436268774) (lf 828759097586614280) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 918820095555379332) (lf 1053925882802536472) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1564847) (lf 8634058113476532584506) (lf 1564847) (lf 1564847)) (node (lf 5839167571) (lf 1103489670912180246) (lf 5839167571) (lf 5839167571)) (node (lf 16712130745) (lf 891813890684928012) (lf 16712130745) (lf 16712130745))) (node (node (lf 6715326495144419672198) (lf 7822338307344378200092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015777091751) (lf 15301640264) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 1103489671985922086) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178789) (lf 882787994900365334) (lf 3178789) (lf 3178789))) (node (node (lf 4228112407) (lf 8634058105779951190060) (lf 4228112407) (lf 4228112407)) (node (lf 7084410014100092207262) (lf 1080989262411497558) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 65428391780391) (lf 1103503968992739416) (lf 65428391780391) (lf 65428391780391)) (node (lf 819740903148535836) (lf 972885277557686304) (lf 819740903148535836) (lf 819740903148535836)))) (node (node (node (lf 4630585349) (lf 15301927012) (lf 4630585349) (lf 4630585349)) (node (lf 12416589989) (lf 1008906378532159542) (lf 12416589989) (lf 12416589989)) (node (lf 58829979623499) (lf 1103478675124649996) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974449) (lf 7453367386077380771848) (lf 1974449) (lf 1974449))) (node (node (lf 1433745) (lf 1116976278525362200) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 12885491776) (lf 12953460909) (lf 12953460909)) (node (lf 119311307530437) (lf 1130507970409906202) (lf 119311307530437) (lf 119311307530437)) (node (lf 17249018081) (lf 972859988789870612) (lf 17249018081) (lf 17249018081))) (node (node (lf 396334361072549908) (lf 8412724189696705167388) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 106115288719541) (lf 123158993305676) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332690001999) (lf 1103490772168654896) (lf 53332690001999) (lf 53332690001999)) (node (lf 3350935) (lf 999900282413105174) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293661) (lf 7822239241346715402292) (lf 53330676293661) (lf 53330676293661)) (node (lf 140750441922744) (lf 128657491050586) (lf 140750441922744) (lf 140750441922744)) (node (lf 135805726941383) (lf 8781280757807751200776) (lf 135805726941383) (lf 135805726941383)) (node (lf 918833285130780683) (lf 891813892429758502) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 188423) (lf 9150287705672744402968) (lf 188423) (lf 188423)) (node (lf 12550791331) (lf 1080963973643943990) (lf 12550791331) (lf 12550791331)) (node (lf 42336231399437) (lf 137999044263956) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 909804095509004300) (lf 2023635) (lf 2023635))) (node (node (lf 1450129) (lf 131951596797976) (lf 1450129) (lf 1450129)) (node (lf 3959840803) (lf 126456722931776) (lf 3959840803) (lf 3959840803)) (node (lf 66526426882133) (lf 134703328296992) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 747687700647411732) (lf 3227913) (lf 3227913))) (node (node (lf 102814874558611) (lf 8412526040109193527340) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526425) (lf 1117009263874195540) (lf 12953526425) (lf 12953526425)) (node (lf 6510280736) (lf 138003206307928) (lf 6510280736) (lf 6510280736)) (node (lf 3227993) (lf 882790193923620890) (lf 3227993) (lf 3227993))) (node (node (lf 1368227) (lf 1080962874132201524) (lf 1368227) (lf 1368227)) (node (lf 8338874188302428700867) (lf 136354743648356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076801099) (lf 6493929528659879837704) (lf 61030076801099) (lf 61030076801099)) (node (lf 954868683179196480) (lf 972878686393663536) (lf 954868683179196480) (lf 954868683179196480)))) (node (node (node (lf 106507) (lf 7084369463003828371480) (lf 106507) (lf 106507)) (node (lf 11611185293) (lf 9150666024534118629430) (lf 11611185293) (lf 11611185293)) (node (lf 5302214727) (lf 134704670638100) (lf 5302214727) (lf 5302214727)) (node (lf 8121147447) (lf 101164465258508) (lf 8121147447) (lf 8121147447))) (node (node (lf 46731190542357) (lf 819740899860201500) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296319140) (lf 123151745466440) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526963769369) (lf 1103486373316771876) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227925) (lf 108863999754260) (lf 3227925) (lf 3227925))) (node (node (lf 17594132414484) (lf 1116987273641525292) (lf 17594132414484) (lf 17594132414484)) (node (lf 35738356244535) (lf 125358553464916) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007363) (lf 1103503967650562116) (lf 15504007363) (lf 15504007363)) (node (lf 9060401163) (lf 101166210138144) (lf 9060401163) (lf 9060401163))) (node (node (lf 12148121765) (lf 1026919677798563892) (lf 12148121765) (lf 12148121765)) (node (lf 125908377247941) (lf 137997836353544) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676941) (lf 909801896485847048) (lf 15906676941) (lf 15906676941)) (node (lf 1026932874287022156) (lf 909835988728627270) (lf 1026932874287022156) (lf 1026932874287022156))))) (node (node (node (node (lf 1597573) (lf 1106006) (lf 1597573) (lf 1597573)) (node (lf 12282355879) (lf 126455917625396) (lf 12282355879) (lf 12282355879)) (node (lf 15436669062) (lf 1130525561388253192) (lf 15436669062) (lf 15436669062)) (node (lf 131407344877742) (lf 7969786148149640167432) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 253969) (lf 7822338305145354944536) (lf 253969) (lf 253969)) (node (lf 16040583343) (lf 9150611983537613340730) (lf 16040583343) (lf 16040583343)) (node (lf 14295916739) (lf 1103500666028621846) (lf 14295916739) (lf 14295916739)) (node (lf 16711884985) (lf 7305793435686459179020) (lf 16711884985) (lf 16711884985))) (node (node (lf 819742003734659206) (lf 8412670146501176623132) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015642841255) (lf 16107044936) (lf 105015642841255) (lf 105015642841255)) (node (lf 50033282596890) (lf 1130514568285077542) (lf 50033282596890) (lf 50033282596890)) (node (lf 3227943) (lf 7969732112650693017622) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 123156845821996) (lf 12819095707) (lf 12819095707)) (node (lf 864796144030826654) (lf 15435874390) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 495452590436827174) (lf 1130534363252768862) (lf 495452590436827174) (lf 495452590436827174)) (node (lf 1008892087498440732) (lf 999907975236206624) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 2483200005) (lf 15704580202) (lf 2483200005) (lf 2483200005)) (node (lf 1515685) (lf 918834385313693750) (lf 1515685) (lf 1515685)) (node (lf 99740291179273090748661770) (lf 1130507969470382092) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 8781559980984648679432) (lf 974899) (lf 974899))) (node (node (lf 95668115996806) (lf 8855446045267516456984) (lf 95668115996806) (lf 95668115996806)) (node (lf 132504104607917) (lf 8412670166292385923136) (lf 132504104607917) (lf 132504104607917)) (node (lf 134154915848388) (lf 1130514567479771162) (lf 134154915848388) (lf 134154915848388)) (node (lf 17248821441) (lf 882790193923571732) (lf 17248821441) (lf 17248821441))) (node (node (lf 101165338640520) (lf 8486529180390187106332) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953526455) (lf 125358016593996) (lf 12953526455) (lf 12953526455)) (node (lf 12913148743045081579550) (lf 1103500667773452336) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3211591) (lf 8191210135125922136086) (lf 3211591) (lf 3211591))) (node (node (lf 87045020344130017658339344) (lf 8264979113515059462196) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 4765294659) (lf 125359358771296) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 738665108095533064) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 1008905281637974068) (lf 1071957877524906022) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 1237127) (lf 774702703623634968) (lf 1237127) (lf 1237127)) (node (lf 128654538801314) (lf 119858981978166) (lf 128654538801314) (lf 128654538801314)) (node (lf 5167939596) (lf 134701314785300) (lf 5167939596) (lf 5167939596)) (node (lf 2056371) (lf 828744804203675660) (lf 2056371) (lf 2056371))) (node (node (lf 3422724115) (lf 8633850931400998748188) (lf 3422724115) (lf 3422724115)) (node (lf 12148170899) (lf 136352327729216) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348761) (lf 134704670638112) (lf 53332287348761) (lf 53332287348761)) (node (lf 3195149) (lf 101166210138132) (lf 3195149) (lf 3195149))) (node (node (lf 120409073901723) (lf 819749695013699628) (lf 120409073901723) (lf 120409073901723)) (node (lf 9150449853405433594008) (lf 8634058127770183745620) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 140752589668568) (lf 138004682702958) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162467) (lf 8781442897289941483546) (lf 3162467) (lf 3162467))) (node (node (lf 29140078338083) (lf 918833285802065972) (lf 29140078338083) (lf 29140078338083)) (node (lf 55530505150531) (lf 136354877866086) (lf 55530505150531) (lf 55530505150531)) (node (lf 7181451338) (lf 7969669054559328321544) (lf 7181451338) (lf 7181451338)) (node (lf 1053947874981527616) (lf 8191237171017337569328) (lf 1053947874981527616) (lf 1053947874981527616)))) (node (node (node (lf 42334217805837) (lf 9150422813661565763608) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693858444) (lf 8633941019886220738618) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731143) (lf 1130488178931875862) (lf 7449731143) (lf 7449731143)) (node (lf 13798705064517816729654) (lf 909804095509102604) (lf 13798705064517816729654) (lf 13798705064517816729654))) (node (node (lf 83417800140907063963435012) (lf 100066027552796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1499191) (lf 136347495612488) (lf 1499191) (lf 1499191)) (node (lf 136904298930389) (lf 1103492970386636836) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277079) (lf 130854232637460) (lf 3277079) (lf 3277079))) (node (node (lf 1286298) (lf 112161729380396) (lf 1286298) (lf 1286298)) (node (lf 34638576148527) (lf 126458065109076) (lf 34638576148527) (lf 34638576148527)) (node (lf 1876069) (lf 1103492972668338246) (lf 1876069) (lf 1876069)) (node (lf 810731504870522904) (lf 101166881308704) (lf 810731504870522904) (lf 810731504870522904))) (node (node (lf 15369412773) (lf 1116991671688151092) (lf 15369412773) (lf 15369412773)) (node (lf 1026937276964839618) (lf 1130494775062216712) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1957999) (lf 6493992579054663139336) (lf 1957999) (lf 1957999)) (node (lf 116554004594699) (lf 972888582535184458) (lf 116554004594699) (lf 116554004594699)))))) (node (node (node (node (node (lf 548869) (lf 1053958870097805396) (lf 7969876249829001691198) (lf 548869)) (node (lf 8412526040113556504708) (lf 119858847760436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630279) (lf 1103486371437723656) (lf 1630279) (lf 1630279)) (node (lf 62129856897071) (lf 828753600028393480) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 95118293082253) (lf 105563317338136) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228243495) (lf 8412670162993851039802) (lf 4228243495) (lf 4228243495)) (node (lf 16175079569) (lf 1103473178237517846) (lf 16175079569) (lf 16175079569)) (node (lf 2039929) (lf 7231871351402665394188) (lf 2039929) (lf 2039929))) (node (node (lf 47832447000599) (lf 102265050841116) (lf 47832447000599) (lf 47832447000599)) (node (lf 65425170161687) (lf 1026943867054456904) (lf 65425170161687) (lf 65425170161687)) (node (lf 123159866671256) (lf 1130534359360454692) (lf 123159866671256) (lf 123159866671256)) (node (lf 3277083) (lf 999906875724562452) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 9150539918246993887276) (lf 2214846491) (lf 2214846491)) (node (lf 106115691405495) (lf 1117012562409111638) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789637) (lf 1103512763877933126) (lf 15369789637) (lf 15369789637)) (node (lf 981868287690473483) (lf 107764488110112) (lf 981868287690473483) (lf 981868287690473483)))) (node (node (node (lf 1597587) (lf 14630469643) (lf 1597587) (lf 1597587)) (node (lf 1368229) (lf 9150422830154240180278) (lf 1368229) (lf 1368229)) (node (lf 48933166948361) (lf 1103464381473275916) (lf 48933166948361) (lf 48933166948361)) (node (lf 925744) (lf 972878683709308936) (lf 925744) (lf 925744))) (node (node (lf 385031) (lf 8412670144302153367576) (lf 385031) (lf 385031)) (node (lf 62126769446929) (lf 9150666026733141884986) (lf 62126769446929) (lf 62126769446929)) (node (lf 1744981) (lf 137999044313114) (lf 1744981) (lf 1744981)) (node (lf 2105595) (lf 82465519747092) (lf 2105595) (lf 2105595))) (node (node (lf 18143619768329) (lf 116558702215196) (lf 18143619768329) (lf 18143619768329)) (node (lf 135802505322647) (lf 116561923440716) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126021967331868826) (lf 1130534359494672422) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211569) (lf 7305703369191469744150) (lf 3211569) (lf 3211569))) (node (node (lf 999903581552459926) (lf 126455380754476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362584112) (lf 8412724223781565628506) (lf 4362584112) (lf 4362584112)) (node (lf 16040911047) (lf 6124949611188743929864) (lf 16040911047) (lf 16040911047)) (node (lf 918828887084204043) (lf 1071957877390688292) (lf 918828887084204043) (lf 918828887084204043)))) (node (node (node (lf 13221568645) (lf 6715317487938654404632) (lf 13221568645) (lf 13221568645)) (node (lf 1515657) (lf 8486457137089800208438) (lf 1515657) (lf 1515657)) (node (lf 129207314768067) (lf 1103500665357533196) (lf 129207314768067) (lf 129207314768067)) (node (lf 2023669) (lf 738667307118788620) (lf 2023669) (lf 2023669))) (node (node (lf 2214731785) (lf 9150611964845915668504) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 1116998268757917760) (lf 1466419) (lf 1466419)) (node (lf 65426780905495) (lf 134701314785312) (lf 65426780905495) (lf 65426780905495)) (node (lf 3227907) (lf 96760244731924) (lf 3227907) (lf 3227907))) (node (node (lf 1269787) (lf 8855473069064303984668) (lf 1269787) (lf 1269787)) (node (lf 136901614297241) (lf 136353133035596) (lf 136901614297241) (lf 136901614297241)) (node (lf 15034212510) (lf 138001461477438) (lf 15034212510) (lf 15034212510)) (node (lf 3162443) (lf 7969885235038023893014) (lf 3162443) (lf 3162443))) (node (node (lf 2617548835) (lf 8633941016587685855284) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 8634112179761805312100) (lf 14161584323) (lf 14161584323)) (node (lf 1974503) (lf 891787497707831304) (lf 1974503) (lf 1974503)) (node (lf 12080021511) (lf 7969885243834116915238) (lf 12080021511) (lf 12080021511)))) (node (node (node (lf 9739988966106397196292) (lf 94568200896536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 8855464076158700388406) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 16845832212) (lf 112713566560397) (lf 112713566560397)) (node (lf 2040053) (lf 7010456379322219577356) (lf 2040053) (lf 2040053))) (node (node (lf 14161207443) (lf 7527082315773431414812) (lf 14161207443) (lf 14161207443)) (node (lf 12550824083) (lf 116554004594760) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 138004682096672) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211535) (lf 101166881308692) (lf 3211535) (lf 3211535))) (node (node (lf 981886983818403986) (lf 9150404810258172526636) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3959832602) (lf 8634085149367948017748) (lf 3959832602) (lf 3959832602)) (node (lf 7181492323) (lf 1103500668712976446) (lf 7181492323) (lf 7181492323)) (node (lf 3162487) (lf 7969885237237047148570) (lf 3162487) (lf 3162487))) (node (node (lf 10773348923200854310916) (lf 954862082821095476) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55531042086981) (lf 1130480481410842632) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175177963) (lf 738665108095631368) (lf 16175177963) (lf 16175177963)) (node (lf 9060401224) (lf 891817192172601406) (lf 9060401224) (lf 9060401224))))) (node (node (node (node (lf 286739) (lf 119855827861590) (lf 8781623061066245931070) (lf 286739)) (node (lf 10846928735012479320070) (lf 123157382692916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630151028807) (lf 1103490769484300296) (lf 56630151028807) (lf 56630151028807)) (node (lf 13503516619794991923246) (lf 7969741112153366380552) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552835717) (lf 1008889885857742872) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243183) (lf 1008908577555529786) (lf 12819243183) (lf 12819243183)) (node (lf 131956429389968) (lf 134702523662358) (lf 131956429389968) (lf 131956429389968)) (node (lf 991320) (lf 8191147079233580695564) (lf 991320) (lf 991320))) (node (node (lf 84023517546408279781031942) (lf 1080949679992668188) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 531454995955236886) (lf 1053967664244621384) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1117015867454554264) (lf 138001058676774) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3211553) (lf 1071965570347876372) (lf 3211553) (lf 3211553))) (node (node (lf 2080595991) (lf 1080958476085805100) (lf 2080595991) (lf 2080595991)) (node (lf 106115691372703) (lf 1117015860944044118) (lf 106115691372703) (lf 106115691372703)) (node (lf 9003074083391570215076) (lf 1130525565817438282) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1116976279532273688) (lf 130854232637472) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 872488965) (lf 1117015861950873696) (lf 872488965) (lf 872488965)) (node (lf 12416508041) (lf 105565330604086) (lf 12416508041) (lf 12416508041)) (node (lf 1663051) (lf 1103472078054785036) (lf 1663051) (lf 1663051)) (node (lf 16175177905) (lf 7305766411889671651336) (lf 16175177905) (lf 16175177905))) (node (node (lf 81605370723245044590002182) (lf 1008889885857857560) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 105558888218688) (lf 11879702701) (lf 11879702701)) (node (lf 48384216547348) (lf 1103478676064174106) (lf 48384216547348) (lf 48384216547348)) (node (lf 2007277) (lf 101165136265236) (lf 2007277) (lf 2007277))) (node (node (lf 48930482233365) (lf 8412697168098940895260) (lf 48930482233365) (lf 48930482233365)) (node (lf 9076626847213796245654) (lf 9150566957436944203852) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 1130507971886301232) (lf 1826911) (lf 1826911)) (node (lf 3244351) (lf 882806692101259286) (lf 3244351) (lf 3244351))) (node (node (lf 35736342732825) (lf 131952938975276) (lf 35736342732825) (lf 35736342732825)) (node (lf 141300197744817) (lf 125358956118106) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143526599) (lf 7305541231908302716936) (lf 131407143526599) (lf 131407143526599)) (node (lf 11543085067) (lf 8781442903887011250214) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 882795696314450053) (lf 8412417942723020161048) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 12550774947) (lf 116560447045686) (lf 12550774947) (lf 12550774947)) (node (lf 1053962173263995074) (lf 1130534357749841932) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 2007219) (lf 855760899175251980) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 126454038577176) (lf 11879456909) (lf 11879456909)) (node (lf 3557187603) (lf 123158187999296) (lf 3557187603) (lf 3557187603)) (node (lf 1777753) (lf 16443179040) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 108856349032468) (lf 3318163) (lf 3318163))) (node (node (lf 85232590957989897410068490) (lf 131951865233436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 1035944469373567060) (lf 12416622745) (lf 12416622745)) (node (lf 6510329944) (lf 134703731900490) (lf 6510329944) (lf 6510329944)) (node (lf 3293515) (lf 738675003700281370) (lf 3293515) (lf 3293515))) (node (node (lf 1351843) (lf 1008905279020531764) (lf 1351843) (lf 1351843)) (node (lf 15235342531) (lf 9150639028225121796196) (lf 15235342531) (lf 15235342531)) (node (lf 2040049) (lf 675614713043927048) (lf 2040049) (lf 2040049)) (node (lf 12214255627) (lf 882806693846089776) (lf 12214255627) (lf 12214255627)))) (node (node (node (lf 10268778629) (lf 8486313005409049673752) (lf 10268778629) (lf 10268778629)) (node (lf 26391299260428) (lf 126456051843126) (lf 26391299260428) (lf 26391299260428)) (node (lf 15906480269) (lf 134703462531092) (lf 15906480269) (lf 15906480269)) (node (lf 2023543) (lf 738667307118886924) (lf 2023543) (lf 2023543))) (node (node (lf 29139004465171) (lf 9150395794262824747036) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557179412) (lf 1080980466318344264) (lf 3557179412) (lf 3557179412)) (node (lf 66526426865689) (lf 1130500274499485732) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326223) (lf 972874282441244692) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 954857684640268332) (lf 18143888236557) (lf 18143888236557)) (node (lf 12550824091) (lf 8634103163766457532500) (lf 12550824091) (lf 12550824091)) (node (lf 15369789635) (lf 1103490773510832196) (lf 15369789635) (lf 15369789635)) (node (lf 83571943604235) (lf 882795691481792544) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 15369281699) (lf 8634031088580233429044) (lf 15369281699) (lf 15369281699)) (node (lf 117111747289283) (lf 1130485978969063432) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177957) (lf 855758700152094728) (lf 16175177957) (lf 16175177957)) (node (lf 128651921014856) (lf 972885284000301124) (lf 128651921014856) (lf 128651921014856))))) (node (node (node (node (lf 1106053) (lf 126452897726550) (lf 8191327254005001420868) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 125356405981236) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217821735768159698950) (lf 1103500665089097736) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080995317913796782) (lf 7010555456314998652936) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 918828891648401540) (lf 1080947480969412632) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1958063) (lf 119859250413626) (lf 1958063) (lf 1958063)) (node (lf 6107603027) (lf 1103490770423824406) (lf 6107603027) (lf 6107603027)) (node (lf 17249018073) (lf 972878683977744396) (lf 17249018073) (lf 17249018073))) (node (node (lf 711652314142883974) (lf 8633995046589074866204) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015777091735) (lf 15435874376) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 1103490771497566246) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195173) (lf 891795194289324054) (lf 3195173) (lf 3195173))) (node (node (lf 6375596055) (lf 119858310889516) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299327662) (lf 1117018059967332438) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 61029808136231) (lf 1103512765085892696) (lf 61029808136231) (lf 61029808136231)) (node (lf 918820090991050763) (lf 999906875724562464) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1409392645) (lf 15301640203) (lf 1409392645) (lf 1409392645)) (node (lf 11879620745) (lf 1026920777310076982) (lf 11879620745) (lf 11879620745)) (node (lf 58829979639883) (lf 1130500272888872972) (lf 58829979639883) (lf 58829979639883)) (node (lf 17248952497) (lf 8191237149027105013768) (lf 17248952497) (lf 17248952497))) (node (node (lf 1302663) (lf 10201251864) (lf 1302663) (lf 1302663)) (node (lf 11879686289) (lf 9150503900445091135552) (lf 11879686289) (lf 11879686289)) (node (lf 1098997070630109380) (lf 1130511268944838682) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17249018049) (lf 999881586956746772) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715094462601) (lf 8634085118581622439964) (lf 101715094462601) (lf 101715094462601)) (node (lf 12416639157) (lf 8634103159368411021388) (lf 12416639157) (lf 12416639157)) (node (lf 53332690001951) (lf 1130512369932877872) (lf 53332690001951) (lf 53332690001951)) (node (lf 3195205) (lf 1071957876451164182) (lf 3195205) (lf 3195205))) (node (node (lf 35736342700049) (lf 8264961099116549947444) (lf 35736342700049) (lf 35736342700049)) (node (lf 140750441922736) (lf 131956025983066) (lf 140750441922736) (lf 140750441922736)) (node (lf 135805726941351) (lf 675614712372822024) (lf 135805726941351) (lf 135805726941351)) (node (lf 954862086109429812) (lf 909828290939273254) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 319495) (lf 85772107743256) (lf 319495) (lf 319495)) (node (lf 15772016803) (lf 1116992771199778870) (lf 15772016803) (lf 15772016803)) (node (lf 5167988804) (lf 16441933844) (lf 5167988804) (lf 5167988804)) (node (lf 2023603) (lf 972854491231715340) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 136349643374616) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 9150639008433912496192) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603545) (lf 134703462531104) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260681) (lf 792723697592205332) (lf 3260681) (lf 3260681))) (node (node (lf 120407060603027) (lf 8633886968994110799916) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711688377) (lf 14227783764) (lf 16711688377) (lf 16711688377)) (node (lf 15101321433) (lf 134705074077790) (lf 15101321433) (lf 15101321433)) (node (lf 3211615) (lf 891797393312579610) (lf 3211615) (lf 3211615))) (node (node (lf 1466531) (lf 1116991671688036404) (lf 1466531) (lf 1466531)) (node (lf 1613893) (lf 8855491124144743727206) (lf 1613893) (lf 1613893)) (node (lf 60480320979018) (lf 828744803935240200) (lf 60480320979018) (lf 60480320979018)) (node (lf 105562176667712) (lf 1071957878195994672) (lf 105562176667712) (lf 105562176667712)))) (node (node (node (lf 221195) (lf 7822239225953552613400) (lf 221195) (lf 221195)) (node (lf 15906218125) (lf 131953610063926) (lf 15906218125) (lf 15906218125)) (node (lf 6375989323) (lf 134705073340436) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 855760899175350284) (lf 7986798679) (lf 7986798679))) (node (node (lf 46732801155093) (lf 8043600157037493141532) (lf 46732801155093) (lf 46732801155093)) (node (lf 134152768102578) (lf 125351037157448) (lf 134152768102578) (lf 134152768102578)) (node (lf 66526426767385) (lf 1130507971080994852) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162391) (lf 111063023042580) (lf 3162391) (lf 3162391))) (node (node (lf 17594132414476) (lf 11543314476) (lf 17594132414476) (lf 17594132414476)) (node (lf 35738356244527) (lf 8634112170965712289876) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504007331) (lf 1130525565414785092) (lf 15504007331) (lf 15504007331)) (node (lf 123154362793995) (lf 882796790993436704) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 11611185285) (lf 1035926877187522612) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289221) (lf 1103472077786349576) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676909) (lf 972852292208558088) (lf 15906676909) (lf 15906676909)) (node (lf 1053954470104891403) (lf 972886383511928902) (lf 1053954470104891403) (lf 1053954470104891403))))) (node (node (node (node (lf 1204359) (lf 704523) (lf 1204359) (lf 1204359)) (node (lf 15503646887) (lf 9150639001836842729524) (lf 15503646887) (lf 15503646887)) (node (lf 126457193447558) (lf 1103512759717183496) (lf 126457193447558) (lf 126457193447558)) (node (lf 1974385) (lf 855785093397463048) (lf 1974385) (lf 1974385))) (node (node (lf 385041) (lf 8412634115505134338072) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 125356808634426) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1130522263792844822) (lf 14295916691) (lf 14295916691)) (node (lf 9445854497302812229816) (lf 7453376395475658784780) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1253401) (lf 8486457122796149047324) (lf 1253401) (lf 1253401)) (node (lf 105015642841239) (lf 16643981384) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245066907) (lf 1103500667102363686) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 828753600967917590) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 8634103141776224976940) (lf 14966579355) (lf 14966579355)) (node (lf 860289795624386718) (lf 1117021358502264918) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 531485236082032678) (lf 630578715964833800) (lf 531485236082032678) (lf 531485236082032678)) (node (lf 1026906486007955484) (lf 1071965570347876384) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 4630683653) (lf 16107044875) (lf 4630683653) (lf 4630683653)) (node (lf 1351817) (lf 8855355989767643299894) (lf 1351817) (lf 1351817)) (node (lf 99740291233317385788735498) (lf 1103489670241091596) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 8191327221019652587528) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 9150593950447406153752) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 8634031095177303195712) (lf 12953460881) (lf 12953460881)) (node (lf 52232775721031) (lf 1130525562596212762) (lf 52232775721031) (lf 52232775721031)) (node (lf 1157561459784024256) (lf 891797393312530452) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 118757524684936) (lf 8634103132980131954716) (lf 118757524684936) (lf 118757524684936)) (node (lf 106115288719513) (lf 8855473095452583051340) (lf 106115288719513) (lf 106115288719513)) (node (lf 123710025195679) (lf 1103503966308384816) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227975) (lf 7305793441184017317910) (lf 3227975) (lf 3227975))) (node (node (lf 87046200935750735069642768) (lf 8412553066105004310580) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5033730115) (lf 126458870415456) (lf 5033730115) (lf 5033730115)) (node (lf 16175128805) (lf 747672307484491784) (lf 16175128805) (lf 16175128805)) (node (lf 1026919680147488820) (lf 7305793449980110340134) (lf 1026919680147488820) (lf 1026919680147488820)))) (node (node (node (lf 1368199) (lf 7822194189957278826520) (lf 1368199) (lf 1368199)) (node (lf 128655344124076) (lf 8634085132875273601078) (lf 128655344124076) (lf 128655344124076)) (node (lf 13758980293) (lf 137999849668628) (lf 13758980293) (lf 13758980293)) (node (lf 1859795) (lf 7231799293808627335180) (lf 1859795) (lf 1859795))) (node (node (lf 5570207763) (lf 9150359765465805717532) (lf 5570207763) (lf 5570207763)) (node (lf 12550856883) (lf 1053954470104891464) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882121) (lf 138003205521440) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244301) (lf 882796790993436692) (lf 3244301) (lf 3244301))) (node (node (lf 120409073868947) (lf 819749695953223724) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 8855419056655101018196) (lf 1531963) (lf 1531963)) (node (lf 1859683) (lf 1103489673596534846) (lf 1859683) (lf 1859683)) (node (lf 3162479) (lf 882806692369694746) (lf 3162479) (lf 3162479))) (node (node (lf 55528894275619) (lf 8412634130898297126964) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042021443) (lf 131957099724906) (lf 55531042021443) (lf 55531042021443)) (node (lf 16040943843) (lf 8191029983444245594120) (lf 16040943843) (lf 16040943843)) (node (lf 12885426183) (lf 7969885249331675054128) (lf 12885426183) (lf 12885426183)))) (node (node (node (lf 80999653353768227677749252) (lf 102264782405656) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 105565599039546) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 134700240994326) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 972854491231813644) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980732527781374738436) (lf 8264979100320919928860) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638307680295) (lf 704584) (lf 34638307680295) (lf 34638307680295)) (node (lf 123709622493337) (lf 1130514568150859812) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293463) (lf 972881979022753812) (lf 3293463) (lf 3293463))) (node (node (lf 10537353356) (lf 954857684774584364) (lf 10537353356) (lf 10537353356)) (node (lf 96111964126363120197550110) (lf 9150639019429028773972) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6778798148) (lf 1130514570432561222) (lf 6778798148) (lf 6778798148)) (node (lf 83571943997464) (lf 882802288551657504) (lf 83571943997464) (lf 83571943997464))) (node (node (lf 15369281669) (lf 12080300084) (lf 15369281669) (lf 15369281669)) (node (lf 954875284410613892) (lf 1103478674856214536) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129856929895) (lf 828752500516749320) (lf 62129856929895) (lf 62129856929895)) (node (lf 981901273039798283) (lf 999917876880851032) (lf 981901273039798283) (lf 981901273039798283)))))))
set_option maxRecDepth 524288 in
private def p31389 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a94859512b80ba0684895512d853e34aa895c317022944a616582eca1970a5435286a104be098c13281c52195310e35186a1089a310c2299127805e0202892c7690e39448e0918108a2431c4488fc7690da9447635186a1182a412c608510d80ae443288dc1270379446635186a108f211f4885cd1d20963462875c055015e435c087507f81ae038483f50b387360cf41cf507fa16632b2695d0cd1a56442c83f82bb0d4a1a8488c8d1d052a097c131839b04ca071466d8185034a06740658d8f197a11fc03b90caa0ff442c83f86a50d461a84875911b193543ae885907f1a56433415d86a50d461a84875911b852a444a88cc295222f1a8435191158d4a444e228802904c543ae35286a11a3a0a5412f826304ca00940e290eb19b642cc19e80cb031232f41cf8077034a432c23f8d8e98871a8c350904b089a118c62151118d422b62887c6a506aa0d0c1cb510ba13a0994888910f22160aec23c80791a561a94350829504c600940e290b32226432c06580c9048e2fd2889c189031e329a888d10b057611e403c907f1a561a94350829504be098c1328025038a320485980cb18fa061c865510fa19a41fc875510d8062019a885c2bb219a34ac83f8c8908f201e414286a50d420a5412f8263004a07ac8598ceb195a063c8758cc92192091c5fe507fa19a41fa6bfcd1d0b2e35fa884c76d0db9422684482aaa20f1a8c3508cad197a165c8258cbaa1830124049507fa182068435386a5048e0a5483f50d5a1aa1c72882c3e30b09440e0c3816f015e020487cc6e50ed61b6a860c6a50d420a5412f90f9218144060628267055543fe0218092a1a3010c0c046cf819603245fa46c38e321c8436186cf0da21d0c86850fd8342017405e50fb8dd202ba87cc1a10d4a1a8414a825f073e09d418b82488d9302bc37286e90d861b24368873f21a3434403550f7815e105437490f58ed21cfa879c21121e3071413150ef8d461a8484d50ed818e3332875c6a70d4a1974328832f07720e5a84fc3c1098a105a695c2bb21d243346858289213e06140d0819d196201dc695509f8d4e1a9414a909ea1c70a5401282629a5734ac11e824721c543a635186a108f211f4873cd3b209634da872c6a30a91438e6668cef1802432464650e1a096361286fc0670006042286ec07f0552436e36e876d0e4d434e86980aea1b31da437d50d78df643563b486e8a1a71bac82281088e5b1b3c39650d1800e1052867c76b0ded433614c9090a193015401980c7024e431e0339087815e421c36847078ec61c1a848c6a50d42424215dc6a50d420aec14c909183aa098a15dd0910575423e17e83a1218d0aee15d8d45213a09cc84742bba192341c69381c7213a099435286a1052a098c01290b3198201dc15d90cb0196339a15dc6a5052a1a8413180210576420c05e81a51b39432e14080570d4a02bc84586e907421b241cb871d05fa083a864d08f04ea4272853d0a70e31431e1549049041d43163b58718a1871a9c352909f873e427c1cd50a18eda1c0a847cc4f213a430467380c3211e0a3c03a82650d4a1a8c350827104c6341c0128029007242cc660816f00fe1b6c361870121420e6c0d281a108a236746528d9301c214540a650a1a13a4284860c6a90d4a1a8413e829521790aee84e86a90d4a1a8405980b507360aec06890bf84fa42f60e782628e771dac39d50bb8eda1b9a85cc70d037d42de35286a302c942d61cf828f077142ce0ce907aa163032c8478057037a1c3438886c30d921b9438c86d5015e084403680670b22103c01a8d89207635ea857c20f215b1bf43b1871ea157042403390a98dee429e3b586d0a14b1c3c851c76d0de542861d68d5ca13f0cf41dc509d8d4a1a84849509b88c6113284cc6cf0e41425e39080af0d9e1bb284ac6a50d464232849c29504bd4246673908f830a1a94351818703123304652908d81c605a2845c2a9211302bc39290878ed61b92842c2390771420e35186a108f611dc6c4904b1b25420605a839ea0ff0ee41cd507d899e1a2283dc6a50d4605a283cc9a720ef19c4345439989be26421cbc39901760e5a83ac6a120e70a7430e5071857e0ee2837c6710d1141a633690688d1b136c346506d892a12ba835c67708221322834c2d705ed154626e8550a0cf1a0433386b706821a7a2a8c1bb0aa141960e8802a86a7199c16c835305ed418e0da83a8a0c30d3c33582d905ed417e352837105ca0972161d05d0cc90ace16182b30179417601280270af5416e044817e899719ec26e81070995416614a825aa0af0a4c12e505589a6414e24a84aca0a30dc40e7904f852a0972826c3cb0891412e1e58450a0931c643b58724a08f02cc2a150458ec61bf22d1c5a30b5619920e9c2d905e907460e881d30cc9410e0308418a0831a843528aa48ab31564358503f982a145460e503d8d7a1ac281bc3c5206d40ee03083c3083540e602d80d300e540de22f8448a06b19d427a868ca06719343584519886a1462818c29704bd40be0ea825aa05b17e4358502b886a1472814c0eb02c5409e33a868ca04b127424f802aa0471a3431e82eca043180430180aea03f0a943134acd85a20dd41b14ac58a62126428c4ab1958a136c26f8ab0958b2abc2788ac4946b28d451884f114a128d626d84df14692ace5638acd09b22aca80ec2a504d1) (ReplayFast.packedGroup 6 0x1bdc3b586d1024e031c0c280bb00a642ac0338281006645e485e46dd824e031c0528185017642ac140917919610826052817f02d6049c0638103030a014c656807701c245a437e86fb0ec61da437587050296053410490ef1a39082603b81850cba194428a8d23034a0ccc689914906ee10dc05740a581761a8c32e86510d421a9484a819d033e029410486dd22c60ccc8b98d131a463324885864904c60994012802902ce11440b58d1d00f244f41d191931a1646448bc876318661b8403f513d824e45848b88c5e8f9f014c86346dd814a067c36e91631a451b7610480a5033a061405d80530d461a84352916322e6344c66481270f9e442c324826304ca0094014816708a205ac68e8079227a1db436e807f186645e468583a30506422a89ec6e70e1e02bc1bd81bca21700c462f47cf8d461a8488547cd87460ab2104c0a5212a458c64440a5833e067484a81850176014c05287cf1902324c65180c7050e460c1049187015e1ba43b4871d2285082684a819d0f9e324c1438c81018e029432e865104120ccc02986a7076e32341d187cd231d1f3e03187cf227a031c3678ccca27b029484a8185227a0a1c855915f024e31628a1c0bb228d42ae02990df0eb61c84107800f000a42aa3e7c0a5033e061405d80530d421a9489e8287232a1f3c671812721be1d6c3909142a1bf014c36c86ff21bd465605d80c7018230b68bc8c2c8f9f44f414380a5030a02ec02986a10f9e1d8c375871f041e08540058591015e187453bc47f21051f3e89e8287014a42540ce865d0ca20824199814705aa061405d80530d4246548c887cf0c920ae430c8a7719ce17fc81090d5a1aa08528cac0a5212a067432e865104120ccc8c9513d814a42540ce865d0ca20824199819f00a61a8c89e8cd31ad6031c09380670dae1d8c8c88a5ca3271a8c52e51918e261bf40c280530d461a940938109021a035c298816702d606fa629c27119890296052819d212a014c3538c811926031c1438c53076e46041d187e1231f4254640819d19260e8c0cf8ca3230606148c6d08b231709943245189a2aa3292629d095033e328c8c1819d19260a1c64080c7030a014c05d9187015e1b943b586d118a600c40968066a30f01d48c2d1791851460e35186a108ee11ec64d904b193102960ce80bb00a61a8c35086a5060644f466980c7024e019c36886d30ed61db437286f70dba460c05282811a5e19248bc826304ca30f4012807f02d6059a8c1c19d19a6049c063819f1ad6061402986a30d4231ac06c810b098a358c8258d6500f211dc05751819a5e0c0c646517f8d4a45f6147874ea177005405790bb0d8942f635086a5217a33ba138c1cf04e145ee02e81a3022d1ce63b487388e8b1cd43a251798d421a94139825ea2ef0a448aa50f9a1f202ba8bac6e7015d45ce0638cc8a2e3036c06c8cad212a3222138c6a10d4a09c4130515f8246457a66fd1210379327e66f8c9ea2db014c060916ca2df031c0608ccd198a09e4616516d80fe01a48b5d11f0dbd45a60708108a2cf1264298851aa2cb1a940ce828f0735458e35086a522b9458602980c7031206f408490d90e21457e0968c80a183133c2ae4279819e09e4860515d83aa0a4c131515b8eb61b328acc7630dd5337e66f8c8102662fba66fc12b02522fd264fcc9f19be049c60c51558c5618628a9c5fd0b79453e35283ad072d44b637680aea12332d484a8c92a0eb0b2c17742d58d461a8435282d520ea44b484a914f1a5e324c669818922aa02ec0cf8d6b04c6424401481cf1a26114467b82811aca01e423b9152a2ab453c66986a30d4a05a40b2802522aa060a8abc4511ac9455684a8c9303121a8c35086a50c92098c13a809104fe0a5c67b844d1ada359403c847922a743248a8cd47048e30228a7d0950d4e45448a783b714f9453e32e8651229d454632e86512292453e199821d212145261d09149208129f635086a514f945361658366a25b41d416a86a7076e44b253ed14914f944b68968ca6a297015c8a3c6a10d4a450e878820ea25b0b546589075196a1a841d18ad8a0eb0b5483a912d196141d689d865d0ca2425489f819d216641d419742d585aa450c89d865d0ca21a8435289ab056a0e5c1cd81a1048608b41975143a08219743289147196a452c15a91490486450a8a5c6a113554526350914906ea2b628a4c6a114e5451e12190950d42451c15a89aaa28f1a8456c865d0ca20cb482086a11a8e0dd453942d585aa4102111c223065545160d0832e8c931a843528648a27f1a9489d874f833a0e7a324c26104be009405d907a85ab19241b9836705aa0b443a79095227d1d3e13286a30d421a94130825f003600a40e781d5016a09fc146829708a232a46568cb1198232f41338057041e01e423c8c2b0e42025c3ad84530e9e10f41df846d196d450e116832aa283090c1db513f8cba19443508a73065a08c419946498c921974350836505a20b2c5398a21066e0bda84ac19b212944f60188c6aa2770a741478d2a8de71bcc3b686d2a2730b2c1b25137892e191281fd03f17e141d669586a707721a941cb821f20e9442e23d8477221543fe06690fea26b44d489b8c2502da30aa89bc17302de315289acc59194e05c461651338d4a44ca896d131225944ce1cf833f073544c614e86a1225f18742e38618a167)) (q (ReplayFast.packedGroup 6 0xa1c64080c70cba194419981850176014c35186a1020608442c883a50c3a323465285971932412c64d8479015e1b943b586db04110e9687880a518fa01dc64080c71926061402986a7053e0edc53e83a5194a182420c410380a601940d181a51926029463e8c891902031c0818077050e19743288333030a02ec35386a10e421c643ad876b0dda1c943029181076e0ab453e861f20421864652460580ca1c843ad86e3041302940d18c7d00ee320406380bb0d421a9412f917904ca1b74614410380ee0a1c0c280bb0d461a8435291430e421c643ad876b0dda1c94057826304be00a413284510552326c646847923110196302810300ca0c0c14381850176452c38e87690e5e0e0a032c0650412334a36ac6a10176455220cc28900a6032405786e50dd21dac3b487250e3a0ab410885ff22210e9614080bb0d42187430c85910c3e084482482ac80cb02ec10483a519c6040c30280a50d42329c032841905020a246668ce7213a0af430c44198176014c35086a519a20eb466680c90832339c30e86190b22187c15687290ed21c7487944198bfa34aa081c209014a1b541d28103194d0e960d28cd2820702ec08182090daa338c1d086050cba194435086a500ca0ccc38483a505020a2420c9180874b43c40298a9704221c843ad874318f2359423b83a498f31a8c350904b08a2358c1dd84c508f6105a54bc0bb016e1a842c8861d1ada165c20e8d62874b01dc0c280530dda02bc06483a48e1343c4070818500a61a8c3508709041e1c843ad86ff021e13146b1904b1aca145452e470981761a843528281051234bc20ccd6d0832097a032c605041202ec35086a5072e0bf4032828105123334673909d08330ae430c406580a6038437e8cdb0a2a11dc03b8185016e018c8a187210eb61bb436686ff0e1202bc8b4810f029a1b3c03284c502d633648b781c708320eec00a46fd8176445a36ac6050412040c0528373194e1b540d346f78486356236ac303050e040c0c2805300c61b5464f91690dfa1d8c38f91428dab1a8c8b84605841233221bec6a30d4a464c1ba8a9684271a8c565420984120df410986050daa0bf48a78d0e8dab1814104837d042641fc0528cad024e02ec8b0816f22f230ca302c37d226234aa109c127018e014c6758cf704261c4438987690ec61b5438e86eb0e56019c09380bb217a00bc0028001005a031c0c280bb00a61a841408cf3055a02bc108816b0c3e181430c90b0842733ac09380c7030a014c0de816b04261bdc37e876b0ec61b4439286eb0e3e019c0168001000a00bc01a8c7919e7061405980bb0d420a0415482ad015e0844132861f0c0a024c30c8c4e98f302cc61b91731a65084e0c280c7024e06f40e086a70d4a084c17e839719d60ee40d280a500a631e465f8cf30216036462a4cf78d4e1a9410982fd072e33ac1dc8127018e02940c280bb00a61a8461e86d10daa1dac3b486f70e221ca40e081bd18f232c414082a904ca097a63cc1a5030a03840b6810b18f233ce3518531221e22ea675c21305fa069409380c7014a061405b8053229e32cc6ac807701c209c46798033038e30f4368876b0d821bdc00a810b0776131420c8d4c987b014c89e437d8412049c06380a5030a014c1be8ceb22be437c65a8d2f01c245a48b086f702d605bc3b58d69187a1b440348279006633da86fc18506fa33ac09380c7050e42aa675c37d014a08240938cad01c233ac8b0437d820602940d390df195a344c675837c8e07447c394437da24e30cc0528cad0412049c063818501761a8435281bd0e061c4c1be87630e56097c8bc82650552342a893c0a5195a01dc1048127018e061405d86a10d4a05bc0de87130ec61b8412f8265005e01fa381c0e100ee1c0c0a550df814a02ec35390df02fe451c8bc83b6a1bf0c0c89342098d4a0e8410482fd072e437c1819147224f35a40528103034e049c35191870a82152c8935187816600b40178035187a45cc6b05127814a32d4063818500a601a436a87690e22461c0df50f181761a8435290f09ad3040c05281a70d46449c6b084271ad245c62ab8540a24f029465a80e100ee040c0d38127018e0614059805322e2042c37b876b0db61c348c381bf0a96122c229846d224e30f28c3c16d18d545ce2368094a2e302dc35185410aae35a426191731ac5451e05286a505fa0e5c1818cb501c2040c0d38127018e061405b80530d4605ac8a381bf0e221da436a86fb22e2042c2a085571ad2130c2138d631ac245ce1e18418a28f029435282fd072e040c0d386a3228d45c609380c700db014c03647038d461c0c3b6870f037e451e2a58540a1bf0e84352820905fa0e5c0528d1306ea05f40528cad0d4a241c675c16d18bd082609380c7014a06140298209042632b48b486f70ed61b4486f8ceb227b00cc03350df818e02cc0298067005a00bc619827501251b760179146842702940c2915f0dba32c410982711951084e09380c7014a061405d80530d42071c85590df05121d6c660872104251b760c2915f0dba049c063805322d21bdc3b586d1227a30dc0178066a2bf049c0638281215544f60298127030a45a437e87630e3e1bdc3b586d1018e02ec35090ab00ce0a240028033227a084e10985910c39451e0b7807ea27b09c46834209841202940bf86dd80a6049c0c286dd22d2) (ReplayFast.packedGroup 6 0x14c08180af0dd61d8c3ac86a308320bfc29e4419810a20943848d5900ee014c08180af0dd21da438e86e50ed61c9467980650d421a9439480b50832187c84482ad04ca0df413082fd038a083a20cc6510cb2101c2de80850d4630cc042840700ee014c05786e70eda1d24372876b0da21a8c20c90371b260f0469b4cf784c633dc12f4d598322061c6694d37887634ce229848c99ef07141328cf699e720946798d2b226233ce412807700a634bc0c887091a8a0a2c05786eb0dda1d8c3ad87590eca33cc69b80611a5e35141458191010a019417f8d410c1b14ec394854b016a124430f860d0b221072679c8250e1202148b18cf29a0f1a8c35090e699ef01dc02980af0dd21da438e80852116083c17e837c99e7101c32886590b7a1a8c6858c331a8933ae2b385d8993f035405e4c93a1aa02ba412c08500ca1a8c06a88251889324606a8c4498fb05bc302453d9a4614f45d884111609314e3b68748988b0a3405e4c4380a602bc372876b0da201ac00283a4986f344c2898c338b2e2ec2616c51315530a7403290c28e7f02bc86b810a8e6302bc37286e90ed61da4368873f00d2001c20946f78d461a8422845938d4245da042c2ff01090e162ab8544860f0c0c855430585060a1c68542ff8d4601942a440858e1202146ce86a10d460bfc8258d8508fa01dc8b18d230512165c1c283051ad606441834385810a0e12183c5930d421a8c82583071b09164e35086a32096361421190371aed0bfe04282ff070b032437b8d4086c30a348bc42ff810a363c17f8d6b0e12021469580650d4a0a3c61b839a860b01dc03280530d421a948b182951a46098c1cf8289038a0bf410787210eb61bb4057818719c50bfe8b180851a461c246ce847900ee0644029828b015e1bac3b187310a2e0d841c29041060a0bfc2ea864486c301dc0c8828b06c2164c6294a978cf6191236ec0bf01790e061218d5c810b458c38480850a260e0453b819300ee1a8c3508c4504fe0a5414684510dba344c69783c50b2e032454b8d608a270aec6b64085a2c60e0435186a1188a1144014827f0d4a0a34130808521de30b2042c2650e12194435086a30702412c32c85bd08a20f14226851314ee064c03b80530d4a02bc372876b0da210648778085154a2a842ff8aa909022a6c2988a90810b01dc02980af0dca1dac36d86a10d461134229814906c202146218c330b2e314a20cc0531b1210646bd4c79804202f2622c6a10d4644541c04595805e020a1c0c59504fe1c2428a8a77032601dc0298295051a359469d80c9015e1bac3b1873118f231141c04c798e1229dc03b81930b2a09fc0298515051a34ec06491631a3a364c14a8d650172144c1b08c530b2210746bf4c53815e1ba43b4871d074a08540e583050c8931161d18cda8b2b1c2428a8d9314ee064c03b8c530192030469d91791889164e2ca85930c89314e02986a10d4a458c1318d1d004200a40e28289074a164420d8d7e986f0eb46ac4c2d8192030461b4a9788460c1a394c6a10d4a098c01086a90d421a9412f8263017a073c394472f804202e4131472981a209f238ac6a50d420a5c13180290d461142384c6a1052e44ba37ec5ad08391bbe37780ae8dbb1a8c3508d631ad6412c28a8d648d93014c093810a8c0b1a8c28a8932883300d4211806a860f014c3644301860e0c043224209824e4582032d16300c9029637280ae80cb1a8405d912f00ca0684052810382060a241458d128207349c1438d6c814b082403281a1020602940c280bb00a61a8c35386a10d4a10646938cc119ce35b46ce908300ee02bc37286e90ed61da436887150e3a098c12f8029038a073c13284511a0e364c0198c3d0a2a0e9410781e70266164417e857d1aba36641be869d0426174416083b68833082408184190c0a348a304d0e11b1d18160528cbf00ee061405d80b700a61a8c35086a504c600a40e284511b1e11e41d285910b2e106c6c24419841201940d086a30d4e18141db86090dfa10646648d131a3a1b7468546e387462b2a20cd0f108311b761d185151595106623f818500a601dc05786e90ed21c7435381a1076e0e94107859705fa1b8c36e841919b614541be46e38b2202ec05b86a10d4a358c1318029083d1b7620c83a30dba0df220cc07708fe1a8c56584190dbb145469d46098d4e01940d083b708fe02940c280bb0d421a946568cb5194e32c41d182630fc2071420c460588fe08240528605195a02940c280bb016e014c35086a504c645e401481c5185601d41d285910b2e106c65d460588fe08240328185017602dc02986a10d4a01dc05786e50dd21dac3b486d10e3a18146648c5304c630f40129143023e0bf408c460588fe08240c2805300ee02bc37e86eb0ec61d64372876b0db602ec35086a50c0a145412f917904ca1b746224605830a02cc29d854b0c6a1242104c0bb018e03240608c2d199901960818065014a061405d80530d421a9463e8c89194601dc878918304c600a41048ca5051218141d280c9018246146464605816e16442cb841f1931082603280a518fa040c65186a10d4a02ec644825f230643c403b818500a6187430c859104120e9414082b919190e9684b8210841303243158c8c820701940d181a5192632040818c910746090c646410380ca068c64490f1014a31f403b81a51926))) (q (q (ReplayFast.packedGroup 6 0xe8c06586d51b1e068c199841b193506de28980bb0d4e040c1db870900ca1a8435281b70a5e068c12f837d06022fd41238cd08603099432e86510666084c28b8305032201dc30283a3019629f421b86e30baa18346448301145d1b8e693860d80ae422a302c65d0ca20ccc10985170d4a342c8c08a2f229214645148213029223f40488a4288370c0c51741b78d4e040c1db870900ca18146008d0b199a106c6a08057036d144e3538103076e1c2418286a30c1a347469d8cdb00ae0e8c06585130dab019460a805b19b6064403b86a30d4a29dc0578acb14fe1b940a4876b12161c34868817f037a033408f80728c1b040c38486a311ee1524302c6a702060edc38486a30c0a1b8c36a83a30c1a349c88c8d230a2a1f640db46d58daa338a306c0cd00861a9c1db860d032201dc0658057060a11e405786e50ed61c9438683a300b601cc08f81c10f9a152c30f84908c1b367428a860c8dc701943518bf5207e1b8a302c6a7076e05fc38e860507461f7c3a4460582fe338c89a86048e930e8c47d8479036e1d2462548fb8d463674627851502de242238ec06517ea1c7460e48f78d4e0edc03286a31802342c666841b00ae06dc2a48d408423015c108437d8d521a8435290bf04bd06de182819100ee1a8c32e86510a2a0df41098acb066604dc45d81bb036e14ec05791590eb11d260b7890a8ddb1bac05746d58a2a091c1bec65d0ca21a9c19583b30425040e35086a506fa02ec0598185020632d465e8cad00f2015c14386d5198209c41b0825f08f232a4615826500721bb410480c3194d1bb622982b90919040e376810300ca30541208d508207164c081865d0ca21d24199827106c205fc122807700ca1a8c3508bfd17de30845fa8bf917ce015c1818479007205bc06188fb220610d447b474986fa068c1228065183a2fd41b0817f0e3b31f45f346ed80ca0212304c4990a310df635286a1051a098c0108c9e85ff12543224209a1f2020a04ec2b1017902161228c0880cb019486682fe80cb021461b82ff1a560bfc03286a30d4a0a741cd839f07420bf42a486a30d4a01940b480d7216e05ac84a837d013a08240cb8ce2813b32040c68ca2810b30dc1be809d01520bfc042806500a61a843528cad1962427414a826304ca0e6c1cf81c5211d0df617f90cd06fa30dc17f87151a550df617f837d00ca1a9414c839f062a0e6c35386090772019417f82990e91182617f837d00ca1a9414c839f062a0214659437d85fe1974328837d0dda4254304916522fe0eb419746ed818e0214653437d85fe019435186a10d4a0df4871816886fb30dc17f8373010a32c465e8cad06fa11e4616437d810a32f403c90cb05ff021403286a30d421a941be8cb502d2009c8ab837d05fe458c68942ff810a0df484882ff0312334a17fcc7b06fa34bc04290910d46019463581230c124434368876b0dca0a0403c8053015e11dc17f437da2c61a8c04280650dda31ec18286a10d460df4825842f010a1c746838cbb1a32032484a8c708e3b31ec1be86a10d460194352871d02d2209601384508e3b0c1438a842f010a014c6608cb1195a441c23e80c90dee0f1465b842318861b0c005821086fb458c1be45138a92363a1bec08500ca1a8c3768c7b0e12040c62a8609212a31cc384810318f6315484a865d0ca20ccc04282d506fa106c23c84370a250df632480790d461a94032816901ae182484a8053015e1b94374876b0ed21b4437d8c3315520df48858c89104a317a1bec07900a602bc37487690e3a1b943b587250db6099404282d50556422c2ff837d074a085421a8005038e0c0c0418c8504ea30a2554c053191a318c5548d0a98ab02140328cc1196232f4656807908f232940648053015e1b943b586d10192021462a910d025a329a64cc3a3037931c664c8cbf18e131ce68e8c9b18e632fe18181232155329635186ed8a921bb263dd163186f30dc0328c7b010a019435086a519760184146825f056e02f261bc59300ca30dc63dc28d0e9130de3288659080e16f40428065198232b406a8597051a20e405e47498d461a943a44c3380a6329463d8d2715530c0c8914749a16e05a400f87490179209609180668e93033c0c146fd8e761b42376c1950332328c84a8cbe810b021406380c9104a3332373d0a10e79182606490ec810b20940428d2b2262021217fc5491ad5084e1be8212810b0bfc412808500ca1c2453b841b0a2611f423c90e50d461a8430445138d4e144c1db8ce70c1b0e8c109453d86860caa20dd0e91a890bfe41282ff1a560bfc4128aa885ff458c17f441980be1bf217fc4191ab201dc0298709020633cc412808500ca1a8c35082ff1ac6344c030904b0e52359405a841d015e1b9c3b687490d421a942c883a5038a004c130843b04ca114c844861f09190bfe20c8d5900ee014c3848103015e1bb43ad87650dd61d8c3ac8825010a019420d8d271a320bfc030860d1a45106e20c8d5900ee014c3848103015e33cc04286a30d421a9429e8c330172164461b8cd9176a17fc8448265083600a41304cd98dca1dac39286a30d422ed42ff87cd19b130de20e8d88986702bc372876b0e4a1a843528c93074a0bf40e2837d04c20994154453d99e61a843528cf6883319443848659080e16f404286a3186e021438486510cb2101c2de8d5900ee) (ReplayFast.packedGroup 6 0x9b21fec3fd003a10126c2c0d1012d35fe330858e9af7126c25c4d7787ae116a6b6c49b097535ae10182f89ad30b6417c4d658122060a6b1c34b05f535661fa84ba9aa30b041d84d4789ce1a226a2c1fd05f5350635c86b09a770fd42c74d3789aa12ba697c4450a49349e0ac85269a4701dc03c8cc49a3b1aec16083b89a331aec358463b895e18ec3444d1387ae15fa685c5710ade00aa683c49b0a4933fe32386b084d70a941354cf781f205e2679c4d50d1133be1aa83b899cf19cc3444ce38cd61ac266fc1cf04b9336e03c807508b1336603c8cc899a701dc03a8cd1836a05da666c487017933262b185dc998b125c28e474f852a0db43a7474380ae1d0c87a9099197f43ec0058210996f01e423c80a4996b012c04a4cb3882a01ae37e806a996305cc03f4ca98ae617921bfd12d02060dfa653c03508461054652c6fd00d1328e64d8fdf084e3f6264dc423084a3f6a649c043012932360cd80e302c132262fc8472990b147c8144c1180fe30440df4c818746062c21c4c7d8686047263dc19506060422639c58d080131c60d0811698d714442a145b58aae151a2d7c5af0b6a1992631c5110a910f3e1e783cd0cc929de13d8a7698bf14c40df4c59827645ea62ac1c7187a429c1074c4f85ae0bd2625d16b0101310e86790b88c5f18dc31786b0986f15842c14c33818200bc0334c2d8be21ac2615c38b017930a614781a5193d164e0d285929843068402e8592983b045c60cc027208530560df8081182344243874c0d8dea1b7a604d121037d1f3688f86f521b21f3403440158216411400a4c058c62300631686b097fb0b2c1b14bf9816a02cc1cd4bf58786410a5f8c02908012fbe05290b897d70f6407f4be7895603fa559c29d0c352aa61d0839c94ff068408d41d183a2081a53ec66d0cce0d7253bc46f012d28a62f586b09213001447dd11f00cd23de068846d012d1f7e1e184028fb3034404947cd81fe134c08543c9a152019a1e3c3c9078e19923b6c29d07391dae16482ec8ed3031401c82670ecd0cc6892820e86530ca432b83308ecf01d486e41b780ea06da104c07504110e9602b83a48ecb015c64947638186440a361c0590d851d7e0c490c88ebb0a0c3e6475b88ee427a3acc07522d91d5635290508ea32ac4559422b831208aa3a4c061193d1b260c486c88e8f06248af459580ea165239bc065207d01ae029806a80cf014c033406980a601a20a5c0770295083e02b820e810701d4041414d80ee05320a7c077029d105602c841480ff01d403f443d80f210f2209c0590825105e02c8416842f015c10b421580ae0852087c055021d042e02a810a821b0154086410980aa042221dc0790875020603a8080887f01e421f46c78ed21b1a39ac7690ea91bd63b486f48cfb1dac33e45698ed615a2052c76b01491b063b586c08e671dac3af47218ed61d1a38ec75b0ec91c663b187588e271d8c38946c58eda1b1238bc76d0e6d1b2e3b687168cfb1d9c33e45698eba15a200ac6cb00291b1e36380148d8b1b1400a46c18d82005221cc0c700a610e221bc187086d1c2689d90b28e03034c24842f98cda0be2110c05f04410dc63528370897319ac25c45278d46149a294c6a30a5114ae351852a8a4b1a8c292411580ba045208ec05d023901ce02d8072822f017408b458f8cd2163a25ec66b097912de33584b6897719ac25d45e58d42179217bc66d05ed0bee33682fa85eb19b417a469f8cce1a7a296c6a30a591076030841c8df7019488e41d38cda074a375c3cb20851ba60328c188dcb019460a46e380ca304236ac06518191b3e0328bf48d9b01945f7460d80ca2faa302c06517cd17560328c088b270a7405e45178bea1ac2289c133037d10e666f8066886f01dc06d816d0295046602e8118883f11b4246437d8192443208dc05d02350d8614180cb07460aa2182c061083d0b5634e850c82071d6c39940af8e6a1d42042c76b0e0100f60578d51015e351c8b18103015e0214138823f0079084e03a80c504ce00e403f40af820602140578065182a08bc68e823b19fe071c6b28305212a326c02a8303041e1c643b587251a76336c06583a323160aa2057c247015d00f635383b7212a0d8432e8651066601e40a382d5060a084c21b84390a2e00f42898cc9198a0c0c87891430e421d6c3668c5901b20df201ed09506c20c1428b86a30d4a05a406b85131992331462c8303038e00f4107801522b61c82289c195060a42541b0851306c2342c6318cef2302071c857822a8a2f42546408c8d0316144e06583a3231902be03286a71812300414183b700f242540328c010d9e2fbc5fa8055032a0e8c5f580d90242144c0cf8c1d08ee02bc37286e90ed61da438686fb0382042408582fd0a62084a289c065212a2fbc02a80790d4642dc0b581bd0e261d8c37580af08ee152460e422b81b20484084408580ca0214114822b1809106e0cf8c9e86fb00f400a427180ca3012042c065010a040c84a865d0ca20ccc122827086c3015402b8c8884e3051c16a909500ca1a8c5fe8c1517ea2fbc02b828700f2062c1818593184211e4324827106c209945fc8be7018600e4104843514b9040e8b18103196601941238bf08603011c81c4103820601948a841b784ce031484541038e12040c182865d0ca21a9c1db8513036e347469d8cdb00ae)) (q (ReplayFast.packedGroup 6 0x103c36f912504211fce01180170cd619a420147ed8fda1fcc1f188029e0f02c4316846109193c161218fdc8a2f19a428b4dcb8ab61ac2415c5571fe1107e31e82ee8397016c03081cb1b8e31bc786805d1d661834058882b0aae3c2c09f812b084e3c0c3c284df09a61e3c3c090291e22107c6e54eb7980a12326e5c0611d7e3b3c0bd8dcb1ca520ae8e980b1236a20bc24885c710563adc26f88129d6f46d4837882e8397072c2118eb723ca016c30691a89d6f072c21184251d6e02dc02e805b0aae3c1475a8ed1027e049c3c68f071af61522788c0b70162007c0b18183083f301420f4f078046005c769c5c308053ade8f2805b0c1a01747888eb71e0e156c7698ee508d61ac2772c0b10046005c24683ff080216fc27f878c9b9705bc3bd41cb80b6372c77281cb236a1dfc2868dc88397016c02e8db71b7647bc2ab8dc88393072c0e48644a3df04a426187849dcb016c6e5805d027e155c267805d00b636dc8e991b5102620bc263c4c70d111d0602e805b1b6e0624058849100be36fc0308dc700a218d48cf8dc11b9a3b94065847d0b2e1d0420b800d00221cfa3a0c74121ea411487d80090215474e2a591d2a3db19ac602476380ee1d8a8f5c287060d47a635d9176a3a746d48e9854ea3cf118c72951e58046005c3358669080631b28f1c02f218d478679781271f0d477e79981271f154776278868ea3b7114c030805f00ba014421180351f6a3cc47c48fd10512031c0c480670da21b4c36c8cb722121cb47fa82ad08c606d40408e94a33b46740068416a3b303fc25385049eaf430c0404c0d82e63032735ce6b1eae05c473d4e6b82e605b473551d780c2017478b81231d9d475622285e4a3a713c426c881aa3a314842a251cf8976126c2a151cd838e466a8e5d1b50a09470601191c0a3930f0421d51c7892e12b26f0c30321a536e66d18dbb1b3e05bc6dc4da39b4636940b88de09b4705cc0b68da2a38b07842c251c38046005c2f88589080130360408c0d01fd47062f885e7089532ce0098005196546fe02e813ca35f017402d91aea37b173c40c51bb8bee1ac28dcc0f7096546de0938f9a841b30f4368820d0149329e1de8ca6a36b02c42e784908eff1dfc8da881309e61f9a8dac4dd09c21faa3bfc7890efe13643c24e3b80c2017402d8e3f1bbe130c71d51b39c4e04a46eb51afa35a46bc6e1805d00b646c60908dd6a35f01748d6805b1bd946b68d68127025a3aba8d6cec902463c4a087c217215a043a8d5c5e9089544d60589134a35302c48d3cc0509213b4e09181271da546960ac817c8efb1edc3be51a380c2017402d8f311c46049c7c4478d8f1a1dfc20887849aff35fc17a51a18a9e1e228cfc0b1227942a6854810ca33b0a043a1519b85020e92361c6c304214666131919785be0dc28cac3bd0842104a8c9c1c723230a24108518f80860334039518d803a008c0149025096d462e05a861ca313119c1e28448a30f0a1406290fa8a3f147c0b451858a2a053a8c1c52120994606073811ca2f30cf41da486d90da45e442780f7123945e607980f9114d21b643688e901ea27aa3bec77b0f0203e43be47b78f6e1e4c07b87988f6f03d407987b6a2ef1a943585173897a127420051718d020d1434f516f87ca45b62b1857e86730ce4834516987c615fa8b2c5810c2f18e434542bb8d420aec14e8616895318fc2548582a2c31114239515f8ac215fa8adc2dd05f145662ff85670bad455e7f98e2b08463fea8aace071f66108c7da515183ea0bea8a7c6b70a021a7a8a5c52f0aa53cd62988f34a29303d4886514783c209a28a1c6790ace191279ac1071e6944f63148490a26b18b424851318ce633ca897c3e70afd449e21a8ac4a2473b2475c816f1c99447607b82eea23319d434551158592445288bc2c905dd445607982ee886707848944431886210cc85d511189ce18ea887c4350bad443624a84d7095d442e07c82eea20710d42ee4f53892e13a407b84ae9d97076c89445a18b4219921b2c2d106c939de2b185809ccf399c8818ecb02e239da733ce671ea5441e33686b086cb05241b24ebb89ce409a733cebb02e6399a881c16d02de393a73fc1711cfd43e68548108a1e7012c04b44c98c7218fc26441d783ae076433250f180ae071c36050ed80f211dc05250e9850e066487d50e7818a032c6d250e5819e09cc04b50e3833a0db40b050e18ba6097286fc635091943760e7825aa1af011403950d587ca1612868c4970a351fd62b185828fdb1fb43f183e50fe91fb61f383e10fd9329615283a686233294209430b861618f41884ee585020a1477250cb8a2a10ea864c7070dc202020a5c18f01c2052a792c2291e49430e47d86dea17f45ac03f4be7807e2f9a85ec295017942e606480668de7109c25586f300d142de06c80e11c851bce37980fea1671b14369473f80aa1cfa858c575215f1a0c33250a7a1b60aaa84fc19b01c6047284ec19d06da0a541ca509786da416284ac68106761a7a848c07d08b909ee13d80cf012d423e61483b8a117125426884aea11315842c050838a06157283fc2b5077141461a882f6a0830d2c17b503f8d6e1ac281cc295073940a627e8d7aa043179c3584fdb86b21a7a7ecc3cb060936762ae83b918520ed26ccc4950961364e35186b09b1f1acc3584d8989ca12ca202c07503c2) (q (ReplayFast.packedGroup 6 0x16c37184270efa19346c085570a491df60588017012a11bc231846d0126017402d85591ba2149409f84bd0cc61df43c082f907ca080c3c5480f80c2016c3718cb91eca37442138f668d37018402d86e3039601746078ddb01b2203c7558e391be604840c4810b21b21c4434d8eb3018636ba759c54b00b6018402e8ddb0312048460786e3037e05cc6d7cdd11b5d3ab60b98eac9d6300dc756c0c301013aae02d806100ba376c09284cf1d5304fc3c24dd5806e05c407f4dc78dea1c126dec13f0f1d30562f88d40904705cc60a480f8396016c030805d1bb61a6c6f9812101b202c4407848d08a6208c71c813f09a61e0425e846d1b5e368601b882f81863032411c05b00c2156c60786e31045203e02d8061181e1d063718c048d37016c0308c0f0c1b1b8c8d443098cbe12ea183c4d909be46d441741cb80c2016c0e583070c1a1a6c1848dc700ba016c34e8db71b7613143a0811f0a191dd6358828100b601746e7877f101e11ec0288dc51b423c1c87385911bea1d0c3ad469b8c1a0c1c6de869b00c2016c371855b0ee9208e41186b09ba3156c6e286b0904702e405880211045371635680b108de3c34246469b839618346e2880f1b7a02e405880210d353736058848d0bde1fb26e2c1cb101e0c1c3068dbd1b95203e29780b700ba016c011801f0d461b3437b907b098a1cdc4074dbd80b62fa26d0c0b10d521abc602848d0bea17423bbc0b100ba016c02886cd17da37646d0803b01863014246823d0486114c6e8840f1ba91dd605c80b100421ac434dcc0510451836030805f0eea3b843ba83071b7a18342ad806500c231bc358460d8eea18340308ece8c1b02c4248861f0916183401a87750396018402880c7031a1a6c8d1919f0c6a019c7fd91db0da211fc144877701491a6e0c680c70162122c030805d00a23acc093869b233e3c3c23f80670da243b40528f0900ea479a6e0c3030e8d30260938c0900cd36fe36880669b7b02e405880210c5a208e24685f90f5717ac12e408384ce020a3bcc68f0ef118363ba860d00c23c0a3bac7750846183402e8eb1024e3b323bac423039611ec30683070162018402f805b00a2208c0cb84c50eea3ecc3d58491233e18d48ab8fcf0b2e03248ce80028f57131426787850a061eaa3bac1cb0c1a108c411805f1dbe090c3ba8ee8994713143c2482380ba3ac240cc0b11d6d205e17e87648c1b008c00b860d080202c42e5848c8faf13143d5c68f10351dfe02e805b031a065c6e7460d860e0f5c267842d0612072c306877f098a065c23d82430f5611b402f80511c92392c22f8e551c8a01e409380028f5711ec229877f032e090c262805f00a201d4060845f047a1f5c76d8ec71dae1eac0938c3d041a42a23ebc0c1005e01d402f80510fae049c00180671daa1b4c133910901051f5e02f80511d8a103c76147ab80a23b1c7768ed7024e1d6c37e8c3c8eff114c02e846d1c823a9c0c6877f04863ab23bfc05d00b636dc060802f00be3aac028840f047a3aa2394c1c7041d1a6e02f80611dc20a041218eea8c1b0c1c306806100b61b8c3f991c31b9518364188307039614bc18480b10916117c30687f3238612d4292869b099e1ca434788228e5314c440e469b80c2016c371869b0d611836282835b0a0d0c260e5806100ba3bd475784c51d920174757805b1b86049c09e8784860f3c440e580b100ba014430680650f561dfc1838423084a474c18487291e523d04064823d180a3c742468f190066114c236818d081e398a394c1cb060e3c4430680650f561dfc211842506121314212842323a601940588c05091a20643948c9b0eea049c7ca4309a3a602c402f805d1e463f042628308860f072c788860d0f561dfc03280b100c2017c02e83071f8e3c8468b842709823efc184cc0506110c1e0e58f110c1a1eac03280b100c201740288307192e3d1c793842701920a0479f8c05047a123478d8f1708be00cc099818d1e8a019c87686d0860f072c788860d0f561dfc03280b100c20c1c6518fdf1a6a470c26086b10c620c26246872910310c1e3068061060e04ac8db43078502183406481cb032e1eac3bf852f21560c1c17e83090fae13043c2835b0d16206a3ebc0612012157405c80b70d7a0e723bfc06501620184248877f0fae360460247d78efe02c424880650846474c602477588f601440cb84c50eea000e0648281014a1cfc368800300cd1dfe3bf91bd09b2137c1ad882e8f57183403081cb0f56477c7fb47ab80c2072c02e805b084a47ca394c0b9016e1fcc8e1823d08da09f43d587d70e521ac23ebc6bd203e1f5a306cf11039602c4030805f00ba016c028860d1b82371c6e18be91b6e36fc6e4847b032e131414084211b8a470c8fa87d7237a205c246881908a611b415382a51b3e082411e80391b79205e02d805f1b7e01846e38023002e120431484011b9a16fc40b51bd81621244409861f09e246f440d51f5816240f48d348178b2e205a788c1cb00c2017402d82431e22018402e805b23be3fdc8f9cf31098204ac0a18784a3bf017402d84251e6613140a191df0f0947c61218feea3cb078417951d38fe635ca8e1c0b108d6470c24650c384ce430c2ca4fe19ffe090c7f04fdd832a0c1a788ce231bae389c6f6814323dd3c3600b8d851e1717cc358440f8502071c13382090106) (ReplayFast.packedGroup 6 0xdf6206810a81530aac105811f07b2072c0328423079202a4305837d04863dfa1bec05f00ca182c7bb8cd501b202c41be86d1219e20ac7cb8557234d02a61e483d90846072c01882ab0416047c02f80a91eee39c411e83ff01823da4229824321863dca054c20b04860f24155820b07b2072c36480a90182032473940a987fe117c229811f103a02a21ffc0b10046005c24584ff07fd02a601880d900a239cc054823d1ed5207601880d906fa1b443a08e7d047a01e41e090f11cdd1d0606c837d0da2433c63d86d3221200c4028801f015202040b58171047a3db48718f4e8d930f241ec8423039600c4105811f01b2014473c80c1015208f47b743c987b2108c0e58065023e0aac10580b100a21d04205881d09220f2431a80b10c1612446988c048793031c01883c90162122c229849100a2102c06c80b710561b24204840d0212151c31a8e8e903b06240638031023e036401180170a96155c27f8aa90fae0ffc2298823103a20ac1218e8e8faf062406c87d721b21c440df817304863a32554c0c700ca182c1e487d790563c12305c7f30c151d0606383d90846072c0188065023e0aac06c805f0e82155c27f85030fae20744158d210c163f0a40ec0c707911f5e15585570a9606240e580d907b2017c3eb8e871f8605cc621882a8faf0aac2ab854b0312133c0e583d900be008c00b83ff08a6208c3eb8e8a8e83062406380310e82207405887f309220194602481d8162122c229849100be0144743919f0c6a01d47568fc51f5a1b6c23e828501491d0605884910916019402f846d1a2a3012205c189018e03641be82810da2447c86790c50d9210442068cbe815301d40e380a9187a102485940a9838e01d40608c3d0da2433c86290f10216102c05482108557072c155812300ba016c09f878503960aac09183d900b6017409f876f0846109402f8051081a20747e091f11f2a326c06381890e8120761ec881d03960364155812300b6017409f8ca31552109421191d300ca470c2ac4dbd82e605b47364aa987b2109421191d300ca405c6ed860b07b2072c01884250416017c7e48ea520363f8403a83c106fa1b44878823d1f51207640e82ab0396048c02e805b236a36f240ec2ab07b2109434742ab85560f64261881c85570f6402e805b155204fc155840d0f090aae554805b0396017409f876f1bee017c707820b07b237cc17e83031c66062402f805b1c1e036405b80510486387414080cb0dda1cfc38984c51c76151c05c80b70a960aaa6f9c76f0312016c06c80511c72434c0658df29cbb090c1054e3980be016c70782811be7090c70e4aa980b6072c0908df6841746bc105473389fe1e12155caa90381082e02d82ab180609c40588733234d042601b807501b2062475680c30dbe1b6c86c86c7014a082c084473380b601741558dd707b204f46f691ef0f0a389c26285571c51182e8e180b108da122c6a0848c85570aac06380c91efa0aac06380c107b2108c0588635091a39d42368f868557072c018806705561b4486786d3039600c41ec842500be017402d8051027a1dbc3998f8b1e663ee46ed822b031203647fe84750782182c362473380b6072c02e813d0fe61b4c88483d90062109405891c31be6122c229846d1c721ccc29791a09c733c4c7568e5c9be7016c1388dca8e67016c0e5805d027a1dbc36890cf07b203643998f8d1057065c262810a8e67072c06c86d1219e1b4c01883d900be0144364822b03121024262840d0d8a3eec305c20b01490aae36890cf07b2108c21281cb00ba3fbc79780d9055620ac7c384c50d910aae1ec842300be3ecc36c872d0da21ccc05c80b100c2016c0108491233e187c31a91571f9e11f42cb82850556182c13290e09bb7008c00b8daf88be40dc65ccd7b07fd3026133807e91f7065c084480f850203247ee478b899e1a3a3bec23d05f11de615283aa8c1b0f94269901287b301843068f8907b2090c7c0469b832a47aa1ecc1cb00c201743068f1701b2017c7bc8f890d36475c00f837d0da2433c63d8f9107b205ac3bc90e31cd51de60e5869b0c1a01847c483d902d6017478b80d923ae017c7bc837d0da2433c63d86d90e5a0a0406480b1002e024c13283a905510f66030805d1e2e03648eb805f1ef20df436886d321464424064803101fe129c3bc8f9307c20f640408e7b047a3dc487880790ee2118c7cc477980c2008c00b83ff08a611b40408e7a8e830df414090868dc7031c604460d8e82062402e8061031a3d2464b869b039604b402d86e30c1a15642ab8779027e37143bdc1830ef5183602e8061192e016c30647418d36072c09680c7006202c43be848b0922114c3c5874100c2017433487f3192e35bc620818301b205cc60683e50f3d1e2e05884910916018423687410cd6199c6b784270a0a36023a0c06100b61d023bec69b039604b406380310efa1e0647d87108efb152c34d81cb025a031c0df877980c2072c34d877d02e6017473080d900be3a2474a812d018e00c43c091c31d3a109c750869d1e0e08f474f80671d061de41df90f10da11e0602e80611cc2310402d86e30ab21ac4751855b027e1e04750477d82da05ac096806100b61b8c05b80b100ba007c00b809508da11bc40781630efa35bc79f85591ba2405409f90130f0313043c2477d8162005c04a846300c2))))) (q (q (q (ReplayFast.packedGroup 6 0x75482b45e3818242fc03344c783ae19942f1826288cb038c895440f8bd615e422185e488171ae478543ff806242e21ecc1a107390cc6025809285ab135c26e84e316d10aae02380728397072c40084db0ff5072e27384d5102502a616486448043165c8c840178042005c1ec81cb00ba02a421284231e82016c366860b1cc604fc78c8173025a1dea054c05d00b61b345f68ddd084237648e180a90556377c25f82d510360c1e35a86b085ab017402d8ddd09ee3aa2155c05d00b62fb4366855881530c1c8de40218042005c1ec82d5084602a402e805b05550b5600b802100b601745f682ab8d9a46a2105c1731811008600b83d90396008421180a90062155c2ad854b00ba016c36680b10d6237448e18f151e86397c063812d031a18b46998822815301743f98c948043017402d80170d9a082c1ec8bed1b96155c02e805b1bbe1dfc6e7805f1ba62fb436691c31b8a1dda00bc02105560cc401081cb0152048c3b783d9084600c400b82ab01b2082c02f80510a96155c16a80c707fe3f0c2058aa90fad0ffe0e580a902460f640108ca285ab017c0288f971eee065c23d84c50486000c7bf40a980420aac0e5820b07b202a409082d50d3a142c335869d07fe017c02d855b0aae37e41218de90eea37aa198d1b50a1902a601082ab041602a434e878e8153008415584cf07b2131c3c240178556082c34e80210a1a005c0e582ab04161a7401081210f1e133c1ec83310556082c34e80210a15005e011801708ca3b4c15583d7099e10b415581cb07b2082c05483ff00be182c121840f0e66155c77284c508a63dec7c18e8101921d02207c1cb07b2082c15580210152103a232c4650556133c1eb81cb024610b2232c0210f1a0f62207c4cf0aaa1e22054c3ff0fe602c402f805b00a2048c6f491c30c16090c6d28deb006e439c207848b08a602a2207cdcb07ff016c367437d806e208a198c4c70e65052e38d820e815302a43d541058046005c23291ab080102a60e382810106103c36f8105066100861ec81cb04160aac054802102961dc408f83ff0046005c20184ff0c0a1b24200845301b202dc02d80510c1636c46d2807908ea0f0412181891b52032c140881906fa13146298db318d610ea364c05f00b6182c6d34605802e008c20084530806129c06c805f00b600dc302882f1bd1181603d80170046100422980b70162016c02886051bea124423a86c9048637ac87387ed032e151c6fc46c985020a246f5862b1bf50ffe36483d7023e0ffc22983f5048600dc26780d900be016c63d8de91c1a030c75684750782303436d8721238e10ea63dc07b00b601443028deb1bea439c14084750fda065c6fc855723951fb60288605006e01ec03a80d900b6007c869837d060644246f7808102d6438c6d14605806e01d406c81890186181475646c98ee2047c06c80b700be016c028860b07fe36c46d28da708a601e423a83c10312090c6d480cb050220641be84c518a636cc21d855718d5052e010814b0555181636f910921b20df408580ad081204221e4c52102c5052e22f83fe804302a4155811f039603641ec80b100be016c0288e5d0c0a00841e481890fda122c22984630296382c70c8dad0502032c0b98eb122120df20a5c0b10916118c229818901b2016c02883bd007e46d40a580ad014211f41be91091d5a467c6da414b8162122c231805b0d922f940a546c98162122c229818900be016c0288173018604243648e05050a467c70947ed823e18141e480230dee03642a5855709fe31ec1de803f197e1fb43348dcd1b9532fe0c4805b08a6118c65f80a108f6208c6d94cbf80be016c0288cbf1c0a04246d44cbf8312036402f805b0196208c6d38ddb1b6531ee0c4805f00b6382c70c8e370502032c262847b0e7d0f2602d8bf302973c1c01186f70162372c8d3402187b20aac05486051cba082c08f81cb01b2017c02d80510042052c23a83c10792382c6f88e191c5a0a040c480cb1bc10f2606c805f00b6014401f83c91bd237bc63d86f90d8a071c3d5c23d1bcd0f2601f80d900be016c02883c91c2e381463d86f90d8a071c11e8dfc8793062401f80d9016e017c02d805101961eac704869d07460a0c40c83c9098a0704708854b239e14123d5c0cb0312036402d8051050243ec86986c70606071c11e8e008297017c02d80511bea383470d8e310312032c14083a306060f240e090d30a9611f48cf8e3c80430f6415580a90c0a397408f81cb01b202e402f805b00a200843d58df51c1a38d470d8189077a00fc065828106fa428488486c5038e380c65f909704b637941af816d029532fe1328275196236c240cc18901961cfa3d5c3d904161dc415580a90c0a397408f81cb016232fc3d5848b226a11ca3d5c7710ab613fc6f986b10172008440c8c890f5537ce02d86af0cd2302c23987ec997f11d406c805f00b632fc2ab8dd118362fcc5fd8bff1bb7065c26280cb05021cfa65fc0b1092246d48f68504993719ac33385048ee302e405b91330079181602d802300f2181437b86e48c0b181403c80b100b61dc4231846f18261ac46e887738c6212423b8c0b100b6122c3b884ff1ba21dcc1f08c0a8c0b01e403a80b100b62f943028db1180a3c1c6e5849086fb1be41be9174903b0bf484e46c981b2029437891d887931c4438690d9014a) (ReplayFast.packedGroup 6 0x422c07c8942906333245cc47f1907a00ac04787f1126e20d407c80bd0726445c52f47f1929a03e425784e509a22be23eac0f9222d1f263598441090a10bc3cc802b217a09d41c9879f19922dd43decbd5177a3aec535479f8f3e2e023d1c4e701f212ba3cfcbe117823aec5394799802e1fc23c9c527049e128c32f8441085e1f24015827514421dce6648a1684eb0fe4084c2050b1d02c63cc802a80a310bc0a3805104ea02c408487930f2a240a058c42f016109d63b9842f04ea1e7641e87a3101a1e5607c85dd0c820bba3b9c7c904eb120c13a4367821233248a68a9e82b71e7c41e40b1944217743208367138501460a3842f02b601443b9879501621ef48a685dd0faa2a123cac42f137a282c2ee864106cd1dce220877310621e523b9c42f0f3a1dcc13a882d106b2d9c49b80f902ee076c179482d99922ef23cec42f0f3920a666485dd16ca24d43eac64122151dce4168cc9105102c68a68a9880a3056c02880b10faa1dca405c0f905e51f6e0fc858e8f67288c3d0d159143918de3ed84ae8213453455240b1888204243ca80b1092218dc3d04799802e1eca3cac24f02be09d401580d5040a09f2084c24f02be110421781090f321e523acccc916e90426127815f0882042424880b10eb1201e27284e71625200e27284e719922c4a3fdc4e509ce2c623cfccc91069042621786bb090a1acc13a87c30f3e32cc08447dd87ca1fd2319c6330b1a09f23edc63f0bb91e860fc827c8f3f1e7c66487a08f33201c6648802898f06d40ba41098fb633243ee405180a204240a387988213014422f815b08821a8c2298cff0faa12442e587d509221fec2638c8d0a461a8c47f880b12021f0c8ae86a30d62410c2828d7318ea311c6c08d1f1b2a327466e80f700b20ef423d810892031fec40589c9197a15540da88f09017199c2e2880a91ff0af41db480b83ae098c2bd80b90cca03a4015480581f206d4764480181f206d476847fb8036006413180bb02c11f5605a80b304c600940b047c389ca139c2688afc8f7f1394268888c8f6f03e4259405182b61104351826502be0dbc1b6824f0d6201443cac2750eb300ac06a81f704f905de15b827c80a319a4323842f08a6017402f833308be05dc406806100be016c02887950f7e1edc07c80170eb11efe63b8c6918da31746378be9033200ec143847b018208223cac05f00ba30ec6118c27186203e418187948eb3017c02e805b0eb21e546038bfb06062fb20bbc7bf19921f0a0adc147088201ec233808f0116056c0bb8275141e1f5467b87bc8fab453454247bda29a23fa3ceca091992282a13ac24b02ba02f20bbc7bd0f3a33dc400415b84ea01ec0a3815b02ee1e664f98793a29a2a32263c29521c6067400f80bc839727ac66489ee82ef051c351842f02be093c01588070f32332440186690b1e1ac42b588050ff619dc0bb8cd10fa905de35b880b03961a220adc27500f6051c35187930cd2163c358815b02ee33dc48141778b1e07642af842f02be00ac2ee883c82b7076432986610abe19a429181470d4610bc3e4802b02be038c0ad84c7217a0a4c65d85dd02ed1e4e03d89010f2533662578cc18c860bba481d14d120d24060a3842f198233dc8a6890319922402660c147085e092c0ae80bd198233dc664879e998333dc3d049c7852e18623c9c07b0a46051c3518793004a007c0af80e302b603a485e82630526330465d89c919a223c20bbc8ed138e06d40bb4cbb8d6e289466c8cba82ef05dc4764da3944234ce2ee86410ac60d9c4df4cd98cea19bc19989ba99831ac4333864719811e4e03d8cd90d561e4c3e4802b03ae19bc65d86910d7d32ee35b8cbd19751e4e3558147085e1aec35987930056075c3378cbd14421a243d8c5dd0ac628523c9c79319a21ec266cc6b10c8e193c33390e30f9200ac0ea824f191a33061998cbd144a32fe81389ba997b139427389d699771a245124cb3836a1552639c04d18e530460618c109963068c08e4767818a1d9a105c0cb04150df6061837c995b01d48c34ca387c6457a649c05721d1144e0638512990b036c6ea40838072020a63dc1932309303606a90de981300dc658475d81961d723adc0590eb51d6601787589553067c8e843c9833e0f2253bc0371d5920ee1ac914e8edb06943b647a781a229da115c0550455165606085948e2b01dc35086a300f232f48258cbb22c632b438a8cc10cb219443d341658d461a940b380270d420594228819d007903ae0cf80ea906f067c642482f852640ba3e0c7c10fee025a411c049040d206e226844b0936204e1e284ba8fef007422547f38b2e1b0a3f6c63f0a391f5e0ac85288f8b01dc8a647c1816a0974014844a8f6b0a5c05e47ad8ace17723d3c5970b7a20ea202c4050e611e360f091648f130564364440599b610142fa87f8880b20dc202878d0bda17e43c4478d8f4e17ac3c647ab85be0caa3c7c0f722191e3666c87ac8f1333643fb473199b61cc23c2c4fd0d3d1cc63da85f50bd61f1466c87c086231cc4000800d06211dfe09391ea8ef70324361477785b20dc23bac1450235026606880988d8732cc36147719b7a39fc7ac476fa35a389a3a0c6770ce62f72399cb170bfe2c6a2f1cb1707c62d0228fc02f0bc503ae075851e8d9f04e48c746cd819a324a364c49b0a4d182e2d383048c0b)) (q (ReplayFast.packedGroup 6 0x27e44f087bf137b12544a4c3e7095924c666485dd13ea18e4679492f8d4a0b7c858492b8796112a480c4e709aa2e346648b8a91a3056429383d1089520c624c86449007117c25b849d093611423acc8d109c22c623a0c5bd0ba105260a488030b8e10bc66484cf17321d043448758900720c40a4c1491006127422848ffa04a12ea474c67514b120c6267868f17c1204e409802a905b0f5c25d480388be12da1b3cbbd17322b145d7414989363564401849b0a4e05240a3842f06cd200e24d85270292051c2178d591b451fee3358d9282b7136c8134149888210bc0a4849b1ab2056a0a4c15f049e126c01580b987ee12ea028c051017202440a487db104a1fb60b4817e8fb702ec88947bd833a0e6a3d8c14722991dd63d88a1e82af41bc50e4149817201440ab8149012210bc3fd87b3028e06020a4c24b01221ef42178bb50eea2f040a4817e82af093c04881570f7b008c22843078cce0c1a3acc42f10690f4e2688b968293120c0a4415782ae11441e987da8d230f5c8b643f98d4a24020abc3f107f200ac0aa817e8293054405e40b980a202e4217875902ae1fb434887bd0292253c2ed85dd124e17fc31c89490b822544401891282931ecc2ee81490c82442c54647bd99921ef43d98149153d1a4621786910bba2ee45b186390d1220162758b048d231fec2e086908ff733245d747ed81721d643f6894d10522a923f6c05101721fec3ac4157885e172c4028cc90fda055c54388291239055e2e58805085e33243f68943085e33240ab8a9e8fdb2d6449787ed152520163fd880515122484414c149229920163fd894d085e055c55247fb952a24c45ae87ed81f241d23d9c7ed0bb91d6602880b90eb2172c2178a210b861eca3acc42f03961d646648d33137e280c0a488e88eb3270450288ed02af052466240b9817210bc0ab8b851702185c2ee4157900a014405c8759085e1fec0ab85dd0c72190434484eb2216244a403c4d509d62be23fdc42f17c217744a8855f0c7e190407c87fa900b27cc21780b9144a28842ee863913b2200e27586889003066c07181628ff70bc425881db07ae163a3acc0b900a210bc3fd88310eb11fee510815717011fc626a892a8f7f13544fc47bd9992250a3cfccc90bba1e7c4a047a189ce1a3a20fc41f0d151e7e31c8d468eeb2b145d046918f5a2ec2274c69d1bd90dbe24b80a88173014433380b90d4a10bc22889c707a20f4c1e2879f0d6a118c27487a10b1e170434b86910d32076c11f84910cca02cc16382df0eea0bb40a2836e89d3173435a849101aa13a23d0c5c90f411e7e333917689d309f40ed8b81163643545e8436f944628744dd887313fe17fc0838f3686bb03e407b885684eb13a43df41a789b613c45734157976a125c3f840b98d4a24040288157090211442e780230172092c2178485017a0dbc3cf82751992069c5b28ba7126a2eec583849701f213ac25741a7885e33245ba842f1992092c2288023017a200c0d383930f79069e127824b23320d740d34275905209d4401880107261fea3cfc80107261e7a400c6a506e2193c602436f890210bc47f8a2086bb0dbc1ae813b1002250a3fdccc9145a409c568436f900a250a0abc2b902ad09d63fd8abe82af01441b6836f028e02e4352826508c609f40ab81f904e91d4624a882c84eb120421785cf0ea233245ba8275198a2e9a13ac807196609d23a8c5cf090211441e283d307a21d443238c048ff7332455e47518cca14143a88cdd188e35cc63a8d671a7a00fc0b982830ecd055e0a380b90d4a1204217880d17022b640ab8cc51751055e3fd8cb302ad24063348c0491ff33245018a09158a27d2406c6671b1d09d6662892e82af331449840b984961aec15e8451004602e43528d190c9e1214615837081730db41db405180a202440bf82750882055c0a980b88e5f1dd40a140b9812202e413e872f056e311205cc1cf03ee02e23c9c667207d09d604880b182b205fa028c0510a4e193432a865f09461e4c05882751702271c8ae8441085e410c2de8b830bb61e8e2ff8b7c8c671d645c04275888210bc5c08d930d721acc3198275120202e2319ccc90c662dcc5b2868d8ce61a32319ccc9169916662088598816301443c9915d0a4e128c32f86550c9a124c220842f101a02c431989c70f4609d405c81cf0b1e0f5c82185bd11fe12c482a80f9122523fe5d1915917391e8e47f87a199922f4c8ac8bcc8c67110435187a104ea02e40e7858f08ce18cc35847a1885e364c66486b30d721e845ea882d12851e864948b970f462e2a058d15d088210bc05889c70ee609d405c87a1126f073c2c747a187ae410c2de87a113f641544ea49038d1219cc4ff40b18882364c217877304ea02c4480c1cf0b1e119c319483987ca4152406c0510a4e124c5108839101a1ad43f8480d901a288247fd0430b7920f615a827c907319346c9480d97422f044a687c981f2422a05cc263017200aa3cec0f922211e4e29384a30cc6197c32a864d09261104351842f049e0dc435887930f921ad44068441085e1fc43ce802b04ea20c64189131106b33245ea482d81f234da3f8c7f101f225323f8cba11a6e2f823e4c24f04961f244e38441085e1fc4406cb810eb209d4406802a8fe3110421787f1105a09d4015805f00c216f42ee8567107120b6664882d1062) (ReplayFast.packedGroup 6 0x1efc52d44b187ae05263c584bc80a319cc3454023804612c40a4402380a219ac0a486b9093623443528c2d004505262e78148902717cc8bb47ab8f7e29c20a4c1490f562f023fbd1c513511eae5f091dd163505262e781488f3f0ccc3d58347022d1e560f0877488b707844d84367a09e0dc20a4c14906ce014422783d1878a0f4425d43678f9201441b385f10cd624021b3c149085e172c1b344598ce219cc5ce414980a219ac217849b0f1205248f485f30be2116c22c88ef13c625344ac445988b6014424d81490cd647a42f785f30f12116446f894103c2255a22cc45b00a2052422c866b23d217cc4d8445980a2052422d87c108b11dd6416858288b319ac8f485f10bde17cc4d08b3b00fa116459d417981e605e222dc0510f121dd447887750292014424d866b23d217c42f785f3085e116c2f889e50ac645a44ec445b926e116c4ef4775829201443ba866b23d217bc2f987890f291dd60a48051093619ac8f485f10bde47042f988d1085e1e7c40987f70ac61dd43e0916912ed204e33591e90be61f0483c479f967a25344d14775a232290a0a4c5cb00a21e240a488130eea25b44cf88350f3e126c240893d1336078424d8956933f014424d88d10045263624d893c92db204c5ea4775885e1dd24abc82d0fe9204e028849b0f1612e2011c44b0052008c00e881292ab13fc25c494d80fa116e416845a926f277c03e8954829324dc0a48050927f076c73b493d8972133c659493790360142497c0cb2399248626784b89237013425d40518b9e014248bc6670d4a0b7c34086648163237412e405180a22e1402885c720ee2df2028c051016217c422648ed87ce471a31bc5630152258a028c5cf00a117161f383e515bd014605884b10c6e01442e585c491bb15c449b45c597a228844d58be10b8a2f02028c5cb016218dc5e88051176a2f845e08b45092e139c4a446378b9e02c42588636906b237c3e089408f3f1f044b647958f2a250a3b9c04d080518de2e5863686ff087c1bf4637885e20d46648bbd09ce1a2431c85dc8b8b139c0f0902289631204226426d87ce12c20bac0f510e502c613681750be217cc21780b10b8a2c844908637130517162e2826d02ea17bc5ba87c10be626222e2c9f304db05d42f885ef0be610bc058826d0ee624fc47688dd0b8a245a3b9c5f10bde17cc3b9895701f2479407c879e8ee72cdc31b899e84db10bc66481750bde17cc2f880b1128609b4497807d08b310bc22c426d82ea17cc2f880b104da17c448d426d8ee624bc0ba85f10bde03e4136492f82ea24bc494893c86830b7c1c3868106821814195493d8be217cc4be492f8bde17cc4d147f78d061a944e185230fee075c497802a8ee710bc0ba85ef0ee505d62e581748c670eac137817305e505d6319817513e61fc45c048e182b2149c32f86630eaa163c233817e82eb172c0ba484b89ca134457f479d89aa13ac57a47958f82238231dc0f7109505d60ba863b234a253231dc175085e33248d2894282eb05d4319898d0f2a18ec49e879d03c2202a3cec5cf135118ee07c879d0c7613542408b8c8f2b1e544c6ca21142e45bc4ec453d843e14f24bcc1e105d925160f08c36927b173c5e749318092026a48ec9f30fe326245ba87c183c239da2e2c1e107ce1f044a585830ac217144a247c18b0618fc3f884ac8f7f07843b547ad83c2479434784ab0fe91e7e4bc899f07ce12c424a898c8c6f01f422c426da3ca2cf2058c7c10161072e819852682eb18cc2e5817503962e042178cc90f8202c448e41cb82ea18cc2e581cb04da10bc31b41cb885e172c0ba81ca84db260c590826d16dd18de66487be82eb18dc35d87ad02ea18cc2e5860512561e7c47688dd122e24fc0f083e70b091eb60ac91770c9a149a3cfc42f22ee1934323864b0a4e056466487ad0bb6454c49e41758c6e18cc2e581750f3e1e54352879313d51e5621787948f3f10bc4ab842f19921e7c2e28a1482eb1aec217893101f21f04302892b02e9270e16f838706e10dfe34187aa82eb0e841af91770c9a31bc62e8c771846149c02c847b00ea051c1b6817518d2445c0c680c3050e0dfa498c93112ad18de31985cb0f821814495842f0b9e18dc4ea89c30162252a4e1ccc90bba176c4a0855f0ace17f40ac89c3179527562e589d50d1d270e2de86550a4d18de2e785cb085e270c31b8ad719922b4231bc6331386173c2e5842f13c218dc4f5c9a9168609b45e7463793d603e4352842f101a33245dd86b9218218da4f5c1b5085e332407c87c10d4a203472289a100fa2cea4f0c77512ae33242e2879e84db078403e826c9387172c4e180f90c76275627584d5085e201c6648af6938710bc4988a2092af255c50989e107ce01f422d49c18092025249ac0f90ea124a62b1912e8c67172c31949018d7245da468c4a302be149a3e4c42f19911efe2ee87ad0c722db42e2868b16e51e7e50987ad14211d4666084b08c6710bc31986a5101a1efc02888d1085e1d44664879f100e252c5a18b9f01f20f9c6cc479f9992253407c863b16860f9c25947518f7e0144468842f0ea21ae4860879f01f2250467389288f3f18ec8368b968ea31d443cf890107a70f4c5dd4751979e2e4c3a8893e8f3f1e7c4df8bbb0f922e5a3cfc79f126926fe07c863a8f7f1a94406842f00a2072c3ba89311426))) (q (q (ReplayFast.packedGroup 6 0x469413789e706b22ed45d08a730fc6234a1f4c5c917610d662b1835907d212643e387c112d10fa64c887bf14b10d664cb87bf14b909be1a0826f176a2e845c0853109a109be35b856307d20f7c3a5835907720a7c52190d1028e1344137899089a313442a74a4396ae2a14527474b8e96125c7a988b710f61f1e1648a968e972d5c5278aa511590fa62b183df0a621f044c843df971229745b182ff859219ec17f42d38aa20d0452189ff13760b4c5498a0685a727fc33d8a210ac61f2c3e3851102b214dc249866309360d9c4f981c509a212b4664864507ce0f7c1f482d30bb21b1c23c874b0875290e2a888af85b20d3417b43538aa20d040588353069a22bc52181590a822ebc5cc8a6b1e6a2322521d09f02320094173836693cf20ec32a896c8aa346940588b030aa22ebc59e8bd1224e2e622a8cb03234a2c1c4508551163125f61f28b268aa3154459b897d0b9e2f7a4bec435158a1f044ff45519572199c4f28551165a2d144be81e122ce1dac3fa814714860f5c16f8681132a279a450c2d920a1154659688a10a62154258ccb07234a173c5db4b07960646945838ab916322d641528b5d16ca451c5104b65886a33225aec9e5169b078480e4b19a34a2c1c58c8996960f2c0c8d28ab906a62c0c8d28b4d160e2d664be8b379356449c4c84b078c3e2c1c0a38b370eed2d365c488bb037613742aa4ab995722b24565912715b12d0e07b8cd8966f0dcc6524b19966e281a581cb03016246940be81471732459c5d74b03960605f40a391a516320d4c5a18a0722ce27fa5a1cb3722ce1f045d04b378f822ed2581c17d028e1a9457a91a516322c1c5814b199322459c4cb4b07960e1de40dd88bb22ce22da583cbb722ce2e8a581cacb22ce2b224b6c501097109be0f0896d04dd2bd62f8880c95cf1f24294453782b214dc6934adf8cc619543568643068e1a7a56bc44105c9190e0ac87b313aa14a4234c46902fd146e28d864305d92b460f08a3985da19042c045d98ac617624e9c5cf0bf525ce51c89730f7e274a55fc4e5152b0f948e34a858592126454b49e78d4a0d9c01289e6941b0f3c18249e7805212940eb48af85b20d3445747eb8fd62b9c26e888a911f36140bf47ef8fde2bd426b888e8efb1df417b49cf81ce0462470c33705ed22e61a782f68e7b428c39e48af8eaa0bd23f7c4d309da22ba3f5c4d909e6228a3f1c4990a62132a3d9d03906e102c62e680b082b726d40ad89e68163469405841b986aa0512058c1b90f6602c23e1c0f7113102c60588b8502fa051c3e18b2f16060f8482a8b868f8733145a3843517c11ece05883f90d1d1e7621a87b28edf19a42b590ae8b7f16fc4eb8a0d09ca27c22dfc5bf0bdf32f427889ca8b7f273c27589e8837306e42f785f511c21f5a0dcc1b905ab11b40c141f383e61f0c27a88ab05aa2d521fcc1f30f86069c5c241f383e61e745e241f396962da426f8aea837302c41fc81f3037216fc3e184f516aa136457845bf87f207cc3f1899f0d7e17d42b7858f047a089c11f85c3016206e428280270a3204640be876f028e16fc3f4c6890fcf19d43388a6e8fc717d451683f902ad16fe45c9167116906e61fc81f3133e1afc2fa81b9004e15bc2c7823d044e146454a8bc48a33270c1c38151061f045c19441f3816214142fa81b90ade163c11e823f028906e62fa8a2d02af022424840b181620fd4352830f016206e41fd83f307ea055c16c82f903e62a1400b87e30fde1fac3f48435158a1f9a0dcc49b02b21464295415781620fd424481b9141e2af42df8156957b2af427884d913f92af64eb84db13992a9624c84ca8163173405849e1940e14c44ff40b193c212ec32f8663016212f426781b90b160be43478a248163163c0c18049012e02d405849e18b96267c35f89e10a1a12f20abc157144927862fa84bb02fa197c69d823f13c2427c11e813c93c30cfc4f04a9985ca0dc227ac4f509b613c44464a9594a227aa542c2e50056297e0aa836694a3294427184f715e9294644784df115d0b9617282e7005527ae4f58688945b11442394a1388e603442484a09851a09724f5c6730cea2942468c0ff214a06fa0dcc1b90f1217be0ac853793aa151a28cc3f503930f1422541b994121a9454281b907ea07245dc830f8bde12220e4c30f0a6e0fd41eb81c90a62126426c851915c914de58d84d917410c3e1eb88d11526072652f83f5165906e654289eb145a2ee45c48995117613745da8b89104e15542a785350a6e06ec0dc8acb06822974164867b020e0c341878a13050e07248a183a4945b285451688d115262cb421a8ba5174645642e08b9c9527459c544c14702f928b635285ef168e2f8421a8ac5174927ae5428a870bea0fe44cf86a5145a14c44f58793174927ae4f586be950f17345dc4a8594b61a3a52fc43508ad296e26d84f115fd2346468854e945b153c50ac4cf0979284e24984ba9413280c5e286a50bde2f0c5e085c1177e28162ff86208bdf17bc406453d8d0614f2501c051172127ae34b84bc93c30e1c058828d0761275605d81a520bd267e33485f522ed1e7e34082df06e218140a881550f3d265628084bc8c670a94319496d80f606024abc4ab0d1d25361b99196927b0a94311493783c24222480c49b1ab123462988ba0889f0f14227483589b62e823c5c995175a) (ReplayFast.packedGroup 6 0x17be4b784f710bd1546082826f05b222e426dc4db0aa213ac27b88a28aa3136c57984ef1119136e26a84df15e513364038aed09be2d4224bcaad09be2aea234c8051692137c5744105892e041426684da86831184358410584de133c05886a5060e04141a084690caa1f72234c0b1099e1ad434f899112ee13841ad88668683041413780b10d6a0d044c4883b21060fa42a8434181621a94183874b0c85041613784cf08d202c43528307020a1ad4333834102a21eca082c49b0f1218dc2658105096d11a605886b50d4a0c1c24b826f099e17bc430879521060fa42a88adf08d121862f787c113b2134c4ff45ef937a17ba3fac663096d1e563fa88b309a62252346c7950fe21a3241dc83b10c2134c42e483b89da135c4b847f589da135c57c47f189da135c57f479596aa22ac2708af08d1b226426988b48c6f198c05c81590d19116e84f817c84df1a3c137863708b61df633184b889970564295445b84de19ac058845b0d72132c3be863701621ae42ae83e90a91116e3ca8be104de1e5424b8637144a116c521477d893605641b380290ef91ece35685490ab91e260ac878907d21eca3eec46b096d1f1e29585488f5702c43cfc6b522e11e56058826f0d6a1a9418386370bf619ac1a0878b8aba05640a885488efb112c2954755816a02cc1ce468d8cc62b5c295463784de02c427e849717c202c427e84cc8a6f076c3fa44db8f5626a21a0c6a50681133628c89b0892f0b643be438b82b20e2c26643df86923472137c68f04dd0d4e3d082f486830d4c0bf42ff87ce136a137c34104de0bfa1a9c46f0d610bfe16f82d911c109be1ef826f05be0b642f782ff092e0d4c3c544978eaa02c217fc2df05b20bfa1a9c49706a50bfe4fc849506a509be05882df05b20b1c29b875505fe18dc137868c85ff158c503879513160bfc4b0479583c21f740f0876b14651d5635283070e97198c234c15908d214aa346c4970ac6471c1f289710f8e257231bc4970ac62a544e68a97136516662ff85988a6f0b644de898886a712b41f2897286830d041ef8b850a6e0d4c4768b468a6f0564266c3670036223a1efc0b10d4a274c183434186820f7a1f4c15113a90f7e5f08b8522de2c7a1c8c34d07690d0605883910a220f7c1a0853702a215441f48b81174229cc58d88d3092e19ec08384cd082217245ec43e987be1a9457a83e88aa31ad42a490828a6f02c4352830709cf11bc0bf43e98c6e139c33f83e922de1542273c0b109ce45bc29b8aff11361e3c4ec463781621fc429b89f287bf0e441ef8b81152a2c6a1f4d16f16390f7e3528af507220fa41ef8a95163915460d38b1687d30f7c8b7897722de2ad480e81db03c20be44ec43df8d4a2bd45c18989158640740ed81e113e60d4417a43918d4a2bd41c8838b176a0f7c1f4916f160114de35a834d210a0bd2273c6b50a063f6a1f4c1a707d10f7e5af81a70b922d6a1c5c15906e20e241c584e687231a9457a83df0f3e0dcc1c8839309ce2b2c4cb8ca5176d0f7e05886a5060e190c5da856301621a94183864307be414450344e782b20d9c82d8c7889b70f9457143538aa22e1a054c5630151069e2ff85d882b7120c05e40b182b602c45de883b02b602c43468b9882b7069c16382d902b60d4c505897913310d4e0d3866306a6248441d815b034e0b7c4f5435389b6279c41d815b034e0b7c29b83531302258c4c98675092e18da1a9c74b06a5136e41d856302b6069c16f82d9058e26dc4f486750a6e44dc500415b834e198c0ad892109b5056e0ad81a705be0b6441d84db09ce17be4f78a490f7e260a26dc1a705be20ec0ad902714e50b4e0f087f484df0b1c4bc415b82b620ec2b181a705be198c137879505a6136c278897084df20ec0d382df05b209bc55e8cbe82b7056c41d81a705be1f0448e82d282b720ec0d382df05b209bc2f7875502b514de29b81a79206069c501490384de069c5e2483587de12ea0d3c1a7107620d44f341a79076279c27884db1206069c4b884cf03c2290e45087f493cf1a3c41d490392061df41378abc920720ec3be8902923b136c273897e8eeb078417686410ee9238651288e1136122861eb84bc8f5b041c78947a183da07ec01544d194e61efc51042d3a04e25a20d3c1a70f4220ea0d3c1a7107602c45c0891d2082134445041a790760b4c3d081a68eab32fc81387ad12d1069e4c4875513e607840d390228eab2d8c3aa814722ce2d5a3aac75505f12286527903511590b4e41d87a102b21d544c48b8105a6293c45089bd8f8227ca169cb8102b20bf416987b2907709bc058883b17a924fe1aa8d1c91c31efc53c483b84de20ec4d845378cc614da41dc26f17c209bc41d85198f822892268c2d92082134428c48af85b22382450c33703a520ee1378be1127e35a228cc3350c0a14623d5c7ab143d1f8e39086da8e9707843fa84ab05e515464de8b2e899717c48bb435987ce0f94570433b86760bda137c35904de02c45de435984de2f0413783590682132c4578359a34a09bc1ac8bab16ca2cd21acc26f11420d62268c02514bd0d663528af5159e0d644ce44cb933a29843df8a0e86b3283c5a68bc286a71efc52242d393aa2b9a137c551068202c41378353234a2e645d78bd1142e29ac24c85310592450c5e684cb0cfe2324268883b16e909be16985510682)) (q (ReplayFast.packedGroup 6 0x1c1e23f80a48217063c82287070e26042c62f814c91e3012c5c648eb8022104a1aec851123e03dc475417586ba05d44784c8987c6424263ec0e902c12a365278a8d06ea2b0a548ca9114b20dd45644c79803600a42014b598ace443a09fc14518fa04fa3b8c77116b131d67c281271e592d367358b4c8eb705bc0df46e78eb61b9c63d480d8be6203261dc3f506122662574c02709420b3e2958ae90a4904262fb83fb021107c62b881f1133103be16780ef05dd21a6334864b0c8e199c2e8822d0b7916568b58594908f21a443b80f9108d30de3348667043e1742618c64105d930b639d8752985705644e146178c2e15fa37ec6fd13dd309e2318c0981a212325f8c24507712f3e14482811a852f2e0e38bc1850208425ddc46d07f9123e2a5848e975b11b465a49038cce19ac5d2890316ad2ea635581a50ab92e9e5d38d6f1a9210941238c0a974f10842138d4b048e303a5c9c13f048e0502321c93901f22da22dfc6670cd60fe21e9c66d0cce19ac2df86690c8607841e98b72971b19a433587de970f21c40f088c696df249407b88ee943727f407b88b4919b233407b8a1a899b13344604b6d911a0cca3cac32b065e06843ca811696cb006c5f84b49819230f25a2c3f5096d228e0cf88a291a30b34177476987460a0c3b447038e0630f22b2c0d903122342066c04301990f765b28b451691079e1338013000e1c6c88486cb0106079c2b283dd0afd2d9e3088ca896cb05cc5a44b5f850e08523f9c47d0fe52d76261897896b72d6c0b8816d1cf12d6e73481731ea92d365a68e5296b3395c760816f1da12d4675e816f1d992d36767816f1d7d2d2673a816d1cc92d160b88f508e571c4c3954b37a36604cc0938f32966b0384085478183ae096a0e1c78103852cbe2ab81a30972127c08b4b2d8a22058a381c70305512c6635e83b6960f1e040e04b03850e0292580c02f00d12be633a867314612bd6059848c95c300645704ae9833e0582573c1a302352b8e850870e95c3009c2004adf8052009c17483c695af04847264abd8bda0c1a446c0e311192aee08d811901662ae600c8072955f1d0c20a800d801a2ab600983a4954b2a9456788870362242a552caa5127606bc4604aa5837606d442b4a9788fe183a54ad18f04912a4e222852a94e701341034a5f85b60bda528c539029a42843ab4a498d4217ac3c94a4583fa287a521c33f076128ce19a9068943f0cd462742bd857a1aec1db4a0b8a2a3d6a3bdc2810ef5280e01880db02da031c0a6891d00d1280623d919493f3034c02d81a5017927be23a83c10825097e06d81870299076612f825b03b21792289c54d031a144a1e4c0e307911bce01886f293d7034c2ab848a938f17844e349e981a2118c04a801d0891279e7dc83031fd127561bb83a693a7051c89c49cd885e17920a1c355028526f60ed9088936f13147dd49b39c0e165c71149ab8bee0c242c7420b806e082a4bcc12112f1266e0488c88933317d469d4083818a020a4c9c5eb22c1262e0618c08868f1a0435a834712dd083602b820c886301e421847cd824a1f324c1c6bd1b3925e60c488048e3f1c7c36b8067000a0842022c04520c925d633589738a16354a4b8c29f0c4d25be281869e92d30b7417b44af81ea12ba4b1c4ff0ab92586025817a819b033404b495d974a2c7c2698b84923b4284369490389d6135626a8afe8b6f16dc33248f7834a0e6a476c49b093e05a2470c2e302d11ece3d98adc892f125c26a84eb155d234e8d68ded2362370a45cc44d007922ce2088ba4915f0fcc24e84ba914706941b84895851a096a447cfa51d2e099c7ea488d8336045a430cfcd1d22099c7d1485d85b20bda41dc19b01c60452403c3c500551fde3fb8ed11b92049c75a480581b2042a3fbc7eb1bba04b478c47eb8242048c6fb46f78dee00f20e6c4bb097a1954331849f204a13fc0e687dd865e31c419547d7816615223d9caab06ea29e20a9c1530a4d1eae7998e271faa3ee43a38f8a89eb13d45284795865e1d66073866485b70b6c16e802a8bdf0b842f7474b809623da321c975133613944c346378346050a2f7c2e30055000e02b80028aa314c45ab45199fd23f541d18f8a89af0dd443f427584ea1faa266c8bb099714c445b431180b20c421f4c68105c60caa1ccc08702fd0e2e22c868a87130e24615436f8bda1a8481e433b86de0cec27684d3116d0dbe5ab88ad09c22bca19dcaff09ae226a082c26f099e041405886bd0aba0fa42a48159071605fc327846f22ed0416137836f0c6e09bc267810506de0e6416f833b0f56287c25e83d70fed0cee19d83390eb22e7a1b7c26f020a133445784cb06dd133613784cf020a13343d589b089971f0426544cd899a041428c874b04dd13364578104873309bc1cc8551099a2f821ccc26f020a0e6432185ef131213544c8478980a22d5a321c26f020a190c4d8874b899e1eaa321c10504de154428c83998672136c1cc455184de133c3d581048733133c058839906721a321ccc6b521290dbe1cc8976820b09bc082836f0aa218de58d84df1741154626784d18d2212f2265c9d909be27fa1b7c1050aa2134426589ab0ac626244ad8969132e19d41b744d18aa2041413784d10bdf26f427587c113b1132e05886a502b205fc237846309961f5c326855889df17bc27584ef10b9) (q (ReplayFast.packedGroup 6 0x32fc7248e4d1832394c23e818f022201dc02a912d2132165c11a91931c8d0c9e60c8e5308fa001c720818f022201dc65f8e490b2e1d9218ad0bd1c9d0ace0c48e4481cf0c0c1074007800e039c11dc2971cb5039e00380e7044b0a3472540e781ce39241498006842f369c2cb91cd0475039e01385b11b4e039c02b80e31c8601dc08890fb004e0f448218e530b2e33743b282fd1975039e07183151c85001e07380e5004e309461180071ca6168c18240078566396c00f83d1017a02fc0038e4f042e39240718e430222165c23e82248567039c0728c251846168415985df0cc90ace2d7861b0c3e0f4407180071c9e16842f08e55003e02f405f8e430222035c193839f073a0d7c1d082b31c960ab439390a118f61c922d7cc23184a039407385a10bc239542c885af0b66394a2d0c0071c9e039c0728c251846168483945b3803e0f4405e80bf000e393c10b8e4901c6390c0888475044b0c5403b8765155e0bf465e4191862e3932003c007045e038c721819106e6085c724807701ce0394088802507a2309461185b30b2216bc72982250b76174c2f08e591caa11ec28a8cfe8b771f1c11245b3800e038c1b980e5004a16cc01380070dba0c14729822f01c6390c03b81110322085c7248057003e0f4405e85bb0dde02bc1e0861d07a2174c631843e8dbb001c11780e31c8601dc0888191042e392402b802701ca039c00f83d1017a16ec37780af06e6009472c871d1caa145411285d3087e0f0436e471d8bc2149c22845bb8b76396423d86dd860a394a2ddc3d10c36121c2a345b39caa1784112422f803e0f4436e4007803e0f4436e8e5b0b76001a09bcaad082d001e0718e4300ee04440c882171c92015c3ae912d0e3a009c0038e59026e165c117413782222a5c2e985b2800f1d7401383051ca6393410b8e490b2e015c0718e4300ee04440c890fb223e43d440b8ae7023e04dc64e80071b3d205e10b8e490b2e038c72180770222064440b475d88fa11e46c745bb9cb6085c724805701c6009c2d985b10ba6164472d8e43032201dc088912d0e3a183a2d9c0e306e6039401282248b6311f4117d0431ca508961b88262842f346407380e5004a30946118221042e394c2d985bb0cc9085e10b801f07a202f405f8c23184a039c0728025044216c472d847d00b2038c7218077022208bc18a8225218d0c560c38e44845f0f4408f811a822309fc1178e5b004a044418a85a904410c560888da31c960a0c18a422f845e04422dbcc7b1ca916c62d885b68e4b3964383cd3b09461522088c01f1c920f440884415818e04cc034400780d2001c20a46ed88f61bb472943d18e3232fc7248057030a0f44727819d034a36d47228e431cb2031c03b87071ca61bb4726824317ea392c7288281006a431a376c47f08ee396c3768e548e0f0f44727819d1c8601dc72280c7034a39640d08e41216e36d465f8e49030a11ec262882b0006411472586d7187a37121e8c3d1021d1bb61e5860a87a30f446df8e411c8a031c0cd8e4300ee068c72c818501660e8c37681c10a96124465f8e49050e015c0c2861f0c521d7472d87070e491bb61e88dbf1c823914063819b1c8601dc0d18e59197e39241438057030a1c3438980a50e3e11ec2c88db11ca50f466df8e411c8a031c0cd8e4300ee068c72c8cbf1c920a1c02b8185023e0f443768e4d0d3a36b4729847b014a1c941218e4b1ba318843ae4dbf9b7e37360938e449b7f32fc7248303050e39140638dc118aa36fa6e2c2391c8d36fe72382391c9536f631584909b6b068472281271c8136ce0eb82628eff1dfc7224db188ee3f6472a45b98b7210726d3c0c90e310c5618a8e4e8e33317c6cf43d187a21bb672b81331c890f467228e4d07a214ee1188e4887a3047c6d281271c82393434e80c7030a014c0d08e4f0516066c72180770dda1c64896871d034639646d38a970ba6396472181850a1a142c2a586c90a76145472a83d108a136b65fa90430a1636a61e684ba9b4f16442cb841d1ca5369623e84791ca61bac72a4217842e367a117c285045d368e1148e4c9b3b068408e4225806608926ccc3bf087908be1168e4a842f08bc726410f9c96002e1218e4c8013065402a8303001243ec8759125001e085a004c0090016043a6a3cd4703811d6607287589b1f39547ec8e52875b0eb43b64d47823e049c08a8e409a7706943e3c5e10f8d089672682251c8d08ee11d8e469923062c14180a480bb01742d2c13b1c9904461408c911c950176088811300ba034c09f405d822601746128c230b4a051418d83131a76394c1e7c3cf208534ee23e87b51cb534de72683191c9127e623d89f91cb134ce14b85e10c39346618c8e4c862b0c547264cff80ae1bbc1d280af002610fa679c185031a16d472c4001842a1d9486280011b7d33762cb847d21ea449420a80130041334682482148393117c0e4423b84763932660ce49197f08c47264cbd834232ee08d8ca59c9a327609b813b1b3e109472b4c5f848e39322d2c1371c9916862d285a087bb0f748914aa195aa2a841ba8a6e92a729ac5698375153d135e43d84d7110d04ae7c58ded02563c4a46dc12b026204cc75348d9818e446a42cc17511592116422885911b603dc46c485981e603d44a9484590be211407c8858971b478471049df824e043248fc0f713bd) (ReplayFast.packedGroup 6 0x390a036c0611c8e317c6cf80330002390400280bf1b9a019a030c23d1c99017e0008e41000a02fc62f8d9f00ee028c721881d2155017666080011c82393c0ca8005017e317c3bf8d9e804300047208c5f1b9a367a000c00707a2047469b80011ca601b40108e4b0502317c6cf80011ca6001c1e8811d022e017400280bf194a1b0a010c00707a2047401081911c9d0086002800707a2047408b811f05fa02fc62f8d9f004239241438c551b89008600383d11a320472000c00707a2045c2d2800707a2047408b805d023e0bf400280bf18be367c6128c2301aa39140a28e4b06320c5c18d83131c92393c506828103161644000400580be394c1e88061000a42f409b40058266395403c805f1ca601841e88021000a0c52010c05f1ca6164420e40058012043c65f8e490502317c6cf8da700a6001c1e883a50eca001417e8303218e008472041379c9e062c722413380be1bac72940099b4a002206bc5a70839017e00383d101ae02ac02f811700ba047206bccbf1c9201b462f8d9f021e0a0406b8da70d86109472b8cf31c89035e65f8e4900da043c1408c5f1b3e369c00383d100be047408b82fd023e0002036c5970011017e02f80098012396a02fcc5f1b3e043c65f8e491c820a046d383d10fe611f40a78425098a0c9a010c11f0229007e14290fa801715b42c740098bfa18a40058e4b1b4e393472280d701a6367c1188e49047a002472b8133003e008403686d90e5a374409b400981a6367c72382811c8a001c1e88009042a164402f8e410ebe34cc03c8e54842b071c1408da7000e0f4410890c50da230f408f8127022e3902004c0070dda39640048c591c8100862d38e530b22035c0698d9f0016392c72682311c920a047228da70bfa04cc00f806d0ef61b4436c86ed218a1cb40108e59042a0e841d182fd0eda393a06bce4d0a76002c7258e4d1c8a369c31485fd0502091c11e8d9f1c8e071c06b8e57026630f436886d9218a1cb41088dd10b2204de5598e4e81af00cc1408e450c52001c248854b0aae3964376818d01ae39046e0875f0dc6393c088c07702d6438c72140d7800e0f4402fc13b022d008631082ac803f109c2128e511ca6005e1e1860a80270634876400d87460702004ce451b3e049c05080ab015a002402f800d1c92392c72680131c9e0eb417e90aa80270284055805f23d63922004c3d10b460022006c127014202ac00383d100be39243a38dc1002e0bf4727806d0eda1b5c1d087131a8e152c2a340099c8a367c725800907a200347248013199a16a430d401387a2151a006c009024e028405580ad000e0f443a38dc105fa393c3b683a10a8e152c6668d4715661c4c2c8871e80130a6c14e8e491b82393a003c3d1003e009c0038e411832394c0098e43001211f423d84751cb6396472a852108922aa4722815b05360a4414e8e491c96393c62f8dc11b3d00260098e43000e390408880d7003e0f440108e59047600240068e5b026e02f420d80d31c8a392c6cf81271031003660c8e53046a39242cb8009045e08ec0038e4102220acc0064009847608d47248c191ca6001c7208111044a0a5c72d85970012085a112cda7044908ee60c8e53000e39042618e57004239641e885b4846b0a4c0108e59045e004c7218c191ca6001c72080550222009c00f83d11c8a02f40c480d31b3e049c11a84c31cae155c2a185110a42395403c83c122ea1f3c6298035006610ec7288e4708a631ca11ac0211cb2004c7218c191ca6001c720811101ae1cfc1888079084639547288521206d00866608e450042392c60c8e530476396c2cb80071c8204447268241018e08d2120c197098a003211dc0211c960a4409b823b1c8904de0098e43004e009403c81371ca908ee0108e4b052208bc0038e41032e306472984c50222035c39f812715ae08d61208d9e8043008438c414f8b2e0032010cda7000e39040cb8c191ca613140098e430222009c012800d0b2e396c01080791caa0a5c09bc5e104c6057c2284021800e390408881971832394c26280d71b9a1cfa006c743001a105a009cc191ca6001c7208055022201dc0c78cbf1c9216bc72585a11b4e16440098e59098a11ec3778745026d004e0098e5b1832394c01084751caa18a44e34021846a393c2d78e4b0042007c1e88da7017a001c720818f00ee015408880d722ea42842d882fd073e0d7c11d814e8b6301dc65f8e49000e39040c785af1c96369c2d0859102221d9211ac5af046a392a2d7c0131cb6007c1e885a38522327a2d0c0071c820f440a380131cb6392c01085a105fa32fc72483031c9e16bc72c801f017a369c0c7811100ee01542d191752142035c1e8918b073e17841af85b68b5f007c05e87072315168e01080131cb63064729801f07a211d405e8e550bc2462a2d0ce4b004232fc7248c191ca6001c72082351c9e16844fc8d9f0e8e39122d0ce4b1b4e001c720818f00ee3064729811101ae0f4487584c509860c9e72c85b51cad08d60108cbf046a392211dc5110fad08d60038e41003e0f4405e80d31b3e370472240218476004e65f8e49000e390400980211c96369c1938303042f0a547274021851a004e1178c191ca611f465f8e490b2e001c720818f00ee0154088912d0dde42643a28327046a392c10b80211b3e004c0028417020e431a11ac0071c82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xab215bcaf90d150abe15782b70179012e200804b0305154e2988552958322340be486f8cbe198c43748ffa31e060a273c19d09ce2bd231dc86b0c75027615f809c826b06bc09a47998f3223fa3dac7990f69128e3cc84a285f31e6417c41eb8f3207aa383c7990e0d18763cc861c855b1e6415642938f320a4a2d1c7990b4502763cc809c94bf1e6452f48078f32201a0e6c79903990e263cc838885b71e6416d415b8f32056a2f7c7990bdd1e863cc87a085cb1e641724a998f322a6255ec79918892ad63cc90bc8d1b1e6434645938f32164a557c799185102f63cc80bc80571e640154aad8f324092137c40b048209ba435c0f901ea21aa444c3e711112a9e37585bc952f03e48364a898f32168c4a04a758bf21e4a51eca892271255e4ab841e94630fe43444a1f8cce174245ecaf105fe2c4a1a9c79906a5137626e88bc8eb317b4358459987de12da08bc759022d159e2b3859894030d245004a0384f6060a500c23905f5279e1a5820c8a8717ac2a1445988b21a223bec77d05ed257e35d8ce292831af41dc44c189823cf2111c091044523d64f38f32905b12ec33182f68ceb19fc34f445b89823cea022c3550cd641046b186630cba195c16e845b0f4201148df445b86aa45448208663106a116c50085010cea23d459d89a1128220b484848f5940214046b190410cc620d40ed88f5220a2d1a47aca010a022c7a33ac35522a24104331883508b641a450186730cea294c5188a3d12be322447a4a03a0fa28063be904093f3089c3a047f3852a1fca22dc34b20d205f40c1909f08b527864f08a0e91d31aac1dc4497892e2b1c2698ac0898719cc47444c18986131426090088987402c261900c93e3016423e90f68947128c250802a93bf29d456d8375154d26662088b4c923b097c48e88e09307048c0f3482f905e424c1954981833a0dac63e497f8192014c142847d218d241e0598490903b207448349638a622bfa485c0231a0d23f635e83b2816f31f43f580b70efe0b6a470c031018e04b403348d981aa124226ec4f51612137444c441b8836260217cc663093a127c3d082f8917b13d445a8afd09e62e3a442c4bf09823ce2438c071049121be1e785bc90b32d1432f89988fbf136424c853120d515ae04190db220107de2b58132825304a46db417582ea216449380f313e50136026858d0fbd07ae0f581f700551cae06582a90e56070240ec81d1215215642a8b6f01ea03cc4f848559156215407c8870903b0dd447e481785964472073c1c703ca039a3fdc8bd110a06d442947f38cae193c32e86631b651fbe0728d9c8fd703a40b347d7899e1f3667388e90d1119ee33d8a788e3b061c38e438383320e0a376c44f0dd90e960c383a4862700d418945b5834a16d2073c28701cd1f1e0c489de8eff110457441058afa0412137c57d04dd1dee23a91c88edb03546de475d8d7a258a3adc6bd0ab90a6e35d829a8013035400447538d422af23a1c0c116011cd625f8a0084bf05b412f47278bce2d9a392c19b2119016e0688bac808b016c022471f81b21f32346c4ff1305049609287ea89b7136c34643c3878636a238ec0c30eb5063e0c78b348e33009c08c438385160e0a383c19d21790ebe1d786b08de70a5c2f08cde80ff0314853807e8a731adc29c46ef8d1218e48b446238546181c31146ed8b7602c2371c4910dbb02cc2a346d989fa12e2361c117068e047230ec6bd211e0832305c56b1331177e4b883b88b7717e48bb45b78cd246ea2d9c495095d16c62fc8ce28b5f17cc81e45a58cd635022bbcbdd17c617fc5f0421398ea387a0f3c07500a603048f141e5838e015c133803900ea1c6c0f391090d961b1410980ef03c9098e2b9857704c516862f282970c35150e35e910684eb09d43f78aeb114a13845a54135820e04d229dcf751e3e049c7034539869a14de17a86570d3d13e668984b689cb1584897445b819a04f2227c5eb22ed002e2f4800a883725dc27284d912fd104e09d888c86b30d6457783e316450f460c481be875b04bc5f343a5825a280a1c8c6b707210e6e77f8eef1d6a37247688dc11dc50d760b08167033e149219ac35d066a03d407c886e866b22a407989ec81571af48bb40a189f21d4c39a873b0e22104c05580a1037d0c9e23d854d097e104c61684f886370dd455a431588ee153429c4313884e144c89084148623036c379430388ee432a035c06b13dd0ace0298281218d0ab61a784b90cc6127424f8352853717cc3fd42939a16080c099413581e604d2120c6b9044908ee5528f8a846b14fc0a9422f8bd647520b7c02904b6098414b840e807700ec061816f21920532112c6a12041088e2fc827c842f0b5c50f833504460eca10ac2df11c1083635e83b4840335442e841918ae615b42e8414f8be617e4246412b966e04aa051c2df014504de352913b073504ce2fb858e822309f41eb8536821f116c09e40a39a4e01b6451854680c3080417c405f88ce113a00fc0cb003d01760b9876880430c0c11590ad16bd0026148862b0589001e2f58ca8800b119c87940019982393400082810486392a000c009198201740008e4118be367c00380611c8e01b436b8713000a0e84722818911b204443af400598be367c0308e47038e001405f805d00da1b44862820f05fa008410880011c82017c84e820d031e) (ReplayFast.packedGroup 6 0x11cc044861282af1af424483490d5a074c274815708e513a64838489004e110461387ec84f331cc1ef834914c5050e1a48142844b464c10882811fc5050e3368279044a050a230c585118d0d4e4e183870697223419442d78b5209220a1c14305ae0d4c022850d0d7a16cc17d8a7b03da08e42a183b285af09e40a18a49069614e427e848884f309e417d42ad843e0b5a13cc5a505f60f7c15682790fd10f5620e846107a90ab615686750bbe2c7c0a180450cea177c26e82ad09d113762c584dc8ceb050c02282790a19177e35b86748b1713d42ef44e98742162c27447f388860d3a2a1c38920b1050e0a1866d0a86089635d82248fd307f42e847e78bda20f22a1c14306921f9c2a185b309191f9e5198a0106920ec442e83f0869708e418f4297852e096a18fc34d0fe5085e1a5831f0769050e1ef814306920bea0a1c3a105d6050c0fe82168f9b252c55183651765085e44c8a2c8287085c343814309b622641568a450fd10fc648390810921050e0a1834b042e1a1c1f88c4f055a09143f38ad714610fc611f8142852717d41f88d7e8287085c1a588a9189e1f340a184cf05251f361a58c4f0d0e0fe43e648a983fa085c44cc687055a174216bc2d70d060cac16b86831625225e582896316150c7e17b831f0279224e018802f00011fce35b83b88b17085c13c83490b151cce86b82fa8b671af4838458b8b661af45f88a7b0b66162c1e190428b171af413891070e66162c7138ff70bf6108c2358fee8e671af4399855707720ed411c915b05ea198c33089810f421b241ea846108991cce2c485fb07df0fbc3f945df8bbe13cc26c88b48bbf22fc2708b8e8b67011428683528acf0fd424444af838e07945e0435386a612e21c8c5f519c50cee3998b1c84f30e4453d86b7069a294c849421784f20cec25785b30692177c257850b0d7a23942e1856705ae1a0c10b821f1625159e26a8f330ace224c5aa81071499159e2b388aa9127224c08389e6912745bc53444af8b9212bc44b834d1466135430a87331e6e1ccc2e688931132041c2ec8af69133176451b48939126069c44844af895e225a2b3d16f119112be2e486150b9a0d3451984d50ace2264257916f173112be2e68495115245bc25788f8915317340838f370bfe45bc5e648999186243a2b3c34d0b9228cc26a8899122222a40838566922318543d18f36921f281445848c3a2de230a454c5c9140a2d3a2b3c567148d22662e48a051151225e44c8897121e2bec8a48aee91332e0c44c85cd22de2e5244cc94f170645242e6916f1189177e1a485de8b6716cc57e45df8bbe09d42838f8b11ae2f140d889508bbf141c2ef45b392222bc42d98898925b22d45c781b1125909e613c8a6493cf45bc5cb42799562279c1a5894104f22542558c34b12821af41a385030a6e08dc0a14a6594ca2ac458f85c3170a2b668b78bd495630d2c28283f911c9299635b834b14c723641dc4a53a10a074a516c4e9144123962bb88e484f30bec612827907b91fd641c8b9e89d32b642748be08b17162c2c487f505e913a62748bde915f0f9431fc4ad0c7e15fa3ecc34d0bbf1adc34f865705ed13a61a686b70bbd07c62748df6809330ec1fa85f5115e28b4024879903e21f62461c8c50ace230a102c3d708b9080e61d83f503e208143cc4061840601846b588af07f60b6a528c183011a35944aa84ff22e51fce3f982f6946b0464469496996ee2c846518aec91cb1854800486b8a1e354a31dc86b0c762392149c2ad0fd101868ad829302661984030483594ce298c532856714a51fce3318c7c8cf719cc33d45438d42150a3f7c3690fe50c7e18f87ee8567127441a410b81920aca070c0e10215070e06381c2913b064c528481387c2115a38fc0310e3d0c560c68314862304c418847038196324233bc0c90e05159e33b85668d131ae440940458692351402245a58472250226ac969023105de2f985a4811717e4045817689870f941f1889c855b170c15642f985f220d461142b7946a1352156c2ad05ae1a0c19b821f16260caa156c2b71562130c64e82ad008a1a2264ed0610d131a2451ac4df09d62d5a156c4c30d12137c2758a35055a2d5a558c2b70d1e137c27b88b6951f07ec17d4a35956228d426f84f1159a2a3a644c47103051e863d082fa98fb02e416d434f869e297a1a9c3490cc6127c24e835298f7130c3454c758a5e153a087c355021d31ce1a4861c98bf046424f84b883430d3c42e4143869e279c39781a10285316615a8ad6988b05540154c3d8a2a2472373c0e10dcd14a60ae8c290a52198c4514c2982ba14aa612c98105ed308e17d81fb14bd2cf61f08b3c96cf127c5b34c19870e0ec25d6c2b512812dbe2fb903c96cf07fc0f7802a96bf25041da8aaf0ab90e4e089839306512d2e7138ef9025a3e2a242c485017909be352826e966f006404b4b358052096a589cb13065d2c8e556866484c70a541314b1385ae0c5c17b4b0989722ab41fb84bc9603151c0cf852a95f313dc57f4aeb834a02f2574c38707690dfe1c3833d06fd2b6e1aa850e95af0d544a0468d86aa1a322b2c1210ac92b1e048817e952b0ad454a883c94f70d248a84a2b856e2c7a26ac4d515e5187630e875a8c27184c05e431b958e28ac563831b14f52b1e540837514752a9e5538ca88803075c13042ad89fe)) (q (ReplayFast.packedGroup 6 0x457c5ec4573884635ca2a1c74f02fd14e6335836e8a6f0f9c1f18af289df0b7c5b6837089d3188422b85fd1399138e27484e309be226a274caf9116d0cfe19f83b889ab170c1c544a394b6128c58544a9966e060a1a5c2df070e18141a544018d061814818886f0801128e26f8b9088e317a435086692079118615a8d2a88b31af42ae83b1034a1522223c5951865110e14183a30e550c6e548831b08222a821f8c4450b410fbe5bc8b5308222bba1efcb2500fa261a1eac573154d0126480804886eb0354245436591662c7a1b1cb5516f610445784351822a22f214bc219043a096a04dc29720d2026a1a7cb5b16a200021a6c9a922da26821a5c34b06e10d263de88f70a4d0cee0698248866f120428242ff90e202f217cc4df17110bd627a868e852f0cdc04d835105ea31ec17c829715550bee59e8b14817702ec12e42f9808a31ec04d835115b90bd604d823d1ad108d611a80bc85bb035414682c485b3407c56e42d189da2e12167c88b1112224214bcacd14f10a4e31b872e83fb207418d8a9113322a820fdc11d0279026e17b809b184505be63d8a788137026c8a8801d02de36140c141f5896612a425641ed95362b3c1ba8a60834302d430d416785220b120abc629091102de5c187a31701026e04d81a122a202da08ac2f906922dca05bc1150b9e172c08a80b70902011404d80b702ce07b451583fd072e07d463d81570f6607ec17c8d610cda0bd43318657080107d605b81150cda09020f6c5c70229055e63d87b305a1045604d8a8f022a055c0fe8293069d055e04d80b7022a0d340b3804503da07d4281815703b60a5c1678b0d161e281458842cf906a2b4c5668a9e852f39dc2c2858116360f942b08b7683eb011463d857713622f8c49e8adc83db1724022809b022a07b463d80b70f660b440b38c7b14560bec0ed8e770fea2dfa0f6ca8f0fe615cc17d81ed052d04566a2809b016e2a3c08a82cf0a06055c0f682d90d6a19b46c981f50bf50b66022895314d6250c54f8365175d0b3e08a8bd5223229aa0fdc1db1cee16142e2896883eb0b3c1a74115822a07ec05b81f502ae076c16e41fb813602dc28181f5822a17420b3c4ff0ef904560b3877d0b9228ac17d81db022a07d427582ff0b0907d652791191709059e04d80b70a0628ac27f84cf05f6076c08ac11505f2161205bc1670b9e059c2e68363016e2f4c2e4862104f22f4205bc363016e059c02282d90b9218541cb82fb03b607ec0fa854107aa0c6c44b833b20210f568448b7d22de2f621b1c09b05b20d361a682fa85bb161484485e285b30fbc0b342d1953a29a416882d8859f009c22384a3059d07d63bf8a5e82cf0bec0f6826102ce1a842214167808a0bec0fe8a2b016e07ec0f68c7b06c6122417b87b3058e0b740fa816686c70bec04d8489069b07ec0f687f3052e15e452f42978bd60a5c2f2434987c20f9459d42f987c60f9459241f585f22b640fa42d986c62a7208ac6ef115e2c9a05bc045072e026c17d82f70cc60b7405b896d0f661e84159811512621fac10b85411ec63c0474d817112a10456159834910360b3a05bc7d70ef9026e1f8885d016e026c17b8657022a0ab635a869e822b011408a80b7072e136c63d87b31fd1059e1b18a8a816f454402284cf022a0e5c04d866d05f60bdc0ed81ed03fa07ec32e82dd0056059c35a85cf0232172446984d705b20ab41a680b707ae0c1c2c284711cce213a1a6c11911a6135c35a86610cba198c2678397055a0f5418342ad8cc624c41a682ad0bf6364a1a6c7eb1192399c457884c84271a845144167822a142a0abc6b50a6d04563be809b008a133c27e82fb05ee20b40ed81fd05ba0f5c08c83970d1e1ecc10984608137454442e809b07be0bec17b823f03f60b7402283970472089c0ab811504ea0d3208ac83b022a02cc049816687bf026c2834167872e135c73388568137217404d80450b9e0bdc32e82c705ba059c08c83de888719b4602416798f6135c1b1887c8137217417d823f05f607b40fd8a5f004e2ab402284430566234c04d81671ada201c16744438e32297a1f8c0d30e650b661cb82d88443088416dc0b509210b6618d8213113505be16c816f05b50fbe2e7848887bf0bdc32b866310ba19b44698733016a1e021a6c51911ea21d21a4c02705590c7e05d80b30589059e26b839702ce219c7338849203e214a17cc77f00550ab622382ce846f150411b427b8a82116411b42798bfe2f3211bcfff042f2f145dc8531174907d63e68a7083a716b412441b98d4622e20a1c4ef130e13b44324089804e100a022c089008a091418f4045869202240228941046e0bea022c045069202240a18a3305f60bdc11b82dd0762060c6ce8141231d02260a1808903720d3435b821703a60be42838941041a28cc42e917d02f9074e0a181b90d6e0d3417b865d220e2a3c501831e837302240a1866d0692011435e8941041a085c285882d20d2060c0be8a8f22fe40f41f7827a808b1414022850c81131f6404483490372163417d41b983720f7c0e9889911ad074e1ef83490372174415684d50255055e08c812a811331cc044834907be12242fa81fd1afd02260dc83df04f217441a48143055a308c26a84bd0d7a0fe4244890702ae089c0fa8089016222641f888f5149a29a452b8839145502263568443081e) (ReplayFast.packedGroup 6 0xb04557820d09210d4e1228e2b0b2e08b4703433f8a22150217fc09d05fd0aee04d86a101561af419f82bb071e02721a4c7b312b10c96194822d06520cf41924329867a3062192c3530726027218ec1a515690c3e35a896e85eb1a2c3398afe85c714f427742c38d1619c458b42ad81b223ea155c59708fa466a14bc05900f211d487d427b85021ca2131ce251c5214546f1423b83c208ea130c3970079096e35e85168477026c4dc4237856e2572098c36b05d104be0988c328253433c39d84c508f623ac41541258fee236c0948125025e373a094c8db025236ea117c885098108763528397007a10bc2ea831b0df5058e58a853715c9022600c8088817702ec0b1836683ff1a0415641ef87860c120f2c05300b2388a0e8c47f08fa3fe20b4c2f5009d02e614081e48147226c4678411116d013e02780ab017205a42e484dd046e3be46bd885511fe172426e82371aa60e446bd8ef910aa028c34182e10b8e17246a984890d7e40b40e8882314e6264c20041d19f4a2d2c1ff41698172013c05581d109ba05a411b41d18d021e0434f86ad097209d477c81d1231e091411f8183111e09f442241d1897209d477c84cd03a22b0411780a306523f54147834883a309d413140b98a1a172405c804f0156143428387810d020b8433384bb008e01cc34b80b3061e2fe416f89170fba0f1c2bd821315c102e60e880ab009e14343c0868105c2173c333850709120acc05c802b07d207fc1298bf909210746055850d0d020b8402787810b9e141c24482b301720744015824907d20a3c06a82c4809f013c343850d09ea087c2e88d531809013e02785cf09ba143411b821f02d310747fb8d7b06c63be43ca88cd0822286a027c169091202ac11682270446013c28382750475013e1138233043207bc309804e83df087c15985d10d02199c10c83f7155a00ac25c81ef03fd05a60558233045a089c0b4850704ea3e947ea821d045f2b04799838703123e2a10ecb4b1df23e2c3fd886d108a1d3c15287a282d305a42448219155a087c2e883f7097a1a5c2c5860482d305a4244821f0ba2245c10c82b30af617442f584b90d2e338a0b4c169091107fe17182c283df1a5c2c541698432087c2e886810cd60acc0b4857b0cca02e42f74169843e17442c58697052d02ae08b84d5067a045c334821d072205a42e680ab0a161872055c33d022e19a410e839102d202ac2d982aa82d3173419e850d09ba170c2e58489046e23942b6822e81570cf408b821d04b6173413085c30b9605a4055895104f607bc0ff858d0f3109ee19e85c30b9605a404c82490cd20e4425d8589075e0ca444683dc843b08cc10e425b8b9a14342c085cb0911087608b85cd067a09ec28584db1df21a3c2e684db0a16087410c833d10aa18742e584cd1856096c24482b503f2088a13dc21f07160cf408b827b04c2087c18e8d1d02d10c7619e811704f6098410c822d0a720c741928669044e30ec04c804f0b0e0fec591404f809e1e6229cc33d022e23f413dc21f0b9a0cf428684dd1af609ea0f2c1e50e5113362a08fff099a278407b8b630aa22daa1ffcb8710c90e4632a877e871b0e2c2bb43879e66389c17e812b1df20ffc06c90f8822f0e1c08b838f071a0e4415f80bc87230cf44a04387822e0aee35e91788553009400c820684033ed423d8fba822f0aec26e850d067a0e8417e8117231e3a5c100838d070e3e2c06185390b221a0c10f82e11f72096c13282b51faa0a0415441b7850206da100c33d0722080208bc2bb09ba143419e81170a7334742e8426382ea3be208bc33d1aa60bf4341821f06fe0b841c8838f20b2098c15a81170f550e4619e868305c20dfc1d882b511290aee19e86b705760e341c7907101790aae15584ba8697292424442bb867a1f0a084c65f02122ab2130c5f703f219a454a916320790736340878482d31af4574820d0b9a14e40b4857705760e42055c5f507ea02ac46e826107ea002c0ff81cc815719ac05585eb06951f361fa8c3b11ba07fc3cc45818b0221645b38b44852f0a5c25c47c38d6e0ed23dec943142e03e45ba4493892625523d9c98701f2237a3c2c6b50f091e8e457888083eb0f940fa47a191be03cc43247958f86275a0d8c8ab16d206c4492430f87d20c3a29cc5390d7a2ba42c58168852f1a8414b8780846b0e3c1da41698d7a2504106907105620e3c11a81688f1322dc44d883911591e0634086670eff197c33187948efb0b3c8af47598dd62fd4239474f83c20a944e247338a6e25f20b3c1a102cd1cae127802a845f34bc1178a930dba067c3da471986ca2f72377d16d0b0a457c51081e11349074633580b903a10fc62f583f08ceb27cc31bc8af13b1184e04787988b8b1a843ac408d811a060a037c06f0b89178e122823f04450aa666882a88b8b023c1fb804e85c3009417082190fb916965468fe68ae744ec1cf44b1a16a0ed2254c5731b011196232817c883f08341218b18846b126c11a416982fa12a40b443e789aa2e620a4c4d5029201445cc41498962026c0a4861707ce169420f80f9164d16964ed913113b90f9e47389571229052630b83d70292185c1f38788896312c430b44c3913e229c1f08890859f130c167459986aa13fc3ae82930b2b034c246458b8cd6084a2c0c49d0b31074604d81d08077061c01d4579a2da))) (q (q (ReplayFast.packedGroup 6 0x38c8c4904d08923ecc7da83bb1eea12ac2108326870f118c290819f070e426c00e80970bda15642a240479f723b7403d80371eea030c0b980471f7616cc7ad8521206e3ecc25583c91e3e15942a58aa88793060c1e445b39eea011c7dd8edd02e63ee42c681a30b161bd42d9458b8e2216d2023c42f0d523b747dc80e3018606340b9854d037e011c3888fb321ea162a354ce070182019e0338fb688b73b740cd845b1ee9019e7dc8e070102019c2458edd0062038c229846308be3a147d984270dc213ba033cfb91dba381c01880e300ce1b4439d86a91f66162e39a858a8de71bf403446a99c0e343468786a90d723002354c081091a3b74229846d1d0a1aa4370c1731ee91aa60608edd0062038c7ab467197ea3ed232ccfa104ce3eac76e803701c618d412284891c0e114c0608f568bab0f1465c904c8af7171c7ec45518aa23dd21c2c45f01323dd20c7cedd01c63c7c0c48187031e114c53b837d0db6152c39091670ef63ed4380820b8b8e10720c7cf1f030e062476e80e304163ecc22a837d0a96063a105cf1f06022fd40a08fb513d626da0c7c0810915061e0c48edd0186038c040897904161be42a5910914ee114c245403b88a610bc22f84630baa3ecc74286df0dc2442403a80c30dea4364389803b1eb61bac0c3403b81863b740b9855101c6036c38e803b190a129c562818f1e3e04e42834187830e067c2908384840325e478f41879f6a016476e80e301023eec100818d038245d4402827f1e3e066c05e40999f6a02046868d0f030e026470389eb091a122c7dd857b1d0a010c20580968133061c7da8edd01c6020403180c708021b4436b87130c7605ac0b98e85012a27a402d8099003a14848aa844b1f7604a478f8253191918ee040848b0aa3038c2a58557037e06347dd41879f6a3b740718f5b01b605b40c385511c0e00c4063863b0e221c3c88f90a100d205342c991548c773ed42a88e07018e3b747ad818702da038c04081bf0a96122a2a8cf5b010227ac2458fbb0aa23a14021817d012916ce76e816d01b6038c7dc85b317ce381c309c0471f65175676e845308c629dc74245b5810216d455e8faa8b6b061c04080bd01c6160414a8fb0808f0f140238dae8b673b7406383111f662fd481b8fb50a2210941d2458d830e3b7406d8f1f0b1a381c063871f06221c147d9814d0b27144481b458d899e050478f8edd01b6038c1808fb317ce1bc48678b5d0b171bac7da4581819632622bdc54b1eea01d423d80591dba038c040818d018605cc5f781bf04fe1c4405e90d903363c7c26288048aa33b7401b807508f601642a580e301b6064c0b88f7501861c746088bef0e1e099413f90a1029a10dc288835f166a1122221cedd01b611ec07184bf113a144481b8fb307ff1cd439e8be68383131405f888d1e3d017604085931f763b740718f750e0e032c0c68f5b02da14540df8ae304bd001676e80e3010201741d184431d0a0704132800507fe1c3205fc4bf098a02fc7dc453b8272307229cc035082914de02d8e8489f71e9c6e544f59f7a0a147d544ef8e86030462544cd9a1a343c60244c184fe02f223ecc2d09f50486133844681c73dd40718f1f02423b72071c11f111a038c703811f08c3020455c8edd01023d6c0b690d7231e3e8474282451f561da46388fb088b70e947ad43ff9f6e01e4381420b82e6310c4bc40bf82723c7a040c0d101a63a1470383ff010230ca00bc427084a3ecc00b8fb481033dd4040845b0dae1c4c36991090da202141ff8f7501a23a1406a8fab017e02d476e81730416262c0de8fa104ca0e8c86e81cf1f620d7c84b84371eb502061ff80811f7a034c7038f7501a23a1406a8fab017e133c2308edd0dae1c4c36991090da2014c0b9820b131606fc0de8fa104ca0a84379854f00263eda230c18d03163eec2da8fb087ff034c70380e31ee902060698e0701a23a140178f75017e0ffc26091550102038c034408189823ed423e84611f7603547d5828501a6381c02980d11d0a01d47ba80bf0da2020405281871eb513062308fbb07fe3ecc06a8fab050a034c703805301a23a140178f7509821bac7db847908aa1d8c7ad8081186511861ff80d51f560a140698e0700a60344742802f00ea3dd405f847f031a32b488f846122aa1f3c260c0d30166047c60e853a88c3381c7ba874301c704b476e40818da6442436883ff1f6603547d5828501a6381c02980d11d0a00bc03a8f75017e118438180a51f62062478f80e3010211547db852106da1c92040c08102d6438a230c0b3016a11f423c8fb51f6e460c290815b208d0ffe06a8fab050a034c703805301a23a1401780751eea02fc5fa8fb508fa0ffc7dc8425082a1b44052845b830e06247ad8f1f01a6051444643ff97ea3ed423e80d51f56034c703805301a23a147ba83ff195a447c200c8e11db90ffe7ba818d1f76155c36e4391914a06d442641818f6206020fcc63b1116243407989ca80bf17dc32d86a10ca2196432e86a30b86172c0fc8615072204dc01e805f04fa09141218270826f197432886a508c234ac09b8397219a090c8a243e98d4a1f6c83d43c7867a41fa1e1c45f206e122481483fc8727031c5f743918cd2163c3548664871f31ec42a438b8b1a0ff2117c22f08b50e1e290844886d700bc06083030fc602021b1c355057e) (ReplayFast.packedGroup 6 0x14541d680159b8e097a003c0051f660024297803b1f6e3b74040827f002a001c70380311f6a410c20e83cd017a01747dc8017231a1724255819b1eb614b428a846916c101760038e07002a02040188fb520860074039827f017a00ec7db8d0d1a1e04e402e8f5b031e06747428fb105060a2c7d58fbd09f61db202ec0071c0e002400a808100623ed4821801d00e604e478f809f00763edc0028fb3077e3b74071816d0a2a038412f874d010a0c0c38684530c7500c600481c1098a02fc189400780c6001401d80811a1a343c02e9155083a00c42d3848d0b563ef400383cf05161fbc7d8405d800a018c050809f04fe3b747d9803f0012038c04080690dae1c4c02e8fb520860f3405e8099027a02942a884bb02d6026c0fc40a589160acc283405d81c63b7401f809f00d21b4413f803b1f6e11dc65381290b223c7c02e8fab014a18ac30d40a59f7a181c0188b1c813300ec7db819b1416116a00ac09f1dba00147d9803f00763edc07180151e3e026470380a51f6a455437940a584fe020420e90fd1f62169c1458fbc8143381c7d98edd01c63ee40a284ab084e12f44454099802a3c7c050805d81020a0c0524015814e09fc01d8fb7000a3ecc1df8edd007e002423b818d00f2038c06c8979002a1be462980991c0e061c74281931f5600c402e41938086071401d8fb704e6439412e84530ba610f202ec03b1f6e020414182851f623ef402e854b0921026682286d7080100c631a862909e900160028f1f1dba0024018897921b21c4404c80e30326027c1e8854b0102061c742846d0915064e00480051e3e00c476e80d900763edc23b818d00f2038c39f8819018e0532018c4c50ce100160028e0703263d6c0cd80c71dba00c401d8fb7001211dc0c6807901c6020426087ce8327381c76e803b1f6e30f400440058ce2002418081391f72153404c803b1f6e11dc0c6807901c6020402c823f048a3e847d580cb000a2fbc052cfb1050a30847de40999dba05ac0b98536801300ec7db800908ea3ed423c80d71f79005e76e8fb9095600ec7db80e31e3e050406c918f07963a12004c1931f7a02647dc8009002e381c7dd8081014a3ecc180814103461ed2052c1931f7a02647dc80090842035c7da400983263ef41938fb1031602647dc8fbb00763edc03c8edd010202947038031018e10541f586d30dae0a0c88487131f561ed4004819f1d0a3d6c139816d06221d2c7d940a5864e3ec41e281bd014a0a0c05041bd813201647da8fb91dba2fd48218fb3231a12ac3f240a59f76064c7de83271f62062c01d8fb700f23b740409175225a0294884872d0e1a00247428043037a05ac0b680931eb609940cf80bd05220d847d541bd831600ec7db8079014a1c340718581014100260c58edd01c605cc4c58581037a09947d583a10011064e1938fb1031602647dc803b1f6e01e476e80e30bfa0a2c1c38fb307923a1401b80c302e6064c1f58bf51f6a01641e089f1196e0d4c38685811f550fae02983ea83270e1c7d980991f720ffc0c98e0687ff0f247428edd02e6030c1c38fb3064e3ec4145818b00763edc03c80e317ea3ed402c917517de44242a5823f0cb2262a1f5d08708290f261c38fb31f7602046868d0f0e9611b40a7855909150e1e1938fb10516062c04c8fb900763edc03c8edd07ae12ac1c28e07070e01647da83c9097a1f921e4c3d707910f2e22a8da0870f00ec7db807901323ee41938fb103160a2c1c28e0707ae0e1c2108fb507933ec404c8fb9048a12f47d583b1083a0e8c2e48496870f00ec7db807901323ee41938fb103160a2c1c28e07070e0f1606580a0870f00ec7db807903160a2c1c28e07077e3b74255803f01c643ec65b87390e1a0fac22984551d0a010c366816b0b0243947d5438580a6109c06390870a710c9e7dd80810639064e212867081333eec2ab80678102133424840479602150201dc6eb03263a147ba8edd02e6019c7d9803f008e038c04c84530076381c8aa84ee8327118c0c9431388c23c7a126c40b0199064e7ba80470dd602620a9c51108a1053670380a1848a3eaa033c0470dd60e12023c0471d0a019c021824d01423ecc23385d481430c4c0b5824d079602847ad81531f76064c76e80db008e3a147dc80e317ce1bc4042814d0a22118c2244313808e3a14033804301020c4a126c0471d0a019c0218081049a0c4e2318094849b054c7dd8fb91f6a019c76e80a11eb6036c071816b07fe184a033c1531f7602847ad80471d0a3ee421780811a1a343c703806701923eac23186eb1f6a1094126816b088618bc247424d897e3b74071805b02923ecc255847d0e69054e0238e8508c63b740a98fb301423d6c0238e851f72093400e80430892381c2888427074a3dd2126c1531f66011c7428081012a05ac7ba8edd1f7202847ad80db01c62f9c37a858b034616320a9c0a1008e3a14040817d196902860238e85085e02046868d0f08c60e1c7dd80a102d61b347038067018e3dd2050c3270a46343c6868081008e3a141c38fbb08c63ee405081530d9a016c7ba8e0706263eca050c081017a343c6868081008e3a141c38fbb08c63ee42178f750142112c1268e07018e019a126c24d019902862a68edd01c60eec1e283cb1f663ed42558421097e0282193cd0f1a1a02040238e85070e3eec2318fb91dba)) (q (ReplayFast.packedGroup 6 0xbd43c3878f0ffe1adc352840519c50bd617a882685ef1f143e842f580ba140403b8079198a2b143fe42e78586208440a849900ee01e428e42c39086026c20286a30f25023624f849d04a2023401542978cd60fe4435429189fa317c20e8f468383070450742618d4a0982136c919156e06d4599424d9fa23f9c1d18f888477319463386b0844b1e844ac42158cf62e92103c8370971081624d854880bb0d5c02e41f580ae2c0a021c847008623cc07b88e2838b0c1481d918c80bb173c04d85cd038a017435b89ff13b210440fa869f0ca6177c50b8205141e13646518a0513ca28841f889e10a82107480c420580ba285c4ff8205107227ca0fac09b1446017602e81f483f311ac24441f58b9a419c0fa83d7038a457c53541f580ba1adc8338a59038a1a7c32a85df147610440fa84d3096e293a0fac41d1fed017602e9116838b173435b869f0caa071410381f90bbe07d483f89a683eb2e745e68bbf162e078426c81f5096e2df2103c20707ae07e42ef85cd179a47144d342078d6e41fa0e2c6b70d3e195436c85df040e07142e78b78838b173c10381f900ba177c5cd84950f1e232c0e28b3f0b9a09b45e441c58bbe419c53681f90d6e1a7c33781c517ae17340548bc8840f173430f81f900ba177c5ce8b7d179a12543c788cf040e158c5ec81c504da2d020e2c1c50d6e419c149869f0ca6177c1f8824508b1081e2bf83e5162d081635b869f0403195436c41f98136177c50e41c58d6e157202ec6b70d3e195c17b805d0bbe07144e8805d0d6e1a7c32b82f70bbe07e40e289ed0402134c2e688af142107160e281f900ba177c46780f716f9080602e86b70d3e19542ef820109722d3a100c6b70d3e195c17b85df00ba27dc07b81c51161017635b820100ba1a7c32a84b916ad080635b85cf00ba1a7c32986550bbe187410084b916d62bcc5c18a0517021f7c1f88b628403173c30e848880bb129c10080f70b9a071402e42018d6e1a7c32b82f713fe17344ec8839142d07e635b869f0397195425c41c58d6e2fc40a2405180a2135415b84cf174213445cc41c1a0ea2a6a0dec54f099e060c25e807b0409066e1c8888082db44e40b69074832700a42078a08831f063423f801e809f1a0434383450b9a013c353869e81b717b406d418789e613b45b541318d460fa2074c0e9026106060e38224829f00cc3e7414d81c22c52094cc4506cd03862e680e081c70bd458f40e1963e170c16140dba2d20f8c2af84e8817f078431940af856a0ca2053c86512b203dc4c340818102259a052c4530291028604d8872813f25644c383490ea1026688691b907c22bfa04ac56f0b1d01a63188068810308ec53440698d4617c4040844500d2025435880990c9e0d9c12a88a30909026635181ca812b1a8c29086b10cda008a040c5f10d461ac43268525185212042a3406980d20202048cadd178a06d44a84069857201a422085f103d601ce048827c80d301a417388a300e501a603480808123023c39540818a5201ce125848480d3094c04d802280cf1afc671405d8f122322021c0f501e626d201fc0d1013100ee3348b6e8063051c4a640178122060200ac029003a081a004c9b31c55001e08f8274800b3dd400b8007000a3ecc004818d00763edc76e80e3008601a400a8e850186115453b809f0dbe1b6c884853121b2004c033897900a63ed478f8e07033614ea00ac043002e001c0028009031a00ec7db8edd002a3ed402e8297006243640399154802b00542538081002d00c60038edd000a3ecc01f8009031a00ec7db80e300ba0a5c87a911f006101a600a84a7002e001c01d8fb7000a3ecc1df8edd007e002423b818d01c6028474280811f6a017414b806721ea447c629843b07c200c603489ef0062381a040c0811a1a343c04a40a1877e115453b87e308750256821801d012a0266237814f1b0902566e586b109221acc2824067800e00ec7db800908ee063403c805900ba45d2021c01500763edc0028fb3077e002476e8f5b0a2a097c38580af0606114c22a83e11d0a0e94703817d0d99005676e80051f6600fc004803b1f6e038c0218f5b01b605b428a801501fd010e00b80051f6600240c6803b1f6e3b740718d0d1a1e019c2a5809f1d0a025406380cb1c0e3eac02184fa812b038c76e803b1f6e00240c680051f66019c2a5809f1d0a005c04a8f1f0d9e026204fc45506f902662a580071dba00147d9803f00763edc0048477031a14bc03c80e31c0e014c1c990fb02d6447c40080690a4a45542509042812b005c033855b0a96001c76e80051f6600fc01d8fb7001211dc0c6807901c6020468680d90aca0f2c39f816b1d0a13147da9043004e00741e6835d012a16ec04940738d9e0704100405d818e032c0a64017800e00ec7db80051f66002423b818d00f234346878fb9070a381c00b8c050e01005e7dc80051f6600ec7db8edd0956002402e8f5b00f211dc0c68007070a381c00b80730a22200425e816b0a9a038c0408d0d1a1e18746028245091a3eac4cd80cb17de20243e982a50f5101ce7dc8edd00763edc00480051f6601747ad807908ee063400383851c0e0efc0408d0d1a1e005c04c83150eae314c0394099833614bc01d8d0d1a1e12fc84f8fb5208610741e690b10a4a0852039c43b08a61154245848d049a3a1202ec0db02da) (q (ReplayFast.packedGroup 6 0x1d641398163208619a433680150125058e1218d4b002e108c1218063032618d443485a315ea114c0b18447051b35242368c3884bb199c4ba41938472099412e8245051a410c00e809317ca361406b819281270a345fa82b72086007406a86670cd61abc1218635181a23643ac80930586047c26d8972858705ac2a58ccf03860e8416e42b7806a00cc67c428d848a0ada12ec26500f6091415b828d0d5e1d6482186eb0e9210740148af50e4e097215bc28d0d56199c33580d5048618d416288690eda2d7c1da850b21fa04f2150cd57098a323a148c243048a300a13cc9bf114d058e66786ab0d5e300c096823a829b323c6018127199d038e5e885ff17a503865e382791791037e23c81e681572fec6078597183d01ae04d80aa802f0a4458b814d002e2c6c07185cf034e2c7200bc2a104a6026c4ec80e1162a0a8454082cb22be0f5c06f801700d6058a06fc09b13b2038c48980df2216226c4ca8af28543038458a82a101362762155c6a5060d0a8649b897685231724071428b868a05a213fc4eb04fd0a1e4d689df10c109461b18cee8213047c51a409587e6025202fc24f021100ee02f803a82931a3c15b809b0d1619cc4ff8287132213543478051099e138c2518a510292094458442878d1619cc3c683e684ff13c45b5414b837e052a135c64b0cd21d02022c045072509a602282aa829f01140a7425f808a25fa115c045125d042e022810a803f011400f4229808a1f3a108c045217507d602291cc8007011400141e9808a466a0eec045192506fe02286c4831f01148ba4165808a43ea0abc0452259040602286c681ff01143b240fd808a1d7a078c8d3027a235a06fc91301e641d41298a8081bb0fdc55640db89fa0172042c5970c4101ae04684ba806f2c140428bb901ba02145dc80db006e01ac5b183d71329036e06d8bb9010b021434740db81b62d8c01b80dd8b9a2eba06dc0db01ba0d5c2e48d1d17622edc502834b1769037627e80dc81b72b2c06f84fd17562b2c06d88ba81bf22ec06e8bab01b706ec06d40dd8b921e7c5c48bb1082222ec0428a5d020e0a4206dcbab0aaa02160428baf05f22a1a042c085117613845c44085810a0be45dc8347175613645c44085810a133c2e4803717622d8c056c8a122bd021663d8bb880d701ac30b8bb880d717248af8bb0806f00dc5dc9131171100de2e780370136281a01bcbb7160a0f942c281db03c2265c0358037166245bc06d8bb480d724d4499403792e2088a009c66b0cce142a008c5a70ba1003e096800f008a055c0c7818d02e6030c47086d70e2606fc2a586d3221229dc22985130a3e00dc21c86d103ce0a841d38085045607d4035824304d5003e47086d3221206340b980c30dae1c4c0df8a770a3e00dc21c801102ae063c2a584530a26428c36890c5219e014c056853508ee14cc4bc8813123a03fc080800f04be037400982110b2205941ba8f5d08263f8a06ec05302e6147c0c680370872238436886d32146442453b80c30dae1c4c0df801108ee204c080825f02ae063c2a5845300d70dd47eb401386ea09aa008c045031e06340b980c311c21b5c38981bf0da6442453b85130d96428c36890c50a3e00dc21c801301fa0404008800f01b2037c06e84ad129211540f480f1074e0a842ed87cf08f614d4035830d061619e4108406ba18a083c03540f1990209a2035c06b0b3e18e42ce406b8ad21a3c33e8644802706340b980c311c21b5c389806b02ae063c369910914ee144c85187170da2147c01b843900a6097c1d380850456004c8a3826903ba03c2009c45700260a1c1358f2504fe08a47e5427f8276226a135cf5d1fc63cac1358fae81e309fc00880f107d909fe022827f01fd097e02280c302e600dc13382a104be0bb400980f1059a115c13fc3db0d81097e07f810101ba0bb2115c18d02e6030c47086d70e2606fc36890cf006e10e44bc822b0a6a0dec0f34085808a06340b980c311c21b5c38981bf0da2021401b8439086e097c1bb85330f9d055e0c681730186238436b8713037e152c369910914ee114c0ab426b863204ec41d418f808a06340b988e1006e10e488f805308fe063c13f81e680d706340b980c311c21b5c38981bf0a3e00dc21c826b054201ac13fc28b074d01ae13288e1054202b43688721018600dc13f8fd7074e0a1c00286050ba617842dc8fd31fa201ac1e08531087d09fe13f83a104ca035431a82c484d701140c681730186238436b8713037e00dc3e7853515fd05e60dd8b6a82cb11dc23d8f4d1fb23d2a098cc310b0501de4f188ef00fa2562022c0450d1619cc40f4075865e0a64196404580ee04c402287e119a620cc175884300ea059417a413180ea1e9203bc09b0f9501d6421804500ee1f843d780750b9e09ac41f407982a22b1a03bcd6519b61fe2022c2c310860174281804500ee23fc17380790ea60bd435187150dca209409840778586210c022817902ca01dc398879280ef059417b805d008a140c26786bd00ee29d4188830280ef01dc03a8cf70f2105960b287148623199c2028d930132348c3c3409981ee0262181c07700ea33dc3cb41798586210c02e850309fa011403b80750f721e0c0bc879a85ef011413282e785ce0bd6202830685cf192438a42c385ce0b0c421809b05ea01e4562881e85eb20443dd82f70f76) (ReplayFast.packedGroup 6 0x43641048c95098a049c4028c6c805f00cc00980030106328401782091b2900be0498d3f002e004c00186690cd6109c2128d751b060ff4236804d08a61204624802f1a05020e67081270312024c69f86291b360a140648017010635d401a84230452360c23c857b1b19020e0498d3f050a19a433583fd08be11b46c680df189100ce00980030cd219ac00b8033193612041fe8d490846082c6a540338d56199c2ae8145052d00be0c3812080271aac333866b0026306c0178bed0cce19ac2828033181e13140418c028067005c2678407085500be333866b005e00cc2858c168107303c23d805901262ffc00186690cd612041fe8bf3181606341de8629183e007c87a8417046202aa019c6670cd6136a017cc030d56199c335813b0027305c2ae83f8801f235407b8b82801b19ac33483fd0d5e23c43ac4003801a00bc04986690d56199c00b80030ba216440078bff182e2fdc0098c0b0842303c2d68bfb04fe12bc5f280d1052a2bac2ae401397ee305c0498bff0cd219ac35783fd08da114c13e8be5035a020c24186df1752449405e8bcb05322fea007c6690cce00bc00185d10b22005c00781dd0cd2199c01780030ba216440078bf5002e003400186690cce00bc2e88591001e169c2d68013084e0b0c68a8bcb218a1b4415b401380a6024c69e8d971a3e03241428181095e449462380d1184e362c23c8165030a2ad2007c017012619a433582c502860b42001c6690cce174400180bb0a5e0034007802f0126164400988e9049233c46678d2903a6356c61b82990066031c0c6828503a20f640a682288027024c1188209002633b46658d431a12322c23f8bcf01f9004e02980c90026330c6828ce91906063423f801f03d2049c4844013802611fc23b8d251b2212bc6138c4c802703240098cc718fe065c0fa4013819206340fa8d25190e0a1407e400381760034007802f01262acc16b8ab3053a164404986670cd619b400885a90a0a04bc001813b21fa1194068838f18c20b3462d40039566164414e80930026047c56b8397073a0d7c1b68185138e04f40018cfb19ae345c6be84770455000e064847b0006320c0fa8c86800711ec26280031a361b9c655413d812634d46458caf0dce34e2097c343002502ee006800f005e04bc09e80ba8317155c282413d852a0032097c02f0126199c33582fd186e09241a183170a1e155c69f8ce11a421d1c65040bb812619a433380bb025e340c69f8ce10ba208c42c88d211796431436888e118ed04be333866b034a155c56d839c8177024c4748d57004306941ce400f97e6326c2ab8c1b001e063433486670ba216440178bf701262ffc5fd84af04562f9423b8c2718250036097800d005e2fdc603809317fe06a42c88bf30316003c5fd84af04562f940688c270922304c2ab84771835003e1188c02801b003c09781a90b2202ec64d854b0aae003409e8012801b024c35583b70c8e193c118833314fa047c0c9802101922d2436886d7218a1c4c5e58d21198e34440cc800c8043024c6968ccb1a12008464540bb8cce04bc335850b002e003c019812f035200bc049864f023e14f409d824903a60b5c10d80bb1a96108c6af8d311af233540c5825e81771aac04983b30cce00bc334864b0c9e19ac357864d07ae0ff4044845f08da060c65885e504fa149463d80bb050e0b641a6400f825e06a401780930cd219ac6768cf50506005c16e8cfb084633e41fe808908be11b467e8c2f08ea06546418c5b001e047c0f3818b1985003e8bd8d03001e330a0cac09319da0a0c0ca898318b50b760498ced019216b40e98ce90412320c34d812719850826333866b0276142a097c12f0352164401780930cd219ac00b82c50412305c168cd3d1b02108c6b983fd08da311c6a984af0462347a104c017005e024c334866b02862ffc6038c0f050601642108c0b07fa117c236845318262f9423a8039018a099c104818b17e5050e00b80930cd2199c33586af084e10946b78d3507fa11b4229827d1882099c223811f02850b165fb8cfb084a3402097c02f002e04bc5fb81dd9a02109c5fa8cf8825f06a433480170b5a169c2c8866b03ba04bc24683fd01a20b14161c09317fe109c698412f802e06a42c8809305862ffc6a18d09084e464c69890c508da1b4461a812f18c10b0e0d486af05861d62162c2c5084e2fec2578be4859b31742578000858b34542578c3e8587005c47882c31a2a109c5fd42c38b22071c5e090c50da20adc60582c309be240a161c6670cd62e142558be8856f199c3358b4909ee0b420eec0930352169c2d68591182e34f46b38d971a3e014c0648283232612bc38d9125188e314c0688c2711e212346c58d7308a60efc23c843b03ba05942888d95052306142a4427f81261244244808b01a206b469e8d1f095e311a0d6c0170cd609fc1e941a98cd2287a0c9c11f012604ec5f48c6118ba31a44078c50805f08f411381931a92300c02980931a520324334866b0cda0014140804d07161dcc6a5845308be0a3400a8d4f005e099423a84470412333c0d481ad0ecd064e60180350326356c0498d290cce19ac11380050522005c2138d530dd614142858d4f0aae047c23c8d57199e063408542918cd2192c323866713f1064e0088c031a96058e2118016802319a4333801081270a440b186af181a))))) (q (q (q (ReplayFast.packedGroup 6 0xdb41b98ac7013601a401b80730b96008c14d81bf141e2dac0a483e50ea106fe14d8abf1586418c0df426d84a60a8a133c26d0752099a09bd16d0359044673b829a80e70af435d85f30c5204dc052404d842e172c0d6829b004601342b1801700e613642a7404d8a5e242c0264073a2d209aa011c5cb035a0a6c03486a50be601342a080230222023c34880ab056e009401481cf00e50ade55684b7099e153c10b41118d4a17cc23980ab02210a8e6b282a2855f45a400b42a38b9606b414d822b006a45b20f5c5f903d60abc03942a18b860a6a14ecad1053505260a48642853705245ea422582920892078c14901e10a660a488d6842b052410a426d829209b2040c1490101029e0a480a6813f052404f40918292024214bc14917b90a560a48718836305240d8429182920d92146c14912590a1e0a48840850705244fe427f8292290213cc14912f509be0a489e284d70524595426782922ada12fc149127109760a489868483052456e423b82922f8a115c149168d08a60a48aaa843705245d2421782922f12109c1491709082e0a48a82841305244b541f58292289a0f4c1491515079e0a4890483bb05244a841d7829225620e9c14911dd06fe0a48924820b0524082899f17a906b60a48be08353005c26c8554834b06d42a9898d006d06660a4809b01c60ad40d1819917aa07845c290d5002d068e0a489b08333052416085c30aed0656457801681c7052451240e181c60382045c22301160ae42484193893600da0c7cd6d006d032623988030192035405584908317149401b41438d9200da093c2a313a9021e2f8820d1282139c147815a80ef0f8400b403b80761af41e382b5163201dc043854280ef050c15a8b190d7a0f1c5d68d6518b201dc47f818b024e0a6c226913f0e1200dc0d28736831735942464143975a316415a8b1906ae1af41e38d6518f60ff447f83510daa050c2a180870919061e2698016830b1974350882e8303469401b405f85be1a9402f876e829f3fc47f685151ebd010e43680430f7e21120a6c84f22be2142001c003079d051600183408287000c2d741418006171209ec003141904ee0018212825f000c3444129800609ba093c0030815048e001844e8243000c376411580060eba085c003182903f6001824081bf000c56f40d9800640b2064c0031b95031e001903c8177000c0eb40ab800618ba054c0030ab1029600186b08127000c33240838e66005a03fc75d034613fc5c9407780060dba028c41d1a99011627980168073087c34182df05c500d61f180168067124c054402f87ca005a009c5e90f99004600185ba801b15b4184856f0ae20fec0944003805e005c00980110006024c334866b1ab634a4142800d1a9610846a48035047e0ff430f8cf108a615ac146400d8006024c69480111ab6005c00986690c8e199c33586af001a352411f823319e2001420e86eb20860f541fc85911a9e0eec0288bcb08f2045438d845318a610ec28880931a52004c26786ab199e1574148822a8027000c0098247006604e412e40138066004c333866b031500d600880030c8e199c01a40138006091c12e8003047e091c67880030072004c08f8233048e005c0a0804502d601dc00886ab0d5e356c6478d571a9208ec0028ccf050a01540cb847f008203640e380cb003e063c0df86f517d5011600186690cce01142e8866b066e1b3201cc6690006199c11f80450ba2187c119824703061abc049827d00ee00e461c4077812634a201cc011012600e41428bcf1a4900e61338039002e19a4333866b0cda15ac03f8453014a0f7c03b8115126901162c88003047e00440498247046633c46ad8c8f1aae34a4002847f032e08ac6674035846609aa019c003048e354a008c011005f091c00140138cd219ac5dd40118022000c069913c8023000c0698629012634a43348667002e123411f80110ba233c46a582330b2200142578bcb18720a34391918f184e0ef421087451a9e354c23a855702720a8420b4003806a00cc01780030902004a019c5bf006500be0198017000619a432386670cd61abc0178c0b0842303c314841d07f210641ea848100a20452019c0450066305a017c6690cd600bc1fe4045806a020c009c0170cd219ac1fe80130089020e0178017008a00ce33580138026199c0c5402f8026000c326848108be011a009c0030cd2199c335864d0026005c0178033006a01141fe845f09021494026c149042d01165d384a8806b082c00140338cd619a4019866700060cdc1fe4033806600bc00980030126013464d803519960824064862918fe33940cb828508fe08f4661814f0246315a01ac0350902020c31480bb008a04b41048c50808b06343348667002e19ac08a854b0846133c029866d0156361c64b828508fe04ec0228873059e09e205dc629006a005c21184810106063406384870a96014c09380ab1b0e0a1423f814f008a31bc67d816b02e6270462040ab806a02ac23f84770af63642055c18d021602ac14282311a4902ae0c680c70451020e0c680c7012618a41048d43191611fc093822901262f3c1188d08809b199c3358337009a020c23f84771af235c47ec86111255020e66a80830c5235e2041c209192a049c0c680931a620324142814f047a33e2026ccd5031a024c69880531ade18a423d8d79003e) (ReplayFast.packedGroup 6 0xbf42ec8a05071a1804301821f00720dcc1d383a9054e06bc0d580ff05320d0c002405f8136010414d807901c6084c01e802f0ea1010615c8041094e172c02f404180f207742e58253035a05c4109823b05fa03e4885880b126a03bc46886410c7a076c02083d703ee09041438297071a45642cd8623077e052a0b8c2eb0267070c109405f8426026c0718253047606b4175813300be281414b4133838601e407181dd042605bc164821b04a606b4078876b064e076c1018299045607240ce8499086a157c815813302e235da0e4c6a5032616dc4aa86be838701e407182c503b906fe17881db0586002a0adc355010100f601e821282b30b240b741559fca058c7f3415188660a6a063c68d010100ae0bf85e9001b1a9401580c703020034109817d028e0562015c02b02b6090404ad01f047500ae2e5817e801b05f403c817f02a2076c04a800d0b1e0fec0aa802b035a172c2e18297071a33aa006c6610019054604d86a5037e031c0be814703020abc28d8a0f02a20a0a0dfc17f0b96056c120901d047506de0f082b8834f24fc14c418598c615720bfc09b040a056a015c2590055041635680790bd604120adc0790345056615790d082a3051c8b381588213158c664843504fe2a14135407980f205f40ac8151021e0a6c12981ad0ac60424125815a822b191424c821a8213440c115407984da01e435f86a5014a045413b817e80f3061408a8109045601e4087829b04a606b40d381931252084a0d3c24b0732094c16c803712561864225857502fe0e24036865704e616f411883b0830b042410b8253030a06b20cec21b042a20c20c2c22b086a2b1410d411584a60564084822b035a0abc304821a82132b1c0a38109042e459c10d407980f20564087829b022a08ec1298129871a188208ac06906e2094c33181ad0f920b6203cc07904a606b203cc297021e0a6c08a822b00f2069c11d41158ba6043c21a82a30ba60a6c14b8561071a175a087c1810b96094c0d68d650b86072414b4079849601e4242410982b22b1a055c18720d9029e2e3830a810300b4040833d02de026c01680ab01c502064a0809b005a038c01682b5014e006488b801920ea0bcc2e1829b010247941bf820881e3445c0b740e9837e0bba055c019222d029e053802d05620b0430d80ab08e20e32055c0ab057e0b042fa848c819b3fcc0b18ffa81570e0406340a7805a0ad404d829701c60a6c49b81a2810f0b34261402d8b9a036c2e48357003200b447f8941041a09c408a808707fa107403fcef300d7370c0b18ef4805b01742e4835700321af41d0802d1de6155c20e8efb20fe3b2477a847b031a01640b18dc321fe091411f823300023b9c76c81b7000900b606d808906ae0064633805d0742152c2ab830100b63bec7648dc30002030c0c6889300d604245834019803201fc016801d013605d2016c02d0032026c01e409d805e414a04bc02f238900f607180f903b900b603f8212803b140c02e4019830600ec0be80190ca243bc01e819d227e1c240c2401983061af4068803b02d601fc1d0854b018e11bc0668097005a006419e8235057601ac4a08a89023e0d1c0cc8f8f038638aa00cc183013a034401d80c708de025c00e80190036033404d875b02fa01fc84f810f083e067407480a7128203c446982b1073e05642e6869305ba024c2af88c9059a15fa053c75b06ae142a04ec17d0d7a067c04e80a72282083204ec33d013a2502053c6bd04a205f489f80ab053220ec01d8183014e0334092807f0a15029e05586bd04a20a6404d803b00fe029c09d825b020a0a6c07181e101ee44a40f440ab8aae017203fc6bd01b601fc2e5807305361a3414c832903060cb40be84cf02521d2c25d865b11da02ac0ce83b6840b0a6c0c8cad101c501fe03f875d032101fe03f819181b60a640c88225065d01fe4aa807f0409089606d81830d1a463c0be888d01e1064606d83550532026c0c8832709761af432d818319c611bc60441c9871a2d641154191867a0d54121823d0d7a036c14c832d096a026c0c8846b1ab20b54236883d03920a6a0c8c0db07ae064434285c3053604dc35e80db05320cb425a809b02821d2c0c181c9844a1dd407141918d7a2bd40e480db05320cb404d819105d2162406342e98d7a2b845b282e906d20eda0c8c0db096a0f5c04981910b0e06b4199d16d05350cbe04d8326865b12f42ae8301165e0492194c09b01b60a64193c0e301e607720e4c6a50d4207242b9803c8637051c16c43198eaa124218bc19309710abe10b8531043509be04d82af04de2b4413c431584de172c189c03505350c4601a845c861b064c0c5430ba2be0a5a00bc429002d0c262168016860f102400b4303881a005a17cc425002d0bde213801685eb108400b42e789c2005a171c411002d0b7e26c801685bb144425240378a4e00da16cc52b006d0b5e222803682bb057401b42d18a7e00da0afc15f006d05660ac8036859f1a8c01b41858d4a0612166c57d059d019e2fb85cb00cd0b163ea816e8063131c018906281eb03d419c829885870f5c6c48016857b255414c42b98136038a15bc01715220c6c546860d12a5099e651801683eb3e2434e8f9a837f0b2c16481f48293026c011406984a606b4097837300e6005c03485cb0536158c136916904cd01a6097801704a6)) (q (ReplayFast.packedGroup 6 0x6e40bb40478016005c01e86a102ed00f600b80fd034606b415c800d053608ac01a82d28077005c2e38017013600ec006831506160a6a01dcbfd0452026c071829d0026008c0068017053609e401a80a6802f004c00b802302fe068c0368078802f026c00b8047007a00ea023c07903ae407c511403b801a0a6c104820b006a471200bc00b01c600ec5288299001a00ac14d821b04560b9c01a80168077003403c829b001607740778287045608a411d8035225201240398127015e077c0f18379032610c422b400d843600ec10b82df001a004c0ee8cb3048100ee15c8047001a00ec009802303ba20a411440478076002c04d80e3002600340118193045201cc0ee400d801a0ae201ec047225100ae01e803b1aca0a542e3801300b200ec14d86bf028206b410d822b042e449c0154059801600f401d8a5100fa0a5414d84bb07ae086c18383030522004c1208299057201ec02c85c7047644a40ef81e320ea03b40808761147a45b431083770c1d01f601e803b1aca002c01d803d053608ac0468035026d01ee01e817f045101e6009824080e7002c16582ef01e60af2036c09b053601b456881d280db0a6c058823a80d30c4c1154047834606dc14d403d807600f402382b903ba004c120804982da0ea2023c01300b2026c071803d0482086c14a81dd06060c1c2e3837706f20a6c11d8a3903be078c05780ef042100f60098023045100ae00581930d2212ea009c00b018e086c00982af00f2085a009c00b0026017c0d6802b07ae0fd4199402b831e002a009c03d0056004c2e1809e807b002c0c984bb07ae00f41fa829b22da017c0d6403d8016064c25d83d7045600ce22e807b030500c60c98047061900ae00982a1005608ac01a845d0b0a01ec8b681db0fce06b2015c00b00be026c071802b0016064c0d685630bba08a4217831b229900ae03480310026026c005807301c600cc129803d00561b8c186402b835a002c10a802b0c160a6c2b18159022900ae0d6802b03b60444024800a807b002c01982b300e600cc129800b0d4a00f4172815300da050c0ae815f03d500f62fc83f7011e032413e81530326246a019c07304a606b404d807301c601a410d82170456056401982af0c1100ce015800b007a00ca039c09b001601cc14d807d042e038c10d81a305be1f040d6854f055e017a03ec073053600ac03e409f853601f611581a303ba01f41884069864a01a203cc2df0a9d01ce2e1801280d3004c2e1833d00d2045c28684dd1aa901a601d809b056a038c521837317fa08a201dc29b0346026c0c840318b8e004e0098073034600c42e580128063026c14d8297126e038a009c031002617a401d40138016004c350895e80bf064c16b804700d1004e02f800b00261742034c2d70619017e005805f00d201e415d859880f3017c24440698102122202fc5cb05360a5c2b0807304dd00ee2f385d08017002c15c403385e2076c019400b8016077417580788017002c6b2800b00d2187c02f803b0911002e02f809f001611c40408ad7053e066431280688017027c00585c300d2187c018400b81d20b2c04f816b00be0e8410b8213037e212c40b80fb01e2153c2aa81db031a10e400583d7061103c689480e9805608a204fc09f01e101a602f823b00e60414084802b057203a412e806903d103a615c80e90476017c07b81a681d3026c07180f500be0cf40828109005603a2084c05f020a03d408483550a1207cc76881b120da0a32084c09b01ea017c1aa8174820b03d40ad805e81eb08ec68e805e81e328e414d409f813e0a6a05fc84b032902be15381b30755017e02f80af03b902c607180bf034502be04d80798426086c0718237152d017e120805f015e008c114809b00f2038a057d01f034500366b2829b001a027e0f081a2801b44a4006822880bf017c11d400d820a0032037c2d70bd60b6432f85a080bf017c0378213042e172c425863f053501be109805f013601bc1418495030e12b2037c05f00de24d40ee80798f6205f2037c5cb0536017c03c817f013e01bc104409f8b960a6c35c8141026d01be2e5806e80f3017c04d89350262079c0f08023013d01be8e2829a80d3172c0a8405f8426172c017829a809b0b5c2d0404185c6005a01ec03d03260c5c25d84cf07ae117422b8173085e097c63a818a807b15542a9803c805700ac03c80b080733fe47b085151fe900de16880368067026c12980e3004602bc0118073047606b403c81dd074209940b78159222a0a640198039053607dc1eb86210c4e442c17686030cee084c184803d8326248201cc1ad0ac6093c2bf83d7006a00bc115821300de1e62019c073006304a411d40238066008c09780410536094c0d6856300f2085c048803103261774217914b031500c604d82170266084c120807903ba00f40184023806601e43528023028e00e4026810b00be077412082170426131c01ec0f50079017e01986a5009a042c1298148809b008c0a38253035a1e741154039813601e4071803904a600cc35281770099008e12981ad006601a4020829b0d4a1ddc8cb80e300be05dc011810880bf00cc03c80690eee038c1b882c7007a0bba01cc03d01e100ce1298039042a017c0d6816f0136086c03c824103ba010414d80e3222a0a6401981a5042d00e60208079053609040ee823b035a) (ReplayFast.packedGroup 6 0x47425e812507ae1bbc464401b8052006c00c82e5016600940798041043204fc3ee404381f6157201fc01701aa00fc08481d50082073c124403f839e0064014824f00ce035404d86a50166009401f81d5049203e407e8041012a02ec08e812505ba02840c080430aba09d41cd403f80ce006463c803f0d4a00a400d8a9901522aa4030403f8032096412785fb09061b7200cc019003600a42f780f300820864085832a8033019c00b8019007e0c5c0098488807f02cc0338017003202f4012811d016a038c0148031060a120c18b812518d6045c01f40bd812a1cba040c12722be04a200ccc790102006408a8488810300a4018830501a202cc05a80e3007a00940b08081026100fe11788b6803300fc079801901d2019c63c802901e20c140a9803d002e02f42ca4019807e03cc32b80fb04aa00643c58370803303ec00c855c807f006c082800b007e060a082c02900620c1407d80bf008203a4123803100ce31e40ad40bd822a03ec05e855d033e05f205ec031022a120c0148305017a095407c803100ce03ec0828c7901d2054c01e82450f6a095c7f2803300e603b40778187201d04560148031060a019c63c8907092202d40698115020a0484071815b82a600f208ac0fd039e075424888d90675008608a802f0251006600c80208073006401c40238032008a0acc0190631054e00c82b680170aac0054151803209820a7c3c30015052e187800a829307340054147803208720a1c1ff0015050600c8166826f006418f4135803207b2099c019152104c600c881c825f1b0c00541298032254a093c0191541045e00c84d6822b006454641118ea6002a087c0191549042e00c8bf8821300643aa4105a2e2002a080c503001503f634c800a81f71ad400540f98d2a002a07ac693001503ce340800a81e319fc00540ef80322b22076c019158503a600c839681c700641ca40db8032220a064c019110d031e34e800a817f1a7c00540b1803228ba057c01915a502b600c8ad481571a5c00540a78a02002a04fc4fd0015017602e8922812b0d6c005409180ba2132026c5eb0099023616f804480e7038401780b680bf08cc002404f8016133c34e81f503e2058c7c340458016173c04d801917862b3c022901f133901160058067177a01142e48bbf008f26f40458488808b283c49d804500ba03e466c81871721011649d8045001617245df85cd001614040568bbc808b00640398aa5008e013c0228bbf001603cc88a81c114c21a942e0828a808b01142aa404f801617244674045808a22dc16f88c0808b0b9c022404780322a942c881ef011a011c05182e3008b01145c84047803201cc552859103de023450a83d7008e18542b38f9f22be0382023c00b099e1224483854700be3e74023804f05ce445452c408d811a0b8c2aa8b90811b07d40054073801601cc439808f035e27fc0188a1d05ce0b8c046408f80322722039c00b0b92002c03985cd142d01ce0058019143a272404781b5141e01cc00585610a02195427c408f8ac2023c507800b0a0215fc1eb84b70caa01ce1ad8072811f06a44ff408d83de07d2039c7850015017600c8b5700b201745b5405980b22d5c005809b13e6293c03985cd06b62dd42e48b7d05c61efc4c4808d04ce2c9a046c00b00321ad4008841d072e1692039c019158622b4173813480b30064005809b00e60d1c1a28ac313e60164456407396d62d5c00c805d85be32cc5614059835e03cc7644041868a002a00cc00b06ae0062016cb91017e2e6200ecbbf017e2f3200cc02d008200bc00c8059003a026c03387bd21162e62020c00b0d6e41fc02c8989011a00c402c8b7d126e01ca016c059005a2d5c005802d00b200c402e84cf00822df2046c5cd16e900b600c800b00e6017426787b70016173400e80bf1285006600585cd001600b402c8b6b0032017426780ab096600bc5c5401980320074039805916d603e449d4081869e2d340b18db880fb00bc8af407b805e12ca03cc937119101b6017885e803b01e400e802d09110076005806d001601ec00e8079120d01ee00586b7003a0484258800b0d6e0ee41168239046a0ed414782fe80f324fc036800a80e701cc04d8067142d00b6016800a80db0164036805c805b007401640738016026c0398873003a283c05f809b00b227ca039c00b00b2017408f806d8102141a034c70104e1019e2e6800a80c3284c244405980161adc02e869d20e2173c06d8490806b00d40a740498c5a07e2023c4cb118100f601e80471c5e0bdc804404785ea058c719403da00e38b417c90048077241c0fd4039958605e40cd403584c6058c01c4033849a0bd428c40318b92002a015c2df1fed008e005917103fa399c0a640178b9e002a006c00b09fa036c35a800d0d3e005c2e483450439005e00586b509fa20342d883170027002c35a8af503090036100800b8056085c04d800d002e004c01181dd0452038c00580731052064a006c017001a043c6b2822b0452002c006801700c2038c76589ab07ae00ca015c017001a004c005854b00563594115806704360b3c29881bc8057004c2a5821b012206a200bc079034600342e58094801b003400b8031055e00ac14d857f0436085c16f84c8801b00340344031802e003414d800b045600d422b842f0061005e01d800b002e00f40068373008e))) (q (q (ReplayFast.packedGroup 6 0xc4229841d005a3bd477980a30602370c2ab805b029e3bec46980011dee22341e083dd06d63ae2016c09b00360404005814900ce00bc436806b231e091411f8233003a0012015c27101b1009e005814901f635747f980d907f9007e00580090292026c4f9801f0016002407d8067006205245ab8b7516fa0b8c0888615016e35747fd80d92076020c7f9402580b2249a00fc00b00120524033803116ea262449b8b7c801300c4004401d80160bf4773800101723b62004c0250036007400480ab00ca005c08f841d09120b6c48385470c3600ac066801f004e00b200fc1d100a6018c00d88d918661b4488f90cf009e00cc7988ff91fa2065c00f403380160bf40b18ff11e5e13143e3402d9d26058c74a402b803602ac032802a804b006c00480ab00ca005c012802b83f20292012c00b002e006c00e82db0c36122422981130a8e1074004806300ce02ac053804f00fe238436886d30e42442453b8025005600cc7f58e950ba6309c6cc8ff4805701940b180271d2500960e8849101a23a62004c0170dc6005c00481a109210026012823f004a089c11c8e15001600141408e2b1c5211fc17e8ded0196063407f841d00110096005801700360bf4012824504e237fc7148e2b015608b423f800500ae071c144820f224a37b40c68165018636ac244802788de0292012c00b0036007408f82fd004a38ac7eb90031f4e04e479b8efd055a1bfc84c827b00bd0096033800b01e60bf401282711c52092470a847f050a009c19083231bda04f470f80cb031a07941d1815702060e0a013c01700360074053811f1bae009c71080730ba610740058e21032e015423f82fd1c4612241de84c508a6043437c90d918a632b421e8dab184e3892013c19700aa11fc00582fd20760ff471184c5021a4364656846d1b55009600e8071002e1242010c00b01e601d200ec017001601a400e857d013605a200ec067179a002c04d8b9905c601440b4400b802e006c07a800b004e00c420e802b028e04040538067004a241c16d803b23020394044809320ba094c071801d00420202012c0370016006c0138025020200ac0168034806f006c013810111b10096018800b0036009c0808025006b241c08e40258036009c0808025044100b604d806705520922013c00b0232009c53f811b0dee006c4e780ab15ce427c0159043120e2bd40a2809f006e145c04480348057002c00d81391575002e033800b005600b402281bb0036133c2aa402d803600b45cc84cf116e029c0ca8b56805b0184005802d0062006c1718047014e232443d87bf10ce005c244908903b61074045810f1f11011e00d84cf008e29ac04e8a4e808f002c016802b00c201140368b750f7e26240d481b5124e005c023406d801600b417180310036133c00b905307ae122420e82db02b2186c7f380330156048c01040618056002c00d84cf0136285c4dd806110e6029c33a4061808a026c0dd87ad13fd00b601680310036133c5e688cf014e2df404e8b9c805b00ac018800b14de00b45ce403f805e46e2016c04503761eb2015c0ef0036133c01580af0192029c04e80ec805702c40188107015a0b8c20e8f30801700c400d8101013e026c00581750056006c0808ef11d5e107477a8ec9031200b48c7823f048a08cc00080171db23b9c00280c51566071c1348efc805b026c00d8101083a3bd40168eae8057107404d801b0202027c00581751d5e00ac77a802d8aae3bec46984c510e6445c43c402ba31e000411f824504663b6477380e70009002e018801b0052051c04f802b00ce0ff404d810101ea234c64488730016045c43f80df0806274c4b0402b806210740338031003600a40a3809f020203ec469802d01b2021c015402d8036040401488d300ce005c01688c501b6407c431402d8036040404d802911a621cc04f802d10b6025c43b402d8052234c018801b0202026c439809f00561efc036402b803604045c680a31fd500a600d810111fd00760aa8e1e803700a40a180670062006c00e801b00621074033802902860114425803f0059006e0148143002e122400d802902862dac01582df16ad00ae0158031083a3fdc1718b56805700c45be80290286005c244801b9612006c2484029805200c4056802901de0b8c030802901de00c420e802b00890186014806701f602fc32a8061015e15842bf83d7005e12dc0764061805200c40564029802e00a40848159063a010a019cffb00e63faa014c031083a018401980a100520c0404240298142034c00b80290922052c328848d006210740308033010a11ac05440859fca3f3c1d18f8680530284018841d00c2093428c8029008602341198b9d010a0012050c01701420a4c05e8043120d028603085190142317c573804304e90286018841d049a04ac0514061853e189c014c029002e019c0188bd3170601f45ed4029805200c40e2801700622f6c0228ba305be00fe1718ff6805303ec05f86550972005c0188029013628640338bc9173a2de40c3802f1fde1edc1fe846d0306251a014c0fb017e1944018841d00ce005c04d8029007e018417183ef172a27ec3df84e5131e03645944061802e00c420e80291fee2e8c0c38b82807f295452582e3030e3fda014c0fb039602fa00dc0d30033006412c806700620064127803f013602cc012801b017a) (ReplayFast.packedGroup 5 0x34198801d002a12f41eb8031038a019c0008009003e0cb4009401d802a007c103855c8023005425c849f062e005c0088907165900460048015000a317c0008125097a0f5c01881c5002e019c001801f091200441988013829a36e45a682f90ee1000e00280150006004c2a5801d0092007c2c9815101490076009854b003e0b3c02480a480070074009854b01d212dc32d86630326000419f802102660b7c2988e3f202e058c00190188043000c01e40138042004c09a402180262e4400a84bd002a004c0748bf50012317c00b86e3045d004e0748027013e010c25c80eb062e0f5c010801f001200c40338017065a004c236817b0045009e04f84bc8043027c5fa918d208500061238000803f03f4000401d81f2000200dc23d0001005606380008017090c0004009812a0002002c0410003005c002800b0012019c000801b0292007c080809b002a007407b801b099e026c31f84ad092a27d200ec01f0016006c00480670292000404d8101002a133c31f88c8802b021c0178077123d0016004800b00ce052400083fd006e007a000c00901f600c4000813b0c29000604d801b0012040400581490062019c00f8027004200a4229801d000a089c1168efd1dce3b6400a841d050a0004016802b0ad500a6436807d0669005620e846d00fd0016010801d0136006c00481010016052401380f305c2019c018800510460924067841d066200a2002c00b000a008400e809b003600240808149004e00c400a8249026e107401981751df900ce04d801b00120404005814900ce0bf40ba828900fe00046e18ed90112030462a812f11a50056010801d0136006c00481010016052401380f305c2019c5398015208600a60ba807e803b026c00d80090202002c0a4918f048a08fc119800502ea0072010c0090052002400f80fb004200bc09d83d700ce00c430a80e11c5610740664021804e019c018809b00422f6c5e989af128a288a010c027003e0024033803100360404010814101ae00cc01580f7119e01e4433402b806200cc033802b134e457c4d1402b80ce00c48f28b99179a00ac05740338136023c50e895b13fe00ae15282e31fa10086013801f001200c400d8101013600840158ff31c5640ec7fd8efd014603dc096808f0ef2256a010c01f001203ec00d84cf0246471c01385eb001200c400d810105ae013403781d90cc22234010402b80ce00c401d4027801203ec01980270bc600aa013c0090062044430a801f00ce00d4013803b8af20382019c01f0016002403381490036040404d817500660ff401bcef3006b00bc17d4033801600240a4801b0202026c0ba801f00ce)) (q (ReplayFast.packedGroup 3 0x4c00b800c8027001c00d800b002e004400980030022019c5ba8b430031004e0018005001201f4076801316d6407c2aa81bb0072217c11184888027000c00987bf149d001e00880070fe201f400cc06700122322006c00911a9001e001806716ea24dc001806716ea006c00580090026001c20d800d04461df2009c003004a2624111808322bd0046001800900ce21cc50b89f30fe218da006c0910007000400a8317097a12e400180b3003203740068c630085003600b84888007005425c849d097a019c001801f001a0044090804a8023007c00a855d0006005425c8663062e007c4518184801b005425e80010022) (q (ReplayFast.packedGroup 2 0x1ea000c00300ce00140088015003e005c00080070dd2004c0058a6714961584017912f128a28fc06c89648017003400980070036002c00b80670022003c5e987bf007e000c02e82231309003e0018011001a004c003801700ce003c5b880991671003e0018011002e004c1ac800700122e0c00784b2801b) (ReplayFast.packedGroup 1 0x4d8067006200140008002800b00240088001179a0014467400380062df2002c0f70fe2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31389 : (runProg 6 (evenMask 217) (s31389,get4 s31389 0) p31389).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h74 h80 h84 h85 h94 h100 h103 h104 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u21 := (R u85 Z1023 85)
  have u40 := (R u104 Z2030 104)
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
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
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
  have good : Claims4 f s31389 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4562,(R Z7765 u28 28),(R u1 Z4 1)⟩,⟨Z907,Z5390,Z907,Z907⟩,⟨(R Z1761 u100 100),Z5988,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2828,Z6797,Z2828,Z2828⟩⟩,⟨⟨Z269,Z4828,Z269,Z269⟩,⟨(R u7 Z1135 7),(R (R (R Z5531 u63 63) u100 100) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2070 104),(R Z6176 u80 80),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u121 Z3048 121),(R Z6943 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z466,Z4973,Z466,Z466⟩,⟨Z1353,(R Z5684 u100 100),Z1353,Z1353⟩,⟨Z2284,Z6386,Z2284,Z2284⟩,⟨Z3441,(R Z7142 u74 74),Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z5270,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R Z1577 u63 63),(R (R Z5785 u63 63) u127 127),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z6638,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨Z4010,(R Z7437 u80 80),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4623,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R (R Z5414 u63 63) u127 127),Z969,Z969⟩,⟨Z1820,Z6028,Z1820,Z1820⟩,⟨(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R Z6840 u28 28),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4858 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1184,(R (R Z5580 u63 63) u127 127),Z1184,Z1184⟩,⟨(R u121 Z2126 121),Z6222,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7018,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z547,Z5017,Z547,Z547⟩,⟨Z1381,Z5713,Z1381,Z1381⟩,⟨Z2336,Z6438,Z2336,Z2336⟩,⟨Z3505,Z7220,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),Z5301,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1606,Z1606⟩,⟨(R u116 Z2640 116),Z6714,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z4106,(R Z7491 u28 28),Z4106,Z4106⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4729 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1013 84),Z5462,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1902,Z6074,Z1902,Z1902⟩,⟨(R u57 Z2946 57),(R Z6884 u74 74),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4888 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1226 84),Z5615,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2196,Z6292,Z2196,Z2196⟩,⟨Z3317,(R Z7064 u74 74),Z3317,Z3317⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),Z5045,(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨Z1427,(R (R Z5746 u63 63) u127 127),Z1427,Z1427⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6524,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3647,Z7268,Z3647,Z3647⟩⟩,⟨⟨Z783,Z5336,Z783,Z783⟩,⟨(R u1 Z1672 1),(R (R Z5849 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2694 116),(R Z6737 u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z4291,Z7608,Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4775 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R (R Z5493 u63 63) u127 127),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R u104 Z1953 104),(R Z6126 u74 74),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z2962 121),Z6910,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4936 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R Z5660 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2251,(R Z6338 u80 80),Z2251,Z2251⟩,⟨Z3376,(R Z7100 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R Z646 u69 69),Z5214,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1459,Z5766,Z1459,Z1459⟩,⟨(R u57 Z2509 57),Z6572,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3821,(R Z7355 u28 28),Z3821,Z3821⟩⟩,⟨⟨Z882,Z5369,Z882,Z882⟩,⟨Z1723,(R (R Z5871 u63 63) u127 127),Z1723,Z1723⟩,⟨(R u85 Z2761 85),(R Z6764 u80 80),(R u85 Z2761 85),(R u85 Z2761 85)⟩,⟨(R (R Z4467 u63 63) u127 127),Z7727,(R (R Z4467 u63 63) u127 127),(R (R Z4467 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4577,Z7778,(R u1 Z12 1)⟩,⟨Z917,Z5397,Z917,Z917⟩,⟨Z1767,Z5996,Z1767,Z1767⟩,⟨Z2837,Z6809,Z2837,Z2837⟩⟩,⟨⟨Z288,(R Z4838 u100 100),Z288,Z288⟩,⟨(R u7 Z1148 7),Z5547,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6184,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),Z6964,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z514,Z4983,Z514,Z514⟩,⟨Z1361,(R Z5691 u100 100),Z1361,Z1361⟩,⟨(R Z2291 u107 107),Z6406,(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3447,(R Z7152 u74 74),Z3447,Z3447⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5276 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1581,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1581,Z1581⟩,⟨(R u116 Z2598 116),Z6652,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z4022,(R (R Z7446 u28 28) u80 80),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4650,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),(R (R Z5430 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1839 u40 40) u52 52) u164 164),Z6036,(R (R (R Z1839 u40 40) u52 52) u164 164),(R (R (R Z1839 u40 40) u52 52) u164 164)⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z6845 u28 28),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4863,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1203 u20 20),(R (R Z5585 u63 63) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2145,Z6240,Z2145,Z2145⟩,⟨(R u126 Z3197 126),(R Z7039 u74 74),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z553,(R Z5023 u107 107),Z553,Z553⟩,⟨Z1388,(R Z5722 u107 107),Z1388,Z1388⟩,⟨(R Z2345 u110 110),(R Z6494 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3547,Z7244,Z3547,Z3547⟩⟩,⟨⟨Z759,Z5308,Z759,Z759⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5819,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2646 116),Z6720,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z4213,Z7561,Z4213,Z4213⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4738,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),Z5469,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6090,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2950 121),(R Z6888 u74 74),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4893 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2210 u171 171),(R Z6300 u80 80),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3322,(R (R (R Z7072 u28 28) u74 74) u80 80),Z3322,Z3322⟩⟩,⟨⟨Z609,(R (R Z5050 u63 63) u127 127),Z609,Z609⟩,⟨(R u84 Z1431 84),(R Z5753 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z6538 u28 28),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3663,Z7275,Z3663,Z3663⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5351 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),Z5854,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6744 u74 74),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨(R (R Z4310 u63 63) u127 127),Z7627,(R (R Z4310 u63 63) u127 127),(R (R Z4310 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z163,Z4784,Z163,Z163⟩,⟨(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),Z5497,(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u21 21) u30 30) u54 54) u150 150)⟩,⟨Z1960,(R Z6134 u74 74),Z1960,Z1960⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6924,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4946,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1282,(R Z5664 u100 100),Z1282,Z1282⟩,⟨Z2255,Z6350,Z2255,Z2255⟩,⟨Z3385,(R Z7120 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z5221 u63 63) u127 127),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u85 Z1484 85),Z5772,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨Z2530,Z6588,Z2530,Z2530⟩,⟨Z3854,(R Z7398 u80 80),Z3854,Z3854⟩⟩,⟨⟨(R Z888 u20 20),Z5375,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1732,(R Z5958 u74 74),Z1732,Z1732⟩,⟨(R u126 Z2803 126),(R Z6780 u80 80),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R Z4482 u100 100),(R Z7737 u28 28),(R Z4482 u100 100),(R Z4482 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4591 u107 107),Z7795,(R u1 Z16 1)⟩,⟨(R Z940 u20 20),Z5403,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1773,Z6004,Z1773,Z1773⟩,⟨Z2852,Z6815,Z2852,Z2852⟩⟩,⟨⟨Z293,(R Z4843 u100 100),Z293,Z293⟩,⟨(R u71 Z1165 71),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),(R Z6196 u28 28),(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u116 Z3102 116),(R Z6992 u28 28),(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z522,(R Z5000 u100 100),Z522,Z522⟩,⟨(R (R Z1366 u28 28) u155 155),(R Z5695 u100 100),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨Z2295,Z6414,Z2295,Z2295⟩,⟨Z3471,(R Z7167 u74 74),Z3471,Z3471⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1590,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1590,Z1590⟩,⟨Z2613,Z6670,Z2613,Z2613⟩,⟨Z4055,(R Z7454 u80 80),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4670 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5445 u100 100) u107 107),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1873,Z6050,Z1873,Z1873⟩,⟨(R u116 (R u104 Z2921 104) 116),Z6850,(R u116 (R u104 Z2921 104) 116),(R u116 (R u104 Z2921 104) 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4871 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1213 84),(R Z5591 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6252,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7045 u74 74),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z561,Z5032,Z561,Z561⟩,⟨Z1392,(R (R Z5731 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2402,Z6502,Z2402,Z2402⟩,⟨Z3610,(R Z7250 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z771,(R (R Z5312 u63 63) u127 127),Z771,Z771⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5831 u63 63) u127 127),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2652,Z6725,Z2652,Z2652⟩,⟨Z4262,(R Z7588 u28 28),Z4262,Z4262⟩⟩⟩,⟨⟨⟨Z88,Z4746,Z88,Z88⟩,⟨(R u85 Z1056 85),(R Z5474 u107 107),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6102 u74 74),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨(R u121 Z2954 121),(R Z6893 u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4899,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u57 Z1248 57),Z5641,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2243,(R (R Z6312 u28 28) u80 80),Z2243,Z2243⟩,⟨Z3351,(R (R Z7078 u74 74) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z628,(R (R Z5056 u63 63) u127 127),Z628,Z628⟩,⟨(R u84 Z1435 84),(R Z5757 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6548 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3670,(R (R Z7297 u28 28) u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z845 65),(R Z5358 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R (R Z5859 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6750,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z4391,(R Z7690 u28 28),Z4391,Z4391⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4797,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u85 Z1103 85),Z5504,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1969,(R Z6144 u74 74),Z1969,Z1969⟩,⟨(R u57 Z3020 57),(R Z6933 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z450,(R (R Z4951 u63 63) u127 127),Z450,Z450⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5670 u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2259,(R Z6362 u28 28),Z2259,Z2259⟩,⟨Z3412,(R (R Z7128 u28 28) u74 74),Z3412,Z3412⟩⟩,⟨⟨Z657,(R (R Z5249 u100 100) u107 107),Z657,Z657⟩,⟨(R Z1496 u94 94),Z5776,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2542 121),Z6606,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3931,(R Z7404 u80 80),Z3931,Z3931⟩⟩,⟨⟨Z897,Z5380,Z897,Z897⟩,⟨Z1744,Z5968,Z1744,Z1744⟩,⟨(R u126 Z2812 126),(R Z6785 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R (R (R Z4510 u63 63) u100 100) u127 127),(R Z7745 u28 28),(R (R (R Z4510 u63 63) u100 100) u127 127),(R (R (R Z4510 u63 63) u100 100) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4610 u107 107),Z7827,(R u65 Z21 65)⟩,⟨(R u84 Z945 84),Z5409,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z6016,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R (R Z2875 u103 103) u127 127),Z6831,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩⟩,⟨⟨(R Z297 u69 69),(R Z4847 u100 100),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u71 Z1172 71),Z5568,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z6208,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u116 Z3115 116),(R Z7000 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R Z543 u107 107),Z5010,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1375,(R Z5703 u100 100),Z1375,Z1375⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6424,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3498,(R Z7198 u80 80),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z725 7),Z5294,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1602 u127 127),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2634 u52 52) u179 179),Z6700,(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,⟨Z4082,(R Z7468 u80 80),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4706 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5450 u100 100),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1888,(R Z6062 u28 28),Z1888,Z1888⟩,⟨(R u57 Z2939 57),Z6865,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4881,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1221 84),(R (R Z5607 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6266,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u126 Z3304 126),(R (R Z7058 u28 28) u74 74),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z581,Z5040,Z581,Z581⟩,⟨Z1423,Z5740,Z1423,Z1423⟩,⟨Z2423,Z6510,Z2423,Z2423⟩,⟨Z3635,Z7258,Z3635,Z3635⟩⟩,⟨⟨Z776,Z5325,Z776,Z776⟩,⟨(R (R Z1658 u80 80) u94 94),(R (R Z5837 u63 63) u127 127),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2658,(R Z6732 u74 74),Z2658,Z2658⟩,⟨Z4275,(R Z7593 u28 28),Z4275,Z4275⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4768,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u85 Z1067 85),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R Z6112 u74 74) u80 80),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2958 121),(R Z6898 u74 74),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4921,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R (R Z5649 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2247,(R Z6324 u80 80),Z2247,Z2247⟩,⟨Z3357,(R (R Z7085 u28 28) u74 74),Z3357,Z3357⟩⟩,⟨⟨Z635,Z5206,Z635,Z635⟩,⟨Z1439,Z5762,Z1439,Z1439⟩,⟨(R u104 Z2488 104),(R Z6560 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3754,(R Z7303 u80 80),Z3754,Z3754⟩⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R (R (R Z5362 u63 63) u100 100) u127 127),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨Z1714,(R (R Z5865 u63 63) u127 127),Z1714,Z1714⟩,⟨(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),Z6756,(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2741 u21 21) u54 54) u61 61) u181 181)⟩,⟨Z4437,Z7705,Z4437,Z4437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4804 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,(R (R Z5508 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R Z6160 u74 74),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R Z6938 u80 80),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z459,Z4960,Z459,Z459⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5676 u100 100) u107 107),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2264,Z6370,Z2264,Z2264⟩,⟨Z3424,(R (R Z7133 u28 28) u74 74),Z3424,Z3424⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5264,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1556,Z5780,Z1556,Z1556⟩,⟨(R u121 Z2550 121),Z6626,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3967,(R Z7416 u80 80),Z3967,Z3967⟩⟩,⟨⟨(R u84 Z903 84),(R Z5386 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1757,Z5976,Z1757,Z1757⟩,⟨(R u126 Z2818 126),(R Z6790 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4551 u63 63) u127 127),(R Z7751 u28 28),(R (R Z4551 u63 63) u127 127),(R (R Z4551 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4566,(R Z7767 u28 28),(R u1 Z5 1)⟩,⟨Z908,Z5391,Z908,Z908⟩,⟨(R Z1762 u100 100),(R Z5990 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2829,Z6800,Z2829,Z2829⟩⟩,⟨⟨Z270,Z4832,Z270,Z270⟩,⟨(R u7 Z1137 7),Z5540,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2071 104),Z6178,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u121 Z3059 121),Z6952,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z493,Z4975,Z493,Z493⟩,⟨Z1358,(R Z5685 u100 100),Z1358,Z1358⟩,⟨Z2287,Z6390,Z2287,Z2287⟩,⟨Z3443,(R Z7145 u74 74),Z3443,Z3443⟩⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),Z5273,(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R Z1578 u63 63),(R (R Z5787 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6642,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4011,(R Z7441 u80 80),Z4011,Z4011⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4642,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z997 84),(R (R Z5416 u63 63) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1822,(R Z6030 u74 74),Z1822,Z1822⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z6841 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4859 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1191,Z5582,Z1191,Z1191⟩,⟨(R u121 Z2128 121),Z6224,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7019,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z548,Z5018,Z548,Z548⟩,⟨Z1384,Z5714,Z1384,Z1384⟩,⟨Z2339,Z6440,Z2339,Z2339⟩,⟨Z3506,Z7223,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5302 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1614,(R (R (R Z5815 u63 63) u107 107) u127 127),Z1614,Z1614⟩,⟨(R u116 Z2642 116),Z6715,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨(R (R Z4118 u63 63) u127 127),(R Z7522 u28 28),(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4731 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5463 u63 63) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1903,Z6076,Z1903,Z1903⟩,⟨(R u57 Z2947 57),(R Z6885 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4889,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1228,(R (R Z5616 u63 63) u127 127),Z1228,Z1228⟩,⟨Z2198,(R Z6294 u80 80),Z2198,Z2198⟩,⟨Z3318,(R (R Z7068 u74 74) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z597 u80 80),(R (R Z5046 u63 63) u127 127),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R u84 Z1428 84),Z5748,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2449 u103 103) u107 107),Z6530,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3649,Z7269,Z3649,Z3649⟩⟩,⟨⟨Z784,(R (R Z5339 u63 63) u127 127),Z784,Z784⟩,⟨(R u65 Z1689 65),(R (R Z5851 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R Z6738 u28 28) u74 74),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z4298,Z7609,Z4298,Z4298⟩⟩⟩,⟨⟨⟨Z141,Z4778,Z141,Z141⟩,⟨(R u85 (R Z1075 u69 69) 85),Z5494,(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R u104 Z1954 104),(R Z6128 u74 74),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2963 121),Z6913,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4937,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R Z5661 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2252,(R Z6340 u80 80),Z2252,Z2252⟩,⟨Z3378,(R Z7103 u74 74),Z3378,Z3378⟩⟩,⟨⟨(R Z647 u69 69),Z5215,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R Z5767 u63 63) u127 127),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1469 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2512 57),Z6576,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3823,Z7367,Z3823,Z3823⟩⟩,⟨⟨Z884,Z5371,Z884,Z884⟩,⟨Z1724,(R (R Z5872 u63 63) u127 127),Z1724,Z1724⟩,⟨(R u85 Z2764 85),(R Z6769 u28 28),(R u85 Z2764 85),(R u85 Z2764 85)⟩,⟨(R Z4470 u100 100),Z7729,(R Z4470 u100 100),(R Z4470 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4582,Z7779,(R u1 Z13 1)⟩,⟨Z928,Z5399,Z928,Z928⟩,⟨Z1768,Z5998,Z1768,Z1768⟩,⟨Z2848,Z6810,Z2848,Z2848⟩⟩,⟨⟨Z289,(R Z4839 u100 100),Z289,Z289⟩,⟨(R u7 Z1149 7),Z5549,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6190,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),Z6968,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z515,(R (R Z4990 u63 63) u127 127),Z515,Z515⟩,⟨(R (R Z1362 u28 28) u155 155),(R (R (R Z5692 u63 63) u100 100) u127 127),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R (R Z2292 u100 100) u107 107),Z6408,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3449,(R Z7154 u74 74),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z713 7),(R Z5277 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1582,(R Z5796 u107 107),Z1582,Z1582⟩,⟨(R u116 Z2599 116),Z6658,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z4026,(R (R Z7449 u28 28) u80 80),Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4654,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z1002 84),(R Z5431 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1843 u40 40) u52 52) u164 164),Z6040,(R (R (R Z1843 u40 40) u52 52) u164 164),(R (R (R Z1843 u40 40) u52 52) u164 164)⟩,⟨(R u104 Z2914 104),(R Z6847 u28 28),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u7 Z315 7),Z4866,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),(R (R Z5586 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2151,Z6242,Z2151,Z2151⟩,⟨(R u126 Z3200 126),(R Z7040 u74 74),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z555,(R Z5025 u107 107),Z555,Z555⟩,⟨Z1389,(R Z5723 u107 107),Z1389,Z1389⟩,⟨(R Z2346 u110 110),(R Z6496 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3548,Z7247,Z3548,Z3548⟩⟩,⟨⟨Z761,(R (R Z5309 u63 63) u127 127),Z761,Z761⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5822 u63 63) u127 127),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2647 116),(R Z6721 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨(R Z4218 u107 107),(R Z7578 u28 28),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4739 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1051 85),Z5470,(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R (R Z1920 u69 69) u103 103),Z6092,(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,⟨(R u121 Z2951 121),(R Z6890 u74 74),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4895,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R (R Z5631 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2212 u171 171),(R Z6306 u80 80),(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3323,(R (R Z7073 u74 74) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z620,Z5052,Z620,Z620⟩,⟨Z1432,(R Z5754 u107 107),Z1432,Z1432⟩,⟨Z2454,(R Z6542 u28 28),Z2454,Z2454⟩,⟨Z3665,Z7277,Z3665,Z3665⟩⟩,⟨⟨(R u1 Z827 1),(R Z5353 u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1698 65),Z5855,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6745 u74 74),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨(R (R Z4311 u63 63) u127 127),Z7629,(R (R Z4311 u63 63) u127 127),(R (R Z4311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4787 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R Z5498 u63 63) u127 127),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1100 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1962 104),(R Z6136 u74 74),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6925,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4947,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,(R Z5665 u100 100),Z1288,Z1288⟩,⟨Z2256,Z6352,Z2256,Z2256⟩,⟨Z3386,(R Z7121 u74 74),Z3386,Z3386⟩⟩,⟨⟨Z652,Z5233,Z652,Z652⟩,⟨Z1485,(R (R Z5773 u63 63) u127 127),Z1485,Z1485⟩,⟨(R u121 Z2535 121),Z6592,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3866,(R Z7400 u80 80),Z3866,Z3866⟩⟩,⟨⟨(R u84 Z891 84),Z5376,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1734,(R Z5960 u74 74),Z1734,Z1734⟩,⟨(R u126 Z2806 126),(R Z6782 u80 80),(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨(R Z4486 u100 100),(R Z7741 u28 28),(R Z4486 u100 100),(R Z4486 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4594 u107 107),Z7799,(R u1 Z17 1)⟩,⟨(R Z941 u20 20),Z5404,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1787,Z6006,Z1787,Z1787⟩,⟨Z2864,Z6817,Z2864,Z2864⟩⟩,⟨⟨(R Z294 u69 69),(R Z4844 u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u85 (R u71 Z1167 71) 85),Z5560,(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨Z2083,Z6200,Z2083,Z2083⟩,⟨(R u116 Z3105 116),(R Z6993 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z525,(R (R (R Z5001 u63 63) u100 100) u127 127),Z525,Z525⟩,⟨Z1370,(R Z5696 u100 100),Z1370,Z1370⟩,⟨Z2308,Z6416,Z2308,Z2308⟩,⟨Z3472,(R (R Z7192 u28 28) u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u7 Z720 7),Z5285,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1591,(R Z5803 u107 107),Z1591,Z1591⟩,⟨Z2626,Z6672,Z2626,Z2626⟩,⟨Z4058,(R Z7461 u80 80),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4671 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5446 u100 100),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1876,Z6052,Z1876,Z1876⟩,⟨(R u116 Z2922 116),Z6852,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4872 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1217,(R Z5596 u100 100),Z1217,Z1217⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6256 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3301 126),(R Z7046 u74 74),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z564,(R (R Z5035 u63 63) u127 127),Z564,Z564⟩,⟨Z1393,Z5736,Z1393,Z1393⟩,⟨Z2403,Z6504,Z2403,Z2403⟩,⟨Z3611,(R Z7253 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z772,(R Z5315 u100 100),Z772,Z772⟩,⟨(R Z1654 u94 94),Z5833,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2655,Z6728,Z2655,Z2655⟩,⟨(R Z4266 u100 100),(R Z7589 u28 28),(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4748,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u85 Z1058 85),(R Z5475 u107 107),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z1924,(R Z6104 u74 74),Z1924,Z1924⟩,⟨(R u121 Z2955 121),(R Z6894 u74 74),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4900 u63 63) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1251 57),(R (R Z5642 u63 63) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2244,(R Z6316 u80 80),Z2244,Z2244⟩,⟨Z3352,(R (R Z7079 u74 74) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z629,Z5198,Z629,Z629⟩,⟨Z1436,(R Z5758 u107 107),Z1436,Z1436⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z6554 u28 28),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3725,(R Z7298 u80 80),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z847 65),(R Z5359 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R (R Z5861 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2719,Z6751,Z2719,Z2719⟩,⟨Z4429,(R Z7691 u28 28),Z4429,Z4429⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z4798 u63 63) u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u85 Z1105 85),(R (R Z5505 u63 63) u127 127),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R Z1975 u110 110),(R Z6148 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u57 Z3021 57),(R Z6935 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z452,Z4956,Z452,Z452⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z5671 u63 63) u100 100) u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2260,(R Z6364 u28 28),Z2260,Z2260⟩,⟨Z3413,(R (R Z7129 u28 28) u74 74),Z3413,Z3413⟩⟩,⟨⟨Z663,(R Z5254 u100 100),Z663,Z663⟩,⟨Z1553,Z5777,Z1553,Z1553⟩,⟨(R u121 Z2544 121),Z6614,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3935,(R Z7412 u80 80),Z3935,Z3935⟩⟩,⟨⟨Z899,(R (R Z5381 u63 63) u127 127),Z899,Z899⟩,⟨Z1746,(R Z5970 u80 80),Z1746,Z1746⟩,⟨(R u126 Z2813 126),(R Z6786 u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4514,(R Z7747 u28 28),Z4514,Z4514⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4614 u107 107),Z7837,(R u65 Z22 65)⟩,⟨(R u84 Z947 84),Z5410,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1814 u100 100) u103 103),Z6018,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6833,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4848 u63 63) u100 100) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1174 71),(R (R Z5571 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2115 121),Z6212,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3116,Z7006,Z3116,Z3116⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z5011 u63 63) u127 127),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1377,(R (R (R Z5704 u63 63) u100 100) u127 127),Z1377,Z1377⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6426,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3500,Z7208,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),Z5296,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1603 u127 127),(R Z5808 u107 107),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2635 u52 52) u179 179),Z6706,(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,⟨Z4083,(R Z7470 u80 80),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4707 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1010 84),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1893,Z6066,Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z6866,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4882 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R Z5608 u107 107),Z1222,Z1222⟩,⟨(R (R Z2187 u74 74) u110 110),Z6268,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u126 Z3305 126),(R Z7059 u74 74),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z582,(R (R Z5041 u63 63) u127 127),Z582,Z582⟩,⟨Z1424,Z5741,Z1424,Z1424⟩,⟨(R Z2425 u63 63),Z6512,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3642,Z7261,Z3642,Z3642⟩⟩,⟨⟨Z777,(R (R Z5326 u63 63) u127 127),Z777,Z777⟩,⟨Z1659,Z5841,Z1659,Z1659⟩,⟨Z2659,(R (R Z6733 u74 74) u80 80),Z2659,Z2659⟩,⟨Z4283,(R Z7594 u28 28),Z4283,Z4283⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4769,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 (R Z1070 u69 69) 85),Z5484,(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6114 u74 74),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2959 121),(R Z6900 u74 74),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4927,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5650,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2248,(R Z6328 u80 80),Z2248,Z2248⟩,⟨Z3372,(R Z7096 u74 74),Z3372,Z3372⟩⟩,⟨⟨Z638,(R (R Z5207 u63 63) u127 127),Z638,Z638⟩,⟨(R u84 Z1440 84),Z5763,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u104 Z2497 104),(R Z6566 u28 28),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3756,(R Z7322 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z864,Z5363,Z864,Z864⟩,⟨Z1717,(R (R Z5867 u63 63) u127 127),Z1717,Z1717⟩,⟨(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),Z6757,(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2743 u21 21) u54 54) u61 61) u181 181)⟩,⟨Z4446,Z7708,Z4446,Z4446⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4812 u63 63) u127 127),Z247,Z247⟩,⟨Z1118,(R Z5509 u100 100),Z1118,Z1118⟩,⟨(R u7 Z1995 7),(R Z6168 u74 74),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),(R Z6939 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z460,Z4962,Z460,Z460⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5677 u100 100) u107 107),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2266,Z6374,Z2266,Z2266⟩,⟨Z3425,(R (R Z7134 u28 28) u74 74),Z3425,Z3425⟩⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),Z5266,(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1558,Z5781,Z1558,Z1558⟩,⟨Z2556,Z6628,Z2556,Z2556⟩,⟨Z3974,(R Z7420 u80 80),Z3974,Z3974⟩⟩,⟨⟨(R u84 Z904 84),(R Z5387 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1758,Z5978,Z1758,Z1758⟩,⟨Z2821,(R Z6792 u80 80),Z2821,Z2821⟩,⟨(R Z4554 u107 107),(R Z7753 u28 28),(R Z4554 u107 107),(R Z4554 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4570,Z7769,(R u1 Z6 1)⟩,⟨Z909,Z5393,Z909,Z909⟩,⟨(R Z1764 u100 100),(R Z5992 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2831,Z6807,Z2831,Z2831⟩⟩,⟨⟨Z271,Z4835,Z271,Z271⟩,⟨(R u7 Z1139 7),Z5544,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2072 104),Z6180,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6961 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z499,Z4977,Z499,Z499⟩,⟨Z1359,(R (R (R Z5686 u63 63) u100 100) u127 127),Z1359,Z1359⟩,⟨(R (R Z2289 u100 100) u107 107),Z6398,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3445,(R Z7148 u74 74),Z3445,Z3445⟩⟩,⟨⟨Z705,Z5274,Z705,Z705⟩,⟨(R Z1579 u63 63),(R (R Z5788 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z6644,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R Z4014 u107 107),(R (R Z7444 u28 28) u80 80),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4646 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),(R (R Z5417 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1827,(R Z6032 u74 74),Z1827,Z1827⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z6842 u28 28),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z309 7),Z4861,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1197,(R (R Z5583 u63 63) u127 127),Z1197,Z1197⟩,⟨(R Z2131 u107 107),Z6232,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7031,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z550,Z5019,Z550,Z550⟩,⟨Z1385,Z5715,Z1385,Z1385⟩,⟨(R Z2342 u110 110),Z6446,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3545,Z7226,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),Z5303,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z5816 u63 63) u107 107) u127 127),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R u116 Z2644 116),(R Z6716 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨(R (R Z4119 u63 63) u127 127),(R Z7527 u28 28),(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4734,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5466,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1905,Z6080,Z1905,Z1905⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z6886 u74 74) u80 80),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u7 Z337 7),Z4891,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1232,(R Z5618 u107 107),Z1232,Z1232⟩,⟨Z2207,(R Z6296 u80 80),Z2207,Z2207⟩,⟨Z3319,(R (R Z7069 u74 74) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R (R Z598 u74 74) u80 80),Z5047,(R (R Z598 u74 74) u80 80),(R (R Z598 u74 74) u80 80)⟩,⟨(R u84 Z1429 84),(R (R Z5749 u63 63) u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6532,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3651,Z7272,Z3651,Z3651⟩⟩,⟨⟨Z811,(R Z5340 u100 100),Z811,Z811⟩,⟨(R u65 Z1692 65),(R (R Z5852 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2697 116),(R Z6740 u74 74),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z4299,Z7611,Z4299,Z4299⟩⟩⟩,⟨⟨⟨Z152,Z4782,Z152,Z152⟩,⟨Z1076,Z5495,Z1076,Z1076⟩,⟨Z1956,(R (R Z6130 u28 28) u74 74),Z1956,Z1956⟩,⟨(R u121 Z2964 121),(R Z6922 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4940 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,(R Z6346 u80 80),Z2253,Z2253⟩,⟨Z3382,(R Z7106 u74 74),Z3382,Z3382⟩⟩,⟨⟨(R Z649 u69 69),Z5219,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z5768,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2515 57),Z6580,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3824,Z7370,Z3824,Z3824⟩⟩,⟨⟨(R Z885 u20 20),(R (R Z5372 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1726,Z5954,Z1726,Z1726⟩,⟨Z2766,Z6773,Z2766,Z2766⟩,⟨(R Z4473 u100 100),(R Z7733 u28 28),(R Z4473 u100 100),(R Z4473 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4586 u63 63) u127 127),Z7791,(R u1 Z14 1)⟩,⟨Z935,Z5401,Z935,Z935⟩,⟨Z1770,Z6000,Z1770,Z1770⟩,⟨(R Z2850 u63 63),Z6812,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z290,(R (R Z4840 u100 100) u107 107),Z290,Z290⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z5550 u63 63) u127 127),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6192,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z6984,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z518,(R Z4992 u100 100),Z518,Z518⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5693 u100 100),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z6410 u28 28),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3469,(R Z7155 u74 74),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z714 7),(R Z5281 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1584,(R Z5798 u107 107),Z1584,Z1584⟩,⟨(R u116 Z2602 116),Z6662,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z4030,(R (R Z7450 u28 28) u80 80),Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z35,Z4658,Z35,Z35⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5437,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R (R Z1844 u40 40) u52 52) u164 164),(R Z6044 u80 80),(R (R (R Z1844 u40 40) u52 52) u164 164),(R (R (R Z1844 u40 40) u52 52) u164 164)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z6848,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4867 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1207 u20 20),(R Z5588 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6244,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3201 126),(R Z7042 u74 74),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z557,(R Z5027 u107 107),Z557,Z557⟩,⟨Z1390,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1390,Z1390⟩,⟨Z2347,Z6498,Z2347,Z2347⟩,⟨Z3550,(R Z7248 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z764,Z5310,Z764,Z764⟩,⟨Z1637,Z5824,Z1637,Z1637⟩,⟨(R u116 Z2649 116),Z6723,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z4239,Z7580,Z4239,Z4239⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4741,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1053 85),Z5471,(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R (R Z1921 u69 69) u103 103),Z6098,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,⟨(R u121 Z2952 121),(R (R Z6891 u28 28) u74 74),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4896,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1244 57),Z5636,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2213 u171 171),(R Z6308 u80 80),(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3325,(R (R Z7074 u74 74) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z621,(R (R Z5053 u63 63) u127 127),Z621,Z621⟩,⟨Z1433,(R Z5755 u107 107),Z1433,Z1433⟩,⟨Z2461,(R Z6544 u28 28),Z2461,Z2461⟩,⟨Z3666,Z7282,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5354 u100 100) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R (R Z5856 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6747 u74 74),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z4319,(R Z7688 u28 28),Z4319,Z4319⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4793,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),Z5500,(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u21 21) u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1963 104),(R Z6138 u74 74),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6928,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z443,Z4948,Z443,Z443⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5668 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2257,Z6358,Z2257,Z2257⟩,⟨Z3388,(R Z7122 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z653,Z5245,Z653,Z653⟩,⟨(R u85 Z1487 85),Z5774,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2538 121),Z6600,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3868,(R Z7402 u80 80),Z3868,Z3868⟩⟩,⟨⟨(R u84 Z892 84),Z5377,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1736,Z5962,Z1736,Z1736⟩,⟨(R u126 Z2807 126),(R (R Z6783 u28 28) u80 80),(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨(R Z4490 u100 100),(R Z7742 u28 28),(R Z4490 u100 100),(R Z4490 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4595 u107 107),Z7800,(R u1 Z18 1)⟩,⟨(R Z942 u20 20),Z5406,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1788,Z6008,Z1788,Z1788⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z6829 u28 28),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4845 u100 100),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u85 (R u71 Z1169 71) 85),Z5562,(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u57 Z2086 57),Z6202,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u116 Z3106 116),(R Z6994 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z540,Z5002,Z540,Z540⟩,⟨Z1372,(R (R (R Z5697 u63 63) u100 100) u127 127),Z1372,Z1372⟩,⟨Z2310,Z6418,Z2310,Z2310⟩,⟨Z3488,(R Z7194 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R u7 Z722 7),Z5288,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1600,(R Z5804 u107 107),Z1600,Z1600⟩,⟨Z2631,Z6690,Z2631,Z2631⟩,⟨Z4062,(R Z7464 u80 80),Z4062,Z4062⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4690 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),(R Z5447 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1879,Z6058,Z1879,Z1879⟩,⟨(R u116 (R u104 Z2923 104) 116),Z6857,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4874 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1219 84),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2164,Z6260,Z2164,Z2164⟩,⟨(R u126 Z3302 126),(R Z7049 u74 74),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z5036,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1421,(R (R Z5737 u63 63) u127 127),Z1421,Z1421⟩,⟨Z2406,Z6506,Z2406,Z2406⟩,⟨Z3613,(R Z7254 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z774,Z5317,Z774,Z774⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5834 u63 63) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2656,Z6730,Z2656,Z2656⟩,⟨Z4271,(R Z7590 u28 28),Z4271,Z4271⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4749,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u85 Z1060 85),(R Z5478 u107 107),(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨Z1931,(R Z6108 u74 74),Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R Z6895 u74 74),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4902 u63 63) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1253 57),(R (R Z5646 u63 63) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2245,(R Z6318 u80 80),Z2245,Z2245⟩,⟨Z3353,(R Z7082 u74 74),Z3353,Z3353⟩⟩,⟨⟨Z631,Z5202,Z631,Z631⟩,⟨(R u84 Z1437 84),(R Z5759 u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R Z6556 u28 28),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3727,(R Z7299 u80 80),Z3727,Z3727⟩⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R Z5360 u100 100),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1706,(R (R Z5862 u63 63) u127 127),Z1706,Z1706⟩,⟨Z2731,Z6753,Z2731,Z2731⟩,⟨Z4430,(R Z7693 u28 28),Z4430,Z4430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4800,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 Z1108 85),Z5506,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R u7 Z1990 7),(R Z6154 u74 74),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3022 57),(R (R Z6936 u28 28) u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z453,(R Z4957 u107 107),Z453,Z453⟩,⟨(R Z1336 u94 94),(R (R Z5673 u100 100) u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2261,Z6366,Z2261,Z2261⟩,⟨Z3415,(R (R Z7130 u28 28) u74 74),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5256 u100 100),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1554,(R (R Z5778 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u121 Z2547 121),Z6618,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z3939 u107 107),(R (R Z7413 u28 28) u80 80),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R u84 Z901 84),(R Z5384 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1755,(R Z5972 u80 80),Z1755,Z1755⟩,⟨(R u126 Z2815 126),(R Z6787 u80 80),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z4530,(R Z7748 u28 28),Z4530,Z4530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z948 84),(R (R Z5411 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z6020,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R (R Z2877 u103 103) u127 127),Z6835,(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩⟩,⟨⟨(R u7 Z304 7),Z4849,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1175 71),Z5575,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2117 121),Z6218,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 Z3117 116),Z7009,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R Z545 u107 107),Z5015,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1378,(R (R (R Z5706 u63 63) u100 100) u127 127),Z1378,Z1378⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6428,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3501,Z7211,Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5297 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1604 u127 127),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2636 u52 52) u179 179),Z6708,(R (R Z2636 u52 52) u179 179),(R (R Z2636 u52 52) u179 179)⟩,⟨Z4094,(R Z7471 u80 80),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4718 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5455 u107 107),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1894,Z6068,Z1894,Z1894⟩,⟨(R u57 Z2941 57),Z6873,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4886,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨Z1223,Z5611,Z1223,Z1223⟩,⟨(R (R Z2188 u74 74) u110 110),Z6272,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u126 Z3306 126),(R Z7060 u74 74),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z593 u74 74) u80 80),Z5042,(R (R Z593 u74 74) u80 80),(R (R Z593 u74 74) u80 80)⟩,⟨(R u84 Z1425 84),(R (R Z5742 u63 63) u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2427 u63 63),Z6518,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3644,Z7262,Z3644,Z3644⟩⟩,⟨⟨Z779,Z5333,Z779,Z779⟩,⟨(R u1 Z1663 1),(R (R Z5842 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,(R Z6734 u74 74),Z2665,Z2665⟩,⟨Z4286,(R Z7596 u28 28),Z4286,Z4286⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4772 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R (R Z5487 u63 63) u127 127),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6118 u74 74),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2960 121),(R Z6907 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4933,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1271 121),(R (R Z5652 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2249,(R Z6334 u80 80),Z2249,Z2249⟩,⟨Z3373,(R (R Z7097 u28 28) u74 74),Z3373,Z3373⟩⟩,⟨⟨Z641,(R Z5210 u100 100),Z641,Z641⟩,⟨Z1443,Z5764,Z1443,Z1443⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6568 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,⟨Z3765,Z7352,Z3765,Z3765⟩⟩,⟨⟨Z869,(R Z5364 u107 107),Z869,Z869⟩,⟨Z1718,(R (R Z5868 u63 63) u127 127),Z1718,Z1718⟩,⟨(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),Z6760,(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181),(R (R (R (R Z2744 u21 21) u54 54) u61 61) u181 181)⟩,⟨Z4454,Z7709,Z4454,Z4454⟩⟩⟩,⟨⟨⟨Z267,Z4824,Z267,Z267⟩,⟨(R Z1128 u94 94),Z5517,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1996 7),Z6172,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3043 u63 63),(R Z6940 u80 80),(R Z3043 u63 63),(R Z3043 u63 63)⟩⟩,⟨⟨Z461,(R (R Z4965 u63 63) u127 127),Z461,Z461⟩,⟨Z1341,(R (R Z5678 u100 100) u107 107),Z1341,Z1341⟩,⟨Z2280,Z6378,Z2280,Z2280⟩,⟨Z3427,(R (R Z7136 u28 28) u74 74),Z3427,Z3427⟩⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R Z5267 u63 63) u127 127),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨Z1564,(R (R Z5782 u63 63) u127 127),Z1564,Z1564⟩,⟨Z2560,Z6630,Z2560,Z2560⟩,⟨Z3986,(R (R Z7434 u28 28) u80 80),Z3986,Z3986⟩⟩,⟨⟨(R u84 Z905 84),(R Z5388 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1759 u100 100),Z5980,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2825,Z6795,Z2825,Z2825⟩,⟨(R Z4555 u107 107),(R Z7755 u28 28),(R Z4555 u107 107),(R Z4555 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4574,Z7772,(R u1 Z7 1)⟩,⟨Z915,(R (R Z5396 u63 63) u127 127),Z915,Z915⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨Z2832,(R Z6808 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z287,(R (R Z4837 u63 63) u127 127),Z287,Z287⟩,⟨(R u7 Z1146 7),Z5545,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 Z2076 104),Z6182,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3071,Z6963,Z3071,Z3071⟩⟩,⟨⟨Z503,(R (R Z4978 u63 63) u127 127),Z503,Z503⟩,⟨Z1360,(R Z5687 u100 100),Z1360,Z1360⟩,⟨(R (R Z2290 u100 100) u107 107),Z6400,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3446,(R Z7149 u74 74),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),Z5275,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1580,(R Z5794 u107 107),Z1580,Z1580⟩,⟨(R u116 Z2589 116),Z6650,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z4019,(R (R Z7445 u28 28) u80 80),Z4019,Z4019⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4647 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5429,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1833,Z6034,Z1833,Z1833⟩,⟨(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R Z6844 u28 28),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z312 7),Z4862,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1202,Z5584,Z1202,Z1202⟩,⟨Z2136,(R Z6236 u80 80),Z2136,Z2136⟩,⟨(R u126 Z3195 126),(R (R Z7038 u74 74) u80 80),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z551,(R (R Z5020 u63 63) u127 127),Z551,Z551⟩,⟨Z1386,(R (R Z5716 u63 63) u127 127),Z1386,Z1386⟩,⟨(R Z2344 u110 110),Z6448,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3546,Z7241,Z3546,Z3546⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5306 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5817,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2645 116),Z6718,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z4211,(R Z7530 u28 28),Z4211,Z4211⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4736,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5468,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1914,Z6086,Z1914,Z1914⟩,⟨(R u121 Z2949 121),(R Z6887 u74 74),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4892,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R Z5623 u107 107),Z1235,Z1235⟩,⟨Z2209,(R Z6298 u80 80),Z2209,Z2209⟩,⟨Z3321,(R (R Z7071 u74 74) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z599,Z5048,Z599,Z599⟩,⟨Z1430,(R (R Z5752 u63 63) u127 127),Z1430,Z1430⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),(R Z6536 u28 28),(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3661,Z7274,Z3661,Z3661⟩⟩,⟨⟨(R u1 Z814 1),Z5348,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5853,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6741 u74 74),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨(R (R Z4309 u63 63) u127 127),Z7614,(R (R Z4309 u63 63) u127 127),(R (R Z4309 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4783 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1088,Z5496,Z1088,Z1088⟩,⟨Z1957,(R (R Z6132 u28 28) u74 74),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6923,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4941,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R (R Z5663 u100 100) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,(R Z6348 u80 80),Z2254,Z2254⟩,⟨Z3384,(R (R Z7118 u28 28) u74 74),Z3384,Z3384⟩⟩,⟨⟨(R Z650 u69 69),Z5220,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),Z5770,(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u21 21) u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),Z6586,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3850,Z7379,Z3850,Z3850⟩⟩,⟨⟨(R Z887 u20 20),(R Z5373 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1729,Z5956,Z1729,Z1729⟩,⟨(R u126 Z2800 126),(R Z6779 u80 80),(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨(R (R Z4478 u100 100) u107 107),(R Z7734 u28 28),(R (R Z4478 u100 100) u107 107),(R (R Z4478 u100 100) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4590 u107 107),Z7793,(R u1 Z15 1)⟩,⟨(R Z938 u20 20),(R (R Z5402 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1771,Z6002,Z1771,Z1771⟩,⟨(R Z2851 u63 63),Z6814,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z292,(R Z4842 u100 100),Z292,Z292⟩,⟨(R u71 Z1163 71),(R Z5552 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z6194 u28 28),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z6989,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z519,(R Z4999 u100 100),Z519,Z519⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5694 u100 100),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R Z2294 u100 100),(R Z6412 u28 28),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3470,(R Z7157 u74 74),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z716 7),(R Z5282 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1585,(R Z5800 u107 107),Z1585,Z1585⟩,⟨Z2611,Z6664,Z2611,Z2611⟩,⟨Z4042,(R (R Z7452 u28 28) u80 80),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4666,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),(R (R Z5442 u63 63) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1871,Z6046,Z1871,Z1871⟩,⟨(R u104 Z2920 104),Z6849,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4869 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1209 84),(R (R Z5589 u100 100) u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6250,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3204 126),(R (R Z7043 u28 28) u74 74),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z559,Z5030,Z559,Z559⟩,⟨Z1391,Z5730,Z1391,Z1391⟩,⟨Z2401,Z6500,Z2401,Z2401⟩,⟨Z3609,(R Z7249 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z770,(R (R Z5311 u63 63) u127 127),Z770,Z770⟩,⟨Z1641,(R (R Z5827 u63 63) u127 127),Z1641,Z1641⟩,⟨Z2651,Z6724,Z2651,Z2651⟩,⟨(R (R Z4251 u63 63) u127 127),Z7587,(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4745,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u85 Z1054 85),(R (R Z5472 u63 63) u127 127),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R Z1922 u69 69),Z6100,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2953 121),(R Z6892 u74 74),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4897 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1245 57),(R (R Z5637 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2242,(R (R Z6310 u28 28) u80 80),Z2242,Z2242⟩,⟨Z3326,(R (R Z7075 u74 74) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z625,(R (R Z5055 u63 63) u127 127),Z625,Z625⟩,⟨(R u84 Z1434 84),(R Z5756 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z6546 u28 28),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3668,(R Z7293 u80 80),Z3668,Z3668⟩⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5356 u100 100),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨(R u65 Z1701 65),Z5858,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6749 u80 80),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨(R (R Z4367 u63 63) u127 127),(R Z7689 u28 28),(R (R Z4367 u63 63) u127 127),(R (R Z4367 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4794,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5502 u63 63) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1966 104),(R Z6142 u74 74),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3018,(R Z6932 u80 80),Z3018,Z3018⟩⟩,⟨⟨Z446,Z4950,Z446,Z446⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5669 u100 100),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2258,Z6360,Z2258,Z2258⟩,⟨Z3390,(R Z7124 u74 74),Z3390,Z3390⟩⟩,⟨⟨Z654,(R Z5248 u100 100),Z654,Z654⟩,⟨(R u85 Z1490 85),Z5775,(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u121 Z2541 121),Z6602,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3895,(R Z7403 u80 80),Z3895,Z3895⟩⟩,⟨⟨(R u84 Z894 84),Z5378,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1743,Z5964,Z1743,Z1743⟩,⟨(R u126 Z2809 126),(R Z6784 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨(R Z4498 u100 100),(R Z7744 u28 28),(R Z4498 u100 100),(R Z4498 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4602 u107 107),Z7812,(R u65 Z19 65)⟩,⟨Z943,(R (R Z5407 u63 63) u127 127),Z943,Z943⟩,⟨Z1791,Z6014,Z1791,Z1791⟩,⟨(R Z2873 u127 127),Z6830,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4846 u100 100),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R (R Z5565 u63 63) u127 127),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u57 Z2089 57),Z6206,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 Z3114 116),(R Z6997 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R Z541 u107 107),Z5008,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1373,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1373,Z1373⟩,⟨Z2313,Z6422,Z2313,Z2313⟩,⟨Z3489,(R Z7195 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5291 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1601 u127 127),(R Z5805 u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2632,Z6698,Z2632,Z2632⟩,⟨Z4079,(R Z7465 u80 80),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4691 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),(R Z5448 u100 100),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1885,Z6060,Z1885,Z1885⟩,⟨(R u104 Z2924 104),Z6860,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4875 u63 63) u107 107) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1220 84),Z5606,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2183 u110 110),Z6264,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u126 Z3303 126),(R Z7050 u74 74),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z580,Z5038,Z580,Z580⟩,⟨(R u84 Z1422 84),Z5739,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2408,Z6508,Z2408,Z2408⟩,⟨Z3633,(R Z7256 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z775,Z5320,Z775,Z775⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5836 u63 63) u127 127),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2657,(R Z6731 u74 74),Z2657,Z2657⟩,⟨Z4274,(R Z7591 u28 28),Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4750 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u85 Z1062 85),(R Z5479 u107 107),(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R Z6110 u74 74) u80 80),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2957 121),(R Z6897 u74 74),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,(R (R Z4903 u63 63) u127 127),Z387,Z387⟩,⟨(R u121 Z1265 121),Z5648,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2246,(R Z6322 u80 80),Z2246,Z2246⟩,⟨Z3355,(R Z7084 u74 74),Z3355,Z3355⟩⟩,⟨⟨Z632,Z5204,Z632,Z632⟩,⟨(R u84 Z1438 84),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u104 Z2485 104),(R Z6558 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3752,(R Z7300 u80 80),Z3752,Z3752⟩⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z5361 u100 100),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1712,Z5863,Z1712,Z1712⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6754 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨(R Z4434 u107 107),(R Z7696 u28 28),(R Z4434 u107 107),(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4803,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 Z1112 85),(R (R Z5507 u63 63) u127 127),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R u7 Z1992 7),(R Z6158 u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),(R Z6937 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z456,Z4958,Z456,Z456⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5674 u100 100) u107 107),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2262,Z6368,Z2262,Z2262⟩,⟨Z3422,(R (R Z7131 u28 28) u74 74),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z5257 u63 63) u100 100) u127 127),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1555,Z5779,Z1555,Z1555⟩,⟨(R u121 Z2548 121),Z6620,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3947,(R Z7415 u80 80),Z3947,Z3947⟩⟩,⟨⟨(R u84 Z902 84),(R Z5385 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1756,Z5974,Z1756,Z1756⟩,⟨(R u126 Z2816 126),(R Z6789 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4539,(R Z7750 u28 28),Z4539,Z4539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z952 84),Z5413,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1817 u103 103) u107 107),Z6026,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2878,(R Z6839 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z305 7),Z4853,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,(R (R Z5576 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z6220,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3120,Z7016,Z3120,Z3120⟩⟩,⟨⟨Z546,Z5016,Z546,Z546⟩,⟨Z1379,(R (R (R Z5707 u63 63) u100 100) u127 127),Z1379,Z1379⟩,⟨Z2334,Z6434,Z2334,Z2334⟩,⟨Z3503,(R Z7217 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),Z5299,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1605 u127 127),(R Z5812 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R Z2638 u52 52) u179 179),(R Z6713 u74 74),(R (R Z2638 u52 52) u179 179),(R (R Z2638 u52 52) u179 179)⟩,⟨Z4098,(R Z7473 u80 80),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4727 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5461,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1897,Z6070,Z1897,Z1897⟩,⟨(R u57 Z2945 57),Z6878,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,Z4887,Z334,Z334⟩,⟨(R u84 Z1225 84),Z5613,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2194,Z6284,Z2194,Z2194⟩,⟨(R Z3315 u127 127),(R Z7061 u74 74),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R Z594 u74 74) u80 80),Z5043,(R (R Z594 u74 74) u80 80),(R (R Z594 u74 74) u80 80)⟩,⟨Z1426,Z5744,Z1426,Z1426⟩,⟨Z2431,Z6522,Z2431,Z2431⟩,⟨Z3645,Z7265,Z3645,Z3645⟩⟩,⟨⟨Z780,Z5334,Z780,Z780⟩,⟨(R u1 Z1666 1),(R (R Z5846 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2693 116),(R Z6735 u74 74),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z4290,Z7605,Z4290,Z4290⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4774,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 (R Z1073 u69 69) 85),Z5490,(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R u104 Z1951 104),(R Z6120 u74 74),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2961 121),Z6909,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4935,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1274 121),(R Z5659 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2250,(R Z6336 u80 80),Z2250,Z2250⟩,⟨Z3375,(R Z7099 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z644,(R Z5213 u107 107),Z644,Z644⟩,⟨Z1447,Z5765,Z1447,Z1447⟩,⟨Z2507,Z6570,Z2507,Z2507⟩,⟨Z3818,(R Z7354 u28 28),Z3818,Z3818⟩⟩,⟨⟨Z873,Z5367,Z873,Z873⟩,⟨Z1720,(R (R Z5870 u63 63) u127 127),Z1720,Z1720⟩,⟨(R u85 Z2758 85),Z6761,(R u85 Z2758 85),(R u85 Z2758 85)⟩,⟨(R (R Z4465 u63 63) u127 127),Z7714,(R (R Z4465 u63 63) u127 127),(R (R Z4465 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4825 u63 63) u127 127),Z268,Z268⟩,⟨Z1129,(R (R Z5520 u63 63) u127 127),Z1129,Z1129⟩,⟨(R u7 Z1997 7),(R Z6174 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),(R Z6942 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z462,Z4972,Z462,Z462⟩,⟨Z1352,(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),Z1352,Z1352⟩,⟨Z2281,Z6380,Z2281,Z2281⟩,⟨Z3428,(R Z7141 u74 74),Z3428,Z3428⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5268 u107 107),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1574,Z5784,Z1574,Z1574⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z6632,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨(R Z4002 u100 100),(R Z7436 u80 80),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩,⟨⟨(R u84 Z906 84),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1760 u100 100),Z5986,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2826,(R Z6796 u28 28),Z2826,Z2826⟩,⟨Z4559,(R Z7763 u28 28),Z4559,Z4559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31389 ok31389)
