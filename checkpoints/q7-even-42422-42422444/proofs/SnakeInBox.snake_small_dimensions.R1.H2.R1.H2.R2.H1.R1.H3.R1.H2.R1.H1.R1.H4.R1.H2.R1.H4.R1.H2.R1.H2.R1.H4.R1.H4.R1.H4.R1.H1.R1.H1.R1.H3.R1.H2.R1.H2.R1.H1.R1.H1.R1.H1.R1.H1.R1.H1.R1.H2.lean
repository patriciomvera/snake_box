import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s24431 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 16644030584) (lf 155653) (lf 155653)) (node (lf 103915460059301) (lf 8412724216084984234060) (lf 103915460059301) (lf 103915460059301)) (node (lf 1761367) (lf 936823494652723208) (lf 1761367) (lf 1761367)) (node (lf 3309863) (lf 882809985267433534) (lf 3309863) (lf 3309863))) (node (node (lf 112710479126669) (lf 94565114118188) (lf 112710479126669) (lf 112710479126669)) (node (lf 7010591510958326464662) (lf 126452293828710) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876069) (lf 828747003226963980) (lf 1876069) (lf 1876069)) (lf 3449251)) (node (node (lf 100615985488019) (lf 1116992771199549494) (lf 100615985488019) (lf 100615985488019)) (node (lf 15235326147) (lf 1130500273828397082) (lf 15235326147) (lf 15235326147)) (node (lf 7449960551) (lf 1044936278552674324) (lf 7449960551) (lf 7449960551)) (lf 10469572636)) (node (node (lf 11611185315) (lf 125351842578490) (lf 11611185315) (lf 11611185315)) (node (lf 44535388921925) (lf 1130534360165761072) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712016057) (lf 828759099599880230) (lf 16712016057) (lf 16712016057)) (lf 123158187999296))) (node (node (node (lf 1597579) (lf 1116978477548388380) (lf 1597579) (lf 1597579)) (node (lf 909355) (lf 116556689178708) (lf 909355) (lf 909355)) (node (lf 1794139) (lf 828759097586614280) (lf 1794139) (lf 1794139)) (node (lf 3506497) (lf 8560226106682844512324) (lf 3506497) (lf 3506497))) (node (node (lf 1695879) (lf 1035922479812231212) (lf 1695879) (lf 1695879)) (node (lf 34638576050203) (lf 1130500272620437512) (lf 34638576050203) (lf 34638576050203)) (node (lf 108203214782563847118798918) (lf 792710504929165324) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 12214951990)) (node (node (lf 8043492070650799079562) (lf 954863185017077814) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907840311491) (lf 16845094944) (lf 125907840311491) (lf 125907840311491)) (node (lf 974899) (lf 882806692101259286) (lf 974899) (lf 974899)) (lf 116559775957036)) (node (node (lf 6912663591) (lf 954868682575216704) (lf 6912663591) (lf 6912663591)) (node (lf 936861435992506508) (lf 134702925660222) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1720444884563509310) (lf 1071947978161831974) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 116561923440716))) (node (node (node (lf 9463472261) (lf 9150566931048665137180) (lf 9463472261) (lf 9463472261)) (node (lf 12282405043) (lf 1117010363386036310) (lf 12282405043) (lf 12282405043)) (node (lf 15101304989) (lf 8560145008904202862600) (lf 15101304989) (lf 15101304989)) (lf 3178833)) (node (node (lf 12013707411) (lf 1116991671687921716) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956087) (lf 1130488178260787212) (lf 69823350956087) (lf 69823350956087)) (node (lf 66528037642343) (lf 8559964871516177481748) (lf 66528037642343) (lf 66528037642343)) (lf 918833289358835764)) (node (node (lf 121506572181645) (lf 100063075188790) (lf 121506572181645) (lf 121506572181645)) (node (lf 1468229559387750471) (lf 134701315047462) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1859795) (lf 936849887898239002) (lf 1859795) (lf 1859795)) (lf 12080463924)) (node (node (lf 12416589989) (lf 1035933475868033088) (lf 12416589989) (lf 12416589989)) (node (lf 123709085573325) (lf 138004682096710) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227913) (lf 1071957878195994672) (lf 3227913) (lf 3227913)) (lf 136353669906516))) (node (node (node (lf 145140366778372) (lf 819749697295401004) (lf 145140366778372) (lf 145140366778372)) (node (lf 1499191) (lf 123152819372128) (lf 1499191) (lf 1499191)) (node (lf 1585320401457250336) (lf 6051198665889813790732) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3318163)) (node (node (lf 117110136283283) (lf 1026919679543509044) (lf 117110136283283) (lf 117110136283283)) (node (lf 106115691389105) (lf 1103509461987557396) (lf 106115691389105) (lf 106115691389105)) (node (lf 876645) (lf 909808493555613716) (lf 876645) (lf 876645)) (lf 1035953267949748324)) (node (node (lf 1297089473536073756) (lf 1008918473160097850) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 1663051) (lf 1130517867088445482) (lf 1663051) (lf 1663051)) (node (lf 7986798679) (lf 114354578571296) (lf 7986798679) (lf 7986798679)) (lf 12885426234)) (node (node (lf 1400875) (lf 119855223881800) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 6493920521460625080328) (lf 14698602707) (lf 14698602707)) (node (lf 3326231) (lf 909834889216999492) (lf 3326231) (lf 3326231)) (lf 15033303136)))) (node (node (node (node (lf 548883) (lf 6715425576528734748700) (lf 548883) (lf 548883)) (node (lf 103915460010125) (lf 112157703094348) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430134423) (lf 6493992579054663139336) (lf 14430134423) (lf 14430134423)) (node (lf 3506485) (lf 936853181466984510) (lf 3506485) (lf 3506485))) (node (node (lf 112711552966797) (lf 8412634126500250615852) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076653869361651826838) (lf 136347898544234) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 125909316706469) (lf 738667307118886924) (lf 125909316706469) (lf 125909316706469)) (lf 3187075)) (node (node (lf 963857191810515078) (lf 8043645207327418089526) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1613893) (lf 137999044624410) (lf 1613893) (lf 1613893)) (node (lf 1958094) (lf 855765299369590804) (lf 1958094) (lf 1958094)) (lf 119857237147676)) (node (node (lf 125906229436579) (lf 126452293746746) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436448837) (lf 138001864130628) (lf 5436448837) (lf 5436448837)) (node (lf 2056413) (lf 909828290939273254) (lf 2056413) (lf 2056413)) (lf 12885819456))) (node (node (node (lf 7158066364012550996100) (lf 864776898818342940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1450033) (lf 1008923971389489238) (lf 1450033) (lf 1450033)) (node (lf 120410684874907) (lf 855785093397463048) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195205) (lf 1071984262045827142) (lf 3195205) (lf 3195205))) (node (node (lf 11879456909) (lf 94566456573996) (lf 11879456909) (lf 11879456909)) (node (lf 1414162721943142426) (lf 1103489669972656136) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407143526567) (lf 909828289194442764) (lf 131407143526567) (lf 131407143526567)) (lf 14362435670)) (node (node (lf 1286173) (lf 963870382929657910) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 1130500274499485732) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023669) (lf 1071957876451164182) (lf 2023669) (lf 2023669)) (lf 126455380754476)) (node (node (lf 15503646887) (lf 963875881829974080) (lf 15503646887) (lf 15503646887)) (node (lf 14027448523) (lf 138001460740158) (lf 14027448523) (lf 14027448523)) (node (lf 141303889002688) (lf 792726997603581994) (lf 141303889002688) (lf 141303889002688)) (lf 126457528238156))) (node (node (node (lf 10000375941) (lf 1035913684658733084) (lf 10000375941) (lf 10000375941)) (node (lf 12282388627) (lf 1008926170815397978) (lf 12282388627) (lf 12282388627)) (node (lf 8265136760400524181660) (lf 882780300064096264) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3342673)) (node (node (lf 14161207443) (lf 918833285130944564) (lf 14161207443) (lf 14161207443)) (node (lf 106115691372703) (lf 134702523580428) (lf 106115691372703) (lf 106115691372703)) (node (lf 62129454227529) (lf 6272586620770541846548) (lf 62129454227529) (lf 62129454227529)) (lf 1116992772475125814)) (node (node (lf 990895282651873420) (lf 105557948629050) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 40136939708425) (lf 1130517866820010022) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040053) (lf 101166210138144) (lf 2040053) (lf 2040053)) (lf 12214288438)) (node (node (lf 15637880997) (lf 1116998268758130752) (lf 15637880997) (lf 15637880997)) (node (lf 114912791199888) (lf 1130534361910591562) (lf 114912791199888) (lf 114912791199888)) (node (lf 3178765) (lf 7674728336952530599984) (lf 3178765) (lf 3178765)) (lf 125358687682646))) (node (node (node (lf 79174032212100) (lf 94562832302124) (lf 79174032212100) (lf 79174032212100)) (node (lf 11437512784544503578646) (lf 1035953266137808996) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 140752589652176) (lf 828743704692031500) (lf 140752589652176) (lf 140752589652176)) (lf 3514795)) (node (node (lf 117110136283269) (lf 1116991671688364084) (lf 117110136283269) (lf 117110136283269)) (node (lf 869299194305118384) (lf 1130496975025029142) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 925773) (lf 7010510426915794632724) (lf 925773) (lf 925773)) (lf 126453166194790)) (node (node (lf 11208532131) (lf 1008923970718318650) (lf 11208532131) (lf 11208532131)) (node (lf 1486246156249423938) (lf 134702523875376) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 16712130743) (lf 1071984262045827104) (lf 16712130743) (lf 16712130743)) (lf 14630469690)) (node (node (lf 7181131819) (lf 125351842578504) (lf 7181131819) (lf 7181131819)) (node (lf 14698569875) (lf 7453151213295266594824) (lf 14698569875) (lf 14698569875)) (node (lf 3375389) (lf 1071964475802632260) (lf 3375389) (lf 3375389)) (lf 15301689444)))) (node (node (node (node (lf 1335429) (lf 9150395794262824747036) (lf 1335429) (lf 1335429)) (node (lf 846771849111306380) (lf 8265123246295321624660) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 16711868629) (lf 7231871349203642138632) (lf 16711868629) (lf 16711868629)) (node (lf 3359035) (lf 936853182406590526) (lf 3359035) (lf 3359035))) (node (node (lf 7527046286980775231620) (lf 954857686116761644) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12953526455) (lf 1130485978969063432) (lf 12953526455) (lf 12953526455)) (node (lf 9003056068993060733092) (lf 76970511826956) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3383707)) (node (node (lf 1269787) (lf 864791191127326774) (lf 1269787) (lf 1269787)) (node (lf 55531042054213) (lf 1130531060154433562) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856913457) (lf 1044916484390305812) (lf 62129856913457) (lf 62129856913457)) (lf 10469851164)) (node (node (lf 12148056197) (lf 981890277923422272) (lf 12148056197) (lf 12148056197)) (node (lf 121510062301387) (lf 134704134553680) (lf 121510062301387) (lf 121510062301387)) (node (lf 2105533) (lf 1071957877524906022) (lf 2105533) (lf 2105533)) (lf 14227767368))) (node (node (node (lf 2483101701) (lf 1035913683047874588) (lf 2483101701) (lf 2483101701)) (node (lf 12953460909) (lf 1026938369899003990) (lf 12953460909) (lf 12953460909)) (node (lf 9224362949183415074970) (lf 936849886690279432) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3227975)) (node (node (lf 14027202705) (lf 7084369478396991160372) (lf 14027202705) (lf 14027202705)) (node (lf 12685058221) (lf 1103496267042521096) (lf 12685058221) (lf 12685058221)) (node (lf 1071984270166999206) (lf 1071957875780075532) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 1106026)) (node (node (lf 18143888187405) (lf 981884782781349942) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878448541828) (lf 137999715909668) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2007219) (lf 101165404782618) (lf 2007219) (lf 2007219)) (lf 12080070708)) (node (node (lf 11208532105) (lf 9150593972437638709312) (lf 11208532105) (lf 11208532105)) (node (lf 53331750395977) (lf 1103509465208782916) (lf 53331750395977) (lf 53331750395977)) (node (lf 3227907) (lf 8781505956480817807402) (lf 3227907) (lf 3227907)) (lf 13691240524))) (node (node (node (lf 13221666949) (lf 85770363600924) (lf 13221666949) (lf 13221666949)) (node (lf 169328347742228) (lf 1035947769519194202) (lf 169328347742228) (lf 169328347742228)) (node (lf 69825364451415) (lf 1044909887320539144) (lf 69825364451415) (lf 69825364451415)) (lf 3539285)) (node (node (lf 1220629) (lf 9150539922645040398388) (lf 1220629) (lf 1220629)) (node (lf 105565935550622) (lf 1103509461450686476) (lf 105565935550622) (lf 105565935550622)) (node (lf 15638257893) (lf 7453178241490100633620) (lf 15638257893) (lf 15638257893)) (lf 126453166161992)) (node (node (lf 12819095707) (lf 1008911876090232890) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874309) (lf 1103512761730449446) (lf 57729796874309) (lf 57729796874309)) (node (lf 2023543) (lf 111063023042592) (lf 2023543) (lf 2023543)) (lf 116560447045686)) (node (node (lf 15637815433) (lf 112157702848584) (lf 15637815433) (lf 15637815433)) (node (lf 1728595) (lf 1103512766159634536) (lf 1728595) (lf 1728595)) (node (lf 3326221) (lf 8781695110963702595632) (lf 3326221) (lf 3326221)) (lf 125358956118106))) (node (node (node (lf 1663115) (lf 94565516656684) (lf 1663115) (lf 1663115)) (node (lf 135802505339063) (lf 1117018059967381604) (lf 135802505339063) (lf 135802505339063)) (node (lf 6913024067) (lf 7453151215494289850380) (lf 6913024067) (lf 6913024067)) (lf 3482023)) (node (node (lf 954862087049461892) (lf 954863182198292534) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1153027620231119024) (lf 1130514567211335702) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 630829) (lf 7010555462912068419604) (lf 630829) (lf 630829)) (lf 9329049706)) (node (node (lf 11476983971) (lf 1008926169741606970) (lf 11476983971) (lf 11476983971)) (node (lf 120410282221763) (lf 1130511270421233712) (lf 120410282221763) (lf 120410282221763)) (node (lf 2039929) (lf 828759099465662500) (lf 2039929) (lf 2039929)) (lf 917562)) (node (node (lf 1417261) (lf 1117019159478976584) (lf 1417261) (lf 1417261)) (node (lf 1531270608053633044) (lf 7010438362724686807048) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3522845) (lf 127555697705030) (lf 3522845) (lf 3522845)) (lf 15435907174)))) (node (node (node (node (lf 1335431) (lf 819740901605031964) (lf 1335431) (lf 1335431)) (node (lf 516145) (lf 1035944470044786772) (lf 516145) (lf 516145)) (node (lf 15034138836) (lf 8781397851398063046664) (lf 15034138836) (lf 15034138836)) (node (lf 3350935) (lf 936856480001867844) (lf 3350935) (lf 3350935))) (node (node (lf 1695889) (lf 1026915280154820652) (lf 1695889) (lf 1695889)) (node (lf 136902151184565) (lf 1103473177297993736) (lf 136902151184565) (lf 136902151184565)) (node (lf 61029942616135) (lf 828753600296828940) (lf 61029942616135) (lf 61029942616135)) (lf 3506559)) (node (node (lf 1270064574820999186) (lf 100064014434358) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 97926681115941660810297348) (lf 16443179040) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7583965233) (lf 101165136347158) (lf 7583965233) (lf 7583965233)) (lf 98967589650476)) (node (node (lf 125905692565637) (lf 8043735284817523802176) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724033677) (lf 138004280049768) (lf 114912724033677) (lf 114912724033677)) (node (lf 1153058959936684220) (lf 882796791127900198) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 868424))) (node (node (node (lf 4630618117) (lf 8412679153700431380508) (lf 4630618117) (lf 4630618117)) (node (lf 3691421747) (lf 1035945570495938646) (lf 3691421747) (lf 3691421747)) (node (lf 14832853197) (lf 7231979435594699227144) (lf 14832853197) (lf 14832853197)) (lf 3457353)) (node (node (lf 1812111379) (lf 8264961099116549947444) (lf 1812111379) (lf 1812111379)) (node (lf 35738356244535) (lf 1130534357481406472) (lf 35738356244535) (lf 35738356244535)) (node (lf 1908841) (lf 8781695091172493295628) (lf 1908841) (lf 1908841)) (lf 918828891312324652)) (node (node (lf 86322065875085) (lf 1026920779055136822) (lf 86322065875085) (lf 86322065875085)) (node (lf 56629748359235) (lf 134702523793446) (lf 56629748359235) (lf 56629748359235)) (node (lf 2023603) (lf 1044919782924877850) (lf 2023603) (lf 2023603)) (lf 119858847760436)) (node (node (lf 15637815463) (lf 9150611986836148224064) (lf 15637815463) (lf 15637815463)) (node (lf 1513262256791060552) (lf 16845094982) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 3514795) (lf 882806693846089776) (lf 3514795) (lf 3514795)) (lf 125358553464916))) (node (node (node (lf 1237127) (lf 7084369473998944649260) (lf 1237127) (lf 1237127)) (node (lf 9002857885867424759956) (lf 1026943867457142880) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1843297) (lf 8781695088973470040072) (lf 1843297) (lf 1843297)) (lf 3391835)) (node (node (lf 46732801122309) (lf 9150593965840568942644) (lf 46732801122309) (lf 46732801122309)) (node (lf 175926223028272) (lf 1130496974890811412) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449960523) (lf 747678904554356756) (lf 7449960523) (lf 7449960523)) (lf 981902375571374166)) (node (node (lf 158333969637404) (lf 1116998268757737530) (lf 158333969637404) (lf 158333969637404)) (node (lf 12101532530700077023300) (lf 1130507971483648042) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 8121147447) (lf 1044939574134423584) (lf 8121147447) (lf 8121147447)) (lf 126456051843126)) (node (node (lf 1044931881714614408) (lf 981902372551442504) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14430150867) (lf 6493884492663606050824) (lf 14430150867) (lf 14430150867)) (node (lf 3211543) (lf 104465953439806) (lf 3211543) (lf 3211543)) (lf 14630764634))) (node (node (node (lf 1207006483456303108) (lf 864785693971841068) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 105015642742935) (lf 126451354255462) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789603) (lf 8781316788803793485836) (lf 15369789603) (lf 15369789603)) (lf 3252619)) (node (node (lf 152835740327954) (lf 1026920777309962294) (lf 152835740327954) (lf 152835740327954)) (node (lf 5033730115) (lf 137999044313114) (lf 5033730115) (lf 5033730115)) (node (lf 69826572574823) (lf 101165002440724) (lf 69826572574823) (lf 69826572574823)) (lf 98966515908636)) (node (node (lf 1351717) (lf 123152416636986) (lf 1351717) (lf 1351717)) (node (lf 981897982156300426) (lf 1103496269726875696) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 25233924200) (lf 101166076182564) (lf 25233924200) (lf 25233924200)) (lf 112163071557696)) (node (node (lf 26941055082509) (lf 136347495825480) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832804037) (lf 101164196823048) (lf 14832804037) (lf 14832804037)) (node (lf 3277089) (lf 1044949475108126800) (lf 3277089) (lf 3277089)) (lf 917610))))) (node (node (node (node (node (lf 286725) (lf 8412490002516081475612) (lf 286725) (lf 286725)) (node (lf 95119232770189) (lf 1008918473831350348) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641372183) (lf 74773099184136) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375413) (lf 7674728344649111994430) (lf 3375413) (lf 3375413))) (node (node (lf 112711552868493) (lf 94565516771372) (lf 112711552868493) (lf 112711552868493)) (node (lf 9076653869361651925158) (lf 1117019159881777254) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7047258149) (lf 7010456379322219577356) (lf 7047258149) (lf 7047258149)) (lf 3473785)) (node (node (lf 118209782145171) (lf 864791188845625398) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161633475) (lf 134702523695130) (lf 14161633475) (lf 14161633475)) (node (lf 8523735147) (lf 1071957876316946452) (lf 8523735147) (lf 8523735147)) (lf 112160655638556)) (node (node (lf 12148056227) (lf 125352782102586) (lf 12148056227) (lf 12148056227)) (node (lf 44535388921869) (lf 134702926594110) (lf 44535388921869) (lf 44535388921869)) (node (lf 9445854497302812360888) (lf 855785095410728998) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 125357211287616))) (node (node (node (lf 1335443) (lf 85770363158556) (lf 1335443) (lf 1335443)) (node (lf 516135) (lf 8265123247394833252438) (lf 516135) (lf 516135)) (node (lf 52232909840411) (lf 7231916385199915925512) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522881) (lf 8781695121958818873412) (lf 3522881) (lf 3522881))) (node (node (lf 1695903) (lf 1035922480751755308) (lf 1695903) (lf 1695903)) (node (lf 1414164371814629418) (lf 134702523547656) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 108203214782563847118798886) (lf 855785093665898508) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1138746)) (node (node (lf 981871590655615114) (lf 8043744286519220420662) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 125908377182403) (lf 138004682096672) (lf 125908377182403) (lf 125908377182403)) (node (lf 811091) (lf 101165136658454) (lf 811091) (lf 811091)) (lf 117659287601196)) (node (node (lf 1324114369164140578) (lf 8412679173491640680512) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 990906280989769868) (lf 138001460543550) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 17249018081) (lf 8560226090190170095654) (lf 17249018081) (lf 17249018081)) (lf 117661435084876))) (node (node (node (lf 10000343173) (lf 8486529180390187106332) (lf 10000343173) (lf 10000343173)) (node (lf 12148170915) (lf 117656200806486) (lf 12148170915) (lf 12148170915)) (node (lf 14832804045) (lf 8781505937789120135176) (lf 14832804045) (lf 14832804045)) (lf 3211601)) (node (node (lf 14161191059) (lf 98964502691892) (lf 14161191059) (lf 14161191059)) (node (lf 8523358271) (lf 1130494775330652172) (lf 8523358271) (lf 8523358271)) (node (lf 62129454243913) (lf 693635708623208468) (lf 62129454243913) (lf 62129454243913)) (lf 981883684142137396)) (node (node (lf 846763051944411276) (lf 1116992771199942710) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1468229559387742274) (lf 137999849930790) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1859763) (lf 101165405290522) (lf 1859763) (lf 1859763)) (lf 12080513076)) (node (node (lf 11879620745) (lf 105560633327680) (lf 11879620745) (lf 11879620745)) (node (lf 123709085556881) (lf 1130517869235929162) (lf 123709085556881) (lf 123709085556881)) (node (lf 3260681) (lf 8560145030894435418160) (lf 3260681) (lf 3260681)) (lf 14228111444))) (node (node (node (lf 145140366778372) (lf 819749697698054188) (lf 145140366778372) (lf 145140366778372)) (node (lf 34638307581975) (lf 123153758896224) (lf 34638307581975) (lf 34638307581975)) (node (lf 193520556703776) (lf 6124985642184786214924) (lf 193520556703776) (lf 193520556703776)) (lf 3342687)) (node (node (lf 99516339626117) (lf 1035926877456089140) (lf 99516339626117) (lf 99516339626117)) (node (lf 141300197744817) (lf 1130531059751780372) (lf 141300197744817) (lf 141300197744817)) (node (lf 876621) (lf 1044916484389994516) (lf 876621) (lf 876621)) (lf 125353654567012)) (node (node (lf 1335331) (lf 116555749425210) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 138000118562858) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798647) (lf 6308806688) (lf 7986798647) (lf 7986798647)) (lf 589882)) (node (node (lf 3959791659) (lf 123153758814280) (lf 3959791659) (lf 3959791659)) (node (lf 14430134467) (lf 828743704423596040) (lf 14430134467) (lf 14430134467)) (node (lf 3162395) (lf 936856486981271620) (lf 3162395) (lf 3162395)) (lf 136354475212896)))) (node (node (node (node (lf 1161964990027153412) (lf 810733698726395932) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 846773498580123812) (lf 1117004865827848268) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16577650839) (lf 828752500516749320) (lf 16577650839) (lf 16577650839)) (node (lf 3522869) (lf 104459913445438) (lf 3522869) (lf 3522869))) (node (node (lf 6346382602072256233604) (lf 918828889097732140) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9076653868811560468630) (lf 136347898544240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 128108474179749) (lf 747674506507845644) (lf 128108474179749) (lf 128108474179749)) (lf 3219847)) (node (node (lf 963870385950048390) (lf 8265006136212335362102) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 46734143692867) (lf 1130514567479771162) (lf 46734143692867) (lf 46734143692867)) (node (lf 16040902862) (lf 8560145015501272629268) (lf 16040902862) (lf 16040902862)) (lf 123155772080156)) (node (node (lf 12148121765) (lf 7517061178) (lf 12148121765) (lf 12148121765)) (node (lf 44535388872717) (lf 16443179078) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056381) (lf 936849888703545382) (lf 2056381) (lf 2056381)) (lf 136352327729216))) (node (node (node (lf 1089541) (lf 963856087936204828) (lf 1089541) (lf 1089541)) (node (lf 4362477613) (lf 1008923971792142422) (lf 4362477613) (lf 4362477613)) (node (lf 1126020867820241098) (lf 882806691161735176) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3227973) (lf 1044949469739335760) (lf 3227973) (lf 3227973))) (node (node (lf 14026940557) (lf 1116987273641852972) (lf 14026940557) (lf 14026940557)) (node (lf 12953559221) (lf 134699301781512) (lf 12953559221) (lf 12953559221)) (node (lf 135805726941351) (lf 936849886958714892) (lf 135805726941351) (lf 135805726941351)) (lf 14630871130)) (node (node (lf 18143888236565) (lf 963870383332311094) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182341) (lf 134702523777060) (lf 125908377182341) (lf 125908377182341)) (node (lf 2056437) (lf 8560145016600784257046) (lf 2056437) (lf 2056437)) (lf 11543593004)) (node (node (lf 1035927981061849222) (lf 8412697187890150195264) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040730831) (lf 1130531062570352702) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 101166478835754) (lf 3162371) (lf 3162371)) (lf 13691076684))) (node (node (node (lf 11074117765) (lf 85769424027676) (lf 11074117765) (lf 11074117765)) (node (lf 819754100241744018) (lf 1008926171754922074) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332690034775) (lf 8560172030501967134728) (lf 53332690034775) (lf 53332690034775)) (lf 3375445)) (node (node (lf 12013756563) (lf 1035926877187407924) (lf 12013756563) (lf 12013756563)) (node (lf 105565935550622) (lf 138001058463756) (lf 105565935550622) (lf 105565935550622)) (node (lf 66527500738633) (lf 828747003763834900) (lf 66527500738633) (lf 66527500738633)) (lf 136348770959418)) (node (node (lf 8117414155484147122316) (lf 954868679756480570) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729796874311) (lf 137999850127398) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007269) (lf 104465953177632) (lf 2007269) (lf 2007269)) (lf 105565330604086)) (node (node (lf 15637717129) (lf 105561572900928) (lf 15637717129) (lf 15637717129)) (node (lf 1008921229322190992) (lf 138002668699728) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195149) (lf 936845484885590064) (lf 3195149) (lf 3195149)) (lf 14362214486))) (node (node (node (lf 1155211) (lf 981879282807029804) (lf 1155211) (lf 1155211)) (node (lf 101717107957927) (lf 9150621013826612281444) (lf 101717107957927) (lf 101717107957927)) (node (lf 1859683) (lf 7010429357724455305228) (lf 1859683) (lf 1859683)) (lf 3424615)) (node (node (lf 810733704834072708) (lf 98964503134260) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9445602264933595545776) (lf 1130500273559961622) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 925741) (lf 6494019607249497178132) (lf 925741) (lf 925741)) (lf 126453166243942)) (node (node (lf 11476967587) (lf 117654858416186) (lf 11476967587) (lf 11476967587)) (node (lf 1486246157188948034) (lf 138001058758704) (lf 1486246157188948034) (lf 1486246157188948034)) (node (lf 16577781975) (lf 828753601907441700) (lf 16577781975) (lf 16577781975)) (lf 15033172026)) (node (node (lf 11544125578) (lf 1117018059967332424) (lf 11544125578) (lf 11544125578)) (node (lf 1744981) (lf 666607517949919240) (lf 1744981) (lf 1744981)) (node (lf 3391773) (lf 111063023042630) (lf 3391773) (lf 3391773)) (lf 15301738596)))) (node (node (node (node (lf 1597573) (lf 819740897981153308) (lf 1597573) (lf 1597573)) (node (lf 846773498580074636) (lf 1008922871877861460) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16711950551) (lf 747672309632122888) (lf 16711950551) (lf 16711950551)) (node (lf 3391803) (lf 8560226103384309628990) (lf 3391803) (lf 3391803))) (node (node (lf 1187979) (lf 954857686519414828) (lf 1187979) (lf 1187979)) (node (lf 136902151184567) (lf 1130488177992351752) (lf 136902151184567) (lf 136902151184567)) (node (lf 1099004218327990436) (lf 909804095509102604) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3408255)) (node (node (lf 50029725442067) (lf 9150449851752004452406) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042086981) (lf 1130534358689366042) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856716849) (lf 1071938082557181972) (lf 62129856716849) (lf 62129856716849)) (lf 10469900316)) (node (node (lf 15369412773) (lf 1008911876090298432) (lf 15369412773) (lf 15369412773)) (node (lf 114912724082829) (lf 138002669437008) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007261) (lf 855775193363628070) (lf 2007261) (lf 2007261)) (lf 14630469704))) (node (node (node (lf 4630585349) (lf 85769423749148) (lf 4630585349) (lf 4630585349)) (node (lf 11879686289) (lf 1026938370301657174) (lf 11879686289) (lf 11879686289)) (node (lf 1126020317460381850) (lf 101164197330952) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3260743)) (node (node (lf 936845489248239752) (lf 819754093060210740) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12685058205) (lf 137997836861448) (lf 12685058205) (lf 12685058205)) (node (lf 1108013067185963174) (lf 8560145011103226118156) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 1106032)) (node (node (lf 1279039888305635348) (lf 1008906380545622070) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1026937276495052932) (lf 1130534359360454692) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2056439) (lf 855768595756744730) (lf 2056439) (lf 2056439)) (lf 105565196386356)) (node (node (lf 15637733541) (lf 1008911878103760960) (lf 15637733541) (lf 15637733541)) (node (lf 62127843418185) (lf 138002265882694) (lf 62127843418185) (lf 62127843418185)) (node (lf 3260675) (lf 1044928579018211370) (lf 3260675) (lf 3260675)) (lf 117661971955796))) (node (node (node (lf 13221798021) (lf 810742495758942252) (lf 13221798021) (lf 13221798021)) (node (lf 99517816152213) (lf 119854284488794) (lf 99517816152213) (lf 99517816152213)) (node (lf 1576312652513886294) (lf 1071931485487415304) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3359063)) (node (node (lf 29139004465171) (lf 963869283820683316) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819284126) (lf 1130534357749841932) (lf 12819284126) (lf 12819284126)) (node (lf 16712016103) (lf 693635712783958036) (lf 16712016103) (lf 16712016103)) (lf 9329049672)) (node (node (lf 12819095703) (lf 1026926274868150330) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 1130534359494672422) (lf 44535120437257) (lf 44535120437257)) (node (lf 8523817079) (lf 114361557975072) (lf 8523817079) (lf 8523817079)) (lf 117659958689846)) (node (node (lf 15637880969) (lf 1117004865827602504) (lf 15637880969) (lf 15637880969)) (node (lf 5839167571) (lf 5460866824533992112136) (lf 5839167571) (lf 5839167571)) (node (lf 3195157) (lf 882809992917844030) (lf 3195157) (lf 3195157)) (lf 14630600794))) (node (node (node (lf 1155085) (lf 94566456180780) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 125352782151780) (lf 101717107859607) (lf 101717107859607)) (node (lf 6913024035) (lf 7674512144379207122956) (lf 6913024035) (lf 6913024035)) (lf 3359091)) (node (node (lf 7822230220957683957892) (lf 963870381587251254) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1153027620096901296) (lf 1130517865746268182) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1957999) (lf 8560081965106489327636) (lf 1957999) (lf 1957999)) (lf 136348770959466)) (node (node (lf 12013887651) (lf 119853881704506) (lf 12013887651) (lf 12013887651)) (node (lf 120410416439491) (lf 134701986136112) (lf 120410416439491) (lf 120410416439491)) (node (lf 206716307161192) (lf 792723699068698660) (lf 206716307161192) (lf 206716307161192)) (lf 16643981370)) (node (node (lf 26941055131685) (lf 126452293746760) (lf 26941055131685) (lf 26941055131685)) (node (lf 186922681532436) (lf 675614717204676616) (lf 186922681532436) (lf 186922681532436)) (node (lf 3178785) (lf 130854232637510) (lf 3178785) (lf 3178785)) (lf 15435956326)))) (node (node (node (node (lf 1597575) (lf 819740902544556060) (lf 1597575) (lf 1597575)) (node (lf 909361) (lf 1035944470984310868) (lf 909361) (lf 909361)) (node (lf 16644751572) (lf 6494019600652427411464) (lf 16644751572) (lf 16644751572)) (node (lf 3375425) (lf 107758448328772) (lf 3375425) (lf 3375425))) (node (node (lf 1302667) (lf 1026915280557473836) (lf 1302667) (lf 1302667)) (node (lf 16711622837) (lf 1130494775062216712) (lf 16711622837) (lf 16711622837)) (node (lf 61029942616103) (lf 828755799320117260) (lf 61029942616103) (lf 61029942616103)) (lf 3539327)) (node (node (lf 120407194837147) (lf 7896125297933001785398) (lf 120407194837147) (lf 120407194837147)) (node (lf 97926681115943859833552900) (lf 16845832224) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129454063665) (lf 1044917583901622294) (lf 62129454063665) (lf 62129454063665)) (lf 11543199788)) (node (node (lf 125906229436549) (lf 954868681233039424) (lf 125906229436549) (lf 125906229436549)) (node (lf 121510062301325) (lf 134706147819630) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438225983) (lf 7674728331454972461094) (lf 69826438225983) (lf 69826438225983)) (lf 917576))) (node (node (node (lf 2483200005) (lf 963856089681149980) (lf 2483200005) (lf 2483200005)) (node (lf 3959857203) (lf 117655261233238) (lf 3959857203) (lf 3959857203)) (node (lf 14832853149) (lf 855758700689211400) (lf 14832853149) (lf 14832853149)) (lf 3490121)) (node (node (lf 1812127763) (lf 819754095341912116) (lf 1812127763) (lf 1812127763)) (node (lf 4362592315) (lf 1103463281961631756) (lf 4362592315) (lf 4362592315)) (node (lf 62129454243941) (lf 5682272796012252938260) (lf 62129454243941) (lf 62129454243941)) (lf 94567328989228)) (node (node (lf 103914386186389) (lf 1035927976967716918) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630687899719) (lf 138001058676774) (lf 56630687899719) (lf 56630687899719)) (node (lf 2056419) (lf 828753601236353050) (lf 2056419) (lf 2056419)) (lf 123157382692916)) (node (node (lf 12416508041) (lf 1026926276613275712) (lf 12416508041) (lf 12416508041)) (node (lf 1513271052884082760) (lf 134705744511046) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 3383707) (lf 101166881488944) (lf 3383707) (lf 3383707)) (lf 126458065109076))) (node (node (node (lf 1368199) (lf 7527091331768779194412) (lf 1368199) (lf 1368199)) (node (lf 9002839869819446395028) (lf 1035951066711900256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332689952801) (lf 5534689831825006821388) (lf 53332689952801) (lf 53332689952801)) (lf 3162463)) (node (node (lf 10182981046450943836164) (lf 1026919678201331764) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 175926223028256) (lf 134702523645972) (lf 175926223028256) (lf 175926223028256)) (node (lf 7181262891) (lf 101165002129428) (lf 7181262891) (lf 7181262891)) (lf 1026938372113596502)) (node (node (lf 158336117121052) (lf 112155286896698) (lf 158336117121052) (lf 158336117121052)) (node (lf 12101532526851584983048) (lf 1130511270018580522) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 8523800679) (lf 107756837699616) (lf 8523800679) (lf 8523800679)) (lf 12214681654)) (node (node (lf 1044936279761125512) (lf 1008923970718318664) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14698586323) (lf 828739306377019400) (lf 14698586323) (lf 14698586323)) (node (lf 3227927) (lf 1044939579503476798) (lf 3227927) (lf 3227927)) (lf 125359358771296))) (node (node (node (lf 1207006484530044932) (lf 864785694911365164) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 135802505322663) (lf 1117019159479009382) (lf 135802505322663) (lf 135802505322663)) (node (lf 15504007363) (lf 828744804203675660) (lf 15504007363) (lf 15504007363)) (lf 3375481)) (node (node (lf 152837887811602) (lf 1035927976698921014) (lf 152837887811602) (lf 152837887811602)) (node (lf 5033746499) (lf 1130493676758532122) (lf 5033746499) (lf 5033746499)) (node (lf 7584211047) (lf 909828289731313684) (lf 7584211047) (lf 7584211047)) (lf 100066027552796)) (node (node (lf 29140078338083) (lf 123152819290170) (lf 29140078338083) (lf 29140078338083)) (node (lf 981896882577490058) (lf 1130517867491098672) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16712130793) (lf 936849888569327652) (lf 16712130793) (lf 16712130793)) (lf 116561118134336)) (node (node (lf 97318390292645) (lf 8456634440) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832803989) (lf 882780298318970888) (lf 14832803989) (lf 14832803989)) (node (lf 3195173) (lf 127555697705054) (lf 3195173) (lf 3195173)) (lf 16643981418))))) (node (node (node (node (node (lf 548869) (lf 774704904928591900) (lf 548869) (lf 548869)) (node (lf 97318390243469) (lf 1026932872340865100) (lf 97318390243469) (lf 97318390243469)) (node (lf 12618104422856248672326) (lf 1044909887320227848) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3391797) (lf 882809986878046270) (lf 3391797) (lf 3391797))) (node (node (lf 112710479093893) (lf 1116987273641525292) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925142) (lf 136347495825514) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 57731139018789) (lf 693631313126834188) (lf 57731139018789) (lf 57731139018789)) (lf 3506553)) (node (node (lf 118209782210711) (lf 7822284278442500816950) (lf 118209782210711) (lf 118209782210711)) (node (lf 15235375299) (lf 138001058578458) (lf 15235375299) (lf 15235375299)) (node (lf 1958118) (lf 855765297758978068) (lf 1958118) (lf 1958118)) (lf 116558702215196)) (node (node (lf 15369281699) (lf 126450951569466) (lf 15369281699) (lf 15369281699)) (node (lf 42336231399437) (lf 138001461477438) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056411) (lf 882806693175001126) (lf 2056411) (lf 2056411)) (lf 126456722931776))) (node (node (node (lf 1597587) (lf 8043645193033766928412) (lf 1597587) (lf 1597587)) (node (lf 909351) (lf 981902373625217110) (lf 909351) (lf 909351)) (node (lf 1558297154224275482) (lf 792708305905909768) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 114355518177350) (lf 3547567) (lf 3547567))) (node (node (lf 927828394321723526) (lf 94565517049900) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1414164371814629402) (lf 138001058430984) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135805726957799) (lf 882806691430170636) (lf 135805726957799) (lf 135805726957799)) (lf 12886040640)) (node (node (lf 981870491076804746) (lf 8265105215404137693238) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377247941) (lf 1130494776941264932) (lf 125908377247941) (lf 125908377247941)) (node (lf 679987) (lf 936849887629803542) (lf 679987) (lf 679987)) (lf 123156845821996)) (node (node (lf 12282290339) (lf 963875880487796800) (lf 12282290339) (lf 12282290339)) (node (lf 990904631520952460) (lf 1130514569895690302) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17249018049) (lf 8781695105466144456742) (lf 17249018049) (lf 17249018049)) (lf 123158993305676))) (node (node (node (lf 11074084997) (lf 1026906484464451612) (lf 11074084997) (lf 11074084997)) (node (lf 12148170899) (lf 8412724223781565628506) (lf 12148170899) (lf 12148170899)) (node (lf 14832803997) (lf 882780298453483528) (lf 14832803997) (lf 14832803997)) (lf 3244369)) (node (node (lf 10403111059) (lf 864790091615698996) (lf 10403111059) (lf 10403111059)) (node (lf 69823216705591) (lf 1130496974353940492) (lf 69823216705591) (lf 69823216705591)) (node (lf 66527500755017) (lf 6051225691885624573972) (lf 66527500755017) (lf 66527500755017)) (lf 98965375500340)) (node (node (lf 990878240020267148) (lf 100064014712886) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120453701) (lf 1130514568285077542) (lf 44535120453701) (lf 44535120453701)) (node (lf 1728691) (lf 1044936278955327514) (lf 1728691) (lf 1728691)) (lf 136351522422836)) (node (node (lf 15637815461) (lf 1116998268758081600) (lf 15637815461) (lf 15637815461)) (node (lf 123159329751244) (lf 138002266046538) (lf 123159329751244) (lf 123159329751244)) (node (lf 3293449) (lf 8781505959779352690736) (lf 3293449) (lf 3293449)) (lf 119861129461846))) (node (node (node (lf 17717329929) (lf 819749698637578284) (lf 17717329929) (lf 17717329929)) (node (lf 65425170161687) (lf 123153758945376) (lf 65425170161687) (lf 65425170161687)) (node (lf 15101305041) (lf 6272559594774731063308) (lf 15101305041) (lf 15101305041)) (lf 3408225)) (node (node (lf 117108525670533) (lf 1035926877858742324) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115557171377) (lf 1130488178931875862) (lf 106115557171377) (lf 106115557171377)) (node (lf 876589) (lf 6494001592850987663380) (lf 876589) (lf 876589)) (lf 125353654616164)) (node (node (lf 2617548835) (lf 116556688949306) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 1130531061228175402) (lf 58829979607107) (lf 58829979607107)) (node (lf 16712130791) (lf 127550328717344) (lf 16712130791) (lf 16712130791)) (lf 13690830906)) (node (node (lf 7181017131) (lf 1035953265466703944) (lf 7181017131) (lf 7181017131)) (node (lf 14430134419) (lf 7010429355525432049672) (lf 14430134419) (lf 14430134419)) (node (lf 3195163) (lf 107764488323140) (lf 3195163) (lf 3195163)) (lf 15033417824)))) (node (node (node (node (lf 1138821) (lf 8043591149838238384156) (lf 1138821) (lf 1138821)) (node (lf 792728653582860428) (lf 1117004865827897420) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135254360342678) (lf 6272640657369000624136) (lf 135254360342678) (lf 135254360342678)) (node (lf 3359031) (lf 1044939574134489150) (lf 3359031) (lf 3359031))) (node (node (lf 7526974222789667537028) (lf 918828889500385324) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106115288719541) (lf 1130480481410842632) (lf 106115288719541) (lf 106115288719541)) (node (lf 1099005867797004484) (lf 101164465258508) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3416479)) (node (node (lf 963870386419851398) (lf 8412580088802280210486) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 46734412161093) (lf 1130517866014703642) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040902862) (lf 8781505944386189901844) (lf 16040902862) (lf 16040902862)) (lf 125354795368476)) (node (node (lf 11611185285) (lf 8456585274) (lf 11611185285) (lf 11611185285)) (node (lf 5436448781) (lf 16845832262) (lf 5436448781) (lf 5436448781)) (node (lf 2105589) (lf 101166210596902) (lf 2105589) (lf 2105589)) (lf 12885934144))) (node (node (node (lf 872488965) (lf 981870486714122268) (lf 872488965) (lf 872488965)) (node (lf 7583834161) (lf 1008923972731666518) (lf 7583834161) (lf 7583834161)) (node (lf 1126020867820241050) (lf 101164197134344) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3162439) (lf 8781695128555888640080) (lf 3162439) (lf 3162439))) (node (node (lf 11879456905) (lf 94566456623148) (lf 11879456905) (lf 11879456905)) (node (lf 12953559213) (lf 137997836664840) (lf 12953559213) (lf 12953559213)) (node (lf 1108016365787996386) (lf 101164465766412) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 15033524320)) (node (node (lf 18143888236557) (lf 963870384271835190) (lf 18143888236557) (lf 18143888236557)) (node (lf 1026937276964839618) (lf 138001058660388) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2007267) (lf 738675003700281370) (lf 2007267) (lf 2007267)) (lf 11543642156)) (node (node (lf 11879637157) (lf 9150566950839874437184) (lf 11879637157) (lf 11879637157)) (node (lf 16040714443) (lf 1130534361105285182) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 936849888971980842) (lf 3187075) (lf 3187075)) (lf 13691125836))) (node (node (node (lf 13221601413) (lf 1116978477548781596) (lf 13221601413) (lf 13221601413)) (node (lf 169328347856932) (lf 1035947768177016922) (lf 169328347856932) (lf 169328347856932)) (node (lf 69825498701915) (lf 936823494653034504) (lf 69825498701915) (lf 69825498701915)) (lf 3391829)) (node (node (lf 14161240211) (lf 98963563282484) (lf 14161240211) (lf 14161240211)) (node (lf 12886466742) (lf 1130507969470382092) (lf 12886466742) (lf 12886466742)) (node (lf 66528037642313) (lf 7010456383720266088468) (lf 66528037642313) (lf 66528037642313)) (lf 1035933476740448320)) (node (node (lf 990895282651824268) (lf 963875879145439290) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 44535120453641) (lf 1103509463195516966) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007253) (lf 107764488110112) (lf 2007253) (lf 2007253)) (lf 12214403126)) (node (node (lf 12416589961) (lf 1116998269160849472) (lf 12416589961) (lf 12416589961)) (node (lf 123159329751184) (lf 1103509466014089296) (lf 123159329751184) (lf 123159329751184)) (node (lf 3244301) (lf 1044931877553094704) (lf 3244301) (lf 3244301)) (lf 14362329174))) (node (node (node (lf 1269899) (lf 1026915279751823404) (lf 1269899) (lf 1269899)) (node (lf 105015777091751) (lf 1035953267077333092) (lf 105015777091751) (lf 105015777091751)) (node (lf 6913040483) (lf 7231790286609372577804) (lf 6913040483) (lf 6913040483)) (lf 3457383)) (node (node (lf 954848892909928580) (lf 1116991672091082804) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1153027620231151800) (lf 134702523662358) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 827469) (lf 828755799856988180) (lf 827469) (lf 827469)) (lf 1117019160754192486)) (node (node (lf 12013838499) (lf 117655261069370) (lf 12013838499) (lf 12013838499)) (node (lf 113813212455107) (lf 1130507971886301232) (lf 113813212455107) (lf 113813212455107)) (node (lf 16577781943) (lf 828755800930730020) (lf 16577781943) (lf 16577781943)) (lf 15301640250)) (node (node (lf 94569476931722) (lf 126450951569480) (lf 94569476931722) (lf 94569476931722)) (node (lf 186922681647172) (lf 5682272789415183171592) (lf 186922681647172) (lf 186922681647172)) (node (lf 3440925) (lf 114361557975110) (lf 3440925) (lf 3440925)) (lf 136354743648356)))) (node (node (node (node (lf 1138823) (lf 7084369465202851627036) (lf 1138823) (lf 1138823)) (node (lf 401451) (lf 1008922872280514644) (lf 401451) (lf 401451)) (node (lf 16711950549) (lf 7453232278088559411208) (lf 16711950549) (lf 16711950549)) (node (lf 3440955) (lf 1044939574134685758) (lf 3440955) (lf 3440955))) (node (node (lf 1187975) (lf 8412724198492798189612) (lf 1187975) (lf 1187975)) (node (lf 16711622839) (lf 137997836353544) (lf 16711622839) (lf 16711622839)) (node (lf 1099005867796758692) (lf 828752500785184780) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3441023)) (node (node (lf 50031738724379) (lf 1035927976699035702) (lf 50031738724379) (lf 50031738724379)) (node (lf 97926090784102505085681668) (lf 137999849668640) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7584161873) (lf 1044916484390502420) (lf 7584161873) (lf 7584161873)) (lf 136349911810076)) (node (node (lf 15369281669) (lf 105561572573248) (lf 15369281669) (lf 15369281669)) (node (lf 112713566560397) (lf 16845832286) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007229) (lf 8560145025396877279270) (lf 2007229) (lf 2007229)) (lf 15033172040))) (node (node (node (lf 1409392645) (lf 8265096193911231774748) (lf 1409392645) (lf 1409392645)) (node (lf 12953460881) (lf 1035945569153761366) (lf 12953460881) (lf 12953460881)) (node (lf 15101305051) (lf 1044936277747367944) (lf 15101305051) (lf 15101305051)) (lf 3342663)) (node (node (lf 1204243) (lf 7527091336166825705524) (lf 1204243) (lf 1204243)) (node (lf 12684992669) (lf 1103509461182251016) (lf 12684992669) (lf 12684992669)) (node (lf 1108016365787996326) (lf 8560172032700990390284) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 1138814)) (node (node (lf 1279039888305635340) (lf 1026920777712959542) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8412670172895966150788) (lf 1130496976098770982) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023651) (lf 84667093221402) (lf 2023651) (lf 2023651)) (lf 12080185396)) (node (node (lf 12416589991) (lf 1026926275271098432) (lf 12416589991) (lf 12416589991)) (node (lf 62128917192781) (lf 134704133701702) (lf 62128917192781) (lf 62128917192781)) (node (lf 3293443) (lf 1071950177185087530) (lf 3293443) (lf 3293443)) (lf 119860995244116))) (node (node (node (lf 7231862348606289805445) (lf 810742498443296812) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 101716973625493) (lf 119855224012890) (lf 101716973625493) (lf 101716973625493)) (node (lf 1576329145255452762) (lf 936823495592640520) (lf 1576329145255452762) (lf 1576329145255452762)) (lf 3424599)) (node (node (lf 29139004465157) (lf 9150566944242804670516) (lf 29139004465157) (lf 29139004465157)) (node (lf 1581121) (lf 1130488178797658132) (lf 1581121) (lf 1581121)) (node (lf 16712016101) (lf 8559982885914686996500) (lf 16712016101) (lf 16712016101)) (lf 136348770959432)) (node (node (lf 104464276209814) (lf 1035933474257109050) (lf 104464276209814) (lf 104464276209814)) (node (lf 57729259970569) (lf 1130500274902138922) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147495) (lf 12348801056) (lf 8121147495) (lf 8121147495)) (lf 123157516910646)) (node (node (lf 828759099600830600) (lf 1035944469373550664) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6107603027) (lf 6051162634893771505672) (lf 6107603027) (lf 6107603027)) (node (lf 3227925) (lf 104465953243198) (lf 3227925) (lf 3227925)) (lf 14630649946))) (node (node (node (lf 42334217805837) (lf 8412580083304722071596) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669479) (lf 1117018059967430756) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504023779) (lf 666609716973174796) (lf 15504023779) (lf 15504023779)) (lf 3424627)) (node (node (lf 954862087519248516) (lf 981884780365168694) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1597507) (lf 137998776385558) (lf 1597507) (lf 1597507)) (node (lf 62129856929895) (lf 855785094202769428) (lf 62129856929895) (lf 62129856929895)) (lf 136348770959472)) (node (node (lf 15235113123) (lf 119854284357690) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 138000521019440) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 206716307161192) (lf 855785095276511268) (lf 206716307161192) (lf 206716307161192)) (lf 1032250)) (node (node (lf 26941055131661) (lf 7517061192) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916741) (lf 693629111553441800) (lf 14295916741) (lf 14295916741)) (node (lf 3211553) (lf 936859785516154954) (lf 3211553) (lf 3211553)) (lf 136354877866086)))) (node (node (node (node (lf 1204363) (lf 864776894657544220) (lf 1204363) (lf 1204363)) (node (lf 352295) (lf 116555749605460) (lf 352295) (lf 352295)) (node (lf 16644833494) (lf 828755799051681800) (lf 16644833494) (lf 16644833494)) (node (lf 3408193) (lf 1044942872669372484) (lf 3408193) (lf 3408193))) (node (node (lf 1695883) (lf 1026915281496997932) (lf 1695883) (lf 1695883)) (node (lf 16711688377) (lf 1130496974085505032) (lf 16711688377) (lf 16711688377)) (node (lf 57731273252903) (lf 765688907164893196) (lf 57731273252903) (lf 57731273252903)) (lf 10470121500)) (node (node (lf 120407194820755) (lf 8043699250522946633782) (lf 120407194820755) (lf 120407194820755)) (node (lf 97926681115943860034904068) (lf 138001460477984) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 974947) (lf 828753600967917590) (lf 974947) (lf 974947)) (lf 11543314476)) (node (node (lf 8412526040113556504708) (lf 954868681635692608) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121509793800333) (lf 138004682702958) (lf 121509793800333) (lf 121509793800333)) (node (lf 1720444884563640414) (lf 8560172046994641551398) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 16643981384))) (node (node (node (lf 4630683653) (lf 9150548916650155622428) (lf 4630683653) (lf 4630683653)) (node (lf 3557187603) (lf 1117010363385987158) (lf 3557187603) (lf 3557187603)) (node (lf 15101305045) (lf 7674701293364533772296) (lf 15101305045) (lf 15101305045)) (lf 3162443)) (node (node (lf 10134659219) (lf 98963160514612) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956091) (lf 1130484879725854732) (lf 69823350956091) (lf 69823350956091)) (node (lf 66527500755045) (lf 828744804740546580) (lf 66527500755045) (lf 66527500755045)) (lf 94567329038380)) (node (node (lf 103914386186381) (lf 1035927977370370102) (lf 103914386186381) (lf 103914386186381)) (node (lf 1468220762355195970) (lf 1130507971215212582) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2056403) (lf 882806692369694746) (lf 2056403) (lf 2056403)) (lf 125356405981236)) (node (node (lf 15637880999) (lf 1035933474525855808) (lf 15637880999) (lf 15637880999)) (node (lf 1513271053890756684) (lf 138004279394374) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 3178761) (lf 936849889374634032) (lf 3178761) (lf 3178761)) (lf 14227947604))) (node (node (node (lf 1122313) (lf 8412535047308448284716) (lf 1122313) (lf 1122313)) (node (lf 9002857884217955877012) (lf 1035951067114553440) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 193520556818512) (lf 5682263784414951669772) (lf 193520556818512) (lf 193520556818512)) (lf 3211615)) (node (node (lf 99516339626131) (lf 1026919678603984948) (lf 99516339626131) (lf 99516339626131)) (node (lf 175926222913568) (lf 138001058529300) (lf 175926222913568) (lf 175926222913568)) (node (lf 61030076604459) (lf 855765297221861396) (lf 61030076604459) (lf 61030076604459)) (lf 1035947770391609434)) (node (node (lf 1297089473536073756) (lf 8456306746) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 12101532530700077023240) (lf 138000118366250) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 8523800663) (lf 1044942872669356064) (lf 8523800663) (lf 8523800663)) (lf 12214730806)) (node (node (lf 1044936280432230536) (lf 117656200593480) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14295916739) (lf 5534689829625983565832) (lf 14295916739) (lf 14295916739)) (node (lf 3277079) (lf 1071961177267748926) (lf 3277079) (lf 3277079)) (lf 126458870415456))) (node (node (node (lf 1207006484530167821) (lf 963864884029227052) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 135802505322647) (lf 126452293779558) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504007331) (lf 6051225687487578062860) (lf 15504007331) (lf 15504007331)) (lf 3408249)) (node (node (lf 152837888065559) (lf 100062672142390) (lf 152837888065559) (lf 152837888065559)) (node (lf 13624713411) (lf 1130494776270176282) (lf 13624713411) (lf 13624713411)) (node (lf 8523751535) (lf 936849887495585812) (lf 8523751535) (lf 8523751535)) (lf 10469457948)) (node (node (lf 55528894341157) (lf 123153758814266) (lf 55528894341157) (lf 55528894341157)) (node (lf 981897982089117834) (lf 138000521216048) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17249018089) (lf 828755801064947750) (lf 17249018089) (lf 17249018089)) (lf 117660629778496)) (node (node (lf 103915728511147) (lf 8043744298613848326220) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295802005) (lf 74771488571400) (lf 14295802005) (lf 14295802005)) (node (lf 3309861) (lf 130854232637534) (lf 3309861) (lf 3309861)) (lf 16643981424))))) (node (node (node (node (node (lf 286739) (lf 774704905331245084) (lf 286739) (lf 286739)) (node (lf 103915728511117) (lf 1026932872743518284) (lf 103915728511117) (lf 103915728511117)) (node (lf 12618104422856248672278) (lf 6272631650169745866760) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3424565) (lf 8560172060188781084734) (lf 3424565) (lf 3424565))) (node (node (lf 112711552835717) (lf 8265060173910305767468) (lf 112711552835717) (lf 112711552835717)) (node (lf 9076626847213796245654) (lf 8456634474) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 128108474425541) (lf 7453178237092054122508) (lf 128108474425541) (lf 128108474425541)) (lf 3539321)) (node (node (lf 819742003734659206) (lf 7896071254737473241142) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1017928978064244931) (lf 1130507970409906202) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16040902862) (lf 7674701299961603538964) (lf 16040902862) (lf 16040902862)) (lf 117658213859356)) (node (node (lf 125905692565667) (lf 126451354222650) (lf 125905692565667) (lf 125905692565667)) (node (lf 5167996941) (lf 134703329247300) (lf 5167996941) (lf 5167996941)) (node (lf 2105595) (lf 101166210400294) (lf 2105595) (lf 2105595)) (lf 12885770304))) (node (node (node (lf 1597603) (lf 9150449837458353291292) (lf 1597603) (lf 1597603)) (node (lf 909375) (lf 981902374967394390) (lf 909375) (lf 909375)) (node (lf 1558295504352788506) (lf 7674638242969750470664) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3178821) (lf 1044949469739221062) (lf 3178821) (lf 3178821))) (node (node (lf 9731940489) (lf 1116987273641803820) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371814563866) (lf 1130507969201946632) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 131407277777063) (lf 101164465569804) (lf 131407277777063) (lf 131407277777063)) (lf 1138760)) (node (node (lf 981871590588432522) (lf 8486466144289054965814) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111747289221) (lf 1130496975964553252) (lf 117111747289221) (lf 117111747289221)) (node (lf 1666396739890462770) (lf 1044936278686892054) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 125355869110316)) (node (node (lf 15503515811) (lf 963875880890449984) (lf 15503515811) (lf 15503515811)) (node (lf 990906280989720716) (lf 1130517868430622782) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 17248821441) (lf 828759099868315690) (lf 17248821441) (lf 17248821441)) (lf 125358016593996))) (node (node (node (lf 13221568645) (lf 1035913683719208988) (lf 13221568645) (lf 13221568645)) (node (lf 12282388643) (lf 1008926170412744794) (lf 12282388643) (lf 12282388643)) (node (lf 14832738461) (lf 7674728314962298044424) (lf 14832738461) (lf 14832738461)) (lf 3260753)) (node (node (lf 12013723795) (lf 9150449850652492824628) (lf 12013723795) (lf 12013723795)) (node (lf 8523341883) (lf 1130500272888872972) (lf 8523341883) (lf 8523341883)) (node (lf 66528037642341) (lf 6125012668180596998164) (lf 66528037642341) (lf 66528037642341)) (lf 1035927979182309430)) (node (node (lf 990895282651873428) (lf 1116992771602710582) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 57729259987013) (lf 1103496269055787046) (lf 57729259987013) (lf 57729259987013)) (node (lf 9224480056518695862450) (lf 101166075904032) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 12080627764)) (node (node (lf 12416491657) (lf 105561572851776) (lf 12416491657) (lf 12416491657)) (node (lf 1008921229322190992) (lf 1103509465611436106) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3326217) (lf 882802288686039088) (lf 3326217) (lf 3326217)) (lf 123159664394326))) (node (node (node (lf 9731907717) (lf 864785690750566444) (lf 9731907717) (lf 9731907717)) (node (lf 11437512784544503578662) (lf 1035953265735155812) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17248821457) (lf 6493920523659648335884) (lf 17248821457) (lf 17248821457)) (lf 3490145)) (node (node (lf 117110136348821) (lf 98963563561012) (lf 117110136348821) (lf 117110136348821)) (node (lf 141300197695665) (lf 1130494776001740822) (lf 141300197695665) (lf 141300197695665)) (node (lf 925797) (lf 828753600833699860) (lf 925797) (lf 925797)) (lf 1117018061242564708)) (node (node (lf 2885984291) (lf 981902372551442490) (lf 2885984291) (lf 2885984291)) (node (lf 1486237360156401730) (lf 1130534359763107882) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 16712130775) (lf 1044949469739221024) (lf 16712130775) (lf 16712130775)) (lf 14227767354)) (node (node (lf 58827831877675) (lf 125351439925320) (lf 58827831877675) (lf 58827831877675)) (node (lf 14698569923) (lf 666607516339306504) (lf 14698569923) (lf 14698569923)) (node (lf 3244315) (lf 1044942878038360132) (lf 3244315) (lf 3244315)) (lf 126459138850916)))) (node (node (node (node (lf 1204357) (lf 810733702350274588) (lf 1204357) (lf 1204357)) (node (lf 846773498580123788) (lf 112158642667596) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 15101255893) (lf 828753600028393480) (lf 15101255893) (lf 15101255893)) (node (lf 3424567) (lf 1071961172301365310) (lf 3424567) (lf 3424567))) (node (node (lf 7527046280383705464964) (lf 9150503889449974857772) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416639157) (lf 1130484879457419272) (lf 12416639157) (lf 12416639157)) (node (lf 1099005867797004452) (lf 855760899175350284) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3359103)) (node (node (lf 7896026205551422750854) (lf 8486367065097252634678) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 55530505183301) (lf 137999044821018) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584210993) (lf 936830091722801172) (lf 7584210993) (lf 7584210993)) (lf 126454307012636)) (node (node (lf 15369347237) (lf 136347898544186) (lf 15369347237) (lf 15369347237)) (node (lf 114912724082885) (lf 138002266783818) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105565) (lf 1044936279760633894) (lf 2105565) (lf 2105565)) (lf 13690830920))) (node (node (node (lf 1409359877) (lf 1008892084880998428) (lf 1409359877) (lf 1409359877)) (node (lf 62126769446957) (lf 8486529212276024311894) (lf 62126769446957) (lf 62126769446957)) (node (lf 1126020867820175514) (lf 909828288926007304) (lf 1126020867820175514) (lf 1126020867820175514)) (lf 3211591)) (node (node (lf 14026940553) (lf 819754092120686644) (lf 14026940553) (lf 14026940553)) (node (lf 12953559197) (lf 1130514566271811592) (lf 12953559197) (lf 12953559197)) (node (lf 9076870068535266394278) (lf 1044936278015803404) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 15301959780)) (node (node (lf 15944730714125) (lf 8486484158687564480566) (lf 15944730714125) (lf 15944730714125)) (node (lf 954875284410613892) (lf 1130507971080994852) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 2007251) (lf 747682203089240090) (lf 2007251) (lf 2007251)) (lf 100067638165556)) (node (node (lf 12416508069) (lf 981890280339488832) (lf 12416508069) (lf 12416508069)) (node (lf 1712209) (lf 134703328313412) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 1044936280029069354) (lf 3195139) (lf 3195139)) (lf 136353133035596))) (node (node (node (lf 11074183301) (lf 1116978477548830748) (lf 11074183301) (lf 11074183301)) (node (lf 169328347856916) (lf 1035947768579670106) (lf 169328347856916) (lf 169328347856916)) (node (lf 69825498701911) (lf 74773099495432) (lf 69825498701911) (lf 69825498701911)) (lf 3490133)) (node (node (lf 7748434236364146507923) (lf 1116991671688036404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886466718) (lf 137998105296908) (lf 12886466718) (lf 12886466718)) (node (lf 136904835916005) (lf 693635711173345300) (lf 136904835916005) (lf 136904835916005)) (lf 1116998270033264704)) (node (node (lf 10671579287) (lf 981890277923356730) (lf 10671579287) (lf 10671579287)) (node (lf 57729259986953) (lf 1130531060959739942) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007221) (lf 12348604448) (lf 2007221) (lf 2007221)) (lf 112162400469046)) (node (node (lf 15637881009) (lf 963882476215304264) (lf 15637881009) (lf 15637881009)) (node (lf 123159329734800) (lf 138004682096734) (lf 123159329734800) (lf 123159329734800)) (node (lf 3260685) (lf 1071953475719970864) (lf 3260685) (lf 3260685)) (lf 123159932829786))) (node (node (node (lf 1400971) (lf 94565114003500) (lf 1400971) (lf 1400971)) (node (lf 105015777091735) (lf 125351842627684) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181492323) (lf 666609715362562060) (lf 7181492323) (lf 7181492323)) (lf 3285391)) (node (node (lf 954862087519248530) (lf 100060390441014) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1153027620231151792) (lf 1130507970141470742) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 827437) (lf 828759098391920660) (lf 827437) (lf 827437)) (lf 126453166358630)) (node (node (lf 15235063971) (lf 117656200593466) (lf 15235063971) (lf 15235063971)) (node (lf 120410416455883) (lf 1103489672657010736) (lf 120410416455883) (lf 120410416455883)) (node (lf 16577650871) (lf 765702101304426532) (lf 16577650871) (lf 16577650871)) (lf 868410)) (node (node (lf 11476942986) (lf 126451354222664) (lf 11476942986) (lf 11476942986)) (node (lf 186922681647124) (lf 828744803935240200) (lf 186922681647124) (lf 186922681647124)) (node (lf 3490077) (lf 12348801094) (lf 3490077) (lf 3490077)) (lf 15301853284)))) (node (node (node (node (lf 1204359) (lf 819740901202378780) (lf 1204359) (lf 1204359)) (node (lf 401447) (lf 1035944469642133588) (lf 401447) (lf 401447)) (node (lf 136354475983060) (lf 7674593206973476683784) (lf 136354475983060) (lf 136354475983060)) (node (lf 3522875) (lf 8781695118660283990078) (lf 3522875) (lf 3522875))) (node (node (lf 1302673) (lf 1008900882047959084) (lf 1302673) (lf 1302673)) (node (lf 12953526453) (lf 1130493675550572552) (lf 12953526453) (lf 12953526453)) (node (lf 1892455) (lf 738667309400621068) (lf 1892455) (lf 1892455)) (lf 3473791)) (node (node (lf 50031738707987) (lf 100063074910262) (lf 50031738707987) (lf 50031738707987)) (node (lf 97926681079912863791333380) (lf 138000118136864) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584161841) (lf 8781695095570539806740) (lf 7584161841) (lf 7584161841)) (lf 10470015004)) (node (node (lf 125906229502117) (lf 9150503900445091135552) (lf 125906229502117) (lf 125906229502117)) (node (lf 121510062301381) (lf 134705745166440) (lf 121510062301381) (lf 121510062301381)) (node (lf 1810621) (lf 8781505954281794551846) (lf 1810621) (lf 1810621)) (lf 15301640264))) (node (node (node (lf 2483134469) (lf 9150539909450900865052) (lf 2483134469) (lf 2483134469)) (node (lf 105564995944592) (lf 1035945569556414550) (lf 105564995944592) (lf 105564995944592)) (node (lf 14832853205) (lf 1071957875511640072) (lf 14832853205) (lf 14832853205)) (lf 3408201)) (node (node (lf 1543675923) (lf 8043600170231632674868) (lf 1543675923) (lf 1543675923)) (node (lf 1564735) (lf 1130531058946473992) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846502) (lf 936825693676290060) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 810733704162213916)) (node (node (lf 1279038238836817932) (lf 1026920778115612726) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026937276964839556) (lf 1130500274633703462) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 2023635) (lf 909811792090497050) (lf 2023635) (lf 2023635)) (lf 117659824472116)) (node (node (lf 11879637129) (lf 1026926275673751616) (lf 11879637129) (lf 11879637129)) (node (lf 62128917192777) (lf 138002668585030) (lf 62128917192777) (lf 62128917192777)) (node (lf 3449251) (lf 855785096081817648) (lf 3449251) (lf 3449251)) (lf 123159530176596))) (node (node (node (lf 1122439) (lf 819749694074175532) (lf 1122439) (lf 1122439)) (node (lf 9002857885867424759972) (lf 119855224062042) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1576329145255452758) (lf 8560226073697495678984) (lf 1576329145255452758) (lf 1576329145255452758)) (lf 3359067)) (node (node (lf 46732801187861) (lf 1008905280094470196) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356162593) (lf 1130494775867523092) (lf 35738356162593) (lf 35738356162593)) (node (lf 136355080093924) (lf 738671705165398036) (lf 136355080093924) (lf 136355080093924)) (lf 112159515033676)) (node (node (lf 53330676293661) (lf 105560230330426) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729796874249) (lf 138001058709546) (lf 57729796874249) (lf 57729796874249)) (node (lf 8121147479) (lf 127555697704992) (lf 8121147479) (lf 8121147479)) (lf 125356540198966)) (node (node (lf 1044936280432230564) (lf 116555749425224) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 6107619411) (lf 6272523563778688778248) (lf 6107619411) (lf 6107619411)) (node (lf 3162391) (lf 936853188446388286) (lf 3162391) (lf 3162391)) (lf 136354072559706))) (node (node (node (lf 1206988891270258692) (lf 864785693569187884) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 105015642841239) (lf 125352782200932) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369789635) (lf 8559955859918876213260) (lf 15369789635) (lf 15369789635)) (lf 3506547)) (node (node (lf 1237015) (lf 1008906378532044854) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 1130534358420930582) (lf 4765294659) (lf 4765294659)) (node (lf 69826572574827) (lf 882806691967041556) (lf 69826572574827) (lf 69826572574827)) (lf 94568469331996)) (node (node (lf 8338730055520019054755) (lf 119855223881786) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927853687049044106) (lf 1130514568956166192) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 25233924214) (lf 882806693040783396) (lf 25233924214) (lf 25233924214)) (lf 12885491776)) (node (node (lf 24741897609229) (lf 8456585288) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916693) (lf 828747002958528520) (lf 14295916693) (lf 14295916693)) (node (lf 3244321) (lf 114361558089808) (lf 3244321) (lf 3244321)) (lf 15436071014)))) (node (node (node (node (lf 1335435) (lf 85769423634460) (lf 1335435) (lf 1335435)) (node (lf 516139) (lf 116556689129556) (lf 516139) (lf 516139)) (node (lf 16644833492) (lf 8781415865796572561416) (lf 16644833492) (lf 16644833492)) (node (lf 3440961) (lf 936856480941473860) (lf 3440961) (lf 3440961))) (node (node (lf 1302663) (lf 1035922479409578028) (lf 1302663) (lf 1302663)) (node (lf 1116998273120780468) (lf 1103478674856214536) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 61029808136231) (lf 828759097855049740) (lf 61029808136231) (lf 61029808136231)) (lf 12080734260)) (node (node (lf 711654513434574986) (lf 918834386655871030) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 117111747289283) (lf 138002265882656) (lf 117111747289283) (lf 117111747289283)) (node (lf 974931) (lf 855785094336987158) (lf 974931) (lf 974931)) (lf 112161729380396)) (node (node (lf 1368103) (lf 9150539929242110165056) (lf 1368103) (lf 1368103)) (node (lf 990906280989769924) (lf 1103489673596534846) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1720444884563640382) (lf 936839987327451174) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1032264))) (node (node (node (lf 4630814725) (lf 8265123215508996046876) (lf 4630814725) (lf 4630814725)) (node (lf 3959873587) (lf 117656200757334) (lf 3959873587) (lf 3959873587)) (node (lf 15101305037) (lf 855758702299824136) (lf 15101305037) (lf 15101305037)) (lf 3195211)) (node (node (lf 10403094675) (lf 98963563167796) (lf 10403094675) (lf 10403094675)) (node (lf 4362592311) (lf 1130485979237498892) (lf 4362592311) (lf 4362592311)) (node (lf 57731273498697) (lf 7010438369321756573716) (lf 57731273498697) (lf 57731273498697)) (lf 1116987274916986924)) (node (node (lf 103914386137229) (lf 1035927978309894198) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468229558448218178) (lf 1130511269750145062) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 2056371) (lf 101165405093914) (lf 2056371) (lf 2056371)) (lf 126455917625396)) (node (node (lf 15637733513) (lf 1035933474928508992) (lf 15637733513) (lf 15637733513)) (node (lf 1513271053890756680) (lf 134706147213382) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 3211529) (lf 1044936280431722544) (lf 3211529) (lf 3211529)) (lf 14227996756))) (node (node (node (lf 17716813828) (lf 8486322023603420708908) (lf 17716813828) (lf 17716813828)) (node (lf 9002857885867424645268) (lf 1035951068054077536) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 193520556818464) (lf 666609712812425228) (lf 193520556818464) (lf 193520556818464)) (lf 3244383)) (node (node (lf 117108525670547) (lf 9150611980239078457396) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691421873) (lf 1130507970007253012) (lf 106115691421873) (lf 106115691421873)) (node (lf 925803) (lf 81368558338068) (lf 925803) (lf 925803)) (lf 119856096428122)) (node (node (lf 158336117375009) (lf 981896874993221690) (lf 158336117375009) (lf 158336117375009)) (node (lf 12101532530700077006856) (lf 1130514568553513002) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8523800631) (lf 111055641034784) (lf 8523800631) (lf 8523800631)) (lf 12214845494)) (node (node (lf 1044936280432214152) (lf 1008926169741606984) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14295916691) (lf 5682263782215928414216) (lf 14295916691) (lf 14295916691)) (node (lf 3293463) (lf 107764488126532) (lf 3293463) (lf 3293463)) (lf 15033253984))) (node (node (node (lf 95118293082253) (lf 1026915279751938092) (lf 95118293082253) (lf 95118293082253)) (node (lf 135801968320663) (lf 1117019159479058534) (lf 135801968320663) (lf 135801968320663)) (node (lf 1035953273856082082) (lf 6125012663782550487052) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424633)) (node (node (lf 1252047979033059346) (lf 100063074795574) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 14161584323) (lf 1130496975293464602) (lf 14161584323) (lf 14161584323)) (node (lf 69826438324327) (lf 101165002637332) (lf 69826438324327) (lf 69826438324327)) (lf 105563585773596)) (node (node (lf 10773348923200854310916) (lf 125351439925306) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1679437) (lf 1130531061630828592) (lf 1679437) (lf 1679437)) (node (lf 17249018041) (lf 8781415882289246978086) (lf 17249018041) (lf 17249018041)) (lf 119859653066816)) (node (node (lf 97318390292621) (lf 981896877409255500) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002017000365523092) (lf 909801896485847048) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260711) (lf 1071984267011932264) (lf 3260711) (lf 3260711)) (lf 1032304))))))
set_option maxRecDepth 524288 in
private def p24431 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5f629f85331e76184434886031176078c7a18eb9118a0a1c0d4817d0a0a3bea0bec8c5035214ac29d81ad0372123c28285ad1e82238c79e817d14ce13e45374f4383c62c12761c55d089e16820f1c8bb03e23b0478a815103c62bfa45dc8bb160e07c47614f3d84760932761c94303c62d624a1c06d03d523160a882d291773d0c0f18f3b0c221a4433d860303e222ec4a182bd118a3d2c03681eb16ad250e0f182b71e7a3ae47a548c58a5614ec4a18291052a0a3c4e389c5118a154c2ba824d097205e42478f46928714ac29d894512223b0c14e824d128605e40be85530aea24d425c848e9177078c15b853f0a6622ea79dc53f0a663cec15b81e3055208fc45dc23b1e963ae479e82bd11763d340d78ec3051624427a6ceb90b1614fc2998587050a0bb448848bb8a7e14cc7a68ec31cce0a1445d4f4d8b1614ac29f88c512220a3c12b4f4b83e23b0457f4f498066018a7a3c291051e23140be89b49e8b07041774f43858a3d062758a869e7f182c31286870aed3cf6295853f0a7614cc4a28285051606bc0de848f09de29ca79dc1e3054d3ae60a78eb89e7301b42c28f3895bf01b42c2802d005e2b3456f8f39817e04e40924ec385220a5c45d48e382a20b3c0a88eb91e46162c295853f0a663b0c17082d304b20a1c0d488e70a0a238c79bc4f90b593b0e0a8858b0b0e3b0a79ac23f058a0a92799c3ab0a11174e2e9868b0b7d3ca657f84dd16153abe04b8eae9ca339445494bc3876a0d8c5e14f0f9d823c3c7948f2e9e630eac0524f2f842a3cb610b8b349e57125c2824f2984523bec2c5858705e63a7277bcb6316ba3bdc75f4e9d859a06a474e4f2782a63c9613782d29e4702fc7684eb5812e026c75a4f0f9e1e3c8678a8f1f81461422347c23b0d1d3c76016805e9e3717dc78cc6790b811a3e126868f05493c5e3488610977b126c24f8bbc9e2b0b3c14882d29e2700c402f4f1181460b4a787c21b0b593bb64de8eed09f2271a786ce990ae93c2e017805e9d373a6c2ba4f09968a127c5d94f078d16172a781c04b01153c067808f029e0b13dc5284efb8b5a086c77d4069814e01a2781c06b0082022a780c05900d2162c2c480410086052a75ec3a91d7918c633c86309d7b01ac2c28ebc9dff0bec1a1c40306853bf601181ee9df716b45698ef9844a2cda75cc06d1d713b9e3f987ff09fe1fe2569c5ad04423b9c76e8ec115a616b277bc0b501763b4457f4ef580be000407c4ef389ba2e3a778c07107520292777c6790bb53bb64e589c309fe26fa775c6890bad3b9e0358ee90b5a08845694ebf880603fa569c21b16a916b62c58ebf0b5a01ac5698ec51dce082c774c17103dd3b9e7628ee317393b9624b83429dc70b84770c26d05993b165a98ec517023afc2d681ff043a2d9a76fc231059d3b1610b8b5295a716b475f8203040a2d9c10a8b808b5b16b404d8ad28b5b3afc76e858b0b5a2d9c108821d035a2d4a569cebf1dba3b1416745e58d1617922d6cad31d7e3b7459181f10b0a07ec0f78b330046009c01b8ed1162604b403b85c90b5a178c76f82cf0146054c1be8bcf15ee2f2405d842302313b7e75f8ec51dbb162c1078edb84263b66037816b03dd3b5e344862c9d7f3afc5ce4eaf8b16161c7574ed38b0a048e03681229d6714fc299805900b60a1c7594ebf9d822d9c7698b8105c20b341368ebe9dab16b42de805e9da73b0410a8b669da305447554ecf817a041a766c05f1d97175c34485bc9d9317d4763c68b0ba53b161708b9c9d870b4c14882f29d8301bc0f54ebf843a2d4a75ec39306f13ae62c28eb89d7701b475cc0c5024d3ade0e282f29d6b01240454eb3813e0b4a758c09705a53abe05682f3059d22ae26f88aa9d5b064c7334eab8b0a3aa603681269c7f154c71f4e9d8a1a3a0605182ce8d1f3a0430845b98c9e15dc2dc86848b77154c74e85bb0d1d3a9e152852508493a9604083a69d47155426285729d4304540994e9f8c9e08ec2dc8609049d3a762a985a09d37093c74cc67d0c0b1a343024e938a9e3a4a2dbc67f0b6e187c16c45bb8b7619ec2bb4e9787a60fba74ac56106761012749c24104b13a46068824e9d1f14941274e8d8aa615da22fc15708bd186e2dd861a9d170f542124e898abe1682743c5bb0c360b6a306c6910c193a16326868d0cc9181e30382db0b6e187a741c68f1d031a443014e7f8472093a33ac6750a4d39f632586578d22195a73dc5b70c1e09a273cc441029139de202864b0ca71a443294e759ce2151a2f6c5ed1ce71a043034e718046009423f43cf855e16621e2c3c501320f3a246c54b091939be2af82c104cd39b61e983ec9cd7003c012832e9cd3094c06080ea9ccf153c14b82ab04ad399605e80ea9cc70ab42cc4e618c66397e33785dc9cbb0274050802882df05b40b785469cb709540754e59887e0e8a72bc05700d1196e344865a9cab02f40764e53887e0e9a320c3b90c5a1a243204e51955e108c5594e4f8a9e064c24a4e4b80e20bf47254e4d80ae02bc0344e4b871e0ea41ba4e49833606240144e47888e0ad42cc4e45888e1662721c43f0b3139062a28537029e05441424e3f8aea38f62cf8e3b8cf638e6348868e9c6f03340904e358ab215da719c3dd07be00a242ac85509ca064c4734855831e064c42a4e31847e0ae41514e2f82e206aa1acc33b06b1) (q (ReplayFast.packedGroup 6 0x3ec2ff8601842e2df22ffc5850896113c3ec45df8006098415f8911160a2e5405d85df165a3c4c2de86890bae03ec2018b8c8bbf07ec10e8b568b8b0b540d18261059a14ae07b82bf02a90b5e1cc808c83470afc16b800315fa3d042eb86890b7a068c7898b248347025c04d805f005600b45618bab01162cdc1018f2e80070afc10b80031602068c57d81fb043a2bfa0d1c2bf014605942e282250cc22c4c30081a28007085c2958f410bae1a242de80031e3a2b1a001cf410bba19bc2ff85d70d1216f4051821d00be089400180310bbe068e0d185e7892e14322efcb6703f62cca16bc2d70b16162415f81490a5714ac7a085d70d1216f42ee866f0bfe028c02f8217043a089400180311652068c7a984970a1a2d9a295c2bf042e08745808f5315fd0b5e2c58589057e052409480a30136161457e80bb1e82175c2ed86890cf216f42f3811905ae2d141bc8ebd072a2d0c5a48b3f069a3d2216bc42316950afe04d85850a7e14cc75c81510bbe2c8c15f852b05162cf45a58b1516ca3d6c59a894303de07c4011812502522b5c16b88f5166e3d847a9866f1586173c03b4ad796ca056474e85f91ea219bc56b85cf1e7201dc561452b9e9e05442958b591e9e028c113850916cd3d7610f821516d914ae0a880a3043e08842954b2788b6100c4b442bf8bbe054415f8b4b17523d3c2e5c21f16c50afe2ef8151013616145938b3d162a2d947ad8b35128607bc0f88023024a04a415f868b0b9601dc5618f5304322cda15fc5f5057e05627adc5df02a2087c59e4b65805a00bc5618f3915ad2c9e593803116ca3b5676a862c9deb089c5b34b2782a23bd40d78f5b164d3bd67a7815116ae3bd47adc21f165d3bd6130809f02d206ac0d980a30a7614cc772c50909592c9e7a78b57035e2c9a5b2cb2302a2098477a8ee51e9e028c04d8585043e2d5c5af8b5d037a0df42018b6505ea3d6a772c0a3013e026c2c28ba506fa2e8c01382f508063b940d54f5b869e0cf277acf4f022205f40a88ef509ba089c5ac4ef59e9e2c8c0a880a31dea14347a784971dfe2e8c10f8b5c9deb2eb410f8b669647177c0a88eb915ce2bbc7a7821f15d124c622d83be894f028c253850c8bbf054475c8f5d044624c22e2c5c50bbe3bd258ec509164524c67ad8eb902a214fc299819f0516026c2c28adf163a2ea402f85bd0b82170c34486790cde175c2fb8f6101f203f449880b5089e3d7a47ac58512620af447a4f618bf2177404d858501f203f405a844b1ebf0494094815a9eb73d6c0a88eb91ebb088c5774f5b82a2026c2c2826315be017c2df868b0b96085c10e8b6d16b2250c7a981ef03e22b340118077025204927acceef0bcd2ca65948ed916a93d5e137891083f705ac0fd462b8cf218aa7aac6190c693d4e03581ff03d53d4605c80b715fa3ae45734f4f80de3ba27a6cb1105b907ee03781fb03d93d2e78d81589e8f14ec29984b29e873c642e64f41817603e279dc151059d3cde0a8828a9e433aac05f814c9e070af416c4eed8d26184e34686129d3b056407c8eef0bed3a1e32485d18c3217425d5c06b015208147814b118cfe187a53ec74112af1ef406b8710928b003c020814d0249244617082cc8aeb154c2ba46598d1a1962308ce870c2119fe340867e8c9b2c1c75c8aee89071a3432642ef8476093a0bec17d090625145888a7d05de2db410a8b591dd223f610b8b3c8a5714245d642ef9d72162c2c3852b05de2c442c5853f0a660a2c1428ee9035e0a441058baa8a572c442c5853f0a660b545d588fd05160a14774852a91fb0b5448888fd13190bbe1778956975721bc45482bd10ed255e48889569623162c037806b041e1aea53ec94509062c0410c8b06928b120c77d89451e3e0b3a4a2c4831df6162c2c38f2105e514ae0d7820a890705f429f8533090625142958eb9118a054478a82cf050e08c40d488a50a0a3cdc44f452b82fa120c29582cd138f0b84582452b82fa120c29585330b0e271c11882e11d82229457f8a7d037206a42c18b11113e13044534a7d843a2bf24e3c17d090614ac29f853b0a660b3c0a989c7050e07040e782951622123c3f487fb098e1fe24e3c2cf01363a7477485ad137b088457f4945890614ac29f853b0a6622a41188a87059a0b3c0a88153138e29f414344838ede14ac29f853b0a66120c5838945046224444de82bd150e271c1418a7d835a06e40d48b11091e29f425d8a72938f14ac29d81c1039e0a54588848f1512131c53949bd8ede120c58389450462244429f8533138e06a414181cf137a2c424e3c5051dda2c4a4a2c483160e1dbc295853f0a7614cc45482bd058a21dc4308291114a0a0c0d681b903522c44247889f09762262241c76f0a7e14cc75c8f3b036a0a2c2418911046222a416288609223244415c82c5138d24464a282bd1221120e29d852b1e7607040e7848f1d7214fc29981b505162cbc5d589bd1e82120c49a4f418ede08a411f8f43054926f629d852b0382073c2478f41036a14cc4da89c3097612cc4de4f4385b2186e30d86109e8308c414e88a51132131c4534f3b9d721dbc29f8533050a3cec11888a91e82218279dc53f0a660a143b78f3b1222271c7a0c2c517093cee29f8533050a1dbc5c282bd0572251247ec2c111f9238e0d6828291773a64126417d82fa1dba0f1c153050d) (ReplayFast.packedGroup 6 0x172c4bb89bd8b5a29244de85330a7a10345234a498c7e174400182d304f23d3c1108ae8948f161456349778b12161429985870a7a0eac5118469081a2d845798977080607a45124a2387562f2a36fc5d10c7e3b8c36f8b8c937b2bdc5b146df8c7e17447718b950a7a18fc2e8800305a609e4299840d075e161c2c484691e9e172c2c286df12ee07a452a8a47089e28924bbc58512ee25c4227896692e7100c07d46df8a7a14cc20683af0b0e16242348585162e2ba422d840314451b765d18b5d12e62eca31fc63f0dba087c5c246dd8ba23d3c5ab863f836a17462e88003059e0b8475985cb0b0a18fc4de86dd169202c456b8509014a2d142d6806f0dbe137459a46dd8ba2000c16782e1171a26f431f85d100060b3c1708eb30b96161429d85330a1216b425b849f17261b7405880a4937b18fc2e885cb0b1216142c383af08d226f458a8b4b08b6292c5238509149213dc2d649bd856e08942848b1e8c7f18fc2e885ad00060b3c1708225167518fe00185d1059e0b841d58b930ba2000c16782e1171a174400182cf05c22cec2e883ad00060b3c170821d1e562e3c17d88f500060b3c17085cb0c5e1a2c31f836707062d5c7a98aca8ba326f42e585d10a122e8c58f8b3d0b0a14ec2998b7e8ba317444de8ba7167a172c2c2853b0a660eac5d184b7175a2c7a5bfc4b7175926f65bf89bc9cb702c45734bad893e293452884f7149d2dfe5bf852a92e70a8426d897296ff17441d5822316912dc6345863e95cf01bc0524acd80e20de22e8c5d1174617441118b428ba317444dec5090a5517462e88b3d0a56172c1d68ba505f626f4561cf2b11e926f6317868b0c7e0d9c1c1821d0c6b2b347a98b588ba314ac050809d00061744200821f04462d2c59a840303de2b9c01181088ba30eb404e834d043e088c4de8b3505f63d4c0f5833d158607c431a83830ba22bd2002c00506792d9e13c82d296cb16144c2c07106f925ae4b58984967f086c77c4b3380b60292591c353077100160028062963b08641118b3695ef08845e7496b89f2262a2e5c96b163a2ea42e5896b1df6000c57b82ce92d7172c4b58b2304422c7a56bc0710b0a2b5a591c21f12d52c8617e80a9074d2b5e1d480b115ae0df24b5c5cb000614cc29e8b1d163e2c847a78b5d16b20b4c167826104f20b54574840d162e02ec2018e9d022a25ac281896e9643172c58e8b1f000614ac10d8225059e2cdc1708b3a963f16b45d64b1d8b9624242e582b70a552bd6016807a95ab2f2429d8533096e3c244c445cb95f63ccc2e5850891eb0bec2edc34d067d172e2ed8bcb013a2ee42e58ba915aa2d8c00182d3069a176c5e282fb15ea23d257bc2e117292bd613086330cde177410e8b4b04f23d044d74ad580060b3c7748969967e2d2a2e5c5db013a2c8c2e548f59e560cfa2edcf330a12176c56a84230b1214cc2c3853d075a2ecc57b840d135e23d4201844d08d225a256ac21f084616144de8ad500e20eb400d837c8bb7045408b8b1d0bb62bd40018b3317520b4c167826105aa3a745904ad7803602922edcafb0bb6108c58e8117022a000c4d78ba505a60b3c13082d51d3a2c7a2edc4230b0a0a8456b8019002a006c05081ef0bb52c7658e8b3317523c9c5ca4b3f967e2d6e10e8b62967f01bc0f5821704622df2599c2a116c601bc591cee904462d2a58ec05915ae108c57b8afb875a142257bcba51e4e2e3a56bc2a115ab3ccc21180030b1216144de8071075a0de41be802705fa0e9c10c80a503de02a45aa49bd96be01bc774894384462d1215fcbcf08062bda001c2bf1286000c58449af95ea108c57845b18cf216c2253c5df135d000e4de84a700060afc0aa8ee312862e324dec0031e9e250c5ae81531e3e2ee45d182a11782166c3ba4943857e000c7a78f1f128626f458949438b0a2b5456b897312ee250c78f82bf02aa16b427b897495af250c78f82bf00063d3c0aa85ad04422b5c05d8ae895ab250c78f82bf00063d3c57d85850a6614f4206815515aa16b257dc9431e3e045c56bc0031e9e0afc051809b0b0a05542d6822115d22d8c201842301f62d7c2ee837d0cde0bd417e8633067a0d245ad494392863c7c0018f4f02a626ba56ac22115d22d8c563c403144a140c51349af96b208845d649439e3e000c484cf4f0bbd23d629e8533081a16144bb896f0846100c57845ff82fa3ca458945df843e3bd22edc37d16bd175e78c8644894f000c15f80a30bae2c042ed8b6d02a62b4c5758b7d0a1a129c05d849716fe2dd41a7840301f639841a045db80063d3c2eb821f16a917167a785c48baf000c7a780a30a122b4c2e2cf5d0b8308645ac40038146142400181530a5714ac1128227167914ae5a982231759000e0018ae71e3e089457b40038a56000c0518225163914ae0018b1485af161447a82b9058225da0d1c585121226bc162894e80071714295800305ae068c130891116750b5e29580a30a123bea001c5df000617dc33c85c10bb6017c00080fb042e2df42018b748007177c0af81590252000c2eb86890b7a017c015802d0066085c5be845b012e026c5638b7105ae2dea001c1590252057c56b858700060984166858b0bbe0bcc15f894315f62c3c2ff80fb016a02dc56a804f1cb52b5e2ef82bf1e2616f42e086890cf2175c2fb815f1286085c58049438176))) (q (ReplayFast.packedGroup 6 0x6600c800303d1006611381e103d618d40fd8b2f006e2cf416b8b1f174a01bc0f7816317460bec24f801915de02ec00585af0d1618bc77f8ba88033000c553822700de00640f741eb8a7e14cc2e5828b05ae14ec25b81eb168a2bc45e48f09094e2f120f5c22700de07ac16b85b10a6607442e5853f05160afc26c85c0857f14cc29d84b70b0a0afc5a98b4316962d3c2118499125d0afe29e8533081a16141bc892f12462ef415f8bc086f3108c5e78bbd06f1172e16b822700de07bc00c85b18a6614ec25b80030b0a2a6c55c8aad1ca2180455942d7844e01bc0f78f530006162429f85330a7a3ccc1d182d7161e2c245838b0b15262bf45868ac100320e0c1458ae5081a098c201891a85af089c2c48f531e660e8c03781ef03c2000c2c285330a7a0b5c5538ba5174e18d45d48ba300320e0c2118aef081a100c4fe42d7844e01bc0f7852b0032250c299853f05163d4c799806f03de058c0f581f103f60b5c05d85b10846170611881a28b632f2c5dc8b31159e0bec01b838300f6002c2d885cc85af16241d18585135e2bcc55f838312be27fc162891c8033008c00c853f0a660b5a295c00304462a6a26cc423135e098c5a5436586ca2a9a1bec813058220721bcc4d912750d960e68b8485af041c0e68282844f089c10f821d1679089e5258b5883d32a4c0e68b0483cb108c5ca40639e8e1412001c22700c60b5c0018afb15a5000e113806305ae000c169827904c20b3c16a8f4f00e216140f28ed3024e1b7409480b5075a177c11085ac83cb000c113836505ad018e11382d700060b4c13c8f4f0b0a0de40368003024e02d47698129044e3c8c1698261059e0b54031817d0b1616242c385df029a08840f481e50b5a1da438d8f33011211a43b2877117861daa1bcc06302fa193457f81e91e662c3457c8ae50b1214cc2c3853d161e10342348b2716110d96169826d00c62c12170cf3b118a0b8414342d7844e000c2c2853f0a660b3c16982d504c20b5c0368eb91da6049c1438129004602d417081ef0c5a177a16bc22700060b3c0318afd042e271c580422785ae089c1bc836516790de611382d712ed0d967a7836485af0b5c484852b05af142411380030b0a027416b8127004607bc1b2cf5d0b810b5e03182191601089e1b28227163e088416b822786ca000c2c48585044e172c7a786dd0bba19341d7807106f20df45908b328dbb162c2c485851449193603185fe8bbf2ba474e8b168bbb018c0be8003161a2c4c56b8f288b970d94295422786ca089c04e85850006049c01181ef0bbd129e2cd8263127d089e031822716250d9603180030b1616242c28f3306ca2c1c5d3806d1da6049c00b80bf0dbe018c3268b0715be0eb45d28ba917460bec36e43658a120d9479980630b0a14cc29e85cb094e2c345118eb915e610342018a27058e259a2e5c09d043e172a253c3ad013a177410f84a68bbb29247a780a1013a000c2c28a4f1d72049c01180b51586125c47a8633043e19bc5b18ae90bba25ca561c53f0a6606ac0da8284949f29247a78063043e2bfa524c09d000616145248127004607bc10f8a4b84462cd2524c0630b8b088c57e43659e66018c001858b0b1216142e28b07174e01b47698127002e02fc36f80630c9a2c1c56f817d075a2e945d48365174528960368ed3024e005c05f86df91fa02922e2c21f1e66018c001858b0b1216142e28f4f16c22bfc0368ed3024e02fc36f8b3311fb02a40a646df80c62bfc75c8ae90b0a01b40018127017e2b64017817d075a129c5b185cb06cb0d9436ec34d080618fe030833d0ba33b5c2de42d780c6000c2c28b0716b201b416b45c58a12027411185c48b97018c001858516120b5c5ae45c580c6000c2c28afd05ae2cd2253c063000616145858b5f05af3bf409341a385ae068a031c5d10b8a3bec2538215094e018c7998b6100de3ba410b8b488b8b129c2e885c50dbd129e2e885cb094e3bea2e5c5d116da129c1138b80894f17440318f3316f5018e2e884a71df6018c31f8ba2894f018c00184a705a6172c1368b8c8b9717445ba82171685129e03185cb0b0a129c7a78509075a1b72253c063094e23f431fc0630432129e2e88b7480c717442e585850a7614cc03184a715a63b1425b863f148e2cdc24f8f051499129e0318a251e9e129a512c0630a5518fe2898a468c03166c24f8a5080c714242e880631e9e180456984a68c030eb40318f4f069a17442e580030b0a14cc29e860105a6098413c840d0c7e08545248a2503d2259a524cb7d08062baa31fcb6316be2ba417d8ef7080617847aa833c8c0317447ae80631e9e18fa031c5d100c61802523c58514ae294c27f8a4e8c0314ac59f8ec480c7174403186011695018e2e8806303c218b6797821d166d018e1d6809d069a174452381ef004605ac5248217168a2c9401880630b7a1a243168ac2949302842e8800316ee2ca417d803100c616f4344862d067a1004201810915d5291e7968b548dbf174436f89bd967a25de10b8b6c8dbf174458e463f8ba217062e08b548ba31b7c2e88f4f00b6000c4bb863f059e0b4c16a826104f226f428485ad0442000c5b08b1715d202c405d80a51d3a01ac0968ac4937b2d741108bc107562eda4bbc5d11e9e172c001863f05a609e44bb8509137925de31f85d100060b4c13c86df1e9e) (q (ReplayFast.packedGroup 6 0x1732575cf4300ed2ba605b80bb18b92b960658ea895bf014c0144ad988f615b42a3433f89320cfa56bc2410566096256ac0a9011d2b3e223808902992b2e3168698958f08c41794ac58316095a561c5a50b312b0621e8598957f0f8421640f5817e047a077c0f5001e03ba55cc0ab07950cde0448212865b0cb40098336956f150c2494ab387a6120c1f64aaf87b60ffa556c19704b92a9e19283fe954b15bc2064aa18556064c12f426984720b041344a9d8556166212dc24104b52a6e1928492952f185473982ee952b120c227866508b92a4e23c8028951b2a341274a9181ca0ffa547c47908ee00a2546c5210aed294e2a5859894a32c4416d4a4f81ce097209bc0d7026d0aa611d82a8949b08c4175413582ae04d2525c67f0aed29261ea8426948f01340464a279e0e18ba4e3c2fb069e271a512c4031dfe398407f4a239dd617224ffc441029927f60198349138f0cfc4dec5d100c126be020808c92ef0eac2834969829e031408f4967813214224b0c0cb023d257e0a78106928b047c09180cd0855250e49884e9077124ee1038598925f11142cc49238566095a48ec0f1088a052248dc07709e201e2488c5350b0524261208256917b01640a980a485cb0b942cc4887805a0d4c1c580611e8601e2435c4430b3121260548205046d20760ad85e30b65204e07680f50182095a38dc2f706791b7e0a980591e611b760ad80791e0e17d2348c02d025a089a346c27d04ee151a345c5d50b991a2678d815a8d030e2c03c4679849a181430e82d88cef03ec72f85b2841308242cc4675815605041cd808c8ce7008c0ce467181f63d6408c416f82de0672337cf1900c119b624581dc8cd7153c2a4829e8cd30bdc19f466782a607a2331c4e70e4d00ee01d84e702fd19867758f408cab3c64032464f9e32017a326c12b005e089a324c62305b50c0618082ff0a8d18f602f8ecb1e810a26316845c85030a0429c82888c771a0433a46398d0219aa31ac6810ca9183e340860e8bd71a342f545d58cf217522d5c6890b551896344863c8c47189431146178c4a185a305c6250c1517c631285f08c5b19a433346298cd2193a30cc6690c7517be33485ee8c0319c433645ff8ce218e22dac6910b6917f630c86628bf7186432445f98cc217f22f1c66f0bf1177e34586288bbb1a2c2fd45278cee149a2dac6730a4d002e2da800a8b6716cc00545ab8b56002a2e5c04f1cd10dd60388374812301ac048408f80d6023a247c54b091d096e2a7825a84bb153c12e437780e20dda1bdc07106f506ae02d81aa83df01bc0f741ed80de07b2216c585085910be2c2842e88631614218442b8b0a10aa083c059020d043602c810c821f0164087408d80d60232045c06b0115042e02c810a8213016408444958a961252248c54b0921124e2a5849287ff15341ff42598a9e096212fc54f04bd095e2a782568b0715242c145c580da38da090c06d0241047e036811e824b01b409244338b0a10ca031c36100c5170602d8e2e8b63000c55945af80062aba2d6c003155914ae0018aa085e3000c54842e980062a3a170c00315250afe0018aa68543000c55b42279e96017a0f4c0591d9d07962d48598828b255c45e4143828a165c0a141a38562082a093c127025a04ac6384127992604bc670406985e216441744063803214fc29980631d720b82031c01900c60b4c05189110b0a14ec299812700d229541b281d10a12294c25782bf0b5901a6093817d0032018c03441278032018c4888b050032018c48882d306ca028c2c2853b0a66049c0e88509044d049e00c806992220792031c0190a7e14cc034828702a60b3c03182311d81018e093801900d2068c0f4817d0b0a14ec29981d100c612bc2d682a10846295452382bf89f22932150cb5b1695068e299853f050e068c00c81531dbd07a62c480190a6614fc034828702a60b3c2c381e915f22c3c57f85ff15823ccc1d18b0d08d2116c1c1896103ce08c444341e98032049c299853f00d20a1c0a985850a7607a40e88063044f12bc2d68a4709ee0afa0f4c2cf084625a2093c36500d301a409381fb1ea63b040f881cd00062a4c54a8e51152e2a3405d8037025a01dc08c85c90d12178a093c1cd00062a6c10e8a9c80d300647ab8003039a2a4200cc01905420d940348097044e0062034c1e900ae01b42c585890b0a3b4c09380bf00d20532253c1f9006e01da150c2a1094e06ec58e89bc894f000c5538219154103e605b80f88543000c15081b5036e2a921b2c00315490a860018365054200621bccef317390a8629580ad044f395c0f4c04300da162c2c4858512890066001801903d22a4c0dd8b0483d3006400181e900323d3c2c58379094e089c0dd81b104162e3c150858516d62e54211886b03e62cb2113c4a705420de400c8f4f0006136411381af1549089e0018aa10b16161454b820b044d13660018e50894f00647a78003153a06ec5ab4379803206dc00181b5154907a655381bb1709006600c81e913790b5e0238e4c857f13d4528422783e621aa0f5c041014e395a0f4c0191639068e0538f00803300642e28b06803300640018364803300640d180a30a122f2478485330a7612dc2c585890b0a2f142cd8ad514a20a8408a8b5f10923d4c0a441a38a66006405185090b1614fc2c385b1039a0a0c17681e50345) (ReplayFast.packedGroup 6 0x292a7cac2ad15853e4e7c984e109be27a27c9c9f509ce279a7c8c2c115fd3e3e4fd8a81097e29da7c6c0a3020d3e060518f809f17009400980f095e315245784f8987c600a27a6cf4d0aed3e1e2af82c10b3d3e16068811102953e0e18289849ca311bc2aa8e508aeb0bbc74c85749f0307bc01389849eff053c06281209efb15dc46ec67d0c0a120c46e4b2d965a0fba303c6071cfd3d6e26a8f5a9ef716045fc4f5784623d5a50ec55b09f2167250bca1714393de62b284ac9a07340c2898cfc942f13e450b49ef89ee13fc4f74a5d89ee13fc52e4a1989ee13fc50c4f7781ae1c5a7bac4f709fe23927b9c3e50a8d3dc61f2810315493dbe06b86fe9edb38e47a34f6b8a5216622dcc5b907e53da627084df13012b0e2a48ac2943713d450d44a1867612824b6c2bd12d93bd6118821293db27b44fa4e9781ae055c77a8e969ecf13442474f6589c2137c5194f6380a60e9a731ce631c693d860cc8492961713e4585497b89be25ea7afc0d70e15290626f8a409ebb063c249468f857a1a3a7adc18f09293d660c7848e9eaf063c1094f538fda13843fd413382ae04ca7a8c4e114653d2e3e48eed89ce1f2a75cc23304253a3e26f84e11089239e1628f351dda167a46ece8f07dd236e47388db09be2372473c4e709c2239a759c55b1d6527ce1d789f2974b02e475c45e1806e1782050c34f01412c162a68ba4897b12f45824f0581523c12762c0351d8933862238ce096cf054c5b34f4785823a224afc0c512bd2a8614b8aa08b63161409280250246028c4c281510031006e02b85ad003616c25afc2b116bd19d602486749e83012c0ce4f3f8a8612ca79cc545050d3cbe1d6850699bb0ae40ab8cdc9413013c0794a07940e282427484e7140928265038a6f09da2822503c4df09c613845034891912213ac50e4b018ac2155c2ae8a8294d7132426184cd14d527ce1a68ed293e327b44f984f513ed27b627c84f713d927ae25d84c9098e27c24f2c9eb16022792575c02d15d526be05389ae9e5b10d4795c3db08593ca623e80289e4f05c40f64aeb95d6017a5e0c2b117813c260b481aa9e0b07fc780c04d01153bf60238e569df3111c0a646b388860ffa358c6b309be1ac277bc3d507d93bd6241866508c516de2db85789de7152c5d14ee9805e17f2771c2dd08c618b431045f98bf205fa76fc4d5082d3b4e769835306aa389a769ce1906ae38725d7c355175d3b3e1f5841885e31194178464f8c9e17da762c13100f13ae601a812f01b51a2e01a868a9c6f15041ff46d9883e107426cc44307b20ffa178c4670b3102861a58e368037028404f805900ae006c00b853d0a6616141788b651d56103420184d90db117f6344805e8bc307e403d42e788a617f42f042e585ce0b92759c4f909413a7627c82c1161539ee2ac8f0d1cfd39e603185ae9cd33cfc1774e638cfa181473f4e518ae616d433d4e37868e311a717c475091d2f0e07686198a9e2f0a25ac6190d0912c625a8535096134ce1a48de2992336ac0fa8dba8d1704c43454c85990a34d40978c90990b04c40958c8492770e7449d4aa787b2110c5534ce181120e9a64dc2fb06cd1aee35d85788d1701e434580da992730b4647c34d06a6377a641c56905262d8233cc2390cf127f617b89fc8d330adc14542898b420a2434c4bcf85823a245e5c2d91793188c34d4acf856a2b3a5e2c605049d174e06d85d300bd2f0e1598e449783065c5decab704ad18ce23a84b2800b170c319834d000905de2a0854502ed2ee606580c1028d19be1dc866f0c890dd617e83748ce30c142a340bb817604ac3384a5194a215e25dbc13b01e9229650484f111492ece27187ac975b0f0c2344ba9875a0c141bb4ba78e7a1c3406b87b8974b0f642b785469747169c7314b8f8a3e14845984b8d888211a25c0c3e108192dfe14e8b6096f705240a38049011d2dde2338e5296eb0914070825c96db01340484b6b981e36141a48d8696c715945b0c5a50b052d765ae86bc96bf01ac037819704212d76035806f04622d6e0c5820c96b3062c12f4b558556095a5a9c1f919350e861d0809d01260f3258fc09d012601c40358b1e8a4f149c31483ec969f111c1d146d789e21b5a5a5ccdb199604b463446bb8cfa181417746b98d761ae25a4cf3f049d1aee27186ba968b063c1064b43855e01ac0368e78967f335c0968c60967b19f43028f3c966f01c4036842e966b12e424746d789ca1b5a599c3d507dd2ca6038806d086e2ca2598c3ef165f093c596c60b0ca12476035801d001a01b448e814296530f6c2184b2780d601bc1084b258de6137c37a4b1385622c4a378c3e108651af635e86f109d61aea35ec4df09ca1af2372c231041d1b8e37184e709c21bc2371c6e309be1b92589c18b0421148e589852319ba04bc6474b219cf61a52589cb131a652a762a78a9c963f0f341d14b1d80e201b41f08430962f007404d81068c7718ec34a4ac7855a2b1a58ac59705e52c4e66681311905148e095812d18d51476026808e880b14742918404961f05cc0ba854682cb05942d54b0d82a2047a585c55b0b3d2c26725842d07f2119420f4b07995e00d46804045808a395a582c4cb098e27ba580c4c1098a12f44f44aff94a238d257ec34d137a0d0257cc02d070601e257bc42306cd2bce02780f095e3168c2cc4aef8c9e)))) (q (q (ReplayFast.packedGroup 6 0x126c6f845b38abe2c8474443ed9d0a0fb201fc2f9007e16ca84ec2fb0679426e05c8118a133423c30e4f2b886e3caa84bc2af0a9a24ba68dc5811a3542562ab8e68915308ec454509385724232251c1a1094542462b8841ca11f184c846c23b0549422e0ac8f1b9e360182844c1111e69421e1a48e20a10b150c29a82868b6b08ec2da5083981e127c6165081847e0ae4133507f9c6e124a83ecb0f03dd3d5e1568f56a00f02248034f498b4e2e3231fc3531e910016002834d1cbe03ec00480010c7d41ee21e8468a0f3014473580eca0ef0ad45785075831e38ba839c0431cad41c60c58212958b0ac4562506f81ae0bba836c2b10b312836028832e8bdb17b41774a0b941a2a142748a0a941b137c2718a0ca0d711347445069809a01440a1506780da41960358148a0c701ac03883a4a0c3040c143505f850a06bc145505d8846326a816d0232059416e1388546a0b301b40358142a0af0c94246505588ee0c8c24650538a8614d414250518bca16fa4ffc2af13fd413e15e8748a0430cac810504d88f2061c247504b829a052405f8af2a0930144078504784923aa26e5cdcb13993f661f18306813f01b4754809f00512c062b78fd894732c0451c4e49833639226d3c2b3029a052406e8da69d933b2406d452b9e1e14aa822c325074d0d661d78358a0870c8c1ee83fe9ee715ac7b94da780da00a26b6c59102992d4e6d38b531ad940f6038903ca0830b0415e88569e430af41524db78b323c840a443cb812e0f2a6bac14f0211328e6db8ca303f235d281fc05309191a0601c86808037006c0a4814d00da3b4405f8f2300a2006481ec2fd005140ee05b80fa9da3009c01185851d523b440518b6596ca00620b4c3ff081e14dc2a283df1c6605a481cc2870506054c0844e4985663922134c55f04d1372e4c782b9128d372615e82da984f309c6e483491b9539267249029207140462b690230a8d244e8088912a073037412c48ef857a23ba81bc02f00c140d614390338192151a818c097059d40be1a58357185940b62b78f72a0570374014502984860914014502185660c8c8105023848e408a205c40b0812151a813c0990a1940961f09004a04709240144e3d8aa638f2810c0e72039244e4ac82c51225407e1d88462a03b2dd412e82430051406e073825ea03315bc1f282490a8d3a561eb84511d29405e0448b4e91e70af416088f2a02b0ae43ba47c58f8a1f3c22887c68fb31f64809c44b0f99252e4a582c51209404616082bd12012a960828aa4936326b422689b0941f27ec1d88a0ea01f183c34a500d8ad24022578c44115e1402e06080c30a8d40261248282a00f111c1d25005887610aa801c23b047223da800c0bf02913ffe03f81489473155451c4ffd856a02247fdc18f04213fc600e8ff0895f15ac2574ff9812e0b42337c3810cdd3fde25f8a7e81ef157407b4ff59fa615ca7f9c5a715393fc600680f11f35128627a84a09fdf06cc1434fed85320bb2794c3c30782029248fc56b0a8e1a6623d8f28880f11f448f40f78ca638e41eb8451080e168407b86989fd70c7c1ff4fe9830606440144fe787c611ec7de4ad987c62b627f2c4e513693be674383b894b318942e4488f911e296252fc0851df1297652e8a5f14c9270e14e89c291373f2c26f84e509c2226a7f1cf471d0609323e2c44d089e1f127f0c011004603c27efc14702923f7602480f09c7b38f42bb4fdb8192042a1e5c0a307953f661f18546952b2a547364fd78b06159c20c414b809a052a7eac4d516fd297e27a8a5e923f069c259485b90b613c4271886090b7247c272885a91270044013832e9123224426f84e5112528562238013010a0ca44564a13942a137c5094fd38aa615642aa893e9fa3137c3fe4fcf82120a027d6c479030a124a7a2cf4505d9232e26688ca9f3701b4035814a9f1b2b347c6840c915b3e6c1d248ab85fa0dda454c5531691223645484e51159222e44584e309ca137c44648a7914e1394455488991123eb25b1c4e509be218a292c3d10a4a2d8a5e5cbcb0b3d3a467c382c1179522b626f88ac96c73a441ff4a8789a6160a4e1c4d316c522a654384eb115121de4e184eb10ed229617e837a9117229427484eb1115229e54284eb114d3a6674c82509f9b041c2064fcb8fd213bc3954fc989de21da761c2c11d853f1e2b6847d0a8d3f1602480a901153f062218fc09f87395c0ef4fc1810a0c9c1d34fbf88f206142474fbd8ad6151a7ddc0531f73013c1ff4679858219e2752c4471d493ede18883ec9f6b014c199460782ae181a7d9c5290a5a12b27d8c40318e92cbe59783f28b3b113c2ce4faf8472158c2da4a93892a123c1948a929efb15b41434b2d87a62cb473f4a0588ea22ee2b68f7c912b22ec71a488f89ca2252338c2950b05093611c824c86070c0c338488989c6139444744ed9112281427784ed1115281644c84f114093eb645384f11415222627184e109ca22227d5c0d714053ea6114820a9efb06a42594a03971e3df2303c2c10c0d28065008a5909da280a500c4e309c228027d3c53509191926324869a9f4b063c10548bb847222ea7d1c3a907993e860ab87da9deb0ab477a4f9f81be00a27cecf751c7d3a6674c8578898f131c26588329f3726141d483a69f33055c3884f9789ce270a548c443064e2a42525c6150aa6) (q (ReplayFast.packedGroup 6 0x8c437986ed0d96141c37a86bf03ce13d460f8db5036e12746bf46cd8dc60b2c36384b90d9a1bb437a84c30da91b36049806b00de19c42c88ffb046d1b260978c8a8d8f0b2c37184dd89722812165c6e309720b2c23a8f590d790b2e04982cb0dd21b9411b42cb8dc61ba4364809b00d63d5c16584dd0d8e1b32364c06b00de12e435e8f571eb2063c0e68535042216442c1809b0596007c0d586c90d9e1b2c37682b910f91bbe6488ca68c9f321432746e98dc62d1435e450d97ae14345ea81f317b114360fa81f71811137604e850d003e06ac26e8c528d8f027428686eb0dde1b1c37484f70582310a26ec49d09b92d16035806f1689303629c8f3e89bb0274285801f035601c460a806f09ba306424c86e889bb303426e8c18998304b40ad4cbf87fa0cca60dc56d18351b96035806f0d7a0ab43724c1b8352301e259854305052f5e5eb8c0703f2306a373c6f309c21b9a629cc530936304a65dc443064a38dc54d4c7f9a3634625f9c32b1ec12fc610880a9011908f623c81871535034e11e80d3049d2fb615e90991b912f7e55a8bdf17992fae7a18af497d31cbc3a880d70df52f9e25b84d697c315242a6841a97bf0d345dd4bdd8ab23c341264ba58fde139c3ff45d18ba24272170c39301560b82584c4e7174d200e1cc8a468fb3201c27388028f6706ac0ea47078e6e1c1c06b87b28f8b1f143ec87e4949b15b414542639b1e349c1318dda93a70a7452641e1857238c416c81e11f5124be2a682b5125d273e80580289383034435d4091809202424adc95b12db1f6c27387e092b711d43f084d109d63d643924955a05a00a2338c5690ce1128626184a082bb116c0ae491b826200d403b84f11d8922165b282fd0031175673683d31ced0dae442836b0ba9243e05f80c30859242622283fe91930a3c48448858262175243fc131025631fa43ecdd5093a360a41ec56b080e428c014482d93822554162890e9057269c4b68a428c9f193c63745e58bca318a327ccdf025a333a2f2ccc7025a33622eacc8d025632021b5c12f1a610956155825505e501d61fe807485d3008c075427d89d61c4a0b0d00b01d50466157814880eb430c03a807313fe046401a83eb08b20b54764827d081e169c21e81610bee17d42ea8f0701b62e9403c80b506fe11a417490c702110ba616a81610be6196c5f98bed05d2108422a86fd023e0b1c0a88bf085d3431c090427d88b20b5408c803500ea193c0b041198b4e10f423490c300ea01cc4ff811904fa00b416a84591e36057213ec40f17d610541fa882b17ce100c5ee8d7517be3cb4584891b105904661d790c300e627fc207807505aa0c2421e8459023235d420a83f504fa057417485f70be62f745f586310cb6100c22b883d08a6154c21085771c961a0c5f485ff1dfe13141af42e984fa00b416a815d0bea3c1c03b81f10e0e0d3c6ba887d06d6100c43f82e91a110dae65f82e9198109f65f3802d0bf90466861807505aa11640ae85f51e0e04644428be682330b5403a84590a9a430c207827d02ba17d47838b710bca23247968beb1c962fa417d842306d6046400084e500ed232616a807508b2232248dc42317d123260ae85f51e0e2216016891a85d30864111821f05d2073c6728f2719d50ba603481b919cd09f6174807313fe0b5422c8bdf199e00b41a78cd519a605742fa8f0700ee07c4442827d199a088c10f8cc71e4e3322442ccbb08061c1a03ac07505aa1164442427d80b2054c853810904de09e413b827d003a003c01290351e52121c198487f9a2a100c688487d82a2048c21580fb871e274a03ac3fd081e430c03a8129025a04c416a845917ce2f7c6ba815117ba2fac201815f0bee17cc777865b01f6114c05a886988420482172c48b214901d61fe8131025a430c16a845900ea22145ef4075881e35d4862813100ea169c17682ad02520b5421e83f51d820b9408f812508560e3c86342e588b202d40af85f71dde33e4172821f19d90b966848973197d0b861d483c880eb430c094812d05c210f42a682e508b2430c03a83fd02620b54434887d10fe2f9c442c02d0b6121fe43f821917c121fe1a7821919e521f65f28d05069e342a434c3fd037a21a4678821719d121a610c822319c916c6327815e85c316c4170407587fa04c486185a7087a153420782e9082a2e8c54e8075064a214e42984eb09ce21fa429c9e909c227d203ac13110fa221403a895b212a232203ac07510d24254429487d939e01d443e50c7812e028c1e449d3875222aa442c88500ea274a862c5a720f542fe00790be854b08fc15250c38b4e10f477e80af08d143062f285f49d9302dc76450bf804a0cc285ec027004a42f2764c131006a3b240af50bd84960c0285dc8310992211a85cc475099e123a6bac0c51ae942de0218e64a16b010c07850b3821a042c04b90b1801e395a857c44f0efb1df40ab8706a15b1e343f281570e2d3d9e23a8f66a15707ac0ea4435886a10b2854c0bd0215429e0a9810ca14b014c0ce49118536064c85282570b22244424750a58a86123a851c47b09652b5e0738ad6a143257c206463b8c76168232ec4530232179432e509f859201a234bc6010d2d17a615585e89d27270c14e84d5190617040eb4e85851a3a4a2f4c28d121104d611f8135057217a478b82a495730e4c55c4b21893e) (ReplayFast.packedGroup 6 0x25462c783a692730aac2f4804f1d09243615a814691f711ec25648a58aa6229452b48e385622ab2452c55309be29523e9c2b103162322146c2ab048217a414688e305d51e3626f87d28ddb009400980ea8cc3165c176451b8a6e151414241e783ce0cec6d544bd8b4e0abc17644ab829e3aea254c0d71d3e0fca139c54f20d907061598a4e82e325ec4bc410f8156022a07dc5430a6a0a0a064c59716aa097c06080490282023422180ec8167063c7b34095872a229203fc6ed0f1a0b04162876080b7163c6b6405985563a1200bc9e5097a27ac4fc4005809a40f2000c05b18c626ec02d8c6313520014130805b18c623ec5e9800118ce02cc10a8c6518de26142e0810f092e31c44fe80fa800b016c631805918b623ec5e98001002e25440028c67042a08646328c6b18de26140b8834f00ca01fc2de866118b9001602c8c5b000202540028c64812b2d34635805b18c6016462d88fb17a6000400b895102e201fc62e8b4b0c7901fe58681ed1d5210ec03f405b98d2000404a896518e6085c63388fb17a6317c02d8c611e26171c2fd81cf18ee0d5c5a28c7480b7085c0e08c6680b30164254822318d22efc635405998ce2cfc00b89511272041a000c059167e0004639805b130a01644a882cb014a0eac10d8c788003016c02c88fb17a625444868c7705960d5c05284ab18de086c63c8989075a06ac63a8c7104c209cc20180c9213a00047aa85c7068112ae63b8c6f092e23ec5e9835700b2146c10d8c79075a31d463888f50c6219144988c5e80b301646334341869a018202cc4ab09522c4c47d8bd312a6016462d8c6f069e31a40e08c61006201842de8ed70681254e2548953044a31e24a9c2cb11f62f4c4a880a5075a31bc63889c7006231840d68c63043a2c9247dc953042e23ea334c3450cd126260b8821518c926166348c7715fa12ac10b8c66895712ac63b496f81623cc21a0c34118e923ee4b78c62895326a4631427f8842261207fc98506ee10e4216401797aa005c63c821b152d032613f80fe802f2f5405a8023002e0eac1d68c7318de31d463884a90356098447d80c918b6100c75f827f9cc24272064c02317aa12a40d58abd1576032413f827918d641f45a848fb869a23ec5e944a9802e125c1d68c7118ea31bc5ea80b5004625440f78c65043e31ac1698b6704c2289462d401797aa005c00e802312a202940f78c650a0e12a44c44bd598c60874632802303dd25961128c7912a20eac4b24bbf92a23c925a8c21f18c92d361118219152e318a5a5c031035a31825a2c51512612ba62fd83b895bf0d1438d495195be319c574895117a52b7e56f8b3f842e318a589c49d18dd2ba66378b4518d6054463a815318b62ba45898c7715be318c4b982171cbe319c2e18f13167d2d1656f822318c52cfe0e28c6096272b7c6318c6f069e088c6358b131d960192592c1fb18c92b7e4dd8adf1dd631bc589c15302a2316c574897318e92b7e2de8adf162631dc0d98f1318c12c4e032834f18dd2bf60de8c628683100c1a04adf92de2f4a54bc9a918cd26ee4d48c67043231aa4d4c1b518d1001610a800518cd043e1a782fb1352125c0d58f090046318401880610b7a3b5c19e84011376054c08749a9938e00c44c4496f837631a2255c1cf18d112a604c8097012612a45e9896f095512a625484ab842a319a254c0b118e6025c0188497157a2aec6378afd0802087c1108c6b18f212a425589a913773ec462d49a984f2043c0639032800b31bc0568bd3016231cc7d88004931331a40d78c6092df015c05680a492cb085c10e8c671cb63192180c30115bd09ce634827318b523ee1a588fb18ed254e6338951839a31a249fc51b077d24e61398c6881f703ec636490d837a31a247dc1d318d123e654b908c80ff0ad403f814c90f71c642778ba686d70dac5a5482d905a262415c893e90e724e44dd82b91305219e433890d058a254a433c2c1057a23e2432c82d05820af447d485990ca216443382c510f521968208865057221ca3c6c6ed202a1e323afcf0903bd1bb6376875e9243244c6e5490b92160b144a84827933e209c06b88c68dd71bac3e147198e421bdc06b871891ef3a3c388433f85ee0cfa477cbd11776127c5a640f3809203ca43ec05101e51bd60a880ce8de71bcc24d849d177d1bce5a8849916810eee74383ba8013002419e46eda09e1d2a375cf770e8d1ba615e82c111ed1b5605790728da70b0447746d19242259415c89a08d9f25bc49682b913511b361a6834518951b2e008802706651b160ab8ea08d870f647de46c181ce1b02165c6e30d7a0b2c25c86c30da6130483a86d08d870b2c25c84c5099a41d437546c1856611147cd46b783263d9a1b1c06b00de2c4a093c6c30d6e1b04362836300e201ac03681270d9634dc0988c868d9701c4035806d024e3342363c443064a418a00acb29002a01ac010801d001a007c07680f10876369a354c07100d60e8a34fc58f0b22419a327c06b00de164410842cb859601ac0378b130d790b2e1658b2509721b94035801d001a01b4327891d0286164406880f10ce22ca420886a50d6a1a8c34f86ab0d421aa417784511eda180a353c4b9069e3b4a327c00d003a03ac035806d0d3a193c1a786a68d7f2cfc662412f991234b40978cd685971ba436382cb013a01bc25c86cd1906))) (q (q (ReplayFast.packedGroup 6 0xad426f814485b30ad416c86fd055a0b643b0826101b21dac0ab807f15fd0b6633f82ad05b21be626f87868cff0ab43c482d9857238d433e86870c26188c718821505b1187e26f884c8c0f0ab4167457791aa3a84408455389be1d021bec01d01d5033e2a185410206033a185c4df13350b1e151837c854f06040c680288547181c41482c51029045e3da80d70e71036622c80bb056a0ac4209840f058e187c153867f0df2154c2bb867d0e121c1437e87010eea184c24187791dee036411d82bd15762c4408b830b05451be64208715106e1de4410467f9022202c2a98577057a1a1c71e86231e06143c40742a78c3e0b1c20982b1081e02ec15a867f0e721cc43a281150aa60af42bb8e3d0cfa184c11082a68cff19fc38a80d7103e04d408a87b48cff19fc3e088a90ecd19fe50187d70ee62ccc11d81150c963c5c790461f881e104c15886f90e8e1f0c06b8a0310010b6e16d861d0c3e181433f8a8c8df30ad415886f90562104c15a840f01761c1438486ff117e208237fc7790dfe1c523bcce9f16651bfe7bb8a0285470a8c0b3881c858f103c05d82b505620ab416386ff081e1ccc3bc8fab0ef51de620989cc858f0ab415882b50e661bfc3bf877b0ec204541ea80d707de192c78b82c721191dd638b86f9026a1bf238ac7c10e2a035c3a242a585720a92303c2bd0572206a173c7050dd61dec3db826982ae3722132c96b1319093e18884a8826b292c63540bb8ef204d415a82b1055a0994303877501760ae415e881b0da2035c5018913123212a418483111eb6219a05dc2ad05620ad409a82cd0b2e21cc210840101761164209829f01de347c6ec82e719e902ee46182ad056a42b446187750c0e0ab415882b5026a09941f085970176055c3c582ad05620ad409a82650eea08ec30386fb0c2e1a6c30a860f1cde08947c340bb84761084200875501762afc08890930c2a39cc307824f05ce09a2461c2ad05620ad409a82650eea181c1f0859705b61874309878b98da42323bac2b10e5e0ab415882b5026a09943c587750e8d1e2e158878b0e8922be05987e88c0f0ab415886070e651dd62af85970aee19f455f86132111181e15682b1056a04d413283e10b2e181c3ba478b8ace32223bac597056a0ab4439878b0ace2e023a4c4d51eb1181e30388151f562412303c5590aee39a433e89a10c2631b479a42658b2e21cc3b082650e621dd440f87490ed6181c37e4265859a104c14f8265115e23c448088bf903e280a132c73101de08e440f8cbd19ea099416088c3131d207e37e80d70ecd08fe4b1881f01ae22fa05dc2b9047e02ec7a34c85926e13844a04135882204d23f4c7e90fd61d3e27087f8826b0ad42cb874f026931de27387f8826b0ac4156829f02691a2e05b868a826b0ab416682b5081e04d403f8d4b18df31e43f4c4e709be1fa23d7c1b91e9e08323bcc597056a1d3e2b78c6e843f088c10f8d7c826b165c15a887307c210342cb8abf02220ab415a840f18ee0ff41928411190a15bc16687790e9e1ec438187af0eca1e947c88cdd026204d263bc3e1056a0ac42cb83ff191214d463b4c898b2e0ad46374bf3856a0ac42ca858b17e60582643c6d503d60e9a642c4e909c61fe263cc7e10f12055c3894c7797e6243c075468f82f21a3a63ac12b1b9131ce18484a88b770af42dd4c7182a22582637cb8110e725a455f486790ce21ca636c111085931ae15e908c98d314e4298853f0a8a41f2263c4c71089230e5a488c28d2f12ec34b459d8aba1672366c34b0d991b0e2a686c293a70ab44e94c6781622d2a47dc56b11f53196058823698c7110c7f5452b9dba14aa630c02d00c12ae61d48ab898bf04ac84d4a398ae228e2488c4d51221200e055880282d310f40b44c5d849240d200dc58b003528e62a98a3898b7091c7e349d993b2278422789de85cf0b9c81d475f8ebe07721a1ced503420d0a629c2b503d90cc602682fd072a0cc2573c15115cd0b8e16f82e30b310cfe1a3833e988714dc79c4c1f992637b260cc0e501be1a6260acf990f0d2c466e48b111d1930260ab8ee297b313541964a91864a4154246854108f224245488f9e97af183c133445f889e3b0c565845e97ab0abc5564bd3889a0a225e4c55d057a3c0c5e485a0977f03445674b518a96390a4bcc18512f12a2e15682311f49295e52b811510a12a265448a7f09fe2a12544c4f709f229ea541ca83151613d45444b4d88720dc419083a496970eac1e6427982a609e40f44b4589c23f224d0c9a101ae20a259fc47d03dd1a5e2368a1d0d2e3aca512c3fd14492c960288cbe962711d47de4afd833e08a40eb40f180a20ff473580f0957b135464145b38afa166205dc5b30d261a6c30286130c460bbc6e480bb1e412aee59e8e8c955b08d41794a978dda11fc738801101d529ae2d282ab1fd9295634986130cb23a9a527c2b315e128960288f8b066527e603981f516a5224e011802711262a4c19949eb89a619c24f2c70f0f771eec06b873e932b0ae41628994938f05240248146937b26f484e49bb81863e224d4ca8f032e124a4c4c2b1032e4072090c0bf02412616024808c928f153c8148b650a8d241e47989069227244c4a34017802e29ac4c284cb098a29a24c2ca6b14ea12045358ff692f7009c0f64979951e12424b2c24d1d063e1a4a9c3270d65) (ReplayFast.packedGroup 6 0xb3a212ce3307fd0fc6580895487df137c53843198c5e177c18c43e98b0a151c1eac3e907a90f9e220890c87ab0f9c01443bf8a260efa185ca0910fa124a16ec4d50ce10b6e1ce8a4684eb09d42a342d998be414478542c785622d62154ca5d14c10a961d683768547025c05183cc84d30b1c1518822849f113422589dc847f2cf42b941458a9a21aa09bce351c763e1a02bc0570086273a09acdff1642363a099c71301ae1d0a093d02320b5045e0a9810681b302c41e640cf95122a0a05dc649161500e601c82b5022e02ec427811700720ad430f80bb81b2045c01c87e3024e04d40ab8117017600e406787d7022a04ca093c039022e1dca01cc135019e02ec15a82b1082200e409b812701de16440ab823f049e035c13487630e9a04540a2426987aa055c1f78651090617c433286c508c60edc3b8424f8ea219c43df84d509ce1ee211fc157047208fc1528766847f0f5406b8b30824f04dc15a8591024e104409a823f0e0a1bf438787010ac6093c325860d03424202127c3d51dee3edc1848f5b0e1908fe37d86710e261354273870c826f02ec15a8709082202ec3da80bb0f260ac415a841101de033c06b8039026a055c05d8cdb0b02338c11f84db04d225d201cc0bb01b20ad42088135019e07c401c883f142225c44ef824f04d2291201cc4110ed600e441a8f5f0ef100e63db811508020f5406b906f0c06182432b8f170bde18a4524842518d604dc1f88385007201ec22b865b0b9104d605d82ad056a033c08b8135135a20944a7841113320aa44d5824f13210aa609a80bb055a0ad408b89ad082226644a78825019e09a66398f5a826b045c156813513920ab408b82e7026b04d4156841106160ab409a8411133904d615682b5019e1d847b78778819f0ac415687330562033c06c80bb026a09a43a142a5822a0aa2134c59104d216442c087310e761ce433882da84d3159c2c184d509ce1cf2067c0d901760ac415a8117055a165c2c582d911d2204446388d902ae033c3328461076e233a067c8c11022235408a88c711b2055c2f586130cb215dc1528e8b01a22344067826885b30ac406c81170176235446c844d11d909a627388de824f0ac408b812704d2154c474426981b2045c15a80bb024e16ec15882ad04d225644d6811505ba209c4cf82d91362273216ec2ad022e049c134856b1392139c27489b9132e0b7455342e789be2712134c5bb0176045c09387d70ee6045406c87e302ae04ce5f68800824f148417385bb04d20ab409385ed01ae04ca2f6c779026710443bd412784d216ec290811505ce0364093895b0bda04ca093c5bb05ce036406b84110f6e104417385bb01ae09a4290811501760ad430581570f22136c15481270ea1182e20887be8a430b9c2dd80d9056a0ac415687610a42035c20887668a431dac0ab877109a610440778ce30ec6136e1db851718110b9e158873105620ab439982b101b216ec134859105cd049e0938d310b0234e2173c9eb0e760b6e08a81570e5e0aa615c8611054909a62dd80bb056202cc2088739047f1da43da87d1049e1e4a08bc2a904d208fc16d81170d76133426284cb05ce0ab44df42e7855a02cc4db42a984d208fc16d823b022e036405d82b505de180c32b8f1705ce148430585751d36147c45281150552109c26d8a628c1709a426682b50176045c11f82db05ce148417786031e2e195c06c8e690a3e229408a82a9084e136c530452185de182c34386090bde3a340998579099a295a173c23f022e0b6c177860b0d0e09a415a85791d46133438782b505cd09a611f82db022e02ec15a85210d0a1c0417786050c3a18242f782690d8a2782342c2ad0eed148606c82ad132608fc16d823b022e02ec29086a5022a1a12352c0d9056a20ba342c8a51691148611f811705b60bbc3018f1718d603644f142db81b205c415682db0ec10b7623a8bf285b70ad437e823f022e055c16d82dd1e9a18742908bc485b7055c10c82da8cff1b4c4ae4621961e083216ccb331cfa3a2a11fc13501b202ec15882ad022e1cc439c873b0e66045409985ef0c4209a43a34145824e330a09ac2b1056a203c1588552824f049406686fe822f049c09a80bb056a0ac40a281171019051615880d9026a1cec0a282ad0e6608fc3a341278b16165c15682b1056a02ec06c857101a20b640a2813511b6033e35883d907fe410c553832b0cfe049c067467f917222cc45b88b5053e20244588157076204546988d530796048a09ac2d901a202ec15a82ad0b2e162c09a867f0d0a0f641ff904306561a94358874b019f0f648118b05151e033c37fcaa502451a1615681350ef60ab415a81351edd19fe09a82ad0f060ab409a84e70f1116ee15a80b311ed131e23a849285cf02cc263423f889a16ea09ac2b5026a051411d80d101760ac43848701047e1c3417387050cfe02cc4f2467f87aa1314728871085cf2a9c15dc70309c61c4211fc2b509ce1c4a09ac7e901a2051409a80d7047e0aec0ab82ad01b20ad415882e7016603443dd8aa70c5b1ea427187f085cf2c440688ea30d0a1a1c3168623203e1ec455382e685771e5c3c88aa70f1e138c3cc423f89ce1e6c0ab84cb0576294209ac14501b202ec15a87cf0e16045409a87e4828b165c068814507b20ffc3b884e709d21db41928764828b0ac415a823f0562)) (q (ReplayFast.packedGroup 6 0xc8c19583fd0ecd09761588b750e6603a412e489f8a8a227a3b1c2ad1ffd1c0e00f8762860b150418241898e061b040c448e58b4a274a00dc589003520de23b883687bb0f7463140418b161624020804302991d9e5af87668ed308a44fc476380221d8a182c30501fd1d9636387688e672d7c3b244a18ac21282317c7330c5d066e64284e70335231e26888c69103220445f48af974e138453e470d8e1a3e843c14881915e226c268888091c7379c6f883451bf1237e02888128e071b04381408381063ae246dc08700a222b23d7c04900861ebc0ea41a384620a5c0d148d98ad6150c25b47a183160ac41638ac50486195c4098087042307bc108465783de195a0d1c18b03463d3c3d048d1915e23423d0cac5031607540f58c6916b50c3e188830f0f4123560f5821291a31adc44d48cf8566406a3a8c585163a0f843a848cb848215b414781a9050e153c0818ad90df523260c8805104bd22c640e86fb04bd227e121881d12a61cc20e0cf1f1f99066e26f89348313039c0e0890903360622432c04b10bb081456a46f1a1421bc2426c4f714d920ce20386c4906308e447f482d88460b62364c865105917962f2887f0d9234ba262c55509891fc62a0884d0e791946638815101ea09622dcc62f0322060c2dc462f8566248c12f80e30e6116e6159862f0e620962265c4cb10ba138443044cb89ca13bc49a44c18ae20b2c25c86510982005c46788cb0ab220cc8268f591c9e150c23b830911c6034440e85b9119113162ab8559124d130632884b9098213147c984cb031e22c424a44cb8d0a131632884c5099a132c53484c1097220c40c78495064a18b2260c6511066233c3f888c90ca23e4c0c784b9092a0c2446884c11196398c0688acf113d234632888cb119b08e446648cf8ca2133426287f2919b035c59748338d0a20c6262865110e5130641884c11065232e26e89150982245a464c9d50982275a0c4c1890d89231e23a9056910311d482b888a90d70c8c121881c8f6b15343da46a783d60762050c6a7014231141a88c4c90ab40bc618834f1bd9194632880b310aa1a1634284df09d6220242ac86b099a05e432884dd10aa22544a084e510c521ae43586508c1b180c3068e6e9187133426587ea907b152c244883c91830ad452948bf8ae2106a45cc099046d227680580ec8097012c027814c90e7227443948b783be09b40ec48b1864a227e31684c50982227a3f8c8b70982232a26ec7f109b9227e45889f489bb137444f48b791ca131446648b589e21e8a3f8c4dd0fe122ce26f8a34879f11041e748b189c627421e7c5a7079d22a61ea842a89bb137432848a5835218ca450c19311911fc626084df0fe1227e3f984c50f35227626f84eb113d224e3fc84e50e59220e0ca8185005112465799049092121d623b8479103921ce53c84e5114121ae23a8b34909f259c5a5484d81be2422420c73d091920fe38781570fb920f61fa85468e331c642728a7c906f0c8424646cd892a0c8436648359ce2402a417c177084920a67389018904f2c3c105416187b2103208cca9702c1023e4e3808f023109be1378286904b010c1ff48238a9a1b143a2482195661a4a40fc039042109be120826f021202f412c481d81d2207228bcb450a2d194632884cb1f25194632887ea903b0384014481b89d61c9a40ac0df0051145e7f288748a2b145428b8ee290231f4c44d4651899a1942407c4df12fd203605e8286901708c444d480998ba40e2400c4eb11390f8e1f187508fc702fc0764115858a41ac226811514a91f5e4ec844d08a2276a3e8c2b50f9f022422381488f8708c48558ef484e710fc13946d386660bf472c467f8cfe1b4c48147c1806217f2369c67f132a252233fc67f05721b4c48c47bba17e10923dac3d90ea11ec64a980288f5308cc052474d8a8a150c63189530e991e4e1b680d88f171bf4143477f84520cda32bc2b50cad075e0ed877503ad1de60ed81d7008e1dd60568e568ee735d40a346bf82a2051a358c6bf0e011096358842487d31ac41f443d58d620f521f8c6b107e10a9e35882a6824f1ac4093476d8d6230623b5c6b115cd1da63588a908ecf1ac44c447658d6226a23b1c6b111251d8635889ba8d331ac434c47518d62247a3a6c6b1128d1d2e3588ef0800b1ac400243018d620c023a3c6b112dd1d1635890108e7b1ac4547473b8d6220f239cc6b1207905a635881688e6b1ac46d347338d623922398c6b120511c0e35890208dff1ac479446fd8d62408a37dc6b11fd11b363588a92814b1ac405240298d6200a2362c6b11c651afe06b873486270c4c3c746a589c2139c4fa4685910613944fa4665928a10ba32bc0890421194627389e909be279a325c2ad05e519260ab87948c6b1ac44bc462f8d62038c8154629817a042230fc3491b35128623784a08c2311047f9431585ee0c52305c43f1fe517be2d382af05e509762f7825c8383039c0e08545121118265fc8c3308b630c22f8c437155d17be2a283fe8bdb385c6cb849d1c1d0cde15a8336862f139c18b45eb81ce0acc48485c98a8a09620a5c051029517161ed85c4880b18d420245778aee315c8438e268b7706cc5f3457793e61b346284521888e0e9a097c6bf025e04c40958c7c8a2732bc0988d5689b707cc64a44638072084a230cd55195a04b46a144578136) (ReplayFast.packedGroup 6 0x1cac36c80e101d2038c1ec86b70e7623a47c9830706da1ed413c80d90372028213cc56b00d209e40b047b58ad62d741ec81c11201045e14b80e30556045c2f482410ade1ed42088c8311023fba3dac1170556228446884d7022e016415588a10fa60f143da88528893071449e411788920a5c08b80e308220f14488818b065a228c4294449852e045c07184110556097c409801316aa151422446f183d21032224c567055624541bb8ac30de2112208bc117083d1ed642a80a0822f0a5c08b87b5102a064c1e2885a902b2d540ed824303551ed65ae881509ad1cee47486c3048a090c4584117878a045c39d86b7065a250239dc3c5052e13440f3c32d10c5045e5ae8117052e038c15588e90d86091412188b10026079c0d681c50e75079e1558297078a097c1fe84c710c5045e20f829701c61ed4155825900d2091408b81e68f6b0a5c3da824304a607540d587b5052e094c0ef83c509a23e4c1fe88a28f6b03840748b5d052e038c15582571d5a1ed40c184d7076524567888a6a920315ac34c84b690cb1624299853d1d7a10344af814886f73e34012837a90ab0ff483c47a590aa1e941a483531c1121567018c39069a3802405cf7307c600a2360c353069a371a14cc0250665079e29c816081c7079c40580e305560a643608419120217bc0e28b610a66293a360c6c10e5617aa071c1e710160a6442a80e30bde1104155825f10ca27fa071c1e701c6202c42a8299097a17bc22085a50556153c480885d029205446db49018532248c29f8a4e90ab079c40585a505320aac20c844501ce096429f8a9c9017079c1558297083a110425e841b01ce2b5c46281468f5b0a8c1e2802506e20b8475481488f1f1114223832c83cf0a5c0f343b58f361e3c1da87948f4b30ec1a28c3c83cf202c15581e7120208d442a893d08390ece0d581dc87630ec43f083b30f49079e40581e7087a1eb448a8b54928f251c60747ad90161eb40f3843d05560ff412c89158a7e3fca3d6c1e7101610f420a895903262574155880b0306079c21e85c901d22d743d6895907ee24542d382ab12b5257600b82a11fe51fb63fe84c90fd9256e0d682f292b3079c15585a71d6d25565d582f290c7228c7c9428d8326226a0f3c41d0ae2202c16a81e70519216e3288f928aef15dc42d47ad8e62218a1d8c3b1076e1eb22e4c5c907fd253e22183a4893b253c24d849d1be5253e6c384991b2125264e187b2928f361c1a68d8a928302847c9493d85560a6449ac5a505e5249e028889c923f087411282231b61202e405841a8faf244444d461f8c3e1f5a48cc3a715992246409825e87e70fcc448491785460b4a48ac47b09622bec18347d7922a305a127c7d713b2093c4f1491598220d14609461f8c3e0d4c1a68d988c3f187c6cf4913805e00b400048bf98460d14612457793e222fa050c0a10aed243629582ea920b06bc2594903869a38b2480c0451cae03a412f48558b4e2ab2328c8550ca1228e60f88a31a6630c2395c3fd063e1caa40ac2ab1542064c40a8bbc8d0b0c941e241e7882a079c0d1868491ef100c6f941e789be079a328cc351bf20d346f841e792223d440f38a6a84df0fec56141e78346270c14c826f1d820aac3288f2b03ce1c4c3ff87e10ee204543ea48ed8a860c1a474c54308f611f4431c81d04b1079e47f893d03ce218a46fc4c30fcd22fe4f789fa9147323c1a28c2a9103095c12c804f1ca92056245886b16a90a3640a880b051921e60288b25004a03b2146c1a3114d09be6418569048217a42d2829905560a3416481b304dd21ce42a88e28e671ccc5e041979782065c430c8df04bd216e4f689f69017244414c85a50556202c1794815902a271242bc56505362a1a40acf97122226d23f8cf7b18091e8e39e86fd16091e1e54084eb11451d6e36383250fe11cde6358c7505dd1cbe1628b0a847b32ec192823d03321092395c89f04b11c760c384928c5f17ac36083230c5d17065d38cda8ab33dbc3bd450399762a6c12ec0e501be1cf20f0cce10e72405a09bc13703c21d6a126c0b3031e12820f0c8ed026f04dc2658503026e13042ac85730d0e188c33e861304ba00e4126818b03c1093612e80390a0604dc26085590ae61a1c311867d0c2618143a0824d02f207860f0876e8a071e1c09bc5c109be04dc3ff413382661efa09bc503026d06260c4841e8d7b137c27288788b83137c3c445258daa128e1a48c3484bb097445f446f88de140425144f190c213ac4a044e3831e1114249907f1f5a11dc072881489971cac27587f8898b13ac537418983260622250c20b04261704855425d91021314260857304ba1af4250867d0eb6181433d872f0eb211bc265885b08860c9429285b511fe13ac42b44a18ae2107412e86bd09e21284272871c894310f4474825d0d7a220426284f1098215cc27186830c0221cc23784a111ee0c943d144a18e86128439b44f18e821cac7e588951cc605e40688cbb09e21eaa47bc67d0c0a19ec2928fae8f471e8c25087ac90eb2a6c36388748d7b097447481930d7a222c54d887590ea32ea474c89b04bb15c420e825d0fd2063c44084c50ece23a4476c4df0eb923a621e84c10ae619f430284df0e8608e43f98e5109c6149419287ac8ecf1d043ad8e6301a232ec3d584e90ff109763f48571083a063c21e825d0e67))))) (q (q (q (ReplayFast.packedGroup 6 0x720c1c597074e0e9415180af0e9503a600a82b1113503767d183a4813f0f542164015813e244400a8ac5113500560c48015013e14fc578409f813e141402b8137059a03a204fc09f04be064c0c4818b0305027e04f81890316037400a418b8b46215a0c1c057026e3d4a06ec0e70835027e0c480150882153c0c5892304b2060c0c880dd0ea2065c0e085b9013e41920e0c0210449065e00a818b04b20374491819103061adc0c484130882015c0e58197004201ac39a4197859a09e409b8921057d062e00a856b031615ac2a28197048a07020cbc0570312104c2688015032e16e409b86e6832f065c02b81890826134400a840f0486150c2a2856b0bd216ec12f83e90cae00721f4cf93065a228c86386f0832f15142b5840d048a3c7c083418b8a8a16e458b840c831300540c485b920ce111c0cb4189804e0054250818b031220dc44d4189802a1284013818b07d21f5c0c4427384e6286450b418b8316195a1f4c3e9082e23ec20e847b08ad105e02b801507d2128409b84d312421adc7c985a9059a105c17e80190c31105e269847b0bd614e47ec84168a73134c2238013004a00843d684170f4a06fc480449b893612646c945238a8a23b20c4c18909ad12862508057026e282a22bc4d31ef10d8e6598e130716381a0cbc363032d0fa600a85230a0a215c22b801507d22bec291850509a6159429c88c9080e2444012884f03c2226a29cc505088e418c1cf85b9075611ec772452380ae0b3457d8019002a0fa42d4861887d30fa4250c911140d0ae64be89b3057224ca22bc69f0b710fa600a83e90316233c20f43e98a0a1adc276430783621942146c28d0d9d0b1e009802700e20fa456642c58abe167c5eb8694851b241c16288f3129909ce5108a1b143d095e5f8820a83cb1b444a582bd058223c20d1c1ab03b5065e36b86b880c7198c396401d826e229a00ac01d00c6019c00a8891031600740318067002a0a3444840e191861fb200ac01d00c607ac0569071003a018c00a80af03d6065c12b8259032603820cbc01d00c6026402b8ff90a72024c0338731002a10f40cb874d208613b20cbc01d00c602bc02b8ff903d6005420a83fd04a60384263813712ce03a2070c3fd09da10f45bb8468803b03841b1805701c20b3404981e5001a007407683fd003e065c0c984c7060d065e070809d001a007402b82cd0126079407683fd00e201ac7c988a3129e0f22070c0e103460b1c0c58861158a14fc0cb801508ae09cc5034457902601242c78467074e281a0d1c7d701c2015c166889b032621842638505026e03a649080cf1bb9038607087330fd1038600a843d01c2097c2e481930e56281a070c3fd01d2038444d81930e7a124a00ac0570346115c0f280150d421ab435a86a30d3a045435541e580d601b403f85230d39068e30881a30f42065c50341a38c220b1c5628243103a062c2d7873307fa0fec7c988a3158a062c2a285af0a86068c0f284a08c2318443eb841e8c230a3412f82571136150c43584928c1719243bb45e991b206fc47d41e583be095c29f80570a9e134c0f241a3878a068c06c45af80c607ac295c0ad0425112604b823687c7139c386436d907e1e12183c2370f650b265b3840c85570714034429789ea213212ac667081908963b0856b0383070447d41a386da0c1a071ca7509c22a1202cc4eb09de1faa02bc05900ad018e0228e570086097a02cc53f0b0e018c15582971cce09640e1825480af0a5c03180e30556153c02b85e900b224e4120856f038606c449e82871cae072c36a810311421f4c0c1809301320c040f688cb0a16005c0d182251b6608546e64225844a0d142bb8da5042e3742112cd9d044a388a0d1ce2d044a368a02bc05716ba16e400980631cae025c11a82d300d1015e0d180630a9e2d747568193154214e42a1824300ae010c44e83230925068e0d1889a81930d1471140638556153c14b8063019217a449c83e3168611042d385ef097a0b246db885d0dfe3d221f1c0c900c60a5c56b85e9083e112464140c980c60a5c07182ab019217bc1f1853f04ae06b47a488651cf10f8e031861101932d741f18063052e16e40c58231004e233c06443e3913624440318297113618bc20f42798a9e135c1f185b88193252420f406385560a5c13c853f04ae064c15582970192169c13c853f04ae2554486806304f20aac14b853f04ae038c06484130a7614cc0e28afb054212b400b4279852e03242d782790192169c14b80e30556153c560856f048217a41558881035a0a1a13cc0c90b4e0a5c15582f30a5603240c982790db2182c19646d981920a5c29586d9038a064c3058f9310e6431c16946d98556032414b85a705d914ae06482970b5e08c429545af8556169c179452b852e032413c82ab04be2d542a185390a9e249c249889a84f3103c07140c9852e0d9406441178b12161400c88851231018e00c85af0a5606b403140c984f2244414b8279022e226c1558f9503163bd404180c884f309e43e986d8874301ac03883a08db309e415588a111350ece714890318b109e620f8117052e038c1558b5d0e561b6407082790e76064c0c186fb09ae0ecc11a89410546041c3a581610a6a3f6239dc2ab052e2d7439580e307b22d5443a85430486227c7c984d7060e0ecc3c980a084f3045c14b8b5d0556) (q (ReplayFast.packedGroup 6 0x10742b481a503f6160c2c8821d02d206dc0d888d4843b10642c7841d0ad2152410e80e501be289401481e10546096a10ec08900b505a60d4841d03f610642b485830b22163c2a486b7044a07041fb827b043a05a4153421d8352020c10e80dc84f710742b485830b1e15241d3821d80920872112c1a9083a07ec20c86b70ad215240d28f93044a063415386c502d108960d48651034a107420c85690a92077c06c827b0d8a0fd4112427b883205a4356425182d21ec20fdc1a9083a15a42a481a5037e06e40d9833703f603bc221827b0546094431481f10426181c5db851b085a1f146198cad08c22baa13dc1a5035206e40d9833703f607040778443083a15a42a483a704a30124362821d82d203aa0fdc419036606fc0d2844303f6195c3b041fb835206e40d983370d6e10742b48549034a0c9c1fa8169005106b61e2810f0f8a37da0b4c2491ce901d63988abd08360a4413d87310dea13740d684d104a205a40fd81eb008a070c65780af204e355c3a6807511c615da0fdc291035a1bd426e873104f6134412881691b1e07740fd821d1b5d094621e877707e60e7c36a832503d6394a0b4ca3909ba0a440bc8195091605a406882ab0ae60adc33e860504a21d047ce85530ffd0e7e2a5829103aa0fcc54d82e301f509ee3a88730835b1cc40d681bf03622af43c9841a835b1cc455e841b05221cc437a84dd0e563c9c13d839f0f2606b437f479387e61cce19284948dff36bc10a8dbe873f0a4455e81a9083a06e40d9909f07e618a454d83250dfe414c45182b70aee38f43cf427b8e622af420d81a50e620a443a8839f087a1bd426e8777032a06b40d984250dfa20f413d87328eef32ec1f9476180aa109237ac73105221d4439586f48ea32af420e474d9b82085c6c845418a6e150239dc58f16291cce6ed82191b7d1cc614887330b4e1cc2399c73308391cde26e8e3e8e6b04cc37584f913c9093e2828577049e37f2399c2910b4a1cc6563889a8a3f395c77e882487db147c1f6471d899e160a12dc2b50112401c12d8149208e0c0a35cc2110b5f11e438e456f99c2020c06e420d854e0832142c56f0d710a0e1418285037202f42d780ea8e57063c5458f4f0f851bee2b485a30b051bd62d382dd114d13462688a048de307dc6d446e9889e11745658a1c84bb121c12e46bd8d7a21da373c8df0f2d1b662b484cf11491b5e2b484110c921aac0ce90a51f710ca619083290df91b4627c8a7287471ce41d143418ada0d02332c4390cc9037606e83c48d1b102434646cf89a6306a34bc1a9002a1a5c57990b503b51b062d28ac68d73092483046b78dda0f720a5c44501ca052c48446b5a01a3f3a356c3dd12a63972355c5690a9215062a0854510111a8e6ba8f2a8d4340c445e8c4305cd1a5e12480bd0d391676410859c8a4f113c34b43d387a61584293469fa04e08da330c58f0cc11a760d48f7c8ce7013c0ce434186823df2333cf750e81198e47e82368caf021c21243018a9a30341804021801a008419990628c93008c12381a520711286250820a8c6b175c0324085888e02147b145e981120ad42238acf0bd20522317cc3507d232ba169c2d305d918668138b4a8c23135c05045eb81ca297a2f4c0bf209117262998f6a8097012c0ce449f9c1a127c6ca45bb89c231da2dcc04f0ce603aa11dc23b1061158e33e86870c0a184c311873684af095c108430f8f4e1ee4186879683130c3c0c4446f9cae3bf402185f0875b158c237401f8022007a182c3ad060916d616780a3059a06a42858ad3036e3b841b245af809e1eba0b7c01502dd007e00f86348aab0ffc02a882e8aa3161459483db0e8914e639c88a88a4b1d0435d898c84af012412b44f187ae16d2265c53b092509762a0825d1211023e22082af011d0c2e805830a89433d3c0ea447b84623bea20bc0d7171e23742b9435986120d621f9c3ef17661fe21f7c4df09d21eaa1f4cbeb1e390a36146867f06761b221eac5970425095e0f7825681eb25a479b80f4876b2d8c27843b19126137c265439f887a410a1a0c0bd2071030e0268210802b030c488881100290a3e61386c1117d09e637f8e5884b70f541b89004818700543e980c28203040437a905e832737c46f3852511c5030e06188a68127024c72b40c380ae030c3e98136821f0ec41da40c39136064c02b8279051e2284120825b1246165c44580c30926150429a8477021e0b9c14289690859030e44d819304f20a3c12d888b10ea0144120892301da02f402b80c3090e414c81882371f85030e44d819304f20a3c12d888b10ea0144120892301da030c18480d11142162c26e854f0a8e15442b9867d09060fca087c8ad0092043c045839f01323e0a189c03106810b9e79d842c857302bc0ea42b18aae1554517429b8536139c2778870853721b4275898084f3015c09b425f90361faa071c2b90dd2242a00ac0150536015c09b87fd00ae0b3400a829b026e24840718505019e09e412f879d0986385c0e7822d1b8909e609b82e684bf04dc3fa40e38d6e015c09b80150536038c02b8015053604dc27383ee84b3200453b42459fa21fea112c08700a907061fe8878832f15ac20d415582aa1bfa0c8cfbf0345062e41c833b108506263c883130f2d03a683981a2803b223c27784e7112d005600a891101d1005602b80150562) (ReplayFast.packedGroup 6 0x18c45b88f07054a362417d8383213a2bdc1b384031a7610842558d1c854b01ec6c582a50bc23b646b542a586fe0e2c15282fd1b090b1e214807b1b16026459c83b9127e0dfc1c18d8f058e3622101c07b1b1610a41018645071a0ee2140c07b1b1610a46c8821b1b0202b460782811b120e0c18983b88503364410d8d81015a303c6a4842900f6362c14089310627080c3224281843636040568c0f00f6362c214809909f613f41408d850406191432f83b908aa0dfc2108374840710a478c8c6082d7361c0548d8106ee0e746c480a7181e01ec6c58429040605ac6c24203806619ba0b5c0a91b0212940268d890152029c607807b1b160efc18982030cda05aa189cc0f062635aa1dfc07b1b1602642de8ed70bce23d21bbc0a91b0201ec6c5842906ee16f42e38ed70bf611ec1dc83bf05ea0dfc1528d90894b08546be42c797520a9479784a5058d11ee214807b1b1602a46c083bf1b22029c60785db092e409a1bbc0a91b02026410a8d7d08f60ddc01381ee88f7029c607807b1b160e5431f8d84885301ec4a380ad1b02259c1cec21b1b2102ae03d8d8b01320dfc1c188ab1b1101ee05580af1932303c78e80af1a9202ac64c80b11b0216fc783839d07a6339c607802d1b0e2dac1a783fd00a2086410a8d8f1b0635f403d8d6b0bc2129c1bf8129025a39ac5868d3a80f71404245837f02d607c403d439d815632646a483d3073a339a1e9c5bf1e0e246a1cecd87073a364404b85bd1dae0f4c2008d8d001218a468e43d3867a1c6c84e82f51b0a36241c782a4873b02c410d8d8082af1edc0ab8704866f2b8c57085988643152c72242838a0a37fa13cc9c311ca141423d4265977e1aea11dc1790efd08be117867883c720dc44186cc832f15940cb411b812a006c2a580150166063c0f18f59092a1ccc23585350612099413c803901de046c2c182dd0a0a0b34141879b026608ec6828d0b069e0d2c5f282d71a0d08ee364882b03ca158419d85d507a6344c11d859b11d50a0e166801501de0a0c18183210d92130c33f43219a1a34142888577069e33c40e68be486072794261828b8d621e42141c0ef06420b3468b82831a1613e427a827304d21d04254898c85070b343648d0a82371ccc08d42798a9602540c781e3092a41342cc839d0421099615682310605078e26a80b304ca16b404a854b04f2390c01c828303c60cec3ce41e384ca135405981e3019e0a2a0f1c1e3090e063c263428b9be606f40e78da1042e373a141ca41147909e626a82790072107213cc4d5012a051420f4265812a099401c814516a2135420f426583c611dc29a854309aa063c00d80b3012a152c13c8cbb088610745d184b9002a15e433d8e39026e034451c8265050610a42924283888600542cf82b7050606f407a828b1e56236c732426584ca0cdc214c4df0ffd0cde27f84f70cce15d44c342658e821aec132432189be29f2181c599073a084a13cc4d50835078e0c78a9b09aa02542a5841f1c86046e01c841a812b14ec2c2858b0166063c7ac85050926046c00c8095042607440e78364823714fc299847b1df60b3c16685b5039e078a00dc54b0112046c723853b00363d7208dcffd066e161c56782b50f9e02fc03680890a96046c0c38321169a401c1818f8115c9046e56782b50f9e02fc30982b50f9e01b456780bf0d9a140c19b85870112152c08d907d07c210a413c8ede866f0ad43e7806d0a6e063c19b861d023619041b787a88c83111c215461d9ffa0ad43e78acf017e184e754809701463e0480b8467079a405a303c2bd0112181c30e86050c260bbc7c2908c8c0f3c0c11487cf066e044434745ad94f6137c53f4523871e0f1420a832c8a3737f447b8d28898f131c282450189160cb2230c2f9070a2bdc52c8078887b0ff4824439f87ea0cca174c01105d1032671480c91c590da628083688723108c32e4381825a32ba1b9c4d7002e3402180c17915f90afe2b2871c84cf157c133900f1d110aae23a84cf0aca24120cccabd1135024e0068092830f06640c3802882d305a40a640c380a6030a14cc1530c510a1e6178c3308462fda127c24f068e0d545fe416b82d600540ce428187161904334427b87022c8a004ceeb1dae100c004897284b70e442cc42518efa1f1a127cd5b069e2fea119c2cd057e0a342d64225801e0a6210ecd0319dd07ee3cf87f706761f320d6c1eb02d3400485a410182d2107420c81ad0d9e134c0808c0d068104064f5858f09a615a432486ab00ea0ffc3bc83010492040416741ad82d210743558075035a087420c8445083a07ec28f421d835a10742b4816900ea087485b80430dda1e2a10ec1eb083a15a4112821d0b1e165c2c181d10396084a112c21d0832110c276421d883a106435583ff008e395c0fdc09720621ad20d6c07502d210742b48649083206b422281fb144a094407280df005240e4291821d0d460dcc3508280843b1114497857d03ba076c119820501ba21cc12741fb888a07ec15a877305021afc16741fb888a1b5c11241ad80ea05a420e86ab0ad2106410e81fb144a1bb412881ad054e172c40641ad88320fec20e81db03aa15f40d68145040e22b2128c5690c9219cc112c1d508920b3c35a421d8ad21a8c21b8281050e31c421641fb82d2107435585690c92152420c81ad0d6e09420b4c89b140e))) (q (ReplayFast.packedGroup 6 0x362401b8219042a086c6c18d7d1b2201cc1d584590799024672f85c301d902360488d1d00a2339c6c6831320763bbc2fb808d02b611640038d89024232641cc83c481230b5c0488d3b0182108425540c19b0e0b5c607805119ce02340038d891e1616f42e186250bc6326c079837f07890246607805119ce001c6c4882d1b1902360288ce7025204c44018c9880c3014467381310121001e0038c991a920144673813101220ea40608106801307ac60740079b0e01841c98d8b000e36141a28d4906fe01446738d8d0012116c0ad83b90256191469d863100f22b7a030cd49020e362c0038d851b1a116c004815b025226bc60783530c6a250a004cd870be601840038d850bee3c6431f8c0f0c6236346a4805115be01e4004807d80fa3472030c00702ba3612003c05119ce001c64c813f012204c46a44007809a00dc1ca808d0a3a0bf459d832f125e001c6c583a908ce0f1a003c037072a1474026808d05fa0cbc198848107d601446738141181e00bc0948d8703e201c41a680610b7e3b1c2ee80db016a001c0c3817f1ad502466c5805119ce00d40b58c0f012236245778af8812304b4048416b828202466c58d85012205761a28d868123362c6c2805119ce00d46c386810b9a18ac1c5809105ee0c5a048c38b068a0242096c12d1b1604fe1c78106825b04b40a08c0e825b04b46c68d4900a2339c098845b02d504b61d780371dfa251a090c05119ce40ec2ec8f07070e3b12060c05119ce00dc1c980c11932173c09885e301e60f32083c3a9006e0f22079c45902b503b60288f0b19cd03060288ce706fe0e4c7628c988157108472540798802100c6ba8d1c80e700dc6c6805119ce0eac6a4876b1a7604ac211815b2182317a032c63f0bae09ea028c037015641cc607845900a2362c4a380731b0a0ff4032837f0772041c322406580e6361403280ab08b200dc5238a0d19320bf46308d890b8e0e0c574405180f23614032880319320ff402880ab1b1a352423288550fc603b41c78d3b121e362409684230e1101e60558d491b1a00dc8398c0f1b0e11641a4803300c216f42e18ed70012178c38d8d1d02be100414c8d8305861e7a039c06501561164060863f0bae2c8a032c0ab08b200dc0948d4900ca36140398d8b02b617dc78c863f01e501ce0398c99027e0482032c073193204fc05580791a9204a4055845902b617dc78c8141181e251c0324073815604a422c815d181e3524039894702d71a24630407380e634ec09d8121815601e659c8b3b05e101ce6a4815d181e00b40908d8500e602ac220812908b2044466081490bea0acc783807906fe03c20aec1211b0a050601b8efc82430c24055812908b200dc8398c0f1a92056c2fb8f1916d63182083c655181d030601b837f0716261464c40ab9a9200dc8398121018202ac02b860b0e0102ae06080ab01dd030601b9073181e05740608d85025205ac6c58107110e3262083c107025200dc024813f02821e6c72b8b391676303c019908b05aa08b46c088490b66076a0b5c2031a7605ac12185bd0c4a0f1455c8d8d1b12361c1bf905c848703046c286d5181e00cc090806082d703046c286d5181e00cc094816a840703046c286d5181e00cc094813902d732640b580790b9a3c640908c6082d700dc1bf838507961d2c6c4415d8156107a090c0c116d5031e11c860d1cfd03060558419006e3bf406083c5021e362a060c401018e361c0558b3b181e04846c58399071e32646c480c1069e363c20f80510afa2f0c82441219b0e0d346a48d8d08b61e52063c1210156089420f803716722cec2b39073018d04860558418818f402c243848903b502ae0558d8b018e02ac6c583fd1b0a041c1f5803720e6303c019863f0b7e177c352831c820f00dc1a980f3a0e6303a063c3fd07123612055c0ab078903062e88c6081570dfc1f586d507fa303c6c28b6b006601842df85df062a361a054c01500ea0432048c3bb00f101f601b90b11b1a339c01b8efd1b0a00f469d812b16722cec02281eb1cae005464c8143002611846c4807d1b1e07446c082191b06054c08381090d1a0c141ce407d9ad6361459c8b3b090a01f4084810b0146150407f407d807a10046c382f7068e1c6c358831880f707fc0f64037806e32640538c0f015236046c68d4900f6362c22d842900ca170c2e385e30bf6057c1168930806f36346a4807b1b16116c21482030772190c3238f070bc602440ae8079006e00b46b58c0f03863604115807c812302ac6738d490122025c094812d024102ae03d8d8b1b1a352422d8429006a04c41638d8501563be403c40918842031c13b8d3b012232640968d48812305ac2a2842104ee10b421c85971e5634ec06381291a9204ac67380c1012203cc129824304ad09de063812902d6025c4b040c79a920a9464c807b1b1636340b58429012e116c13b8d83018e34741638d8506ea114c32f8eef20760a021bacd8d0627100c6c342c787163be434042779b1a01ec6c5845b02b6363403d8d8b08b617cc32d84550b36259c6c840c7818e09dc08342a580f6362c6c68d4908b6029c0ad85f71e32303c21480648503339c00a80c10879080e03d838d1b1504860908d3a82d701ec6c58d8d02d6116c6a4416b9b1a361c0b58c99050201ec6c584290406303c0568d81042a35f416386450c86) (q (ReplayFast.packedGroup 6 0x19cc00042ff8ae2135a17cc4df100d0b6e046889507690b1e4078980857b0af42f6409f966e027a161c15d1fe909764598a3681231e4c12e8090857b126c24f406b864601aa159c1a91aea2932152c4e513150a7e21f80951de50a662a5830a852714b42a58be684eb1074061841e84ab379c2518df0822f0264757811684570fcc50a875b012107e62048fda83ef07d40fc8d6e82eb2d4c3b481f71ae105ce1e98f0a82b3008c0ba81730816042203bd03b0bb23bbc78385f700ee08ac0ac424d8ad618ca123c1df048e09d2125c55f11cd092604489fe82db02fc21e414b802a023209cc61b1e05039e2a6841e801b00341be40e588863e5206fc0e5088a00e40a380c301ce037c16640e78492037e09c80e500720f640a580e701be092c126823102d9093637286988497103c22283fd01ca1d8c12683c500720f640a5820f01be104437282a504961cf44a0424b8dca0ff41258f93081e11141fe80e50ec609341e2803907b2052c1078411054a0282125c13901ce037c20883d9007203940a580c30a9a16bc246802904963f9c152416d818600e41ec854d0ad61b0c125816d104d093604480dd19c109261fe8039088a03941ec814b041e10440618203026e2484120cdd31852057c1a48dd4841f395c05381488273039406183d90b0a14cc12a80190fa20dea072c4110492039c09c80df01ca01b406183d90a9a083c126856b0d320a4c3ba83650d86092c0b682408527030c107824d052604dc166829912422e1214cc06d0492039406f86990ad6039c09c80c307b21534361824b02da1882149c8c500d10936107824901ca030c03680390a0a0a4c15282990eea093400b8dff043636fa14cc29305320acc0af4299881e083c124813901be1114061803905460f1414f8eab028a231414c42b380da0a4c152820f10e50a9627184d6853f02c406e429387fa0922107c0c30406092409c82310072083c0618203049204e411880391db509ae72b80a70299092656783f28187030c3f44241961e207a061c18f0eee02542078039018610441fd8a53052216a2061c0c3012a2c1423c803907b2063c120832b04920ffc02482108493163c0a042418186025458284770072063c59387a3050a0a2c12081b90f2509060c784a08187150c0618f5d0481091e0ec826b03bd090650380c30492091c120854307b2110c831829f09b200a40758fd90fa20dc414940c3881e030c1fe83f907e60f7458f86fc8187091c01c80c2853f00e41ec808712a6013c108429980d216a2149c249154a3aa2145c1eb0a56395a140c0e102bd09ee2a5832909120fc213bcf531416006c4534257915e2b6c56e8598845b08b43f94253930613c4470424f8142073c4514243897612fc3cd423d802a04820abc1570ef508b627387e6843f137c3de420594ba296a101c015053d07fe3b884df0edd076e14a8015082204020c3c29306c9057e0af879882ff110446040b5849e02d20bbc2ff073d03b636380ec803f008c00f416b8a9a15420b1c3ab20f5057e26f879a82bb13742bc415b9e7a0bbc0a7c17901a21dda0a0c11b07e504fe5ca8100826b08c4545818f1d2504b62b284cf0c6504862a988d6820f16442c7866281e7160467e40ed888608f206dc0db2176210a06dc4bf09862112062cab501832eec1a48bb0816b35946ae83491809024654d83f2811b154c3a1408b892a123423b888280fb0a2c4f2833b0e0d01ee81f848e80f3144c68040739a8a0e046ab406f8ab62f2a035c4770925019624e813480c3152c589405188061c8a01ec1eb02d100ee00d83f2804f009c009819c806f420c61b4009857a1cda003cd49006e363401e8d8b00c2116c64c80091b0a00ec1bf8a470252056c00385f6807700ec68e8065000f00f40308c991b0e001c0f58946800f001c6c482fb1e3218c40288ce7067a01bc81b8c0e80cb00f40308c9900123614026806b1b1a362c22d800700a2339c01b85f70c8a056c0af83bd025204ac116808b05b634ec6c081ff040a03147bf853902ee10aa01dc03d00c232640048d85009a36346c5845b00a2339c01b80731b02019403c85d91dde17742fb815b0252022c7828bab03e235f46b58167007501e60288ce7016e01e46c6406580a2339c05b803d1b1a362c22d806480e7014467380b71b1a00f46c5845b00e601961de80650c8901e64b98d8680e7014467380b71b1a00f46c5845b045a057c2fb80659b0e3bbc4b94009807a018464c8d8d1b16116c0038d8900ca002201fca5906cd00f601f8c0f007a361c037cd8d00a201e4201807c807f01740468b6b011a36146c389fd092e25dc6c884fb0f3500f60288ce7011a361401e80071b1200fc6078d8716d626f201fc0731a3a001c0288ce7007e02d405c8d3b029e12ac4b49025021100fe0398d1d00f636040e18d6b011a36140038d8900a2339c01b806f1afa087c11081671b06364401f86df18ce178c036806b08b221fc0ad406f80e6347403d8d81011a36140038d8900a2339c03780911b22361c0f58c9903a20e146c78ec5144e0cfa048c0071b1236340288ce70e8e319c0a784591a7604ac1c8407b806e086410a821b1b0635f46c8806f0dbd01ce0038d89011a361417c805119ce00f405b903b0cee02446078121193201ec0398d8080f7058c0e18d6b02ce01ec6be4073800e) (ReplayFast.packedGroup 6 0x15c40bb84d7019209d416881bd15f60a5c1d941bd82ba19ec32985bb0856039c0a0c7e70f923a543f740c986f60c9c72b4095804e02540d48591061a03b406485910b0e057c168824f0c3e085c14740ed86f6110c83983dd0be207ac456409581220254064c37b004e030c8484095804e16442c384dd02be16ec2b88505052e135c16880c881230dec01380c302be110c2b88141064a025407687930b2210741fb830d05a2147c451824f051e06f410b861e807702441be889b06ee00ec01384dd002a099426f874286fb0ddc0488f6886ef02442dd803b004e137400a874106ee2264132897e86ef02442dd84c486333d94518429786320a5a163c2b5011215ba0cac3db01cd024601d837b004e137400a8091064a05e40c2819506e2034474c808c854b16ec26e8015058e1aec046403b940e00ec445429186f600541bb415b804e057433e860505220dec00a82a502b6226a148c02705220dec061873085230a44395437b86f6137c3de83b10fd2130401d814b082e1c421bdc7e90762130401d814b0f7e105c38940099e06143c00442598b7609621bbc2a502b7056c046422b8b7621143a18563136d02461158b2901210dd62f880e686e3110c831842486cf10ac073435d9e56039a186c08307e50846186815e82ff05fc1088a0686ab008c3dd434f9d822d5a09cc13918d50d366f28de1084634f210fc21f0f7d019e0f580670da60e9a1a4c5a308d10cfe15a904a81b7036c0af433d856a0b2219bc415115d091e4d384df13490086010824682b300840ac41198042046219ac02110690cc6010893a84b7008412d43238042102a190c02110150c760108828824f008409342e380420b8a18bc0210e890c5601090bc86230084723430780424062178c02120150b6e0108c5a85a30084178420980420822164c0210b3108fe0108546821318a408483df07fd053e04681ff157608fc26687fe804f009c00a87e902f2063c16d40278fd20fcc013801b0761009e3f483f30592130400a82d10e86009c0a788fe85a3137c3b342c985921ef416484df0f7d0b26260801505921d0420b881712ae39ea164c0150fd213047b384df1fa615cc34186010e86105c4258819075a211a0b7c0211f7605ba124c021079d084601085a7055a092472380890fa23b447918f4504210b0e7838322823b15a42c1409f823a027a126c15f049a0f1418342939146057a140c5a5055e0c842998fd483a7130c0af412b8622057a073c78d0fa9009e26089c11975008601380e703a606fc01040e78256009c02e85930a9616542c685490a9a153c0f58fb3002e2f445dd8b97038e039c36a8337029a1cd2010c021018a2da2095c12b066109ce5098f5f024104ae01385930b1a11a405781eb1dfa0fcc57d83a481c340ec5118ec4818b085c003403f89ba057425a835c804f057c070803f025609cc013803f018a2d1a139c03f069a2d04062c21701c100fe01380c5007e0c5c0de831502bd031601f80c481c3009c0108b79153e2dcc060c34d02bd00fe01f802702be0d3c1ab8bb4807f009c558815f06962aaa013c0e104e6057c01f80270042152c2a4854d0502135c45b81d903561c0c06042819e6600847d9828116d2086c5cd42818a5215240de8292807f00fc139c021153e0314095c2171531031655a81bd154500fe0af8021007e0d245b98219174100fe0138021007e2e7c10c8b6e807f00842ca854b0a9a0cb41cc82131135009e09581af0a52072429684b30a92009c2d685050de623ba013c12b018a06bc29481c90a5a014c25982810612152c2a6854f098214145dd8bc7156a2f4417d827305860cb47da867d06fe0e64013848315a207c477b803f15e90316095815f03920312070c15f0a96152407042818a96153417e838f066904ae551812b03662e5c5c581cf869e057a095c1cf170e2a8c010854b0a9a153c0ee85011f6a0dfc095802704af07c41f4420386aa057a0e7caa31716054e1a4815e82572e1c1cc8ac88183017409580c0818b0314095c12b175e2aaa095c347069e2aa2073c15f0b26152c2a68bcd156a0d145d8832d044a1c0c02383a280432f840738021036a14a42ca858d0a5e0b2417640e781ce0cc422c8153038a073c5958aa302562c6409487c082a70c7429685290965039e01082350a920734839812b01ce07ac4ff412b8b26152c2ca858d0a9a153c0778256804300842a5854902560a04101412b867a0084168815302a212e40e281cf03a215242a780e715da2cac5518b191606116401887c1048a023431e812b1cf50cf619e80210cd50cf60108b830a9204dc49043318a92039a010c021020a0c742c9852d0a6216342a4854d03521a740e784af083e3ccc234432386fe3b12010c31d0a9206a401080e70b26163423440218b26152c2a680b10646027401083c8864714b42948747096d0c7618e85490a96135a18ec549048a152c260850517a20c742dd8319863213fc27a8a76863b13042828bd10a960c7414bc29714cd0c7627084e714f10a5e14b8a6886331b44537431797be057a18acb91069a2e2a03ac01500e90c4e4b2850f0cf1053e5ee814f1cf505fe2d3809502fd0c2e15a8606810b02140ce42a5861613ac152430b90e2137c437420384062e5a005c47308e217e4005427d84fa1bda0bacb5302ea136c64f43059e82)))) (q (q (ReplayFast.packedGroup 6 0x2641d58f790a761a643b6835513860e6459f8acf046e01e20c9c0db015604540c58445002e159416b84150596064c29d847d0d321db41aa839901b22b3c0f68079888a05bc03c872d024a1c9a0c9c0db0972005c2b28f33095901e628681cf00f1063661f81cf1c15062e00b80db0aca0b2c25c8832815702ac06d80170aca12e45bf80db082a0622055c18b05ae0d74055818d0326073c6af84231a69064e5fa842317fd062e06d84150546048c0c5418d9806073c6b1418b81b6105415185c50a46033a0c4c70d024a31e208ac0db082a0c9c1e240db80460c9400b80b30075033e0678366802f036c0c08685002d036e0c083c508861a1429182a3031609840c484b9032616945bf829d07ea10442e4810d031a0abc2828f8f06ce036c0cb811503fd065e154851a8327064c0c5818903021a147c7855f078a110c29183af07ea0d9c5e987e0832706240c086850326062c1608f8e832726fc12189b6831b09741218a32831706240c0818d0d0a24dc121818a831b060416584b9082200543388295078a161c192810083171fcc0c4c18103a604941e283250fcd060620a801282ef13ac42f416b818237e20b2c41b0b46058e20d81970b05057e1af815e82bb0ce40af415b868a057a0aac34b02bd053e1a9815e828b0d5c0af414186a2057a09bc34702bd04be1db815e824f0cec0af41258992057a091c4210245045e2108ea881cf10b40734113885e039a07bc43101cd03d621980e681db0dbc07340eb8876039a067c43701cd03261f080e6816b161407340a7888e0c2a047c17f011d02862219044813f029c08b40958902062203cc079012a32740f98ca0812b07dc37840918b02353a043c0b502bd01e66b78c9703ea35ca004c0090b5901ce004871480ab0024067403f8012009c14f8f528077002444440298012229a013c0091415008e0048f528043002413b4013848a00260ad81370012057433e860500260a42004c15b02ba1a1c31180130076005412c851705360024115401387e60dec01d80270186004c0c7818d002a1adc22180290d521bf40c086c5004207240d7815f00462bec21580e7007e15b445d846b041500fe2dd815d0cf6194c0a04023839206bc2dd8179002a12c401140298026063c01081c906f6009c0619091035e0f040148509096100a600a85bb02be05e4011c2b1029d00861bd8027018613740099091031a110c1bf81f100422e6401184670786082472b862e80470084009818f06f6009c26e803b0186057c2dd802311c637c432883fd031607ac03c402386f6009c009801500761adc22186a9054e00840c7856d0352402415b8ba50e6e13cc25840218042004c0c782fe80430dec0138013031a005401d86b70886008435486fd0186063c0d9856d1efa35d404f402186f6004c0c0818d0076009c061818f00420dc40d981cb06ca071484880150d6e15c4233880305a2135c10086e31046083437e802301f500860d98027007615c42e5834109ad004e1bd84430122009c0ae86830bfe19f432c84dd0076030c0af837f03e20fac2dd8571002600a4010800f00560c9c0438275074e0e941d783c306c2135c04a805500ba41cc237803f12a6039c092818b05ee0f4409780730636109c0dd8627022605942f2405586f60c9c013805501a20a9204ac35f07d232d2014d0630db61aa41ac86e080430dec01380910026110c04a84dd0ae209d4010802909ae02840648775054205140fe82070aaa11a4184857109ae009c0ae86830bfe13740af85bb075e0d7c14b8d171ad205cc65c40c98ae20244009837b09ae00840138275088602540ec8bad1cad02862b8801306f6009c13a809502c6141a014c5710026024426b803b06f602440e08443190e0dec01081d7002a00ec07580bf017a0fdc04881c1004e1adc37e857104ea110c26e80c302be056c2dd82a103b20284114815505ce0adc138812701ce16dc23581ef134500861bd80270ae209d400a803b0d6e004c04884dd02be069401480c90042070405e80bf032606ec13681550c21032604882fe80430dec01381a506e20c24009809102ba1a0c2ff84dd0076030c0af85bb004201740f581bb06b6355c6578d010262062a010c0c9002a00ec1bd86b7004e0694362801301221374150847f004103261bd803b004e030c0098095012213740af85bb0ae21dd40dc81b506ca37c412a833103160ff4289837280270dec048802700760054371801301921adc37e40c986f6009c0098543088606a42b68327010e0e9457d84b68027009c04886e30ae20324043827506f6110c19383a70786004c01381a90ada00ec07688ad00aa0f6c07a843481930dec013801500761adc04881a90ada030c064869902d6049404f40c986f60254013857104ea030c048856d0352008c159809f8b76057433d837b174a3cac07380f70631008e011803b06f6056c01381a90ada110c7408509096e11ac10580e7013e243c2348665071e0dc204ac0c90b0e0dec04a831f064e009c327809102ee0c5c23581a90ada1bf406181bd1aea3cac073820b8b760c640f7c15d0cf600542dd855701ee094a0dec15b06f6009c3278095064e0c7c37e85910b0e0324048817705b606a426e85bb149a0adc0f7820b045216dc3c140c986f6110c01380c3012a0c9c2c8830d0b0e024426e815f0b76) (q (ReplayFast.packedGroup 6 0xa8c1d58ec1128a044c17181b9123e001a089c0a5002a0034076848b090e05d414c836b05f22012076c0a5002a003411286cb10fa0b941b581750fb103a60098c830b4a07443258198816f004c2d28ac7016e226a027c04f022503966bc8d7702a6302a064c4d50025007e381801e814b004c05280190b4a00347eb84d5065a0f14006810f00ce378a052c013088e0abc2d282f305da00540068019007a3f5c0dc80a5016a061c4628e791e22051c7c5827e814b004c14085a517aa270c00680190832159c00a82af088e3fc40528447055e00540068147066a3f7a052c0130b4a0bb40a880a501ca045c06480ed06cd039600985a505da054418e82d281bb04bc37440b780263f5426a8fa681532f8c0608cf880f316241b28b9303d601e204ac44d019101e616b80af01b901a6009856708190036009829d0019015e03c8012801b00341fc809500ae07ac401806916da3c041ca8097128a01840584069802600341fc82ad00d22b0a02bc0130b4a2b1c02b406984f2004a02bc013001a01a416b800906ca005c1fc83fd07ea025402b841507d60b5434283c50546148c1bf8b1f01520234072857b02de03a43f88cdb18fe353c6a38c8d1aa2244c05b8f1d07d20bec2de817b0b5503a60748be317b61a2c5f740e99226017c2de85bf0c4a3c1c0748cf9000233ec3488c9b0246332a074c64d1d8a32046538ca90246326a072c073160e30d46ab8513044d01a6034872d00d2003444d832509d21c7a034c00d00d20c9402c407580ea1fac12187f280eb0494373406980260254004800d13860ff420a810f057601a43168127116901a66878cb702623582006c013012a015c034857b09a60034072858b01d201d41ba8043023101d603a80e9802601a42bd8fd481cb004c034800d03a2160449a4075802601a400681cb03a207ac2c084150012169407f80e50b162df41098f0f05d500360098069082a003426a8075078a1acc29e80e58026281c072889a80eb004c0348581052500360098057012a003400480e9030e01d2074c01300ae02542d280690b022b1c26a85b909a60fec17484150f6608d47e280dd052501a6009809500ae320c14e89c316fe14dc29a81d7037a01a439d848d07fe3ac42dc82e901d106f60098b7f0a6e0a7420a8009046a06f43ba907312a60dd41e2810f03b303fc6fb41bd80262dfc29b8415001207641ba86b3078a043c0de41d98026076416f8b7f0a6609ba0ecc01303ae2dfc29a853713860a74641809500ae19841ff848d05d216e40d141d780260a7436041bd81fe06f204ac013053a02520e4c203026e31320e0c1c1028a05040aa8c4483830704625815b18a10716713815318ad07060a780c11c3906f670f8e2b0406315204ac013088a0abc2d280950b92160a04ac0130b4a160404a9096809f013c1a641b5836a312462a815b189d06d60da814f0182386a0dace1f02a6389204ac013036a11142d2853d07fe2f5404a41b58026111415785a5158606d42c08bd51dfa0d920dac013088a0abc2d285c916fd06ce0148161185906be0d78161805205846f841af986a30b400b8028834b005463c80ef19b504b60968012832f1f740c9c7f7089e097207fc0ff20261f9207fc45101fd05ae3fb844d0fb905860a28dec809f0a1c0a9804e81ff11343e340df89a6004a06dc0b70ba5033e2ae85a108a20d72061cbc902721144088835c81630654067406b88ba0fb4144406181b6015614380c1009f37bc69f84231bd501261e2837f0162095c11b403b893225dc61b40298052073c0aa8c30805305ac61a4027804630ac0608dde8047056c0a78c2c804305fc67b40098822008c2088009154e009a004c029009e00ec36383250012210424680bd00d5002601480210b9600ec192841107b2072c0e4836500c2002428280550366023c01b403b882200ec0c780298052012454d806b8a6a0582024c411004d0086208802080530fec01483d9162e012401c806b01860c94281895f03d23ad405180ff0749030e0248039018501261fd8049064a0cac014895f03d2025c00a8e6501be2dea024cab700522c5c05e83fb09960c8c39e80490d7207a44af835d014611dc13f83a50187104401d40298822030c01440e79bc630c40a98dec81b7036c6fa403f83f2039a00cc019007e00a204ad07306c900fe00c803e811f37a40a98df280cf02541874019882a0a7400a80190b4e019c7ea84d50a6a01cc077849117aa0a0405f808e80e701cc6804067882a0a7400a806708820abc01e85ef097a0d94171418b82a617f46a7417f97c6054c67c4067882a0a7400a801901de01cc680806719ee04d667c815317c603ce0e881bf018a33ba033c415002a03bc14e801900e63404196843f19f204d407980c117c6019c77e4135882a0a7400c801501de0b5422c82d71006336c5f189130b6101ce0398cf719f2073c0aa8be305ae33f2039c13719f1006600c8015030204cc38c8019002a06040398135161105f60648366803303444ff817f0b4e110423482af028e0924088817d1d7a00640a88f15069e3ccc1bc4115822a35846b381cf1801045608a80c102aa301208acbfd028a359206dcdf70846350203cc6d9064a005c25c89c31c5e0b34155810f00fe375a00bc0db082a1a1406d80ab022a062c22284b9002e159416b82cb0326) (ReplayFast.packedGroup 6 0x17a419f82c680d300540778d010122336a031c09500d101061e2810f008500d610280b6802301040c08015002201cc0528459006a023403e8c2d005e353c2fe80d7043d00d60c08015002201cc03180a500fa00440c0845903d601746ea8ca71d6200d40668d4f02621c1410886dc80e700540c0801101de01cc07980150302004407780a519f232f4054802117c6010c04681fb100633fc489840302f609743a980c702ba0d0a031c0150302004402b80ef014a32f467c8cff080602340fd817b0ea6088c06340578dd62fa4160822b011900460de8041014a0044119818100ae02b4064832d062200540d2808d00c601fc0ff8315066641a4088908d0c2e1a6c27787eb0eae1fbc39787e6815b059c02b8011015a01cc094845900fe30a47748d4a815b00540c080f10bd20ec202bc041002204a40de80ad023214d42468056818b379c6ef81cf1855015e22c805700ea30d4019818a815b032402080a5002208cc0c081bd015a0c440338056815b032412f80c909ce06043df812b00af02946908ddf1bca100c7a5405183d6060416b80568023014400881eb03020b5c77e80431d6237540aa8ddb0192015e026832c80a3029402081eb0882060400a80111dfa02b40b482b503ee093c37781e503d901060c080568023024c0c080a5037a059c00881d10eea058c007808b0082010c12a824f02ae377a020c775037a0104220833d03e900460b381eb0882060400a80c5015e05a472b8045056a004402881f703da05d2028c0a51a3e328c6ec80511ba909566e9815b1ba9081610284f90551094e2738150847f3c4428541fd808e07ac1d140cd9bbe3bf461640cb819a032c11f41e5803e1b2a009c4b904a6030400941e38896114405b401f8192061400f41c9830e037c20341c58192078a06cc3cd01b20ae20c4c189039207120c4cc471c42073c70c415783ca04ac0fe400d801a055a048c00d0311012600680488027024400942538fe2004a128c3370025047608e8012849f00341464249801a0db2083c00d020d076e0ed8012848f1d240094233801a08ca122c6fb0025090e15f8012846f003434f4235801a1af2118c00d0891038e00680e2845f115c009422b801a1562113c00d18dd0866006870c842741dc009420f85ba004a106c00d18f1082e0068268840f003460a420193d6004a0fec00d10cd01fe006807e83ef003442c41f5801a31920f2c00d03c907be00690ae83b3003485641d79eb6004a0dec5a3002506962bd8012833315a400941978ace004a0c3c565002505ee006824682df00341674167801a0b320b2c00d136d057e006823682a300343c14143801a1e22091c00d0f01047e00687848237160400941198b06004a089c00d139503b62be801281d315fc00940e7801a22e206dc11b07dd00fe009829512be00fa062c01308820d2205cc4df125101de00686f8809b148402382250d961ce45a74043802601342d18b8d0085015e009841309a60592021c013009a104c2d18057008633f400a813300ee37e40b1830280ef004c26a8336809b354c0268077001a004c00a808d008633f402b815701ae15646fc8717026606240e989e5217202cc36c81790dee08bc5f44077808633f402b8013001a005426a83e30265013600980570086005404680770612013402e81eb008e016c0a187751fae04446de84b902be18dc10c908f03fd013600980771aa6015c0218cfd18620134655805b1fae004c01784d500be0cb416185be809b30c403b8161002630c402b8043172600542be80c51af601341888bd8809b004c2be84d5009a010c67e802f00ae2e4c3c7833305ea25ec1648dad00be04f40b385bd1a8202e42d540c58a02122c56786cb1e8101de02b80431bc6039c00981eb00b614847eb84d500cd015e0098043001210540748013001a015c6f684150012354c03b812904a2049c1b6407780ee30c40218cfd005e0fac0628d410172174a062c00900860fac03b8c3119fa00bc6ba80db1a4901de062801300ae37b420a8009008633f401481d903d6011c3ba8cab1aa636f401a81311bee0d740cb8d75024e01dc69240578026003420a80430aca03b406f8df90b06015c6f6802903d6016c0c48d5281db004c20a8009008603a60ec8374808700545c98ded008602fc14980c583a206fc0628dbc817f10f40748a248087004c00680151bf200a409b804320e6378c1fe843d01e203bc05f8447041e1644338807f1ff2375a074c0130af6121c17840d5817a42d40048629012e41ca069c12f141d021e00980870972160404887f102a6353205bca6509be298a005c1271d3a13e427586930d2a259430286391cfe034c75980d508da002a052c4130025007614a80128033003409981a4801b004c14e8013003a169400c800d1fae13543f5874f003b139c05b8013014a169400c800d1fae135400a8ba701de04bc28c801d046233ba05bc013014a169400c800d1fae135400a8ba701de33f400c8013014a00342d283c5054602dc1cb8399071e03a4169858b055a25147eb8013014a00542bd84d5062a2c941b5827c81d3004c1e280b7072e2c7c1cc82a3014a15a464180e9030e3e5408c80d901da121c194823f1d82044c066811e81db029400682250d96047c0f680ec8233004c05283c5016e0e5c07481871f2a320c2b4838f0732))) (q (q (ReplayFast.packedGroup 6 0xb2439a8d2302b2314a01acd4f00120054512832d073233e40b98ca6800b002c7b8805d00120054002400f803e002c7b8805d0012005430c80058526003c51286cb000a33e465381731a9d003e0058f7100ba002400a8293144a0cb401a8409020a003a01ac00b19f209846918ecd01f100a66528153194d00961bf800300ba054c65282e10736378402782c9193604f4434400f801e25a408b844706cd008e00a89e500e9007e0128419004e010c011848100160054080801f00da01c40498054804f14f42c48365013e147a012c419004612040058015075e0f1403c8443163e0402011c023004a009c20c8029025e010c1e282a312ee1a1422181090a3600d401c81d909f2092201cc0c90ec900d66a78d5508063462014c027004a1fcc3ff8127089e37ba013c0230a0a00d406482831be6073c0aa8137186e010c16b8de8804b008c0128a2b09be28a2012c0251486137c51f402584ba1f2c09781d309f2010c4bb80c91bfd008e3e486af0fde1f6c227800b002a04fa00fc4190016005405a835d00da0402009c0c90365003e03080f48017002c00a83b1001e004c06a801f004600240cb80a5023207ac02d80268047002c8598012803f07440f581cb08c642ca009c00f0762002c00a8013014a06044af90a9214e042c11283e70042015c1204013801e0ec4005801f0012429c086810b012e028c151802500862d9401180ed002624bc113401f8016257c00783b1002a106401c801f03d202f40778a2505461f447ef80eb036a02142268a00803f0ec420c80390016257c0078015003e009e00c84e70432170200fc147088e03ac3c7808514020f1422681b4801f0ec4005800f2166075c123818f001200e40238efd08ee020c197400f8762063c007401184b60f12007cf6701920642005c00f0802002c0648011004e11d4246801f0d0a106200fc00b0192009c00f812d036206ca011c0290086008c0b080cc804f00f4007840100221064005801f031e03243af81f5008606bc013403d801e10040088419003e002c02281eb015e0284020401f801603247b38fbf00c5003e005800f02f6007c7b38072803f002c0c78235001f002c0078011003e231c020401f803e003c008803d0832002c064824308ea12341848f6702f216442c785870166061c0088015049a2c7c0e282f101960f94025812f00860e641c7814706d603dc105844d09d601ac390404b82420c4c3aa403d8016003c7b381850192090c23a807b0b22163c2c38011002a031c00c891d049a0c845dc81c4803f003c00580b31119003e005800f04ba01cc0bc818f0fe61e1c0bb801506261cfa007c011007a003c4968a2d1486002c064801103a604bc0218fbf122e06ac131400f801603240088009032e007c08c80850b1e164458f81c5001e012c039807d1e12077411b806480fb395c0d8902700c901ce00580c90012007c031c49503561de2025c00b0192063c14581a2807b00f4025800b019213e40e982828097002c008875d0192052c03980c90096018c102403d8016032400a803d1256234c03984ff147501ce11c82c11d22259418082c4807b00f400580c9002213e40e9812f0086245c4bb8e17058202e201ec00b01920044515892509f2074c1608ddb047e37fa005c07d002a02345d280110016066c11c803d058208b403987e100c606841334073802200f4005822d174a066c16084e70176281c44d8073043101d61248cda8017004420c8ba5007a004400a8009011a010404880ed012a002c3f3825d0fe6047c3ee845f025e13bc387807906221ca2005c09500ea002c3f587c901ba1f6a005c0ad09de02ac3f087c70e4a002c38580a703fd02ae2778eed024e117c22785270e262f3c7f1823b0e5902563ae875301561d5a048c009174a00f40088091015a02543ae875301571d640558754815b05ec08f8143024602ae0938526812b00f403a8ba50582059c6ed409180222e9400a808d00121f243ab81510fb6113c0254089878a079a039c00900e5021605b83c501a6010a039c011002a111c03940818432336a03ec2530285012e11c82c11fc62f3c1808266807b281c0c380df023216442c7807d007a012c044808119c20ff40a64081807a01f4008804b1e660242025c18701be04642c8858f002a012c0fa81c90bd606740ef86d504d5012e7e0804b1cae057c042404b830e037c08c8fc10b22163c75283fd04d602aa01ec07d030e037c08c8015007a0ebc025809501023a94512805a812b0ebc0c380df0232005404a8efd144a02ae0838084812b0ebc0c380df023225440f581c0810b037c00a81dd03be069c042404b830e037c08c85910b1e0224670901705fa2c940a6403d80fa00440c380df0232163c00a8073008601f40c380df023216442c7801503ea00f40ee81df034e012a03ec07d01be004400a80d70156025400c80ad043e04ac0788a9511a620ec466892a81e3214408988eb1d2e290a04ac01101be01f40558043122e00540348057012a2e9a055c043001203c408782190155043e0928d571bf603ce0f781d881e30834055cd571a9e02ac09b8d4c81af04bc1068d5702aa353a056c0ad02c9031e0088418815b211449b8a3308be29da00cc0150012006204ac1251bb502460c380df0232163c58f8015159e01cc3b6822e80fb00444b640738112) (ReplayFast.packedGroup 6 0x60018007002e00241fe8015003a009422c816700fe07fc0468001001635646858c4102f61d4c3e680ff05b204e410d824a800f000c00e8167010e01fc005802508b2002407f800701e5002e0c68e14800f006405a835d01620dd409d801080070074012845902ce000c1fa83f703f2065403f800b03d6003c65983631c2a35646958d0b03c60382001c01d02ce000c22183f900fe002c01081eb003e0f5424a84ec8007000c03f801d004a059c003802100460034258800f12ce3bf2003c0070229000e00e802502ce000c1ff8013022a01fc003c02708b638540038e0a804f382470981cf1879004e004801d004a059c0108efd00460264284807f057a00340c98e1102aa382a001c01d02ce0ff40018021004601fc0094025804a06040714025830200243e38025030205c40b38015016e048400e8001004e03441ba81e30053381470a81371c15009e47c82ef0222180c71c80ce80030fe400b8e0d1c2a078c20180011a5500960c0823d0302400c0b88167003a02dc2ae8123018600942ae83d703c618ec70a8e110b4205542028694804b05c41ae8111211a1854307821721021d52000c03f0001008e0dd800080430734000401f838e000200ec11b00010066074800080270034007c00f028204dc704400f9c060554700400d9b2a085c6e1400b801600340a0814f1881003661e82031c25002e7018c39028a381a003c155039e3152002c01d0001000e000811b03820622000c0010016000c0de820f113500060f8800b000606f41078015000a09440018007037a002c00680a5087e003c0c0820f06fe005407781990c9233dc112801317c602a4021880307d20002009c2d703f9003e00a800b030203bc0de820f048a04ac5d38134801b000c0058181037a083c0338003001606f41078181065a005407788af19ed0016003800b000606f4107800d0256003c5c48004801f06040de8051065a0d94188400d800606f400582010a0a083c0c08297173a0c4419680671bd1001e0018181043d00161888a068007000c00581a901be0014606869c800b002c00181a901be001c1b2800502de0032002c00b002a026c0828004801b002c0cc8c06800f000c003800d00160054049800f001208042c38100801f037c0f5800b023a1a5c02d40078006003400383af0daa02bc1e6809d0026003c10c80150b81003e273800e8027002c00a800900f20402007c0070006083400c80af079a0274006800b16363b3c0ed821e800f000c021800d002a001c004801901de04bc13984e7010100367b381b10259001e005801501261064013800589a20402001c00b002a007c0048005000607ac0e58045038606c408e80af204e0a142c78591008642d40b48019025e09cc10e40038006007c0048015000e2f8c0068005003e002400982930366003c24582248027000c00383c5159e07d46108977043630da007c015052606cc280848b00a61b2c0f0819c800f007c0058005001200547b88af2800b000c0058015000e30b4002811d186a06cc2c78591026e0f1401d8c2b17f209241cc805b02da0522002c003000e0d9400f8009002a03b400280ef1fc202fc14983c5062207b40fa8c1d042a3082006c01904e61cd40978c370c32010a002c003000e2f8c0768c0b06ca007c00480c900260224188800d000a06e47938c21183a07cc3944005800e07540738237046203640b78004801b001c001800d03aa08dc01b400d8006001c0dc8c211e4e085460e4007803e001c006800b037e421407d810502dd003600f81eb0012002c00a811d0b1e164400681ad00b5003600f8009002a03bc011801903a6340439a8282800f007c0f580930012002c00a800f050a42d4003811d0ef2022c02d800c800f007c00480150016003c14290b5000e07ac0e880c90042009419682d7009a004a012c01f03d6002c00780070012005414290b503a2032400682171b7636e40ad8043078a39340c18a5e8043085c677400d803e00240098cdb19ee003410c4013803e0064004801516110036095800c801f06dc0df801f03d600240058015023a161c231848f060e42d402d887b00d100160018c330c1230dc614859b016d000e001805d003e0054002802f001e010c0d98293017e02a2007c00b005a00cc018802f0056000c0048015078a003c1cc83971226325458f8fe104f62892007c00300ba002400a80c50042039401480ed01923f8433a820906090016005801f000600140a981cf0182010c1e2805f0b7e3c1c2de8eeb001e004c081862512ee0a8c02e8035018a023c0768025043601246dc40358016007c001800502a6073c0608043078a017c2df8f070b7a3bac007801302060dfc1cb8b1f038a00d402c83e8806b007c1e28397071e05f41cc862512ee0dfc6568ca9196205ac17d836880270dfc00a8d191a4e348405f8399197a3b1463d400f8802002c13080fc800b00142828df2800b001400f800b1ee201740048015001e10f467c873520b207141e28012801f017414983c507420712002c01f00163dc402e8009002a003c6f980051a9e00d46ef83c5007a00a47ee839b1572008402780391c822a9201ec2031be203b402e8009002a05cc0bf80ef1fc2000c188822103da36aa01cc00b1bbe080c6f880ed0006098400a8f0b02e616f401480671dd608841cd80f91b56)) (q (ReplayFast.packedGroup 2 0xe1d8800100061f843df87ff002a023400387e9000a1d740eb80b3031e08e416083090fe63b9c037859d058a08a43e5819f0d4e118a001c3b10fd2001c00a84df00021f7c1f7801b01de29f41038002800f01dc0a140038a2a338a000c005004a11640b38009003a000c00086d505ae0dd403f80ff0051) (ReplayFast.packedGroup 1 0x741d887e90002000c0de80da8003001400083b1000602943e587bf0fd20054046875d1eb22cb429d82130265))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24431 : (runProg 6 (evenMask 217) (s24431,get4 s24431 0) p24431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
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
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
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
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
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
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h3 h12 h23 h28 h30 h46 h54 h64 h76 h80 h84 h93 h99 h100 h108 h111 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s24431 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4903 u12 12) u76 76) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1107,Z5732,Z1107,Z1107⟩,⟨Z2189,(R Z6788 u80 80),Z2189,Z2189⟩,⟨Z3505,(R Z7769 u99 99),Z3505,Z3505⟩⟩,⟨⟨Z288,(R (R Z5254 u100 100) u117 117),Z288,Z288⟩,⟨Z1388,(R (R Z5867 u120 120) u127 127),Z1388,Z1388⟩,⟨Z2560,(R Z6922 u28 28),Z2560,Z2560⟩,Z3861⟩,⟨⟨Z531,(R Z5429 u93 93),Z531,Z531⟩,⟨(R u65 Z1695 65),Z6252,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u23 Z2838 23),(R Z7135 u28 28),(R u23 Z2838 23),(R u23 Z2838 23)⟩,(R (R (R Z4739 u12 12) u76 76) u100 100)⟩,⟨⟨(R u84 Z891 84),(R (R Z5574 u93 93) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1925,Z6532,Z1925,Z1925⟩,⟨(R u108 Z3117 108),(R Z7578 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩,(R (R Z4831 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4977 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R (R Z5787 u120 120) u127 127),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨Z2295,(R Z6829 u28 28),Z2295,Z2295⟩,⟨Z3618,Z7810,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z329 71),(R Z5304 u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1461,Z5988,Z1461,Z1461⟩,⟨Z2634,(R Z6985 u99 99),Z2634,Z2634⟩,(R (R Z3992 u12 12) u76 76)⟩,⟨⟨Z647,(R Z5472 u127 127),Z647,Z647⟩,⟨Z1744,(R (R Z6340 u80 80) u111 111),Z1744,Z1744⟩,⟨(R u57 Z2941 57),(R Z7249 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u23 Z935 23),(R Z5616 u127 127),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R Z1973 u118 118),(R Z6574 u99 99),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7617 u99 99),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5034,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1265 121),(R Z5814 u120 120),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2390 126),Z6854,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3689⟩,⟨⟨(R u65 Z421 65),(R Z5338 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1560,Z6040,Z1560,Z1560⟩,⟨Z2671,Z7051,Z2671,Z2671⟩,Z4272⟩,⟨⟨Z696,(R (R Z5503 u117 117) u120 120),Z696,Z696⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z6422 u99 99),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u121 Z2961 121),(R Z7357 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4795 u12 12) u76 76) u117 117)⟩,⟨⟨(R u84 Z1007 84),(R Z5646 u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2058,(R Z6652 u99 99),Z2058,Z2058⟩,⟨Z3353,(R Z7696 u28 28),Z3353,Z3353⟩,(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R Z5218 u117 117),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1341,(R (R Z5847 u117 117) u120 120),Z1341,Z1341⟩,⟨(R (R Z2478 u46 46) u64 64),Z6887,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3756⟩,⟨⟨Z476,(R Z5407 u127 127),Z476,Z476⟩,⟨Z1637,Z6162,Z1637,Z1637⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z7076 u80 80),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,Z4676⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5535 u93 93),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨Z1871,Z6476,Z1871,Z1871⟩,⟨(R u57 Z3032 57),(R (R Z7469 u80 80) u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4813 u12 12) u76 76) u93 93)⟩,⟨⟨Z1023,(R (R Z5686 u100 100) u127 127),Z1023,Z1023⟩,⟨(R u121 Z2121 121),Z6737,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3430,(R Z7742 u28 28),Z3430,Z3430⟩,(R (R (R Z4886 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4937,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1119,(R (R Z5747 u117 117) u120 120),Z1119,Z1119⟩,⟨(R u108 Z2219 108),Z6795,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3569,(R Z7777 u99 99),Z3569,Z3569⟩⟩,⟨⟨Z293,Z5262,Z293,Z293⟩,⟨Z1392,(R (R Z5871 u117 117) u127 127),Z1392,Z1392⟩,⟨Z2596,(R Z6932 u80 80),Z2596,Z2596⟩,Z3866⟩,⟨⟨(R Z541 u76 76),Z5435,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1712,(R Z6268 u99 99),Z1712,Z1712⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z7142 u111 111),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z899,(R (R Z5580 u93 93) u127 127),Z899,Z899⟩,⟨(R u54 Z1936 54),(R Z6540 u28 28),(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u126 Z3198 126),(R Z7591 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R (R Z4835 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4990 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1182,(R Z5798 u117 117),Z1182,Z1182⟩,⟨Z2339,(R Z6839 u28 28),Z2339,Z2339⟩,⟨Z3633,(R Z7832 u99 99),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5309 u117 117) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5998,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2652,(R Z6995 u28 28),Z2652,Z2652⟩,(R (R Z4016 u12 12) u76 76)⟩,⟨⟨Z652,(R Z5477 u117 117),Z652,Z652⟩,⟨Z1757,Z6360,Z1757,Z1757⟩,⟨(R u121 Z2949 121),(R Z7256 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R u84 Z952 84),(R Z5624 u127 127),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2007 71),(R Z6592 u111 111),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7636 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R (R Z4854 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5050 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1277 121),(R Z5820 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2396,(R Z6860 u111 111),Z2396,Z2396⟩,Z3696⟩,⟨⟨(R u65 Z428 65),(R Z5352 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1585,(R Z6062 u28 28),Z1585,Z1585⟩,⟨Z2678,Z7056,Z2678,Z2678⟩,Z4364⟩,⟨⟨(R Z702 u80 80),(R (R Z5509 u93 93) u100 100),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1822,Z6432,Z1822,Z1822⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7413 u28 28) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4799 u12 12) u76 76) u93 93)⟩,⟨⟨(R u84 Z1011 84),(R Z5650 u120 120),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6672,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3372,Z7707,Z3372,Z3372⟩,(R (R Z4870 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5223 u93 93) u100 100),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1364 u28 28),(R Z5854 u120 120),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2504 u80 80) u111 111),(R Z6891 u28 28),(R (R Z2504 u80 80) u111 111),(R (R Z2504 u80 80) u111 111)⟩,Z3763⟩,⟨⟨Z486,(R Z5415 u120 120),Z486,Z486⟩,⟨(R Z1653 u80 80),Z6188,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7098,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,(R Z4696 u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z5552 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1894 u5 5) u39 39),(R Z6494 u28 28),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u121 Z3048 121),(R Z7488 u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4818 u12 12) u76 76) u93 93)⟩,⟨⟨(R u23 Z1038 23),(R (R Z5695 u100 100) u120 120),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R u121 Z2128 121),Z6742,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3451,(R Z7747 u28 28),Z3451,Z3451⟩,(R (R (R Z4890 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4950,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1127 u118 118),Z5761,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2271 108),Z6810,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3589,(R Z7788 u111 111),Z3589,Z3589⟩⟩,⟨⟨Z298,(R Z5273 u117 117),Z298,Z298⟩,⟨(R u84 Z1425 84),Z5964,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2610,(R (R Z6939 u80 80) u99 99),Z2610,Z2610⟩,Z3881⟩,⟨⟨Z599,(R Z5439 u117 117),Z599,Z599⟩,⟨Z1726,Z6288,Z1726,Z1726⟩,⟨Z2885,(R Z7156 u99 99),Z2885,Z2885⟩,(R (R (R Z4747 u12 12) u76 76) u117 117)⟩,⟨⟨(R u84 Z904 84),(R Z5590 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1952,(R Z6550 u28 28),Z1952,Z1952⟩,⟨(R u126 Z3203 126),(R Z7596 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R (R (R Z4839 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4997 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1219 84),(R Z5803 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2346,(R Z6843 u28 28),Z2346,Z2346⟩,Z3645⟩,⟨⟨(R u71 Z370 71),Z5314,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u126 Z1544 126),Z6010,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2662 u99 99),(R Z7000 u28 28),(R Z2662 u99 99),(R Z2662 u99 99)⟩,(R (R (R Z4034 u12 12) u76 76) u117 117)⟩,⟨⟨Z663,(R Z5487 u127 127),Z663,Z663⟩,⟨(R Z1761 u100 100),(R Z6392 u111 111),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2953 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4785 u12 12) u76 76) u93 93)⟩,⟨⟨(R u84 Z999 84),Z5636,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2041,Z6622,Z2041,Z2041⟩,⟨Z3321,Z7659,Z3321,Z3321⟩,(R (R (R Z4858 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5055 u120 120) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5831 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2413,(R Z6867 u99 99),Z2413,Z2413⟩,Z3715⟩,⟨⟨Z440,Z5380,Z440,Z440⟩,⟨(R (R Z1604 u87 87) u127 127),Z6094,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u84 Z2696 84),Z7062,(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z4496 u100 100)⟩,⟨⟨(R u71 Z745 71),(R Z5514 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1830,Z6446,Z1830,Z1830⟩,⟨Z3018,(R (R Z7447 u28 28) u80 80),Z3018,Z3018⟩,(R (R Z4803 u12 12) u76 76)⟩,⟨⟨(R u84 Z1015 84),(R (R Z5660 u100 100) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z2083,Z6710,Z2083,Z2083⟩,⟨Z3380,Z7732,Z3380,Z3380⟩,(R (R Z4877 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5232 u93 93) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1374,(R Z5858 u117 117),Z1374,Z1374⟩,⟨(R u57 Z2521 57),Z6895,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3830⟩,⟨⟨(R Z490 u76 76),(R Z5421 u93 93),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1657 u80 80),Z6212,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7119,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R (R Z4712 u117 117) u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z5559 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1902,Z6504,Z1902,Z1902⟩,⟨Z3071,(R Z7512 u28 28),Z3071,Z3071⟩,(R (R (R (R Z4823 u12 12) u76 76) u93 93) u120 120)⟩,⟨⟨Z1076,(R Z5700 u100 100),Z1076,Z1076⟩,⟨(R (R Z2161 u46 46) u58 58),Z6755,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3458,(R (R Z7752 u28 28) u99 99),Z3458,Z3458⟩,(R (R (R Z4894 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4963 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R Z5780 u120 120),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z6817,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨Z3613,(R Z7798 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z322 71),(R Z5299 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1433,Z5978,Z1433,Z1433⟩,⟨Z2619,(R Z6961 u28 28),Z2619,Z2619⟩,Z3885⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5453 u100 100) u127 127),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1736,(R (R Z6310 u28 28) u80 80),Z1736,Z1736⟩,⟨(R u54 Z2894 54),(R (R Z7192 u28 28) u80 80),(R u54 Z2894 54),(R u54 Z2894 54)⟩,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨Z909,Z5609,Z909,Z909⟩,⟨Z1963,(R Z6564 u28 28),Z1963,Z1963⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7605 u99 99),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,(R (R (R (R Z4845 u12 12) u76 76) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5023,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1239 57),(R Z5810 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2382 126),Z6848,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3656⟩,⟨⟨(R u1 Z392 1),Z5320,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1554,Z6028,Z1554,Z1554⟩,⟨Z2666,Z7036,Z2666,Z2666⟩,Z4212⟩,⟨⟨Z683,(R Z5498 u127 127),Z683,Z683⟩,⟨Z1768,(R Z6410 u28 28),Z1768,Z1768⟩,⟨(R u121 Z2957 121),(R Z7305 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4791 u12 12) u76 76)⟩,⟨⟨(R u84 Z1003 84),Z5641,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z2052 u8 8) u39 39),(R (R Z6644 u99 99) u111 111),(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z3337,(R Z7689 u28 28),Z3337,Z3337⟩,(R (R Z4862 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5209,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1337,(R Z5839 u117 117),Z1337,Z1337⟩,⟨Z2454,Z6883,Z2454,Z2454⟩,Z3735⟩,⟨⟨Z460,Z5401,Z460,Z460⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6124,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2722 54),(R Z7069 u80 80),(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z4590⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z5519 u93 93),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨(R Z1839 u44 44),Z6460,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u57 Z3022 57),(R Z7459 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4808 u12 12) u76 76)⟩,⟨⟨(R u84 Z1019 84),(R Z5672 u100 100),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u121 Z2112 121),Z6720,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3424,(R (R Z7738 u28 28) u111 111),Z3424,Z3424⟩,(R (R (R Z4882 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z5244 u120 120),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1384,(R (R Z5863 u117 117) u120 120),Z1384,Z1384⟩,⟨(R u121 Z2542 121),Z6900,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3854⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R Z5425 u93 93),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R u1 Z1666 1),(R Z6236 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2830,(R (R Z7130 u28 28) u99 99),Z2830,Z2830⟩,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨Z864,(R (R Z5568 u93 93) u117 117),Z864,Z864⟩,⟨(R Z1921 u117 117),Z6514,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z7524 u28 28) u99 99),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R (R Z4827 u12 12) u76 76)⟩,⟨⟨Z1088,(R (R Z5705 u100 100) u120 120),Z1088,Z1088⟩,⟨(R u108 Z2173 108),(R (R Z6783 u28 28) u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3472,(R Z7761 u28 28),Z3472,Z3472⟩,(R (R (R (R Z4898 u12 12) u76 76) u117 117) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4931,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1108,(R Z5734 u117 117),Z1108,Z1108⟩,⟨Z2207,(R (R Z6790 u80 80) u111 111),Z2207,Z2207⟩,⟨Z3563,Z7771,Z3563,Z3563⟩⟩,⟨⟨Z289,(R (R Z5255 u100 100) u120 120),Z289,Z289⟩,⟨Z1389,(R Z5868 u127 127),Z1389,Z1389⟩,⟨(R u54 Z2573 54),Z6923,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3862⟩,⟨⟨Z535,(R Z5431 u100 100),Z535,Z535⟩,⟨(R u65 Z1703 65),(R Z6254 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u23 Z2840 23),(R Z7136 u28 28),(R u23 Z2840 23),(R u23 Z2840 23)⟩,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R u84 Z892 84),(R (R Z5576 u93 93) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1928,(R Z6534 u28 28),Z1928,Z1928⟩,⟨Z3119,(R Z7588 u28 28),Z3119,Z3119⟩,(R (R Z4832 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4978 u93 93) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 (R u7 Z1146 7) 23),Z5789,(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2310,Z6831,Z2310,Z2310⟩,⟨Z3619,Z7817,Z3619,Z3619⟩⟩,⟨⟨(R u71 Z331 71),(R Z5306 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5990 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2635,(R Z6992 u28 28),Z2635,Z2635⟩,(R (R (R Z3996 u12 12) u76 76) u93 93)⟩,⟨⟨(R Z649 u93 93),Z5473,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1746,(R Z6348 u80 80),Z1746,Z1746⟩,⟨(R u57 Z2945 57),(R (R Z7250 u28 28) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4775 u12 12) u76 76)⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5619,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R Z1974 u118 118),(R Z6576 u99 99),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3302 126),Z7625,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R (R Z4850 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5042,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1270 121),(R (R Z5815 u120 120) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2391 126),Z6855,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3690⟩,⟨⟨(R u65 Z422 65),(R (R Z5339 u93 93) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u23 Z1562 23),Z6052,(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨Z2672,(R Z7053 u80 80),Z2672,Z2672⟩,Z4284⟩,⟨⟨(R Z699 u80 80),(R Z5504 u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z6424 u99 99),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u121 Z2962 121),(R (R Z7359 u28 28) u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4796 u12 12) u76 76) u120 120)⟩,⟨⟨(R u84 Z1008 84),(R (R Z5647 u117 117) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2071,Z6656,Z2071,Z2071⟩,⟨Z3355,Z7703,Z3355,Z3355⟩,(R (R (R Z4867 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R Z5219 u120 120),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1358,(R (R Z5849 u117 117) u127 127),Z1358,Z1358⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6888,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3757⟩,⟨⟨Z483,(R Z5408 u117 117),Z483,Z483⟩,⟨Z1641,Z6164,Z1641,Z1641⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z7080 u80 80),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R Z4680 u117 117)⟩,⟨⟨Z811,(R (R Z5548 u93 93) u120 120),Z811,Z811⟩,⟨Z1879,(R Z6484 u111 111),Z1879,Z1879⟩,⟨(R u57 Z3033 57),(R (R (R Z7471 u80 80) u99 99) u111 111),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R (R Z4814 u12 12) u76 76) u93 93) u100 100)⟩,⟨⟨(R u23 Z1025 23),(R (R Z5692 u100 100) u127 127),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R u121 Z2123 121),(R Z6738 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3441,(R Z7743 u28 28),Z3441,Z3441⟩,(R (R Z4887 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4938 u93 93),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R Z1124 u118 118),(R Z5748 u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u108 Z2225 108),(R Z6796 u28 28),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3570,(R (R Z7779 u99 99) u111 111),Z3570,Z3570⟩⟩,⟨⟨Z294,(R Z5264 u117 117),Z294,Z294⟩,⟨Z1393,(R (R Z5872 u120 120) u127 127),Z1393,Z1393⟩,⟨Z2602,(R Z6933 u80 80),Z2602,Z2602⟩,Z3868⟩,⟨⟨(R Z543 u76 76),Z5436,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1714,Z6272,Z1714,Z1714⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z7143,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5581 u93 93) u117 117) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1937,(R (R Z6542 u28 28) u99 99),Z1937,Z1937⟩,⟨(R u126 Z3199 126),(R Z7592 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R Z4993 u100 100),Z35,Z35⟩,⟨(R u23 Z1184 23),(R Z5799 u120 120),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R Z2342 u111 111),(R Z6840 u28 28),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3635,(R Z7846 u111 111),Z3635,Z3635⟩⟩,⟨⟨(R u71 Z364 71),(R Z5310 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u126 Z1539 126),(R Z6002 u99 99),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2657,(R Z6996 u28 28),Z2657,Z2657⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z653,(R Z5478 u120 120),Z653,Z653⟩,⟨Z1758,(R Z6362 u28 28),Z1758,Z1758⟩,⟨(R u121 Z2950 121),Z7263,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R (R Z4780 u12 12) u76 76) u117 117)⟩,⟨⟨(R Z969 u87 87),Z5626,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u71 Z2013 71),Z6596,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,(R (R Z7645 u28 28) u99 99),Z3317,Z3317⟩,(R (R (R Z4855 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5051 u117 117) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1282 u93 93),(R Z5822 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2402,Z6861,Z2402,Z2402⟩,Z3707⟩,⟨⟨(R u65 Z430 65),(R Z5358 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z6064 u28 28),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2680,(R Z7058 u28 28),Z2680,Z2680⟩,(R Z4416 u93 93)⟩,⟨⟨Z703,(R Z5511 u93 93),Z703,Z703⟩,⟨Z1824,(R Z6440 u111 111),Z1824,Z1824⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7444 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4800 u12 12) u76 76)⟩,⟨⟨(R u84 Z1012 84),(R (R Z5651 u120 120) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2080 u120 120),(R Z6680 u111 111),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3373,(R Z7713 u99 99),Z3373,Z3373⟩,(R (R (R Z4873 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5227 u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1369,Z5855,Z1369,Z1369⟩,⟨Z2507,Z6892,Z2507,Z2507⟩,Z3787⟩,⟨⟨(R Z487 u76 76),(R (R Z5416 u120 120) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1654,Z6192,Z1654,Z1654⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7107,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,(R Z4700 u120 120)⟩,⟨⟨(R u65 Z843 65),(R (R Z5555 u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1897 u5 5) u39 39),(R Z6496 u28 28),(R (R Z1897 u5 5) u39 39),(R (R Z1897 u5 5) u39 39)⟩,⟨(R u121 Z3058 121),(R Z7491 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R (R Z4819 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5696 u100 100),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2136,(R Z6745 u111 111),Z2136,Z2136⟩,⟨Z3452,(R (R Z7748 u28 28) u99 99),Z3452,Z3452⟩,(R (R (R Z4891 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4952 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1128 u118 118),(R Z5770 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z2274 108),(R Z6811 u99 99),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3591,Z7789,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z318 71),(R Z5274 u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1427,Z5968,Z1427,Z1427⟩,⟨(R Z2611 u118 118),(R Z6940 u80 80),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3882⟩,⟨⟨Z606,Z5441,Z606,Z606⟩,⟨Z1729,Z6292,Z1729,Z1729⟩,⟨Z2888,(R Z7157 u99 99),Z2888,Z2888⟩,(R (R (R Z4748 u12 12) u76 76) u120 120)⟩,⟨⟨(R u84 Z905 84),(R Z5591 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1954,(R Z6552 u28 28),Z1954,Z1954⟩,⟨(R u126 Z3205 126),(R Z7598 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R (R Z4841 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4999 u100 100) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1220 84),(R Z5804 u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2347 u111 111),(R (R Z6845 u28 28) u111 111),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3647⟩,⟨⟨(R Z386 u80 80),(R Z5315 u100 100),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u126 Z1545 126),(R Z6020 u111 111),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R Z2663 u99 99),Z7007,(R Z2663 u99 99),(R Z2663 u99 99)⟩,(R (R (R Z4038 u12 12) u76 76) u120 120)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5493 u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1762 u100 100),Z6400,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2954 121),(R Z7298 u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4786 u12 12) u76 76)⟩,⟨⟨(R u84 Z1000 84),(R Z5637 u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z2042,(R Z6632 u99 99),Z2042,Z2042⟩,⟨Z3323,(R Z7671 u99 99),Z3323,Z3323⟩,(R (R Z4859 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5196 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1322,(R (R Z5832 u117 117) u120 120),Z1322,Z1322⟩,⟨(R (R Z2423 u15 15) u39 39),(R Z6868 u99 99),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3716⟩,⟨⟨Z446,(R Z5387 u120 120),Z446,Z446⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z6100,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u84 Z2701 84),(R Z7065 u111 111),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R (R Z4504 u100 100) u120 120)⟩,⟨⟨(R u71 Z748 71),(R Z5515 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,Z6448,Z1831,Z1831⟩,⟨(R u57 Z3019 57),(R (R Z7448 u28 28) u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4804 u12 12) u76 76)⟩,⟨⟨(R u84 Z1016 84),(R Z5661 u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u57 Z2086 57),Z6713,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3413,(R Z7733 u28 28),Z3413,Z3413⟩,(R (R (R Z4879 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z5234 u93 93) u127 127),Z247,Z247⟩,⟨Z1375,(R (R Z5859 u117 117) u127 127),Z1375,Z1375⟩,⟨(R u57 Z2522 57),Z6896,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3833⟩,⟨⟨Z491,(R Z5422 u93 93),Z491,Z491⟩,⟨(R Z1658 u80 80),Z6216,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2825,Z7126,Z2825,Z2825⟩,(R Z4716 u117 117)⟩,⟨⟨(R u65 Z854 65),(R (R Z5562 u93 93) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1908,(R Z6506 u99 99),Z1908,Z1908⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7515 u99 99),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R (R (R Z4824 u12 12) u76 76) u93 93)⟩,⟨⟨Z1077,(R (R Z5701 u100 100) u127 127),Z1077,Z1077⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R Z6761 u111 111),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3469,(R (R Z7753 u28 28) u99 99),Z3469,Z3469⟩,(R (R (R Z4895 u12 12) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4965 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R Z5782 u127 127),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),Z6818,(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨Z3614,(R (R Z7800 u99 99) u111 111),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z324 71),(R Z5300 u120 120),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1435 84),Z5980,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2620,(R Z6972 u28 28),Z2620,Z2620⟩,Z3886⟩,⟨⟨Z629,Z5455,Z629,Z629⟩,⟨Z1737,(R (R Z6312 u28 28) u80 80),Z1737,Z1737⟩,⟨Z2897,(R Z7200 u80 80),Z2897,Z2897⟩,(R (R (R Z4770 u12 12) u76 76) u93 93)⟩,⟨⟨Z910,(R Z5613 u117 117),Z910,Z910⟩,⟨Z1965,(R Z6566 u28 28),Z1965,Z1965⟩,⟨Z3231,Z7607,Z3231,Z3231⟩,(R (R (R (R Z4846 u12 12) u76 76) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5026 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u57 Z1242 57),(R (R Z5811 u117 117) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2384 126),(R Z6849 u99 99),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3658⟩,⟨⟨(R u1 Z398 1),(R Z5323 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u23 Z1555 23),Z6030,(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨Z2667,Z7037,Z2667,Z2667⟩,(R Z4240 u117 117)⟩,⟨⟨Z684,(R Z5499 u117 117),Z684,Z684⟩,⟨Z1773,(R Z6412 u28 28),Z1773,Z1773⟩,⟨(R u121 Z2958 121),(R Z7322 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4792 u12 12) u76 76)⟩,⟨⟨(R u84 Z1004 84),(R Z5642 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2053 u8 8) u39 39),(R Z6646 u99 99),(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z3341,(R (R Z7690 u28 28) u99 99),Z3341,Z3341⟩,(R (R Z4863 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5211,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1338,(R Z5843 u117 117),Z1338,Z1338⟩,⟨Z2463,Z6884,Z2463,Z2463⟩,Z3750⟩,⟨⟨(R Z462 u12 12),(R Z5404 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6130 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2729 54),(R (R Z7072 u28 28) u80 80),(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4600⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R (R Z5521 u93 93) u100 100),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨(R Z1842 u44 44),Z6464,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u57 Z3029 57),(R (R Z7461 u80 80) u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4809 u12 12) u76 76) u117 117)⟩,⟨⟨(R u84 Z1020 84),(R Z5673 u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u121 Z2115 121),(R Z6721 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3425,(R Z7739 u28 28),Z3425,Z3425⟩,(R (R Z4883 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R Z5246 u127 127),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1385,(R Z5864 u117 117),Z1385,Z1385⟩,⟨(R u121 Z2547 121),(R Z6907 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3858⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),(R Z5426 u93 93),(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u1 Z1672 1),Z6240,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u23 Z2832 23),(R Z7131 u28 28),(R u23 Z2832 23),(R u23 Z2832 23)⟩,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨Z869,(R (R Z5569 u93 93) u120 120),Z869,Z869⟩,⟨(R Z1922 u117 117),Z6516,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u108 Z3105 108),(R Z7526 u28 28),(R u108 Z3105 108),(R u108 Z3105 108)⟩,(R (R Z4828 u12 12) u76 76)⟩,⟨⟨Z1103,(R (R (R Z5706 u100 100) u120 120) u127 127),Z1103,Z1103⟩,⟨(R u108 Z2175 108),(R Z6785 u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3489,(R (R Z7766 u28 28) u111 111),Z3489,Z3489⟩,(R (R (R Z4899 u12 12) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4933 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1114,(R Z5739 u117 117),Z1114,Z1114⟩,⟨(R Z2210 u44 44),(R Z6791 u80 80),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3564,(R Z7773 u111 111),Z3564,Z3564⟩⟩,⟨⟨Z291,(R Z5256 u100 100),Z291,Z291⟩,⟨Z1390,(R (R Z5869 u117 117) u120 120),Z1390,Z1390⟩,⟨Z2576,(R Z6925 u99 99),Z2576,Z2576⟩,Z3863⟩,⟨⟨Z538,Z5433,Z538,Z538⟩,⟨(R u65 Z1704 65),(R Z6256 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z7138 u99 99),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R u84 Z894 84),(R (R Z5577 u93 93) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1931,(R Z6536 u28 28),Z1931,Z1931⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7589 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4833 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4983,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5792 u117 117),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6832 u99 99),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3620,(R (R Z7824 u99 99) u111 111),Z3620,Z3620⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R (R Z5307 u117 117) u120 120),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5992 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2644,(R Z6993 u28 28),Z2644,Z2644⟩,(R (R Z4000 u12 12) u76 76)⟩,⟨⟨(R Z650 u93 93),Z5474,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1755,Z6352,Z1755,Z1755⟩,⟨(R u57 Z2947 57),(R Z7252 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u84 Z945 84),(R Z5621 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1975 u118 118),Z6580,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 Z3303 126),Z7632,(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5044 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u121 Z1271 121),Z5817,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2393 126),(R Z6856 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3691⟩,⟨⟨(R u65 Z424 65),(R Z5348 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1566,Z6056,Z1566,Z1566⟩,⟨Z2674,Z7054,Z2674,Z2674⟩,(R Z4300 u117 117)⟩,⟨⟨(R Z700 u80 80),(R (R Z5505 u117 117) u127 127),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1819,Z6428,Z1819,Z1819⟩,⟨(R u121 Z2963 121),(R Z7360 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R u84 Z1009 84),(R Z5648 u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6664 u111 111),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨Z3357,Z7704,Z3357,Z3357⟩,(R (R Z4868 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R Z5221 u127 127),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1360,(R (R Z5851 u120 120) u127 127),Z1360,Z1360⟩,⟨(R u108 Z2491 108),Z6889,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3759⟩,⟨⟨Z484,(R Z5409 u120 120),Z484,Z484⟩,⟨Z1643,Z6172,Z1643,Z1643⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7096,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R Z4684 u120 120)⟩,⟨⟨(R u1 Z814 1),(R (R Z5550 u93 93) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,Z6488,Z1888,Z1888⟩,⟨(R u121 Z3046 121),(R (R Z7472 u80 80) u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R (R Z4815 u12 12) u76 76) u93 93)⟩,⟨⟨(R u23 Z1027 23),(R Z5693 u100 100),(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R u121 Z2125 121),Z6739,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3443,(R (R Z7745 u28 28) u111 111),Z3443,Z3443⟩,(R (R (R Z4888 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4944,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1125 u118 118),(R Z5750 u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2241 u99 99) u111 111),Z6806,(R (R Z2241 u99 99) u111 111),(R (R Z2241 u99 99) u111 111)⟩,⟨Z3572,(R Z7780 u99 99),Z3572,Z3572⟩⟩,⟨⟨Z295,(R Z5265 u120 120),Z295,Z295⟩,⟨Z1421,Z5956,Z1421,Z1421⟩,⟨(R Z2607 u118 118),(R (R Z6936 u28 28) u80 80),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3875⟩,⟨⟨(R Z544 u76 76),Z5437,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1723,Z6276,Z1723,Z1723⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z7144,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u84 Z902 84),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u54 Z1940 54),(R (R Z6544 u28 28) u99 99),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u126 Z3200 126),(R (R Z7594 u28 28) u111 111),(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R (R Z4837 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4994 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1191 23),(R Z5801 u127 127),(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨(R Z2344 u111 111),(R (R Z6841 u28 28) u99 99),(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3642,Z7848,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5311 u120 120) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1541 126),(R Z6004 u99 99),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2660 u99 99),(R (R Z6998 u28 28) u111 111),(R Z2660 u99 99),(R Z2660 u99 99)⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨Z654,(R Z5480 u127 127),Z654,Z654⟩,⟨(R Z1759 u100 100),(R Z6364 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2951 121),(R Z7293 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R (R Z4781 u12 12) u76 76) u120 120)⟩,⟨⟨(R u84 Z997 84),Z5630,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2019 71),Z6600,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,(R Z7647 u28 28),Z3318,Z3318⟩,(R (R (R Z4856 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5052 u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5828 u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2404,(R Z6864 u99 99),Z2404,Z2404⟩,Z3708⟩,⟨⟨(R u65 Z431 65),(R (R Z5360 u100 100) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z6068,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2683,Z7059,Z2683,Z2683⟩,Z4452⟩,⟨⟨(R Z704 u80 80),(R Z5512 u93 93),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1825,Z6442,Z1825,Z1825⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7445 u28 28) u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4801 u12 12) u76 76) u100 100)⟩,⟨⟨(R u84 Z1013 84),(R Z5652 u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z2081 u100 100) u120 120),Z6682,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨Z3375,(R Z7716 u99 99),Z3375,Z3375⟩,(R (R (R Z4875 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5229 u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1372,(R Z5856 u127 127),Z1372,Z1372⟩,⟨(R u57 Z2509 57),Z6893,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3789⟩,⟨⟨(R Z488 u76 76),(R Z5417 u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1655 u80 80),(R Z6194 u28 28),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7108 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4704⟩,⟨⟨(R u65 Z845 65),(R (R Z5556 u93 93) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1898,Z6500,Z1898,Z1898⟩,⟨(R u121 Z3059 121),(R Z7502 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4820 u12 12) u76 76) u93 93)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5698 u100 100) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6748,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3454,(R (R Z7749 u28 28) u99 99),Z3454,Z3454⟩,(R (R Z4892 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4953,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5771 u120 120),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u108 Z2280 108),Z6812,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3593,(R Z7794 u111 111),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z319 71),Z5292,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1429 84),(R Z5972 u80 80),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2612 u118 118),(R Z6949 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3883⟩,⟨⟨Z609,(R Z5449 u100 100),Z609,Z609⟩,⟨Z1734,(R Z6300 u80 80),Z1734,Z1734⟩,⟨(R u54 Z2890 54),(R Z7170 u111 111),(R u54 Z2890 54),(R u54 Z2890 54)⟩,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u84 Z906 84),(R (R Z5597 u100 100) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1957,(R (R Z6560 u28 28) u111 111),Z1957,Z1957⟩,⟨(R u126 Z3206 126),Z7603,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R (R Z4842 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5014,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1225 84),(R Z5807 u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u126 Z2377 126),(R Z6846 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3651⟩,⟨⟨Z387,Z5316,Z387,Z387⟩,⟨(R u126 Z1546 126),Z6022,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2664 u99 99),Z7014,(R Z2664 u99 99),(R Z2664 u99 99)⟩,(R (R (R Z4048 u12 12) u76 76) u127 127)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5495 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1763,Z6404,Z1763,Z1763⟩,⟨(R u121 Z2955 121),(R (R Z7300 u80 80) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4787 u12 12) u76 76) u100 100)⟩,⟨⟨(R u84 Z1001 84),(R Z5639 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2044,(R Z6634 u99 99),Z2044,Z2044⟩,⟨Z3325,(R Z7672 u99 99),Z3325,Z3325⟩,(R (R Z4860 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,(R Z5205 u120 120),Z87,Z87⟩,⟨Z1328,(R (R Z5834 u117 117) u127 127),Z1328,Z1328⟩,⟨(R (R Z2425 u15 15) u39 39),(R Z6875 u111 111),(R (R Z2425 u15 15) u39 39),(R (R Z2425 u15 15) u39 39)⟩,Z3719⟩,⟨⟨Z457,Z5395,Z457,Z457⟩,⟨Z1606,Z6108,Z1606,Z1606⟩,⟨(R u84 Z2707 84),Z7066,(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R Z4508 u100 100)⟩,⟨⟨(R (R Z754 u80 80) u111 111),(R Z5516 u93 93),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨Z1834,Z6452,Z1834,Z1834⟩,⟨(R u57 Z3020 57),(R (R (R Z7450 u28 28) u80 80) u111 111),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R u84 Z1017 84),(R Z5667 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u57 Z2089 57),Z6717,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3415,(R (R Z7734 u28 28) u99 99),Z3415,Z3415⟩,(R (R (R Z4880 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨Z267,Z5241,Z267,Z267⟩,⟨Z1376,(R Z5860 u120 120),Z1376,Z1376⟩,⟨(R u121 Z2535 121),(R Z6898 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3837⟩,⟨⟨(R Z492 u76 76),(R Z5423 u93 93),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1659,(R Z6224 u111 111),Z1659,Z1659⟩,⟨Z2826,(R Z7128 u28 28),Z2826,Z2826⟩,(R Z4724 u120 120)⟩,⟨⟨(R u65 Z856 65),(R (R Z5563 u93 93) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,(R Z6508 u99 99),Z1919,Z1919⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7522 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R (R (R Z4825 u12 12) u76 76) u93 93) u127 127)⟩,⟨⟨Z1079,(R (R (R Z5702 u100 100) u117 117) u120 120),Z1079,Z1079⟩,⟨(R u108 Z2164 108),(R Z6764 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3470,(R Z7754 u28 28),Z3470,Z3470⟩,(R (R Z4896 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4966 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R (R Z5783 u117 117) u120 120),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6819 u28 28),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3615,(R Z7801 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z326 71),(R Z5302 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1438 84),Z5984,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2623,(R Z6975 u99 99),Z2623,Z2623⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z638,Z5456,Z638,Z638⟩,⟨Z1738,(R Z6316 u80 80),Z1738,Z1738⟩,⟨(R u57 Z2939 57),(R Z7217 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4772 u12 12) u76 76) u100 100)⟩,⟨⟨Z915,(R Z5614 u120 120),Z915,Z915⟩,⟨Z1968,(R Z6568 u28 28),Z1968,Z1968⟩,⟨(R (R Z3232 u61 61) u64 64),Z7610,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R (R Z4847 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5027,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1245 57),(R Z5812 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u126 Z2386 126),Z6851,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3661⟩,⟨⟨(R u65 Z415 65),(R (R Z5336 u93 93) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1557,Z6032,Z1557,Z1557⟩,⟨Z2668,(R Z7043 u28 28),Z2668,Z2668⟩,(R Z4244 u120 120)⟩,⟨⟨Z686,(R Z5500 u120 120),Z686,Z686⟩,⟨(R (R Z1787 u3 3) u39 39),Z6416,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u121 Z2959 121),(R Z7354 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4793 u12 12) u76 76)⟩,⟨⟨(R u84 Z1005 84),(R Z5643 u117 117),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z6648 u99 99),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z3351,(R Z7692 u28 28),Z3351,Z3351⟩,(R (R (R Z4864 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨Z141,Z5216,Z141,Z141⟩,⟨Z1339,(R Z5844 u120 120),Z1339,Z1339⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6885,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3752⟩,⟨⟨Z472,(R Z5405 u120 120),Z472,Z472⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6132 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2735,(R Z7073 u80 80),Z2735,Z2735⟩,Z4632⟩,⟨⟨(R (R Z782 u8 8) u15 15),(R (R (R Z5531 u93 93) u100 100) u127 127),(R (R Z782 u8 8) u15 15),(R (R Z782 u8 8) u15 15)⟩,⟨(R Z1843 u44 44),(R Z6468 u99 99),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u57 Z3030 57),(R Z7466 u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4810 u12 12) u76 76) u120 120)⟩,⟨⟨(R u84 Z1021 84),(R (R Z5679 u100 100) u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u121 Z2117 121),Z6731,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3427,(R Z7740 u28 28),Z3427,Z3427⟩,(R (R Z4884 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u8 8),(R Z5249 u100 100),(R (R Z271 u5 5) u8 8),(R (R Z271 u5 5) u8 8)⟩,⟨Z1386,(R (R Z5865 u117 117) u127 127),Z1386,Z1386⟩,⟨(R u121 Z2548 121),Z6918,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3859⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z5427 u93 93) u117 117),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨(R u65 Z1692 65),Z6244,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u23 Z2834 23),(R Z7132 u28 28),(R u23 Z2834 23),(R u23 Z2834 23)⟩,(R (R (R Z4737 u12 12) u76 76) u93 93)⟩,⟨⟨Z882,(R (R Z5571 u93 93) u127 127),Z882,Z882⟩,⟨(R Z1923 u117 117),(R Z6524 u111 111),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u108 Z3114 108),(R Z7568 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩,(R (R Z4829 u12 12) u76 76)⟩,⟨⟨Z1104,Z5717,Z1104,Z1104⟩,⟨(R u108 Z2177 108),(R (R Z6786 u80 80) u99 99),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3495,(R (R Z7767 u28 28) u111 111),Z3495,Z3495⟩,(R (R (R Z4901 u12 12) u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4934 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1116,(R Z5740 u120 120),Z1116,Z1116⟩,⟨(R Z2212 u44 44),Z6794,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3566,Z7774,Z3566,Z3566⟩⟩,⟨⟨Z292,Z5261,Z292,Z292⟩,⟨Z1391,(R (R (R Z5870 u117 117) u120 120) u127 127),Z1391,Z1391⟩,⟨Z2589,Z6926,Z2589,Z2589⟩,Z3864⟩,⟨⟨(R Z540 u76 76),Z5434,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1706 u99 99),Z6260,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z7140,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨Z897,(R (R Z5578 u93 93) u120 120),Z897,Z897⟩,⟨(R u54 Z1934 54),(R Z6538 u28 28),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u126 Z3195 126),(R (R Z7590 u28 28) u99 99),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R (R Z4834 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4989,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R Z5795 u127 127),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6834,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3632,(R Z7825 u99 99),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z361 71),(R Z5308 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5996,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2646,(R (R Z6994 u28 28) u99 99),Z2646,Z2646⟩,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩,⟨⟨(R Z651 u93 93),Z5476,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1756,Z6356,Z1756,Z1756⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7255 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u84 Z947 84),(R Z5622 u120 120),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1976 u118 118),Z6584,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u126 Z3306 126),(R Z7633 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R Z4853 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5048 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u121 Z1276 121),(R Z5819 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2394 126),Z6858,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3692⟩,⟨⟨(R u65 Z427 65),Z5350,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u23 Z1568 23),Z6060,(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2677,Z7055,Z2677,Z2677⟩,Z4352⟩,⟨⟨(R Z701 u80 80),(R Z5508 u127 127),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1821,Z6430,Z1821,Z1821⟩,⟨(R u121 Z2964 121),(R (R Z7401 u28 28) u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R (R Z4798 u12 12) u76 76) u127 127)⟩,⟨⟨(R u84 Z1010 84),(R (R Z5649 u117 117) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z2078 u100 100),Z6666,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3359,(R Z7705 u99 99),Z3359,Z3359⟩,(R (R Z4869 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z5222 u93 93),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1363 u28 28),(R Z5853 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2497 108),Z6890,(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3762⟩,⟨⟨Z485,(R (R Z5412 u117 117) u120 120),Z485,Z485⟩,⟨Z1650,Z6184,Z1650,Z1650⟩,⟨(R u62 (R u54 Z2783 54) 62),(R Z7097 u28 28),(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,Z4688⟩,⟨⟨(R u1 Z817 1),(R Z5551 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1893 u5 5) u39 39),Z6492,(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨(R u121 Z3047 121),(R Z7481 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R (R Z4816 u12 12) u76 76) u93 93)⟩,⟨⟨Z1032,(R (R Z5694 u100 100) u117 117),Z1032,Z1032⟩,⟨(R u121 Z2126 121),(R Z6741 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3445,(R Z7746 u28 28),Z3445,Z3445⟩,(R (R Z4889 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4949 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1126 u118 118),(R (R Z5751 u120 120) u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 Z2269 108),(R Z6808 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3575,(R Z7781 u99 99),Z3575,Z3575⟩⟩,⟨⟨Z296,Z5266,Z296,Z296⟩,⟨(R u84 Z1422 84),Z5960,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2608 u118 118),(R Z6937 u80 80),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3880⟩,⟨⟨Z545,Z5438,Z545,Z545⟩,⟨Z1724,(R Z6284 u111 111),Z1724,Z1724⟩,⟨(R u54 Z2882 54),(R Z7153 u99 99),(R u54 Z2882 54),(R u54 Z2882 54)⟩,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u84 Z903 84),(R (R Z5586 u93 93) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1951,(R Z6548 u28 28),Z1951,Z1951⟩,⟨(R u126 Z3202 126),(R Z7595 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R (R (R Z4838 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4995 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1197,Z5802,Z1197,Z1197⟩,⟨(R Z2345 u111 111),(R Z6842 u28 28),(R Z2345 u111 111),(R Z2345 u111 111)⟩,Z3644⟩,⟨⟨(R u71 Z367 71),(R Z5313 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u126 Z1542 126),Z6008,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2661,(R Z6999 u28 28),Z2661,Z2661⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨Z657,Z5483,Z657,Z657⟩,⟨(R Z1760 u100 100),Z6368,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2952 121),(R Z7294 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4784 u12 12) u76 76)⟩,⟨⟨(R u84 Z998 84),(R Z5631 u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2030,(R Z6602 u99 99),Z2030,Z2030⟩,⟨Z3319,(R Z7650 u28 28),Z3319,Z3319⟩,(R (R Z4857 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5054 u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5829 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2407,(R (R Z6866 u99 99) u111 111),Z2407,Z2407⟩,Z3713⟩,⟨⟨Z436,(R Z5361 u100 100),Z436,Z436⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z6092 u111 111),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2694,(R Z7061 u99 99),Z2694,Z2694⟩,Z4464⟩,⟨⟨(R u71 Z742 71),(R Z5513 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1828,Z6444,Z1828,Z1828⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R (R Z7446 u28 28) u80 80) u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4802 u12 12) u76 76)⟩,⟨⟨(R u84 Z1014 84),(R Z5654 u100 100),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z6708 u111 111),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3376,(R Z7717 u99 99),Z3376,Z3376⟩,(R (R Z4876 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5231 u93 93) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1373,(R (R Z5857 u117 117) u120 120),Z1373,Z1373⟩,⟨(R u57 Z2518 57),(R Z6894 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3823⟩,⟨⟨(R Z489 u76 76),(R (R Z5419 u93 93) u100 100),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1656 u80 80),Z6200,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7118 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4708 u127 127)⟩,⟨⟨(R u65 Z847 65),(R (R Z5558 u93 93) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1899,Z6502,Z1899,Z1899⟩,⟨(R u121 Z3060 121),(R Z7505 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R Z5699 u100 100) u120 120),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6754 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3456,(R (R (R Z7751 u28 28) u99 99) u111 111),Z3456,Z3456⟩,(R (R (R Z4893 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4962 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z5779 u117 117),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u108 (R Z2289 u100 100) 108),Z6813,(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3596,Z7796,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z320 71),(R Z5295 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1431 84),Z5976,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2613,(R Z6952 u99 99),Z2613,Z2613⟩,Z3884⟩,⟨⟨Z618,(R (R Z5451 u100 100) u120 120),Z618,Z618⟩,⟨Z1735,(R Z6304 u80 80),Z1735,Z1735⟩,⟨(R u54 Z2891 54),Z7172,(R u54 Z2891 54),(R u54 Z2891 54)⟩,(R (R (R Z4750 u12 12) u76 76) u127 127)⟩,⟨⟨Z908,Z5606,Z908,Z908⟩,⟨Z1961,(R Z6562 u28 28),Z1961,Z1961⟩,⟨(R u126 Z3209 126),Z7604,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R (R Z4843 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5019,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5808 u120 120),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u126 Z2380 126),(R Z6847 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3653⟩,⟨⟨(R u1 Z389 1),Z5319,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1553,Z6024,Z1553,Z1553⟩,⟨(R Z2665 u99 99),(R Z7017 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4060⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5496 u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1764 u100 100),Z6408,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2956 121),(R Z7301 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4790 u12 12) u76 76)⟩,⟨⟨(R u84 Z1002 84),(R Z5640 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2047,(R Z6636 u99 99),Z2047,Z2047⟩,⟨Z3333,(R Z7688 u28 28),Z3333,Z3333⟩,(R (R Z4861 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5208 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1336,(R (R Z5836 u120 120) u127 127),Z1336,Z1336⟩,⟨(R (R Z2426 u15 15) u39 39),Z6876,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,Z3733⟩,⟨⟨Z459,(R Z5400 u120 120),Z459,Z459⟩,⟨Z1614,Z6120,Z1614,Z1614⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7068 u80 80),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R Z4540 u117 117)⟩,⟨⟨Z774,(R (R Z5517 u93 93) u117 117),Z774,Z774⟩,⟨Z1837,(R Z6456 u28 28),Z1837,Z1837⟩,⟨(R u57 Z3021 57),(R (R Z7451 u28 28) u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R u84 Z1018 84),(R (R Z5669 u100 100) u120 120),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u57 Z2095 57),Z6719,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3422,(R Z7736 u28 28),Z3422,Z3422⟩,(R (R Z4881 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z5243 u117 117),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1379,(R (R Z5861 u120 120) u127 127),Z1379,Z1379⟩,⟨(R u121 Z2541 121),Z6899,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3840⟩,⟨⟨Z493,(R Z5424 u93 93),Z493,Z493⟩,⟨(R u1 Z1663 1),Z6232,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2827,(R Z7129 u28 28),Z2827,Z2827⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z859,(R (R Z5565 u93 93) u127 127),Z859,Z859⟩,⟨(R Z1920 u117 117),Z6512,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7523 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R (R (R Z4826 u12 12) u76 76) u100 100)⟩,⟨⟨Z1082,(R (R (R Z5704 u100 100) u117 117) u127 127),Z1082,Z1082⟩,⟨(R u108 Z2166 108),(R Z6769 u28 28),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3471,(R (R Z7760 u28 28) u111 111),Z3471,Z3471⟩,(R (R (R Z4897 u12 12) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4976 u93 93) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R (R Z5785 u117 117) u127 127),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6828,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨Z3616,(R Z7809 u111 111),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z327 71),(R Z5303 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1443 u76 76),Z5986,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2632,(R Z6982 u28 28),Z2632,Z2632⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨(R Z646 u93 93),(R Z5460 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1743,(R Z6328 u80 80),Z1743,Z1743⟩,⟨(R u57 Z2940 57),(R Z7248 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z917,Z5615,Z917,Z917⟩,⟨(R Z1971 u118 118),Z6570,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7613 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5029,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1248 57),(R (R Z5813 u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2388 126),(R Z6853 u111 111),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3663⟩,⟨⟨(R u65 Z418 65),(R (R Z5337 u93 93) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u23 Z1558 23),Z6036,(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨Z2669,Z7044,Z2669,Z2669⟩,Z4248⟩,⟨⟨Z695,(R Z5502 u127 127),Z695,Z695⟩,⟨(R (R Z1788 u3 3) u39 39),Z6420,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u121 Z2960 121),(R (R Z7355 u28 28) u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨(R u84 Z1006 84),(R Z5644 u120 120),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z2055 u8 8) u39 39),(R Z6650 u99 99),(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z3352,(R Z7695 u28 28),Z3352,Z3352⟩,(R (R (R Z4865 u12 12) u76 76) u120 120)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),Z5217,(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1340,(R Z5846 u127 127),Z1340,Z1340⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6886 u80 80),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3753⟩,⟨⟨Z473,Z5406,Z473,Z473⟩,⟨Z1634,Z6136,Z1634,Z1634⟩,⟨(R u62 (R u54 Z2774 54) 62),(R (R Z7075 u80 80) u99 99),(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩,(R Z4636 u117 117)⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),(R Z5534 u93 93),(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨(R Z1844 u44 44),Z6472,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u57 Z3031 57),(R (R Z7468 u80 80) u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4812 u12 12) u76 76) u127 127)⟩,⟨⟨(R u84 Z1022 84),(R Z5680 u100 100),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u121 Z2119 121),Z6732,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3428,(R (R Z7741 u28 28) u99 99),Z3428,Z3428⟩,(R (R (R Z4885 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨Z287,(R Z5252 u100 100),Z287,Z287⟩,⟨Z1387,(R Z5866 u120 120),Z1387,Z1387⟩,⟨(R Z2556 u117 117),Z6919,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3860⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z5428 u93 93) u120 120),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u65 Z1694 65),Z6248,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2836,(R (R Z7134 u28 28) u111 111),Z2836,Z2836⟩,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R Z887 u20 20),(R (R Z5573 u93 93) u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1924,Z6528,Z1924,Z1924⟩,⟨(R u108 Z3116 108),Z7577,(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R (R Z4830 u12 12) u76 76)⟩,⟨⟨Z1105,(R Z5731 u127 127),Z1105,Z1105⟩,⟨Z2187,(R Z6787 u80 80),Z2187,Z2187⟩,⟨Z3503,(R Z7768 u28 28),Z3503,Z3503⟩,(R (R (R (R Z4902 u12 12) u76 76) u120 120) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24431 ok24431)
