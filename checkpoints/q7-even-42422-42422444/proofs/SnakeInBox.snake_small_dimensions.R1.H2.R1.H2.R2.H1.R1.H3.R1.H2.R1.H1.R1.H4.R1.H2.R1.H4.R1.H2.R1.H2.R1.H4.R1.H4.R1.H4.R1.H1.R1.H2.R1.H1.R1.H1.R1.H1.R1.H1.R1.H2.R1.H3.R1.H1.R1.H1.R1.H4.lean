import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s26876 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 774704904660156444) (lf 155653) (lf 155653)) (node (lf 33538124898341) (lf 9150539925943575281722) (lf 33538124898341) (lf 33538124898341)) (node (lf 121510599237781) (lf 138004682096702) (lf 121510599237781) (lf 121510599237781)) (node (lf 3309863) (lf 1044949476047454278) (lf 3309863) (lf 3309863))) (node (node (lf 385041) (lf 819747498272145448) (lf 385041) (lf 385041)) (node (lf 33538661720085) (lf 1117009263874326612) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232909938719) (lf 1044942874816839688) (lf 52232909938719) (lf 52232909938719)) (lf 3441003)) (node (node (lf 12483526811) (lf 9150548925446248644652) (lf 12483526811) (lf 12483526811)) (node (lf 516145) (lf 1130484879457419272) (lf 516145) (lf 516145)) (node (lf 7449960495) (lf 8191327227616722354196) (lf 7449960495) (lf 7449960495)) (lf 131948912345099)) (node (node (lf 99517413531813) (lf 98963160875060) (lf 99517413531813) (lf 99517413531813)) (node (lf 44535388872717) (lf 1130511268944838682) (lf 44535388872717) (lf 44535388872717)) (node (lf 2039929) (lf 7453250308979743342630) (lf 2039929) (lf 2039929)) (lf 136351656640566))) (node (node (node (lf 1409359877) (lf 7527109337371195686940) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577741) (lf 1080966172667330618) (lf 130304007577741) (lf 130304007577741)) (node (lf 119311441748167) (lf 138004280311896) (lf 119311441748167) (lf 119311441748167)) (lf 3473723)) (node (node (lf 5570256915) (lf 1116985074618499112) (lf 5570256915) (lf 5570256915)) (node (lf 135252212498582) (lf 1080981565830103126) (lf 135252212498582) (lf 135252212498582)) (node (lf 123710025179345) (lf 6493920523659648335884) (lf 123710025179345) (lf 123710025179345)) (lf 3375481)) (node (node (lf 86322065875085) (lf 1116987273641771052) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161600707) (lf 1130534357481406472) (lf 14161600707) (lf 14161600707)) (node (lf 1085498367919587536) (lf 972859988790198294) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 98967321215016)) (node (node (lf 100066833784994) (lf 918834385582129206) (lf 100066833784994) (lf 100066833784994)) (node (lf 8707800064226900869260) (lf 1130534359092019232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7986864191) (lf 972870983906476074) (lf 7986864191) (lf 7986864191)) (lf 13691043916))) (node (node (node (lf 13221666949) (lf 963856088875843612) (lf 13221666949) (lf 13221666949)) (node (lf 1450033) (lf 1008918473562914892) (lf 1450033) (lf 1450033)) (node (lf 8120901719) (lf 5903651732698609958920) (lf 8120901719) (lf 8120901719)) (lf 3424597)) (node (node (lf 117110136283283) (lf 819749696221659180) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638576115755) (lf 131948912394330) (lf 34638576115755) (lf 34638576115755)) (node (lf 1603345245797105732) (lf 720652910354235404) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3383707)) (node (node (lf 1318945) (lf 918833286875807796) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 1130517865075179532) (lf 1630279) (lf 1630279)) (node (lf 2056439) (lf 882793492458749984) (lf 2056439) (lf 2056439)) (lf 112161729380396)) (node (node (lf 92919941079177) (lf 963870382527004726) (lf 92919941079177) (lf 92919941079177)) (node (lf 6510223437) (lf 1130522264866586662) (lf 6510223437) (lf 6510223437)) (node (lf 3211529) (lf 972885277557686334) (lf 3211529) (lf 3211529)) (lf 14362165334))) (node (node (node (lf 221195) (lf 85769021341724) (lf 221195) (lf 221195)) (node (lf 12282405043) (lf 116554944168020) (lf 12282405043) (lf 12282405043)) (node (lf 50033349713947) (lf 7969786148149640167432) (lf 50033349713947) (lf 50033349713947)) (lf 3408225)) (node (node (lf 118209782145171) (lf 918828888023990316) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094124061) (lf 131948912394342) (lf 4094124061) (lf 4094124061)) (node (lf 61030076604459) (lf 7674539170375017906196) (lf 61030076604459) (lf 61030076604459)) (lf 98963160465419)) (node (node (lf 12013854883) (lf 8855401024664405458996) (lf 12013854883) (lf 12013854883)) (node (lf 1477229061658427400) (lf 1130491477466808342) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 2007221) (lf 8781650066171335786528) (lf 2007221) (lf 2007221)) (lf 123157382692916)) (node (node (lf 58827831877675) (lf 1116992771199893558) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107603027) (lf 1103489672657010736) (lf 6107603027) (lf 6107603027)) (node (lf 3162391) (lf 1071978764487606334) (lf 3162391) (lf 3162391)) (lf 16107044964)))) (node (node (node (node (lf 548883) (lf 6862999529118679597084) (lf 548883) (lf 548883)) (node (lf 26941055082509) (lf 102261427224634) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834406036) (lf 1130517868967493702) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3375405) (lf 1044957172628963398) (lf 3375405) (lf 3375405))) (node (node (lf 3288473613) (lf 918826690074476584) (lf 3288473613) (lf 3288473613)) (node (lf 134152566751380) (lf 117654455795798) (lf 134152566751380) (lf 134152566751380)) (node (lf 15101321431) (lf 1044943974328483848) (lf 15101321431) (lf 15101321431)) (lf 3285391)) (node (node (lf 18143888236565) (lf 94565114265644) (lf 18143888236565) (lf 18143888236565)) (node (lf 499745) (lf 1130493675550572552) (lf 499745) (lf 499745)) (node (lf 62129856716849) (lf 6272640665065582018582) (lf 62129856716849) (lf 62129856716849)) (lf 98966515908636)) (node (node (lf 810742502202319010) (lf 9150666023434607001652) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1495239061920055308) (lf 1130525562596212762) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 136905708437720) (lf 7969786164642314584102) (lf 136905708437720) (lf 136905708437720)) (lf 12482986042))) (node (node (node (lf 2483134469) (lf 8264979100320919928860) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693907596) (lf 9150666026733141884986) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061571270) (lf 130857453920366) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522881)) (node (node (lf 14161191059) (lf 6862999537914772619308) (lf 14161191059) (lf 14161191059)) (node (lf 8120623157) (lf 1117010363385987158) (lf 8120623157) (lf 8120623157)) (node (lf 123709890896033) (lf 7674512144379207122956) (lf 123709890896033) (lf 123709890896033)) (lf 3473785)) (node (node (lf 121506572181645) (lf 819754094268170292) (lf 121506572181645) (lf 121506572181645)) (node (lf 8338874188302428700867) (lf 1130488178260787212) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 974965) (lf 7674737329858134196246) (lf 974965) (lf 974965)) (lf 116559507521576)) (node (node (lf 12215181474) (lf 918834386655871030) (lf 12215181474) (lf 12215181474)) (node (lf 1712331) (lf 1130512369127571492) (lf 1712331) (lf 1712331)) (node (lf 210014640652350) (lf 882802288551772208) (lf 210014640652350) (lf 210014640652350)) (lf 117661971955796))) (node (node (node (lf 188423) (lf 85768618590236) (lf 188423) (lf 188423)) (node (lf 91882494582086001678942224) (lf 112157300392012) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8120967257) (lf 6493992579054663139336) (lf 8120967257) (lf 8120967257)) (lf 3359063)) (node (node (lf 117110136283269) (lf 819749697295401004) (lf 117110136283269) (lf 117110136283269)) (node (lf 11584834534455804051498) (lf 123152416669792) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 61029808365607) (lf 7231862344203410636812) (lf 61029808365607) (lf 61029808365607)) (lf 3506559)) (node (node (lf 15033704604) (lf 954862083089530932) (lf 15033704604) (lf 15033704604)) (node (lf 5436399685) (lf 1103512759985618956) (lf 5436399685) (lf 5436399685)) (node (lf 2056403) (lf 999887084515213344) (lf 2056403) (lf 2056403)) (lf 123156845821996)) (node (node (lf 128104447402121) (lf 9150548930943806783542) (lf 128104447402121) (lf 128104447402121)) (node (lf 7584096337) (lf 1130500274902138922) (lf 7584096337) (lf 7584096337)) (node (lf 3195149) (lf 936857579513495614) (lf 3195149) (lf 3195149)) (lf 819290))) (node (node (node (lf 42334217805837) (lf 6641602578033813061672) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550856883) (lf 1117009263874228308) (lf 12550856883) (lf 12550856883)) (node (lf 1558295504352788506) (lf 882780298319216648) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375461)) (node (node (lf 14362787991) (lf 9150503889449974857772) (lf 14362787991) (lf 14362787991)) (node (lf 4094074925) (lf 137997837049864) (lf 4094074925) (lf 4094074925)) (node (lf 1630363545428901930) (lf 7969714097152671875092) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 102261695397895)) (node (node (lf 8338730055520019054755) (lf 98962892341300) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979623499) (lf 137998776123414) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121147479) (lf 7305703376888051138596) (lf 8121147479) (lf 8121147479)) (lf 131953475846196)) (node (node (lf 90068884532267570048622602) (lf 1080963973644107830) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14295916691) (lf 1130525564072607792) (lf 14295916691) (lf 14295916691)) (node (lf 3195163) (lf 8191246189211708604484) (lf 3195163) (lf 3195163)) (lf 16643981414)))) (node (node (node (node (lf 1335429) (lf 8264952078723155656732) (lf 1335429) (lf 1335429)) (node (lf 11068316686594672459788) (lf 1008908577824047162) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1761367) (lf 1130517869235929162) (lf 1761367) (lf 1761367)) (node (lf 3522861) (lf 1044953874765119568) (lf 3522861) (lf 3522861))) (node (node (lf 5435957257) (lf 963862685274521640) (lf 5435957257) (lf 5435957257)) (node (lf 4228309031) (lf 1117010363385856086) (lf 4228309031) (lf 4228309031)) (node (lf 53332690018337) (lf 1044949471886704648) (lf 53332690018337) (lf 53332690018337)) (lf 3457393)) (node (node (lf 18143888187405) (lf 1008900881376870444) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 137997836599304) (lf 5033746499) (lf 5033746499)) (node (lf 202317723467824) (lf 8191102048734865047574) (lf 202317723467824) (lf 202317723467824)) (lf 117658213859356)) (node (node (lf 810742502202318980) (lf 837769592289312822) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 121509793849485) (lf 1130496975696117792) (lf 121509793849485) (lf 121509793849485)) (node (lf 958525) (lf 909818389160509478) (lf 958525) (lf 958525)) (lf 12483117114))) (node (node (node (lf 9463472261) (lf 918820093004709916) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 963882476483821644) (lf 3288719399) (lf 3288719399)) (node (lf 9076798002144061472918) (lf 5903588682303826657288) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490121)) (node (node (lf 12013756563) (lf 810742496966901804) (lf 12013756563) (lf 12013756563)) (node (lf 434217) (lf 123152416637018) (lf 434217) (lf 434217)) (node (lf 1013431976714698912) (lf 8781316788803793485836) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3375485)) (node (node (lf 990879889489035404) (lf 9150404814656219037748) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 6778691653) (lf 1130494775330652172) (lf 6778691653) (lf 6778691653)) (node (lf 811091) (lf 7969714100451206758426) (lf 811091) (lf 811091)) (lf 11275108392)) (node (node (lf 3288670247) (lf 8265096208204882935862) (lf 3288670247) (lf 3288670247)) (node (lf 1663175) (lf 1130534359360454692) (lf 1663175) (lf 1663175)) (node (lf 3227907) (lf 7305793455477668479024) (lf 3227907) (lf 3227907)) (lf 14227914836))) (node (node (node (lf 2751602697) (lf 1008892085149630492) (lf 2751602697) (lf 2751602697)) (node (lf 16107577516) (lf 1117004865827848268) (lf 16107577516) (lf 16107577516)) (node (lf 136904298930389) (lf 7231871349203642138632) (lf 136904298930389) (lf 136904298930389)) (lf 3359067)) (node (node (lf 954862087049461892) (lf 8264979109117012951084) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 102816351084699) (lf 1080987063388258400) (lf 102816351084699) (lf 102816351084699)) (node (lf 13208400242012121219110) (lf 882782497342472204) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 837755296490422283)) (node (node (lf 2617548835) (lf 954862084163272756) (lf 2617548835) (lf 2617548835)) (node (lf 5436399625) (lf 1130494775867523092) (lf 5436399625) (lf 5436399625)) (node (lf 9224480056518695862450) (lf 8191237162221244547104) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 131952938975276)) (node (node (lf 128104984289417) (lf 1080963973643976758) (lf 128104984289417) (lf 128104984289417)) (node (lf 12396716473473078755344) (lf 1130512369530224682) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 3211535) (lf 1071965570347876414) (lf 3211535) (lf 3211535)) (lf 16643981402))) (node (node (node (lf 95118293049477) (lf 6715425583125804515368) (lf 95118293049477) (lf 95118293049477)) (node (lf 12550824083) (lf 8855446078252865290324) (lf 12550824083) (lf 12550824083)) (node (lf 14832804045) (lf 972852292208803848) (lf 14832804045) (lf 14832804045)) (lf 3506533)) (node (node (lf 50031738724379) (lf 954857685714108460) (lf 50031738724379) (lf 50031738724379)) (node (lf 516155) (lf 138000118751274) (lf 516155) (lf 516155)) (node (lf 15906480301) (lf 882786895388983316) (lf 15906480301) (lf 15906480301)) (lf 116554944118795)) (node (node (lf 55528894308389) (lf 1008905279289163828) (lf 55528894308389) (lf 55528894308389)) (node (lf 12175328519691929477130) (lf 1130525562327777302) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 974903) (lf 936838887815757860) (lf 974903) (lf 974903)) (lf 116560447045686)) (node (node (lf 11544125602) (lf 918836584605384762) (lf 11544125602) (lf 11544125602)) (node (lf 48933972254741) (lf 138001997414462) (lf 48933972254741) (lf 48933972254741)) (node (lf 3490077) (lf 8191291225207982391364) (lf 3490077) (lf 3490077)) (lf 6346436651858344083484)))) (node (node (node (node (lf 1597603) (lf 8855247889082935050268) (lf 1597603) (lf 1597603)) (node (lf 130303739125925) (lf 102261695742010) (lf 130303739125925) (lf 130303739125925)) (node (lf 52232641372183) (lf 1130525566220091472) (lf 52232641372183) (lf 52232641372183)) (lf 3522869)) (node (node (lf 1543675923) (lf 1116985074618417192) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 8855446079352376918102) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457315872) (lf 5682263784414951669772) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3391859)) (node (node (lf 10478020865789331144716) (lf 94565114347564) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13624713411) (lf 1130517864806744072) (lf 13624713411) (lf 13624713411)) (node (lf 132507057856721) (lf 7969786155846221561878) (lf 132507057856721) (lf 132507057856721)) (lf 10469851164)) (node (node (lf 88859811084653856798556166) (lf 8855274924974350483510) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306155323533) (lf 1130514567882424352) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007261) (lf 7969876236634862157862) (lf 2007261) (lf 2007261)) (lf 117661435084876))) (node (node (node (lf 10000375941) (lf 954848889621086236) (lf 10000375941) (lf 10000375941)) (node (lf 7449468971) (lf 112157031874636) (lf 7449468971) (lf 7449468971)) (node (lf 5973401685) (lf 666607515802435592) (lf 5973401685) (lf 5973401685)) (lf 3490125)) (node (node (lf 46732801187861) (lf 810742498040643628) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 136347495727194) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 7674539165976971395084) (lf 6913040483) (lf 6913040483)) (lf 3473789)) (node (node (lf 6375596059) (lf 7822338320538517733428) (lf 6375596059) (lf 6375596059)) (node (lf 116561924366530) (lf 134699570151436) (lf 116561924366530) (lf 116561924366530)) (node (lf 2023669) (lf 7231862355198526914592) (lf 2023669) (lf 2023669)) (lf 136350717116456)) (node (node (lf 26940786647049) (lf 8855392018564662329398) (lf 26940786647049) (lf 26940786647049)) (node (lf 1958087) (lf 1130511269750145062) (lf 1958087) (lf 1958087)) (node (lf 3482023) (lf 7969930285327948841008) (lf 3482023) (lf 3482023)) (lf 14362034262))) (node (node (node (lf 11275411588) (lf 85768752889884) (lf 11275411588) (lf 11275411588)) (node (lf 3691421747) (lf 963886875604074580) (lf 3691421747) (lf 3691421747)) (node (lf 136354476007638) (lf 792708305369038856) (lf 136354476007638) (lf 136354476007638)) (lf 3490139)) (node (node (lf 10256632915856606773254) (lf 8855274919476792344620) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1126002723126591642) (lf 136347495743588) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16644964585) (lf 1071933684510605324) (lf 16644964585) (lf 16644964585)) (lf 94564711235595)) (node (node (lf 6644129827) (lf 8265105214304626065460) (lf 6644129827) (lf 6644129827)) (node (lf 5973254153) (lf 1130514567077117972) (lf 5973254153) (lf 5973254153)) (node (lf 958549) (lf 1044943975939096608) (lf 958549) (lf 958549)) (lf 112162266251316)) (node (node (lf 1044931881915957384) (lf 8855446061760190873654) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 132506252353741) (lf 138004279935018) (lf 132506252353741) (lf 132506252353741)) (node (lf 3326223) (lf 127557308121150) (lf 3326223) (lf 3326223)) (lf 131956428636256))) (node (node (node (lf 112160656171140) (lf 8264952085320225423400) (lf 112160656171140) (lf 112160656171140)) (node (lf 3557187621) (lf 1080980466318475348) (lf 3557187621) (lf 3557187621)) (node (lf 53332690034775) (lf 7305793433487435923464) (lf 53332690034775) (lf 53332690034775)) (lf 3424615)) (node (node (lf 85232590957989897477251082) (lf 9150539918246993887276) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4228341807) (lf 138002668888144) (lf 4228341807) (lf 4228341807)) (node (lf 7584211051) (lf 8191237155624174780436) (lf 7584211051) (lf 7584211051)) (lf 7114276871)) (node (node (lf 88255274414894044227608580) (lf 98962892423220) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1679437) (lf 1130494776270176282) (lf 1679437) (lf 1679437)) (node (lf 16712130775) (lf 8191237164420267802660) (lf 16712130775) (lf 16712130775)) (lf 12214632502)) (node (node (lf 1417261) (lf 954865382295502906) (lf 1417261) (lf 1417261)) (node (lf 12544308434414017740820) (lf 118755108257854) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3309861) (lf 1044953873959813188) (lf 3309861) (lf 3309861)) (lf 6641602571436743295004))))) (node (node (node (node (node (lf 286725) (lf 774704904928591900) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 963872580879171642) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307415701) (lf 1130512371275055172) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195179) (lf 8191327255104513048646) (lf 3195179) (lf 3195179))) (node (node (lf 9961448981879765155846) (lf 9150404808059149271080) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 93091568025196665124454420) (lf 1080980466318524500) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6376087583) (lf 7674737322161552801800) (lf 6376087583) (lf 6376087583)) (lf 3457387)) (node (node (lf 102265051635858) (lf 1008900880974168108) (lf 102265051635858) (lf 102265051635858)) (node (lf 516129) (lf 1130485978969063432) (lf 516129) (lf 516129)) (node (lf 7449927727) (lf 1044953870738587668) (lf 7449927727) (lf 7449927727)) (lf 131948912394251)) (node (node (lf 95119098552453) (lf 1080962874132447284) (lf 95119098552453) (lf 95119098552453)) (node (lf 1495239061920104516) (lf 1130512368456482842) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1693419988264583256) (lf 7231916401692590342182) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 112162668904506))) (node (node (node (lf 2483101701) (lf 7822257242551085383708) (lf 2483101701) (lf 2483101701)) (node (lf 130303739076749) (lf 1116994970223165498) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610110881943) (lf 138004280361054) (lf 122610110881943) (lf 122610110881943)) (lf 3506491)) (node (node (lf 10134659219) (lf 1116985074618515496) (lf 10134659219) (lf 10134659219)) (node (lf 1107986125593821334) (lf 1117010363385938006) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123710025179297) (lf 666609714825691148) (lf 123710025179297) (lf 123710025179297)) (lf 3408249)) (node (node (lf 88521223348365) (lf 1116987273641803820) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 1103463281961631756) (lf 15235342531) (lf 15235342531)) (node (lf 1085498367919390896) (lf 999881586957074454) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 100066832859176)) (node (node (lf 11275657378) (lf 8265060179407863906358) (lf 11275657378) (lf 11275657378)) (node (lf 8707854109071898132620) (lf 1130494776941264932) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7986733119) (lf 127554757836842) (lf 7986733119) (lf 7986733119)) (lf 13691076684))) (node (node (node (lf 13221798021) (lf 963856089278496796) (lf 13221798021) (lf 13221798021)) (node (lf 3288703017) (lf 1008918473831350348) (lf 3288703017) (lf 3288703017)) (node (lf 6510288981) (lf 1044919785072312328) (lf 6510288981) (lf 6510288981)) (lf 3473749)) (node (node (lf 99516339626117) (lf 8264961094718503436332) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638576115739) (lf 136347495776346) (lf 34638576115739) (lf 34638576115739)) (node (lf 1603345245797105700) (lf 7674566187574735667212) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3408255)) (node (node (lf 6509830173) (lf 918833287144243252) (lf 6509830173) (lf 6509830173)) (node (lf 6912925767) (lf 1103503963892465676) (lf 6912925767) (lf 6912925767)) (node (lf 2023651) (lf 891800691847708704) (lf 2023651) (lf 2023651)) (lf 116559775957036)) (node (node (lf 128104447402149) (lf 963870382661222454) (lf 128104447402149) (lf 128104447402149)) (node (lf 7583965261) (lf 1130525563401519142) (lf 7583965261) (lf 7583965261)) (node (lf 3227913) (lf 999906875724562494) (lf 3227913) (lf 3227913)) (lf 131955757547606))) (node (node (node (lf 352267) (lf 1080949679992946716) (lf 352267) (lf 352267)) (node (lf 12550840499) (lf 116555078385748) (lf 12550840499) (lf 12550840499)) (node (lf 1558297154224275530) (lf 8191147077034557440008) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3440993)) (node (node (lf 12215050386) (lf 918828888695078956) (lf 12215050386) (lf 12215050386)) (node (lf 499765) (lf 136347495776358) (lf 499765) (lf 499765)) (node (lf 58830516477995) (lf 7969687075554907602964) (lf 58830516477995) (lf 58830516477995)) (lf 1080962874132037643)) (node (node (lf 15235080355) (lf 9150548929844295155764) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061658411016) (lf 1130494776001740822) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 2023543) (lf 6494001601647080685604) (lf 2023543) (lf 2023543)) (lf 12080414772)) (node (node (lf 58827831894059) (lf 100062672502838) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107619411) (lf 1130512369932877872) (lf 6107619411) (lf 6107619411)) (node (lf 3227927) (lf 130857453862974) (lf 3227927) (lf 3227927)) (lf 16643981412)))) (node (node (node (node (lf 548899) (lf 7527082315773431414812) (lf 548899) (lf 548899)) (node (lf 33538124849165) (lf 102261695660090) (lf 33538124849165) (lf 33538124849165)) (node (lf 9002984002601856041108) (lf 1130525565549002822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3391789) (lf 8781650087062056714310) (lf 3391789) (lf 3391789))) (node (node (lf 5435957261) (lf 7896161319033439420456) (lf 5435957261) (lf 5435957261)) (node (lf 1098977826827436180) (lf 117654590013526) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15034212566) (lf 1044946173351772168) (lf 15034212566) (lf 15034212566)) (lf 3375473)) (node (node (lf 18143888236557) (lf 1080958476085837868) (lf 18143888236557) (lf 18143888236557)) (node (lf 401441) (lf 1130494775062216712) (lf 401441) (lf 401441)) (node (lf 202317723713616) (lf 7305658333195195957270) (lf 202317723713616) (lf 202317723713616)) (lf 100066027552796)) (node (node (lf 774711505958748292) (lf 7527109351664846848054) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 130306155323595) (lf 138004279803930) (lf 130306155323595) (lf 130306155323595)) (node (lf 1121531563521933528) (lf 1044931881713664038) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 123157785346106))) (node (node (node (lf 4630618117) (lf 837755299309240348) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 954875278034370636) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191327264458147414166) (lf 138004683096174) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3547567)) (node (node (lf 10403111059) (lf 7527082324569524437036) (lf 10403111059) (lf 10403111059)) (node (lf 450601) (lf 9150666042126304673878) (lf 450601) (lf 450601)) (node (lf 123709622460577) (lf 7969660049559096819724) (lf 123709622460577) (lf 123709622460577)) (lf 3506553)) (node (node (lf 720662262378037388) (lf 819754094939258932) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613893) (lf 720652914045222924) (lf 1613893) (lf 1613893)) (node (lf 958547) (lf 7969885235038023893014) (lf 958547) (lf 958547)) (lf 117659019165736)) (node (node (lf 1384489) (lf 9150503894947532996662) (lf 1384489) (lf 1384489)) (node (lf 1712327) (lf 1130514568150859812) (lf 1712327) (lf 1712327)) (node (lf 210014640521278) (lf 891809487940730928) (lf 210014640521278) (lf 210014640521278)) (lf 14227816532))) (node (node (node (lf 319495) (lf 85769021243420) (lf 319495) (lf 319495)) (node (lf 132503030833321) (lf 1117004865827799116) (lf 132503030833321) (lf 132503030833321)) (node (lf 123709622509781) (lf 738665109840494600) (lf 123709622509781) (lf 123709622509781)) (lf 3408215)) (node (node (lf 810733704834072708) (lf 9150404810258172526636) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11584834534455804051482) (lf 1080987063388242016) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 65428391780391) (lf 1044925282898968588) (lf 65428391780391) (lf 65428391780391)) (lf 3539327)) (node (node (lf 1835169) (lf 8265096207105371308084) (lf 1835169) (lf 1835169)) (node (lf 5973270597) (lf 1130534357749841932) (lf 5973270597) (lf 5973270597)) (node (lf 2056371) (lf 127554086748192) (lf 2056371) (lf 2056371)) (lf 11543543852)) (node (node (lf 97318121808009) (lf 100062269751350) (lf 97318121808009) (lf 97318121808009)) (node (lf 6510223377) (lf 93466340605994) (lf 6510223377) (lf 6510223377)) (node (lf 3244301) (lf 972886377069330494) (lf 3244301) (lf 3244301)) (lf 835674))) (node (node (node (lf 80999653353768227677749252) (lf 7895981175048344272936) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12282388643) (lf 1008922871475208276) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 891787497708175368) (lf 15101305045) (lf 15101305045)) (lf 3391845)) (node (node (lf 117659959222418) (lf 7896161321232462676012) (lf 117659959222418) (lf 117659959222418)) (node (lf 4094074909) (lf 137998105485324) (lf 4094074909) (lf 4094074909)) (node (lf 1630361895557480490) (lf 8191075026037589147668) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 102261695397899)) (node (node (lf 1351717) (lf 98963160776756) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 1130512368188047382) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147447) (lf 7674638258362913259556) (lf 8121147447) (lf 8121147447)) (lf 136351522422836)) (node (node (lf 90068884532267569981440010) (lf 1116992771199942710) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14430134467) (lf 138004279984176) (lf 14430134467) (lf 14430134467)) (node (lf 3244315) (lf 1044943978355015748) (lf 3244315) (lf 3244315)) (lf 16107044970)))) (node (node (node (node (lf 1597573) (lf 810733701544968220) (lf 1597573) (lf 1597573)) (node (lf 97318390292645) (lf 1008908578226700346) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775721031) (lf 999910175803162698) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178801) (lf 1044957173300052048) (lf 3178801) (lf 3178801))) (node (node (lf 5436088337) (lf 963862686079828008) (lf 5436088337) (lf 5436088337)) (node (lf 4228309015) (lf 1008923970986836054) (lf 4228309015) (lf 4228309015)) (node (lf 53332689952801) (lf 1044953869933281288) (lf 53332689952801) (lf 53332689952801)) (lf 3482023)) (node (node (lf 33537319477269) (lf 1008900881645305900) (lf 33537319477269) (lf 33537319477269)) (node (lf 5570650179) (lf 1130511267736879112) (lf 5570650179) (lf 5570650179)) (node (lf 132507192107241) (lf 8781397859094644441110) (lf 132507192107241) (lf 132507192107241)) (lf 10469720092)) (node (node (lf 1368103) (lf 837769592960401462) (lf 1368103) (lf 1368103)) (node (lf 130305886871693) (lf 1130500274231050272) (lf 130305886871693) (lf 130305886871693)) (node (lf 25502318652) (lf 972868784883220518) (lf 25502318652) (lf 25502318652)) (lf 131953878499386))) (node (node (node (lf 10000343173) (lf 9150503880653881835548) (lf 10000343173) (lf 10000343173)) (node (lf 4228259887) (lf 963882477154910284) (lf 4228259887) (lf 4228259887)) (node (lf 9076798001593970114710) (lf 1044912088490803208) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3195211)) (node (node (lf 14161240211) (lf 8264952087519248678956) (lf 14161240211) (lf 14161240211)) (node (lf 991285) (lf 6845923418) (lf 991285) (lf 991285)) (node (lf 1013431976446263456) (lf 693631312589963276) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3391869)) (node (node (lf 2214846487) (lf 7822257255745224917044) (lf 2214846487) (lf 2214846487)) (node (lf 55531042086981) (lf 1130496974353940492) (lf 55531042086981) (lf 55531042086981)) (node (lf 811059) (lf 747682204699901978) (lf 811059) (lf 811059)) (lf 11275124776)) (node (node (lf 26940786663433) (lf 954863183272247350) (lf 26940786663433) (lf 26940786663433)) (node (lf 1827019) (lf 1130496976098770982) (lf 1827019) (lf 1827019)) (node (lf 3318163) (lf 7674728336952530599984) (lf 3318163) (lf 3318163)) (lf 14227947604))) (node (node (node (lf 9740061023700435124228) (lf 1008892085552283676) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16107577512) (lf 963886874530332756) (lf 16107577512) (lf 16107577512)) (node (lf 123159866687700) (lf 7969741112153366380552) (lf 123159866687700) (lf 123159866687700)) (lf 3391835)) (node (node (lf 7822230220957683957892) (lf 837764095402262572) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 137451504287914) (lf 1117015860944126048) (lf 137451504287914) (lf 137451504287914)) (node (lf 13208400238163494748198) (lf 936825693676224524) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 954848888546885643)) (node (node (lf 2885984291) (lf 8855392017465150701620) (lf 2885984291) (lf 2885984291)) (node (lf 5973270537) (lf 1130496974890811412) (lf 5973270537) (lf 5973270537)) (node (lf 2007157) (lf 1044942876427452448) (lf 2007157) (lf 2007157)) (lf 136350985551916)) (node (node (lf 792726454291169416) (lf 1116992771199811638) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 15101206733) (lf 1130514568553513002) (lf 15101206733) (lf 15101206733)) (node (lf 3244303) (lf 127556905418814) (lf 3244303) (lf 3244303)) (lf 15033204832))) (node (node (node (lf 112711552835717) (lf 7822230227550390878248) (lf 112711552835717) (lf 112711552835717)) (node (lf 6863008549520194945170) (lf 9150593983432754987092) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832803997) (lf 999873890375680008) (lf 14832803997) (lf 14832803997)) (lf 3539301)) (node (node (lf 50031738740763) (lf 954857685848326188) (lf 50031738740763) (lf 50031738740763)) (node (lf 516151) (lf 16845283390) (lf 516151) (lf 516151)) (node (lf 131957301805228) (lf 891794094777942036) (lf 131957301805228) (lf 131957301805228)) (lf 116555346771975)) (node (node (lf 55528894341157) (lf 1008905279423381556) (lf 55528894341157) (lf 55528894341157)) (node (lf 12175328519691862294538) (lf 1130534358420930582) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7986798679) (lf 1071946878650138660) (lf 7986798679) (lf 7986798679)) (lf 117659958689846)) (node (node (lf 12483657899) (lf 918836585410691130) (lf 12483657899) (lf 12483657899)) (node (lf 12544308436063486623812) (lf 138002265882686) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3522845) (lf 1044949475913236548) (lf 3522845) (lf 3522845)) (lf 6641584557038233780252)))) (node (node (node (node (lf 106663500726404) (lf 9150395794262824747036) (lf 106663500726404) (lf 106663500726404)) (node (lf 130303739125901) (lf 1080966172667314234) (lf 130303739125901) (lf 130303739125901)) (node (lf 103367511432038939215151174) (lf 138004280246352) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3359035)) (node (node (lf 1812111379) (lf 1008898682622050344) (lf 1812111379) (lf 1812111379)) (node (lf 100617260679318) (lf 9150593984532266614870) (lf 100617260679318) (lf 100617260679318)) (node (lf 12986944728738332016672) (lf 6051198665889813790732) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3424627)) (node (node (lf 10478020867438799912972) (lf 1080958476085919788) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14161584323) (lf 1130522262853320712) (lf 14161584323) (lf 14161584323)) (node (lf 132507057856689) (lf 882787994900611094) (lf 132507057856689) (lf 132507057856689)) (lf 131951865233436)) (node (node (lf 88859811120685952419553286) (lf 9150422830154240180278) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130305886822541) (lf 1130517866417356832) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941725) (lf 882798990016888874) (lf 1941725) (lf 1941725)) (lf 13690945612))) (node (node (node (lf 11074117765) (lf 954848890023739420) (lf 11074117765) (lf 11074117765)) (node (lf 4228243495) (lf 112157300310092) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882133) (lf 6493929528659879837704) (lf 66526426882133) (lf 66526426882133)) (lf 3342673)) (node (node (lf 10182836931262867980292) (lf 9150395803058917769260) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638710399019) (lf 7114375258) (lf 34638710399019) (lf 34638710399019)) (node (lf 7181475939) (lf 7969687071156861091852) (lf 7181475939) (lf 7181475939)) (lf 3506557)) (node (node (lf 4228112407) (lf 918833286070501428) (lf 4228112407) (lf 4228112407)) (node (lf 112163408068740) (lf 137998105034764) (lf 112163408068740) (lf 112163408068740)) (node (lf 2056437) (lf 8191093047033168429088) (lf 2056437) (lf 2056437)) (lf 98967589650476)) (node (node (lf 2751766537) (lf 9150539923744552026166) (lf 2751766537) (lf 2751766537)) (node (lf 1958111) (lf 1130512369261789222) (lf 1958111) (lf 1958111)) (node (lf 3514795) (lf 891820483057057854) (lf 3514795) (lf 3514795)) (lf 123159664394326))) (node (node (node (lf 1376393) (lf 85769021325340) (lf 1376393) (lf 1376393)) (node (lf 3959857203) (lf 8855401042256591503444) (lf 3959857203) (lf 3959857203)) (node (lf 136354476007636) (lf 7231916385199915925512) (lf 136354476007636) (lf 136354476007636)) (lf 3211615)) (node (node (lf 10256777031044682629126) (lf 9150422824656682041388) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 499771) (lf 131948912394340) (lf 499771) (lf 499771)) (node (lf 16108036264) (lf 7969876222341210996748) (lf 16108036264) (lf 16108036264)) (lf 94565113888779)) (node (node (lf 11208532131) (lf 963869283015376948) (lf 11208532131) (lf 11208532131)) (node (lf 5973352457) (lf 1130517865612050452) (lf 5973352457) (lf 5973352457)) (node (lf 958517) (lf 8191291205416773091360) (lf 958517) (lf 958517)) (lf 116560312827956)) (node (node (lf 1044931881915941000) (lf 100062404050998) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 131956429430988) (lf 1071950177655177258) (lf 131956429430988) (lf 131956429430988)) (node (lf 3178773) (lf 1071971067906097214) (lf 3178773) (lf 3178773)) (lf 136354475212896))) (node (node (node (lf 112161729912964) (lf 810740299017388072) (lf 112161729912964) (lf 112161729912964)) (node (lf 4094074917) (lf 1117009263874310228) (lf 4094074917) (lf 4094074917)) (node (lf 6510338139) (lf 7674728314962298044424) (lf 6510338139) (lf 6510338139)) (lf 3457383)) (node (node (lf 85232590957989897410068490) (lf 963864884297777196) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4228341791) (lf 138003608412254) (lf 4228341791) (lf 4228341791)) (node (lf 7584211047) (lf 8781532965983954173972) (lf 7584211047) (lf 7584211047)) (lf 7114276875)) (node (node (lf 95119098552483) (lf 98963160858676) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535388921925) (lf 1130496975293464602) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130743) (lf 8781532974780047196196) (lf 16712130743) (lf 16712130743)) (lf 12214648886)) (node (node (lf 26941055131685) (lf 954865382429720634) (lf 26941055131685) (lf 26941055131685)) (node (lf 12544308436063486509076) (lf 138003205521470) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3162407) (lf 1044957172494745668) (lf 3162407) (lf 3162407)) (lf 6715389547731715719196))))) (node (node (node (node (node (lf 548869) (lf 9150359765465805717532) (lf 548869) (lf 548869)) (node (lf 33538124898317) (lf 9150548933142830039098) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510330671253) (lf 1130534361507938372) (lf 121510330671253) (lf 121510330671253)) (node (lf 3244331) (lf 1044953874094030918) (lf 3244331) (lf 3244331))) (node (node (lf 1140957193) (lf 837761895707918376) (lf 1140957193) (lf 1140957193)) (node (lf 99517816152213) (lf 1117009263874359380) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376054815) (lf 7969885227341442498568) (lf 6376054815) (lf 6376054815)) (lf 3506539)) (node (node (lf 12483518610) (lf 94564711612460) (lf 12483518610) (lf 12483518610)) (node (lf 4228259873) (lf 1130488177992351752) (lf 4228259873) (lf 4228259873)) (node (lf 1966319) (lf 693636810148102166) (lf 1966319) (lf 1966319)) (lf 92369446043676)) (node (node (lf 99517145063557) (lf 1116991671688282164) (lf 99517145063557) (lf 99517145063557)) (node (lf 1495239061920104460) (lf 1130514567479771162) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136905775456473) (lf 7305703377987562766374) (lf 136905775456473) (lf 136905775456473)) (lf 116560715481146))) (node (node (node (lf 4630585349) (lf 7896044218846057807900) (lf 4630585349) (lf 4630585349)) (node (lf 792728653582860428) (lf 1080966172667363386) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804250415303) (lf 1103512765488545886) (lf 135804250415303) (lf 135804250415303)) (lf 3522875)) (node (node (lf 10403094675) (lf 1116985074618548264) (lf 10403094675) (lf 10403094675)) (node (lf 450613) (lf 1117010363385954390) (lf 450613) (lf 450613)) (node (lf 123710025113761) (lf 7231790286609372577804) (lf 123710025113761) (lf 123710025113761)) (lf 3424633)) (node (node (lf 121506840682645) (lf 9150666019036560490540) (lf 121506840682645) (lf 121506840682645)) (node (lf 14161633475) (lf 1130484879725854732) (lf 14161633475) (lf 14161633475)) (node (lf 1085498367650955440) (lf 1071939182068744214) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 102265856147496)) (node (node (lf 100066833784994) (lf 918834386253217846) (lf 100066833784994) (lf 100066833784994)) (node (lf 8707854107422429315212) (lf 1130496975964553252) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449862207) (lf 1071950177185021994) (lf 7449862207) (lf 7449862207)) (lf 131955086458956))) (node (node (node (lf 7231862348606289805445) (lf 9150548916650155622428) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7583703085) (lf 9150593979034708475980) (lf 7583703085) (lf 7583703085)) (node (lf 66526963769429) (lf 1044923083607244808) (lf 66526963769429) (lf 66526963769429)) (lf 3490133)) (node (node (lf 117108525670533) (lf 819749696892747820) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 1117024657037197402) (lf 34638576050203) (lf 34638576050203)) (node (lf 13134604253569890156580) (lf 7969714092754625363980) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3441023)) (node (node (lf 1319068) (lf 9150503893848021368884) (lf 1319068) (lf 1319068)) (node (lf 14430036163) (lf 1130525561656688652) (lf 14430036163) (lf 14430036163)) (node (lf 2023635) (lf 936836688792502304) (lf 2023635) (lf 2023635)) (lf 117659287601196)) (node (node (lf 97318121824393) (lf 963870382929657910) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436448785) (lf 138004279902246) (lf 5436448785) (lf 5436448785)) (node (lf 3293449) (lf 127556502716478) (lf 3293449) (lf 3293449)) (lf 136353804124246))) (node (node (node (lf 614411) (lf 1116978477548781596) (lf 614411) (lf 614411)) (node (lf 12148170915) (lf 116555346821204) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275482) (lf 1044931879700398088) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490145)) (node (node (lf 14362534034) (lf 918828888829296684) (lf 14362534034) (lf 14362534034)) (node (lf 499757) (lf 1117024657037197414) (lf 499757) (lf 499757)) (node (lf 1630363545429098570) (lf 720657308400746516) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1116991671687872523)) (node (node (lf 12013887651) (lf 1008905279020679220) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 1130496975025029142) (lf 1663051) (lf 1663051)) (node (lf 991351) (lf 7231889378995314442276) (lf 991351) (lf 991351)) (lf 12080431156)) (node (node (lf 90067113590792198824411146) (lf 1080963973644075062) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430150867) (lf 1130514568956166192) (lf 14430150867) (lf 14430150867)) (node (lf 3277079) (lf 7674737355146901635140) (lf 3277079) (lf 3277079)) (lf 868454)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822230220953321111580) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068316686594672508964) (lf 1080966172667232314) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 9003002017000365523092) (lf 138004280164422) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3457325) (lf 1044949476315889738) (lf 3457325) (lf 3457325))) (node (node (lf 2214731785) (lf 954855486019764264) (lf 2214731785) (lf 2214731785)) (node (lf 134152566636692) (lf 117654858448982) (lf 134152566636692) (lf 134152566636692)) (node (lf 1843297) (lf 7969930263337716285448) (lf 1843297) (lf 1843297)) (lf 3408241)) (node (node (lf 15944730714125) (lf 1116987273641672748) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441185969645944864) (lf 1130496974085505032) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 202317723713584) (lf 7453232285785140805654) (lf 202317723713584) (lf 202317723713584)) (lf 102265050841116)) (node (node (lf 810740302977712260) (lf 7822257256844736544822) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 114912724082829) (lf 1130534358689366042) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905574121688) (lf 882796790993633318) (lf 136905574121688) (lf 136905574121688)) (lf 12483067962))) (node (node (node (lf 2483200005) (lf 837755299711893532) (lf 2483200005) (lf 2483200005)) (node (lf 1062946280693858444) (lf 954875278302806092) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798002144061571222) (lf 5460866824533992112136) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3408201)) (node (node (lf 12013723795) (lf 7822230229749414133804) (lf 12013723795) (lf 12013723795)) (node (lf 991287) (lf 123152013983834) (lf 991287) (lf 991287)) (node (lf 1013431976714764496) (lf 8191020978444014092300) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3187075)) (node (node (lf 990879889489084556) (lf 819754095341912116) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 5704884293) (lf 1130491476795719692) (lf 5704884293) (lf 5704884293)) (node (lf 974947) (lf 720660606935629850) (lf 974947) (lf 974947)) (lf 11275026472)) (node (node (lf 2751782949) (lf 7896161326730020814902) (lf 2751782949) (lf 2751782949)) (node (lf 1827025) (lf 1130517866685792292) (lf 1827025) (lf 1827025)) (node (lf 210014103650366) (lf 972874282441359408) (lf 210014103650366) (lf 210014103650366)) (lf 123159530176596))) (node (node (node (lf 581639) (lf 1080949679992815644) (lf 581639) (lf 581639)) (node (lf 11879678120) (lf 1117004865827815500) (lf 11879678120) (lf 11879678120)) (node (lf 136903762043093) (lf 1044925282630533128) (lf 136903762043093) (lf 136903762043093)) (lf 3424599)) (node (node (lf 954848892909928580) (lf 7527109346167288709164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11584834534455803985946) (lf 1117015860944076896) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 61029808136231) (lf 1044926382410612748) (lf 61029808136231) (lf 61029808136231)) (lf 835595)) (node (node (lf 15033704604) (lf 954862083760619572) (lf 15033704604) (lf 15033704604)) (node (lf 4765294601) (lf 1130488178797658132) (lf 4765294601) (lf 4765294601)) (node (lf 1859763) (lf 7674728328156437577760) (lf 1859763) (lf 1859763)) (lf 11543560236)) (node (node (lf 128104984289445) (lf 100062403969078) (lf 128104984289445) (lf 128104984289445)) (node (lf 7583965201) (lf 138000118300714) (lf 7583965201) (lf 7583965201)) (node (lf 3293453) (lf 999907975236206654) (lf 3293453) (lf 3293453)) (lf 868442))) (node (node (node (lf 81000833945388945089052676) (lf 8264916056523206393896) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388627) (lf 1008922871609426004) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 909801896486092808) (lf 15101305037) (lf 15101305037)) (lf 3424613)) (node (node (lf 1269787) (lf 954857685043019820) (lf 1269787) (lf 1269787)) (node (lf 4094009373) (lf 137999045009434) (lf 4094009373) (lf 4094009373)) (node (lf 16175177933) (lf 7231862348601457147924) (lf 16175177933) (lf 16175177933)) (lf 112156897542155)) (node (node (lf 29140078370853) (lf 1080962874132348980) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175256454401242972170) (lf 1130514567211335702) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 974951) (lf 882795691482005540) (lf 974951) (lf 974951)) (lf 102266795671606)) (node (node (lf 102815948431523) (lf 9150666024534118629430) (lf 102815948431523) (lf 102815948431523)) (node (lf 14430134419) (lf 1130534360165761072) (lf 14430134419) (lf 14430134419)) (node (lf 3375389) (lf 1044946177378304068) (lf 3375389) (lf 3375389)) (lf 16643981418)))) (node (node (node (node (lf 1335443) (lf 810733701679185948) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 9150593969139103825978) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232775720983) (lf 1130525565817438282) (lf 52232775720983) (lf 52232775720983)) (node (lf 3211569) (lf 8781650092559614853200) (lf 3211569) (lf 3211569))) (node (node (lf 5436219409) (lf 963862686348263464) (lf 5436219409) (lf 5436219409)) (node (lf 3691307031) (lf 1008923971121053782) (lf 3691307031) (lf 3691307031)) (node (lf 53332287299617) (lf 1044957168468213768) (lf 53332287299617) (lf 53332287299617)) (lf 3506545)) (node (node (lf 10478020867438799962132) (lf 9150593961442522431532) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 6644392003) (lf 1130512367248523272) (lf 6644392003) (lf 6644392003)) (node (lf 132507192074449) (lf 765694404186161174) (lf 132507192074449) (lf 132507192074449)) (lf 10469802012)) (node (node (lf 56628540153895) (lf 837769593094619190) (lf 56628540153895) (lf 56628540153895)) (node (lf 130306155323589) (lf 137999447212064) (lf 130306155323589) (lf 130306155323589)) (node (lf 2056429) (lf 999890383050096678) (lf 2056429) (lf 2056429)) (lf 136351925076026))) (node (node (node (lf 11074084997) (lf 954848888949997596) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 9150548943038434689100) (lf 3154468903) (lf 3154468903)) (node (lf 1777753) (lf 5682263782215928414216) (lf 1777753) (lf 1777753)) (lf 3293515)) (node (node (lf 1220629) (lf 810742497637990444) (lf 1220629) (lf 1220629)) (node (lf 8120606761) (lf 7114358874) (lf 8120606761) (lf 8120606761)) (node (lf 1013430876934635680) (lf 7231817308207136849932) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3416479)) (node (node (lf 4228128799) (lf 837768493448773684) (lf 4228128799) (lf 4228128799)) (node (lf 117111747289283) (lf 1130500272888872972) (lf 117111747289283) (lf 117111747289283)) (node (lf 679987) (lf 1044942876024799258) (lf 679987) (lf 679987)) (lf 11275157544)) (node (node (lf 2751782921) (lf 954863183406465078) (lf 2751782921) (lf 2751782921)) (node (lf 1958091) (lf 1130500274633703462) (lf 1958091) (lf 1958091)) (node (lf 3350935) (lf 7969876242132420296752) (lf 3350935) (lf 3350935)) (lf 131955623329876))) (node (node (node (lf 11275411588) (lf 8855446047466539712540) (lf 11275411588) (lf 11275411588)) (node (lf 131953275011240) (lf 8265105231896812109908) (lf 131953275011240) (lf 131953275011240)) (node (lf 1117015867454570708) (lf 1044926382142177288) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3440987)) (node (node (lf 954862087519248516) (lf 837764095536480300) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 137451504287898) (lf 7114375268) (lf 137451504287898) (lf 137451504287898)) (node (lf 13208400242012120989734) (lf 999876089398935564) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 85769020735499)) (node (node (lf 2886000675) (lf 9150539922645040398388) (lf 2886000675) (lf 2886000675)) (node (lf 5973352517) (lf 137998641905684) (lf 5973352517) (lf 5973352517)) (node (lf 991349) (lf 7969885240535582031904) (lf 991349) (lf 991349)) (lf 100067638165556)) (node (node (lf 1044931881915957412) (lf 1008906378800791606) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 16174948557) (lf 1130517867088445482) (lf 16174948557) (lf 16174948557)) (node (lf 3260687) (lf 972891874627551294) (lf 3260687) (lf 3260687)) (lf 15033221216))) (node (node (node (lf 112711552966797) (lf 7896017203845363302440) (lf 112711552966797) (lf 112711552966797)) (node (lf 1482805) (lf 116555078467668) (lf 1482805) (lf 1482805)) (node (lf 14832738461) (lf 127552476135432) (lf 14832738461) (lf 14832738461)) (lf 3359079)) (node (node (lf 85231410240267290920763402) (lf 954857686116761644) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516127) (lf 138001997799494) (lf 516127) (lf 516127)) (node (lf 1957999) (lf 7305793440084505690132) (lf 1957999) (lf 1957999)) (lf 116555346771979)) (node (node (lf 55528894275589) (lf 1008905279691817012) (lf 55528894275589) (lf 55528894275589)) (node (lf 13758980291) (lf 1130491477735243802) (lf 13758980291) (lf 13758980291)) (node (lf 7986798647) (lf 7305793448880598712356) (lf 7986798647) (lf 7986798647)) (lf 12214550582)) (node (node (lf 102266125508770) (lf 918836585679126586) (lf 102266125508770) (lf 102266125508770)) (node (lf 12544308436063486623764) (lf 114357061681214) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3178789) (lf 8781587035567761784900) (lf 3178789) (lf 3178789)) (lf 6715371533333206204444)))) (node (node (node (node (lf 1089541) (lf 6863008536317934354460) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 1116994970223149114) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 1130534362313244752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391803)) (node (node (lf 1812127763) (lf 9150593959243499175976) (lf 1812127763) (lf 1812127763)) (node (lf 135252212596902) (lf 117654590095446) (lf 135252212596902) (lf 135252212596902)) (node (lf 1585320401054597152) (lf 6124985642184786214924) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3506547)) (node (node (lf 88521223397525) (lf 1116987273641754668) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235326147) (lf 1130525561388253192) (lf 15235326147) (lf 15235326147)) (node (lf 132507057660081) (lf 891795194289569814) (lf 132507057660081) (lf 132507057660081)) (lf 136349911810076)) (node (node (lf 88859811120685952352403462) (lf 7822338321638029361206) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132676) (lf 1130525562998865952) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 137455329968348) (lf 909820588183765034) (lf 137455329968348) (lf 137455329968348)) (lf 123158993305676))) (node (node (node (lf 13221601413) (lf 8855392004271011168284) (lf 13221601413) (lf 13221601413)) (node (lf 7449468967) (lf 1117004865827717196) (lf 7449468967) (lf 7449468967)) (node (lf 6510288983) (lf 675614715057192968) (lf 6510288983) (lf 6510288983)) (lf 3375445)) (node (node (lf 99516339626131) (lf 6863008545114027376684) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638710399003) (lf 131948912361562) (lf 34638710399003) (lf 34638710399003)) (node (lf 7181492323) (lf 8191048000041778364428) (lf 7181492323) (lf 7181492323)) (lf 3539325)) (node (node (lf 6375596055) (lf 8265060178308352278580) (lf 6375596055) (lf 6375596055)) (node (lf 116561454579844) (lf 1130512367516958732) (lf 116561454579844) (lf 116561454579844)) (node (lf 2007251) (lf 7305703374689027883040) (lf 2007251) (lf 2007251)) (lf 100067101294636)) (node (node (lf 3288670217) (lf 963870381855916086) (lf 3288670217) (lf 3288670217)) (node (lf 1071978771065159878) (lf 1130514568285077542) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 3383707) (lf 909834881834975294) (lf 3383707) (lf 3383707)) (lf 14362116182))) (node (node (node (lf 11275411588) (lf 1080949679992897564) (lf 11275411588) (lf 11275411588)) (node (lf 3959873587) (lf 9150548947436481200212) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905995) (lf 7305703361494888349704) (lf 52232909905995) (lf 52232909905995)) (lf 3277151)) (node (node (lf 10256777044238822162438) (lf 7822338316140471222316) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4094124085) (lf 136347495776356) (lf 4094124085) (lf 4094124085)) (node (lf 16644907176) (lf 7231799298206673846292) (lf 16644907176) (lf 16644907176)) (lf 918833285130780683)) (node (node (lf 11476967587) (lf 963869283149594676) (lf 11476967587) (lf 11476967587)) (node (lf 1477229061658427460) (lf 1130534358286712852) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 2040053) (lf 8191327234213792120864) (lf 2040053) (lf 2040053)) (lf 117659824472116)) (node (node (lf 1400875) (lf 100062672486454) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1130534359763107882) (lf 1728595) (lf 1728595)) (node (lf 3195157) (lf 999917870841004094) (lf 3195157) (lf 3195157)) (lf 835684))) (node (node (node (lf 112161730035853) (lf 9150395800859894513704) (lf 112161730035853) (lf 112161730035853)) (node (lf 4094074901) (lf 116555346919508) (lf 4094074901) (lf 4094074901)) (node (lf 6510338135) (lf 7969876220142187741192) (lf 6510338135) (lf 6510338135)) (lf 3359083)) (node (node (lf 102814874558611) (lf 8265105209906579554348) (lf 102814874558611) (lf 102814874558611)) (node (lf 516157) (lf 138004682154094) (lf 516157) (lf 516157)) (node (lf 7584210991) (lf 7969930269934786052116) (lf 7584210991) (lf 7584210991)) (lf 1117015860944044043)) (node (node (lf 99517145063587) (lf 1080962874132430900) (lf 99517145063587) (lf 99517145063587)) (node (lf 44535388921869) (lf 1130500273828397082) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577650871) (lf 8191246171619522560036) (lf 16577650871) (lf 16577650871)) (lf 12214681654)) (node (node (lf 33538393350187) (lf 954865382698156090) (lf 33538393350187) (lf 33538393350187)) (node (lf 119311307530389) (lf 138003608223806) (lf 119311307530389) (lf 119311307530389)) (node (lf 3227943) (lf 7969930297422576746566) (lf 3227943) (lf 3227943)) (lf 6862963500321660567580))))) (node (node (node (node (node (lf 286739) (lf 6715425576528734748700) (lf 286739) (lf 286739)) (node (lf 33538393350181) (lf 1008908577555562554) (lf 33538393350181) (lf 33538393350181)) (node (lf 9003002018649834406084) (lf 1130514570432561222) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3309867) (lf 8781623065464292442182) (lf 3309867) (lf 3309867))) (node (node (lf 2214731789) (lf 837761896781660200) (lf 2214731789) (lf 2214731789)) (node (lf 134152566751396) (lf 9150666041026793046100) (lf 134152566751396) (lf 134152566751396)) (node (lf 12913153249393756520478) (lf 8191246156226359771144) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3539307)) (node (node (lf 1286173) (lf 94564845830188) (lf 1286173) (lf 1286173)) (node (lf 499761) (lf 1130491476527284232) (lf 499761) (lf 499761)) (node (lf 1974385) (lf 7231862349700968775702) (lf 1974385) (lf 1974385)) (lf 94568469331996)) (node (node (lf 99517413499013) (lf 1116991671688314932) (lf 99517413499013) (lf 99517413499013)) (node (lf 1495237412451287052) (lf 1130517866014703642) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136905708437736) (lf 7674638259462424887334) (lf 136905708437736) (lf 136905708437736)) (lf 117660227125306))) (node (node (node (lf 1409392645) (lf 837755298638151708) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693907620) (lf 1116994970223198266) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 119311441649815) (lf 1130534363252768862) (lf 119311441649815) (lf 119311441649815)) (lf 3473729)) (node (node (lf 12013707411) (lf 6715425585324827770924) (lf 12013707411) (lf 12013707411)) (node (lf 3691421737) (lf 1080981565830152278) (lf 3691421737) (lf 3691421737)) (node (lf 123709890961617) (lf 7305577262904345001996) (lf 123709890961617) (lf 123709890961617)) (lf 3449251)) (node (node (lf 121506840682637) (lf 7822239241346715402292) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235375299) (lf 1130485979237498892) (lf 15235375299) (lf 15235375299)) (node (lf 1085497268139327664) (lf 7305793441184017317910) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 112161460944936)) (node (node (lf 12215189671) (lf 918834386387435574) (lf 12215189671) (lf 12215189671)) (node (lf 8707854109071898083468) (lf 137999715647524) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 210014640652382) (lf 1071984266072408106) (lf 210014640652382) (lf 210014640652382)) (lf 136353133035596))) (node (node (node (lf 73735) (lf 1008892084881145884) (lf 73735) (lf 73735)) (node (lf 7583703081) (lf 112157031956556) (lf 7583703081) (lf 7583703081)) (node (lf 8120901717) (lf 6125057697579801018376) (lf 8120901717) (lf 8120901717)) (lf 3539285)) (node (node (lf 117110136348821) (lf 819749697026965548) (lf 117110136348821) (lf 117110136348821)) (node (lf 32439015923739) (lf 123152148234336) (lf 32439015923739) (lf 32439015923739)) (node (lf 1603345245796859940) (lf 8191075021639542636556) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3473791)) (node (node (lf 15033704604) (lf 7896161325630509187124) (lf 15033704604) (lf 15033704604)) (node (lf 14362927298) (lf 127552745021452) (lf 14362927298) (lf 14362927298)) (node (lf 2023603) (lf 972865486348337184) (lf 2023603) (lf 2023603)) (lf 11543461932)) (node (node (lf 128104984289447) (lf 8855401025763917086774) (lf 128104984289447) (lf 128104984289447)) (node (lf 62128917192781) (lf 1130534359494672422) (lf 62128917192781) (lf 62128917192781)) (node (lf 3178765) (lf 1071964470836232254) (lf 3178765) (lf 3178765)) (lf 15033172058))) (node (node (node (lf 1155085) (lf 9150666010240467468316) (lf 1155085) (lf 1155085)) (node (lf 12148170899) (lf 1080980466318393428) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224209946) (lf 8781442887394336833544) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3514795)) (node (node (lf 117659959222418) (lf 918828889097732140) (lf 117659959222418) (lf 117659959222418)) (node (lf 499741) (lf 1117024657037197418) (lf 499741) (lf 499741)) (node (lf 1630363545429098538) (lf 7674566191972782178324) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 1008908577555300359)) (node (node (lf 15235113123) (lf 98962758123572) (lf 15235113123) (lf 15235113123)) (node (lf 50032947060803) (lf 1130500273559961622) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121147495) (lf 7231916400593078714404) (lf 8121147495) (lf 8121147495)) (lf 12080463924)) (node (node (lf 90068884478223274941366282) (lf 1116992771199909942) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916739) (lf 1130517867491098672) (lf 14295916739) (lf 14295916739)) (node (lf 3293463) (lf 7969885260326791331908) (lf 3293463) (lf 3293463)) (lf 16107044966)))) (node (node (node (node (lf 1204357) (lf 810733700873879580) (lf 1204357) (lf 1204357)) (node (lf 11068316684945203691532) (lf 1116994970223067194) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 9003002018649834291348) (lf 1130534361642156102) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3506477) (lf 8191327260602071187536) (lf 3506477) (lf 3506477))) (node (node (lf 3288473609) (lf 954855487093506088) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 1080981565830021206) (lf 1499191) (lf 1499191)) (node (lf 53332690018385) (lf 8191291192222633558024) (lf 53332690018385) (lf 53332690018385)) (lf 3441009)) (node (node (lf 33537051025429) (lf 1008900881242652716) (lf 33537051025429) (lf 33537051025429)) (node (lf 1597507) (lf 1130500272620437512) (lf 1597507) (lf 1597507)) (node (lf 1657386792661942320) (lf 7969741119849947774998) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 116558702215196)) (node (node (lf 810742502000967812) (lf 7896044233139708969014) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 121509793849541) (lf 1130494776672829472) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056379) (lf 891803990382592038) (lf 2056379) (lf 2056379)) (lf 12483084346))) (node (node (node (lf 4630683653) (lf 9150422815860589019164) (lf 4630683653) (lf 4630683653)) (node (lf 3288719403) (lf 9150539935839179931724) (lf 3288719403) (lf 3288719403)) (node (lf 9076770979996205891734) (lf 5682227753418909384712) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457353)) (node (node (lf 14161207443) (lf 7896017206044386557996) (lf 14161207443) (lf 14161207443)) (node (lf 8120623145) (lf 123152148201562) (lf 8120623145) (lf 8120623145)) (node (lf 1013431976714764448) (lf 1044916486805815308) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3219847)) (node (node (lf 990878240020267148) (lf 8855256909476329340980) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6778626117) (lf 1130493675819008012) (lf 6778626117) (lf 6778626117)) (node (lf 974931) (lf 7674566195271317061658) (lf 974931) (lf 974931)) (lf 123156577386536)) (node (node (lf 22542605918217) (lf 954863182601158710) (lf 22542605918217) (lf 22542605918217)) (node (lf 1958097) (lf 1130525563267301412) (lf 1958097) (lf 1958097)) (node (lf 3195139) (lf 999895880608235568) (lf 3195139) (lf 3195139)) (lf 14227898452))) (node (node (node (lf 1122313) (lf 1116978477548650524) (lf 1122313) (lf 1122313)) (node (lf 131953275011240) (lf 1080976068272013388) (lf 131953275011240) (lf 131953275011240)) (node (lf 136904298930391) (lf 6494001586253917896712) (lf 136904298930391) (lf 136904298930391)) (lf 3490135)) (node (node (lf 954862087519248530) (lf 7822257251347178405932) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11584825526706189451290) (lf 123152416686176) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 13208400242012121219142) (lf 7969786150348663422988) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 868363)) (node (node (lf 1335331) (lf 954862083894837300) (lf 1335331) (lf 1335331)) (node (lf 5973352519) (lf 1130491477332590612) (lf 5973352519) (lf 5973352519)) (node (lf 1728691) (lf 7969876233336327274528) (lf 1728691) (lf 1728691)) (lf 11543593004)) (node (node (lf 128104447385737) (lf 100062672404534) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192721) (lf 1130511270018580522) (lf 62128917192721) (lf 62128917192721)) (node (lf 3162383) (lf 127556636950590) (lf 3162383) (lf 3162383)) (lf 16107044954))) (node (node (node (lf 81000834017446539126980612) (lf 774711501998358568) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550824099) (lf 1008922871877861460) (lf 12550824099) (lf 12550824099)) (node (lf 15101304989) (lf 936823494652968968) (lf 15101304989) (lf 15101304989)) (lf 3457381)) (node (node (lf 50029725442067) (lf 8265096202707324796972) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228341815) (lf 137999716098084) (lf 4228341815) (lf 4228341815)) (node (lf 16175177901) (lf 7305649324896429572116) (lf 16175177901) (lf 16175177901)) (lf 112157300195339)) (node (node (lf 55528357437477) (lf 1116991671688183860) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175328511995280900106) (lf 1130517865746268182) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 974935) (lf 891802890870964260) (lf 974935) (lf 974935)) (lf 112162400469046)) (node (node (lf 102266125508770) (lf 7822338323837052616762) (lf 102266125508770) (lf 102266125508770)) (node (lf 46734814781461) (lf 138001863180350) (lf 46734814781461) (lf 46734814781461)) (node (lf 3440925) (lf 7969930296323065118788) (lf 3440925) (lf 3440925)) (lf 136355548954736)))) (node (node (node (node (lf 1597587) (lf 810733701947621404) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 102261427306554) (lf 130304007577771) (lf 130304007577771)) (node (lf 48934106488855) (lf 1130534361910591562) (lf 48934106488855) (lf 48934106488855)) (node (lf 3424565) (lf 8781650096957661364312) (lf 3424565) (lf 3424565))) (node (node (lf 1204243) (lf 92366091010088) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 1008923971389489238) (lf 34638307680295) (lf 34638307680295)) (node (lf 1585320401457315920) (lf 5534689831825006821388) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359091)) (node (node (lf 10478020867438799962124) (lf 94564845912108) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 13356277955) (lf 1130514566271811592) (lf 13356277955) (lf 13356277955)) (node (lf 132507192074417) (lf 7453250300183650320406) (lf 132507192074417) (lf 132507192074417)) (lf 10469818396)) (node (node (lf 88858040197222780681601030) (lf 837769593363054646) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121510062301325) (lf 1130512368859136032) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056413) (lf 1071947978161766438) (lf 2056413) (lf 2056413)) (lf 116561923440716))) (node (node (node (lf 13221568645) (lf 8265096193911231774748) (lf 13221568645) (lf 13221568645)) (node (lf 4228243499) (lf 112156897656908) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348821) (lf 5903624711100845686792) (lf 53332287348821) (lf 53332287348821)) (lf 3457357)) (node (node (lf 46732801122323) (lf 810742497772208172) (lf 46732801122323) (lf 46732801122323)) (node (lf 991273) (lf 131948912345178) (lf 991273) (lf 991273)) (node (lf 1859683) (lf 7305604284502109274124) (lf 1859683) (lf 1859683)) (lf 3441021)) (node (node (lf 4228112411) (lf 837768493851426868) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 76973666189324) (lf 117111747289221) (lf 117111747289221)) (node (lf 13651122103079349665842) (lf 1044949473094664218) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 131952670539816)) (node (node (lf 3288670245) (lf 954863183674900534) (lf 3288670245) (lf 3288670245)) (node (lf 1827015) (lf 137999849865254) (lf 1827015) (lf 1827015)) (node (lf 3416479) (lf 7969885249331675054128) (lf 3416479) (lf 3416479)) (lf 136353669906516))) (node (node (node (lf 1122436) (lf 9150593952646429409308) (lf 1122436) (lf 1122436)) (node (lf 1466419) (lf 963886875201421396) (lf 1466419) (lf 1466419)) (node (lf 136354006221012) (lf 765686707604766728) (lf 136354006221012) (lf 136354006221012)) (lf 3473755)) (node (node (lf 1237015) (lf 837764095804915756) (lf 1237015) (lf 1237015)) (node (lf 137451504222362) (lf 131948912361572) (lf 137451504222362) (lf 137451504222362)) (node (lf 136905372803241) (lf 127552744570892) (lf 136905372803241) (lf 136905372803241)) (lf 810742494416699403)) (node (node (lf 3422904355) (lf 963869282344288308) (lf 3422904355) (lf 3422904355)) (node (lf 5436383241) (lf 1130512368053829652) (lf 5436383241) (lf 5436383241)) (node (lf 958565) (lf 8191246169420499304480) (lf 958565) (lf 958565)) (lf 102266661453876)) (node (node (lf 1044928033423917192) (lf 1008906378935009334) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 16175079633) (lf 1130525563669954602) (lf 16175079633) (lf 16175079633)) (node (lf 3293455) (lf 999913472794427454) (lf 3293455) (lf 3293455)) (lf 15033253984))) (node (node (node (lf 94568470126724) (lf 810740297943646248) (lf 94568470126724) (lf 94568470126724)) (node (lf 4094074931) (lf 116555346903124) (lf 4094074931) (lf 4094074931)) (node (lf 1826911) (lf 1071931485487349768) (lf 1826911) (lf 1826911)) (lf 3408231)) (node (node (lf 85232590831888008332066826) (lf 8855392013067104190508) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228341815) (lf 138002266234954) (lf 4228341815) (lf 4228341815)) (node (lf 62129856929895) (lf 7969876226739257507860) (lf 62129856929895) (lf 62129856929895)) (lf 1008923970718318603)) (node (node (lf 88253503491431971867082756) (lf 9150593965840568942644) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13691871426) (lf 1130493676758532122) (lf 13691871426) (lf 13691871426)) (node (lf 7986667575) (lf 7674728330355460833316) (lf 7986667575) (lf 7986667575)) (lf 123157516910646)) (node (node (lf 12483649698) (lf 8265096210403906191418) (lf 12483649698) (lf 12483649698)) (node (lf 102762974708232082422267924) (lf 138002668585022) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3227941) (lf 8191327254005001420868) (lf 3227941) (lf 3227941)) (lf 756690506419077148)))) (node (node (node (node (lf 872488965) (lf 8855256896282189807644) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 102261695758394) (lf 130304007577765) (lf 130304007577765)) (node (lf 103367511405016791359471638) (lf 1130525566756962392) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3440955)) (node (node (lf 3422773267) (lf 92366091092008) (lf 3422773267) (lf 3422773267)) (node (lf 135252212596886) (lf 117654858530902) (lf 135252212596886) (lf 135252212596886)) (node (lf 123710025212121) (lf 6272559594774731063308) (lf 123710025212121) (lf 123710025212121)) (lf 3252619)) (node (node (lf 88521223397517) (lf 94565114363948) (lf 88521223397517) (lf 88521223397517)) (node (lf 13624729795) (lf 138004279656456) (lf 13624729795) (lf 13624729795)) (node (lf 132506789224625) (lf 909809593067487254) (lf 132506789224625) (lf 132506789224625)) (lf 94569274638376)) (node (node (lf 100616656707747) (lf 7896125297933001785398) (lf 100616656707747) (lf 100616656707747)) (node (lf 8117504253868195217548) (lf 138004279853088) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986864223) (lf 936842186350641194) (lf 7986864223) (lf 7986864223)) (lf 13691027532))) (node (node (node (lf 11074183301) (lf 9150539909450900865052) (lf 11074183301) (lf 11074183301)) (node (lf 7449600047) (lf 1008918473428697164) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769431) (lf 7305586267904576503816) (lf 66526963769431) (lf 66526963769431)) (lf 3391829)) (node (node (lf 117108525670547) (lf 7822239236948668891180) (lf 117108525670547) (lf 117108525670547)) (node (lf 33539064422427) (lf 136347495743578) (lf 33539064422427) (lf 33539064422427)) (node (lf 15235301538) (lf 8781343810401557757964) (lf 15235301538) (lf 15235301538)) (lf 3359103)) (node (node (lf 6375858207) (lf 918833286741590068) (lf 6375858207) (lf 6375858207)) (node (lf 116561924366468) (lf 1130514566540247052) (lf 116561924366468) (lf 116561924366468)) (node (lf 2007219) (lf 7969786161343779700768) (lf 2007219) (lf 2007219)) (lf 102266124582956)) (node (node (lf 97318121824421) (lf 8265105215404137693238) (lf 97318121824421) (lf 97318121824421)) (node (lf 1712209) (lf 1130517866820010022) (lf 1712209) (lf 1712209)) (node (lf 3178761) (lf 936856480001851454) (lf 3178761) (lf 3178761)) (lf 14362132566))) (node (node (node (lf 106507) (lf 1116978477548732444) (lf 106507) (lf 106507)) (node (lf 3959840787) (lf 1008922871206723668) (lf 3959840787) (lf 3959840787)) (node (lf 52232909840411) (lf 7674638242969750470664) (lf 52232909840411) (lf 52232909840411)) (lf 3318163)) (node (node (lf 84023517546408279781031942) (lf 7896125292435443646508) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 4094124077) (lf 1117024657037197412) (lf 4094124077) (lf 4094124077)) (node (lf 61030076801099) (lf 693635710636474388) (lf 61030076801099) (lf 61030076801099)) (lf 98962757812235)) (node (node (lf 11476983971) (lf 963869283418030132) (lf 11476983971) (lf 11476983971)) (node (lf 1477229060987322376) (lf 1130488178931875862) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 2007253) (lf 1044953871543894048) (lf 2007253) (lf 2007253)) (lf 12080332852)) (node (node (lf 32438747504683) (lf 1080963973644058678) (lf 32438747504683) (lf 32438747504683)) (node (lf 5839167571) (lf 138000520953904) (lf 5839167571) (lf 5839167571)) (node (lf 3227925) (lf 1071975465952673854) (lf 3227925) (lf 3227925)) (lf 868452))) (node (node (node (lf 918828892453707908) (lf 6863008542915004121128) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3557072917) (lf 1080980466318491732) (lf 3557072917) (lf 3557072917)) (node (lf 6376087639) (lf 8191237149027105013768) (lf 6376087639) (lf 6376087639)) (lf 3391851)) (node (node (lf 10470252690) (lf 963864885371519020) (lf 10470252690) (lf 10470252690)) (node (lf 4228358193) (lf 1130480481410842632) (lf 4228358193) (lf 4228358193)) (node (lf 7449960551) (lf 8191291198819703324692) (lf 7449960551) (lf 7449960551)) (lf 7114358795)) (node (node (lf 99517413499043) (lf 1116991671688265780) (lf 99517413499043) (lf 99517413499043)) (node (lf 42336231399437) (lf 137999044558874) (lf 42336231399437) (lf 42336231399437)) (node (lf 136356019486902) (lf 765703200279183398) (lf 136356019486902) (lf 136356019486902)) (lf 131953610063926)) (node (node (lf 26941055131661) (lf 8855392020763685584954) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510330785989) (lf 16846225470) (lf 121510330785989) (lf 121510330785989)) (node (lf 3260711) (lf 8191291226307494019142) (lf 3260711) (lf 3260711)) (lf 774704904525938716))))))
set_option maxRecDepth 524288 in
private def p26876 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x161c2188b05036a2de4788c15b03453c3e29d854b05113c3600780310262040a2ddc5bb0c893c2e36186538d6a194a77ac02d05561df2352c6a70d4918fe5bf819116d117ee32786670d91179635a863e805b1cd401681df0bca17ec77a8f09972a0c2c5ef4ef58322163c0828ebb002a02940fb853b0a9615042ca8229053e0a2446482a5117117ee0c885fa8bff152c2a0829e8bf7152c2a0829f0bbb163c17885dc8bcb077c2edcb7d06022dfa166c04b0b1e3aac0cb8ed916f5077e0ef82cd0322176a2f0c1c717fd176e0ef82f10a96150414f8b690efa14ec2a58541052a0a941568bb7037e071c14385da83bf14ec2a585410b1e077c0c8829f132e0bcc5b48295054a2edc49b81bf050d077e0ef8b7e8bbb0bcc4cb41df8a76152c2a0858f05e6265c14e81bf038e0a1c2c3893701bb0acc513402d805a163c3c840998ade11f42d5402d85e22dfc74a82f101322dfc0c88b69009207e40808bcd03be17745db8eab0c02197c2f3802d0c4a18ac365809701b2037409e856f0b5517760fc8101179a06442a58541053e17745ef81ff16760c2c75d8b948bbb14ec2a581bf174e0a1c496817313b9026617882cd0132064414a8b688203163c0f9409983222da402481f90b1e2edc2f08ba70382056c0df8b1103ea2f7c7828bcd011e07fc0298b3b0b823bd43578b550bba026415281008bc33a542a5853b02d60a1c0fc85410b1e005405281f516aa2f3413f81fb17be0ab40e385db8b0e261a166c2f116fd00b6178802c84bf0a445bc402d85be0b2c166825f04ba096c0ef85fb03f22dfc5888f07167606445b48ee3023e2e540998ef516aa012406c85e10bca1ab434485db0bfe0404755802d176e07045d34f07840607fc5d381cb17bd17ee5bf8f07172a3aec59d80850bf53c1e04685fb9e0a011c02985bf0b821ab435785fb0bba3aac5db81011676080c0ff8ba7037e2f7a080c58f1dea2d5405d810702013bd62c78ef49e0b163c00f802116762d5477ac0a50242040a30dc25d05ee0b2a2dec5bd0c35390e5bd84e117092d3e7218b04965b2cb45a78b2502122ca25a7c11102162d32596cb4f16ea0434596420984123bd45994f0397a60ec45e84f0182aa13340ce4eff8d3e17f277ec0d916c93bee047808915fd082610481ff1749170e34f85c29df32c5c1d88b149d73012c0d98eb881bf01240418ec301bd3bde360861a981b13346064615852a278a124c6030c2a092277ac1fb165d27a64f484fb13c53bce5de84cd180d184e30982489c770ea429141479dbe051a34bc5370b2638ec34b4ef18b561afe2c98e3b0d7d3bbe71586689ddb30241db8c189d5f14dc75786689dd7394c26146b78d6e164a774c03b00ed3b9e01880569d833b042fe4ee58b9e1ab42e34ee3806201da770c58f09f2287a76fc0570bb3165c0188033025d16d604185b50bb13b762e980829db7012c0268bba9db3053c0fb4ed782aa066276ac01503ed3b4e75d8b929da32f941d88be29d4f012400f80851d4d3b3e01980569d9b0ec46054ecb86fa1e92000c05300020362218c03508613b2601a80588c2b1abc30a4ec78066017272cce5901053b1627c87369d87178c760c69f0ba539662ea8e5901b13afe030806316f53a8e0918ea29d4f014c0418ea70b7d3af60d581a1051e036275dc11f1d693ae601080528baf1ab42fd45b38b66175a75bc03100b13ad62c781009d67028c0714eb181b2014c2f086ad0b7d3abe36086968b67065c2d986009d5b1b0c33fc6b50cfd3aa630080830b66175a0c8c58f1d5106260c4801103213aae0aa81969d5302ac08246138106184c753c6ad0b9d3a96083810902162d745a58ea3807201da750cc0f0762305a74fc15b03413a7620180d09d371b1c348c50d0b7316e43484e99806e016274bc5650b5238b671685829d2b163c08245898abe11342c445bb8b761aaa749c55f0b393a462b385829d1f03c408a4e8d8aca16aa745c5830aaa3a262db86a29d03158474045bd8b7a1ac635885929d0f135c1264e8587921acc24b4e838ae60d0c20d4e8184c20a2273fc57b1ce139f624c86b38cc216de2db86b30b2539e62ae83e5089a39e273dc5710b5539e606384089cef125c73ac63f0d6a1982739c43d0686381a738c55d0b111a6e34d85368bdf17bc320c6a70c81194632886c10bd939be32c86670c4539b631e8e6b8d821942350c6510d821a82734c5370caa1a9c34d4e67883618f4324c6c10c9139962c782d505ae09bc0f846178d4e185a731c015002e12fa730c5a70a16397e35f86c10d1539762ac843907be0fca72dc561050d0b662c782d89cb31a242f24e5784c60a1a72ac557098e394e2c9866d0d4e1ada728c3b31639393e1dd85209c9b11b41d14e4b81460332724c46d074d391e278859c8b1b15742c64e4583960162218c1cf00b110ae2188545085512a6254859c9c872c5c22f8b1c9c8311d42ce4e3f86d2118c71ec5930ca238ee36086b09c73057c0f74e378d4619ae35a866a9c6b0834719c5930c1a1a4c35c453d8a9214f42788e3188da1672717c36908d138b63508e2b8d821afa714c0b301fd389e17288f69c4b0f9c1f4801a9c4709142884e2184ba0bbc16d82c89bc337846e684cd1b29387e0af81a89c3b11e41f184629c3310f41e08e189c37091410645838aaa160a70cc34306b9) (q (ReplayFast.packedGroup 6 0x1654033837d0746163c4fa84ff13e503be04080ef01222bbc5dc4bc1853213844cb4bb9875a0edc6044aef81020ecc577415998223074270815897570eb45d4cb411e562f525a8cbdd1e562d2a577c0ef012202140478081075a0d9c6088be716823cac5ea82c509c20564047809117ce163c0288887038e306a0abc5e90c0618cc0ab41598b1e0bfc5df40ef81020ecc0778237026e020403080470106174435785e90c0618cc0ac8aef02ae2d42577c1590bea0202127c13700c2093a2fac3b70776303a0acc0ef046e018409b80470106174435785e90c0618cc2fa815701020eb47b74157858a08dc09b806108c2002c270836f03d607a41bc800702a605640ab81f90b4203d408382ed00d21a5c5758aef174700ec03f45f581020d441b3c3ad07763072077c08107660204077861d1f0608fe30e8f7081df3da411f813701023e1c07783670bea2d461db8c068beb020409b8061165e11842fa4b2f876e2eea2fac23f008e020c2c781f303ee07e40a7815d076e174c34f85fd0b9e1ab42fa823f008e2bd45f18ba90366008c0bb8199032e09641718f7e86cf08fc0308137008e020c2e9869f0bfa163c1a08367177a3bcc5f281b31db206621b3c061008e020c1888367176a06e62e886af0b5e173c35685f500c2011c2c781f303ee07e40088015029e05745d18023037200340bb809b04ea0d4c1a68b5117823a745dc4367808e163c2668351075a07dc5f3814f1eed03be0308047010602042c78f251e5607cc0fb81f9029e03bc1db8c070ba21abc2d785cf0d5a171c030804717522cf4011836681df018402380830ba21abc2d785cf0d5a171c5978023035e2ef4598831101dd06be02384cd035e3aa2597c5d10d5e16bc2e786ad0b8e01840238bab165e0c4400f80ef81de01aa7c3cf711f070edc5e84f7186a20eb45ea4f6981020eec7b483b7181d3da61a883ad18393d462e9869f0bfa2f7430e8bc71e86011c2c78f33035e05440fb8197002a0a3c14c80e316e518160d9829900010a5e119823b1769093e04e829901bd02067b48081043b0ec4605835107523062040cf711ed2309c0308c15052e023c042809117d22d1460c8bfd1e562f5c27082c50102308c2c781c70a3e221c12781bb043a2eba040c58f011e2fa40428b451e562f5c0488c190102309c5e1815503d6181434f85fd1ea213ec5128f818a3e308a7a8c081008e014476b44cb9786309c2c78c0b05ff133450f42979ed230545fe8f711ed2309c0308047026e08fc04185d10d5e17a430182970c3a2f5c27082c51ea207ac00380f4852f3dc47b48c2700c204dc023823f01061744357860317860a5c5eb84e1058a05540f542979ed22f0c7b88c2700c204dc023823f010611847c08be903660a5c28482ff1831132626f869685ff2fa40d980470b1e07dc0a783ab1d5213346054297847e020c2e9869f0bfa2bec2c7861305fe07e40fa814f1d52065c26584c9052d3e062e886af0b5e173c35685c71ed20184023858f1e5607cc0fb8b4503f2053c00f83679f0601ac1b380ef81de00327b4cf691f023e161d48bf707623cea7b4cf711f0216941d88c0f06a23da27a0cf41181d3e0e00f806e9f033dc422f8c170b4a2fca7bfc4cb09921a5a7bec5a5182d3dee1488bbc9ee30ebc7b88c1907720d446054b35811e021459a4f7983fa1a5a7bbc1b31d513dd61d78c189ee70d445fb45b38b66020a7b8c45f1ee20ed41dc8c069ee30ebc22f83b51edf0d446084f6d8a3e2ffa7b5cc2708322dca7b4c3a918393d9e7b18c168bcf16942f34f659742300475282c503f203ec00381e49ec7169460a4f51858a138422f846103d207ac57d85a105da3d427b0cb7108be2db27afcc2708be3a827aecc0f0b4a302a2d8c69f0b613d660018f589eb72fc45fe83b108be2fca7accbcd047230027abc41901b53d567a58bdc9ea72e440848b529ea305640ab86969e9f0ad47218b8c9e9b2cfc5a5845f06e713841b94f4b8b4a2f5a001c23700053d261768696801708dc1628009001603ec1b581ea9e8f16945f442c78b3e0b1c34b4f459d8208cc5e64f439e8608f411f8bb69e872f1c11d8c009e830d346024ecd9d9a305279fc5a517993cee1a88bf0857f0afc163859f1e750a5e14b86969e7b13845054ea99d52066279dc313062a1a5a34cc5171715180635a86990a6d173603585cd0c0121fe178887e9e73055416281f903c93cde179898e9e630bcc7984f35808e06bc01180529e672f747928bb08def165c2a0854900c601945c88bd31e060ec41d48419086612c45ea84930ded3b0611b822f17bd3ac61818b9c8bcf138460a4003847e2f72000c0470002197c3008197000e000c7584001808e17142f3800083373b040cd4f318b1e0bc44c84f2f8a2e1412796cf2d17193c960ae8f248847108c0724f2d858a2f72795c58f042a07ca794cee501053c9e35785d101053c962c7821303e93c8e16281e49e430f8c23c84649e3f2acc1b48a469e3b018c0f24f1b8b2a163c78cc1f7045518762c78f128bff1ad430e42b5805a06442ff8ef4805b0ad45a6802d03563b1c582802d03563c640dd8f1116ed3c6677a854b1e2f150414e4f1586a22e0a31dc6070b9b197c2e645b58b6a18ea789c15f03ed3c3e3d980b90e310ad605a8f0f005a06ac29d85410ece0ad413f87ed16ee) (ReplayFast.packedGroup 6 0x3d040fc81ff008201dc5a541b99e8e3d0c506823f1db2020403080470b1e06e45db8bcd180206cc2668abb1d52053c27c861383ea07e430941b9810200145068f47157a08fc03080471e86020c76c8f4917660ea40dc831117793d260408005141a3d1c55e823f00c2011c7a180830ba21abc3198ed90b1e0eb47a48f399e7207da7a4cbdd1e7e087255ec595177e148c60e84cd1e922af27b1c0811ea3152c2a08f3c9e8f0ebc50680810a9615045fb8f3d853a3cc279cc14f1ec53b660028ed9141a3cb65f383ad1e713b660028a0d075e2f9a57ac2c505322642506cf47077e00142ca8af50a460d440408f3d0c3a3d6476c813714193b666008bf1179a14241d88ed8941b018402380830ba21abc31986030bd218741df80050b2a2bd42918351010203b42c78a0d076e3cb2506c58f181e2f4428482c514193cf67a383bf000a165457a852306a2020479e83b7027202041a88af5077e00142ca85231e8e3cf41d88f4300c2011c2c78f5118022edc5f9850903662b0430984e103f207cc5e64f5181020d4457a83bf000a16542918f3d076e163c7a881f7029e3d8c7b84f6d8b4a2f0a7b1c061008e020c2e9869f0bfa02040d98197051e3cc27a8c061008e020c2e886af0c66180c2f483bf000a165457a852306a20204076858f1e5b171c2d28ea117ba3cb40058a0d07860db279ecf3d181d3d1e0028af506a22f7c5f18bed000a0edc7a34af586a200140408061008e163c7a88f630c3a3d141dd83b5077204e457a8c0718162fc45e88083058a174450586af09c6168c2f4860301f6001c050809f1ef207927b1c3511ea2020403080470b1e0eec1dc813917762fc411d81b30106174c34f85fd0a0a141c30981f91e6207cc1478eab17a13d4600283b917c53d2627c8aba9e7b142415f4f3997be3d1c5f64ed997e613845604bb989f2283215fcac109fe2af2002c2bf000a08fe09b80ef0271001611f82bf000a1874040837197720dc46028c1f1d3b16942e34c1f97ee0eac5f84c0586e230741d58c0e95fb2f541d58bd086e30ebc1dc8c08847f0afc002861d00c2011c1b88af31eb2020c2e886af0c660afc57980050c3a0204030823f043a0eb41d9836706e63042579c3bb1ee90dc615f80050c3a0204030804706e23d6404185d10d5e18cc5798bcd15f32fdc60083a906e62fca579c061008e020c2e886af0c0617a415f80810b1e2bcc1628a0b01f603e42d285a3000e028404f8afd183a0ea40f28f7d05da138c34b4af38b4a3d421b8c0610b1e0ed41d78c1117ee2be41b88bd48b8f163c6058bd7184e0ec41628f3d182908760408061184e2f5c10e8c1506e70c441b942bf86a20afc09b8139076e2fc215fc351000a18742e38f5901020184023858f010617443578633180a2bcc5e68bf118020ec41db8bf317fa138460f82bf14153016002861d0b8e3d64030804701060d44040858f180a16945128c03858a282c27f8a08944b3e0c5eb423f8c3a08fc5eb45c7800a18740408061008e163c1dd83b5077204e41a88bf115ea2f446058c0706e30b1411b8a0b0106138c2d185d10d5e17a430180f901f6001c050809f1e92079209cc13702722ff20f1c3bf0b2e050424984b103c50c3e5ca82371721078e2c78a071562078c17c8bcc8337066c041419d846a3aaa002c005033a2fdc5db808107560ebc5f88c01099a2aec27c8f6d15790676002819d0102163c1d6836717722efc26682f114110676002830f1e8606747ae83ab062b30642d28c1c833b3dc409b8061008e020c2e9869f0bfa02042c78315099a282416282f70b4a2f5c76c819c862b04dc03080470106174435786030bd202042c78c2715fa30747a883a91efa0b140aa8a0b01f203ec0f2831389c6168c050809f1e910c3e00283af01ed0b1e2088e9c81ef28942824005800a03dc1db8f3a800b03dc1db83bb1e8600141a88bba800b018409b80470106174435786330c06173c35685c707660edc040858f06a217d46038c0306e20db427080051e7103de1a8808100c2011c1878bfd15e62fc409c83b107722fcc7a18c010106173c2e886ad0d5e171c2f48633183e00140048313062a03ec07b82e11ec60b1c5e64f638b1e3cac0f98b3b03f20df40374c1f86e60db45e6837d1e562cea187c3510102018402381371ede3d0c04185d10d5e18cc7ae83b1180a0c3c60f83731ec5307e2d28c1517ae0db4795837d16890c3e1a8804701023dbc03081371e86020c6028f5d0ba21abc2f48f7106b60c3c00480fb058a307c7a9c411068d307e2c7824f0b4a2dc45eb8c1f03ee109c7a94c058ba21abc30185e9026e01847508f51001630127b8cbc30b4a2f1a602c5d10d5e18cc2f48137010201847508f5106da0b141bc837b06fa03e46028b4b020e00f403c4f6f826e01842c783b50772301c5dd823b0106173c2e886ad0d5e171c2f486030c66300c1b6800500163ce65e88f2b03e62cf40fc806e980708ec030837906f60df46018b3d1e5600f45e88f3900f52cc65d98f2b16613da659d8f2b17993d4e00a80e49dc3152c2a08e9d853a03a260dc54b0a82306c14e80ea983704dc030858f002a025c05181f701f603dc1628f5295df020c76180da944b145c60d40ef875a2fda040c0ef01020edc5f880ef01020eb47b94a2193ea13ec51249f58b1e3b8451049f38b2e))) (q (q (ReplayFast.packedGroup 6 0x760d9808f000a0ad4023858f0106173c2e986ad0d3e16fc2fe801d16be0a640cd819709ee053c309401d8366023c002801d01463ae45a6401d800a011c79a805316ee0074012815d00360c5c5c042fb81b203dc00282b505f6187410e8191037228340018367043a163c08280970322001415a80470c0a019404185d30d3e178c4fa8a0309c23dac06d4a03808e3d5c5eb49f594062dca302c04717a62db460a806308322bba2f3cbe5179213845f642fb800a0bec1b3805085f703dc06c8f4305f616be2c78105012e00540c881b90b1e07dc2f342fb800a16545c68b8516f213342d78051075a148c17d89f48b5f1334032800516fa06cc04780470522066a1b3c35106cd11763028b6a847f117434b41b9811a023c7698b34835f0d445c340d981ee0014023858f075e0eec1dc823f00a206bc0c88105002a025c05281f7157a06e45f18c0716d62d5c03280210106173c2e986ad0d3e16fc2f18eb900a603642d78bba8373163c0d78105002a064450481b8957b3b047a28bc88373163c07b81af020a00540fb80a5012e064400283bb00a20ebc11f8047052e06e403180830b9e1ab42df8351047e2efc5ad8eb917cd06be00283af07723c545c340f7800a0ad407b81af18022af42708f8517e52af60d7808086d70edc2d28b88843b00147a741af843a06bc07b861d06d606442c78b4086d7001415a8b87171a0ea472141af800a08741b3805101ee0ad42c78f43035e30141b58191020a005404b81f715fa138455e83b10752302255ec5e7047e0eac603436b970e0eac5c14367800a0ad42c783ad06ce0ecc5c38c11020a138400a81f717a906be07b821d035e0ea418a41af800a014407b8f43056a163c0d78191020a005404b81f70bce02340428f5506d613845cc8ebb167d06be00282b50b1e2e345bc8b851c8601947928f2b03ee2ddc594814f010a06ba10ec0f7000a163c1a8821d00a22be430e8003157a06445a0c105002a2822597c5a51d992be60028351043a014407b8f4315f1087600282b50bea0edc1d9821d09c2301a57cc091008e163c55e8191020a005404b81f70bce0d941d88f0317762dac03182991cb1179e00282b5008e06e403180830ba61a7c2f18af909c22ef42f38b6c95f3011c5b985e7178d06e602381b917662d94032829901063b0c77e4abd8122001415a80470b1e2e0c5c683b11c862e147928f2b03e601945bb8b2903f2020c011837d1dca01ba506c13b16e62db4501c4e116c9179e14c80d886d72e8475d8b4a85f32f742668bb281ef0ebc1b580f7075e08fc00285410b1e15241da83bb077201442f38351170e2bcc6088191020a01945b78433012e106450182f91419179e00283bb00a20ee41d7823f008e163c10e8b8300c608dc0c8810501062dac04b85cf0ba61ab434f85bf0bc603642f382991775283617b80de9413152c2a0829f0351225e11d8bb281ef0ebc07b836b97ee0ee479d40f7875e03dc11fc005011a02140488b9b16823aec5c340f7800a0eec02883b9047e08dc03183af008e163c04185cf0ba61ab434f85bf0bc603dc2f38351170e2bcc0c8810506d62dba2f3c005008e163c5c18191020a2dac00a8097014a2d5c01085e19d7a014a2d7c1ab051e06821b5c0971ead03de11f8063046e00141dd8051008e020c2e886af0b5e0ee41da83af01ee018c00282b5008e163c5c18bbb180e04140aa836b012e0294006802116ad08fe1d7823e810300142c78b7f01022f3211fc3b9043a03de1a880f6843b00142c78b8301022f420dcc0050b1e2e145e980819daa0412028c13b027e2dc40c88b88800b0014048808f03723cb411f8081000a023c04280910372087450483a90bce30045f984e100a2178444b45e7810200140478085012206e410e83a9047e163c1628a0b075a179c04081b91412163c0288885038e30aa504c23f010200140478085012206e410e8f6318020ea45f984e107560afe5db8c0117e2133455d423f800a023c04881b91e5a0014042809103722d445d58f69047e18747a5423f800a02145988091175606e45a88081000a023c0428091037208741d58f5d099a2aec27c85a51f020afa10ec58f17ce2fdc60e8c03175106e61d780050122021404780810b1e2f9c5fb8ba9058a1e22028c051000900265fb854b0a82163c5df829d05222642002ca0d010206e430e8371157a2824506823f00c2011c76c8005037218747a280830ba21abc319808115f22af45048a0d047e01840238ed9000a06e430e8f450106174435786330c0617a404082c501f603e400480070136041c0f281f903fe07ec5978061075a0ea410e8f4d0b4a01dc5ae803f17612cbe2c78a0b0b2a148c5dc8c1c957b3b640dc861d06022f32504ca0d047e01840238ed9000a06e430e8f450106174435786030bd2282455e83af17ed2af6506808100c20b1407d80f9000e026c08381e503f207fc0fd83af16b62d045d6803f00ed282630e83af17a906e60dc8a09010228340ee8370941306e45068c1f03723d1c5048bc7165e3db2504ca0d047e3d1c7a18a0903723d1c0408bdd1f0e3a72504ced90b1e3ce20dcca0d047e01840238f471e86020c2e9869f0bfa174435786030bd23b641a081b914120b145db8c010366133476b4a09810201842c78a0b01f603e450480070136041c27f81e516ba) (ReplayFast.packedGroup 6 0x847a7854b000a0a8c2c782c5005a2ef45b68c171de60a644ca402d804200247a7854b0a820014151802d075a020204bc2f31039020616280810b1e027c04b8990813f027c050c29316c5027e2c7829916d62dcc4fa82fe812f165c2ca858f132e13841b4898b074630ac018805c8103000c2c78b0b16062f04590402d858a025c22f80a1184d00860048f4f0a96150400282a3179a2f4c5d98b6517ba0a6401083b71e9500865ee8af10b1e2f4417c8995139a278c16182bd08c2168426440098a96150400282a300122dfc5c28b7b07722de45af8299005a138c57685410b1e15241dd8b8308662e2420c898f137a168c15d82c1047d002600280090772152c2a082a30a920eec219802101022fcc5db8bf117fa2da420c845f052a26f2040c5490a820eec21983af0b1e0b1404b8f6101022ef46038c15053210644c740978b1e1e22040c5970b2a163c7b0845f17860a644cb836913163b9c1d140218a96150415180030b1e2c2c5818b11169e2bd2004c54b0a820a8c5e68bd317662d9414c83b916ca15042a483bb17a210cc5eb841908be26f2002c0051e9e00140408597001200847708097076e0eac21384ad028d025e0048ee1013e12240a540218102001400480211d7e03bc1db83ad1db6025c5f98bbd180e03dc60b80830ba61a7c2fe8f7b1e01025e0028ebf0102002407783b7075a11dc010858f012e2edc5f88c01099a138415f8a1f01e23b7c43040979db6163c1628135012e282c2708ba10126020c2e886af0bd2180c7b280f8826b05647764097858a3b6c2c7809709c2055c50f86af0ba2020c0498b8f099a2e5a04bc54b0a822f1c5d081550126020c2e886af0bd2180c0f281f91d4a03d404b8133853a038a077c09f06820eac0778597096200840998bfd1786309c5ce8c190b8e012c0498f2702ad04ce22f837102662e54600849309c22ac2099c58f058a169450384931741027e1de808f013e03be7b38bf2813f027c5fe8c27058a028627084ca813f117c04f82bf09c2300204fc5a51855023e0e8801d8a3e136a004c0030b1e2c2c5888b1716420b142708a0b169e0edc17f8b14800b0014001800900162c12004c3bb000a02042a585410b1e00740048bfd17860b1414e82910ed900760018b1700173b7c0a2400987723b6c002808100423afc22f80090d5e174432d808300163b84208808f090d002e22f83af0006152c2a08b1907960b1c243400988be0ee41dd83af0c6603bc0048bf717e20c441b6837d1dce2cea004c3bb01de18cc30185e908be0ebc2c782c50016002400e8a0b01f603e41b681f90b46138c050809f020e0bb41be8ee315d61a5a077c6030bd2117c0018b0b16222ba40aa82c503d6007407d831301f100161d7802101de2e1c5ba8093000903be1d7808100420eec00280db01ee03bc5ce809315e503de6088093173103be162858f08be1e2206dcbf701262e5206cc003160e024c58c408f891a051a040c08117ba000c5868f3f17ae28941d68bd506922f3c5ec803700bb074402e408197a62dec5e6854b0a820eec5eb845f1e7900860108237046a2eda010c897179900161dc8edb07760ebc75f8083000a0204010825f16fd00861dd80030042023c58881d117fd023e1478f311ef6117c1488bc280430ee476d80830ba21abc30185e9004102061dc8edb0106174c34f85fd01022de416681ab0d32094a040c3b91db6020c2e9869f0bfa174435786030bd20eec2a58541053a00840d58eab176e2ef45e1802588be3cc2010c3bb04a6093428b81f9003a0b145ff401d83ca001c0aa80fb177a117c5e140058baa1a2432e85d10d5e17a45e68bd316f62f545eb8b9108be124c24384111835000e00280470b1e03dc0018b7f0c7e064408281b9002a025c00e8bf307622fc41da83a9076602040fb8f5917fa018c09e80d90105007600280030c7e2dfc2c78105012e005407b81b91e0a0ad4032801d176e18745e68abd09c23004010813d07762ff2010c04701b500760328005000618fc5bf858f020a02945aa8eb5020e03dc0dc8f0517be3ae42e086af0b92007409e813317fa2e540778ebb16760df4036401d81ee000c5ef800516fe163c08280a516aa06e475c85bf0d5a173c1188065008e020a001c0f7000a000c010861d157a0ed40128365003a3a841d98b2e803b011c2c7808f003a04140dc809707520ecc06c808300c6017c5b28bd716663aec37b40d9808e174c34f85e306a22dbc7ab8c18811f064400e402180060014010802587660142010c0f7052e000c1d88365000a00847688b831776023c0c8845c8043000c1da835107520ecc18a401d800a0ea40d74003800a0ad406c801d0c3a08740c88a0d01b2007430e821d0b1e04140528097002a03dc0dc81910006011c0128b6d16b22f4c010806301b7020c02385cf0ba61ab434f85bf0bc61782012c0d9003a187410e858f020a029404b8017002a03dc0dc819100060bec02380650106001415a861d13ea011c2e785d30d5a1a7c2df85e3004a13845a98efd00420a3c02981ab034100962e9869f0bc6011c6078f5301b5007617d80d901ee00142cb85951e8600740c88025027604d40288b6716e62db45b083ad1d76148c5b783a3164e1424765402581b23d0c07b82fb0b5e00760028b8d043a2df45c28b8316f2019400e83b700a1)) (q (ReplayFast.packedGroup 6 0x140c8854b0a820a8c00380570066165c2c78f0c804b00d4722400781da3bd4001858f162e023c59084e1161a07dc00a8e94800b001c2ed8007000a18747a78f2f1715001e002802500de00940038003009a2c42012c005004a014401b81c906022faa028c007006e01360a285d900a900de012800306022c3a012c00501b218747ac803700a20b1409b861d1d7e000c2ca858f162e2c8401284e1075a282c0ab83b70d5e2c542e88311009a020c0e385211441020e0018b191642138412681f903d2181c32f8635078a0dba01bc0050c3a000c58681c51d6e001430e8b3300062c345e985970a76152c2ca8093174a0a1c04180330bb200dc5a98bcf074a043413f837f101503660028051011d024e0e28ec8811f000c7978b1e8107071402c406f80062c440e48bfe800f01bc0038f0880df001c03780de8103056c0c5406f800a001c037861d01020b1402b85970b2a163c01980310bb200dc59683a5104e20b41b48820805b072402c4007800a000c00380511621001e0028003000e014458b4007800a187475f8007005a01460e2805d034501362c78083009a1ba42708c0e805b04dc30e8f590006163c5908b0d09c20b1450586e902ae1abc2e8808301b200b4001861d161a0b14270858f144100b628f8b1e800f0eec003400b80062c7a003c0050c3a3afc0018139000e2c445f98bcd172a2ff40e2845f001630047ac84e10df203e45f883730c661abc2e88083010e3adc59d400b97fa000c58881c5172a18741d783b917ee036c5f881e3009a0c4404185d10d5e18cc1b6837b00a1001e002861d000e30545e982c51efa000c58b81c5182a2e642cb858f075e12c4608849300aa00cc01885d9165a20a2003c0071d6216941818ba0800f04e4002861d1d7e14ec2a0858f075e002c1dc802d011e0714126825303f2145c2c380f7000e024c5c88b9d058a117c50782b7110903de1818b9a800f020c2e886af0c0617a4611845f17b20b14791800701f5023e11b830f17ae2f5422f81e2805b165c258858f009a2f446058c09172e0b1424986e68017000c58682c50059001600580050bb5002e001808f1622002c07b4135806e015a07bc08f000a3c22079c5710d2d023e0798005011e04d41808595075a148c2a585410b1e2ed414e82910bba0bc407b400d85e2003209ac30117d904ce2308696811f03cc7b38005011d0096001802481ef13e44cc40f3800a028400283bb011f0c0404740df97ca0c145cc40a186022f9204fc3031725023e0478be880df000c0378b0e811f117c7a8408197920c145c8406f860a2c1a02ec01100b1014674c8bee805b165c25880030b1e2d3c58e8b19160e124c503400d8b1e265c4c88369131500261788994800b00240068b7f171a0dac002800d00122e345bc8b8516fe3cac2cb854b0a8216545c184cd00a20a8c5af8299011e0e8c2d283ad171100362c7800503ee000c0068b1100ba2ffa006c0610012163c00281f703e607e47958f2503ba152c2a08137001a0d041db83ab005a0144151805d00de2cbc60b406f8b2a14842cb83a3010201bc04f82991789027e04784ff13d101be5e3829900dd0176008805c80df30745a88f5f06fa2682016c003162e000c585804b005900360048f430b1e001479585970a9615042ca8051054601bc23b83ad0746003457b8bbd16da305c7798c11167e0a644e689e3132a269c04582bd049e02761f18e3e801b16542cb8f2b0746163c0f981f903ee3b6c0a781dd001a0274050829916de2c9c17b89f2813b3cac0ee808f013e2cc404e8bbe811f023c4e6409f899a302459e809d86fa13fc4d4408f93c60da44d3400d80c22dcc60e8b511e66303c04e800c80df00247b3858f000a3c9479581f303f20024030813700de15041de808f00a2152c15180df013e3cc206fcbc50a92150421980df139a26f46068f6b181d037e2c7845f08c2309c57d8c0d13c6265426f82c3057a168434b406f9db6000c58b802d075a01ba028c58f000a01440fb406f80062c84012c5a5163900262c7800503ee3cac2cb854b0a8216542a483af07460eec1dc800917122e0c5bf8b8516f22e1c594805106fa0a8c5af8433053210644cf4009800a0ee41dd85950b2e3cac1d783a30b1e07dc0ee85410a9200245f98bf71ed22ff45f8805106fa117c5b48433083228c2004c06100120ebc002858f03ee3cac1dd8051004a2ef45b68c0718222cfc60a823b0532027420c808b01bd00961dd85410a960a8c76d80611e560ebc2c781f7029e07cc0fc8f25010202740128c1918162ebc5a2800d862200a41be808b00de00342d885ca810316542cb83a30b1e3d845b78b2706fa27c417b89a080a300542a58541026500b60018b0b16322c2457f823b00520df404580219e5201ba002c58f000a00247a7813702722fcc5db8bcd18020edc2708bf1057e13340798a1e801300245bf83bb00a100261dd8138800b152c2a08005054600247a78021005a02045f98bb718022da4270829501ed03e60018b1106823d6c02c803300621764596884a81ef0d044e783b71eb502060408c170b4a0edc60a40818a9615041518341010203be14880a0813f117c7b0829917850206162858f1322265c22f84e10bea309a016c0210012152c2a08005054600b45f98bb717e230045b484cd09c21852016c5410012) (ReplayFast.packedGroup 6 0x42465c466d87c2199e28c86b68ccb1754182465f99be0444659465d8212042c651465b821a331232cc15f0345193e01e807a8c9b13fc2db86c30c71059e0f082c882cb05940b385508c8b387421f84790ca6198424c463f847604fc76e463b8c76123c24a8d508c7737dc2498d4e8c7315b42d446378c6e31940da8d8a8c6f06c40de8c5488bb11bc22583e508b918d625d83668c673c2c23241e789c2079a318c03f01a101260248aee8c5f010c00d462b82a6080c78e462989ce18960ee80f68c330a2c3648657046613e427286158a5a169a309c1e109f23692308c26901ed183623a80750261182e71585a68c0f0b9c41146058526343a301c4b905ad17f61ef8437061d17e625c84fb05ae13442fbc1e90cd117c61ef85f08beb12642f9c28d0d9117c621b8099061e190436245ed88d6167206ac46b02ad033e06a800f019d17a627c85a88bcf08cc2c445e38a8a39c22f0c2f90bbf0b1c34045dd82d6396a19fc4f106730ce4009833e8bb7072c2dc85108bb31a1c15a82fe8bab0a1c0ef45d38af239c22e8c47b0931173e2f2866b05f214c418245cd84c606ba2e4c263028d13a635881eb09d1171e2be84328b8715f414f45c187ca05622d9ce33041d16c60e585af846613aa2d0c3e5032d164e2b0859c8b1710d4256458989f213a22c3c19b0a7e167229dc661092d14de23d84668a3b0f8432a85198c820c3a14bc29703c5145e0c083ca89c703140a744df83d61ac2265c445061e0c1405a832b02620e9c0a083bf0939132606381ae823302e408c44c79dee17b2262c6b104b63bdc16744c384c603da260c25b059d12a60ae81f0894b01940318460890f031c09c440b8d4a1a02006c40b001a0a546c84461897613aa22ec0c7032d10461f08468881f11bc098440d881a36dc1ac8db0881b0d341a98db4806300c403c440b801a347a204c4f10749079e0fd815303cd04de030804b047604dc2d9440788e23a4a1fdc4730b390fe619183210aa10fde236839c87eb0f940ab43f387c2118a1e5c2611cb5049e093859c878b14742ce4399894a05221cbc0cd01aa029c72d40eb814603aa1bfc31d06790b262de82c886fb096c164437b8a3216721b9c129072e01e215fc019067509262ae859c80d718ec035422f857e078a0f3c22f0492079a056c015015a051c0c74371851207121b5c06b06d6172a028c07900a2052218ec31d063615421b7c2230b390db635f85a6854315f414e429b8536151c150436b8b86011a01bc013006d008602f802080a7017c7534047808e014a1b3c557098903d603080f483cf018c0f3406b80be01aa0ccc04b033101b602f806c8507156c14143158ab20fda189c55907f50c462ac83f8861f15641fa43058ab20fca17fc2e51c350bee2ab84c685f3155c26042d78aae130a16ac6a70d350b4e3538678859b1a9c32642c78d4e19b2162c6b50c150b0e34f85f685831a7c2ef42bf8c5618a215ec62b0c490aee3158618856b18ac30842978c5617ca146c6670cc90a2e33386588513199c32742878cce191212fc6670c71093e3338630847f199c2f842338d261a0a118c6930cf50876349863684131a4c31741ff8d2619ba0f5c6c10cf907a6360867483cb197c2fc41e38d7a164a0efc6bb0b25072e35c8592838b1a7429b419d809606720dcc4731cf106ce2bc8588835f1584145419b8b1e0b520cbc55f081106462af840e82b3157c20541578abe101a0a7c55f0819051e2b082888273158414641018aba161a07dc55d0b1503e62c782d681ef163c16940ef80063be206fc5611cad036e0018b1c81b3000c58d40a180062c6204fc0031629024e0018b12811f000c583408980062bfa037c003160901760018b1080b31a4c3064051873212a201ac03500ad0136278839c806f00640c74027852a0002006c29105263432003c47d11f50016003800501422fca002c0050a9615040c8829f0b1e041400a81a9000a014475d800d16763ad408e8b55004e03b431f8049000e2f7c0018b110b1e041400a810700ca2edc14a81b1006e01345e681011e36073c5ff404d8462022475581ff0b9900de006800500060164588400d80a2001475d854b0a82064414f80070b2a00dc026861d04520174006806f03820824149858f01070bc445e406f800a001c028803700b3163c082800f00b100360028191000e014475d80ed0a96150414f8ef5009a187402e85970b2a179c149800d075e0e8a02ec30116cd0136002854b0a82064414f800700a200dc75d85970b2a03bc026800c80a3001c78480070602027a026c135074900de0328eb5023a041c75d819100062c3c5818efb15fe2c0411980490276009c01b8f2900d500de00181f903fe04045864007800a03b4003804d03be071401b404d800e00140c880ed0a96150414f8ef50342017401bc0070c3a000c58b8b0d011e13845904007800a064407680030a76152c2a0858f0546001c75d8eb5020a047400a8051009a00dc31f8b11176e2cec5aa8bcd03963c1c1448ba71e360a540374037832203b477a8ebb0b1e041400a8051006e003c02b406f84fe229a028c58f03ed01362c78005000e041400781910a9615041518003009a0154588404d8b1e04140078ebb01da3bd40c88059006f000c2cb859516162c5c5818b0d053213845908775075e0da41d1876e800f)))) (q (q (q (ReplayFast.packedGroup 6 0x45c4b84bc592a225ac40b8b6d12ea045e1f0814308f6045a5cbcb9712e1161e2c7858697870ed42914bc18562227a43dc87b130d08be171822f0619177e2ef84ea97532ea42524a579666295a5dfc343099d2eb61788a1c89d32ccc5d684e8977b0cc472e4bbb886a39c2164c82d04b60b225dcc5b716f12ede27c8e96976b2ccc26f8ade97672ccc26f8a7897632ccc26f8aa0975f0a944f54bad89f225f25d5c2330d8e16a2262c55b098a27f25d4c2d50d012e9e2aa855912a92e9627d8638974309041164b9d85c6179a44dc2b11135179e59981cb0bce2b2a5cdc2b315a52e664b8881112ea155c5cbc4bb05ce16c25cac2b3159920a616e82eb10512e4e15489d4972310e43dd4b8f90a62b2454b80b9066210e467b4b8d82861aca5c5c2b314f52e261598a84970f0b74175882c970b16dc5c1c6a3134d0b3e0f181cb057a08cc167440b88163a425c0c5df05ad2dfe1638b7a96fb0b8c5994b7b866218d25bcc6a30b052dde2f2867f060a14c42754b7585ce204a5b9c2e3101b0b9c4064b71929a25445b7c55716652db617388168bdf02e45b685ef06252db60a1811496d702e40a182f319c92da60b88e5496cf2d8c5998b65887a295a5b1c43d14b12d860a18d6096bf02e40a18ce896bb02940694b5b8f6e10fc3d44b59897613ac34082c706620d9a5abc4ff1ce5208e16e82eb104524ce4a6880d126625442ab84bb05c216c25a9cce919fa124c6804b518ed62d361568754966712ec2d84b0d8566219231dc58910310fc621a8b0d091e125431d83f119d52c365868df109223532167c4eb0a6612ec1678934962f111421b896290130b9c16d880890f70adc43d4b13926e0b8440b44df89be1622587c9a70976102c2754b0d87e233fc2488ce6960711143b5440f88de103a056c0a3015927d62b68b12804f06d40134999865e2662343c2df0d0d18fe025863e8e070efc58b46ff85c23a3a377cb0d161d186627c86188ddb157c4fa46d980862cca36bc47516051b3e1798e7a8007000c728438585ba0e121b9c03906e51b3627784ed00f6004c1bb460f8632053a252c4bd09d50e160308063098101961c286d7094a019402f80630db21b34367860f0dfd1b3636b83850db2156c03280630d9a1b6e25e85b08db30ba436784a500ca017c36d8b530db11b6e252806500be13bc5a987008d9f1c0c27786da870b1b5c1c286ce8dc7151c07b460f82e6083c5a8860e870b1b8c252806500be1a1412f83c307091296252855b0dda13c427686d90e021bfc17484df0dc7019403185888b6709a414e44a58b66156c37184f1094a1b6a371c55b0dde129625284bb0d0208cc16381cb0dbb09ec16b45b38ab6017c031817305d216ca36bc6e30dba1b5c36f86e10aae129425d868103d62d325aac4511ce11b76032805f09e21b725a6c2c705ae081c35846e380ca017c5a686e309da1b7637086dd0dbe2d4e252868516a3097c1978386969b1b845a686e10cfe1a3427c850c969f0cbc17d4b4d894a1b7a5a5c2630335181e16d8606968b0acc3ab465b866618d2088c1110cb634c25a0c46b032d2cfe50387c908fe340259ec7a506661ed258bc351162d023654083331499007e00f808c96770bec59ac6f90a192cce0e68213166305740c54b2f8aca38b42d3436b82be07c2046c08506d5011e0468046965b09342778252965305140a5824d04a62c1e2378b0682b7056c0d44b27807a01da590c471029d2c7e1a48c8e963b0f8418246b38d66127258dc4a70b390446088810919752c6619884391bcd2c5e6f583571c0116d623985a087a316d41e84b1583c23882589c4fb099d2c4627d82f30c7116ee2dd8582961f37ac1ac8e04961b0d341a98df8961732241a58c8096130d2c62e4b0789de1672582c5611c812c0e2788075074d2c065808c37185a042c61a4b01960230c40868c40960304440848c2e95ff05cc17d4afd89720be257dc3df1d052be61ef830495ef15ec0804af5933e14ea1b8c57306e23a0a579c15f0cb2092c0f84af183ee0666134819a82a3054411e819895df11cc0ab4aed80260064712815895d71c74159870895d30fac55ec3270aa128962b08e46881f04b420780a5020928860e5823309c9283e311828b08c928361198656941303941514a078ec61c5405c87ae8ca31cf4034870a822f119432881169407163c2ce49f587ca15f42a849f387ce0cea4f8c33113d312ec17c49cd88de12c24dec32f05f1186623d86190a6214bc2728ead0b4d186623d8619131d269e2b28582933f110c19885ce87df14c41f78366933312e417c8383132f097c338438980d2072c10e8388932b15f4214499189f2178625d85e109c9263e23d8462914f13c403a8228912f00f403f488589fe134237cc2c70d1d1bde69282911a251ae62ac825d0d711ba669182951b291b9e1e0832d1be11b0622785d28d7b38ac2d446bb85ee184a35cc2f70cbd1ad619982f88d5f0714356c28706091a9e23a83a28d3f02d4097469d88d6112c2d0469b89760b5a34cc3e1061d0a660f083691b3a345c14c8d808d2712ec0f0836909d5191e15d86468d13072c2dc850a8d0f078416784e704661882341c1cb0cfb07fc17c467b8d7e16a232fc2df02cd197632e865e8cf30f8423d8e3e8cbb1974672810d1981197e32f8d2c8ceb11ec232466f8222) (ReplayFast.packedGroup 6 0x20f231dc1dd0c762174426856509760f8427586810d0a0b5414582590822207c0768af08c770bac05c8b330a322adc1f0830f0c8608cc2528ad68a3310d421d8429176113a643382eb176909de3d9853d09d209dc42d85190a3b20444d34519886a10ec214884284ef14f4175851904ee1ac228ccb85086a10ec2148a8c89d32b0c43283e105d602e435b86b10c8239ac1878463086a11fc2148aa884ef39ac2f3410f805614f413b84e9101a14f428e810f103618ec27c856504661b1c17e85a8821f14f408785190b121a1414585e78a12104228cc967161e10d421d842912ad043e4b783e10b121a04342864105161044231810f08fe0c3c28c89628a3b25b440c897d07c212ec27586810d0a1904145841108c6043c23f830f12c2146621a842884ef261c4b5881712a215941f082771772160c35185e50ca6229213bc435087610a44af402b8a3a156c42588350ab600ac2f382eb10ae214442a88470b12159425d83e10d0209dc16a402b8056146443184450c322122579c68115a3190413e830e90932c3c42448638c32213a28cc55b05d602e45da85b10d6e111420dc5310a3100ae015841b10b900ae2ad82eb01722ed4599844500562ada425c55b109629bc5428a6510760bac3588b851cd610d421f898f14b20aa41ee8995136d212e3eb8863109604fc43248638ab60bac42984451709214e5d08ac28a3b1474579876110a6218c2228b0f0c32259a560c4eb0d021a944d348a58822043c18748638c3225ba429c96d12fa1bce5e283f08a3b261c4b58975027e2542284c0ed0335046e14b811a89fb12e434143cf876a0ea42ae80870b1e0d941bc859d08da00861c8838f004108be221802b8a3a0fc2010c1dd004222942ad802b16e62eca015c8a50056156c17184df15a100ae2ad8b9c804305240ee81f916e2156c4298a8314de299441d86f308f6050c6ad8d611aa2331c1e784fd0a1200ac01082f5045d214e0ee8b7105c6156c0a488631592214c5588a7f866202e41f085d50621218e171855b10c629fc0a1844307921aca431c86315b62f4c5604b7197322db45b8896b0ab22e8671e83f0972f095c0cd4b958d0219041698311061e0d2c2674b6b8cfe2d9e346850a96c30f2428549cb88fe272a5afc56d09f6169a579c94912a618644a5483785d62eca41acbb305d620d441b4ad188362adc56b83f1141a129220dc55b09762ccc27582eb0d0a106c4264aa382d62e8253fc84b10b611ec1e483311be1298621a8e7e925724ac54148a597322dc42ac88a505ce13a252bc2e31765272e1a18e0a925713ec53e48a5901e186440c42818ab6281c1408b32914308ec013489b820216342bc8452906b20d430c883c910313e427f8ad090f713e427f8a7e908311ec23e8a52900f0c9400b855d0b1e15e42198ae904d2038a2e3c4f909fe260a043c1dd06ca0de41ea8375076a08542cc846d07220e3c29185210496021c2e38645914a156c1718b33056617c615888a08b8f092c43d8ba716e22d7c2e385ef92ce04fc4bf45c789762ccc27582e70d0a203c20dc28b07e30f844c7413f87c2263c2228806810f092c1098149076a141c0f683b103ba0d9425f8af3008a0f442ad808705c62ccc1f8883914c229d452b813f14d50fc60ee855b05c62ccc2e384350b0a16cc1f88a93155a2b1c4ea847f172d0fc64e583e108f6263c1f886550ca615bc32082cd0cc20c1420d8349092d171e2e38a93155a2f6456345c788860fc423e8e031c1e0d246fb43f19512210454e847b09fe2d82043c3f1010e161444d85b316d6220405a8bd1153e277417985f0810f226c221808706622ad454f8ad508f62f5a1e8cb7117aa2f344b3881312e2256c4bc813f88f6050c1a18d56810f37046fb8d9919b6353c6f7813f0476012c043849307a101162c78579019e016c022801b04e20fb42a84215876a0f5410a8437828a12c210ac523042a0e9c2c78249076207741b28bdd0b8e19142ad832b05c62ccc5c58b9504e2066c07680ab0bde10d421b844508562a8a2f7c2e30bde21243f9c3e117be1042322c24b0b1e092445245c7829208541d3824b0b1e09240ee832b16e22f8c5d38271033603b471480ab0b8e2d9c58b86448b8f171c219892b0fe51916322880f1036201c2084be392d625d44c383e1088a263c5efce6d06092f7607f85868bbf12ec2ef82f8952b11fc54a4bd9887211fc27f8e1697af0d0c7014b2f89fe2cba2e3c3ed01c2171a5eac96b102e25d44bd8bd388f6050c1988d50978f0acc56148118662173c35143f194de299441d8a77111e050c23d81711a75045e5d38b71022e0b9c4078811103610441f888078aca201a5c7c04306792d4e1718f0f16a62f1c5c749cb854a272a440c2a511012dae1588b6a97a30cc40b88d791a72124c6bb4b6b8fee2dac4404bcf854a26da5cbc2f31bc12d9e3228810914b0ac415988a496bf2e5c40848078d42160a3f9c81b0fe60abc4034b5796661eba5a9c55b1e1e29bc5b38b52967f156c1718b57171e2e445998b3f0f792d5e1f88bc716be1c5c3888b571e1d2f3625d84eb0d022f2616389f0978f0fc45a9492b85ce1914599857d12ce25c4495847b02860bcc6a4464585ce2ccc4b3897112fe256c0a1864490f30adc43c4b7196e62dc25e2c4bb0b5f16bc32b4117978a2dc459989671026)) (q (ReplayFast.packedGroup 6 0x14d418845df85f2175671b89a68b330a1c1894589932e0e1a2c3c5cf1705154e27f802a8a7b07b457844e9854a26aa26fc2e30db5131e1d48bc287a30b1c4de4391878226621c7c5d506250e361ef8666870b0ccc57c437d9016204c19985de859f11f473e42819baa372c1a48dc084ef0a944dd4215856222720a4c2a513a5046643e82ab1261017e010805f072208a4115824b01ee03e413788230319017e010805e822f1a8420840dd81da03e2059ce6907e1021e23d8ef080c312ec775405f8b1e01162ce853f01ed00ae25d8a2080430084413802b0b120082015c02100ea021c030805f00560ed476a8105196632fc2d28cbc8057008404381dd0a7a207c37d88190de900860108087016607741b2802b008a2024167402b810e008405981dd06ca00ac17180dc8167018402f837d0dc21b5437a86eb0232131c1c240458ab6011459984df0e01011617582dd0da100ae36f880916dd0086043802100560e341da858f00be38c45a18849167100ae015802108da161a015c021076207b4043836505a2208c0158045076a11b42c7824903da077471885530a7212b421a80b3022e13a414088370da5045e3728b0f0dbd02ce13b86e0808b0084236821480570c94059801a80430ea408b802b0aba00841d88087008a280a08bc0210762021c10a804580c2017c1c8838f196e32e41a48cb480430d941bc8045076a008408b402b876207741b2802a822f0ec40ee836514061574015404590462d740a482d103da021c030805f03ba0d9410a859907220e3c07f80b3076a148c2908213049601143228116808b005c1da83b10b1e0d9473180450aa20f442c28b3f16a61bc45b98b6e909316945a4484782861f4a422c52304961372421ce2502ae065c18c80bf003520f627f89ca907715bc23f8ef090730ea41d3460f8036032c307483588921f4a416c1430e3120ae1718b6c905311f45444823801e03fa271c471066e138a311c681058e27a2043c08708ea01d43118822904f01d423a88239daa041409780d1002207da406c4ff1565188e043881d0b131624159853c8b13188c29e855b03ba0d942c48a568de7156c5be8ab88b13188c0ee858f08ea09241b2880d0de613ac25d858915bd20362c7847504920d9455c880d1589188e29e82b30c452076043853d03ba207440fc81f0566208a412c55b03ba2df2411c4750b1e09242ad836510462df453d48238b1e0d94379846108ea09243f1481f85c6156c0ee836516661f2240ec08708ea163c124853d0f9a2e2440cc07508ea0d941f0881907b20dd436b84ad065610d4182833d0c7a0104735812f103703b4208481988ea163c124807506ca188c1648b9a8c4711d42c782490fd9183624c830f028202d4306453d83ba0d9429e87671032206c33f86f30d1a25343118952903713ac25d858912f920664b3896d101b162431181eb0d151bce1f0807508ea0d9434086850c820a2c20880ed025e02d4188832b07521b5a311c4f91322142c19583bf0dad168e2b882f30b5114f60f681dd06ca1d9c29e894d129212ec27586810d0a08cc163828b0d8e168c4a583d90dae0cac4f445a388f614dc36780ed15e2249a29ec4750b1e09241b2853d07b21b5c256832b086a2ddc35189a7179a25fa29ec4750b1e092403a83650a7a164416487608b2325fc37989768a7b11d42c7824906ca259c4b789650976111456044cb802e004c06842c987c211d41f886550ca6190433084ca810f0ec40ee8365010e0b241be880910460bac16e88270a7a12ec415453d87c20b74175859109d61a04342828b08c60fc423f8829104a14f4310882f0aca0b545688259086a265440e44c188da09221becb8716250b2604381dd06ca203406e82c906fa156c59984df14f2217440f8a1a86fb156c0ee83651666137c55b42c9810e20340ee836506fa130441d83e1105a096c2ad885b05921ac473584630b461a5c25c8860898307741b284c08c43113c262c57908511306260855b13fa29fc50c44c181e21304311828b082213121bec087101a0774505855b0d623bdc178837c81bb156c0ee836501ba2ccc3e4881913f220e407884c10c4208cc2528a74903303741b281dd0ab62ccc3e483e1103220ac12d8859097a15b45d4481986ca07742ad8b330172207c1f081dd06ca285c25e856d09fe2e5425240dd83ba0d943e680dd13fa20ec07884c10c4608fc145853714de11b41ec84b102823c3c08a40dd8f9a077440c8b0d06ca207c06e481987c2156c0ee83651036135c40c87f710b620b443081710662096c25c856d1d5e0d9a40cc3e10172206440fc0f1082239bc26048199032286240dc3b50752148240cc4d7110e287c0b884b906620d9c1888815850e19c2406c087059f07741b289330ab21ac4735880d16660b3c49a896701e2204a406c93712d6205c07884108dbb0f8422283f115a2195231dc2e710290f3e22287d6821f02ac07f4087879e021c1d88365076a043a28cc2e71035043e0ee802b08da07b42c7853d0b3a154c29f8539021e09dc274828117660bac41c858909761a0416386dc850314e42a982810a32137c223884907c22bcc2c4451985d602e428c841b8b62106c35b42818a72154c5da82eb109e217c1f0858909f21a04612864108fe21142148435061e0a045ac44e983ba13a431d8bb305d6) (ReplayFast.packedGroup 6 0x19e43f1437d923a0cc4160c2e30cc901161b28377003207c4159858f058211bc02242c190662014443885e822f243433c8ab8805f008410a8365005e11b41ec84ad086a156408b88bb12fe0b9441b802a822f1d7c2c789a70d461674329853f0bcd00be0108215045e0d941bb83a9002e004c03d82c9005e02ee45d897f110e2512017c02f08de12b40688435025e269c0768116805f16243fc4021842a08bc0178021017503d618c8b8e81770d94263824b03f20ae415980bb05c615640ef84a5126d02ee2998ab8805f0854117802106ca0ddc1d48017013611bc2568435005e25fc4b7894507c21832017c02f0d41026e45281dd06f900be1f082b9134e1a8c2f28653061e0c142318411013600bc24180f50bd60b0405d46a192ce203c25d846f0b161a82010c3d90042017c36b807506322e3c11544a583ba0a2c06e8410857712f41f085590ca619fc300841105761292371c2e30dc5249e3648878918322cc4608972918722c44b488c185ca1b8a43cc4ff0ada169a43bc4ff065a0f046fa485787c219920e2c4bb0cae0a2c11981df08c20ba40ee8611119609642b881c4909f2474174899690930aa4461481d85d2212240dc2a91181202619985ce8dfb156437e8387121e0ba43588e6b082203b40cc8b928dfb156448282e90d6207ac37ac6831565140628082d48de30f8425d85650ab20fc432a865705aa08cc12b862508c11b7e4b2893b088a249a33cc2e90dbd1836199859f9012190c1824215842a0d94306859f0cf11b761748ba0870f15641c3459f87c2156417182b3132e12ec0158b6f0d62077473584630822167c49a46db85d2206233cc36505c615641598997005613fc55f460d8c1a156433c88bb12ee0b945d0467987c215642b2813f12e222cc25d82e50b621ac434b81dd1cd6095c40d460d8ab225944b788b1088a0b945c245f185d21c02214c2e503bd0b264b3893b110e22c210ac22f059210a415985f110ae1bf440e88a7049608522f8c36500be008403a88a70456092c0b585f10c1a0fc45bf86548c1b0ac444c442983f20ae41b282b308522b340358a44885307e42ac84290a660fc429ec28b05c6077a299c06b147910a62ac8ab914960b8c33c406b85c601aa1c3c6dd17410b261b2838700be0b244b7897707c20fc423d86550ca619043308b030c190b261b2805f004201d4453824b08520b2443c4429856e21da1c3c3b106ca0ddc192853312fe25144b7897707c216441c381dd086a10a458b45338ec2111429e84bb0c5614cc350c927127518ae2228559170914f64b386f10a670fc423d828b0d920bf4746438786660c1432181ff043a08cc32d838708c205ac03381dd0455106e35b8617058e0a0c29982d6845f041c117882b0836163c29e86d10c5519b62ac81730d6e33bc67686170c820a0c29a834b061d18ae05c855906ca21244918add158618ac1f086b710a629443208ad3061e11b4427453d820e20ac2ac836512d61a843588e6b07e225d42608849130d106e083805f06ee005c1da88a5045e20ac00980d301fe0c641b2841b0172131c125853d1782202c1998cfb19f21694678441b8ab225ac4a1897b07c20ccc35b86b103961904735821d06221044086838685770774499422f8db6041c20d805f0dea0bac05c85590b1e08bc23683d9095a10d426088130ab219b455c422f85d602e42ac8365135600ac27f82bb06ca24441178906935715641b286b103d61a0c559822f158d266648683f11229265e2ac8acd17422ae215dc17306620aea36dc6f505d6212220dc3770032005c20d81f1020e229220dc377002e1bd417580b9020e15641d88365114a07745b782b3098e092c49b88070db6106c21c8a9c926f2dbc2f8484b88da212a40dc81b05b124d634b893381da095c16c49278666177a37ac5590dea0b9c40948a581fe03e244ec68312d20fc44b946f5820e2dd41b286f18ab21ac40f5868312f119160ee84608c570bac322459985d602e437886f48a03095c07b42bb81720aec31a41758b3219c2035c3330ab200ac0e58b330a0207fc10e865b070e0e0c0ba862b011601aa12fc2690c2215ec1b5829c84170ccc3408685058e097c32d820b070d221e172870090fb11f42d3486f897a13fc5df4867889229aa332c5590cc9218e2ac81cb03fe2dea430c8230c212176491884d10dd2156154877c90a30f64258484f87b2162a426c57b0dc121262ac884890970f642564849888e2e1241bc4ff1309209e1ec852090470dac2d9481f82861d8240cc55910272f2435b464580d21912405c2a5135120260ff89e887a30f4435b40f384b203ca2c4c80b10261c044058813066612ec1be82f9040a1622380c3330ab2077c35b8b3304be0b1c1c382030cb519162ac83330c891bee1928abc8deb1564473891912460ccc0ef828706260c4421a83dd07be131447f46f181720bac2ac88e712320ccc0ef82a9050e23241898311086a10ec1ee899511fd1bae34189208dcb2934371c1cb04661a0a370c4d702011b562ac86d48dbf05cc03046d586660b0a341c4bd09fe1392161c4bb0d0505de16181768da70b1c32d46a191720bb435046d187520ed42638e870a411a862ac88b912f6250c19980690c8b077c12f8386807700ec03c427784ee255215dc6710ce60aec1438645050510a637184288c8b))) (q (q (ReplayFast.packedGroup 6 0x34c4b7897708f602cc4c240d38042034c1c384ef0abe11cc5014387870e156c1bb801700be0d9445281dd05c62dbc3798a4b159a102c23d83f081a70e1c02f802107220ddc192836501a611cc009807b029604b4076855b05c61ac473581cb04661adc25d86e50dd605cc05d85351c5e1f421c8c3870721081617989d281a72ae4566820515b1017e159838706ee004c00c802106ca14cc02f8473108610d4069876480bf12ec1bb80170aaa0d94205805f0c7514ce159876289bf053c08e859d09de3992263c44905ae120e71b858288c314d405d441184d21bb2205c8a503ba16c21f8c5311c7d0e461bb801903e2005c452438780420df62af84ed08e2280a164c6b70177185c163828301760d9a15cc56f097613fc34183430d020b4c26742158aaa2e1205dc32b016a053a02fc2fd0471008610a84ed00421574252805f0da1008601080bb150a008405d82b312a1085601080bb06ee0c9c192895105662a1415d8bce81770ae410a80bb09da1b4215cc21509da02ec2ae837d140508e627f86831d5a18e210ac0bb06ee0c9419382bb0762005c0108365042a201c15c82a504710ae64a4894f128e11fc0594215857615741b284ef14060ae42ad821508de2dcc45281dd16ad08561528214857715742c782690af6154215cc94d1272253c341832f0c4502de05b89488473156c4d98679117d08564da89af1362081623d80b2816f252c23d80b68177081401080bb05c608542ad8365005608be27f8a80842b0acc05d420b849608b2102c021171602ee01080bb1299034e20586828177008405d83a912aa2e9c1b280d3129d04fe19785de81a713fc341802b0d022dcc352846f0b163a4205dc0211296252423d8365016f253c059c6831d5a21e2035c2a5139d0196356867080ab0f84024c3df1521011617382e50ff100861d8802109de019436684ed06ee0ea41da8019002e004c1928319031e07c402280550c420344072806b017602cc198804902e61d3a024cced1aca35e46ba8cc91a0e35dc6bd80b70472022c09e8419009102ce55a8a49153e2b5419680b2817725ac4bd898112be0cc4059c47f068637a2035c021016613b41bb8013002e166c277801903e21b341b280bb05d20344452812f01da01ac2ac81df0d620a2c0f584110de902ee1b280210b3613bc36684ed06ee005c0098019016607c403589050576245a059c4ed06ee13bc00c81f106ca13b4277813e80ab008427683a90b36011427783770032004c0c78319002e1b341d8836500aa1d9c3ef80b301a63c3c05d82e90cd902ee2cc8802816712b421a87df0ab20e1c068812f01da1fcc20883330516239c17481de80ab0154010859b09de1b342768377003207c4009801706ca02cc035c5590572229408380d1025e03b403582e90be2077c14584110f3501ae2ac806b0a7a1042035c06b11c102ce02a80210b3613bc36684ed06ee00640f88013002e15641b2874b05d2077c14588a501a204bc076841105662ae202ac365004213bc2768377003207c42cd86cd0ec612ec00980170ab2229416483e1017603442b2812f01ee03b412b8e690821011601084ef09da0d9402285eb00aa02cc199811712260e4448f411785d205cc72a40b38ab2239c52186dd147501562ac8ab512321b745644045804213b41bb83b500aa13bc00c81f106320ea41b280450ab2045c25d825f040a17c410583e10576231c48882590ae202ca105c9030722241a102c5590cf2120a035c5f100d5045e08b821507c20aec48b8ac705d20cb42218664838b24ec4b2839112d104fe2ac88c3057622dc4bc88871281015601084ed09de0d9402a84df027e25ec5f18333128501561b2802109de1b3427683770632004c00c818f03e201542ac82050c22082c11783e1038a26641f882e90e022912117ca3d0be22432105c4bb0ab2159410583e10de2212417487010d2e09644d1420b90360ba438082a91341081637e884e80ab01541028977128a22ec4b7859108f60ccc38082011af1081625d822f0dbe1bc449e83330e02082c2308201040a3322117c8b30de222c202ac5ef12e100862c486d100aa16242ae8021045e280c1be846f102e131c125853280ab162436880210b1215741d8836514060df41bb83a9098e004c18c824b00aa179c31583310d4211fc23d8807152d1a866f88de906a231fa315cac9149211ec373460d878237c22f5c97b12ea250c1c889808bcf2ad45588a3b07222aea2c4c0210fda154e15987668a6720ac42d88310fee0ccc5b44387978e25aa09fc13f070e2b4a09fc13f103a244a280c3310cc9137e484896b15862ac4174862a870f15641c3892305d2214a04dc3330cc90086010809b0da112962c78e408907238447282bb87c2156425e856d0d061404340409b80421574117855906ca280c1be8377002e0aec237809b114a07745e684df10b10df623a805e85770d941bb83a9076a0c6402282bb06fa0b8c36a437d8ab2120c25283f106fa2902252cbc90ca9120e51c837d85c6154a15dc559022e085415d86e3158d0aee1f0855908f60b8c71f4215955a21dc5594117946e28fc523847b0ada0aec3618878808b00bc022866913e1011673581eb113900be4b8893f12ce25e423d83c109fe3852010c215075208bc010802f008a11b425684350ab20acc08b83e106fa) (ReplayFast.packedGroup 6 0x9a402c892e9173163c23a805f0ea211ec2ab858f08ea017c17285b703961b0c0ff88790f6a162c195863502e6260a44ec4750b1e017c10387510b1e11d402f85290372098c10387cf0aae10a4145888d0f69081e2ab889d040e11ec51b893911720b8c50f4939946e081c23d889d0a5213e451c8939139d28e62ab85b70d621b0c73581eb0b31273e27c847505c6273c4564a37840e155c17285b70d621b0c73581eb0b32288623d8a1f8b6e1b0c5af87e4939709a43be459988f612ec27c85990b4d081e3a38529040e1f341728818840f1f3423a87ab0b160cac103860e913b22743a785290372286423d889d1396098c50b88f4913b155c17281e3056a227250cca1911da272c4844a198aae0b943d581cb03fe27c43e6488d911a066a06ec6b11cd607ac33a80dd09cd273e226858b0b42031419a862b139d081e37c89e883fb12ec28681fd040e2e044b84a1789f2273e3148b60939713e449c45299cca03b42c7847500be272c2058529156e2a84790828b0d921b3c12f89de8a53272c73280ed08161f244e789bb0a5214ac232828b0d921b3c2d384f91417097c4ee493d80ce0cac1b2893c93470ba44d149cb9cca03b42c7847500be272c3a889cf800e1d1c3a2856f1e420a2c36486cf0b4e13e412f88c89397155c73280ed0b1e11d402f82e50b6e1ac43618e6b1376272c36787cf1e42097c4e349cb88f611f454749bb85ca1ac473585b70d8625fc36789ab1e42119429785a709f2097c4e249ab85ca16dc36187b90f9a15bc27c85a6913b22743f982fe934738f479049a18aae0b0a003c47b000d01660b98058932f06a40e9497f88f611f43dc4975975625c24b9c2a505621c8a4b8c4bb09cd19ce15a867292d305bc390496786622c724b2c6f90a212566198885692970f2457a493d877e0e7a49cc3c9133e2d9a49bc4430b3f0cc41f0859e926b0a943ba4933854a1dc2482c2e51209249e50684e4922f0c4440a89e88da71b4c35b49118aae1e6c19989e903fe22940e547f382d6037a322c36906662c743f9864301da08cc32282d892070c7419d46df92ce255c49d86df11fb0ccc37948e5854a26b2463c97b0d420ccc42b46e385c61b8a461c55700c123061998b1d1167205417d48ab8ab20ccc32d867103fe0a1c0e5830507be2122313c5b90c4d22961728746815f02bc073489d83ba130a42cc28710b12236076867490ef21dc35b488787c2098c22288770caa19d4441c0ed169521de320885890e30d94195839c90d315941728e7d10b70c0c7784859843a0c3a429ce6b08c9213e21e87a890930b9447d421d816a051a05bc0b712ea252c4b283690ab2230205bc75f043a25441b480b6843b110c10e483d865a0f042218e77163920e640e803d025d20de196866490670a2c4934831848a1432415c2b1111918a6346868b0cfe38ac2d3852d0c5120a627c85710b4d20961968e5c90471aa411884d08dcf179c37146e592721b94456453b85521dd210ec3e1065a0f0410e8b1d06d21794373853a87070f841b48443043b0cb41e0830507060874321481d80f604ba40dc52f0cc919d61f08674902f0b9435b480f85c60b9445d4807855a0adc438480392d61a8442b47f984de03da306c2a50c191fde3ed84430f6d1bf615887388deb185c5a846f387be1992378c6f108862d6a378c6f3088e1bc2379ca55088229ca378c43915351bae154873c8537039414d46e788f625aa372c2e50d3d1b8e17288aa8dbf0b9445846dd897a13dc27346d584c61b4606381468d9b10f43ae46ad88fa11ec4ab46a185ca22e234fc36908211a0e17288688cdb1d8421f875c81fb03f40cd449588821eea248c90d1e422402247c48f1bae12546a4448f8922123c6a2463b9a8e37542498ddc8c5709bc138801a8c430ec407184328c2f0acc15287808c1f0f2471144698d6239ac79084690f820da43cc460d8562220a305c839074917c615287768bdf1ac47358e2e8bd70aa43bb45e786d218622d8c4bd09fe18a22ccc52f09ce119406ec1dd01b9164627d8e608b170f9422681568a7b13ec28544df854a26ba208c6b11cd6072c1198537131e03b429884eb03ba03e2107c6110afa208a02cc55b0d6e072c30b80590506083c033869e87e32bfc37c8e22870f35d420c8d0685730d0c4fa41c586320dda069c6b10ada13ec23e860a813b37c46ff834d191d017e2768248805f13bc501402b8b1e1042010c02100be00ac2358451075212b2015c05f00420ec41be837707520ed400c8013064a0c641c3802b0b3611cc290807909ae06341d483b506ca00bc0e283650da22094115402f805e137c20580b30ab62acc5238859153a0bac04e402b8042017c1be8377064a0c641d483b50abe280c27783b1070e0d94069802b038b0fc40e2847b0166162c4a0402b857200ac29e847b0b1223942c5c32f0c1916262ab86788a7b155c33c89068057155c27f80b3005611ec23e82e911f50ae62ab82b90cf2244215cc55709fe00ac17482b881a7034c2ad84df081602cc5598a47122e2a74174809c89bf2a4c563883d1559131617481730591102e23d882885730ae447e43f192e60ae44ac40d392e225e4069895a87230bcc04c4387889a1312069c47d0165017e010855f0b1e017c23583a909620df41bb8019002e004c192831909be183a02fc05f06ca)) (q (ReplayFast.packedGroup 6 0x195c145849108ca05cc17485310a6a0b2232bc6c903be0ba4491887912410c9623d898712c626144198f2081771b942cc847300b207ec2ab819b01da195c1928aa91392240425d82590ae205cc17486b701761a5a32bc47b12c63c8432b80f70466077436dc987126212ec275869f06d21b6c4c4432587c60c9236dc37d1289118629884608c570cac0c841fb8da21664315888703f61f32340c43f0f7119d6172890c8cb705f40c2801a83f711140fd462b8b3215942aa862b14ca23d423d82e51de21ac41798e6b169626dc0768f21041e2962315c599089207ee2b281fa8b3301643f180590b32245432d897702e60ba456988630c55166632d80590c56155c36d88bb124612ec33a853f04d2232c48683e105aa195434086c5133216641b489250bce23a233ac059124624340cd80ed0cea195c11985b112410b5612c857105a91b6e315865b0dce09a429f825700b21c0436d87ec8e0301642ab8987126212ec2b8896f07c211ec16a86550d021b14231859906d226242f389448dcf18ac32d80590aae1b9c4c38ac305d21ac4735888c8dcf1b6c02c896f033603b433a8657046616c44c2465b8cb617d2350c4ed074d196e32d826301fa1a8232dc0590fda016431582630ac21b9423d80df02d6066c07686750caa0a2c16386c90cb61e0441487a70bce1fba372c0590fa11b4e19981750cb51af623d87d08d4318441b588610afa0a6a34fc4f910523ab4273452980b21f8a0fec3330c5214a418941fb8fe6183a030c55703fa16dc35880610d1a07ac28681fb12e108060c281ae83fb07f4346866b0cfe1a6c10089708c47188c4b843258aae0c9425d892313462b0a192c32505d2124434f88ca864b1adc0ef832505163c844e9469f864a1952315c0590f6d18a62ab86d28c1f160c71b869a8beb01643ed45e789da12922d0c8150c6911a635e868a80b311a402c87d288d311a402c87d688d30164234805904c60e0e2ab838288d31d2423487610b1705cc461452b8aae3baa234c2e90ec1104622680fa878f091c59a869a858b12ec36186c70cd60b1433f85b90c6a0844272893d0a1d0e0e3a482e51cb605ac0304327864a1ada05dc3dd01750c9612c857705a90b0e23b8ef08577110c4a542b588f61d7a10ec24f0ce1081e2fa85aa82673bbc34d40dd88ea017a05bc96d05d2242a059c9711d5a16b202cc059016e037409987c9040e11ec3cf80b312f624642ad85b70d861b3c4ee826901ee077410e8adb109a227c0b682431c6908765af8ad4816711ec1b4869f0166156c4bc420782661f240dc879f040e15643d742078d3e1f7a099c2e3120a0b9445a88e3123206e41c188f081bb016405b848b01ba1f24099840b040e08742ad897b06d2179c609802112f908762db869f0d861b3c5054207946624fc2b7855b1de20bcc12f89a48267016405b848b0f92098c205879f0266156410386d114ed081e29583690166263c609828b06ee0c9419386c905761b3c4ed413380b202dc06e87c90c1e1e7a06ec207016f01642c0855701ba11a405b8133078e16dc0e586c303fe11ec36782b50d3e1fac3b3821d11922174197817105f50ad62ab81e3056a0b0c527894311ce202c134884d01ee22240ee841085871d042ab82c30cf2155c31486e4878f162c37141338aae0f1c23d858b0d3e16dc0f186c3056a1b3c099895f138a2a9c13480f7109a077444a88ff082305cc20841338aae1ac47358e1d0266097c25c89e28b1711ec17182e50d420da405988b68823090c10643c78aae1b8c2db86c308f61b3c1e384bb082204cc46f85570dc616dc36186cf078e21e433c894082671ac4735856f1e4204cc0768b96816f1d1c02c84690b42155c17281cb03fe02dc4b5821d82e62d3a05bc05908d2087417285a1016e0b0e2ab84730b160cac16140b78aae0b940e581ff0f56196c0b980b68b4328ec4708589127511a62ab80590b4211a40dc847b0c561b9c1b4869f01660b943a646e7907a1eca315c7410f2e0b94314c3e10886140230ac3690e0111a62ab847b08d2183c172874f06d202cc3a6460f88f616dc34f86c30d9e097c3be44698f321d041f182e5110611a22d0c7cd00b2155c10e81b90f36098c2d082e503961eac0ff85dd0cb5168610e8059037224444764529816a05ac0d7421d8aae25fc10e825f0ee90bfe0e18100843b0bcc2b888a51de1037602c80dd043a14a43a7847b0aae0b942db81e30d860ad436785a102e60bfc0ee89cb01ed168623d82e50b6e1b0c5af89808a5328e417186e6878f097c4d4421d80b203742ab83c711622424171821c878f155c12282e50a5228ec1e385da8a53155c172821d8b6e1a3427c8b6081bb155c02c85290372286410e80dd0e9d0876131855705ca28e435b86410f461ecc1f08333043a0c42294c0590a5216843a7861906d21d022d0c2630a1226ea294c74712fe26aa06ec47b04c6285a02cc58f08ea017c02c87e10c2a01643e480dd12f6156c1718a2081bb0164294874b08ea1f2427c847b05ca03743d7844d0b16168406283350c5618a4307461580b214a40dc87c90f5e1f7c27c80dd040f0b943a540dd88f615642db80dd0d86185202cc4750b1e017c10387eb08ea163c02f8529040e1f3c44e88b90ea212ec23d855705ca10a42db841101ba0a2c36184e10cea1b3c076819b04ae) (ReplayFast.packedGroup 6 0x524131826904ee097a0a4c02104ee1ecc0fe8149056625ac46389428293052401082770f6607f42f3853910c2097a0fec74f0aae0b940fe87cc84ef0084230814904ee0084145c2b30eb509de3a182e50ac2179c25d8557039607fc4de879684bf0ab4159892c8293008428e8148840b196c72d41fd87c221da0a4c7b30aae01ac47b8b8505fa2eda035c5090f690086010806b029214fc2f3826904c6155c407827703fa2ebc25d825f07c2081407988ca84bf24341628a3c83fb203c0fe420582e6081419984e882930084035814883fb25144c388bb0c2a25ba0a4c26904c6203c13b81fd12b205220fec9871312142445d406b800e1b040fe826904c60a2c2cc806b07c2097a145cbcf12a107f6134826304ae07f42cf89350976155c4ab892907be15dc75789f083fb09a4131805e813713dc5df405f92661d6a010c02101361fb4145805f0042026c0fe42c582e618a20fec1fd0c8a124447442c189e616720fec5570cea243451e86b70c5219040b981fd12dd0a2e010809b0f6d017e010809b00bd04863358b6680bf1edc02f892309222b0a02fc7b700be13b42c78b050242203c4ac42058b422c72090c90d12de05cc19886350cd207ac2d88abe80bf1edc09087b700be203c4ac87b712de2b140b9824509f20cc459d405f80be04862cf890c80bf017c1df82e512b22b1412284f913e21be4287405f8aae081402f83e10b65017e2be856101fa001c237858f158a13e402f8899028e396c0cd865b02422ba418e839e840b001c23782e512b20b9410289d3158a15c4162425f86620b04401409b8d82001a02fc16f078d0086010805f04be0a2c2638557064e191404d8922864f23a43198a34851719d42f5425f8aae297447c82e506d629a202fc05f033603b412f87b306622c7431e8e6b0516124447f428b87c611fc232425f951a242432b8a6480bf001c237858f049213cc02f832704be0a2c32286e312b10a2e4a382a5135a2134158888a84bf066c07683e308fe184412f847f07c6155c1454327864e294c47d8a3112ae05cc4554327800e11bc2c7824909e60c9c1ef8331058214a2193c94909be2134415405f833603b412f805f064e1ea4322849111bd0c9e2ab847f07c618441f1847f0517119414586c90d9e17d445f405f8aae017c52988fb109228c4214828703f9017e3d583df0a0223842ee88aa8043017c010406790a61ac2010c7ed000e163c19384ed160a00842c784ed160a203c1ec806712c6162c4804067901e019c2ab836a80cf019c2378675121a25bc0b9819b023e12c41dd852304821a6c339c67304210c9e2ab85d9064e24943198aaa864f13e4342856f064d1a1603089008bb3243456284f90d0a25bc0b980f703ba17644b84685952215bc486867501fa001c23782c5040a07ee0fd80f6858b13e412285a90bba0b12340c56f0ae22722010c4ed07b239341d98020816f0f4c25a405f816e017c2ab868507c2066c07684910d0223fa342c8f50c662962340c47f0c21017e02f80b68c670b941b5449185ca256202fc59f0b1e001c237805f0aae18cc713836b14b50c9e23f83270b4e03b4361849105b118ce0cd80ed09f20c9c03088ea864f15bc23f83e30c66169a05bc58f000e11bc02f825f0f9a1d1c25d85570d0214244e88a8f07be1a1405b832712d91a160a380b50662245a340ca670816298a32bc3df0a030b94280462b87be1402310c2f30d7e2e9230bceaf0c05184623286550c82259a04dca8514a20b9404d45f588ca0a2c21445eb952223f451e45298dbe2522263c3e107c62972205c4f700c10b26239819680b328347174007800e1f4c00382c900b209a4131840a85930b24107829b05930b2402c800708150b2636882c8870710fc3de42c98592083c02c80070706102e3bc82a90ec50b2607e82c9000e01641c1840b0aaa1f243b182a9118a270417484c68707001c02c87c9110e1eba02cc529000f001c1c185eb00b209a442a4059870601643f645eb800e0e0c2ccc2630ecd13161d9862087070e0c003826900b2185c13482631699119e2728a0d08cd0e0e02c875300b2155c003825704c612ec2cc854f0ed611cc262436b88fe131a003c36b041e17d400385eb07050dae2fa8383000e17ac14dc61106d603f414d45f5800e17d2312c0fd01ee0dac50444c787c6077c14584c68707001c3eb8383000e1d821c1c007070516ce42c84288b5f0cd40a740bb8032062a003c0bb0892001a29dc53508c914de156873c864b02d43154007800e02ec192874f0aae0ba45c24325800e02ec02c8325041e185a192c0fd064a0b24375432589761594192450989f20182263c50908c912460ee867f12e10b2630881fb86d60a6a003c0bb089207ec39d80070176155c23d8868800f001c10782c90a7602ea230c9a70d4619ac4f84007817607ec3af8681000e242455d817306fb12e47488e3705ad001e2b2860f02e6001c5978906864b05cc26342c983f61d7a05dc1fb00b2166437280bb041e0f94239855708f60b240cd80ed064a05cc17486b703be0a2c2308464864b248c46584bb0c4a11ec34f892506fa23a41b485af0a6d0b260cd80ed0c4a261c25d893108f61a7c36d89890d0a0df4145894506d214da0ccc6170ed502ee372859908e601640fd8557017618440cc836b01da16cc2a2847b064a))))) (q (q (q (ReplayFast.packedGroup 6 0x83610681e109ce1822139c019002e09ca45dc4ef0491120e24189e8874f0e9c1d1832b06ca264203cc079045522e60c08226916f0bb42db48b59c6e0d9a458c7550ee202e4385406b8aba158403548af9d6e009411448ad88921eb2455ceaf05f1219e53d8443159917a6223886688cf0da42334133826617a22fcc2410bf10fee2af83fa9153155c729420d85be08322e7c5cf16f10afe00882be914b00e403f489f84ca396a44ec3571b6922660dd81bd112b259417d4587865a161a446c59b0259222e4f884470905222634e846b0896221e020815691072be41ef8e6690ff15642ad875a829f11cc0a7487789f615b473043f787b20fda434c2ad0e15218e238819090bb135c2c648598ab216da42accab19c6042c67445ed8abe17b2037ceb500dd213e007884e90a70974165484f802e0cea36dc019002e09cc18e46ad9afe13846cb463b852a1b6a247c6ad0ec10686247863a82bf057c0d040d1806603420c4c1890102098401f81469093050c38848419dce074a41ec043031d20ce2ab8e8b0a5a3baa415c0c71d0120a60b583ca885b153c2a3842c81e703cc3a9480b87860cbc403c50b0df20be2401c5471cb51f1e24182fa8f3713ec59a86028e9f113c14886ea8e03064c14e46fd84621b1a375cba51dde180a0eace1f03a917e625d81ff046617e416b46e79dee0b2a372cb6b09c914fe0cd853f094a13c473246e38bca18b236fc25b05ba0b2a36dc2931b1d1b461a68df28d7f0a4c1488d108d4f19ac33f86030bf325c40b581dd044d14661718518889f15b42fc43a18af2113a137c07504dd01161718044873f0e842cd839e8d3f155c2db444f889e03ea34bc1811cb51a1e13381468d0b05ac17d430d85ca091418646818302037a33cc14309310f3e1e787b28ceb11ec73d412b807a010409546578dde324a322c0e1085e0edc216451d8a3a36b41858d4689231594248463385e21db2318c131025a029431844e3808203421f5c3eb0651137e27182b309bd189632f8aa88c2b04745a5420d83c20832308c2db115108e61b482388c1b163c274408385e6020a2fac4bd09fe1a1a2f7c15d03e917ae18c801a8bbb053c263c54f028d0126263804914d1139e0f584e68bb30bcc43f4495889212522d9c2f1140116c605e801a84db0994133801a84d709ac136801a8b43317420c8c3a8a132104284459f944e13fc51143ed8afa0fb413685508b33110c21e89468b170f8c23f8e82817f11cc712801b017e065a29cc0750d4d14de22087728a5326542be854f0539148e1788f368a3b0c041818d3e8a13295423f8a5e8a0325fc3e3847f0f7513ae221884e89c71bf43b544df856e1c82230c78105561ce2204c2ad056e1c8a1eec2f305e2266a1b5c63712e61c8214dc46f0491029e05380a90aa109c62b2868084df11d4204420f85e22e9208cc47b107901ae035860d023101ae159880680bf008421a800708de017c134806b09da0f6425a8271095901ae02f806b041e0a6c13785528537008421a805f041e39fc3f6420f8042017c035820f053609bc2308441056622ba14dc021086a017c10782690aae0a6c1ee8e7f06d5118628482b3088225821eec05f0a121fbc5308020853701ac02f826f84d21b42035c02100d609bc1ee406b80420f74035829a87bb00841ee805e86d7203c2ec836b120110a621487b287bb10d473f820f03f9017e0108435000e11bc02f84ed07b2179c25a84ad0a7e09c60cd811f07660e8a02fc05f04e21b541dd429b888e1d0a138c2710a6e017a138c05f004201ac137c4470f6501ae223806a83f7110422387a8833323944a340f3888e110447540b7888e110452c405f83f606640108435000e11bc2c7824900be2eec23785450a8e065c0ab84df08c1017e02f81fb00421d3c00386c10976155c14d88ad11d622fc47682e307c603ca02fc00708de008421a805f04de02dc003426f8a9e09bc13884e302ae0cd400d40b7816e137c1ee405f800e1b040fd802100be10a402f85570cf2119621c875c885310e43e041fb804210d400383d303f507f60fe87b6853710e43a241fd88721f120fdc00708de12d413184df035e12a426140c581c610ba010c021018a07f415982691699008601082b30189008614d80c503fa00840fd87670976001c237842907ca055c19585de8853001c23789a70d4619ac4f4832b02ae151431243bb85662d3214dc0070042112c14d81fb818a16040fe86f481fb077423240c583fa03f4062854704d20eea062c0210abe001c21485e701fa11bc2c781fb0d3a0f94062815709d615f448144eb83fa163c010855f0852001c2f381fb0d3a031423780fd07ca055c0cc8579120507ee010855f000e10a42f380fd03fa155c2758501101e066426f8b41033603b40fd4501800e03f4214802107ba137c275c00708de0f5c25a44e988de1672214c4290fda10a43f785090ea502de23780b689bf04740cd442981fa0c9c2144461872a12d2214c007004211bc2c7824901fa13cc0cd83d3096a04741eec5e3168107ee134846107ba1f442f787a681fb10a413480fd0042001c22581fa892315bc2b68aa488cb0d94275446195860dac55444298042001c22881fd03310eee7388198864f151c73842c5862e0d1a13bc4bb09c9097e0ec803503a907f636a802082930f7c44840218042) (q (ReplayFast.packedGroup 6 0x6f462845cf89e20922032c3330b9e14b4297806505f127164048b78937715742eb49b78ac2175a115c4f100ea08aa2fcc5b90bf214324d6c82911850da61b485e085bf0b7c4be49ab9bf637b422f8d348b6305ac05a85cc870b1ad440a8384823b04740a244bd866a241a072c0c30b61028e05180e4813712f404d45df8972177a264c0c70992153c0cb49a985c2214a4d1c1e10c4503ae19884b901d5266e2a78b409333031c0a7499589fe25d220bc4171a4514e603a85388cfb190c25c867c9327031c263814e871b15641c6499189720f7c2b983311155263e25c834305f217dc4fa498998b62c246304987836231222c9c4ef0b25260e23584ac8c7718ec68e82911a15260627b850a92ff105c690497d8aae13f24bdc2df05c22012368c70319221b4470049799a660a546824855921a378a3e3c32f0f8d1c0e3818855191125de1768e5483cf11cc0c8410d9bc6374c2708da282130424086810b19cd042600e81091985025604a81e683830704764496f8aae156453d4417882e106420a8dca882f373420b8ddc808f06ec023496d82d61baa4b5c2b30ed1259e25083da92cb060409c49639c720a724afc43b0f6925665158331148d255e48e89250dd624824a8c71b01721da2313c46d07b2251a1f4c54f07ce0fa432d84c882df0b94121816f0c4d252e19981750d69252623b890a8827104c20a8d1c928f0e8c593839c8dc710e472e86e306b911e625c89bc86e310f41f1847906e125162b6847b0b55250e3b084430eb5250673a85d08dd30f24374493f968a1e52429c0f107c2283c429409785e2025a49ec7ab01721d7a49dc3e501a924e67158638925b1cdc15887688d9f0f642934225925a1b3a0e3c1c71e260892416c82d0fad191e3ec81430e350a0e323828291131cc41588762816302c408144838aca120a442c56d110921f62b7887c8d2311ac34845af88e216ba1fbc4ed07ed210e1f288888d5f156435742d58ab60b520fec473108502b600780ac83f707ec0fe446188121182473c46d096907960f288e706a60d3c1a58c7a83cb079449c835906aa320a49ccde506b631e20f2c1e51bcd173e19984450b9d24ce12083bf0a21087610e8e188a530d040c985289263155c2ed44118af21042497c4ef07f512962528006925b17cc33c44a589e21292494c331110524662b38e8a8ccf1564333469188a2065a075c919177902be05780eb032d019e07880668b970c04348417782ee172a493c4f114050f462ab84b907a1248e1ef88369233205417c485188da214248ac4b9099d161e223858683cb07946fe49119c3e03da486c90d15ca13fc573490d89f213ec5714885897a2212108c2ed00d238cc108490b89722d7c484c6fd13e9048627c812113d111a6234850a833b13ec0ce44eb89d62e443d6490788e2055a265c403099509ce13983f8885f10bc05180c492070c9c72d465388a2163229dc2f1013112fe21184bf1cc6004406542cb8d8617fc329853b05951ff617282db0ff923fe17682e111b50e3e2ac838e89970104265833c91f7004400a80cc91eb01041bf48ed8e2e1ec405c876491d300f41bf46dd83c21b72406c333122d201e7088df906ae324a244c48909661b661d5842a852f0b8414b4685814a03fa339c3f9068d18fe00c81f48c670054007818a8c4f19cc16b45d789da38c22e2c80d1569082e2778183041516fe13681ae866f0cdc59040e184c2396c2e1818701c2006a29cc4f104590c36122830d0c4e1432211c0170026032a11bca8b08fa2aba106c34309a9079647383571909046e595811a833b12e4403416386560d94137415586561a120a8c459032d04f6172869e8157061c06481ae80c713c429c404b89ee12f4106402d85e618ca00ecca3060232840558063195200740168c9c803b23ec61681b5003a326c09e8c9f00c632a447d8c2d0096328a09ec0631952328465788fb185a1b6447f401d80c632a465080ab003a04f42df85d702a20ee4658413d91f630b44818f34827711ac19c40ab994e23ec61688f500c70ebc1d688e91961007647d8c2d003a32740318ca7099a32c41d788f480c7018c47d8c2d003a327448183b7077232b4658823d06ae329418b834706b632ac21380ab192d04de0f285c4803b32bc0e38137003a32a209bc137194e23ec476413780c600b665781c7005a068a055c13d004d018e1d58ca8805b018c5928b2302c2058c2108cab00220d6c0168c2c80c700641a3404b809605540318903036a0a4409b819d19323bfc31f8237195a04ec64b80ab08460d6c6554903812223ec61648e991d2328a47fc357194923ee47d8cae91fb004c02b48fb80b6328c0e88301194123d61a88ca8846f018c11b8edc8c5f0c7431748ed86a230b2474c5a51959239e4738c7d06a237ba473c349069a32323fbc7f7115b111c45648e59cb63a04471c03f0199059e16f825d02cd22e6277824b1171109617982f113250026179800888431094210855082b7069c0ad81da91c311d41ce48df85b60b8c3ab48cb8f4e0acc3ac408d811a2b62464c24b00b5231e18c833c8dd30b9c5c646bf8d7e1ba21c4c32f071122fe39781430e0921561a8834919011bfe0088019067908fe1ef843b061d04560ef823f022904460888854852f0a5c37f446386d2249c231460989e23902273c2f10cf5) (ReplayFast.packedGroup 6 0x1362109c2130951268e0de81bb036a358a377cc5b06923172050c041008604e204fc6ef1615024e05080930692027a138c271133313e4234498188060a5e19a829692671f6c21e87c484db09b410246dd8a9a0ca204dc09b0e961f7436e878c923327e40f088f08dbb273c36e48ef866205d44f848d18ade21ba462c1e111f1217e42f8a1d13c226a455c48bd91de29ac4d189f69167396c0a3803f1c9521c63758a7c90b321642218439152d21665b18a6e90970cc44598bbc8ff70edc19446d794ca04e2352c559039607fc19882f90a621992340c3f70766051442845eb90960ecc1fb45c188821ef213bc66b0cfe27a4438827681371f8404d87dc8a1b0c0428642f785ee2e922dfc66b0bca14de17c853106211116467844507770b6c46842ad82fe16fa14bc26d028d00863528021055a0a5c2238770852f0ab401084350ef214dc2f5870b05ce0eec14b8681125d0a5e38582e70aaa1ddc0a189a111860cac0b585c101be1dd405a82970ed91a0619589a08a6f0ab429b80208bd70b241dd452f85c60b9439d415582aa121a010c02108110fa63da88590e35057e0af84c282a31b5c2f5806280430ab4010877c80bf24cc29c4021855a1a04010855500be1fec744405f9d221dea010c2ad0d0205441dd805f07d211741318021118a0b94297468187760ab42b286810eda0b6c745405f855a017c00383e9917a246202fc3e9055a0eec340877100e61de43bb805f0edd246648c877a890726c44da8945135d0fa615683bb07d20cac241877892a32b6c5888ad4919b25443da488b87922602423c2db05ca233240bc8f3162a27ea0a8c1510d4b0ab43be41518776270c2c186a904621a8c33586a5055a05442aa884710821dc44f888171189211e4e1884711161dc2420c18109de092c42048698ac213a23fdc2e705ca1fea1f4c3e91331207e40f870882a30eec15688691386160c35482310d4619ac2c0855507d2031c0a7832b0efa27a44238151118a0b942db4841844e08b470f884082a311cc1f480c7076a0542434c9c30b061a8c434855505ce16da48fcae1048a247a1dac4ef049611ac2f68005076a38ea423c9df13b6277404d89c08d27211c38a4321868e0c840ab426d8a9e09b2308c611008901962c7869280bf1114032404788ea017a011c023008d25be2aa896e8b5f0f9c2d7422b94561fa204dc573013503f611580fd04dd299602083968b6b031c2da4a6185ca0b6c39f48cf85ca0b6c46744c785ca23c2164c0c7098e0b2246bc2e505b6235a52fc2e505ce1c1a52ec78508761e1a52dc2e705b61c324fec2db13f927fe16d89fe94b311043e0482185ce0b6c4104a5789de17b252acdcf18ea0d346e24a53807200cc0e381d280e713c40c089650d2e09940fb839700e63c620fbc1f7045527be198832f0f2d23de198899c91eb0cc419789ee8403158447a820106fd05560aa89928ad723dc4dc433794860cd44c9426d84ca0e8c19b826c8a5f3a2c297856b14a51ad62aa86b7058e16dc35185830a5a15ac52a87710d6a1dba52ac56b0ef1294e72d814702d602d441986671365293e1f382048d070b8c3414611800e1842523c2e30ed1257e00388d887070e0c3e9487d89f221f247bca8311ee2c544ff460187c618022dec95f0f850b8617085bc84170bcc3bc407180e2082a0ecc15b03b1235617282db11a929164fc89b314ee2c5447849c38ace270a11bc23708f62a52400c2e705ca2002521ca43030a05f40724a439cb604e4061826c81cb09b40728146917b0b9416d88bc8c230b8c17286108ca319443b748e384c6037c25480f69173396c0a3863311c5075645c8181049607524e1c5690ad6270a01dc03b044d101e2788406876b164c1da8004948309b41d1814691b30b6c17288d885070bac14148d385b60b944694a3f845a3b9c0ed4a1b8d72286a51ec4470f5d28ee05380cc82f338940ab4137826e05e251cc47f110528de15b87048c8b15f432242298e2e050c3ea403b807608a233cc47d0cf1283650687bc8fff0b9417387fe94671c543cf80690e9528c63d086d30fc928ae51587b0936f163c4db4a2b88761efa313c82709da0ed43134a259e3e2b52472c43f0f7d0fb613088e51cc60fb2510c2b30ec92576159895c89330c0c24c418b8032004c0c54a0f8fbe1f2411c879e83130f2c0c4829c91d3221c00d48d185ca23421d1c0c9141d0e761ce88e907451ff617387fc904f13b44134a1f81ca3a0249dc8431275221e44381969433210c225893b867624ea50bc75b08761d72135c26b0539283e060801a941b10ec3d7406787c611fc0334a0b82d614e2141c3df01720a0c1874a09833e05f40eb4a038cb60f2a07ac3d90a72018c07a86d690b30b9c42c49f384c6396c0c2819b0b92029406642cb9c4a12f2078c2e105ee19d423d80f105951b3e27686ce925f112c49d465989da2c1230dc1e112e917e627c85f88b7b03c42de861a854711b4512416582ca07d2087c269125e03dc0cd8659021e0a8a08dc14300d2046a02cc0f107c60162349c92f000d016602c869293c7166c11644c9820a04ba0f3c473018e13240f38b41008627ca499c9330dad274e02b81d6898f031c263461787be185a0b7c4b900d205ba4e8ccf519f2106466e49cf8cfe19da02fc92700bd272e2298e7e8c2f12e42b986169393))) (q (q (ReplayFast.packedGroup 6 0x1ce02c80b5086a00843f687b711de1f8a02cc06f00b21a5c0c08965076a0994064807312062202039c06f08a2112c0108a5b0fc61c743ca87c50aae019c3e8405980de01cc02c899b028d0166039806f08d6030406480f102ae024c19d82bf063200140b3805904922174279416783de3acc36081a9004227ea085cdd518e20d446e540f18a9e293a049c33504d901ce037846b086a114403981390bba05ac195809280b3008402c40938ffa08544bb407380de1144225840300e612ac751802107ba00844ed83b1073e0162039c40300de1144235807300de1584010871d0ea61ff40498089077e1f8c3d385570711029e04784b107661fea047c3ab10a5022648d83b7096101ce037844b08060ff406084510ffa01cc0b582850cb602241df80210dee1fbc13888c3084902262b0891b063e0c8c002857f0aa101ce0378451121d01be0378965030202241cb869704c6210403983db029a265c5298241005a296c3ce8d4517ea176c323408980de1a5c0c085471082259406480891ce223fa044c06f12ca1a5c13283a30192098c01a884108060224226808f091614040168dd71b860d5c639408f8d2e153c420854d0e0d022634b826503022202037c08913e60224037808f028e095c053885d012d029e2a389ec811f00d401080a710ba00b404740a7804205342b0802d011e01742828903030a033473180a70af213ac6a38ddf105a13e4323408f8fee1d4c3ca87810fda2fe40b3406f811201bc09c8147030a02c403b814d005a03c432e870f0e321c3435c870a80df022422d806f006620d41cb406f8112023c0c280770ac2116c06684530af205340378e631475023e22d8eb311f607d422985791cb61b5c1cb854f0072023c4d883ad0865023e4bd83db005a1e746b88cd31b3e36fc519820311b902264718229011e21740108088811f08a4047814704ae151c3708097804200b43a987950fc61fb42ab865e811f0c340c28077080208a40a6856108423b3c037837b078a0762044c02d0ea61e543f187ed0fd207842d7406f80ba01bc04780890216025a210c30d02fa06145208229004200d420184010d420a1400b817d0ac2109c48d831f06460014210848b035200b42808cd50d7e1942213c40301ce109c0d983dd13b50c361148035061916be2b68994861b396c2a386e10272100c2a584010192158418680770ffa008435087a70fc60f443f4430d86f60f140ed422991c60c344f581cf02d608a2186c9eb02fa061452085af02fa0614712802d13da0c342bc8a11066a1a4a508c9070d27122c28083db0d2516be4f5817d030a290400b85af13d605f40c28a411c4a15842018401142215042a1859d09e60e2c03b89b09423100c4f5828502fa0614520816b0ffa1584186844d142201741fc891b075a14046398dc3069a3732508c425001227de25c852a93db39c4186c02d00421fb43a9871d0fde1f6c27c8143061927ae01a8e5b04ca244a383c3db07561c1a4e9ca6718e110ce1d5843293630e7c1d8891a932f0f6c016879d1bb125ee229845b0af21b82217c579085d24c626b889a864f0c9c0a34835839e226a38dc8350fc51a4e3ce8dd681ff03fc0cd45af8b5e01fc01687fd029a040c078865d0e361c543ce8245126108a60a6802d1a96191c34986eb045124ee638834d1b95246e01689da922709444cb490f8192396c47fc265110313640d489d290bf1a6c3018ae280b31fb438e87c50fa21e543f187a700b21d4a02ac0550ccd214e1d48328905f217c53d474995ce230c56f4747905e1c744fb87d10f021edc42987948907120c536867514c51c1e1ba83288aeb24945738a2913da1ae454340f18e7a1c1c39f874901e21d1a1aec45b01b104ce4408331136229bc53685750265093e4f782fb0cd219c477b824f06ba0f242b5877f0fd61e4c35c87508d7727545088ac90d76243a459c91b1166277a46ec32f0662237245eca77065a2922440cacb066229c216fc88112262b3c16f8a129103220447788bc916729e450d8ada90cb112c497831d1275170e45985c2905f25ec47f882e8def21944f54687819a02940cd45b59d661a1c07144c5898a16d41ac835b1b6516d662f835518b5131637b8c6081b316d43fb80d886ef131400b837694d31f8419887b494cf37541ab8dc093d3117c6454657813e195a4edc9db13d20d341ab8dc893b736fc4cccc6906a236ea403c35706a236c22b8c57113310a5e403829706b20d54648429799020d6c6f94035806a276a0f9c0c7052d05a60f9816894cb0dd41ed4a2b88e611d419c418b83160d1a513c3b107521b424fdc7530fda1e043d3879505321f42049c5d707ee0f641d8809293d331ac1a48c6e92ef1c743f189770ea51e96050831914811e763d287d907861e72432cadd10ca289c4f48ac293ef1f1423f87d087170eac1c5832893d3155c17047a587820f243d24933892a24ca4d2cc7f163e321a47bc8f71349276e7678138939f010419e489d8672079237bc89d1b711ab635682930dee138468449c3938606c40da8c609387314c0de8d888c0b181414a82911a4118163028d92847b360c1a68d84846b08d411e823b1b4918ae542832d14a110a621487c10f6618ac3ef49af8f8211fc3e648c18f661f7c3e688c10f4502ee0218339067a0a8c05d49a9802e004c06644a98b02) (ReplayFast.packedGroup 6 0x4ce46988b30d76072c2db85b90d860f24285812989f225444ee412593f229dc30988f08127024c02c83ef0592008c00c808d132603ec31f81251b8e366c6de80c5021a13841a288590d49049602c8023132603ec00c808d0c7e0494198830d021a10b2092c3450125043643d892a812701644c9801900460b2404680fb0c7e005c08685091cb605ac0e681c3024a04a404988b30d760f2403385710fbd04a66e38dbb1b3636f46d48d8d09c2133448f412581ce114c275843281270fac25b82d70cd61a343348ef7066204cc2b583891116024a086c0fb14ca11a207dc0590032008c04680f10656020a078c0590046109400c808d13260c8c1988082811b06040fb4083884a155c004808315fa07fc02785570396102c46b404f92be072a011c08d062e008c02c899307de0064164802d095e07d46e28de3021a22f4198892a80470b240468317005a008c027407f89fe0ed2027c03507b60ed42e28a0f144a2b5456b8619158d008e02c808d062e264c16484d90046259405a8181006a240c016843507b60ed4027807f06621e746df407f93fa13e44ff404f8aae16dc454807f0d860972011c08d062e00640fa802300b20b2426c899301e20c341ed890302d6073c02781e304520af445986bb148a110c4e9404f818a0ed2011c059059202341f7831713261364279801903ea0f6c00283410ac206ac21a8585076e0fe42ce825701e2008c0b581cf009d031646c88d709ee2352027c3db01e20ed421a8341009e22cc27c88c0809f0dcc12783ba8047264c1868275027202d40928129018a234c45986bb03960f241048023009e0d82062c0c51b7e370c16f84931a81031619888f5065e237432f8a2c812726d440b8388811b01642418005011a1584160408d8852120c1648059132614240a380b5011a024c07d85450a860ca2049c3db086a024c037408d804224341ee896f0a12371c34b8e5b011a15d44b680c48853120c00280590ac210a4160ca2b0672031c4b282c088530f6c24185091cb610a40e781e48a13153c36e442980b210d44c983db090611a4214809307d602d42a68146895f0604244c03505dd120e01a83db0632246a234c03513b503c604182e501e110be09c842f09d5024e212832300120cc40ba809288531094191852301d600221c0ccd71bb20e046e242c987720b221f7c31f14850b2602c82c90852001432c8504826f28744f0891d026e29ea1c7c1cb071e19940ff83ee885b233c2db86c30a1216b2214c2c900b2141421480dd0a821b82214c0590592290c010831913260f7428284ed08b61fdc5fd8b04859301641648505084f21743708547028e031c4bd42c980b2109c216842905920ce401a865688530b2428a842888671814033442d80b2109c16483db085300d444e442780b2109c0c0848708b5109e02c845b018e264c239864f029604c2210c8cf11ae1b4c423430d8aae0c32037cdd900de373a200c5e910cd0ff6173880487d309143cd43c598ea37641a88dce876b31dc6e383571bb50e6626c885483df059c0f78a7a872f00841ee80c4871321c45414373918639542958331097229f219dca1d15be083c56c432385e20bcc4c6430d8ab22f2c48c8a7685df06a40eb425d85f22cf45d2848312962562062ca1d13c22b7412e80c484db37041368da08587059c138c6030c6a2b8a136c62b02ce24640f7c32d0662292a0b3c32f066228ba09bc6b915b903fe50286251201031650e865f1239026e04d88f8804735146b88cd31b3e31bc0118029040604da058c74d0ea21bac3a540ad815a039a03fc5570a6212e42db86670d86120a039c4b90fd1016601a805880df0d246e240678efe1dec375877880b3016413185c901be061434380590b92030413180fe80b30164033806f0d2e06044b2854f0a8e099c36b89031d6600b403981fb085a0edc062407393a63704638834d0756372a037c06700de051c2a38e7100fe01be02c89a900ce01bc4e780730d822174481816b016205141df8e710ac61b043fe802d03de11b41b98167045327bc72a41ef895e11dc2d586c30d8e0fa42dc84691c4613ec3a640b193520d1c4e781e4812f0b0c256407380b2019c03980970b6a0e6436c802107ba1d1a04dca850cbe280204bc05900ce01bc75980b108da026c04b40b180ce0164016806f12de1ff425780210fda11dc41788130f6d026e24481fa80e7051403381e500de0edc259406780b201cc4b280b50d2e152c21a806f01361b0415180b114b6019c50787dc8163109400480f10972181c4a5882081371a5c2a5806f054610d404bca5b012e1ad43f1409794b61ad435287b680e70514039408980420f72039c7fd086a016403780730272051c0b5817d030a152c133801b012e1b04016809b011211b4058832b049239541cd865d0e290226360802d0a9a152c2a787fd086a026c23682490716022204dcba30162059c32e86a50e1d025e039807f828e095c04b407380e601bc03f809b09ae189a04dc06f00e61b0421a80590ffa10a403387bd01361f8203fc07300de1b043fe843500b203c403f803902ce019e2ab86a50f521e143d580670e1d01fe05a87fd072e01fc0b581670aae22a429581df0c0614c4143830f0f61059e51987bd0e2a1e343e48b3700cd03c621280091152024e25c82f908f20cc447a82ef1339)) (q (ReplayFast.packedGroup 6 0x21840068083018a15f41308e5b02d628f409b88d90266235209bc00d04c2396c0b5810682671c042274107918614ac25c87e4818b03143f98581141a03cc2de83e9045502a60548644818b160452e80f30b7a08ac10784fb0189020e092808301be05ac006882b020d04a62ea82d681630f2c0064083801a098472d816b1d0202d42b285830d4617940588083042902c633582d70c0614c42f2830f0161049600682611cb605ac09288d31d16159c3ee4125824a14b42b388d50a5504962c18e8b0d4619ac469860311a9041e083856710020852091c4b909a1041e2c186a30cd63a2c3ff8603100103ee56e8a4b15b208e455c40f18d0a066a063c2e507f9031672f883080bf017c1958afc816304f447940ad8806023a053cc751b8a0d5c6ec407b80f6251a04dcd1b187a0d3468e404f85ca013a04bc3d91c92231c4a3409587720eac290408f9352273a046c43507ea24ca045c14509690226064817880b3022402c893a811336ec63483531b8101fe22885e301a901ee1d483b3086d01661ac834b18d500be6a1830b1b55008e17982f11315008650e81e1123900362b08059004611bc0068021005e238a010c05900461584006808d0042175c2a0854b000a290c37081470632031c22b85ea8043008c02c800d011206040c285ef011a02b401084d70ca61b842a38147017a150c2a2807b10ba05f401a801b067210d42f7808f00fe289c19483b90a4a06fc3c687c90f3e1f7c3a582990ef101fe19c808f02d602d401685ef01160ca41dc8525037e0254518838100fe1e8a04ac7850f561e5c3d9874305321dc2045c339144d0086010846f07ba022c0638147103a095c07687950fda1d4c2fa87e881272a14467864d1501023602c80230ac2003404685d7000a0dd4521408d80461b04044805900420f7422e81810bde05ac19c81ef1b3607340468147016a07bc4b78397058619c4143831107c21f42046c185030211bc133828500f61322044c0590046158400680211cb6121c2a7854b0a8e2c1c2eb86e102ca0f74044808b8672115c0fd826c81130164011846f001a396c2a584870a8e1b844b7856100420f742eb84e9160e095c2a78377072e026c72d854f0ac2152c2a381650dc2099424380210a0e06ac19c83311ada366c6de848906f6144c28d8dbf01f602546d4400d801a019e131869711c5003602c800d1485007e3ef84f90fc1003601180890d82005c00c805908de039c00f89650272051c26481f502d6153c2a582570a8e0404348829b038613cc045839307360c3428483b7020a019c4bc800d0d7e117c3dc87c90f96185c3d5401f8046022402c846f006a007c34b802d00ba0a6c279808d0b1a04042a28543012e024c1f78317076e0e7c09184b0812f0e541c54093802e041427985050da20c641cd888d09460ef2046c02300b211bc0448035003e00b402e8561011a0edc1fc83ab0b0a12b2046c0590046022400f846f0d8200d434b80c71cb605ac016805d053613cc00c81f506ea0c3400b80e70162019c0468e710a8a150c2b1832905ca0e5404b408d9cb6070c00686c1006a017406385050b0a08044ed84a10d7e26bc35682951a2a1384692401f80b200d400c8285003e0234489408b8646109400485230ab2264200fc0230112151c08080590a960a6c142854d0a9e11bc01a80c7020e06ac19c80a7005a13cc047812303f2071c0e9821713b60fbc19c8505076a0434045801f19a20d5c669408b8672315c6368c6909c20cc445e40898a0a00841ee83988047016401182630d2e001a041c4c70d322412011c0590046290a027c2db11b5008e027802303aa016401184270592013c01083dd01060cac18d808b12de04dc0448de2811728ac19580c7032e26040a3883904ae03b40788de2810700640fa8021132624c41ee813701f6022c092404f80460b2402c856109ae013c4208021012611d4041832b03e60c6418b896f026e00141bd8135018a02262cf81250112248457186b913cd020e011809309da016423a801910820b240fa8021009e135c2b08993026e03ec092833117de0dec470831f1b76276c04184cd03923632092c22f150903ee6e38da506620732049c059004621041648021009e135c2b0809306560c6418b833914560014063848706f6051c41c81cf04ae03b406280f181e22b6427f8adc81e3167c0aa80830cd21b9c27f88d6818b37446ed835118ed024e010899312de04dc0b38dc70106022657e84ff03fe235c0e5408391aa2684571404f89ae0222014c8111d21008e00c82c900b2008c010808d0c7e00a4049832b03e60c5c18d8083061a0e646f180c50b6e1b0c02780fa81270b240118059005203c404940fb825222ca049c019011a264c31f830d0126234c45986bb024a16dc1e484430d1a1b0c35981290616143a049c9931bc60434045c3311b8901b625c84cf0bee0b5a014c02300b20064164808d0c7e03ec04981f3061a04cc164802300b20064046809309b20c6c18b81f3065603ec014804f818a043472a86a502d610d4217402986560064046863f1b4a00a40b582fb0cd61a340ff81cf18ee0c5c6e8830d06a2142c0274029863200141bc810704ea06ac6b98153160a0e6c1ca8cd91bb6022c014806d040605da0e6ca85118a2802049c059132603ec01180190592023431f830d0126) (ReplayFast.packedGroup 6 0x223a0a8c60f138a1eca094c2611cb605fc74089a901c102f605e815080cf0adc03340cb8d3208fc15b88908167160426e80cb016612a4045c24b09de00342c08a210972159c0bc846d07b2059427a8129045a14e40458ee7086a074c2c18193104504a60068a210ace12e40b581290516111c19888b50b0505e60068581049613bc4658179044e08b477381d30b0e18742f6828a82f30034510856709de05ac094828b088e1f1a094c18302f60034064844b07f607f400240b3816613c400680ff089204a41258a21134e159c354823102f208b477381d3032622142a94179801a05de0b5860f0aa504a600680b309e203fc224896b134e1aa42fc8552816700342c080ff1196112419780b28197003407d80cb09e2269c35184a9049628842a984ff0d4d032e00685811196003419780fb0167177c510405f8b02032c145896b144202cc4e28583097204a446586a30d5205ac33585b900bd02fe09980be82d3269c35485b904621a8c335856509722bf429e84fb0692133a0b3c36f0c6105961ec8845104d057e30189390cd10556184849c820f11fc0834153856e1c9a078c33101e1052629e834913e904f625c82b882731e7c19687ae826f00340af413387ce12f2087c58f021d046e2ab88aa820f0f8c23140ff85661d8207dc44105661d72079c2b30cd903c62aa85b70d46206c2c140d986262c7449e8712819715a42b3895c81931a7442183e50896191406540c59e260a7205bc4490ec102ce1598a168163148c004c343001102b6394823f0e5502a615b8730812f1bec137401b855a006a049c4430d49020e1f0814880f700340d28e9f113d01de19984fc80cf1cbc21f872a80ab0aac3ba404f85ce20fa010c4511cfd003600680f30041012e40386ee8043019c03d8561004211d404b8055001a09841e5857d02fa012c276804f143e116c04180d907aa02ca027c07b07960984078829c809701dc04b800d079605ac28b896f009e1adc3a482c710be012a02ac09700f6008403b800d0a2e3a041e580b512de05ac05480ad0de2013c02a8092815b13b41e5826110d203c478b40a9921a02a4514892515be2b9c24882f10c3502a6486804b015202b40588ae309220bc44ba40b18c0619a4715820e815b243402580a905e2255c37581e115c502a646d80c90df220c2025ca1d15b2247456e82450095025e03d8337004302a401080b7001900860548021001a145c03b807b018a02d40588185012e1bc4056409789da11b404b40ad8ffa25bc35b8641015a024c1788667071a14d407f40a98042003403d851707aa02a2078c1bf03861b3a010c00d0a2e1ff413080770a0a2434078857d12c6008407d80b102d61adc35882c71c56217c19d4021801a145c13080f10afa258c03b890d0a0a1ff426c8c2b1b4e1bb401084b7027103c6058816b00ee2434282800d0a2e1ff426c8c29121a1adc16380c90922139a064ca230c062872056ca01140a17f450a407b80ce003413083cb015a01ea041c1c1053901ee006851700f60f2c0b5882b00ee020a049c5b30125020e0f7804f010502b62bd80ad020101ee03d85c904c603c2036c34300d902de13085c280f701ec00680b70afa02c417f813280f701dc03d81ef001a145c41480c881f715640e68bda80f702dc0d9800d016e145c3fe826100ee158474080b5114a041c03d40b7801a02dc079c57b04c20a7417f80b0816f01dc058800d0a2e05ac3fe8083016e155c2db84910cee0cbc5268a5110de28d2064c7fd010702dc2ab8082816f2eb407d408f88fe0db2010c02115b901ee0a6807a8107394c138407b8ea61e9c38e811b0fb501de03b8517001901de471800d010602dc03d808f105611c42be84ed04c2158474080c9018202a4767807701e60cd41d283cb026e2ba2079c01b0cb6067c0798a0881533a0406084711056280c19a86a11dd20f2a047c083001a02dc03d808f015211142c08401135a0f3a09cc8290a55023e2be84ed04c2023c7408e5b10d2030c02b8137801602b60e1829c811f11b4276808f1d0202b434040a9801a01ec04180b709da09842c080a91cb625ec582835d039e3082054c07b010602dc276800d12f6023c2b0859707d9023e740808f0152182c01c80cc81672ba41ce407b816e02cc09b8471001a20ac04183d909da01ea09bc0b7001a02cc2c0845904c23a04092819f053a150c0be8168824b032416583a28167020c05b8581024a1bc41ec846d016503ce28f81d2812f01dc04b40b7801a09842b080b710561ff4079857d042a3a0406083cb040a04dc18c80050639041e2be892f038a001443240f381e6003405b84351056041c2e087fd016205f40c28e2501aa0cac4d08a58820f1254079c565001a02dc41587fd1d1502de530800d016205ac74080b5016e041c51e40b78272108446940b38b0210d4079822b14ba02dc50684ad05e213fc0f08477016504e6745852d0ace14ac3ee413384c20a82062ce810019020e00680c51056098474080f1001a03140998083079620ac3fe8e8102fa03042be82610ac204dc3d280050c5d04de0b583e5086a09842c0892f02ae165c37684b70a561c6a099c0b1030a05f40b58083001a03144158a5f1c4a04cc1958e550b8104ce21a80d5070614ac25c88e50fa9022606080c90ac2006c18e8088818b020c00680c50afa)))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c05b81b30af639c421a80250191034e05b868301a60396221872881a7155c04b87288193155c05f872a816f1cbc1588760811b05ac1e5808c8147028c14f40b381ba0ce204bc331071d0236012806c80e301c44d18987188d022e1c38d7880e306dc0d681bb189d01b6038871f02e21cea015caf709b60096006800b005600944268519101e0b6c277824b127e163c03684e90bda03d40598339060e2f82036c00b001a00ac012884d0a32203c16d893f0fda09a412587db016e1af425d84ff10f21b0c33f897103ba0b6445380ed1196119c3e8402580560034523802b00da003401282fd060e1d9474d863880db0b8c015406388460d1a026c17300d900ae015804d0d8221340d980c900c6044c07287ac80c71ed440c87ea809b00ac2bd884d011a39c4228804d00c6034c23689ef134101362ab80630b6e1ac4069868d0d8607ac25d89a109f220c4285809709ca0cac045874d077e0d9402640d38f8203fc3f240638f861ed43f580630fcd0236015848b0af61404046854b01b604040e4829c811f0f8404740c98faa024c3d840c5818a2bf2047c6af163a09e432181ff06cd0236426808d0916140404787d901fe1eea047c4b9109a00342ab808f01ca1da43e1857b0aba0d0c1b8825704f219cc14e8d7d03863822047c5570f9e034c3dc408d8faa08dc2ab87bf0fce10f474240638ae627c42fb886e8057002c006802b027a1eda015c08d001a002c2af808f0afa1a7449787ed0fa2048c031893f0b1e09a4015831d097e011c50c4063801a002c3f484ff125e0cac06483690c46178446581e106ca0f64031875282470234047892f0656112c00587ef0fd212e42b684fb15fa19a471581e916be27d409184770a51023e00587c50fd215cc2ab87ed09fe023c3e8408d801602343f481130f6d0236005800d0fd21f6c1e888cb08e21f4423d856d0aae16dc27e8ef10cc20cac04683030ba10526197821d08f1050e19789a0827f19a43358e2b0d1a025a09ec557027a261419884fc827b0cc4092411b8972046a062c0c50ce104962ab8e550d6e09fc16386410a6d045e1e1889481cb0f240724113866225f2013c0910a06009a059c331016503fe09e823105a61b1c347809681f71984361809881e711f448540f18ada13ec0e585cb0cf503962ab80e189f61a22065c1e90279026623e8499013103161438314812f13ec04b40c19dde2bf205fc56f08fa216c16740b785c62612059c2e312a902b61e4899f0886027e3308154812f14345d2408b865e2562038c17312d100a60b98117064a00a202fc1730053155c20d400b80be0034038802904c2002c15b8a5f011622e4006892f0656268439a408b856e003439584410016297c10a407180be0984006800b1056396c740816b007e020415b872905421cac21d837d0e6500a6014857d00be0984006800b0311019e040829c8053017c006800b00ce269c35186ab051a01c451b8557116e00a2038c05f001a019c4d386a30bca20ac74080b5056e02b202fc00b0a5e017c145844701e1017e005852f00be155c038892f065613f45104071801614bc07d821480bf002c159852f016e0852014c2b710d621b433c87f0804b171c3b3400b805202cc02f809f004a0f2c0bf8e81007e09842be81290ac20394767800b06fe025a012c0b3005215841e58071013e0094014800d0aca017c1e5816b0116183c15b8734813f017c014800d02a60adc2c387288117160411585bd01131e6c27d830102bd00962eb86cf004a002a02fc02907963a0401f817f1c4a01c4415800d146e05ac02f843501aa0cac1738e5480e300a4006807109e2166c2ca83cb02fe05ac7408261011620ac51b805f086a019c2be808880e300a42b283cb02d63a04130800d0ac202cc038882b011611d404f857d160a249c00580c5115d027e2c080b50de2032a045c0290aca0f2c0b5800d0116054a038c0290aca0f2c0bf816b1d0202cc038809f135203840a685810de21154307882d1abd027e0a68581079605fc0b58e81007e09842b08a41024a0cd421a860f105a2e7c6a9803508b231142be83f9069a3562038c0290aca0f2c0b5800d02a601c4045c8ad02a101c6014800d146e0f2c0bf816b1d0200fc130856101662904060805f086a019c2be803500160fe4317809e80bf0b9c419402980e2017c2c084df1442022c4b580bf0516111c01440bf8ace24bc19584fb02d22bf40ce8669069e07a448a40718b02288407f84491d221a8c3358479119613c435485b90ace137c0388075017e25ac12581770a7102fe1e4860315461442038c581144203fc2248e910d4619ac23c88cb09e2137c0598aeb00e225ac1258a3f144203fc224856702ed01c62248e910d560a341e481430939017e02f8a21097203ec038858109be02cc12586cf027e232a038c0fb144212e44b58e910d461aa433582310b72052457e405f81e603fc2c084df0166288425c8e910d4619ac2f28459137a232c038828b00be0cc41258bbd06ce282c0b240718b0203fc51080f31d221a8c33584b9137a232c22c86a90b72137c2388133068e38141a1811312d6092c0b28071017e05ec29c4165829a21246af411389720f2430182f90a2205ac195824103b63b3c0c8405f81e6160422a856500be053457580cf1d16357c0898d028197183c2dd80cb056e) (ReplayFast.packedGroup 6 0x15c767805b026a00d400780c30aba163432980b7019100de237800b018604042a08547006e03dc1248e1f0142015c02d801104be085c0f840a18016030c0808547006e03dc70f846f0a8209240508b2d0426075a050c0a1006e03442e486d10c2a02ce1db89cc8143002c06181010a8e00dc07b8e1f08de150412486530166097c0688e5b014201be10c8b30806f030c00583a1006e01bc0ad81d90c6e17641e280a7858a029a037c3a1004a04d403740d18016056c0ec836a806f030c08085410aba11bc2ce80c3020215042ae846f01a212c4594800d00160e8432980b300de0d1c012801905de087c01b406f801601ba059c0b3067e0942068c0c30b1a002c329846f09460edc068800d021203f2068cb2d1c9e094a061c0d10185042677380c881fb00b41e240ef8eca0246152877a80df00b4037408581de1dfa035c4ed00161d5406182ab0e421b842a084c10186002c3aa82ab0e421b842bc875d10ba10d42a0855d0ec2123c1c882250d861c242ff84a50c121d5c39d8b150ecd014635287628003069c0008eb3021100067638001034e00b46c981b518e1000626180df0426172406f803f0b1e069c03580fd1b5a3624148823b0216147417a8ec71d6618546308d19000202440428db900a2333a085c1a70b923b1c4e141098c0a1c8a07ecb4b01da172405a81a701fa06c4180851d06160c1c5fc8eb30c2a181408a87f481fb069c1808d9281a725cc06940fb8e961d8c0b68730819b033c066803f01bd02de25580b707b611d409784a5020902de4bd86e10a8a053a03ac4bb00ea0e9c1df80b681eb10e457d40f180161dcc155872a81b31ef43df87990f521f0c19883c30339027e08580d9013d034600680d08147028c4bf40ef854a1da2072c40309c5036e0b080f68077387c277803a81b30d6c1a98dc881a71d54155872081a3002c23040c9826204b405280d0818f36340da8c688187002c37a40c1852e0eac32b40bf82ba063c0068b30817b155c4d088c303960cac0b5823301f902b60608b5e8153091c12187508147104c20b409f98d60d3c637405d8b1e00141b2805d016203ba04bc7290e5610e439587250e5a1c9c39482db07c620da012c8fd068d002e005857d004a09840068096813b1cdc122871e80170094006800b013a02a43f1409d801a15ec05f4097812e0f2a04cc4fb07be0d0c2b98af911061b8c321863d090a0f3410482311c5619241af820d174a228420f408f821234bc084866f19c1022604e89a506a20d5c6f4407388462bb2024c43d0091013e1e4804e804b01cc01240838ade21e437e886e810315b410340498b160a240244025804a002c3f14073801614ca033c47d009f125c2f98b5e80931b241668663013100ae2218b64804b002c01287e10ec6156c04f87dc804b002c42688888017020c1308025001615f401583cb1d02030c024817f03460a72024c57d01060984012806680570094041800b04c201cc09488b8801702f401580830ac20094005804910560f2c05f816b0a82022458385d70ea61fb43d387b705ca18a2024c0bd011e00ac0058083016a09842b080250aae02041e5816b0146150404484ef0bae17b402487ed0f4e1a6c40681ff009e072a044c7ef121a02241e387ec810300ac0058083004a031c1e5816b007e3b1c04080ad09ba093431b40898112228a05ec083079605ac015800b0fda230c34d86691c560bf43ed87e9128a1f42039c083079600ac005882b00e60b9c38e40ad93ee228a039c16b00e5023e7408083804a00ac26f407380e614aa02fc2e900bd00ae2bd802b1ce21b0401280bf0106023c069843506620c1431e8649015a0ac43ae858b0ec9023e012857b00561b047388451017e02f4041c02b0d8200942bd80d9010639c421a80ad0e660cc425c80c9060a023c31e88750c92162a06cc57b1ce21144012872881a70f841ef87b8817b0ac43ad40ad815a1cb205bc12102c61b92056c2b10ebd0236199812480ef20545de402b81a601dc740802b0f5a02d42bd8e71086a23bc3eb402b811a034c03b8e81079605fc0c3816b0af6272c01584ef1ce204a421a80ad006a02d447787cd118211ec58280bd075a036a056c7b10f6613fc46182fd02bd027e17180f080ef02b42bd80d31ce2009405b80e505621d943ad8435066215742ab80f501b21d641e08809013e01da06cc5e7103e03644a0875e81eb237c40c876681cb0094390857b1ce210d401280f481af0cc4352827d04f605d417d40ad81a6009405b892d015a035c158894281af0ac406b40ad925a02dc07280f5015a21ca07ac2e30d4a1ca206bc75b0662267c1e4862d11320d8a056c0ad0d49034e0698e8104c215ec0d980a281a702342bd80250056043c0698025016e15ec738843503660ac43ae87650eae1d7c29d85fb0b15034e012857b021e009405b8721004a06cc2bd80c91ce210d439585570e661c9439680fb0972096c30040c98ada15bc44940bf84c2028c0d780979e220a72046c097004a023413088b904c215ec1e58e810186019a046c08d012e15ec738882b0366297c130869f0c9610d414f852b01ae14b429884b90a0210743df4097811a15ec0128e71086a02fc06980f50aae0ac417280970eb502fe2bd8e71036602fc06440f585621cea05fc435004a02dc2ab82b10a5e02fc3ae40c9804a)) (q (ReplayFast.packedGroup 6 0x1b603686c10e8901b6036874300ee0cc457e874c80db01a43a884510e9a01b4065866915fa0cac2f1890680db1d343a0832f131d01a62468275006e135c04b406580e20186398806100d201943948727009a02340104069809a137c398873300c21c9c23c866903d206cc39588d10e69018602680650e62155c03080690d6e0b1c301873280c3018438280650e62155c396873509761adc036800b0e4501b602680210e62155c17082d50e4a0f842c784070e51018602680210e621cd403085890e3d018639887350976019405e404d80da1cdc040873100fa1cd4762804d00c21c7a040c07d012a1cd4040872f010611440f3408380ca1cc42ab86b7058e27c4394408180ca1cc404a807d01061cac0dc808081070194398806d0e6e1cd434f86c310f90206049872880db025403e87310e6a12ec04085410af20374399806d0e55020603e80830e621cd425d856100ca155c04387270bce1c9439682f110760202043c7311ce21b0421a84510e560e143944083810e020c39940878e5e01f42b080650e62155c2f387250e5a0bc4043856d0e65020e398872700ca0f4203ec7330e6201f4394833100ca25f2040c6c10e5501f603e800b0e721c1404087310e6e155c0d9872b01061cbc26d8652810710f437440818e461cc40d9872b0e660bcc041872f117e11f421e8080812b034439c40658e62019416d872505ce1c1406186d50e520cc42c782e50e3e158404a86c3013205ac17d884b0ce21cac143809d1d021c8c2d182f30e5a1cd47628675160e1cba04ec731066202d418986c108861cba04cc73100ca0b6c39282e70e0a1b5439483310b9a02d439a891707c21cb204ac66b0b7e16c417d406580420bac16e87050e4a0264061872f0e62157402387270e6a0254032809c812b0254398409d8e5a0464394409980420bac382846f05ba1c942c782e90e3e1cc406185cf11761c9c39a80958e6e12ec762880a80db13fc03640838e0a0b9c04183d10e4d020e1a18573028a0f6423684b510a210d4228847712521ca203ec00b081101d6005897280d712e427d86c30d8a1b1c33582d30b722bf44fa83490a15019e054809c80431d94061806b036600843b480750ec20f243ae86cd00cd01d6061806b00421da422887630eca01d42a2857901aa1d74195898e80eb030c5aa806b80d61d743ad84650ec60cc403a8671050e2be203ac7630eb627c43b3406b81861d6c3b1807d00421da415a82ba804301ac010875b0eb21d8c3b280830eba2ef440a8478804301ac3ac80750ec21d8c06887650ed615b425c847908a206cc334875d03d20d0c010885d09a61d540ca872080eb0de43b1875901a21dac3b2814900e9020e3b1875b066611e433882870106250c58e875e81070344360876a80fb1b043b0407583661d72036c7270e5a041c39a406980da03ea028c13311d1013627c847509e201d201bc037003a00ee00585f0806f00dc00e8760806f009c00e800d05561cba013c027018500d643b877a804f002c3be800b004e10443b9801d0eee11f4041877a804f007444d80c2803b002c068801d0f020e842c6865302021dcc21a87710ac61dec1a183df006a220c72e84850c8618f410482310c92107c3bc84b9122a1b8c1af802709a500d61988778803b034401b801d0e3a0e842c6865302021c4421a870f0ac61c5c1a187150662220c23f8712803b007406183a10ca600d43d087990f2e03ac3cf4035818604042a0846d0b9e030c08085410b1a10d432983a1006e00d4022803b04b201344dd87510f6a1f0c14181730fc101360618035006e011401d86530202158c2c684350742014402687b111da0e32028c7a90d4a1ef2026c0510e8613ec02687ae80a30d0c05c83df016e0c3a01dc58d086a194c028875a806b030c08085470b1a10d432983a1006e002c13a800d0142297c3138069005a01f401a80a7007501f621a805b075600ea034c5c903360294066403b8a0a378c52a810d06561bca00ec0c3003a0de4329833900d213bc04a803b0a4e2324368403b820215042c680370016129c2c98097049600ec12f40698202158c2c684350ca60e841bc80d900fa259c1bc83ab077e0ce4034847f01320d0c2c88a691bd102663d8832d1bf501f61bc80d9067201f43e7807d0f6a1f9c5348343147101f61bc83c300fa1ebc3ee832d013101f64f78df280d31ee43e587ab01d61f2200ec0d1003a1d4c1d086530e8a1d0c3a688250c8607fc23c874a803b030c01b837901a601f40068653003a0a943ad401d806e003432980cf00d200742c6843507420bb405c89230eb9034e17680d101b603bc39c80d30ca60a1c394855903bd03be0b582a701860e842c686530202028421a880312461d6a06dc06906f2036c01b807d168d036e03482ed06f2034401b821103be090414380d3037a06c406d80ef00622e8c62640ef9996070461940db8c6e3adc66640d38e720e84329872b104a1ca2068c581018502de31e8e2b0c8608c427d85a905221352050c0f1001a1d7204bc00b01a501be00580ee806f028401b83d707a60ea400580c30742194c08080050a8e02dc12981a70c6e034414d8e5b028e00fc04b806f01ed02de01b846f0752030c00580050b1a12ac329855d01420f5c00681d904a2059c12482ef03ae085c11080db081d028601b846f1dce) (ReplayFast.packedGroup 6 0x30a039c585018501c62bd80c280db114406140318f7e275c018843d0935007e061802f000a007c26b804c803f00bc010800b010a0194152877b00da02643b98343003e030c017800b00420a943bd808500ca01b404c877306861144079803a80db002c3b883310339007e028801f1bfa34a420a887680cb002c03840638202030a028c00f01320b14190404996aa030a022c045054a254c4a7894d06862c4425c8908808b26e44da80ff1365010e36080c28083030c005802f0d820662004c331001100fe2b6856f0f7d00f64e8827f011500e604689ab06ae025a019cc3f052631aa009c47f002500c63df847d13ad007e057800f8186003c2c6401b952626fc0248a98802711ec3dd400380060d2c28e400f818611cc23584710132003c738854502b2001400684d700e60f6c1a38ecf03c9003e061800f00f6030c23882bf080a39c42a38147107a11cc022884f112e0cac09a80c308d611c41ed80991ce215ec2a3814708e6053402580210f3a02142ad806d0bb6023c120810312220192007c0c300261014193800e8027030c2f18012801f030c239846b009611c404c832b07fe0afc0078e710af6006c0b5818d09ae1e74010806d0ab602141758e55003e1a2200dc0c31ce215ec23883ff001e0264239832b08d6012c2cd807900ae387c03280210482156c00284d7007d004e04c80d502ae2bbc0ac8907000a006c061800d0b1a004c01881cf03a2278a00dc0c310ba0f6a009c06303c9003e443846b0022003c02880130132006c0ac8033068e00e200dc0c3110e010c01e89e304821014025847308d600440078051002639c4061832b0132151c2bd801b0042156c03a885d007f1e74042806d05d6176a01cc041007e00e40f289e307b6147c06040998366030a04bcd371c26117c706408f82222c041ad808e812727bc09c408d992a27a462140538ff207b427940018002014a042c00b010901462388050811304fc57e40878a4602c41918b19084901fe26b80c280f7135c002401b8156006a03bca07119a09fc3a74071854a1de2037cda906163502036c71107c601b2035c74b00d61d42036c70b0e221c5438b82590aee046a034c8e7027612d2013c02704e5019e0138672808f009c0234061804e1b6a02fc0270c11016e013812680ab009c306404f804e1672026c04f0041012e046800100dd01262ab8620805f0034000804c804f1574061402389f6277a004c67d15f100160008060800700bc18083031a790006155809b018609d402481ab00161b0401380a1000a000c00080df001202ec36a84db0ef61c2c52b89b700ed0026024800900fe002c3bc870b05ce027440c877c8013001400080df0b9200fc13a80490d820284001829b010e130a002c1ab00b50006005827500921b04050800108a2027403d8003000a0a8c19c8067005a031a002c07b000a01c40d5824c800b024c024807b0356000422882750d82028400180bb004605ac04e8435001615bc23f800506ca012c1fb8067018e0024441400584ea012436080a108fe002c1f98655059a03d43bd4003800a015423f80028047002c000808900d205ac03d81ab0092114404e80bb0546019c063805f084a01b4011408983560124228809d086a09d436080a10ade158400584ef00ba015458d8249098202ec23f849f01120d044418067865a23da025c1ab04aa019c0254001801609d402486c1014206ac738854500020354162802d0ef60d0c0d3809680030124738854704ea1b0405081ab0016000404e409798d606d46c7407b801601ea000c4390002051a024c0c3012e002c02a8099014a06cc05080490ef5029602a8099013a002c3bc89370ef9027600587708137025c010409980161dda04bc1ab00e9025623d847f137d024e005877480ab002c02a408d801624d2043c219017d020e1cd888d026202940724081854a0aac037406583a6019203ec347003206a203bc76f0ef205bc39e406985561dfa02fc1b11391012e02584c5075610344c4404b8096017c0348d671ad60d341d58d6880d30034034800b1d3e361c0da806080d31b04250800b001a09d4050804d036a18cc1d580e7047a04dc016809b1b5610646d7405f80961b040068c5f18921284631800b0c660eac07385a101e1012e360804b0772017c63383b718c6169462c405f801a0d5c0c58d66809f0a9401340298f1e01dc0278a5b0f1a15b43c4855700521e2c23d836c809f1e3c034878300ee013c3c984ed0ada017c21a80290f1611d43c4847b0b4e1b0c364828d092e0efc3c682770f2101de3c784ff0f2101a63c780290f161e340a4878700be01dc226878500521e2c08c8788809f00a43c5804f08f61e22027c05f086a00a4027878a80bf1e3403b80290f16017c23e85d30f0d017e02f878500d21e4c01482bb0f15017e040802100ee01f419580830f0611c448388630a9202d42e7805f0e7d020e197807d80521e2c3c4847b00d21e4c056878e80d301dc2c680770102008426b80611cfe01f2014c0290102237a014c79100521e1440c878c80530204010808308da01dc228878d005201dc034806b0f25020e3c1879102861e32040c00d00c2002c155876c80ef1e5400580770ed901f6153876c80ef0aa4157806f80420034030406d865e045a035c06d0aba11b4493800b04ea00b4037806b1749))) (q (q (ReplayFast.packedGroup 5 0x6600680050036005e00184ab003e128c02180630e06151c1d8834700fa012c00c801704be075c01c810500aa03dc10f81f08037000c255801f000a00bc03f8011810a00b410583c3008e0bcc3b7400d800a11bc001806d008612340178ee7004a00dc010843100fe019400a8045066204d406484a31d9e00f2001c0050016000c006802f00420b8c2ad80e10121003e0408034801b00bc0458084800701e40014009805e0212001c00b077e000c045802f0056002425984b500ea0edc00781e5002a074400d851c801300fc018800d004200ec27d8041002200245d286c505a6133c25c87d280230d54011400986060a946aa80510011003601883bf079200441a1843d08fa00cc181800c806735541db8d5c801b00341db81a08063008415289d707922792015c02f01160efc0018069000d008e029802a8007002c0a5802f0116008c0218015003601140a280e9010a0084001806503520cc430280890ef5008e045802f0132003c0288023001601640a580490a8a065c0ab8ecf065600c401580b1013e0eb40514031806201242a3811d033500c600781970a8a01240a540238132022c017805700460efc1aa8031001600ac0378052806301d402b802306b6014414780590c760724019402380ae01d40288099011600bc00f83ad00460a3c02c863b039206a401983590056028c029829307a60afc6934023803e0ebc04583ad00a20264017800b00b2008c0518dd10f7e13ec0084023811600bc042800b003e012c1d7808b075a014404c803113821f7423f80231c1500c6180800b0096003c04c81410a221a343358031009215140ab832b15fa1dea018c695051a1a2c715809516be00c202bc0511b96015c00f83ad075e380c2d28e0680af0144005805900ae00bc04583bf029601be0058983010a1de44a4877a80b3003c04c80ae80af34ac1498dca80830d241a1802a80130f243d689bf0012275200ac02b002a0cc40204053887a008417182a513aa25f44eb403b854a2762015c7bf0022022400a401b8872011200ac9c1054a256a008c9c7054a2582006c281001a37241a58dbe801b0d541a78dba800f021401083c90075000e23780070dfe005400880570182079403f8002800f0eac046400387560eb400886ff00060f6c03d80e300ae10ac02c808700a60152001c3ad07520eac00c8011077e0f4c0018071033e09aa001c0e30dfe09bc0038251001a10ac00d80870282000c037401b885621fc37f826f000e184404381df01460a343df801b093a216401585990886230c0b988ea811b0edc256406b80d6030a045c85d018501ee73f80c280f3174c06140758b1a) (ReplayFast.packedGroup 4 0xbc00280370012008403f88ed00ee22c2004c48d000a00dc03f80188003000c0368043005e0014006805d00020b1400e807f09961bfc19c805f107a0024255801f002200bc010801506a2312c13f8c38802b33cc13f8d6e801300140218003001a01740368001003a0ce402f802f00fe01cc195846f010600840358055005a00a4030833d025603b436f861f057a0b1c3658aff0fc21de417b87dc8003000400a8009003900561d580b28013001403f80010086000c006805d08de01b401780170942006c010800900be013c0988093044600f400a4009805e00840328003005e0034010800500fe005c1df806d0012020439e877106620fc200dc00500fe02d400cc00300da010c21a802f0031005e001806d008600bc00f801500220084022806506622662000c00d000a000c0368043086a00bc00b807f000202d400cc0150042011403283df0662031404840018032000c25184ab000a010c006805d08de01b4017807300fe006c01183b107720d1c033807d073e009c025812f01260b446e18c6919a2363468d8235002a12040004023800a01fc00184a300da010c21a802f0045006e002807f000601cc2518043001a01740368435005e047c02d801b00470054010804500ca0cc44e8827d10ae012a00dc347004e03e429f821b09e5)) (q (ReplayFast.packedGroup 1 0x6074802f0042000c21a8001000b0a943bc80d70ee100060178005000201fc0264001805e000404c8007010a012c009800e80030004001806d091a) (ReplayFast.packedGroup 0 0x2c01780030002008404c84350009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26876 : (runProg 6 (evenMask 217) (s26876,get4 s26876 0) p26876).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h36 h46 h52 h54 h63 h64 h76 h94 h95 h100 h103 h109 h114 h115 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u39 := (R u103 Z1977 103)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s26876 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4932 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1081,Z5549,Z1081,Z1081⟩,⟨Z2175,(R Z6600 u95 95),Z2175,Z2175⟩,⟨Z3505,(R Z7825 u52 52),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z305 7),(R Z5098 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1305,(R Z5781 u115 115),Z1305,Z1305⟩,⟨Z2414,(R Z6861 u52 52),Z2414,Z2414⟩,Z3805⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u109 109),Z5283,(R (R (R Z649 u69 69) u79 79) u109 109),(R (R (R Z649 u69 69) u79 79) u109 109)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5960,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u63 Z2840 63),Z7167,(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4683 u114 114)⟩,⟨⟨Z901,(R (R Z5408 u115 115) u117 117),Z901,Z901⟩,⟨Z1937,Z6264,Z1937,Z1937⟩,⟨Z3071,Z7572,Z3071,Z3071⟩,(R (R Z4811 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4968,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1118,(R Z5578 u115 115),Z1118,Z1118⟩,⟨Z2217,(R Z6696 u52 52),Z2217,Z2217⟩,Z3594⟩,⟨⟨(R u1 Z405 1),(R Z5181 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1392 u92 92) u95 95),(R Z5804 u114 114),(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨Z2485,Z6890,Z2485,Z2485⟩,Z3858⟩,⟨⟨Z683,(R Z5305 u115 115),Z683,Z683⟩,⟨(R u65 Z1700 65),Z6028,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2925 u128 128),(R Z7261 u95 95),(R Z2925 u128 128),(R Z2925 u128 128)⟩,(R (R Z4752 u12 12) u76 76)⟩,⟨⟨(R (R Z964 u67 67) u87 87),(R Z5456 u109 109),(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨Z1973,Z6348,Z1973,Z1973⟩,⟨(R u63 Z3229 63),(R Z7656 u95 95),(R u63 Z3229 63),(R u63 Z3229 63)⟩,(R (R (R Z4854 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5023 u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1182,(R Z5733 u115 115),Z1182,Z1182⟩,⟨(R u36 Z2250 36),Z6764,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3710⟩,⟨⟨Z476,(R Z5214 u109 109),Z476,Z476⟩,⟨Z1458,(R (R Z5832 u109 109) u117 117),Z1458,Z1458⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6937 u95 95),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3881⟩,⟨⟨Z758,(R Z5368 u115 115),Z758,Z758⟩,⟨Z1765,Z6084,Z1765,Z1765⟩,⟨(R u121 Z2954 121),(R Z7453 u95 95),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z999,(R Z5475 u114 114),Z999,Z999⟩,⟨(R u36 Z2041 36),Z6436,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3352,(R Z7772 u95 95),Z3352,Z3352⟩,(R (R (R Z4872 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5047 u115 115) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1265 121),(R (R Z5762 u109 109) u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2313,Z6835,Z2313,Z2313⟩,Z3759⟩,⟨⟨Z535,(R Z5260 u109 109),Z535,Z535⟩,⟨(R u62 Z1510 62),(R (R Z5863 u115 115) u117 117),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2735,Z7063,Z2735,Z2735⟩,(R Z4299 u117 117)⟩,⟨⟨(R u65 Z851 65),Z5387,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u36 Z1843 36) u52 52),Z6176,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7487,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z1032,(R Z5497 u114 114),Z1032,Z1032⟩,⟨(R u57 Z2089 57),Z6502,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3422,(R Z7795 u95 95),Z3422,Z3422⟩,(R (R (R Z4891 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4938,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1088,(R (R Z5561 u109 109) u115 115),Z1088,Z1088⟩,⟨Z2185,Z6636,Z2185,Z2185⟩,⟨Z3527,(R Z7830 u52 52),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z337 7),(R Z5144 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5790 u109 109) u114 114),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u103 Z2432 103),(R Z6867 u52 52),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3823⟩,⟨⟨Z653,(R (R Z5288 u109 109) u117 117),Z653,Z653⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5976,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2888,Z7215,Z2888,Z2888⟩,(R (R Z4735 u12 12) u76 76)⟩,⟨⟨(R Z912 u114 114),Z5415,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6284,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7584,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,(R (R (R Z4818 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4972,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1126 u94 94),Z5584,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2236,(R Z6709 u52 52),Z2236,Z2236⟩,Z3619⟩,⟨⟨(R u65 Z422 65),Z5194,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1398 28),(R Z5812 u117 117),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2495,Z6896,Z2495,Z2495⟩,Z3862⟩,⟨⟨Z696,(R Z5319 u109 109),Z696,Z696⟩,⟨Z1706,Z6040,Z1706,Z1706⟩,⟨(R u57 Z2933 57),Z7273,(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4758 u12 12) u76 76)⟩,⟨⟨(R (R (R Z969 u67 67) u87 87) u115 115),(R Z5460 u117 117),(R (R (R Z969 u67 67) u87 87) u115 115),(R (R (R Z969 u67 67) u87 87) u115 115)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z6376,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7697 u95 95),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R (R Z4859 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5030 u109 109) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1205,(R (R Z5739 u114 114) u117 117),Z1205,Z1205⟩,⟨(R u36 Z2259 36),Z6795,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3716⟩,⟨⟨Z486,(R Z5218 u117 117),Z486,Z486⟩,⟨(R Z1469 u61 61),(R (R Z5839 u114 114) u117 117),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2626,Z6951,Z2626,Z2626⟩,Z3885⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),(R Z5374 u109 109),(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u36 Z1819 36),Z6098,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u121 Z2959 121),(R Z7458 u95 95),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z1006,Z5479,Z1006,Z1006⟩,⟨(R u36 Z2047 36),Z6452,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3373,(R Z7777 u95 95),Z3373,Z3373⟩,(R (R (R (R Z4877 u12 12) u76 76) u109 109) u114 114)⟩⟩,⟨⟨⟨Z267,Z5057,Z267,Z267⟩,⟨(R u121 Z1274 121),(R Z5766 u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6848 u95 95),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3775⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u79 79),Z5266,(R (R (R Z544 u67 67) u76 76) u79 79),(R (R (R Z544 u67 67) u76 76) u79 79)⟩,⟨(R u62 Z1518 62),Z5874,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7078,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4405 u117 117)⟩,⟨⟨Z859,(R (R Z5392 u109 109) u115 115),Z859,Z859⟩,⟨Z1879,(R Z6200 u95 95),Z1879,Z1879⟩,⟨(R u57 Z3021 57),Z7515,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4796 u12 12) u76 76)⟩,⟨⟨Z1047,(R Z5503 u117 117),Z1047,Z1047⟩,⟨(R u121 Z2119 121),Z6524,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3443,Z7800,Z3443,Z3443⟩,(R (R (R Z4896 u12 12) u76 76) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4945,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1102 u54 54),(R Z5566 u114 114),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2189,Z6656,Z2189,Z2189⟩,⟨Z3534,(R Z7844 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z341 7),(R Z5157 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1346 28),(R Z5794 u109 109),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2461,(R Z6876 u52 52),Z2461,Z2461⟩,Z3829⟩,⟨⟨Z663,(R Z5293 u115 115),Z663,Z663⟩,⟨(R u1 Z1672 1),(R Z5996 u95 95),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7224,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R Z916 u114 114),(R Z5423 u109 109),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1959,Z6304,Z1959,Z1959⟩,⟨(R u62 Z3190 62),(R Z7599 u95 95),(R u62 Z3190 62),(R u62 Z3190 62)⟩,(R (R (R Z4822 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5008 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),(R Z5717 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2240,Z6716,Z2240,Z2240⟩,Z3658⟩,⟨⟨(R u65 Z430 65),(R Z5200 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5819 u109 109) u117 117),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R Z2504 u128 128),Z6900,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3873⟩,⟨⟨(R Z704 u94 94),Z5325,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u36 Z1726 36),Z6052,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u57 Z2945 57),Z7303,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4762 u12 12) u76 76) u114 114)⟩,⟨⟨(R u28 Z975 28),Z5466,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z6400,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨Z3321,Z7705,Z3321,Z3321⟩,(R (R (R Z4863 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5036 u114 114),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z5748 u117 117),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨Z2280,Z6810,Z2280,Z2280⟩,Z3733⟩,⟨⟨(R Z490 u76 76),Z5228,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1490,(R Z5844 u115 115),Z1490,Z1490⟩,⟨(R Z2635 u52 52),(R Z7001 u95 95),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z4067⟩,⟨⟨(R u1 Z814 1),(R Z5378 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1825 36),Z6120,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u121 Z2964 121),Z7465,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4781 u12 12) u76 76)⟩,⟨⟨Z1015,(R Z5485 u109 109),Z1015,Z1015⟩,⟨(R Z2054 u39 39),Z6468,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z3384,(R Z7781 u95 95),Z3384,Z3384⟩,(R (R (R Z4881 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨Z290,Z5073,Z290,Z290⟩,⟨(R u121 Z1280 121),Z5771,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2391 126),(R Z6852 u95 95),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3782⟩,⟨⟨Z609,(R Z5271 u114 114),Z609,Z609⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5906,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u126 Z2818 126),(R Z7137 u95 95),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4567 u114 114)⟩,⟨⟨Z879,(R Z5397 u114 114),Z879,Z879⟩,⟨(R Z1895 u39 39),Z6224,(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7534 u95 95),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R (R Z4803 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),(R Z5534 u109 109),(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2151,(R Z6576 u95 95),Z2151,Z2151⟩,⟨Z3456,Z7809,Z3456,Z3456⟩,Z4904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4949,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1109,(R (R Z5573 u114 114) u117 117),Z1109,Z1109⟩,⟨Z2207,Z6680,Z2207,Z2207⟩,Z3570⟩,⟨⟨(R u1 Z389 1),(R Z5170 u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z5799,Z1358,Z1358⟩,⟨(R (R Z2477 u46 46) u64 64),Z6885,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3835⟩,⟨⟨(R Z677 u46 46),(R (R Z5299 u114 114) u117 117),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1692 65),Z6012,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2916,Z7244,Z2916,Z2916⟩,(R (R (R Z4747 u12 12) u76 76) u117 117)⟩,⟨⟨Z940,Z5428,Z940,Z940⟩,⟨Z1966,Z6328,Z1966,Z1966⟩,⟨(R u126 Z3205 126),Z7608,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4850 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5015 u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1145 7),(R (R Z5727 u109 109) u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2244 36),(R Z6739 u95 95),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3677⟩,⟨⟨Z459,(R Z5204 u117 117),Z459,Z459⟩,⟨Z1447,(R (R Z5826 u109 109) u114 114),Z1447,Z1447⟩,⟨(R u57 Z2509 57),Z6927,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3877⟩,⟨⟨(R u7 Z720 7),Z5363,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z6066 u95 95),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u121 Z2949 121),Z7403,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4766 u12 12) u76 76)⟩,⟨⟨Z982,Z5470,Z982,Z982⟩,⟨(R u103 (R u71 Z2022 71) 103),Z6420,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨Z3335,Z7723,Z3335,Z3335⟩,(R (R (R Z4868 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),(R (R Z5042 u114 114) u115 115),(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u57 Z1239 57),(R Z5757 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6830 u95 95),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,Z3739⟩,⟨⟨(R Z514 u12 12),Z5232,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1498 u94 94),(R (R Z5855 u114 114) u115 115),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2713 u100 100) u114 114) u115 115),(R Z7008 u95 95),(R (R (R Z2713 u100 100) u114 114) u115 115),(R (R (R Z2713 u100 100) u114 114) u115 115)⟩,(R Z4231 u114 114)⟩,⟨⟨(R u1 Z830 1),Z5383,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1833 36),Z6148,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7472 u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4788 u12 12) u76 76)⟩,⟨⟨(R Z1021 u92 92),Z5491,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2070,(R Z6488 u52 52),Z2070,Z2070⟩,⟨Z3390,(R (R Z7789 u52 52) u95 95),Z3390,Z3390⟩,(R (R Z4886 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5081,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u28 Z1290 28),(R Z5776 u114 114),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2402,Z6856,Z2402,Z2402⟩,Z3787⟩,⟨⟨Z623,Z5275,Z623,Z623⟩,⟨(R u63 Z1568 63),Z5934,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u63 Z2827 63),Z7149,(R u63 Z2827 63),(R u63 Z2827 63)⟩,(R (R Z4633 u109 109) u117 117)⟩,⟨⟨Z890,(R (R Z5403 u114 114) u115 115),Z890,Z890⟩,⟨Z1924,Z6244,Z1924,Z1924⟩,⟨(R u121 Z3047 121),Z7543,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R (R Z4807 u12 12) u76 76) u114 114)⟩,⟨⟨Z1076,(R Z5545 u114 114),Z1076,Z1076⟩,⟨(R Z2161 u46 46),(R Z6585 u95 95),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3495,(R Z7813 u52 52),Z3495,Z3495⟩,Z4921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4933 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1082,(R Z5551 u109 109),Z1082,Z1082⟩,⟨Z2177,Z6604,Z2177,Z2177⟩,⟨Z3519,Z7827,Z3519,Z3519⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z5100,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨Z1313,(R Z5783 u117 117),Z1313,Z1313⟩,⟨(R u63 Z2417 63),Z6864,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3806⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5285 u109 109),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5964,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u63 Z2843 63),(R Z7168 u52 52),(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R Z4711 u117 117)⟩,⟨⟨Z902,(R Z5409 u115 115),Z902,Z902⟩,⟨(R (R Z1945 u46 46) u54 54),Z6268,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7580,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R (R Z4815 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4969,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1121,(R Z5579 u115 115),Z1121,Z1121⟩,⟨Z2222,(R Z6704 u52 52),Z2222,Z2222⟩,Z3595⟩,⟨⟨(R u65 Z415 65),(R Z5185 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1393 u95 95),(R Z5805 u114 114),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2487,(R Z6892 u95 95),Z2487,Z2487⟩,Z3859⟩,⟨⟨Z689,(R Z5308 u117 117),Z689,Z689⟩,⟨(R u65 Z1701 65),Z6030,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2928 u128 128),(R Z7262 u95 95),(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R (R Z4753 u12 12) u76 76)⟩,⟨⟨(R (R (R Z966 u67 67) u87 87) u115 115),Z5457,(R (R (R Z966 u67 67) u87 87) u115 115),(R (R (R Z966 u67 67) u87 87) u115 115)⟩,⟨Z1974,Z6352,Z1974,Z1974⟩,⟨(R u63 Z3230 63),(R (R Z7658 u52 52) u95 95),(R u63 Z3230 63),(R u63 Z3230 63)⟩,(R (R (R Z4855 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5025 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u32 Z1193 32),(R Z5734 u117 117),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u36 Z2253 36),(R Z6777 u52 52),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3712⟩,⟨⟨Z483,Z5215,Z483,Z483⟩,⟨Z1459,(R (R Z5833 u109 109) u117 117),Z1459,Z1459⟩,⟨(R (R Z2582 u52 52) u54 54),Z6941,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3882⟩,⟨⟨(R u32 Z774 32),(R Z5369 u117 117),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u36 Z1773 36),Z6090,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u121 Z2955 121),(R Z7454 u95 95),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨Z1000,(R Z5476 u115 115),Z1000,Z1000⟩,⟨(R u36 Z2042 36),Z6440,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3353,(R Z7773 u95 95),Z3353,Z3353⟩,(R (R Z4873 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5051 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1268 121),(R (R Z5763 u109 109) u115 115),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6836,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3760⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u79 79),(R Z5262 u114 114),(R (R (R Z540 u67 67) u76 76) u79 79),(R (R (R Z540 u67 67) u76 76) u79 79)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R (R Z5864 u115 115) u117 117),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨Z2738,Z7064,Z2738,Z2738⟩,Z4303⟩,⟨⟨(R u65 Z853 65),Z5388,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u36 Z1844 36) u52 52),Z6184,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z3018,Z7490,Z3018,Z3018⟩,(R (R (R Z4793 u12 12) u76 76) u114 114)⟩,⟨⟨Z1038,(R (R Z5499 u115 115) u117 117),Z1038,Z1038⟩,⟨(R u57 Z2095 57),Z6508,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3425,(R (R Z7796 u52 52) u95 95),Z3425,Z3425⟩,(R (R (R Z4892 u12 12) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4941,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1093,(R (R Z5562 u109 109) u117 117),Z1093,Z1093⟩,⟨Z2186,Z6644,Z2186,Z2186⟩,⟨Z3528,Z7831,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z338 7),Z5148,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1339 u94 94),(R (R Z5791 u109 109) u115 115),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z6872 u52 52),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3826⟩,⟨⟨Z654,(R Z5289 u109 109),Z654,Z654⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5980,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7220,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R Z913 u114 114),Z5420,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1953,(R Z6288 u52 52),Z1953,Z1953⟩,⟨(R Z3121 u92 92),(R Z7586 u52 52),(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4973 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1127 u94 94),(R Z5712 u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2237,(R Z6712 u52 52),Z2237,Z2237⟩,Z3620⟩,⟨⟨(R u65 Z424 65),Z5197,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5814,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2498,Z6897,Z2498,Z2498⟩,Z3863⟩,⟨⟨(R Z699 u94 94),(R Z5321 u114 114),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1712,Z6041,Z1712,Z1712⟩,⟨(R u57 Z2936 57),Z7274,(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4759 u12 12) u76 76)⟩,⟨⟨Z970,Z5462,Z970,Z970⟩,⟨(R u103 (R u71 Z2010 71) 103),Z6380,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7698 u95 95),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,(R (R (R Z4860 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5032 u109 109) u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1221,(R Z5741 u114 114),Z1221,Z1221⟩,⟨Z2269,(R Z6797 u95 95),Z2269,Z2269⟩,Z3718⟩,⟨⟨(R Z487 u76 76),Z5220,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1470 u61 61),(R Z5840 u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2631,(R Z6957 u52 52),Z2631,Z2631⟩,Z3886⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),Z5375,(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z809 u72 72) u76 76) u79 79) u96 96)⟩,⟨(R u36 Z1820 36),Z6100,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2960 121),(R (R Z7459 u52 52) u95 95),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4778 u12 12) u76 76) u114 114)⟩,⟨⟨Z1008,(R (R Z5482 u109 109) u114 114),Z1008,Z1008⟩,⟨(R u36 Z2048 36),(R Z6457 u95 95),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3375,(R Z7778 u95 95),Z3375,Z3375⟩,(R (R (R (R Z4878 u12 12) u76 76) u109 109) u115 115)⟩⟩,⟨⟨⟨Z268,Z5064,Z268,Z268⟩,⟨(R u121 Z1276 121),(R Z5768 u114 114),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),(R Z6849 u95 95),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3776⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z5268,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u62 Z1519 62),Z5878,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7079,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R Z4407 u117 117)⟩,⟨⟨Z864,(R (R Z5393 u109 109) u117 117),Z864,Z864⟩,⟨Z1888,Z6208,Z1888,Z1888⟩,⟨(R u57 Z3022 57),Z7517,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4797 u12 12) u76 76)⟩,⟨⟨Z1049,(R Z5504 u117 117),Z1049,Z1049⟩,⟨(R u121 Z2123 121),(R Z6528 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3445,(R Z7801 u52 52),Z3445,Z3445⟩,(R (R (R Z4898 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4946 u114 114),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1103,(R Z5568 u117 117),Z1103,Z1103⟩,⟨Z2194,Z6661,Z2194,Z2194⟩,⟨Z3545,(R Z7846 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z343 7),(R Z5160 u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1347 28),(R Z5796 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2463,(R Z6879 u52 52),Z2463,Z2463⟩,Z3830⟩,⟨⟨Z664,(R Z5294 u117 117),Z664,Z664⟩,⟨(R u1 Z1677 1),Z6000,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2905,Z7226,Z2905,Z2905⟩,(R (R (R Z4743 u12 12) u76 76) u109 109)⟩,⟨⟨Z917,(R Z5425 u114 114),Z917,Z917⟩,⟨Z1960,Z6308,Z1960,Z1960⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R Z7601 u95 95),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩,(R (R Z4823 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5010,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),(R Z5719 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2241,(R Z6729 u52 52),Z2241,Z2241⟩,Z3663⟩,⟨⟨(R u65 Z431 65),Z5201,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R (R Z5823 u109 109) u114 114) u115 115),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R Z2505 u128 128),(R Z6923 u95 95),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3874⟩,⟨⟨(R u7 Z710 7),Z5330,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1729,Z6056,Z1729,Z1729⟩,⟨(R u57 Z2946 57),(R Z7323 u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4763 u12 12) u76 76) u115 115)⟩,⟨⟨Z976,(R Z5467 u114 114),Z976,Z976⟩,⟨(R u103 (R u71 Z2018 71) 103),Z6404,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨Z3326,Z7707,Z3326,Z3326⟩,(R (R (R Z4864 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5038 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R Z5753 u109 109),(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨(R (R Z2290 u76 76) u100 100),Z6814,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,Z3735⟩,⟨⟨Z491,(R Z5229 u114 114),Z491,Z491⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5848 u117 117),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R Z2637 u52 52),(R Z7004 u95 95),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4083⟩,⟨⟨(R u1 Z817 1),Z5379,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1827 36),Z6124,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2965,(R Z7466 u52 52),Z2965,Z2965⟩,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R Z1017 u92 92),(R Z5486 u109 109),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u103 Z2058 103),Z6472,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z3385,(R (R Z7785 u52 52) u95 95),Z3385,Z3385⟩,(R (R (R Z4883 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨Z292,Z5078,Z292,Z292⟩,⟨Z1282,Z5772,Z1282,Z1282⟩,⟨(R u126 Z2393 126),(R Z6853 u95 95),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3783⟩,⟨⟨Z615,(R Z5272 u115 115),Z615,Z615⟩,⟨(R u63 (R u32 Z1560 32) 63),(R Z5918 u95 95),(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R (R Z2821 u114 114) u117 117),(R Z7138 u95 95),(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,(R Z4573 u117 117)⟩,⟨⟨Z882,(R Z5398 u115 115),Z882,Z882⟩,⟨(R Z1897 u39 39),Z6232,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R u57 Z3032 57),(R Z7538 u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4804 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5537 u115 115),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R Z2157 u46 46),(R Z6580 u95 95),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3458,(R Z7810 u52 52),Z3458,Z3458⟩,Z4905⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4950,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1112,(R Z5574 u114 114),Z1112,Z1112⟩,⟨Z2210,(R Z6684 u52 52),Z2210,Z2210⟩,Z3589⟩,⟨⟨(R u1 Z392 1),(R Z5174 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1388 u92 92) u95 95),Z5800,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R Z2479 u64 64),Z6887,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3837⟩,⟨⟨(R Z678 u46 46),(R Z5300 u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1694 65),Z6016,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2917,(R Z7257 u95 95),Z2917,Z2917⟩,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨Z942,Z5429,Z942,Z942⟩,⟨Z1969,Z6332,Z1969,Z1969⟩,⟨(R u126 Z3207 126),(R Z7652 u95 95),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R (R Z4851 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5017 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1146 7),(R (R Z5728 u109 109) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2245,Z6753,Z2245,Z2245⟩,Z3696⟩,⟨⟨(R Z461 u12 12),Z5206,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1449,(R (R (R Z5828 u109 109) u115 115) u117 117),Z1449,Z1449⟩,⟨(R u57 Z2512 57),Z6928,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3878⟩,⟨⟨(R u7 Z722 7),(R Z5365 u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z6068 u95 95),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u121 Z2950 121),Z7408,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R u28 Z984 28),Z5471,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z6424,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨Z3337,(R Z7769 u95 95),Z3337,Z3337⟩,(R (R Z4869 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R Z5043 u114 114) u117 117),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z192 u67 67) u72 72) u76 76) u100 100)⟩,⟨(R u57 Z1242 57),Z5758,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2294 u76 76) u100 100),Z6831,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3752⟩,⟨⟨(R Z515 u12 12),Z5233,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R (R Z5857 u114 114) u117 117),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R (R (R Z2715 u100 100) u114 114) u115 115),Z7012,(R (R (R Z2715 u100 100) u114 114) u115 115),(R (R (R Z2715 u100 100) u114 114) u115 115)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z5384 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1836 36),Z6152,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7480,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4789 u12 12) u76 76)⟩,⟨⟨(R Z1022 u92 92),(R (R Z5494 u114 114) u115 115),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R (R Z2082 u72 72) u100 100),Z6489,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z3412,(R Z7790 u95 95),Z3412,Z3412⟩,(R (R Z4887 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5084 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u28 Z1299 28),(R Z5777 u114 114),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u63 Z2404 63),Z6858,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3789⟩,⟨⟨Z625,(R Z5277 u109 109),Z625,Z625⟩,⟨(R u63 Z1569 63),Z5942,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2830 63),Z7151,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R (R Z4635 u109 109) u117 117)⟩,⟨⟨Z891,(R (R Z5404 u114 114) u117 117),Z891,Z891⟩,⟨Z1925,Z6248,Z1925,Z1925⟩,⟨(R u121 Z3048 121),Z7545,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R (R Z4808 u12 12) u76 76) u115 115)⟩,⟨⟨Z1077,(R Z5546 u115 115),Z1077,Z1077⟩,⟨(R Z2162 u46 46),(R Z6588 u95 95),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3498,(R Z7815 u52 52),Z3498,Z3498⟩,Z4922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4935,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1084,Z5557,Z1084,Z1084⟩,⟨Z2180,Z6628,Z2180,Z2180⟩,⟨Z3521,(R Z7828 u52 52),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z335 7),(R Z5107 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1322,(R Z5784 u117 117),Z1322,Z1322⟩,⟨(R u63 Z2420 63),Z6865,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3808⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u109 109),(R (R Z5286 u109 109) u114 114),(R (R (R Z651 u69 69) u79 79) u109 109),(R (R (R Z651 u69 69) u79 79) u109 109)⟩,⟨(R u32 Z1614 32),Z5968,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R (R Z2873 u87 87) u115 115) u117 117) u127 127),(R Z7179 u95 95),(R (R (R (R Z2873 u87 87) u115 115) u117 117) u127 127),(R (R (R (R Z2873 u87 87) u115 115) u117 117) u127 127)⟩,(R (R Z4733 u12 12) u76 76)⟩,⟨⟨Z904,(R Z5410 u115 115),Z904,Z904⟩,⟨(R (R Z1948 u46 46) u54 54),Z6272,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3105,Z7581,Z3105,Z3105⟩,(R (R Z4816 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4970,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1123 u94 94),(R Z5581 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2223,Z6706,Z2223,Z2223⟩,Z3596⟩,⟨⟨(R u65 Z418 65),(R Z5188 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5809 u115 115),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2489,Z6893,Z2489,Z2489⟩,Z3860⟩,⟨⟨Z691,Z5310,Z691,Z691⟩,⟨(R u65 Z1703 65),Z6032,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2929 u128 128),(R Z7264 u95 95),(R Z2929 u128 128),(R Z2929 u128 128)⟩,(R (R Z4754 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u67 67) u115 115),(R Z5458 u114 114),(R (R Z967 u67 67) u115 115),(R (R Z967 u67 67) u115 115)⟩,⟨Z1975,Z6356,Z1975,Z1975⟩,⟨(R u63 Z3231 63),(R Z7659 u95 95),(R u63 Z3231 63),(R u63 Z3231 63)⟩,(R (R Z4856 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,Z5027,Z87,Z87⟩,⟨(R u32 Z1197 32),Z5736,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2254,(R Z6791 u52 52),Z2254,Z2254⟩,Z3713⟩,⟨⟨Z484,(R Z5216 u114 114),Z484,Z484⟩,⟨Z1461,(R Z5835 u109 109),Z1461,Z1461⟩,⟨(R Z2585 u54 54),Z6942,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3883⟩,⟨⟨(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),Z5371,(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96),(R (R (R (R Z805 u72 72) u76 76) u79 79) u96 96)⟩,⟨(R u103 Z1802 103),Z6092,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u121 Z2956 121),(R Z7456 u95 95),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4775 u12 12) u76 76)⟩,⟨⟨Z1002,(R Z5477 u117 117),Z1002,Z1002⟩,⟨(R u36 Z2043 36),(R Z6444 u52 52),(R u36 Z2043 36),(R u36 Z2043 36)⟩,⟨Z3357,(R (R Z7774 u52 52) u95 95),Z3357,Z3357⟩,(R (R Z4874 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5052 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1270 121),(R (R Z5764 u109 109) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6837 u52 52),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3762⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R Z5263 u115 115),(R (R (R Z541 u67 67) u76 76) u79 79),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R Z5866 u115 115),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7073 u95 95),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4307⟩,⟨⟨(R u65 Z854 65),(R Z5390 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,Z6188,Z1871,Z1871⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7504,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R (R Z4794 u12 12) u76 76) u115 115)⟩,⟨⟨Z1044,(R Z5500 u115 115),Z1044,Z1044⟩,⟨(R u121 Z2112 121),Z6512,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3427,Z7798,Z3427,Z3427⟩,(R (R (R (R Z4894 u12 12) u76 76) u115 115) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4942,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1098 u54 54),(R Z5563 u109 109),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2187,(R Z6648 u52 52),Z2187,Z2187⟩,⟨Z3531,(R Z7835 u52 52),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z339 7),(R Z5149 u109 109),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5792 u109 109) u117 117),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2454,Z6874,Z2454,Z2454⟩,Z3827⟩,⟨⟨Z657,(R Z5290 u109 109),Z657,Z657⟩,⟨(R (R u32 Z1630 32) u64 64),Z5984,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7221,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨(R Z914 u114 114),Z5421,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1954,Z6292,Z1954,Z1954⟩,⟨(R (R Z3123 u92 92) u128 128),(R Z7597 u95 95),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,(R (R (R Z4820 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4975 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1128 u94 94),(R Z5713 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2238,Z6713,Z2238,Z2238⟩,Z3653⟩,⟨⟨(R u65 Z427 65),Z5198,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 (R u28 Z1401 28) 32),(R (R Z5817 u109 109) u114 114),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R Z2501 u128 128),Z6898,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3866⟩,⟨⟨(R Z702 u94 94),(R Z5323 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u36 Z1723 36),Z6044,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u57 Z2939 57),(R Z7298 u95 95),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R (R Z4760 u12 12) u76 76) u109 109)⟩,⟨⟨(R u28 Z972 28),Z5464,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z6384,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7701 u95 95),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,(R (R Z4861 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5033 u109 109),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),(R Z5745 u115 115),(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨Z2271,(R Z6804 u52 52),Z2271,Z2271⟩,Z3719⟩,⟨⟨(R Z488 u76 76),Z5224,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1471 u61 61),(R Z5841 u114 114),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2632,(R Z6969 u52 52),Z2632,Z2632⟩,(R (R (R Z4031 u12 12) u76 76) u115 115)⟩,⟨⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R Z5376 u114 114),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨(R u36 Z1822 36),Z6108,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u121 Z2962 121),Z7463,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R (R Z4779 u12 12) u76 76) u115 115)⟩,⟨⟨Z1009,(R (R Z5483 u109 109) u115 115),Z1009,Z1009⟩,⟨(R u36 Z2049 36),(R Z6460 u95 95),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z3378,(R Z7779 u95 95),Z3378,Z3378⟩,(R (R (R (R Z4879 u12 12) u76 76) u109 109) u117 117)⟩⟩,⟨⟨⟨Z269,Z5066,Z269,Z269⟩,⟨(R u121 Z1277 121),(R Z5769 u115 115),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),(R Z6850 u95 95),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3778⟩,⟨⟨Z599,(R Z5269 u109 109),Z599,Z599⟩,⟨(R u62 Z1520 62),Z5890,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2812 126),Z7087,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4531 u114 114)⟩,⟨⟨Z875,(R Z5394 u109 109),Z875,Z875⟩,⟨(R Z1893 u39 39),Z6212,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7531 u95 95),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4799 u12 12) u76 76)⟩,⟨⟨Z1054,Z5506,Z1054,Z1054⟩,⟨(R u121 Z2125 121),Z6532,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3451,(R Z7806 u52 52),Z3451,Z3451⟩,(R (R (R Z4899 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4947 u115 115),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1105,Z5570,Z1105,Z1105⟩,⟨Z2196,Z6664,Z2196,Z2196⟩,⟨Z3546,Z7847,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z344 7),(R Z5161 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1349 28),(R Z5797 u115 115),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2472,(R Z6881 u52 52),Z2472,Z2472⟩,Z3831⟩,⟨⟨(R Z675 u46 46),Z5296,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u1 Z1678 1),Z6004,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2910,(R Z7229 u95 95),Z2910,Z2910⟩,(R (R (R Z4745 u12 12) u76 76) u114 114)⟩,⟨⟨Z926,(R Z5426 u115 115),Z926,Z926⟩,⟨Z1962,(R Z6316 u95 95),Z1962,Z1962⟩,⟨(R u126 Z3197 126),(R Z7602 u95 95),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4824 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5013 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),Z5723,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2242,Z6732,Z2242,Z2242⟩,Z3668⟩,⟨⟨Z440,(R Z5202 u114 114),Z440,Z440⟩,⟨(R u28 Z1409 28),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2506 u128 128),Z6924,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3875⟩,⟨⟨(R u7 Z713 7),(R Z5334 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1743,Z6060,Z1743,Z1743⟩,⟨(R u57 Z2947 57),(R Z7375 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4764 u12 12) u76 76) u117 117)⟩,⟨⟨(R u28 Z978 28),(R Z5468 u115 115),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z6408,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨Z3328,Z7708,Z3328,Z3328⟩,(R (R Z4865 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u72 72) u76 76),Z5039,(R (R (R Z188 u67 67) u72 72) u76 76),(R (R (R Z188 u67 67) u72 72) u76 76)⟩,⟨(R (R Z1234 u72 72) u96 96),Z5754,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨(R Z2291 u76 76),(R Z6816 u52 52),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3737⟩,⟨⟨(R Z492 u76 76),(R Z5230 u115 115),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R (R Z5853 u114 114) u115 115) u117 117),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R Z2638 u52 52),(R Z7006 u95 95),(R Z2638 u52 52),(R Z2638 u52 52)⟩,(R Z4107 u117 117)⟩,⟨⟨(R u1 Z823 1),Z5380,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1829 36),(R Z6136 u95 95),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7470,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4784 u12 12) u76 76)⟩,⟨⟨(R Z1018 u92 92),(R Z5488 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨(R u103 Z2059 103),Z6476,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z3386,(R Z7787 u95 95),Z3386,Z3386⟩,(R (R (R Z4884 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨Z293,Z5079,Z293,Z293⟩,⟨Z1288,(R (R Z5774 u114 114) u115 115),Z1288,Z1288⟩,⟨(R u126 Z2394 126),(R (R Z6854 u52 52) u95 95),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3784⟩,⟨⟨Z620,(R Z5273 u117 117),Z620,Z620⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5926,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨Z2825,Z7145,Z2825,Z2825⟩,(R Z4575 u117 117)⟩,⟨⟨Z884,(R Z5399 u117 117),Z884,Z884⟩,⟨(R u103 Z1898 103),Z6236,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R u57 Z3033 57),Z7539,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R (R Z4805 u12 12) u76 76) u109 109)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z5538 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2159 u46 46),(R Z6581 u95 95),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3488,Z7811,Z3488,Z3488⟩,Z4906⟩⟩⟩,⟨⟨⟨⟨Z35,Z4952,Z35,Z35⟩,⟨Z1114,(R Z5575 u114 114),Z1114,Z1114⟩,⟨Z2212,Z6688,Z2212,Z2212⟩,Z3591⟩,⟨⟨(R u1 Z398 1),Z5176,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1389 u92 92) u95 95),(R (R Z5802 u114 114) u115 115),(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6888,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3840⟩,⟨⟨Z679,(R Z5301 u114 114),Z679,Z679⟩,⟨(R u65 Z1695 65),Z6020,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2920,(R Z7258 u95 95),Z2920,Z2920⟩,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z943,Z5454,Z943,Z943⟩,⟨Z1971,Z6340,Z1971,Z1971⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7654 u95 95),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5018,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1148 7),(R Z5730 u109 109),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u36 Z2247 36),(R Z6755 u95 95),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3707⟩,⟨⟨Z472,Z5208,Z472,Z472⟩,⟨Z1450,(R (R Z5829 u109 109) u115 115),Z1450,Z1450⟩,⟨(R u57 Z2518 57),Z6929,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3879⟩,⟨⟨(R u7 Z723 7),Z5366,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z6076,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u121 Z2952 121),Z7437,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R u28 Z987 28),(R Z5473 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u103 Z2024 103),Z6428,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z3341,(R Z7770 u95 95),Z3341,Z3341⟩,(R (R (R Z4870 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),(R Z5044 u114 114),(R (R (R Z193 u72 72) u76 76) u100 100),(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨(R u57 Z1248 57),Z5759,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2306,Z6832,Z2306,Z2306⟩,Z3754⟩,⟨⟨(R Z517 u12 12),Z5258,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u62 Z1507 62),(R (R Z5858 u114 114) u117 117),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R (R Z2716 u100 100) u114 114) u115 115),Z7045,(R (R (R Z2716 u100 100) u114 114) u115 115),(R (R (R Z2716 u100 100) u114 114) u115 115)⟩,Z4271⟩,⟨⟨(R u65 Z843 65),(R Z5385 u115 115),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u36 Z1839 36) u52 52),Z6168,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7483,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4790 u12 12) u76 76)⟩,⟨⟨Z1023,(R (R Z5495 u114 114) u117 117),Z1023,Z1023⟩,⟨Z2083,Z6492,Z2083,Z2083⟩,⟨Z3413,(R Z7791 u95 95),Z3413,Z3413⟩,(R (R (R (R Z4889 u12 12) u76 76) u114 114) u115 115)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5086,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u28 Z1300 28),(R (R Z5779 u115 115) u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u63 Z2407 63),Z6859,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3801⟩,⟨⟨Z631,Z5278,Z631,Z631⟩,⟨(R u32 (R u28 Z1607 28) 32),Z5950,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R u63 Z2834 63),Z7163,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z4667⟩,⟨⟨Z892,(R Z5405 u114 114),Z892,Z892⟩,⟨Z1928,Z6252,Z1928,Z1928⟩,⟨(R u121 Z3060 121),Z7549,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R (R Z4809 u12 12) u76 76) u117 117)⟩,⟨⟨Z1078,(R Z5547 u117 117),Z1078,Z1078⟩,⟨Z2166,(R Z6592 u95 95),Z2166,Z2166⟩,⟨Z3501,Z7823,Z3501,Z3501⟩,Z4923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4937,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1087,(R Z5559 u109 109),Z1087,Z1087⟩,⟨Z2183,Z6632,Z2183,Z2183⟩,⟨Z3524,Z7829,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z336 7),(R Z5111 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5786,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R Z2423 u39 39),Z6866,(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3809⟩,⟨⟨Z652,(R (R Z5287 u109 109) u115 115),Z652,Z652⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5972,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2878,Z7207,Z2878,Z2878⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z907,(R Z5413 u117 117),Z907,Z907⟩,⟨(R (R Z1949 u46 46) u54 54),Z6276,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7583,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R (R Z4817 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4971 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1124 u94 94),(R Z5582 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2224,Z6708,Z2224,Z2224⟩,Z3617⟩,⟨⟨(R u65 Z421 65),Z5193,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 Z1396 28),(R Z5811 u117 117),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2491,Z6894,Z2491,Z2491⟩,Z3861⟩,⟨⟨Z693,Z5317,Z693,Z693⟩,⟨(R u65 Z1704 65),Z6036,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2930 u128 128),Z7265,(R Z2930 u128 128),(R Z2930 u128 128)⟩,(R (R Z4757 u12 12) u76 76)⟩,⟨⟨(R (R (R Z968 u67 67) u87 87) u115 115),(R Z5459 u115 115),(R (R (R Z968 u67 67) u87 87) u115 115),(R (R (R Z968 u67 67) u87 87) u115 115)⟩,⟨Z1976,(R Z6368 u95 95),Z1976,Z1976⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7687 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R (R Z4857 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5029 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u32 Z1200 32),(R (R Z5738 u114 114) u115 115),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u36 Z2256 36),Z6793,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3715⟩,⟨⟨Z485,(R Z5217 u115 115),Z485,Z485⟩,⟨Z1464,(R (R Z5838 u114 114) u115 115),Z1464,Z1464⟩,⟨(R (R Z2586 u52 52) u54 54),Z6943,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3884⟩,⟨⟨(R (R (R Z806 u72 72) u76 76) u79 79),Z5373,(R (R (R Z806 u72 72) u76 76) u79 79),(R (R (R Z806 u72 72) u76 76) u79 79)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),(R Z6093 u52 52),(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨(R u121 Z2957 121),(R Z7457 u95 95),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4776 u12 12) u76 76) u109 109)⟩,⟨⟨Z1003,Z5478,Z1003,Z1003⟩,⟨Z2044,Z6448,Z2044,Z2044⟩,⟨Z3372,(R Z7775 u95 95),Z3372,Z3372⟩,(R (R (R Z4876 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨Z247,Z5054,Z247,Z247⟩,⟨(R u121 Z1271 121),(R Z5765 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6838,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3763⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z5264 u117 117),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R Z5869 u117 117),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7077,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4393⟩,⟨⟨(R u65 Z856 65),(R (R Z5391 u109 109) u114 114),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1876,Z6192,Z1876,Z1876⟩,⟨(R u57 Z3020 57),Z7514,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4795 u12 12) u76 76) u117 117)⟩,⟨⟨Z1046,(R Z5501 u115 115),Z1046,Z1046⟩,⟨(R u121 Z2117 121),Z6516,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3428,Z7799,Z3428,Z3428⟩,(R (R (R Z4895 u12 12) u76 76) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4944 u109 109),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1101 u54 54),(R Z5564 u109 109),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2188,Z6652,Z2188,Z2188⟩,⟨Z3533,Z7843,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z340 7),(R Z5153 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1341,(R Z5793 u109 109),Z1341,Z1341⟩,⟨Z2459,Z6875,Z2459,Z2459⟩,Z3828⟩,⟨⟨Z658,(R Z5292 u114 114),Z658,Z658⟩,⟨Z1659,Z5988,Z1659,Z1659⟩,⟨(R (R Z2902 u54 54) u64 64),Z7223,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R Z915 u114 114),Z5422,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1955,Z6300,Z1955,Z1955⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7598 u95 95),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R (R Z4821 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4977,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1132 7),Z5715,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2239,Z6715,Z2239,Z2239⟩,Z3656⟩,⟨⟨(R u65 Z428 65),Z5199,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1403 28),(R (R Z5818 u109 109) u115 115),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2503 u128 128),(R Z6899 u52 52),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3868⟩,⟨⟨(R Z703 u94 94),Z5324,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1724 36),Z6048,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u57 Z2940 57),Z7302,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4761 u12 12) u76 76)⟩,⟨⟨Z973,(R Z5465 u109 109),Z973,Z973⟩,⟨(R u103 (R u71 Z2013 71) 103),Z6392,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨Z3319,(R Z7702 u95 95),Z3319,Z3319⟩,(R (R (R Z4862 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨Z141,(R Z5034 u109 109),Z141,Z141⟩,⟨(R (R Z1231 u72 72) u87 87),(R Z5747 u117 117),(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨Z2274,Z6807,Z2274,Z2274⟩,Z3722⟩,⟨⟨(R Z489 u76 76),Z5225,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1472 u61 61),(R (R Z5843 u115 115) u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R Z2634 u52 52),Z6988,(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩,⟨⟨Z811,(R Z5377 u115 115),Z811,Z811⟩,⟨(R u36 Z1823 36),Z6112,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u121 Z2963 121),Z7464,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4780 u12 12) u76 76) u117 117)⟩,⟨⟨Z1012,(R (R Z5484 u109 109) u117 117),Z1012,Z1012⟩,⟨Z2050,Z6464,Z2050,Z2050⟩,⟨Z3382,(R (R Z7780 u52 52) u95 95),Z3382,Z3382⟩,(R (R (R Z4880 u12 12) u76 76) u109 109)⟩⟩,⟨⟨⟨Z270,(R Z5069 u117 117),Z270,Z270⟩,⟨(R u121 Z1279 121),(R Z5770 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2390 126),(R Z6851 u95 95),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3780⟩,⟨⟨Z606,Z5270,Z606,Z606⟩,⟨(R u32 Z1554 32),Z5898,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u126 Z2813 126),Z7088,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4539 u117 117)⟩,⟨⟨Z877,(R Z5395 u109 109),Z877,Z877⟩,⟨(R Z1894 u39 39),Z6216,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7532 u95 95),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R (R Z4802 u12 12) u76 76)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5532,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2145,(R Z6572 u95 95),Z2145,Z2145⟩,⟨Z3454,Z7808,Z3454,Z3454⟩,(R (R Z4901 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4948 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1106,(R (R Z5572 u114 114) u115 115),Z1106,Z1106⟩,⟨Z2198,Z6672,Z2198,Z2198⟩,⟨Z3566,Z7850,Z3566,Z3566⟩⟩,⟨⟨Z387,(R (R Z5168 u109 109) u117 117),Z387,Z387⟩,⟨Z1352,(R Z5798 u117 117),Z1352,Z1352⟩,⟨(R (R Z2475 u46 46) u64 64),Z6884,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3833⟩,⟨⟨(R Z676 u46 46),(R (R Z5298 u114 114) u115 115),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1689 65),Z6008,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2911,Z7232,Z2911,Z2911⟩,(R (R (R Z4746 u12 12) u76 76) u115 115)⟩,⟨⟨Z938,(R Z5427 u117 117),Z938,Z938⟩,⟨Z1965,Z6324,Z1965,Z1965⟩,⟨(R u126 Z3198 126),(R Z7604 u95 95),(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4849 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5014,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1143 7),(R (R Z5726 u109 109) u114 114),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2243,Z6733,Z2243,Z2243⟩,Z3675⟩,⟨⟨Z450,(R Z5203 u115 115),Z450,Z450⟩,⟨(R u32 (R u28 Z1412 28) 32),(R (R Z5825 u109 109) u114 114),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2507,Z6925,Z2507,Z2507⟩,Z3876⟩,⟨⟨(R u7 Z719 7),(R Z5336 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R Z6065 u95 95),Z1756,Z1756⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7390 u52 52),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R Z4765 u12 12) u76 76)⟩,⟨⟨(R u28 Z981 28),(R Z5469 u117 117),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u103 (R u71 Z2021 71) 103),(R Z6416 u95 95),(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨Z3331,Z7714,Z3331,Z3331⟩,(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),Z5040,(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100),(R (R (R (R Z189 u67 67) u72 72) u76 76) u100 100)⟩,⟨Z1235,(R Z5755 u114 114),Z1235,Z1235⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6820 u95 95),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,Z3738⟩,⟨⟨Z493,(R Z5231 u117 117),Z493,Z493⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5854 u114 114) u115 115),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2710,(R (R Z7007 u52 52) u95 95),Z2710,Z2710⟩,Z4191⟩,⟨⟨(R u1 Z828 1),(R Z5382 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1831 36),Z6144,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7471,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4785 u12 12) u76 76)⟩,⟨⟨(R Z1020 u92 92),(R Z5489 u115 115),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u103 Z2064 103),Z6484,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z3388,(R Z7788 u95 95),Z3388,Z3388⟩,(R (R (R Z4885 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5080 u109 109),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u28 Z1289 28),(R (R Z5775 u114 114) u117 117),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2401,(R Z6855 u95 95),Z2401,Z2401⟩,Z3786⟩,⟨⟨Z621,Z5274,Z621,Z621⟩,⟨(R u63 Z1566 63),Z5930,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2826,Z7148,Z2826,Z2826⟩,Z4595⟩,⟨⟨Z885,Z5401,Z885,Z885⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6240,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z3034 57),Z7541,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5544,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2160,(R Z6584 u95 95),Z2160,Z2160⟩,⟨Z3491,Z7812,Z3491,Z3491⟩,(R Z4917 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4963,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1115,(R (R Z5577 u115 115) u117 117),Z1115,Z1115⟩,⟨Z2213,Z6692,Z2213,Z2213⟩,Z3593⟩,⟨⟨(R u1 Z404 1),(R (R Z5179 u114 114) u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1390 u92 92) u95 95),(R (R Z5803 u114 114) u117 117),(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨Z2481,Z6889,Z2481,Z2481⟩,Z3854⟩,⟨⟨Z680,(R (R Z5303 u115 115) u117 117),Z680,Z680⟩,⟨(R u65 Z1698 65),(R Z6024 u52 52),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2923,(R Z7259 u95 95),Z2923,Z2923⟩,(R (R Z4751 u12 12) u76 76)⟩,⟨⟨Z945,Z5455,Z945,Z945⟩,⟨Z1972,(R Z6344 u52 52),Z1972,Z1972⟩,⟨(R u63 Z3228 63),(R Z7655 u95 95),(R u63 Z3228 63),(R u63 Z3228 63)⟩,(R (R (R Z4853 u12 12) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5019,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1149 7),(R Z5732 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2248,Z6757,Z2248,Z2248⟩,Z3708⟩,⟨⟨Z473,Z5212,Z473,Z473⟩,⟨Z1455,(R (R Z5830 u109 109) u115 115),Z1455,Z1455⟩,⟨(R (R (R Z2556 u114 114) u115 115) u117 117),Z6931,(R (R (R Z2556 u114 114) u115 115) u117 117),(R (R (R Z2556 u114 114) u115 115) u117 117)⟩,Z3880⟩,⟨⟨(R u7 Z725 7),(R Z5367 u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1764 u100 100) u114 114),Z6080,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u121 Z2953 121),Z7440,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4770 u12 12) u76 76)⟩,⟨⟨Z997,Z5474,Z997,Z997⟩,⟨Z2030,Z6432,Z2030,Z2030⟩,⟨Z3351,(R Z7771 u95 95),Z3351,Z3351⟩,(R (R (R Z4871 u12 12) u76 76) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5045 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1254 57),(R Z5761 u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2310,Z6834,Z2310,Z2310⟩,Z3756⟩,⟨⟨Z519,Z5259,Z519,Z519⟩,⟨(R u62 Z1509 62),(R Z5860 u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2731,(R Z7059 u95 95),Z2731,Z2731⟩,(R Z4291 u114 114)⟩,⟨⟨(R u65 Z849 65),(R Z5386 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u36 Z1842 36) u52 52),Z6172,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7484 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4791 u12 12) u76 76) u109 109)⟩,⟨⟨Z1025,(R Z5496 u114 114),Z1025,Z1025⟩,⟨(R u57 Z2086 57),(R Z6500 u95 95),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3415,(R Z7793 u95 95),Z3415,Z3415⟩,(R (R (R (R Z4890 u12 12) u76 76) u114 114) u117 117)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5088,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z1302 28),(R Z5780 u115 115),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u63 Z2413 63),Z6860,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3803⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z5281 u117 117),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R u32 Z1608 32),Z5956,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R u63 Z2836 63),Z7164,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R (R Z4679 u114 114) u117 117)⟩,⟨⟨Z895,(R Z5406 u114 114),Z895,Z895⟩,⟨Z1931,(R Z6260 u95 95),Z1931,Z1931⟩,⟨(R (R Z3069 u115 115) u127 127),(R Z7569 u95 95),(R (R Z3069 u115 115) u127 127),(R (R Z3069 u115 115) u127 127)⟩,(R (R Z4810 u12 12) u76 76)⟩,⟨⟨Z1079,Z5548,Z1079,Z1079⟩,⟨Z2167,(R (R Z6596 u52 52) u95 95),Z2167,Z2167⟩,⟨Z3503,Z7824,Z3503,Z3503⟩,(R Z4931 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26876 ok26876)
