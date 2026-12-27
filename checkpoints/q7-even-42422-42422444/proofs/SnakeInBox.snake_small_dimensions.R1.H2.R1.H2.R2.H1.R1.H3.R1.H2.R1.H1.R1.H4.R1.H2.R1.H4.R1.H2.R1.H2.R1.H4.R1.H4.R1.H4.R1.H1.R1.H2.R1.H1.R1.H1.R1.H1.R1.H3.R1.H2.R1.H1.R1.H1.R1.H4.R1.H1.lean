import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s36231 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391869) (lf 7969876230037792391194) (lf 90117)) (node (lf 6644097059) (lf 8855392010868080934952) (lf 6644097059) (lf 6644097059)) (node (lf 1477229061658411016) (lf 9150548943038434689100) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 9224444023324234301610) (lf 1130507971483648042) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1155211) (lf 1116992772475125814) (lf 7674755355251759988778) (lf 1155211)) (node (lf 8633859947400709554314) (lf 9150593961442522431532) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972619) (lf 128657893703776) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 134705745363024) (lf 2040053) (lf 2040053))) (node (node (lf 1812111379) (lf 7084306414808068325404) (lf 1812111379) (lf 1812111379)) (node (lf 4228309031) (lf 9150666023434607001652) (lf 4228309031) (lf 4228309031)) (node (lf 122610110881991) (lf 1130496974353940492) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227925) (lf 7453367386077380771848) (lf 3227925) (lf 3227925))) (node (node (lf 18143888236557) (lf 9150593952646429409308) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015575691422) (lf 1080976068271767610) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610245099727) (lf 1130511268944838682) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424585) (lf 7453178241490100633620) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1597573) (lf 92368036905000) (lf 8191210140623480274976) (lf 1597573)) (node (lf 55528894275589) (lf 1116985074618499112) (lf 55528894275589) (lf 55528894275589)) (node (lf 129206509461699) (lf 8265105231896812109908) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090831) (lf 1130511271360757822) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7526974222789667537028) (lf 981890281211904064) (lf 8191327250706466537534) (lf 7526974222789667537028)) (node (lf 1433647) (lf 819754094939258932) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 134701181263908) (lf 132506252353743) (lf 132506252353743)) (node (lf 1121531563521933528) (lf 630578716099051528) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 99516339626131) (lf 9150359765465805717532) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362526773) (lf 8043645207327418089526) (lf 4362526773) (lf 4362526773)) (node (lf 8120901719) (lf 1130534357749841932) (lf 8120901719) (lf 8120901719)) (node (lf 3211553) (lf 1044953869933281288) (lf 3211553) (lf 3211553))) (node (node (lf 720662262378037388) (lf 9150359772062875484200) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 5033730115) (lf 1117015860944044090) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179297) (lf 1130512368859136032) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244369) (lf 1044949472692011028) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630585349) (lf 11274616843) (lf 891817184522125350) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 819749694074175532) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 114912724082829) (lf 9150666041026793046100) (lf 114912724082829) (lf 114912724082829)) (node (lf 132506990739664) (lf 936856482887630916) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1302673) (lf 1117009265149542484) (lf 1044957172628963398) (lf 1302673)) (node (lf 4362444841) (lf 7896071253637961613364) (lf 4362444841) (lf 4362444841)) (node (lf 14698586323) (lf 137997836402696) (lf 14698586323) (lf 14698586323)) (node (lf 1941725) (lf 909801896485765128) (lf 1941725) (lf 1941725))) (node (node (lf 10256777031044682629126) (lf 7896026204447548293148) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 33539064422427) (lf 963870382527004726) (lf 33539064422427) (lf 33539064422427)) (node (lf 52232909905947) (lf 138004279754772) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260715) (lf 1044916486805815308) (lf 3260715) (lf 3260715))) (node (node (lf 86441664369572614550798358) (lf 7896026211044618059816) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 6778626117) (lf 7896161332227578953792) (lf 6778626117) (lf 6778626117)) (node (lf 15772442819) (lf 1103492970386636836) (lf 15772442819) (lf 15772442819)) (node (lf 3473761) (lf 891817184522125334) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7231862348606289805445) (lf 1080962875676033076) (lf 999910174259494950) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 7527136367765052981292) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 131955757547606) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 1103503967784779846) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 136347495727111) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 116560312827956) (lf 12148170899) (lf 12148170899)) (node (lf 121510599237781) (lf 1130525561388253192) (lf 121510599237781) (lf 121510599237781)) (node (lf 3227913) (lf 909801896485896200) (lf 3227913) (lf 3227913))) (node (node (lf 32437539397651) (lf 8043645193033766928412) (lf 32437539397651) (lf 32437539397651)) (node (lf 1564735) (lf 131953610063926) (lf 1564735) (lf 1564735)) (node (lf 14832853149) (lf 134703730999318) (lf 14832853149) (lf 14832853149)) (node (lf 3277113) (lf 936825693676027916) (lf 3277113) (lf 3277113))) (node (node (lf 12953329823) (lf 7896071247040891846696) (lf 12953329823) (lf 12953329823)) (node (lf 118211393151171) (lf 9150566950839874437184) (lf 118211393151171) (lf 118211393151171)) (node (lf 16712081641) (lf 134703462531110) (lf 16712081641) (lf 16712081641)) (node (lf 3408241) (lf 972891874627551254) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 286727) (lf 3506557) (lf 7969903251635556663322) (lf 286727)) (node (lf 15235063971) (lf 8855401018067335692328) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 1008918473428697164) (lf 58829979607107) (lf 58829979607107)) (node (lf 15906726093) (lf 1130514568553513002) (lf 15906726093) (lf 15906726093))) (node (node (lf 1155085) (lf 105557411708935) (lf 8191291210914331230250) (lf 1155085)) (node (lf 1417261) (lf 9150638997438796218412) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 1117021358502264932) (lf 16040845519) (lf 16040845519)) (node (lf 8121147447) (lf 1130525566756962392) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013756563) (lf 756690506016423964) (lf 12013756563) (lf 12013756563)) (node (lf 7986405399) (lf 918834384642457654) (lf 7986405399) (lf 7986405399)) (node (lf 9076798002144061571270) (lf 1103490769752735756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3277079) (lf 1044942874816839688) (lf 3277079) (lf 3277079))) (node (node (lf 33537051025421) (lf 10469802012) (lf 33537051025421) (lf 33537051025421)) (node (lf 4362592289) (lf 1117009263874179130) (lf 4362592289) (lf 4362592289)) (node (lf 1008928926708908190) (lf 1130517866014703642) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195211) (lf 855765297221910548) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597575) (lf 963862688562855976) (lf 999889283538272292) (lf 1597575)) (node (lf 99517145063587) (lf 128654135607336) (lf 99517145063587) (lf 99517145063587)) (node (lf 8634058124478226456714) (lf 117661971955796) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943823) (lf 1103496270666399806) (lf 16040943823) (lf 16040943823))) (node (node (lf 139271) (lf 1116998269764829248) (lf 7969885260326791331908) (lf 139271)) (node (lf 909359) (lf 864790088797077556) (lf 909359) (lf 909359)) (node (lf 132506252353681) (lf 1103458883646619656) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056315) (lf 7453115184498247565320) (lf 2056315) (lf 2056315))) (node (node (lf 14295474325) (lf 7527082315773431414812) (lf 14295474325) (lf 14295474325)) (node (lf 8120705079) (lf 9150449851752004452406) (lf 8120705079) (lf 8120705079)) (node (lf 8120967257) (lf 1130491477332590612) (lf 8120967257) (lf 8120967257)) (node (lf 3195173) (lf 5682263784414951669772) (lf 3195173) (lf 3195173))) (node (node (lf 990879889489035404) (lf 7527082322370501181480) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161584323) (lf 819258) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976714764496) (lf 1103500666699710496) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473749) (lf 855771894291628054) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630683653) (lf 94567328596012) (lf 127556100014118) (lf 4630683653)) (node (lf 10846928735012479320070) (lf 8633895976193365557292) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 130306155323589) (lf 8855419057754612645974) (lf 130306155323589) (lf 130306155323589)) (node (lf 974931) (lf 1103503967650562116) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 117656804687958) (lf 1044957173300052048) (lf 1433739)) (node (lf 11215908652483279650832) (lf 8633941016587685855284) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 14430134467) (lf 1130507969201946632) (lf 14430134467) (lf 14430134467)) (node (lf 3219847) (lf 693629111956094984) (lf 3219847) (lf 3219847))) (node (node (lf 10805747849) (lf 918820090991296540) (lf 10805747849) (lf 10805747849)) (node (lf 94905178124558541550665754) (lf 9150566945342316298294) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12765696389844703002650) (lf 137999446966294) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211569) (lf 6272586616372495335436) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 9150404808059149271080) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 8855392024062220468288) (lf 117111747289283) (lf 117111747289283)) (node (lf 13134604253569890156580) (lf 1103500666968145956) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3391845) (lf 127556100014102) (lf 3391845) (lf 3391845)))) (node (node (node (lf 581639) (lf 12080021511) (lf 999913472794427430) (lf 581639)) (node (lf 15570641032) (lf 8265006130714777223212) (lf 15570641032) (lf 15570641032)) (node (lf 7449747535) (lf 1117012562409193562) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 1103512763877933126) (lf 2056419) (lf 2056419))) (node (node (lf 270353) (lf 1106020) (lf 270353) (lf 270353)) (node (lf 1482805) (lf 9150548929844295155764) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 1130534357481406472) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195149) (lf 127552475938824) (lf 3195149) (lf 3195149))) (node (node (lf 85231410240267290920763402) (lf 9150449837458353291292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 963875879145439290) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832804045) (lf 134704670638102) (lf 14832804045) (lf 14832804045)) (node (lf 3211583) (lf 7969759128750899150860) (lf 3211583) (lf 3211583))) (node (node (lf 15100813469) (lf 9150449844055423057960) (lf 15100813469) (lf 15100813469)) (node (lf 963883583311200390) (lf 123158187999296) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355549880488) (lf 111058929401894) (lf 136355549880488) (lf 136355549880488)) (node (lf 3359091) (lf 7010483408616565243930) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 286739) (lf 864776894657298439) (lf 8191327230915257237530) (lf 286739)) (node (lf 1351717) (lf 8855419032465845207080) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 1117004865827799116) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906480301) (lf 1130522265135022122) (lf 15906480301) (lf 15906480301))) (node (node (lf 81000834017446539126980612) (lf 136348502523962) (lf 7969876249829001691198) (lf 81000834017446539126980612)) (node (lf 11068316684945203691532) (lf 136350985551916) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 62128917192783) (lf 16643981412) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712130743) (lf 1103512765085892696) (lf 16712130743) (lf 16712130743))) (node (node (lf 46731190509587) (lf 6715389547731715719196) (lf 46731190509587) (lf 46731190509587)) (node (lf 65425170161703) (lf 1008906378532044854) (lf 65425170161703) (lf 65425170161703)) (node (lf 1108007568621101254) (lf 1103496267310956556) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3195163) (lf 8191246156226359771144) (lf 3195163) (lf 3195163))) (node (node (lf 10478020865789331144716) (lf 131951865233436) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 532513) (lf 14362001466) (lf 532513) (lf 532513)) (node (lf 53332690018385) (lf 1130534358689366042) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375437) (lf 999880487445250068) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335443) (lf 92368305684520) (lf 7674701308757696561188) (lf 1335443)) (node (lf 99517145063557) (lf 7084360466799689891884) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535388921869) (lf 8634085149367948017748) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584211025) (lf 972881981371777086) (lf 7584211025) (lf 7584211025))) (node (node (lf 385035) (lf 12885426187) (lf 8191291225207982391364) (lf 385035)) (node (lf 4228243495) (lf 1008905279020417076) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609906966672) (lf 134699301388296) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2056427) (lf 7231790284410349322248) (lf 2056427) (lf 2056427))) (node (node (lf 99516339626117) (lf 8633886960198017777692) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120606761) (lf 112162400469046) (lf 8120606761) (lf 8120606761)) (node (lf 136904298930391) (lf 1103489670777962516) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211559) (lf 6272559594774731063308) (lf 3211559) (lf 3211559))) (node (node (lf 4228128799) (lf 810740298614734888) (lf 4228128799) (lf 4228128799)) (node (lf 15235342531) (lf 1117024657037197370) (lf 15235342531) (lf 15235342531)) (node (lf 1013430876934635680) (lf 1130534359092019232) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3359067) (lf 104457765699606) (lf 3359067) (lf 3359067)))) (node (node (node (lf 11074084997) (lf 11543830572) (lf 972885277557686310) (lf 11074084997)) (node (lf 22542605918217) (lf 918828887084318764) (lf 22542605918217) (lf 22542605918217)) (node (lf 121509793800333) (lf 9150593984532266614870) (lf 121509793800333) (lf 121509793800333)) (node (lf 811091) (lf 1103512763743715396) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 14362435670) (lf 1695879) (lf 1695879)) (node (lf 11216124835161132302352) (lf 7822338320538517733428) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 48933972369477) (lf 1130512367248523272) (lf 48933972369477) (lf 48933972369477)) (node (lf 3293443) (lf 7674539163777948139528) (lf 3293443) (lf 3293443))) (node (node (lf 10738630792) (lf 85768618328092) (lf 10738630792) (lf 10738630792)) (node (lf 4094124077) (lf 123157516910646) (lf 4094124077) (lf 4094124077)) (node (lf 9224371956933029675210) (lf 134701583253526) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3326257) (lf 6051252709085342334988) (lf 3326257) (lf 3326257))) (node (node (lf 1318945) (lf 981877083783774248) (lf 1318945) (lf 1318945)) (node (lf 112163408068740) (lf 963875880085143616) (lf 112163408068740) (lf 112163408068740)) (node (lf 16040927431) (lf 127554355683364) (lf 16040927431) (lf 16040927431)) (node (lf 3539301) (lf 972885277557686294) (lf 3539301) (lf 3539301)))) (node (node (node (lf 9740061023700435124228) (lf 100064618299446) (lf 7674701312056231444522) (lf 9740061023700435124228)) (node (lf 58827831877675) (lf 105564659515436) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 9150666044325327929434) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 1103500669518282826) (lf 1859763) (lf 1859763))) (node (node (lf 10805715085) (lf 1117024658043895920) (lf 10805715085) (lf 10805715085)) (node (lf 93091568025196665124454420) (lf 1008905279289163828) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 1130484879725854732) (lf 1761367) (lf 1761367)) (node (lf 3162383) (lf 7674611221371986198536) (lf 3162383) (lf 3162383))) (node (node (lf 120407194837147) (lf 7896161312436369653788) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732412989545260630046) (lf 1053947873035026490) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1826911) (lf 16846225430) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 7969876222341210996748) (lf 3350935) (lf 3350935))) (node (node (lf 15100813457) (lf 918826689671823400) (lf 15100813457) (lf 15100813457)) (node (lf 5973352519) (lf 9150639008433912496192) (lf 5973352519) (lf 5973352519)) (node (lf 13355992209000575549514) (lf 134704670638118) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 3408249) (lf 909811792090546202) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1106053) (lf 774711504212951080) (lf 7453250305681208459296) (lf 1106053)) (node (lf 55528357437477) (lf 8855446054063609479208) (lf 55528357437477) (lf 55528357437477)) (node (lf 120410282221763) (lf 9150666036628746534988) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129856929839) (lf 1103512761998884906) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112710479093893) (lf 1138746) (lf 1044946176975650878) (lf 112710479093893)) (node (lf 129753983303844) (lf 7822239241346715402292) (lf 129753983303844) (lf 129753983303844)) (node (lf 7584096337) (lf 134700107522068) (lf 7584096337) (lf 7584096337)) (node (lf 2039929) (lf 1103512765488545886) (lf 2039929) (lf 2039929))) (node (node (lf 10182981046450943836164) (lf 7822194192156302082076) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135252682399922) (lf 12214288438) (lf 135252682399922) (lf 135252682399922)) (node (lf 5973401685) (lf 1130522263121756172) (lf 5973401685) (lf 5973401685)) (node (lf 3490077) (lf 8191291192222633558024) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 7084324435803647606824) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953567392) (lf 1080983764853276730) (lf 12953567392) (lf 12953567392)) (node (lf 1585320401457315920) (lf 1130507970812559392) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490125) (lf 7674728321559367811092) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1089541) (lf 1116985075625295912) (lf 1044953871812329508) (lf 1089541)) (node (lf 774711505958748292) (lf 810742497637990444) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1495239061920104460) (lf 1117009263874310228) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 132507057856721) (lf 1130534361105285182) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 647215) (lf 1117004866834595916) (lf 8191291226307494019142) (lf 647215)) (node (lf 16040452267) (lf 1116991671687921716) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 1130491476527284232) (lf 5839167571) (lf 5839167571)) (node (lf 2056429) (lf 765686706262425608) (lf 2056429) (lf 2056429))) (node (node (lf 7822230220957683957892) (lf 819740897981153308) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1405189058732671016) (lf 954863183272247350) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 16711885013) (lf 1130517865612050452) (lf 16711885013) (lf 16711885013)) (node (lf 3326247) (lf 7453151215494289850380) (lf 3326247) (lf 3326247))) (node (node (lf 6375596059) (lf 819747495050919976) (lf 6375596059) (lf 6375596059)) (node (lf 1613893) (lf 7896125303430559924288) (lf 1613893) (lf 1613893)) (node (lf 6778806307) (lf 1130507971080994852) (lf 6778806307) (lf 6778806307)) (node (lf 3318163) (lf 118753161691158) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 864790088797028363) (lf 972886377069330470) (lf 13221601413)) (node (lf 335909) (lf 94564711350316) (lf 335909) (lf 335909)) (node (lf 8707800064226900869260) (lf 14362116182) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2056437) (lf 1103496271203270726) (lf 2056437) (lf 2056437))) (node (node (lf 7600842271574581133446) (lf 14630871130) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 7896161325630509187124) (lf 3959873587) (lf 3959873587)) (node (lf 12544308436063486623764) (lf 1130517864806744072) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3514795) (lf 765686706262556680) (lf 3514795) (lf 3514795))) (node (node (lf 14496825480) (lf 10469457948) (lf 14496825480) (lf 14496825480)) (node (lf 4362575901) (lf 8855491097756464660534) (lf 4362575901) (lf 4362575901)) (node (lf 9224371956382669815962) (lf 138001460477974) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522869) (lf 7969732107153134878732) (lf 3522869) (lf 3522869))) (node (node (lf 10625756950164884652048) (lf 1116985074618155048) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630279) (lf 117660629778496) (lf 1630279) (lf 1630279)) (node (lf 130857454813382) (lf 104461859536934) (lf 130857454813382) (lf 130857454813382)) (node (lf 3162479) (lf 999907975236206614) (lf 3162479) (lf 3162479)))) (node (node (node (lf 106507) (lf 981884783385329718) (lf 7674728333653995716650) (lf 106507)) (node (lf 90068884532267570048622602) (lf 9150539918246993887276) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14027448519) (lf 1080987063388242016) (lf 14027448519) (lf 14027448519)) (node (lf 991349) (lf 1130534361910591562) (lf 991349) (lf 991349))) (node (node (lf 14027071633) (lf 6346436651858344083484) (lf 14027071633) (lf 14027071633)) (node (lf 1098977826827436180) (lf 1080962874132430900) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232641372183) (lf 738667312957390860) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293455) (lf 7453340364479616499720) (lf 3293455) (lf 3293455))) (node (node (lf 981870491076804746) (lf 8265105201110486532124) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105565935550638) (lf 954875276826345530) (lf 105565935550638) (lf 105565935550638)) (node (lf 52232909938767) (lf 137999044362266) (lf 52232909938767) (lf 52232909938767)) (node (lf 3260743) (lf 855765297221779476) (lf 3260743) (lf 3260743))) (node (node (lf 2617548835) (lf 7896161319033439420456) (lf 2617548835) (lf 2617548835)) (node (lf 5436383241) (lf 136352327729216) (lf 5436383241) (lf 5436383241)) (node (lf 131407411765419) (lf 16443572262) (lf 131407411765419) (lf 131407411765419)) (node (lf 3506553) (lf 7969849208440028119066) (lf 3506553) (lf 3506553)))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 7453376403172240179226) (lf 155653)) (node (lf 6644129827) (lf 9150539916047970631720) (lf 6644129827) (lf 6644129827)) (node (lf 1663051) (lf 117661435084876) (lf 1663051) (lf 1663051)) (node (lf 9224435015574619766954) (lf 1130511270018580522) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 1269899) (lf 12214919222) (lf 8191264189316566958122) (lf 1269899)) (node (lf 1053937981860438154) (lf 123156845821996) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 16040714443) (lf 9150666047623862812768) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 1103512764549021776) (lf 2007253) (lf 2007253))) (node (node (lf 1812127763) (lf 7527028272577902870556) (lf 1812127763) (lf 1812127763)) (node (lf 4228309015) (lf 131953475846196) (lf 4228309015) (lf 4228309015)) (node (lf 135804250415303) (lf 855760903269236748) (lf 135804250415303) (lf 135804250415303)) (node (lf 3162391) (lf 7674728314962298044424) (lf 3162391) (lf 3162391))) (node (node (lf 33537319477275) (lf 123155772080156) (lf 33537319477275) (lf 33537319477275)) (node (lf 1581121) (lf 1117004865827602490) (lf 1581121) (lf 1581121)) (node (lf 1008928926708973774) (lf 1103490770692259866) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3457353) (lf 8191048004439824875540) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138823) (lf 918826692289069096) (lf 1044939577892519968) (lf 1138823)) (node (lf 88253503491431971867082756) (lf 11275108392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 129207314768067) (lf 963886875201421396) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192090799) (lf 1103490773108179006) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 7527046280383705464964) (lf 1008911878707740736) (lf 1044953873557159998) (lf 7527046280383705464964)) (node (lf 385067) (lf 8855256909476329340980) (lf 385067) (lf 385067)) (node (lf 132506252353741) (lf 16845283366) (lf 132506252353741) (lf 132506252353741)) (node (lf 136905708437736) (lf 630578717172793352) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 117110136283283) (lf 6715425576528734748700) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691421737) (lf 8265006136212335362102) (lf 3691421737) (lf 3691421737)) (node (lf 6510288981) (lf 134700106694676) (lf 6510288981) (lf 6510288981)) (node (lf 3244321) (lf 8781623031379431981064) (lf 3244321) (lf 3244321))) (node (node (lf 990879889489084564) (lf 94569274638376) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5033746499) (lf 15033172026) (lf 5033746499) (lf 5033746499)) (node (lf 123710025113761) (lf 1130514567882424352) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375445) (lf 1044953870738587668) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1409392645) (lf 11275427880) (lf 909831583300042790) (lf 1409392645)) (node (lf 10846892702916925472774) (lf 7084369473998944649260) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 112713566560397) (lf 131955623329876) (lf 112713566560397) (lf 112713566560397)) (node (lf 974965) (lf 1130517868833275972) (lf 974965) (lf 974965))) (node (node (lf 1433745) (lf 14228185172) (lf 1044949476315889738) (lf 1433745)) (node (lf 7583670313) (lf 8043645206227906461748) (lf 7583670313) (lf 7583670313)) (node (lf 14295916739) (lf 1103475376321282056) (lf 14295916739) (lf 14295916739)) (node (lf 137455329968348) (lf 936823494652641288) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10256777044238822162438) (lf 9150404801462079504412) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638576115739) (lf 9150548930943806783542) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 1103512760522489876) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309867) (lf 8781316788803793485836) (lf 3309867) (lf 3309867))) (node (node (lf 10805829787) (lf 8043600163634562908200) (lf 10805829787) (lf 10805829787)) (node (lf 6778691653) (lf 8265096213702441074752) (lf 6778691653) (lf 6778691653)) (node (lf 15772442787) (lf 1130514568150859812) (lf 15772442787) (lf 15772442787)) (node (lf 3490145) (lf 909831583300042774) (lf 3490145) (lf 3490145)))) (node (node (node (lf 73735) (lf 1116991672695062580) (lf 127556905418790) (lf 73735)) (node (lf 11342741640) (lf 7822284272944942678060) (lf 11342741640) (lf 11342741640)) (node (lf 5436465227) (lf 136353804124246) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 1130525565549002822) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 136348502524004) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 8265105214304626065460) (lf 12282388643) (lf 12282388643)) (node (lf 119311307415701) (lf 134705744773128) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 936823494652772360) (lf 3260681) (lf 3260681))) (node (node (lf 50031738724379) (lf 8265006121918684200988) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 136351656640566) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 138002265882646) (lf 15101305045) (lf 15101305045)) (node (lf 3309881) (lf 7231889365801174908940) (lf 3309881) (lf 3309881))) (node (node (lf 15100813471) (lf 8265006128515753967656) (lf 15100813471) (lf 15100813471)) (node (lf 13893165251) (lf 119859653066816) (lf 13893165251) (lf 13893165251)) (node (lf 16175145129) (lf 138001997414438) (lf 16175145129) (lf 16175145129)) (node (lf 3441009) (lf 999917870841004054) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 155659) (lf 3539325) (lf 8191264180520473935898) (lf 155659)) (node (lf 12013887651) (lf 9150548923247225389096) (lf 12013887651) (lf 12013887651)) (node (lf 99739700883462732043010058) (lf 9150593979034708475980) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726061) (lf 1103496269324222506) (lf 15906726061) (lf 15906726061))) (node (node (lf 42334217805837) (lf 112159246352442) (lf 1044953872214982698) (lf 42334217805837)) (node (lf 3020251173) (lf 128654404042796) (lf 3020251173) (lf 3020251173)) (node (lf 1712209) (lf 15704342628) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 134705745428568) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161240211) (lf 9150341751067296202780) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 954863182198292534) (lf 34638307680295) (lf 34638307680295)) (node (lf 999917878962176198) (lf 1130512367516958732) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3293463) (lf 8781532959386884407304) (lf 3293463) (lf 3293463))) (node (node (lf 18143888187405) (lf 9150638988642703196188) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592289) (lf 14227767354) (lf 4362592289) (lf 4362592289)) (node (lf 1008928926440472734) (lf 1103500666297057306) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244363) (lf 891794094777745428) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1204363) (lf 981877086803935272) (lf 127554354987044) (lf 1204363)) (node (lf 99517413499043) (lf 9150666016837537234984) (lf 99517413499043) (lf 99517413499043)) (node (lf 8634058124478159274122) (lf 9150566961834990714964) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 1130517868430622782) (lf 16040943791) (lf 16040943791))) (node (node (lf 253969) (lf 1116998268757737483) (lf 8191246189211708604484) (lf 253969)) (node (lf 3154468903) (lf 918833285130829876) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670284) (lf 1130480481410842632) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1007723) (lf 7674476113383164837896) (lf 1007723) (lf 1007723))) (node (node (lf 12147925125) (lf 7822230220953321111580) (lf 12147925125) (lf 12147925125)) (node (lf 8120623145) (lf 105565330604086) (lf 8120623145) (lf 8120623145)) (node (lf 123709622509781) (lf 137998641709076) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227941) (lf 5903624713299868942348) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 7822230227550390878248) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 1080992560946430010) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976714764448) (lf 1130522264463933472) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490133) (lf 909815090625380374) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630814725) (lf 1053936880133685292) (lf 891820483057057830) (lf 4630814725)) (node (lf 1384489) (lf 9150404810258172526636) (lf 1384489) (lf 1384489)) (node (lf 114912724033677) (lf 119861129461846) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007715) (lf 1130525565414785092) (lf 1007715) (lf 1007715))) (node (node (lf 1695883) (lf 1080981567373705302) (lf 1044957173836922968) (lf 1695883)) (node (lf 11216124835161132335144) (lf 8855301945472603127860) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 14430134419) (lf 1103489669972656136) (lf 14430134419) (lf 14430134419)) (node (lf 3252619) (lf 6272586614173472079880) (lf 3252619) (lf 3252619))) (node (node (lf 14563942549) (lf 954848888547131420) (lf 14563942549) (lf 14563942549)) (node (lf 94905178115550791936065562) (lf 119858981978166) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 137999715434518) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3244337) (lf 7010456379322219577356) (lf 3244337) (lf 3244337))) (node (node (lf 14966579355) (lf 100066832859176) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 9150539929242110165056) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603345245796859940) (lf 1103503965503078436) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3424613) (lf 891820483057057814) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1122439) (lf 12080701492) (lf 999917870841004070) (lf 1122439)) (node (lf 127554691563656) (lf 864785693166534700) (lf 127554691563656) (lf 127554691563656)) (node (lf 5302214727) (lf 14630551642) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 1130534361642156102) (lf 2056403) (lf 2056403))) (node (node (lf 5436088337) (lf 1138788) (lf 5436088337) (lf 5436088337)) (node (lf 4094074917) (lf 117659824472116) (lf 4094074917) (lf 4094074917)) (node (lf 9002984002601856041108) (lf 666609718516678668) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3244301) (lf 1071931485487153160) (lf 3244301) (lf 3244301))) (node (node (lf 85232590831888008332066826) (lf 105563585773596) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893935570974) (lf 981890277923356730) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 14832803997) (lf 138003205521430) (lf 14832803997) (lf 14832803997)) (node (lf 3244351) (lf 7674701295563557027852) (lf 3244351) (lf 3244351))) (node (node (lf 106113677893777) (lf 105564391079976) (lf 106113677893777) (lf 106113677893777)) (node (lf 5436399685) (lf 1080969471202197568) (lf 5436399685) (lf 5436399685)) (node (lf 1925227) (lf 138002265882662) (lf 1925227) (lf 1925227)) (node (lf 3391859) (lf 7231844337501482516506) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 548883) (lf 1116978478555529244) (lf 1044953871141240858) (lf 548883)) (node (lf 55528357404707) (lf 119858042454056) (lf 55528357404707) (lf 55528357404707)) (node (lf 113813212455107) (lf 13691027532) (lf 113813212455107) (lf 113813212455107)) (node (lf 1080994218401956012) (lf 1103503965905731626) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 112710479126669) (lf 136348770959418) (lf 1044942878440718398) (lf 112710479126669)) (node (lf 95119232770189) (lf 819754092120686644) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223437) (lf 131957099724906) (lf 6510223437) (lf 6510223437)) (node (lf 2023639) (lf 1130534362850115672) (lf 2023639) (lf 2023639))) (node (node (lf 46732801122323) (lf 774704901707366428) (lf 46732801122323) (lf 46732801122323)) (node (lf 65425170161687) (lf 100062269489206) (lf 65425170161687) (lf 65425170161687)) (node (lf 1108007568553951430) (lf 1130517865075179532) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3244315) (lf 7674755336560062316552) (lf 3244315) (lf 3244315))) (node (node (lf 10478020867438799912972) (lf 136349911810076) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 12953567392) (lf 1008926169741606970) (lf 12953567392) (lf 12953567392)) (node (lf 53332690018337) (lf 1130493677161185312) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391821) (lf 7453250299084138692628) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 1053934681110429736) (lf 7674728330355460833316) (lf 1597587)) (node (lf 99517413499013) (lf 7822230229749414133804) (lf 99517413499013) (lf 99517413499013)) (node (lf 42336231399437) (lf 9150593983432754987092) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723713616) (lf 1130522266477199422) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 253959) (lf 12886040640) (lf 1044949475913236548) (lf 253959)) (node (lf 7449468967) (lf 98962757861428) (lf 7449468967) (lf 7449468967)) (node (lf 1080987069898670224) (lf 137997836271624) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2056411) (lf 7305577260705321746440) (lf 2056411) (lf 2056411))) (node (node (lf 117108525670533) (lf 8855247889082935050268) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120705065) (lf 7896161326730020814902) (lf 8120705065) (lf 8120705065)) (node (lf 15101272279) (lf 1103490770289606676) (lf 15101272279) (lf 15101272279)) (node (lf 3227943) (lf 7010429357724455305228) (lf 3227943) (lf 3227943))) (node (node (lf 6375612447) (lf 8855247895680004816936) (lf 6375612447) (lf 6375612447)) (node (lf 14161633475) (lf 16107044922) (lf 14161633475) (lf 14161633475)) (node (lf 1859683) (lf 134701180567588) (lf 1859683) (lf 1859683)) (node (lf 3391835) (lf 107756703236118) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221568645) (lf 11543863340) (lf 999906875724562470) (lf 13221568645)) (node (lf 335911) (lf 954857684640153644) (lf 335911) (lf 335911)) (node (lf 130305886822541) (lf 123159664394326) (lf 130305886822541) (lf 130305886822541)) (node (lf 811059) (lf 1130534361507938372) (lf 811059) (lf 811059))) (node (node (lf 1433759) (lf 1117012563415990362) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 7896125296833490157620) (lf 1466419) (lf 1466419)) (node (lf 46734814781461) (lf 1103492968507588616) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 7674566185375712411656) (lf 3318163) (lf 3318163))) (node (node (lf 118757994430600) (lf 1053928081825677340) (lf 118757994430600) (lf 118757994430600)) (node (lf 4094124061) (lf 1080963973644058678) (lf 4094124061) (lf 4094124061)) (node (lf 9224371956933029675162) (lf 138000118136854) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3375413) (lf 7010483400919983849484) (lf 3375413) (lf 3375413))) (node (node (lf 53328528793629) (lf 1008898681950650408) (lf 53328528793629) (lf 53328528793629)) (node (lf 116561454579844) (lf 8634040102376557953088) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577798343) (lf 1130534359360454692) (lf 16577798343) (lf 16577798343)) (node (lf 3359083) (lf 909835981346619414) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11342520453) (lf 864791188308672523) (lf 7969849217236121141290) (lf 11342520453)) (node (lf 58827831894059) (lf 9150503889449974857772) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 131956025983066) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 1130522267282505802) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 1117024658312331376) (lf 14026940557) (lf 14026940557)) (node (lf 99517816152213) (lf 8855446060660679245876) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106587159) (lf 137998104707084) (lf 48934106587159) (lf 48934106587159)) (node (lf 3211535) (lf 7969759126551875895304) (lf 3211535) (lf 3211535))) (node (node (lf 711654513434574986) (lf 8265096193911231774748) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691372719) (lf 1080969471201902650) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690034775) (lf 134706147213334) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 8191237151226128269324) (lf 3547567) (lf 3547567))) (node (node (lf 15101075617) (lf 8855355982071061905448) (lf 15101075617) (lf 15101075617)) (node (lf 5436399625) (lf 128655746220096) (lf 5436399625) (lf 5436399625)) (node (lf 13355992209000575549482) (lf 138003205521446) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 3424633) (lf 127553683898394) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1138821) (lf 810740300963545128) (lf 7231979448788838760480) (lf 1138821)) (node (lf 55528894308389) (lf 9150593959243499175976) (lf 55528894308389) (lf 55528894308389)) (node (lf 129206375243971) (lf 131955086458956) (lf 129206375243971) (lf 129206375243971)) (node (lf 13503521126143666798638) (lf 1130534359763107882) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 112711552835717) (lf 918839886428602432) (lf 7969930293024530235454) (lf 112711552835717)) (node (lf 129753983303820) (lf 7896026217641687826484) (lf 129753983303820) (lf 129753983303820)) (node (lf 101553901350691461298487312) (lf 16845283350) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8121147481) (lf 1130534363252768862) (lf 8121147481) (lf 8121147481))) (node (node (lf 10537312403) (lf 8043555121041219354652) (lf 10537312403) (lf 10537312403)) (node (lf 16510279858) (lf 7527136373262611120182) (lf 16510279858) (lf 16510279858)) (node (lf 66526426882133) (lf 1103503963892465676) (lf 66526426882133) (lf 66526426882133)) (node (lf 3522845) (lf 1044949471886704648) (lf 3522845) (lf 3522845))) (node (node (lf 88521223348365) (lf 7822194198753371848744) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581216) (lf 1117012562409111610) (lf 1581216) (lf 1581216)) (node (lf 1585320401457315872) (lf 1103489671583268896) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3539277) (lf 8191237155624174780436) (lf 3539277) (lf 3539277)))) (node (node (node (lf 872488965) (lf 1116985074618007563) (lf 1044957170347261988) (lf 872488965)) (node (lf 810740302977712260) (lf 8633886968994110799916) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1495239061920055308) (lf 14227898452) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507124990184) (lf 1103490773510832196) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 81605370723245044590002182) (lf 1117004867103031372) (lf 1044949476047454278) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 12080070708) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 1103472077786349576) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 855758700152012808) (lf 2056413) (lf 2056413))) (node (node (lf 47832446984211) (lf 7084369465202851627036) (lf 47832446984211) (lf 47832446984211)) (node (lf 1405189058732654632) (lf 9150539923744552026166) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 16711950553) (lf 1103500665894404116) (lf 16711950553) (lf 16711950553)) (node (lf 3162411) (lf 7674512144379207122956) (lf 3162411) (lf 3162411))) (node (node (lf 4228112407) (lf 7084369471799921393704) (lf 4228112407) (lf 4228112407)) (node (lf 6778560579) (lf 918839883811356736) (lf 6778560579) (lf 6778560579)) (node (lf 1925347) (lf 1103489671851704356) (lf 1925347) (lf 1925347)) (node (lf 3375457) (lf 122052099227670) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074183301) (lf 864790093830291508) (lf 999907975236206630) (lf 11074183301)) (node (lf 2751766537) (lf 1053936877918699564) (lf 2751766537) (lf 2751766537)) (node (lf 8707854109071898132620) (lf 9150639020528540401750) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007267) (lf 1130517868967493702) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 1117015862219309152) (lf 1187857) (lf 1187857)) (node (lf 3691405331) (lf 8265096207105371308084) (lf 3691405331) (lf 3691405331)) (node (lf 12544308434414017740820) (lf 1103500665089097736) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3383707) (lf 855758700152143880) (lf 3383707) (lf 3383707))) (node (node (lf 118757994430600) (lf 7527136358968959959068) (lf 118757994430600) (lf 118757994430600)) (node (lf 4094074925) (lf 9150639002936354357302) (lf 4094074925) (lf 4094074925)) (node (lf 15101305051) (lf 134703328296982) (lf 15101305051) (lf 15101305051)) (node (lf 3178809) (lf 855760899175399436) (lf 3178809) (lf 3178809))) (node (node (lf 87046201075363972919820304) (lf 11274764328) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5839118407) (lf 8265123235300205346880) (lf 5839118407) (lf 5839118407)) (node (lf 135255501324486) (lf 138001460477990) (lf 135255501324486) (lf 135255501324486)) (node (lf 3285391) (lf 936859778536783894) (lf 3285391) (lf 3285391)))) (node (node (node (lf 221195) (lf 1008906381149601846) (lf 7969876238833885413418) (lf 221195)) (node (lf 90068884532267569981440010) (lf 116559775957036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966989007) (lf 1117015860944076896) (lf 14966989007) (lf 14966989007)) (node (lf 958565) (lf 1103500669920936016) (lf 958565) (lf 958565))) (node (node (lf 936836693155217544) (lf 6641584557038233780252) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 134152566636692) (lf 1116991671688265780) (lf 134152566636692) (lf 134152566636692)) (node (lf 103367511432038939215151174) (lf 1130493675819008012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326223) (lf 7674701293364533772296) (lf 3326223) (lf 3326223))) (node (node (lf 981871590588432522) (lf 9150548916650155622428) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 105565935550622) (lf 963882476215304250) (lf 105565935550622) (lf 105565935550622)) (node (lf 12913153249393756454942) (lf 1130496975293464602) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293511) (lf 909808493555531796) (lf 3293511) (lf 3293511))) (node (node (lf 2885984291) (lf 8265096200508301541416) (lf 2885984291) (lf 2885984291)) (node (lf 5973254153) (lf 9150539935839179931724) (lf 5973254153) (lf 5973254153)) (node (lf 129207851638955) (lf 16846225446) (lf 129207851638955) (lf 129207851638955)) (node (lf 3187075) (lf 8191210137324945391642) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3441021) (lf 7969885237237047148570) (lf 286725)) (node (lf 11476967587) (lf 116559507521576) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 9150566957436944203852) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444022773874507946) (lf 1103490771766001706) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 1400971) (lf 12214255627) (lf 1044946175633473578) (lf 1400971)) (node (lf 1053936882281627786) (lf 1116987273641754668) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14966972615) (lf 131956428636256) (lf 14966972615) (lf 14966972615)) (node (lf 2007221) (lf 1130534362313244752) (lf 2007221) (lf 2007221))) (node (node (lf 10403094675) (lf 7822176177757792567324) (lf 10403094675) (lf 10403094675)) (node (lf 3691307031) (lf 136351522422836) (lf 3691307031) (lf 3691307031)) (node (lf 122609976631495) (lf 1130507969470382092) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211543) (lf 7969876220142187741192) (lf 3211543) (lf 3211543))) (node (node (lf 15944730714125) (lf 1080949679992897564) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592317) (lf 13690830906) (lf 4362592317) (lf 4362592317)) (node (lf 8265145767599913156766) (lf 1130512368456482842) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3490121) (lf 6051252713483388846100) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1204359) (lf 954855489039663144) (lf 882795691481808932) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 8855491090059883266088) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8043708269824413548682) (lf 8634040113371674230868) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175194319) (lf 1130512370872401982) (lf 16175194319) (lf 16175194319))) (node (node (lf 7527046286980976582794) (lf 1053947875249963072) (lf 8781623061066245931070) (lf 7527046286980976582794)) (node (lf 385063) (lf 9150404814656219037748) (lf 385063) (lf 385063)) (node (lf 123709085556881) (lf 138002266234954) (lf 123709085556881) (lf 123709085556881)) (node (lf 136905708437720) (lf 7231754255613330292744) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10537312389) (lf 810733698726395932) (lf 10537312389) (lf 10537312389)) (node (lf 8120623157) (lf 864791190724673590) (lf 8120623157) (lf 8120623157)) (node (lf 66526963769429) (lf 137998641578004) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277089) (lf 1044957168468213768) (lf 3277089) (lf 3277089))) (node (node (lf 990879889489084556) (lf 6715425583125804515368) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13356277955) (lf 131948912345146) (lf 13356277955) (lf 13356277955)) (node (lf 123709890896033) (lf 1103496268653133856) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391829) (lf 84664945688598) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483134469) (lf 810742500255236140) (lf 972881979022753830) (lf 2483134469)) (node (lf 10846928731713944436742) (lf 7896026213243641315372) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 121509793849485) (lf 136353669906516) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007735) (lf 1103500669115629636) (lf 1007735) (lf 1007735))) (node (node (lf 1695889) (lf 14228217940) (lf 8781587038866296668234) (lf 1695889)) (node (lf 7583834157) (lf 8265006135112823734324) (lf 7583834157) (lf 7583834157)) (node (lf 14295916691) (lf 1130496974085505032) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 972852292208476168) (lf 3187075) (lf 3187075))) (node (node (lf 10256777044239291965446) (lf 100066027552796) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638576050203) (lf 117659958689846) (lf 34638576050203) (lf 34638576050203)) (node (lf 50033349713947) (lf 1130534358286712852) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522861) (lf 909804095509020684) (lf 3522861) (lf 3522861))) (node (node (lf 12819112095) (lf 8264961092519480180776) (lf 12819112095) (lf 12819112095)) (node (lf 6778560517) (lf 954868680830386240) (lf 6778560517) (lf 6778560517)) (node (lf 1603345245797105732) (lf 1103496268921569316) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3514795) (lf 972881979022753814) (lf 3514795) (lf 3514795)))) (node (node (node (lf 188423) (lf 1116991671687872523) (lf 1071967769371164710) (lf 188423)) (node (lf 15570641060) (lf 7896071249239915102252) (lf 15570641060) (lf 15570641060)) (node (lf 5436465223) (lf 8855446081551400173658) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 134705745281094) (lf 2023635) (lf 2023635))) (node (node (lf 139273) (lf 136347495727115) (lf 139273) (lf 139273)) (node (lf 12282388627) (lf 963869283015376948) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 138004279656456) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 972852292208607240) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 864776897073512476) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244527) (lf 918839882200645690) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305037) (lf 134704133701654) (lf 15101305037) (lf 15101305037)) (node (lf 3359035) (lf 7453250294686092181516) (lf 3359035) (lf 3359035))) (node (node (lf 10805813393) (lf 864783494143279144) (lf 10805813393) (lf 10805813393)) (node (lf 14430036163) (lf 1008911876358930496) (lf 14430036163) (lf 14430036163)) (node (lf 16712016041) (lf 111058526748710) (lf 16712016041) (lf 16712016041)) (node (lf 3457393) (lf 127557845057558) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 286731) (lf 3383707) (lf 7969930273233320935450) (lf 286731)) (node (lf 15235113123) (lf 117659019165736) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 123158993305676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177933) (lf 1130517867088445482) (lf 16175177933) (lf 16175177933))) (node (node (lf 80999653353768227677749252) (lf 119856096297018) (lf 7305793463174249873470) (lf 80999653353768227677749252)) (node (lf 3020251149) (lf 9150666019036560490540) (lf 3020251149) (lf 3020251149)) (node (lf 62127843434573) (lf 1117024657037197412) (lf 62127843434573) (lf 62127843434573)) (node (lf 2040055) (lf 127557845344344) (lf 2040055) (lf 2040055))) (node (node (lf 945853788618653843) (lf 92369446043676) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 34638307680279) (lf 963870381587251254) (lf 34638307680279) (lf 34638307680279)) (node (lf 1108007568621101266) (lf 1103492968776024076) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3326231) (lf 7674737322161552801800) (lf 3326231) (lf 3326231))) (node (node (lf 33537319477261) (lf 128653330300956) (lf 33537319477261) (lf 33537319477261)) (node (lf 532541) (lf 117654455763002) (lf 532541) (lf 532541)) (node (lf 1004422578034032798) (lf 1130522264061280282) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3293515) (lf 909808493555662868) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1335435) (lf 1008898684568207400) (lf 7453250307880231714852) (lf 1335435)) (node (lf 99517413531813) (lf 131952670539816) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679437) (lf 119860995244116) (lf 1679437) (lf 1679437)) (node (lf 1080995317913600174) (lf 972881980969123902) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 385041) (lf 1116998270033264704) (lf 1044943978355015748) (lf 385041)) (node (lf 4228243499) (lf 954862082686664756) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322190992) (lf 1103463281693196296) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007707) (lf 666607513118081032) (lf 1007707) (lf 1007707))) (node (node (lf 14295408773) (lf 8264952078723155656732) (lf 14295408773) (lf 14295408773)) (node (lf 4362510377) (lf 7896125297933001785398) (lf 4362510377) (lf 4362510377)) (node (lf 136903762043093) (lf 1130496974890811412) (lf 136903762043093) (lf 136903762043093)) (node (lf 3309861) (lf 6051198665889813790732) (lf 3309861) (lf 3309861))) (node (node (lf 2214846491) (lf 7896017203845363302440) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 1117021358502264890) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714698912) (lf 1130525562998865952) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3539285) (lf 882795691481792534) (lf 3539285) (lf 3539285)))) (node (node (node (lf 9463472261) (lf 1116987274916986924) (lf 909834881834975270) (lf 9463472261)) (node (lf 2751782949) (lf 100067101294636) (lf 2751782949) (lf 2751782949)) (node (lf 121510062301325) (lf 1008923970986836054) (lf 121510062301325) (lf 121510062301325)) (node (lf 1007699) (lf 134705745264708) (lf 1007699) (lf 1007699))) (node (node (lf 1302663) (lf 1117010364661170262) (lf 1302663) (lf 1302663)) (node (lf 11216124825265393434640) (lf 9150449850652492824628) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 14698569923) (lf 1130511267736879112) (lf 14698569923) (lf 14698569923)) (node (lf 3260675) (lf 7231817306008113594376) (lf 3260675) (lf 3260675))) (node (node (lf 14563844233) (lf 963856087936090140) (lf 14563844233) (lf 14563844233)) (node (lf 4362575931) (lf 1008906378800791606) (lf 4362575931) (lf 4362575931)) (node (lf 122610245066907) (lf 16441982998) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260721) (lf 7231817308207136849932) (lf 3260721) (lf 3260721))) (node (node (lf 14966841503) (lf 864783491727310888) (lf 14966841503) (lf 14966841503)) (node (lf 116561924366530) (lf 116561118134336) (lf 116561924366530) (lf 116561924366530)) (node (lf 15638225095) (lf 1130525563267301412) (lf 15638225095) (lf 15638225095)) (node (lf 3457381) (lf 909834881834975254) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1630343) (lf 12080021515) (lf 127557845057574) (lf 1630343)) (node (lf 1400875) (lf 8633941012189639344172) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 8855491117547673960538) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 1103496271471706186) (lf 2056371) (lf 2056371))) (node (node (lf 663569) (lf 1117021359777448042) (lf 663569) (lf 663569)) (node (lf 4094074901) (lf 9150566944242804670516) (lf 4094074901) (lf 4094074901)) (node (lf 9003002017000365523092) (lf 1103463281961631756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260685) (lf 7231889363602151653384) (lf 3260685) (lf 3260685))) (node (node (lf 85232590957989897477251082) (lf 9150503880653881835548) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732417495893935505438) (lf 1008911876090232890) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 14832738461) (lf 134705073340438) (lf 14832738461) (lf 14832738461)) (node (lf 3277119) (lf 8191210129628363997196) (lf 3277119) (lf 3277119))) (node (node (lf 123708011454621) (lf 7822338313941447966760) (lf 123708011454621) (lf 123708011454621)) (node (lf 5973270597) (lf 1116998268758032448) (lf 5973270597) (lf 5973270597)) (node (lf 61030076801099) (lf 134704133701670) (lf 61030076801099) (lf 61030076801099)) (node (lf 3252619) (lf 7453205266386399789082) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548899) (lf 1116978478823964700) (lf 855771894291677216) (lf 548899)) (node (lf 55528894275619) (lf 1008898682219397160) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410416455883) (lf 9150639015030982262860) (lf 120410416455883) (lf 120410416455883)) (node (lf 1957999) (lf 1130525563669954602) (lf 1957999) (lf 1957999))) (node (node (lf 112711552868493) (lf 1105978) (lf 7674737351848366751806) (lf 112711552868493)) (node (lf 130303739076749) (lf 7084369478396991160372) (lf 130303739076749) (lf 130303739076749)) (node (lf 7583965261) (lf 136355146301546) (lf 7583965261) (lf 7583965261)) (node (lf 2023607) (lf 134705745477726) (lf 2023607) (lf 2023607))) (node (node (lf 46732801187861) (lf 7084324429206577840156) (lf 46732801187861) (lf 46732801187861)) (node (lf 12752183474) (lf 1053942375476838454) (lf 12752183474) (lf 12752183474)) (node (lf 1777753) (lf 1103500665357533196) (lf 1777753) (lf 1777753)) (node (lf 3293467) (lf 7969903241739952013320) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397525) (lf 6641602578033813061672) (lf 88521223397525) (lf 88521223397525)) (node (lf 1581246) (lf 119853479051322) (lf 1581246) (lf 1581246)) (node (lf 53332689952801) (lf 137999447015456) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440973) (lf 8191210134026410508308) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1597603) (lf 1080956278606266408) (lf 8191291207615796346916) (lf 1597603)) (node (lf 6641602578041397330052) (lf 7896017206044386557996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535388872717) (lf 123159530176596) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192107241) (lf 1130525565012131902) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 385055) (lf 1008918476045942860) (lf 1044953873959813188) (lf 385055)) (node (lf 7449600047) (lf 1053941275965210676) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898653840) (lf 1130488177992351752) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1007677) (lf 7674512142180183867400) (lf 1007677) (lf 1007677))) (node (node (lf 117110136348821) (lf 9150395794262824747036) (lf 117110136348821) (lf 117110136348821)) (node (lf 1405158271735988264) (lf 8043735279319965663286) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 16711885015) (lf 1130512368053829652) (lf 16711885015) (lf 16711885015)) (node (lf 3260711) (lf 7231790286609372577804) (lf 3260711) (lf 3260711))) (node (node (lf 2080595991) (lf 9150395800859894513704) (lf 2080595991) (lf 2080595991)) (node (lf 15235375299) (lf 16643981370) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 137999715450916) (lf 7181475939) (lf 7181475939)) (node (lf 3473755) (lf 111055640772630) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000375941) (lf 98965375107124) (lf 909835981346619430) (lf 10000375941)) (node (lf 2751782921) (lf 981879282807029804) (lf 2751782921) (lf 2751782921)) (node (lf 8707854109071898132676) (lf 1080981565830103126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 111830139851395718072385586) (lf 1103492972668338246) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695903) (lf 1117012563684425818) (lf 1695903) (lf 1695903)) (node (lf 3691421747) (lf 9150503893848021368884) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 1130514566271811592) (lf 48933972254741) (lf 48933972254741)) (node (lf 3416479) (lf 738665108229881864) (lf 3416479) (lf 3416479))) (node (node (lf 14496825492) (lf 1080949679992553500) (lf 14496825492) (lf 14496825492)) (node (lf 4362575925) (lf 1116992771199893558) (lf 4362575925) (lf 4362575925)) (node (lf 9224371956933029609626) (lf 134702925594646) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3391797) (lf 7231844329804901122060) (lf 3391797) (lf 3391797))) (node (node (lf 53330676293661) (lf 92365688094760) (lf 53330676293661) (lf 53330676293661)) (node (lf 954875284410613892) (lf 8855401031261475225664) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1108016365787955398) (lf 138000118136870) (lf 1108016365787955398) (lf 1108016365787955398)) (node (lf 3391851) (lf 936857579513495574) (lf 3391851) (lf 3391851)))) (node (node (node (lf 11342585993) (lf 954863185889493046) (lf 1044939578563608618) (lf 11342585993)) (node (lf 90067113590792198824411146) (lf 112161729380396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449862223) (lf 136354072559706) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 1130525565817438282) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715081) (lf 16644104312) (lf 10805715081) (lf 10805715081)) (node (lf 134152566751396) (lf 9150593965840568942644) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232775720983) (lf 1103469879031496716) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244303) (lf 7231979435594699227144) (lf 3244303) (lf 3244303))) (node (node (lf 8043492070650799079562) (lf 9150539909450900865052) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691372703) (lf 1116998268757737530) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690001999) (lf 138004682096662) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211591) (lf 1044953870201716748) (lf 3211591) (lf 3211591))) (node (node (lf 8265006124671624773776) (lf 9150503887250951602216) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 5973270537) (lf 9150666030031676768320) (lf 5973270537) (lf 5973270537)) (node (lf 13355992207350703931434) (lf 134705073340454) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 3449251) (lf 7453250302382673575962) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 810740301231980584) (lf 7674701306558673305632) (lf 1204357)) (node (lf 55528894341157) (lf 123156577386536) (lf 55528894341157) (lf 55528894341157)) (node (lf 129207314784459) (lf 136353133035596) (lf 129207314784459) (lf 129207314784459)) (node (lf 1648379043718479918) (lf 882809988421550142) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 112711552966797) (lf 954868683447631936) (lf 8191291221909447508030) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 8043600170231632674868) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573325) (lf 137999045009434) (lf 123709085573325) (lf 123709085573325)) (node (lf 1693419988264583256) (lf 138004683096174) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12147925139) (lf 774704904525938716) (lf 12147925139) (lf 12147925139)) (node (lf 16510337207) (lf 7822284278442500816950) (lf 16510337207) (lf 16510337207)) (node (lf 6510288983) (lf 1130525561656688652) (lf 6510288983) (lf 6510288983)) (node (lf 3522847) (lf 8781587002582412951560) (lf 3522847) (lf 3522847))) (node (node (lf 121506840682645) (lf 7895981175048344272936) (lf 121506840682645) (lf 121506840682645)) (node (lf 1597507) (lf 14630469690) (lf 1597507) (lf 1597507)) (node (lf 1585320401054597152) (lf 1130511269347491872) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178833) (lf 7674737328758622568468) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 1116985075893731368) (lf 909820588183601190) (lf 1409359877)) (node (lf 810742502000967812) (lf 9150395803058917769260) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 114912724082885) (lf 9150639019429028773972) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507124990160) (lf 1130512371275055172) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1187979) (lf 963886877550231636) (lf 8191327255104513048646) (lf 1187979)) (node (lf 130854635823274) (lf 7527136372163099492404) (lf 130854635823274) (lf 130854635823274)) (node (lf 6107619411) (lf 1130493675550572552) (lf 6107619411) (lf 6107619411)) (node (lf 2007277) (lf 882780298318888968) (lf 2007277) (lf 2007277))) (node (node (lf 47832447049751) (lf 7527091322972686172188) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638710399019) (lf 116560447045686) (lf 34638710399019) (lf 34638710399019)) (node (lf 1117015867454570708) (lf 1130525562193559572) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3195179) (lf 7969660049559096819724) (lf 3195179) (lf 3195179))) (node (node (lf 6375596055) (lf 7527091329569755938856) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021443) (lf 9150503900445091135552) (lf 55531042021443) (lf 55531042021443)) (node (lf 1859779) (lf 1103490771363348516) (lf 1859779) (lf 1859779)) (node (lf 3408225) (lf 15569567766) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221666949) (lf 918833289358835764) (lf 936859778536783910) (lf 13221666949)) (node (lf 2751766537) (lf 1116987273641410604) (lf 2751766537) (lf 2751766537)) (node (lf 8707854107422429315212) (lf 128657222615126) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 1103500669249847366) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 15033491552) (lf 1140957193) (lf 1140957193)) (node (lf 12282405043) (lf 954862083760619572) (lf 12282405043) (lf 12282405043)) (node (lf 12544308436063486509076) (lf 1130522262853320712) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3178761) (lf 882780298319020040) (lf 3178761) (lf 3178761))) (node (node (lf 1269787) (lf 7822284264148849655836) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 128655075131446) (lf 4094074909) (lf 4094074909)) (node (lf 14832853205) (lf 134703462531094) (lf 14832853205) (lf 14832853205)) (node (lf 3211577) (lf 882782497342275596) (lf 3211577) (lf 3211577))) (node (node (lf 10625756967207516225552) (lf 7527136365566029725736) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 47834057990211) (lf 981890278594658368) (lf 47834057990211) (lf 47834057990211)) (node (lf 135255904026822) (lf 134703328296998) (lf 135255904026822) (lf 135255904026822)) (node (lf 3309935) (lf 972888576092618774) (lf 3309935) (lf 3309935)))) (node (node (node (lf 352267) (lf 1080963975187660854) (lf 7453376411968333201450) (lf 352267)) (node (lf 129204227498147) (lf 117659287601196) (lf 129204227498147) (lf 129204227498147)) (node (lf 16040730831) (lf 15033204832) (lf 16040730831) (lf 16040730831)) (node (lf 958549) (lf 1103503968455868496) (lf 958549) (lf 958549))) (node (node (lf 1204243) (lf 6715371533333206204444) (lf 1204243) (lf 1204243)) (node (lf 1499191) (lf 12080414772) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 134699569954828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3178773) (lf 7969849198544423469064) (lf 3178773) (lf 3178773))) (node (node (lf 1286173) (lf 117658213859356) (lf 1286173) (lf 1286173)) (node (lf 105565935485086) (lf 981896874993221690) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025195735) (lf 1130507970409906202) (lf 123710025195735) (lf 123710025195735)) (node (lf 3342663) (lf 6051225691885624573972) (lf 3342663) (lf 3342663))) (node (node (lf 2886000675) (lf 954855486690852904) (lf 2886000675) (lf 2886000675)) (node (lf 5973352457) (lf 116561923440716) (lf 5973352457) (lf 5973352457)) (node (lf 9224444023324234498250) (lf 134706147213350) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3219847) (lf 7453367395972985421850) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3473789) (lf 7674755346455666966554) (lf 548869)) (node (lf 12013838499) (lf 8265105207707556298792) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 119860458373196) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177963) (lf 1130512369530224682) (lf 16175177963) (lf 16175177963))) (node (node (lf 1663115) (lf 12214951990) (lf 8781559999676346351658) (lf 1663115)) (node (lf 1053937981793255562) (lf 11543543852) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 16040714439) (lf 136354475212896) (lf 16040714439) (lf 16040714439)) (node (lf 8121147479) (lf 1103503968992739416) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 8264898035527627112476) (lf 14161191059) (lf 14161191059)) (node (lf 7986405415) (lf 864791188308705334) (lf 7986405415) (lf 7986405415)) (node (lf 135804653068487) (lf 1103489670241091596) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227927) (lf 8191237149027105013768) (lf 3227927) (lf 3227927))) (node (node (lf 33537051025429) (lf 1116978477548732444) (lf 33537051025429) (lf 33537051025429)) (node (lf 532543) (lf 1008922871206674490) (lf 532543) (lf 532543)) (node (lf 1008928926708973726) (lf 1130514567479771162) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162443) (lf 7010483405318030360596) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1335431) (lf 954855489308098600) (lf 909817289648685092) (lf 1335431)) (node (lf 95119098552483) (lf 9150638995239772962856) (lf 95119098552483) (lf 95119098552483)) (node (lf 8634004080183119200394) (lf 9150548947436481200212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175194287) (lf 1130514569895690302) (lf 16175194287) (lf 16175194287))) (node (node (lf 7527046286980775231620) (lf 1080969472745799744) (lf 7674737355146901635140) (lf 7527046286980775231620)) (node (lf 516143) (lf 100067638165556) (lf 516143) (lf 516143)) (node (lf 132505178579089) (lf 138003608412254) (lf 132505178579089) (lf 132505178579089)) (node (lf 136905574121688) (lf 7305541231908302716936) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12147990677) (lf 7084360458003596869660) (lf 12147990677) (lf 12147990677)) (node (lf 4362526761) (lf 8855301946572114755638) (lf 4362526761) (lf 4362526761)) (node (lf 8120901717) (lf 1103469879568367636) (lf 8120901717) (lf 8120901717)) (node (lf 3293473) (lf 666609712141336588) (lf 3293473) (lf 3293473))) (node (node (lf 990878240020267148) (lf 7084360464600666636328) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 13624713411) (lf 136347495727162) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 1130517866417356832) (lf 123709622460577) (lf 123709622460577)) (node (lf 3424597) (lf 909811792090447894) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483200005) (lf 94561892663303) (lf 999903577189629990) (lf 2483200005)) (node (lf 10846928735012546469894) (lf 819749696892747820) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 130305886871693) (lf 981902373222563926) (lf 130305886871693) (lf 130305886871693)) (node (lf 974947) (lf 1130522266879852612) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 981902375571374166) (lf 1044953874765119568) (lf 1302667)) (node (lf 7583834153) (lf 864790091213045812) (lf 7583834153) (lf 7583834153)) (node (lf 14698602707) (lf 855758703843328008) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 999873890375352328) (lf 3195139) (lf 3195139))) (node (node (lf 84023517546408279781031942) (lf 864776894657544220) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 94905178124558541550665770) (lf 8634058111277509328950) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12765696389844703002698) (lf 137999044263958) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3178801) (lf 6051225687487578062860) (lf 3178801) (lf 3178801))) (node (node (lf 14966595743) (lf 819747497869492264) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 8634031095177303195712) (lf 55531042086981) (lf 55531042086981)) (node (lf 1603345245797105700) (lf 1130517866685792292) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3375461) (lf 999903577189629974) (lf 3375461) (lf 3375461)))) (node (node (node (lf 319495) (lf 1116991672963498036) (lf 972891874627551270) (lf 319495)) (node (lf 127554691563656) (lf 8043645201829859950636) (lf 127554691563656) (lf 127554691563656)) (node (lf 6376005711) (lf 123159932829786) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 138004280164422) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 136348770959460) (lf 5435957257) (lf 5435957257)) (node (lf 819754100241744018) (lf 8855401024664405458996) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 9003002018649834406084) (lf 1103512759717183496) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3178765) (lf 999873890375483400) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707987) (lf 8633941003393546321948) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576148511) (lf 954868679756480570) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101304989) (lf 138002668584982) (lf 15101304989) (lf 15101304989)) (node (lf 3522875) (lf 7674611223571009454092) (lf 3522875) (lf 3522875))) (node (node (lf 12953329821) (lf 8633941009990616088616) (lf 12953329821) (lf 12953329821)) (node (lf 14430101703) (lf 9150593972437638709312) (lf 14430101703) (lf 14430101703)) (node (lf 136905372803241) (lf 134703730999334) (lf 136905372803241) (lf 136905372803241)) (node (lf 3482023) (lf 6051252716781923729434) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 548875) (lf 756690508365234204) (lf 1044949473094664218) (lf 548875)) (node (lf 1017911383730454691) (lf 8634058103580927934504) (lf 1017911383730454691) (lf 1017911383730454691)) (node (lf 99740291233317385855918090) (lf 1080976068271964236) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175177901) (lf 1103500667370799146) (lf 16175177901) (lf 16175177901))) (node (node (lf 81000833945388945089052676) (lf 9060515898) (lf 7674728344649111994430) (lf 81000833945388945089052676)) (node (lf 3020201997) (lf 131952938975276) (lf 3020201997) (lf 3020201997)) (node (lf 6510223439) (lf 16107044964) (lf 6510223439) (lf 6510223439)) (node (lf 16712130775) (lf 138004280311896) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 6641602571436743295004) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 981884780365168694) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108004270019068102) (lf 1130514566540247052) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3162395) (lf 7969885227341442498568) (lf 3162395) (lf 3162395))) (node (node (lf 10478020867438799962132) (lf 9150666010240467468316) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 4362575905) (lf 1117010363385823290) (lf 4362575905) (lf 4362575905)) (node (lf 1843297) (lf 1130525562596212762) (lf 1843297) (lf 1843297)) (node (lf 3342667) (lf 936830091722539028) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597579) (lf 92368037249064) (lf 7969759141945038684196) (lf 1597579)) (node (lf 95119098552453) (lf 136350717116456) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535388921925) (lf 1008922871475208276) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 1103500668712976446) (lf 1974385) (lf 1974385))) (node (node (lf 253963) (lf 12886007872) (lf 7969930296323065118788) (lf 253963)) (node (lf 7449468971) (lf 963869282075623476) (lf 7449468971) (lf 7449468971)) (node (lf 1080978823360118928) (lf 1130484879457419272) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1007675) (lf 666607514191822856) (lf 1007675) (lf 1007675))) (node (node (lf 14295670933) (lf 810733701544968220) (lf 14295670933) (lf 14295670933)) (node (lf 8120705077) (lf 9150503894947532996662) (lf 8120705077) (lf 8120705077)) (node (lf 14564384981) (lf 1130507970007253012) (lf 14564384981) (lf 14564384981)) (node (lf 3162407) (lf 666609713215078412) (lf 3162407) (lf 3162407))) (node (node (lf 2214846487) (lf 8264952085320225423400) (lf 2214846487) (lf 2214846487)) (node (lf 14161600707) (lf 15704342586) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976446263456) (lf 138004279853088) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3359063) (lf 909817289648668694) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000343173) (lf 11543085063) (lf 936856480001851430) (lf 10000343173)) (node (lf 2751782949) (lf 864785690750566444) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323533) (lf 8634085150467459645526) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007667) (lf 138004280148036) (lf 1007667) (lf 1007667))) (node (node (lf 1433735) (lf 14362402902) (lf 1433735) (lf 1433735)) (node (lf 11216124835161132335120) (lf 105565196386356) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 14698569875) (lf 1103490769484300296) (lf 14698569875) (lf 14698569875)) (node (lf 3285391) (lf 7453178234893030866952) (lf 3285391) (lf 3285391))) (node (node (lf 14563942537) (lf 1008892084880883740) (lf 14563942537) (lf 14563942537)) (node (lf 4094124085) (lf 9150593966940080570422) (lf 4094124085) (lf 4094124085)) (node (lf 122610245001371) (lf 16844636182) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309873) (lf 7453178237092054122508) (lf 3309873) (lf 3309873))) (node (node (lf 999903581619609754) (lf 918826688061063208) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 954875284410613892) (lf 8265105220901695832128) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577847529) (lf 134705745002532) (lf 16577847529) (lf 16577847529)) (node (lf 3506533) (lf 936856480001851414) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1122313) (lf 12080734260) (lf 7453340383171314171946) (lf 1122313)) (node (lf 32438613270563) (lf 9150449846254446313516) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449731147) (lf 128657491050586) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 1130517869235929162) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 15704612970) (lf 9731940489) (lf 9731940489)) (node (lf 3557072917) (lf 119858847760436) (lf 3557072917) (lf 3557072917)) (node (lf 9003002018649834291348) (lf 666609718919331852) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293453) (lf 7453250292487068925960) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 112160655638556) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893667069982) (lf 105559827677242) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 8265136760400524181660) (lf 138003608223766) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3309887) (lf 7674728317161321299980) (lf 3309887) (lf 3309887))) (node (node (lf 12953329809) (lf 8265060171711282511912) (lf 12953329809) (lf 12953329809)) (node (lf 4765294601) (lf 12885721152) (lf 4765294601) (lf 4765294601)) (node (lf 61030076604459) (lf 138002668584998) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375481) (lf 7453223280784909303834) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10470088732) (lf 909815090625429536) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 8634085125178692206632) (lf 29140078370853) (lf 29140078370853)) (node (lf 129206509478091) (lf 128656551526476) (lf 129206509478091) (lf 129206509478091)) (node (lf 62129856929871) (lf 138004279935018) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 95118293049477) (lf 475147) (lf 7969903271426765963326) (lf 95118293049477)) (node (lf 95119165653132) (lf 7527091336166825705524) (lf 95119165653132) (lf 95119165653132)) (node (lf 62128917192781) (lf 136355548954736) (lf 62128917192781) (lf 62128917192781)) (node (lf 16577650871) (lf 138004280361054) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836931262867980292) (lf 7527046286976412385308) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 135252682399922) (lf 1116992771199549494) (lf 135252682399922) (lf 135252682399922)) (node (lf 53332287348821) (lf 972854493581082636) (lf 53332287348821) (lf 53332287348821)) (node (lf 3375389) (lf 7969930263337716285448) (lf 3375389) (lf 3375389))) (node (node (lf 88521223397517) (lf 774711498777133096) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953567392) (lf 1053962166686400570) (lf 12953567392) (lf 12953567392)) (node (lf 53332287299617) (lf 1130496975696117792) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457357) (lf 7305793440084505690132) (lf 3457357) (lf 3457357)))) (node (node (node (lf 7158066364012550996100) (lf 1116985074618007559) (lf 1044949473765752868) (lf 7158066364012550996100)) (node (lf 810742502202319010) (lf 8043591158634331406380) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1495239061920104516) (lf 1080980466318475348) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 132507192074449) (lf 138004280098878) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 647199) (lf 1080976070084001868) (lf 7969930297422576746566) (lf 647199)) (node (lf 12819226795) (lf 1080962874132086836) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 1103469878763061256) (lf 1728595) (lf 1728595)) (node (lf 208915397509180) (lf 693629111150755848) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 117110136283269) (lf 98966515908636) (lf 117110136283269) (lf 117110136283269)) (node (lf 1405189058061565992) (lf 8265096208204882935862) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 15101272277) (lf 1103496267847827476) (lf 15101272277) (lf 15101272277)) (node (lf 3309863) (lf 7305577262904345001996) (lf 3309863) (lf 3309863))) (node (node (lf 4228112411) (lf 98967321215016) (lf 4228112411) (lf 4228112411)) (node (lf 8338874188302428700867) (lf 7822338327135587500096) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806339) (lf 1130496975964553252) (lf 6778806339) (lf 6778806339)) (node (lf 3277151) (lf 114354578309142) (lf 3277151) (lf 3277151)))) (node (node (node (lf 11074117765) (lf 864790088797028359) (lf 936857579513495590) (lf 11074117765)) (node (lf 2751782921) (lf 1008900880973905964) (lf 2751782921) (lf 2751782921)) (node (lf 8117504253868195217548) (lf 1117010363385938006) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023669) (lf 1130514570432561222) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 14630838362) (lf 1695919) (lf 1695919)) (node (lf 3959857203) (lf 112162266251316) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623812) (lf 1103496267042521096) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3482023) (lf 7231862342004387381256) (lf 3482023) (lf 3482023))) (node (node (lf 14496727176) (lf 1116978477548388380) (lf 14496727176) (lf 14496727176)) (node (lf 4362575917) (lf 12214632502) (lf 4362575917) (lf 4362575917)) (node (lf 9224362949183415074970) (lf 104461859536918) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3424565) (lf 7231862344203410636812) (lf 3424565) (lf 3424565))) (node (node (lf 10625612834976808796176) (lf 1080956277062320168) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 116561924366468) (lf 9150548936441364922432) (lf 116561924366468) (lf 116561924366468)) (node (lf 135255904026850) (lf 134702925594662) (lf 135255904026850) (lf 135255904026850)) (node (lf 3441003) (lf 972886377069330454) (lf 3441003) (lf 3441003)))) (node (node (node (lf 756683911430455428) (lf 963870384875814966) (lf 7305793452179133595690) (lf 756683911430455428)) (node (lf 90068884478223274941366282) (lf 8265096202707324796972) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027448523) (lf 1053965465221365856) (lf 14027448523) (lf 14027448523)) (node (lf 2007157) (lf 138004280197194) (lf 2007157) (lf 2007157))) (node (node (lf 14026940553) (lf 16644137080) (lf 14026940553) (lf 14026940553)) (node (lf 134152566751380) (lf 123157382692916) (lf 134152566751380) (lf 134152566751380)) (node (lf 48934106488855) (lf 1130491476795719692) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260687) (lf 7305766411889671651336) (lf 3260687) (lf 3260687))) (node (node (lf 981871590655615114) (lf 116558702215196) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 864796144030826654) (lf 12885426234) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332690001951) (lf 1130491477735243802) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227975) (lf 81366410772500) (lf 3227975) (lf 3227975))) (node (node (lf 1335331) (lf 112161460944936) (lf 1335331) (lf 1335331)) (node (lf 5973352517) (lf 131954281152576) (lf 5973352517) (lf 5973352517)) (node (lf 131407546245323) (lf 138003608223782) (lf 131407546245323) (lf 131407546245323)) (node (lf 3473785) (lf 7453340374375221149722) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335429) (lf 819747500218302504) (lf 7969849211738563002400) (lf 1335429)) (node (lf 55528357404677) (lf 1080956277062664232) (lf 55528357404677) (lf 55528357404677)) (node (lf 120410416439491) (lf 8043744303011894837332) (lf 120410416439491) (lf 120410416439491)) (node (lf 16175194347) (lf 1103489673596534846) (lf 16175194347) (lf 16175194347))) (node (node (lf 6346382602072256233604) (lf 963875882702389312) (lf 1044949475510583358) (lf 6346382602072256233604)) (node (lf 129753983254668) (lf 8264961099116549947444) (lf 129753983254668) (lf 129753983254668)) (node (lf 132505178595533) (lf 134700912828448) (lf 132505178595533) (lf 132505178595533)) (node (lf 136905775456473) (lf 5460866824533992112136) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14295408787) (lf 8633850931400998748188) (lf 14295408787) (lf 14295408787)) (node (lf 135252682399922) (lf 7896071254737473241142) (lf 135252682399922) (lf 135252682399922)) (node (lf 66526963769431) (lf 134705744805900) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178785) (lf 8191327221019652587528) (lf 3178785) (lf 3178785))) (node (node (lf 121506840682637) (lf 8264916056523206393896) (lf 121506840682637) (lf 121506840682637)) (node (lf 4765294659) (lf 123152013983802) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 1103490771094913056) (lf 123710025179345) (lf 123710025179345)) (node (lf 3211601) (lf 8191291198819703324692) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483101701) (lf 11275395112) (lf 882809985133166630) (lf 2483101701)) (node (lf 810742502202318980) (lf 98967589650476) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 121510062301387) (lf 128657088397396) (lf 121510062301387) (lf 121510062301387)) (node (lf 132507124957392) (lf 1103496271069052996) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1187975) (lf 1117009264881107028) (lf 1044953874094030918) (lf 1187975)) (node (lf 4362461225) (lf 7822284277342989189172) (lf 4362461225) (lf 4362461225)) (node (lf 14430150867) (lf 134699301519368) (lf 14430150867) (lf 14430150867)) (node (lf 2007261) (lf 891787497707847688) (lf 2007261) (lf 2007261))) (node (node (lf 10256632915856606773254) (lf 7822239228152575868956) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 34638710399003) (lf 8265105215404137693238) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 134705744871444) (lf 1794139) (lf 1794139)) (node (lf 3244331) (lf 8191020978444014092300) (lf 3244331) (lf 3244331))) (node (node (lf 6375858207) (lf 7822239234749645635624) (lf 6375858207) (lf 6375858207)) (node (lf 5704884293) (lf 112163071557696) (lf 5704884293) (lf 5704884293)) (node (lf 1859747) (lf 1130512369127571492) (lf 1859747) (lf 1859747)) (node (lf 3440993) (lf 909820588183601174) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221798021) (lf 1008905281637974068) (lf 972888576092618790) (lf 13221798021)) (node (lf 335881) (lf 11543199788) (lf 335881) (lf 335881)) (node (lf 8707854109071898083468) (lf 9150666042126304673878) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007219) (lf 1130522267014070342) (lf 2007219) (lf 2007219))) (node (node (lf 139277) (lf 15033524320) (lf 139277) (lf 139277)) (node (lf 12148170915) (lf 9150539922645040398388) (lf 12148170915) (lf 12148170915)) (node (lf 121510599237829) (lf 1103503963624030216) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211529) (lf 891787497707978760) (lf 3211529) (lf 3211529))) (node (node (lf 32437673631771) (lf 7896071240443822080028) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094009373) (lf 9150666024534118629430) (lf 4094009373) (lf 4094009373)) (node (lf 14832853197) (lf 138001997414422) (lf 14832853197) (lf 14832853197)) (node (lf 3227961) (lf 909804095509151756) (lf 3227961) (lf 3227961))) (node (node (lf 10805829789) (lf 7822284270745919422504) (lf 10805829789) (lf 10805829789)) (node (lf 12027664488512300269574) (lf 8634058116775067467840) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135255903977670) (lf 138001863180326) (lf 135255903977670) (lf 135255903977670)) (node (lf 3342703) (lf 127556905418774) (lf 3342703) (lf 3342703)))) (node (node (node (lf 614411) (lf 1116992772206690358) (lf 7674737340853250474026) (lf 614411)) (node (lf 783720904639398026) (lf 9150566939844758159404) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 9150639026026098540640) (lf 13893198023) (lf 13893198023)) (node (lf 958517) (lf 1130525566220091472) (lf 958517) (lf 958517))) (node (node (lf 1543675923) (lf 756690503197851676) (lf 1543675923) (lf 1543675923)) (node (lf 3691405335) (lf 128654940913716) (lf 3691405335) (lf 3691405335)) (node (lf 119311441748167) (lf 137998104838156) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195157) (lf 7305793433487435923464) (lf 3195157) (lf 3195157))) (node (node (lf 18143888236565) (lf 119857237147676) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144030826654) (lf 112156897542202) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025162911) (lf 1103489671180615706) (lf 123710025162911) (lf 123710025162911)) (node (lf 3408201) (lf 7010456383720266088468) (lf 3408201) (lf 3408201))) (node (node (lf 3422871587) (lf 8634031081983163662376) (lf 3422871587) (lf 3422871587)) (node (lf 1477229061658427460) (lf 963882477154910284) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 9224444023324234498218) (lf 138004682096678) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3375485) (lf 7674728324857902694426) (lf 3375485) (lf 3375485)))))))
set_option maxRecDepth 524288 in
private def p36231 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbf41204853a38e02a414482931c3601f41518853035607340e28e9b1aea36c48bc806501d202ec37a86cb0e6637fc1299183233f1b3c1c182fd06f146668cf872e847f1acc8be91831d0a45e411f4853a38e02a41498e1b1bfe07f48cc885302fa46cc6c882a322db019c6ba916d060a06d48d351cf836a04fa429c37b10a5461e0cb91b290a7471c054918719d2039403182931c360a8c1448379070637fc12f81fd05921d1c362872f10a609028d7c03d00e1461e8c38db10d6619ac3308dff06f60de41c080d703ce053c0f98d751d2616241828e9b0a1a13d44a05187a38e02a41498e1b0546461c0748dff03fa46bc17e91b8a35f07448d751cd87220b228e5c2c9225209028e4c7fb0e5d471e05491c58d721ac414d829f010a0adc8c940b381521ae435880bd018602cc14d91c1853e464e102828681670304061837d01e20e6a054d1971c3602cc8da828d1a4203c48cb8e1b236a02cc1468d2101020a2c6e98057013e065c6c8817d0166465c70d91b5051a3484040828b1ba6015c04f819b1a8a028c151807d0d6604040548d7500ca06d48e0813f0e0e1b2c37a80bb238a45e473c8e9b08c6464a8e2c6b30d6244bc22184411cd6394c1f58e84a3871ff437940a9a36a1acc0768e8521e23a6c6ba8571015602a48da81c50166465c70d807d0d661ac4335866122da470409f87050d921c440b4816b04e2150c73c912f1cd6144c27c8c5ca3830c146ff51bf8d8a1c7c0ec51bd80fa0a8c1c891bb81d246da8dcc06704a60e4412081d70e5e1fec38f51b783ae02ec8bf871ea36b0dec8d751b38d6646c60418176a35f0e6c1bc51758cda198418d9174a35b1b1436e8070a35707248b451a980ce09548d3c13f0482469638487db0e69468e09f807123431c0c8cfc7fb0db946763fe86fea3370c6c1c040b3816646661298dfe90a310b420540b390a202cc1b98dff149a214e1828d7490a30dec1bc484f901a1fa2059c383232e386c52f86b1151609cc42780b300fa21440e681c51d3636c48bc80e9230521461c191971c36297c3588a8b04e6213c03e80b322fa3a1442988510d6619ac330839b21e203e474d80d908f239ac6ba851309f229f28cbc6b1230b02148c25195888210a28b6c0fd020645b28c9d0f11d0944560439114a323019409f518f85de011c111518d8da61cda3eac8030fa9462e39b918981761b4c37c5185856e0a0a48dc1e90b1108fe8788e9a816702cc8c48d90846f08dc00f823e8167461c6d881ab015e02ac54386b3010605dc0bd819502fa065c00e803101fa35146908043011a1ba437586c90d961d2438080b3049608e46e9821b022d02ce0d580b5015602cc1be838305911b3e0fe8240816706ac05a80b30d66032406b82b7230a37fc70d8e9b03fa16342c484f112360de417e82410e6a1b3c38491891b2205ec07e81431ae946260da8d74923706ac05a80af01561acc1c19189059236443a381ad0d8a36c439d81ed04ea05940af891aa3131acc0bb81ed1b62461e0d78d74a30b06f46ba51838592460605d874722ff1fec378517d8d661ac407682c90e8e1b1437880bb08c611948bb517b80aa027a8bcc6b30d6211c423691779cd644bc73c5175819a033c1c0517381821f9606183808daf1b5c3f2517181860e6c1be516f80a643ca8b6d1691b2145ae0778076a2d31acc8b3c08302f50dee336866106350de61bd80d306f145960f9839a8a5b1a0c29686a4a27315b489c51638a72451236cc6d90ff1458634186c2a1d701d40ac480182c6063a36ac6d5100243aa8afc69d0cf245768a687f0a2b707940d4475590061d528acc12722a71a148a946db8db6455e3ff86b6a2ab453c2cc515385ba0bda8a5c1cd22960df28a8c6912289453e3de914d8daa200435b46a18d021a828a5c0d70b15446e34184bf0a5e15ac09484e88eaf1adc88d8756a293157c36151478d1e14d48a2c6810d49450e253863c8f4f1fd43d35141821219d289fc0f9073544f634085e10d1a1a8a3d8c80d0f611a862f086a08f5f20343d7513b8fea1d5a89cc1eb0126069289bc2b704fd44d634e8599096b1fcc3fa87be895712ac06284b4a26719f428c84b909ad44c60428205056e0a02288c3ad0a2144be043847f075a10aa896c68505e944ae16691298e5e449e3fd8746a24b1de4891c7db0e11448606580d1006d447e33d85cb223b1adc3e5911b8fea201288cc207041219d288bc06d08fe0fa288ac4810855444e24480d8a223159422d510f8cc619bc286510d88f6442e0e385848937118c24d51098a7e43c487751078aca117a882c6110d851a9e34086a6a207168c23d84b2a2031ac45d750ff8bd21a3435250fd80d6098403b50fb823a08ac01b4511810e11fc212450b8a22199428550f98b4a1b0a87bc47b096603042c450ef99aa150c6704587810e0e9c87745838b0e03542c150f588f212ca879c06b01ee01da878c1c70b4611ec2c450ef887a11dc21250ed88f20fa2875c6790d6d43a62b686c2a1cf151c35b87b121cb20343ff50e385720a0a870c7f10f93200c3e450df8c2243762b286c2a1b719cc332831aa1b319cc33281c90631152e35684050a95435e26184c5006d186630b8619017543563568573097a151a869c5210a522f3a868c5210a522cfa867cbd70a3a2f9a34ec6790d39433624a84991815) (ReplayFast.packedGroup 6 0xaec92a52798cd21984358862d0bc6176a93bc47d01b149d615182a51ba949ce1f98e0ca4e312242c4526f88e211b4365526d84b636d2935c0ef244d46ae08291aaa2f70304063917aa34f03a467b512b85760a9403386b103fa469c230862d0c5e44ac90c52699b4606bc6b152679b2e06bc6a952658176470c39e4db78ff61cea67dcdb719f63402931c59f0a1d4986239846f08d211840358bab1a1e01348b5525f8d661ac4704912f1c0d474635881fd234e4744514525d810a0adc3588283050e0a240fb91a6a4b71acc3588429175610b492bc03b011d492e0338246a41747ac36752098fda1cca901c13f1aa5480607280df195547d61268255197936de147828d1b6d479639191e18fda1b828d7c06704aa46ba8efc5ef1bd5476e35986b108de11cc365cdeb225e378a364c065017647b40a346c58d661b12004c0a904961b2c36480091bd51b1627884f90b1a37da004c6b10d6644bc6f184731a9e019492582a90cda198418d91b506f20714929838301ae0adc9058dd5001201f467f80bb232a1bc46f786c50c62342e3a382d08d931acc35886690cc2342c3644b5981da02ea364d1b524a60adc330866d06360de41c1917300ce1b2436580a90552092c35c8d6316b20c140fe82410e5e1b143a38e7723b6039406f8cd51a1e098414c925ca3b70aa416482711631475640687648d9319b433086c906360de2364c6c90d961acc35886690cc2342c5ac519f81aa0e025acd2571c111b2636580a90552092c336866100fa0c6c8da917324a603248848d631bd601940fe83050d9e1cc4364873d04ee0a24145828d1b862d6468751098cc219a435886b31a1744bc2ef4bab8d661ac4043912f0852342c2208e5a968f03a40728cb8951707f403382770e761cf436286c90e8e1cc48cf82c88d974824054846f049619b4330831b236a0de48b992530706032415b86cb1aa62a2c0048cf3168e0a241458d4b16b3015c8ea4b478bde0aa4125923a951702a48da9253056e1b2c6a985ef038a1ac45a39187238a2a2c6794b47815602a48da9253056e1b2c6a985ef241211bc03f82a904961ae43598d4723ca43c431e8b471acd1b2e8da9253056e0714330866d06360de490480a90d721acc35886cb036a0c148fa91df23ca17bc878863d1b1218c45ac4b478c622eaa365d1b524a60adc330866d06360de41c181c503a2482403380a908de100c03f82a904961acc35883052402496c8ed8cc50bde00243678b4719561ccc8c386cb196a1bd488491e10175476e8da9253056e1984336831b06f20e0c8b9846f04961ae43588261053249740a491db0bde00245248cfb851633ea8edd2031b6e476c696525d83ce489a92dd2590bde385a92cc6b116b94826054846f00fe0aa4125866d0cc2353c92b8dd50bde0c6c8da837922e60714929838301ae49649059209198209846fd520980ca039405d918324121bc41448cff0d8a477436e91af1a55482e35981b5037a35e46fb920b236549666ea86b90d6219b432c82991b6a098c17a828b14760bbc0a48d2aa4af0adc92ad1b524a719b433081c5233549468fc8090a49f1ff4374524da3020b32925c0ed01be37bc8ca8cfea48b0fcc6f74a8b851a2a2a5d5c1fd00ce1acc3588c6d175649140b286c501761d1c37a82d10d960e0c399837924930bf436752478d6603a40768d9521e237ba872c6550d6e43943f452458de21cec05d816504f544268848cb8909f195442787c6a487150c6375241a23a171a402c8050d6d48fe079923d80ae027a91dc07d00ce07f490c82770e6248e63fe873ca3d747ac399523783da0e6a91ac067243148ce1e0911ea46343c41cd522f9bd6335490c80e5225548b60d681810176023c915c6f10ff61b9a914c0df051e0b32913c081009a027a8cac4772329489623784731cad488e36592218dea02ea90fc7ed0eed487603380691bc5486e0fb8286a43307f4121521787460f7a8cac0810d661ac48ca5215a42609028f3d1e70e69484e39a810323cd48461d184f907bd483e0188286a41b0adc143520b83da1622904c065240f00ec06e917e801301f414680df001148168978e62a3d301948f4520381fa040c8d58d7aa4030194072825f01761bc437a86c50d961b7438391ff80e2000c09f51fd80a243f2167c0ed08d20b3a8fdc08d059247e637491f78ffa1d228fac1e7236547ce043847701b147a68f480baa3e31fb438351ef81d20e448c151ed8e0e47ae3f686f4a3d31bdc8f3d123027d0b3e05d86310df20b3c369c6d30e9d47968f28d8f037a351a8f2c1b5037235ba004c2a90d661ac416491830e8e002403280690d8a354c6af873b225e09dc2f78d62a3c701ec03e8d7aa3c303b40728cd8a3bf35ec0da8d52a3bb02040cd917aa3b701941778335027e1d6c8ecc7fb0e05475e032803f01c645fe03880bb22fe1b728eac1e7013d474e0f3839aa3a309c44ed485386f202ce1c081c5073502a64298dd31bfe093c4298dd31bfe07e403380a905121ae405980ab016a06ac14c82b707020df48e3c2fd0706472a8b6d129059102ce4298dd31bfe07e48e3808101520a2435c86b1054a0a6415b8287006246ac6c8807b0166469c0748db1038a45b2059c2b70d62471c0408287004e02cc230917901b2073474d51a7854a019c05d91830dea0e0c36583790e66)) (q (ReplayFast.packedGroup 6 0x35406085971c560fec256844b1c414ad635987130e221fb43fe87070e4205040ec84f10b1e160a946c383057e0bf41bc83658606376a15fc0e310e606ac031836524b635e403d92b10e061c243fd87db0dba1bdc94680bb057e09766da803f04ba01c215fc0e30182031c03182bf00e200e401d8cff013e0a4c93a528da4de37dc0e6838b1bb54916071924486cb0d9492dc0e30356491612a82a523450d9635d81d110e606940be80e30356018c35986b11af201ec08192b10e121c1c3ed87ed0dee1c4c0b4816b06ca37ac8979195248a378a1b2c07b035619b433085431bee073418f8ddb0ffe0d9420380ba90e706ac06a80d3018e1acc35881c90396070c439925b25c2376c6fb8d9525b6375494a8287051200c401a8179085605f46f5807f07164b7494681d7254a1c9495a87db1a561bb4943808d19fd4b9667b92871a514b8e2158e63074e0fbc72552e1a4b6072c0e492e1060638d2970c873038607240d580d501a6031c03186b30d624a346ed8d9524de4b6c6ea9295050e0a2401a8205085636d46f5807f07160a9c12d9182a5b721cc937925b0392376c946815d0e9206ac031807d055a02ec37a87ed0eee4b6c6f585ef1bfe484496fcde30ba237ea96ec03b007a33fc9438d2aa5b721cc06a80c70d661ac4897842b1bc60e9c1f78ddea4df1acc358926ea5b30ad470d52d787160b42967c3031c4d496e6a7887383924b3c6ac82b103863524071925b0cda198418f815d0e92018c1cc8255071621cc96552cf838601bc5a3825524b606ac96782b12345486e06980c70d621b3c120921b1b2d468e03191ff0f721cdc1208011000a468a8ffc0630dca1c2c8ff52d5a3ce1b3a8bcc47522f147ae8f58246a59f496c0e4866d0cc20c7c0e181cb00c61acc9448d991c6a038c03886e30fb64b3c5a552d38d662d2a968cda3225e3682967c7250e1206ac06380630d6604fc0a280fd0ae605e40be81d8a59b02ec1b786f70fb61db292dd2cd04aa496a966c15d0e92070c0e480631a92356407182b1073209541c588b12597070c6a481c91ab20e2c0e58d6f259206ac8c18289252a354c1388b76a5931acc358846d08e2358c8978d5ea4b7070c0e48063061e4a246cc80e300e21b7436f87fb0ffa1bc438186e9054a07240e18d9901c6072c71a81ab00c61acc358925b1a5e03fc0a084f91c4a44bc713807f258f11b405d525b8392070c6cc80e3039638d40d580d5018e018c3599287020a34140bc807902fa02ec236846708e2496c71352c58e6a0922961c103036a01f41a2830f02d24ac48f88712a387005c05d91c30d8d4b0637c8275257f1ee43a152bd9b220d1470d52bb84764ae6102829aa56f1dc43be522ba45602ea37fc6ff022d4a3607180dd1b2a4a3467f52b581fe353a8f2d1e503ad4ace8f086eaa563040c09f52af868a09d2956c4bd0ae61522955c57318f94aa603e82749097212c05d52a78d720a7a952c06301c606bc0eb813f254747c4391474984be1d2294cc59f25230fcc6c4528f87e6361292cc7b90ddd49560f985b094931ee436848ef803a01340d4817890971f6c37b46d98db21eaa3f9c7f324b11ece40187b28fe71d2435887f3065632523f9c6b111de1acc63787490cb219b433083230d4a2bfc29a853b05ee31742c18c81023a049c2b981791b1d1e963fa87f28ecb1be405d47498d6205dc514437b90061e920bbc6b30d620dec92a884b0eca4a3c6ac80650e9236640d7817701a603540e58e352522380414380351bb610ac1528e2700fe11b48f74177a51e1d246cc884b0d761acc0bd8177006204140d48a4925314a7635c86b101b218b407985e30c814a667009291854648ec6ed4a499ab206bc03286b30d624a54143809d01ae0a8415c84291c72389c03f846f23dd1d26425928f2522356403286b30d62070c0bd8177230e00c4019810502fa3414697807901be010c04686e90ffa1bcc3a48a49050e035c15082b908560b3471c8e270c6211bc71580bb21e206f471a4a498cb219b433086b90d620a6c536831905ee29241908a3aa5231acc35883830732070c0bd8177230e00c4082817d1a0a34bc03c80df0086023437487fd0e920b2415082a3224f0a1c70047ff87061ffc880473b8e76449c164527f8d6249fa945c66d0cc20c5a93fc7ff16e11d9692a83950ec9212e35c86b1010a020414d884a8ecb49546be86b10eca49546be866d0cc2327618b87fe90a7019c35886cf0482486c6bd47ff8d6249641b18bf286f70dec8804765870e2dc21bdc66d0cc2214c1bd831b25310dee1bd8765101a1ffc1a88c9d24fd214e945929110a64a7417e929925430c146ac529f9c4e11bc71c529581061ac494a529d85fa4a646ed529b8516380294cd283252f07241c04853a52235f417e928310a54a5614282830062034c8b4529383ee0a121bdc37b25230d84947c6b1072a0e1c5f9528d8386461a945c66d0cc21ac418c8b5c86f70d4435486b106920b641bd8b5ca50f020c3599286a513020c359803b007a34146979287820a06640bc528583ce06a2941c2bb00114a0607891dc8db71b6c3b2527f8d521ada93ec6b1057611f431b862c8dff1bfc3fe86dea2e349548b889a2a2eb35ec2f78d86a2e349548ba825304b2097c6da8cc100a201dc06080f522e143be8778cb4a4f7094c6fb52558012) (q (ReplayFast.packedGroup 6 0xbf41c192a524a6368a979c5430d661ac41a292ff004e008c01480cf01a20a1c979531980f6073c35c86b1068a385404282b905064c541438df71cea07dc10282b11b9a094498d8e7f08fa4c6298dc06301ce118c8c55311894e036297fc54302ca01ec0e786b90d620d1498892ff010a0ae4141828703ee081498a8e57262611e498cc0d9262f03cc14f5315810a1ac415c8287006a1acc241842aa627018c7378deb1b86039c23382b104a2462a988c3450a86058c0b2807b039e018c35986b107b211c4916930d091603e423e930f1c124c24043842901ba00ec06c842d011e0a84915530d8a86073c35d86b30d721ac49858087090610a421583a708be03c41f980d905723832916c47107b2150c03d80630d661ac4986848b08fa4c3c7048d972612021c21480e3007610b4153922ca61f11f433486610d620ae431686370bb54c362a186bb0d661ae4358930b010e120c214842b006a0e9c22f808907e64c2415c8286a6170fcc73752e99c6a38ac682854325d14c2670a8d011c1a150c8ca8e08a60f1acc982c34517391bee37d80baa5e30d1435892f0a60735bc2a18d62a5fb35d42378d62a5b34b6497e51778d661ac48bb53018d661ac47128e35225e150c71352ffa4be150c70a52fd9c020abc71c52fb89f2050297cc06302814bde33585710cc20f6428986b3173a2e442a184f91ac545d63a491751b214b6615692d8a5eb13c40818140a5e710ac70452f18bde2eba977c2ad068a004c00a816f081209ea189c34516ed0c36189830d21c94bb6358861717e548969128e6b08d639e294dc181071625aa370c063007e096c03886e10fda1d2c16692d725354bae37880baa5d3465471352e787160d1452752d385460a9c70052d18176493437887fb0e8e4b5c700828b1b714b3606980c70d6207dc0fe92d2a35b46b437852c98d661ac423684711c4e44bc712525ba4b60acc15a8ddaa4b737fc1588e38a42b0fbc7295205a40a39d28bdc38b17c521ce1d383ef1b01186670183ef24bd073e0e788731a8e18646b780c70d62034c90a8d53050e353c1028d4b04a24b248bd807b0356018c07282a52317462c1215215839e18646b792c91a9e45ec4398d4700f606ac03182ab04aa090c39b87b90df2484e07280ba8c33073c6a78255039e07346ac81c71a920e240e78d4f22f607346ac82b100c61864121517b81a6031c35881f703fa0a1c6a9461980c6073c0e68d5910e6351c6a781c71a92038c03d82b10cda198418f81ab01aa034c35887370e5e1ee43fd86f90e8e0e64168927f0c5e18643168d749aef0a241644853835648521b2c6b30d6211bc23992d0839f073c1b2925b1aee0c3c336866106c20c7c12b88530562018c07292e7242645ec9668e9aa2f70c3c12b917b10a54b3603d82b1259a38541a28b18a59b06ac06a80d3018e1acc3588287050600d4144842b230611bc73a521380c60ac4187825701ca4b9c429807b10e606ac06980c724262c64974847525994ba6358823f257a0a2414152e781aa034c358862d0c5e4b6e96d824690a70ac443981ab01a6031c42992158e661fb43b5836e9aef0d9412b88731aee35f490a8364a5c30a9406a80d30d6218b4317824325b744a41684d7781a6073c1b2925304ae0a944398d77060a484a969c2871b2d496e0e7887301a6496c9698d7d24a635da969c36504ae496c1c1836525a6485618292148fd7200c3f58654a42b449c0d58063054a4852969c365039e034c929837905fa0a94909c0630356484c90d52b59c6a494c6d6525b86ca06ac158830f24b3095407291a2a4af023492c8736a2f70c3c15881ab00c6071c95887090fb61cd412a921a86cb073c43980d501a6031c359866d0cc21ac43358d791b2a494c0e3831f1bb637dc1b28d2b0a8637ac897842b1bc6144c01a84f9050e37541a28b909a571acc969836317391bb63598be286cb073c6ca80d324a6376c4398d7906ca37541a281e116ed0d960e78d95038e37dc06992531bb619b4330831f10e635e406a80c70d661ac41438035085637ac2a183031695073e0e781d123690afe0318251007e01c20e7c1cf06ca496a0e7c36503a221cc0e782bf01c606ac0318d791bb6040c95886ed254a1c1c67f817d02fe1fb4695876b22f6495c6ea82ad251b0d141b44365860a0d9292bc28900c60a4c6da82a704b600fc16480711c4347843a546ed90e635e403d82bf01c606ac06980c700c61ac40c081d71c421c941a287db1baa1bb4141828900760232710c10300f64ad40b442bf87060afc17e8379251a0c3c96d8e20a24f034c06386b103ee07f48934e2183a221cc0e786b325c238ac92b8e2107de0fec7128e330a02167c2c152e187e60ff49748e250a0238ca92bc8731afa040c03d81d1039e038c0d580d50182018c97081410e061fec373871f25ce07642c784ad085a112c92b8d04a5cf0304063817f030234bc682805508960282970c0d5019a1acc27885830b3e38cc27b92e11c494b6e43982fd06f20c3c6be810303a2073c07181ab01aa033403186b302fa4b6c0ec87230fda1c1c0a084f10b064ba4715859f1c6613dc1fd92e6a5d3035406683f307f24b9e7128e2125c30e941f452db8d76074443981a505fa0de418781cf01aa0304359858f0b064b6c71985011c4a0fbc1f98e211c56112c25652db8b1e) (ReplayFast.packedGroup 6 0x37ba12ec0850de21fec36e80630d620a1c102825ca4470e8c042806301761bd43f68777039e1acc35883df09e2163406b828703ee48aa90ac2b500f606dc03180bb0dea1fb43bb81cf0d6638246ea92151c0e12148d68d52a42b073c03186b307460f7c1f984f11c1a484e23d858c9d27008c18883610d6619b433086b11cf237fc7498463080e3a1418f8d7521e21ffc081830f1b622c540b192a49d2737fc1b0925b036e01ec0e786b31d2639ac2428d75235b1634081830f09e21b22749c1cf0d660fd41f98e931d0a11ec2cf85888623073c24481b7054e0c447258ca71baa354c880c2551d2f0c3c8d14e4b9c72395c7038463261e396a71cc3d908d61194704930f1cdd0c460e781b700f6018c05d86f50fda1ddc399831106e2373635984890b1a13c40db807b194e37541288d52994f1ae435882b90c5a1744370864086e3018c3588de31c0e021415c828704aa0db60fb824286231acc0e784890b1a13c40319217055d0c2e706859f1c210abe1ec8e09261e4c2a128c10302cf0c3c364402382ce008c35886b3225e398c1f783f31c96161c73f402381ca008c0b38e9b1cea0abc71a82511c2a17bc6fb80230d62002412a8a2884a3073c03186b1010a0adc8cb8df7050e0e041be8289056607dc10282fd0706373412891ca855f059c6fb80231d3611bc03d81b700c60ad405d86f70fb61db42a28ca70d520954157837106da4404188830b070a17b487242af80f606dc15a82ae994b021415a86b1249a0a2414281f7231518660548e388a8348547354343807602420b3c0230cc21ac43598167225e19a42ef41678a86008c8bc81b900f6059c1a18e090a82389c94180e51ced15062a183431c12059c150802322f206e403d8063068a039405d86f70fb61db474b434382ce0a84011854322f206e403d8063056e389c6f580e501761bdc3ed876d06860c041b84343804645e403d81b902ce0a84031854301ca37ac12a82b71c4e32942a086a9055f0d0c19f820181761bd43f687332316091c100831121c9059e01185431cf2059c70482af22f206e403d80632426008c2a181671c1206e40e780630dea1fb438386190dee1f6c3b68e79055e06e41a28e97870e0db20b3c0230a8639e48bc81b900f603940b34e779bd609548e846198c32389a0b3c0630d6202140b3461987020bf430c4e67860237aa0b3c2871bd608141598dc30176094401f91ac80471acc35881670046021c897848325c5377e04384830d661ac4215802925d218b2011c167004601ec73a8ddf05420aec15c8df71c6a385407281fd04aa06dc73384072201399e031918a9bbf377c23e81670d6218b431b8e969bbf059c6ef8e7e9c9f095416891290d9d377e0b383f31cc6174474b4619a5624c0a0b3c07b0d661ac40dc854302ce032406b82a105760ae473b86191c024c047138429087a03946ef46199cee059c15c82a101ae03242a181b9004601ec35986b1256a44bc214843d0c32039491186371cce0fbc727522380c6377c6f1825525a1377e03184712446018c39983ef1bbe4bde0fe8255048518662a18618a56b0ae415080631c1237ac12a92b525a307f412187330fda2ecc39f876b04ea0b141b64e7782ce0aec73b930107e638aa73bc1670542035c0648543037201ec35986b11cee4b44897842b074e4bdc1f992ff87f238f297bd30d1cb54b460318e6f1bd6039c233929d83fa48ae12a918a9cef059c15c80cf0a8648aa0b3c543039e1ac40b3847d0c5a18dc73b92738d661ac497f416782ce073c35d86b30d721ac493992d125ee021c8978429085600d40148021074e036422f8095253a08e498e83f3261b0fbc72152f782ce49cc2a181b91c4e4c0c08191a9839e0e0417e82a31bd607f48d452d18046150c243848325ee395a939c543037201ec968931524e54b467138e6f1c12039c2338deb04aa49720b3c543039e1acc358816708fa18b496892ff810e10ac01492e8a5a311f4358862d256b18dc73b46e18d620214143802725a1059e1b081cf0d761acc35c86b102ce09b415692ff010e44bc2418429085618b401a802900420e9c31780d908be036c0788095253a08e495a8dbf0dc2368297fc167055a150c0dc807b00c64c0c73780e708ce02ec37a87ed0e6637ac187922d83fa09220b3c543037201ec35986b102ce48b40438483005210aa979c28d25cd4ba635986b1010e4c4421452d18d721ac40428283050e03641029316a56b06e403d806308e20fcc6e38def1b4e0944968522d8a8606e403d8167262a48ae92f930d2459059e3588e09010a0a1c0fb82052625008e0b2816302ce48ac01180cf05764c6471a40239ade073c0118e3507020df417e8383254a4ad2011c6b1068a4c6470a802700460a1a915c16302ca01ec03192f325fe122c98f82a105760ae49748e012592037401d828d2456023298fd2ff08fa073c35986b10c5a4c7c04384290856129c01480d8a63f4bfc23e86b10c5a18dc2a18e76a5ff4bcc35d86b30d721ac497f8087090610a421583a708be022498f82bb25d20fcc980531f8d721ac497f80870d66120c21486bb08560e9c22f8021005200d498a912f25e6150c0e780d9012a4a7411c9273263a0fcc6e3931b1c554c769808dbf26370a2c8b85273a4e6497a97fd2f30a86059c0b181cf2606389c15d838106fa)))) (q (q (ReplayFast.packedGroup 6 0x1ccc01182552306090417e8d2a973301ec03180bb0de61ff43c4873d0e22122c35c86cb0c7a0fcc011815d0d664b8c8bb8e1b257a4bbc5cc84950815398e9718e6a8d970fcc24586cb039e398c7219275054a329c6f14e63839e0aec1c082fd00f6018c24484871bc6398c12a82a50372497405d920b1c0d1b2e36581b725fb06d46ac46cb87e64bf403d81cf0d9638946ed8ca7054a0e1470046cb80461acc982848b0d721b2c320807b00c60fcc15380bb0dea1fb439992fd06e217447034371839e329c1b846cb80f6018c1f982a701761bcc3fe87890e22008c35986b126020d140b78b990026004424a830b08161b2a980c3f325fa1ac431682b900f6018c05d86f50fda1ccc1b885d11c2d4bf603d80630912121c9128de31c4a0ac412a80bb0dea1fb43998de300c648641b852f58c324b8e31892e2a5d318c463952e38d6631ca508c63104be284296dc0d701961ac4143828303ee0a248e552b5a56a4c1c968ce2b08f2389295ace0d08f2381a939c47d090e396a928c48908fa39fa918d2a303b948ae3598b9ca44b06dc0dc8e34a3d7008c9834e5fa3d602ea723c2ab0d9d38f63598461039e16249128e5b0b0e167c71e83fb1cbd1dd63ba8dbf8ffa1e22214c0870851275e35986b108ce118c902436d860209220ffc1b7004601ec00983a302de0d14157402381ca275c1b686b3004636fc0ff8e4721e246d28e8c71f03b9391e30a800900f61acc3588def1cb6359c12a912f036a39bc23791d124ba38320ffcdbf0c2a0db40ff86b30d623894915912f253d36fe4eb836d004636fc0ff86191c8e488c6f782a51c85488e30c82bb039e0df435992309c8f008c0ff8dbf0d66073c2c6858913ae0db42c784f100f61ac46ed8e250ea244bc6539275035a389c6ac8e012446101c08181fd25f21c0c38487fb0fb61c7c3a081d902c609ea719c5330a1d275e245836d0d66008c0e78dbf0b1216340ff86bb0d7238cc30c8469245618f415480091c8e14042d89253056e18c492881b502ca353c12a89d6a4a311a403d806301761bd43f6870704020ff412a91d11c21391e24586b90c7a391a915d25b2447008c35981cf1b7e163427881ff00f6018c6ac8103036a485605d91ed028138ce245836d1b7e1ae43588e33054218b432085d1054a378a719cdbf09160db47198e43839e018c35c86b105760df41c0862d07060bf431786410ba2378c12a92da9c670db401186b3039e36fc2c681ff1c4a14041fe8e3286db0f64334866106da177a3a8c6b324290db61f983d90d66008c0e78dbf0b1207fc358877d0ea211ac1fa83ef06da488c043842b05760e9c31692731c851df633486610d620a8431685db0c6e0a946f7475187e60f6401186b3039e36fc2c684f10b1207fc03186690cc21ac41fa922305760df431683830c5e176c31b922b1bde0f7c12a877d05a21dc43a8522b873a0e8c7498e6ea44738ac2cf8e32a42b38ac8788d98a35b14cc2d84e938d661ac4739c0870855391e3188de304aa28b26dfc0230912121415f41ff81ca07fa64dc5ef16291ffe1ec82bf8cd219842ef41ff83fe0d1415f87ff010e1acc3588023090210ac1d3912f1c7a09b40ae86bb0d720fe45d58e5b01120a34878829b1b4206940c089128fff326c01182bf08ca021c35986b1090210ac1d381cf0ffe162264dc6b30046073c15f84810b12021c358842b074e10a4216912f03fe0ab40db807b00c602ec37887fb0dce326c71e804107f22eac146809099370fcc3ffc3f507de391c2cf8e42857f07fc1a282bf1ac60d8433686611bd60c7c1878b18857f008c0ff82bf068a101c35981cf08c216241b0866d0cc21ac418f87ff16e207cc1cc454187162dc215fc2bf004607fc156807b036e018c05d86f50fda1c1c100838583fa0c2e031922a84a306dc03d8250857f07fc01181cf0d660afc978830b0b120db61fa83f31ce6167c737430b83fe0afc978802308f64c2a15fc1ff055a01ec0db806301761bd43f68733057e37ac12a83010d9d0afe0ff82ad00f606dc03180bb0dea1fb43bb86f30ffa1cf4388802325de0fcc0e780630d660ad42c684f107bd0ad623d84891d0907fe0db802300f61acc35881ff0806021c8978481085210ac2168035074e0ad412e9315050a0a2415f91771bc638f4234825500822eac9289222857f1ac4359912f08e6150215ac6b3039e12042c684f1010e1ac421583a7073a44bc1b0806304ba4c5492d80bb0dea1fb43bb8541056a0afc6f142b580c60f7a12ec4810806097492f41ff836e008c35983111d2607fc234846f1cde4bf487891db061e49146d1425d839e1acc2c483f507e60c2a0ffce93056a01ec0db806301761bd43f687070046073c359921504ba08040ff8e57090a46b46b141ff804606dc15a807b00c602ec37a87ed0e0e08042a281fe8403073c03186b31bc612146a792f50b1907fe04282b500c602ec37a87ed0e661bc43fd87470d521ac412a836d050a0a2416483852316091c0ff830f193608021b6c6f50fda1ccc031836c857f021437887fb0e8e1b74358825524460a241428205057e36fa911c2b50d660b24166838b0c6236848788e5a84bb0ad403d81b700c602ec37a87ed0e661bc43fd86dd04ba37ac12a82431be70014038425d80f6018c05d81cf0d66488c12e80d70b120fd41f98df30b3e) (ReplayFast.packedGroup 6 0x1fb436e86c70e0e1ccc5cc8bab1a9e1b140a04bab8d66020c0e7817b020a03f403181fd002e00f46928255061e1b3a5ccc6b30106073c0bd81051a5a46bc6ea4b978d66020c0e7817b004a00c41ec86690cc21ac4335862d24f2036414385db01b618dc5cb858d1c6616225cbc2a707b2198433580b90a262e5c6f58d631cea095427c830f13812e5e031807f08d60fcc706929d1bdd275e0ff80231b0e008c0e786b313ae16241fa92991b19275e0118d7904aa275c15c8d7b03fa11ac03f82a701ca018c05c918a93af0f6401186690cc21ac431685db0c6e4a420ffc1cf00c61acc35880cb01ae1184244848701ca02e44eb817b0062041414392d303fe395c69a807f01761bc43fd86dd235e378a0ffc0d70d62032c35981cf13ae05ec0188287020a03f424480b908fa03942308063054e07fc03e80bb0de21fec36e83f3141f03946f791af1a71275e01189d188fa121c9478d888403018c6ba8e1b1bfe06ec18781fd04021c243ed92c491b31acc04181cf02f603f4011874900c601fc23785ef1baa354c187813f0e121f6c37b80bb01c603746cb91871a011ede01191748d9701f436443859aa64a946cb420180c635d41008dfe83ff118406b80cb00c607fc6ea8d5300fe0c3c05d91ed240509762f78d5284030c3c09f41bf8046073c35986b11afa380404181be83ff008c0e786b30d62361c70481bfa41e05ea05cc1bb037e35ba011c0e5004607fc12e80b9015200248ed8255070902e612e81ff08c21b2c0e786b10c2a0aec1be83810c5a0e0c17e862f04021edc1b080b9244621449378df690a3018c72747b78d9607fc12e82010d62118415d862d016e008c03d86b30d7219046f785e304aa44ac4e88271141d080615d861506c2073c15782011bbe382423692231c291e261c58b6a84bb09740ff80b7017211840e780630d661e249648ddb1c6a09542c684f11ab2040c97c87090fb61cd490c478980461bb69458395062334ac376425d83fe1b2c01186b30d6209748bc83110dc211cc237878921e238f41cc8365225e15ec71347898d661ac490246e18d66186474d90f1073236c42bdc38b0dd90c460ff91790d961acc3588e851cfe11cc2378e3d225e39ba12ec1ff039e0abc700825d24be100c23683111c2909762388e3904ba3852157c461262a329c72541ff804607fc157800904be0e163598a1286e3018c12a92da8403383415b8200855f07fc36582af1bde49f46fd42af855e0a8c0e781ff05760e0417e837d07061b2c03d80630d62095436787370e5e1ee43fd86f90e8e02ec16881b90c5e494431642af839e07fc15d86cb040211f493e8b991c2d08060e7838105fa0df41c180630d6238340429197050e37bc14481f704aa0a948e541ff8d960abc03d806303fe496c05d86f10de61bd43fd87fd0fda1b74388873d0e660dc4100838500461b2c13692b524b60abc03d86b30d620d145cb816f002209d41468bab0af6477c6ff457b8d960abc03d8023068a05bc001806304aa01c2100c3710d960abc03d806303fe496c01181cf0d661ac41008e2b1c4a4b446ed8e01225e1b8412a8e270186021405d86f30ffa1e24358918b03ee0054142840b051210b4926862f095d08061b886cb055e01ec03181ff24b602ec37c87b90fba1bdc3ed87b70dea1fb43838023039e21446ff8de31baa08046f784790af637da428c6cb055e01ec03181ff24b6008c12a89d710a20dc40ff86cb0046073c35982bd1c0e4ad403688d901b203e41cc917b1b2d275e7068851810a02ec37887fb0e8e1ac472f918b05fa07dc6958d7705090e1697b8dda86e319840ff866913ad07fe36582af00f607fc15191eb070a376a0ffc6cb055e07fc93981cf06e238943becca71c010dc672986cb055e07fc939802300f6018c3368661054e02ec37886f50ff61fb43a3873306e2497c6ea82550efa18bc16883171a551df603d806301761bcc3fe87890d9649cc01186b10c5a030c18584af002a2142157c1b7035a1d4491241ff83fe0abc151802300f6018c35980bb0de61ff4388873d0efa376c1a2888d02de05b4008817d04ea0a24146828b19fe48fc6da477d8dea1fb4399806325ed0abe36580230d6619b43308e2b068a0c5c1ca8d2b16d507fe1ec86cb004601ec03186b30d62394c23e930f0efa38040db80bb0de60fbc3fe8e171c061c443c486370b0e07fc31682af0186102c21684ae9ca71b2c3588def1c1a38ac158808505720a1c14181b703ee0a247354b99856e1b824ebc3d90bbd15ee2bd86e10b1e030c87a862f0c391b2e01186b30cda1984358848b0d96118405c846508d2118c4eb91771c86394c8978e271bd62e641884e5388ca118c23086b30d62395c043842b074e4bfa5ccc31f1ac628461a2830f161d1b2e24580230d661ae4365863d173202a40048a1097331b2c24586b90c7a008c5cc92f498db0a249494b998d96122c35c863d00461acc97486cb24b6008c1f9848b0d7218f4731806d173237fc1fc8e53074a0fa427882511ae92e6624586b90d9618f41f980231cc6121491286b10d66008c1f986cb09161ae431e8e63225e496c06b80cb00f6018c5cc86191bb6389c318825518da49342f78289050638025ccc0230d96122c35c863d01ae032c3588b99050e0a0c0fb82891cd64b8c6ff4e6b80f6018c05d86f50fda)) (q (ReplayFast.packedGroup 6 0x16545ed46df8cda198418f842a8d8b0a9c0db807b0012330466c8cc500ce03b4231834503fa02ec37986f70ffa1f6c388873d0eda09d4144828d051632ac65e808100ae1b1494080f1195e027c080817d02d11b160db800919720e2c946830f1965185e0e3807b035603040668009198a38346cb8dd51aa6013423180eb00ce0c3c1238e5e88571aec35c845b034a1b141a2842b0dbe0c3c6f78d950c2e33fa36fcd491ace185c67946c59c1a365c6ea8d011aa610c40c0830f1279185e0c08431129110ae35986b1162a2c3c2028b08870b0d1464d437188f60362185c431180d091e125807683ff0c040ff42018a864c0c1878df683ff0c0c6a741cf8cda198418f80090d6633046598cc921de28420dfc3011bfd02a61a285432455008e13a801103fa05bc6f585431bed00260df81cf0d661ac40048087004605ec019842b01ae12041be838124a60e0c17e82468047002404381ff015602d40df8023039e1acc3588d79015235ec15b837d07020a1c1c182fd006a0dc421540a9804635e435886b3001244bc33486610bbe07fc05580b5037e073c35882bb09060df41c0862d07060bf43178850801306fc0e786b30d620804041817b0062483435982010106073c0bd801d006206fc0118749061602a40048385230e47148b88cfb046a0ba430b85ef051a343a30bc6b30106073c0bd80fd236605f40df91ab03fe02ac6968b99007a1bfa1c2c1ff00461d2493385ef24d10c2e0df81cf03fe02ac05a83610d62185415d837d0702494c1c182fd24ce091c24492230c5a390c31783f310a237ba123c6b30106073c0bd80fd236605f40ff8247254a06f46d642479a9206cc6b7420183fe02ac05a81bf0046073c03186b11af209541008085232e0adc143828906fa0e040fb91c68403008c0ff80ab016a06fc0e786b10f6e35ec15d837d07020e0c17e88510c5e274431641ff83fe1ac4359912f0cd2198410085de83ff03940df81cf0cda19840ff82a1233507fe0df81cf0d661ac40ff808302f600c49068247037e008c3a4806300de0c2c054800908e611bc8ed861724be09544ed8271245d0c2e12384610d6607fc04181cf02f603f401291b302fa06fc8d582bb06fa0e0492980d907060bf44eb83851c8611ac8d48d62848f07fc0df8247056e0c2c03e807f1c110c2e0118749037e07fc12382b7057602a4941806301761bc43fd86dd173217bc73b42478d66020c0e7817b01fa00c48d9817d037e018c358837d0702494c143838305fa0e1403e80bb0de21bd43fd87ed0e3e1c1c0eb813f1a9107fe0df83610046361c6bc81ff08da11bc2318d8f244636220ffc2550046361c03f81bf039e018c05d925d0dea1edc6bd87ed05761ccc9248380837f008c0e780630d661ac40ff8d7d1ab2020c0bd80e5006200cc07e830b1c4e44bc2158e2501ae11842418477090206fc14392d91c6a01f40de824701750c2e0ff8ddb00fe008c0ff8d591afa1acc04181cf02f6041469791b302fa039494491af0dbe1ff4374830b037a06bc71a8d990ea2461c6828431011d0c2e0ff80231ab235f43598083039e05ec0828d2f01ca46bc36e87fb0e061bc4152807f01fa018c05d814108c211b4278858d1c69091e03186f50fda1c1c1f98d6725f639fa0ffc6b10d6607fc8978247017212045d54247854e1ac435981ff225e091c6f180e51a69091e0ff86b10d6644bc04381cf0cda1984335824702f60c7c019842b07e611dc2408d671bde39fc289830f09f22d12123c023048e21cc7494247804611dc94842018d621acc8978023039e120c7498033074e45a46c083ef1b0907fe18581ff039e1acc92d86c5236608040dd81b10172357c6a48485123508060ff925b01ca329c0ff925b0d8a19b4330831f00461d24100824708da11bc20384630dc23a12123d295051201fc0e791b302fa039403180bb0de21fec37386dd048e4b740468cff00e20a4c936424780fe018c05d86f50fda1ccc37887fb0dce0a24011874904aa460c695918b048e101400281f9061e02446a5829319e508063598083039e05ec07e88d904011b160118d911b0e35e403f846f0d8a06ec6a346c584aa039401180631a8e0c3c72f425d84ba35d2185c7ff03ff07fc0e786b3061606ec0d880b9175635242c6850121e235ac1fe8d66861707fc3628b970106073c8d980e50d6605ec01281051a720ae407e82a700c635dc2c684f1061637546a78deb00fa050438187090ff61f6c36e86f7141e02ea185c1ff0d66073c6bb858d09e21b145cb8083236603940bd8025020a34e415c80fd054e018c12a8d25243201f40fe873706161ee4372870b141e358c6c6c30f028d283e3368661063e008c3a486b308c6101c507831121e20e626bbc6c525be07fc3628b970106073c8d980e50d6605ec01281051a720ae415382551a4a35dc74b8d629aef07f403e80630616486423687371ade1ee418791fe9a730a9c0e786b90d6218b406c89d70c8217446f18bab1a6b44046af49d78d76275a692ce971aa52e5e15380231af2039412a8d4703763a5a4ebc0f901e606a2362c1ff07b2275c5d580e50cda1984153831f172e0ae43628ca79bd644046b14bab839e1acc330866b037606c405c8d490b1a16242d0850e8d8b0e8c235807f054e1acc04181cf02f603f403180bb0de21bcc37a87fb0ffa) (q (ReplayFast.packedGroup 6 0x1aec35c829b034a076c4eb80a907320a9c35986df08f616242c6858f11b108063ff8e5a83b7365c94d8d00839f06044b5416d80121ac46748cc5197217bc1a2854081530e6418588890f121b14153816d015237da011c2a7036e01ec35c86b1004609b404282b905060a1c1448027040a0a7c0e780f106da0abc06c820108fa121c6f58dc31cde487412681da86db1ae43588023010a0ae41418287040a0a7c0e780f103ee00d401382a70cda19a4330866b01aa071c316831f06da258432085db029e1434876436d838e002466090ef23ea32cc0338d2b04860c3c42942018d721ac4011808505720a0c1438205053e073c0788027051209b415381b700f60abc06c8489090e4874376854324a249ec0edc0ed070e460a0e7c02305721ac40428287040a07dc141828904da0a9c0db807b039e37ac6e18da300ce09341c580e923064b8415741cf8d62008c04282b9050e08140fb8027003e073c06080d50c5a076c3a4826500ed076e0048cc119722d1c8fa806707164b820e7c6b90d62021415c8283050e081414f81f7004e0a2413682a7036e01ec15781db0912036407781ce83b70e6415381b700f61aec35981cf01de036423e84870b5a48740ed8def1b2a1b846fb41db80f606dc15388730dea1fb4399836c839f00246608cb9168e47d4033838b2305008e336866103b61ac401180d501a618b433686610cd610ac0e3831f0c2e211c1a281cf029e1a8428681e10622150c1008e89162e14845864847818203340048cc512c2385a30bc847141d10ae358802301aa034c316862f0182033415381b700f619b43308399127a0c7c188842b0c2e0d1452a804d00ee092c5878d95248e353c1c592d700ca2dc43a7840723112c3e1a281b700f6019c0fe92190e6e1ccc3dc87ed0df21cfc13d8275080e0a2405d922701d205f49618d4894ab00246608cb919660e2c1878b0692c301343a4461781aa1ac4069862d054e185c31b8e1688570e6433686610046035435880d30c5a0c7c18882a7036e01ec35c829b085618dc70b834512c2275e6ca92f319fd258603381fd12c209241878d7092c307f403387370e661ee43f686f90e7e09ec13a8407051a469c05d493d87321ae43628789009a1d243208889927a246a3a4c5e300ed0c2e1cc8dd5127a1d22011c66d0cc2008c0edce09068a0c5c1ca8e67070e2c1a011c6b30616076c8788889108e2584376834501f21acc87882a7036e150c01187fd0ed20e1c35990f1036e0804946402380f61c4439e8b0f0045258635990f1001243bc3764847868a0a9c0db807b0d661ae4358829b13ae0a3406f8a55108e296c2a184071bee02ec0fe92c091131acc8788a0e83b70c2c23e82a7036e01ec35986b10732076c6ea8d95068a0e2c074888916e22dac2038543017637dc37885890ff6163c8e841db87320c2c23e82a7036e01ec3598067127a16242c6858f0b3e13c446c80f303b60d140fe8961009a1bb45ac8dab070e1ac45b8840516ca112c6ce83ed1b5e17446d04b5980d6019c358838b01d22dc420380770496462a4b0c0090d661ac465c8b4707162dc45b5840704a232ca0edc6b308fa16242cf858f07320a9c3588d971c220e2c07486ed03b62dc4202840716ca37342258e0707da380a0edc1b700f619b4330816303b61c943ed86f70176101c64e48d989e2019c0db807b0d761ae4358829b034a25841a281fd11b22d6467b828d01be296c13a840724c92d661a288d90d620e2c07492e716e20a342038b9892c306dc03d86b30d6234046cb818101be0e2c425c1db12ce2584392840710952c5637b80ba927b019c1cc82a7036e01ec3588789127a0d1437685431b5a0e2c0748b71080e02ec37b87db0eda2eaa49ec08909164c2437647898d761ae414d81a50f120d1446c85431b5a4bcc68e48d98d662dac52a838b051a33da3c4c6b31a02365c70a81810716150c4b046c580121acc6628cb921de0d143c4430b854e06dc03d86590d6619b433086c5061637bc6ea846301da0d1446c891b091216242d0893d172e0a2418b83950d4a0e1c4449183160e29461958b74927b37546f786bb0d720a6c22d893d19fd246e4e88df691b30c2c6ea83450d761acc1cc8d9507162dac2a188d91bed0c2e36286b312360c2c24485890b42294458a8b59172d2eae180928c972f03d40f4922696b307f41a28067054e06dc03d86590cda198414482750e7e1cf418b86a50fda1ff418087330ed24a343678333162d2c561538e0d1c2203b458a4a5189121acc2c684f10b12168415386bb0d721ac414d845b16b20d145cb8d13051a296c52a840514a12e5e2318b9701da2e661288cf2972f0d1449e4b59854e34047068e1101be2c562318dcd07e2381a185c067054e06dc1858a0f068a07f44e88e7f08c603d403d80ed01761bcc3fe87110e7a09d4587c289244e4a040be8d3d142304040b44a0f93a23852185c6bb0d661ae414d845b06160d144eb893d1cfe0a342a18a5493af34744e8c5430dd924f6218828d14a10c2e3598d011c2a38342a1830a92371b1415386bb0d660e6436f816d11b312242c491ad0b1905b60778067036e01ec3a4834503fa21cc37987fd0e221cf413a8289244e05f40b6816902064c0a439c7b71b4e39fc07492c68f6f118c5ac47498d7616b43598d971c2a3834370c38b0a86) (ReplayFast.packedGroup 6 0x7e40238241002e292439b430da36605f40dd82a703b203a41c591b685eb35246a581b101d20e2c8c1828905164a546a941bf80fe092c0ae817700123324659830b054e01940dd8399168e32e417a838b252a0a240df9182861701fc0e191b3032a05f48c380090d6632cc9008cab195e0a9c03281bb00860c2c04686e90ffa1bcc3db80bb19b211b48788ce086170024144828d252a331217ac07f00122d1c6598cb900ca06ec1c582f5195e03fc18581cb19c211b405d86f10dea1fec3f6871f0e0e077409f814105fa15cc188430b801232cc032807f0d6646cc0be81d70e461c943f687db0e0e1bdc0a080bb09e21184236858d19c10bd60048cc50d724a1c655829b051a29c215fc0e900fe1edc2cb91bf0de10af607f813e856b011c00b42af806600741e9423f847e0c420edc1db06210a0e33086690bad09d6035807684bb013c04186bb0d6623ba0edc40503b60c0c598423f880a2cc20edcd4f1a920e241808b1a83b301940338d4e839f28dc53f832f14cd008e0118d791afa19b4330839503b506fe203857a81530214871402380f6008c7138ddb00ce0a9405481d1039e1d4497e81bf0f6d073e0048cc901ea376c32c86b30cda198471a85431c6e0c5c8fe81491b720bd469782ef25422a720dfc6f50fda1c1c6ac8103060a04fa054c0231bb60a940338e2700f61acc6cc81ad01d202a430c929f01761bc43fd871f0e8e06fc1c8825305a218bc3188e2b057a43da0dfcd99035a01ec0748ddb00ce0a9494f8e270012332471a8543037e03dc71b91fd039e36e40fc918a837f38d430c8d990d761acc35c863d1c5616b42ca863118c902a66cc80e9035a0e646ed82a500ce01ec1c8825304ba38d424481bf015202ec2358e2503b207f4893877c83b300246648e2b01ee122407482a500ce4b8411f862f03b102a624480e9054a1ac437887fb0e8e0b4431780a90c5a0ae470041bf9b3203a43db86f10dea1fec3f687470eee06fc168425d80f61acc358846d0a86460c4508b6b17be0a2413890e31c01076607481ad0012332435985890b1a163c2788d590206050438187fb0e3e1d1c0ec82cd02fa060414492271a0908fe24481ad00ce1acc358862d01a6163412184f11ab21cdc08187b90e1605020e7c009199201ac125824d00ee01446dc40a98dea1fb439986f10ff61c7c24480e9035a1acc358862f015218b4069830a837f118c24486b30d6218bc3168e3701a617442c68e2509e2485a054c2a500ce0b1c90c402380f61acc0db82a7004602a412e90f1037e37ac73c8e6f00ce11a407680bb0dea1fb43838d631cce4ac20dfc0230d721acc054825d21e218f43368661072a06fc18b838717ee18c40e78dee837f0a9c0db807b0d6237fc742806708c603b405d86f30dea1ff43f687110e7a1ccc13a8085037e0e1c129823f18da090213ac00919d203d40db807b1c364af40fe827505120a346909227250205f45088d4484bb19b4330839504ba0c5c733820084bb0e54336866113a237dc0edc317070e073e1808b2a815319b43308399015237ac6d1838b063e0ad46b140a98152034c0638399004619b433086b1063e073c141816d0526076c6ca8d49061e08061c38b2a83b70a243368661063e0c442a282a7036e01ec354838b01d249fc20381db0bda08046518d4f16560c3419f8b768403019c8c1824d16560c3c6a541db9bfe374c033824d2305073e3368661063e0e6415386b1039e36546cb8db11a920c3c1c241cf862206dc03d838b01d249fc203825d00ca02ec37b87db0eda073c2f782b51ba9073e0db8dff1c360c3c94640a98732008c15381b700f6002435980a919aa37ac73c8da300ce0e2c07481db040239d40e78089055e162415e87250fb61bdc3a680bb24c24bb412592d6855f118415f41cf9b461aec68781a5039d08066d181b700f61acc8bc80bb17c62ddc37881630ff61c7c0eb41db9b460e2c1cc83131c1102a61cc80230152076c10082af070e36543368661063e352415ac30f16550abe15381b700f61acc1c580e9056a37fc8ed82af0b120af439287db0dee02ec0328d4e855f37fc35c847b0c7a0abc6f742b581d20e2c0db807b0d66019c15a846f01761bc43fd871f057e0c2e15e8588857f019c04286b101ae11ec141828905260b3c8c1824d1b8d0ad603380e9071606dc03d86b3056a16242c684f1057a1c8c3f687071aea040c6c642bd8b1e077215ac067010a1ac406b82b505060a24149917d049a374a100c2a70d761acc0d2816d01ae16242c6858f09e208046ca8db106ca33dc06f82511a9108060db807b071603a415e8cff0302204410042bd836e01ec0338201030234842378b9884031acc358884a83b70e6401181db057a080448d80ef009a0c2c0db807b01d2019c153846f01761bc43fd87470e3e27441c5806b057e0db403b824b03ba4b5c2c7862f21e90db6237806700d606dc03d8e7f0c62091c652430b93a23a6a15ec0090d6632e4877917a83b70e6435d81a503b608064e88dac83b70e2c4e881cf1a3905b604286b90d62470414140a98732008c15381b700f61ae415e80a902da01ac0ed808101de036423d84850c7a4874185834504021edc37987fd0e7a0db40fe92f11bfd0db6077804d04ea09ec14585ef1ba643f474e430b9c36365c706838b055f18c45fb41db8732))))) (q (q (q (ReplayFast.packedGroup 6 0x109e04384268bff1ac42ff4287810a0a1a13fc08504fd0a060428280850b021414244e98d0613a22a9c6b30aa5180e35886028aab1acc2aa45578d66155a2a8c6b30aa1028604080a0813f020404f40a581020292277c68309dd13ae34184ea89cf1a0c27344ed8d0613b2300c6b10c01181635886048bfb1ac42fe42f78d0a0bda17dc68505f51a8e34086a282eb020c0ba4173810605ca0bcc08302f11566359855887d301b41f446df875a445a367c0f723f91b160048ce88d53002467046a580123372350c00919b118660048cd48c2f002466845ed801233322bdc009198915e60048cc08a8b002465e4541801232ca246c009196910ae0048cc8859f00246724247809a03bc035824702d23fc402680ef207a01dc14584088177113c3614077838a013407781b500ca0a8c03e807707060b3c0be81e9091a09dc002842b06ee1fb406b82bb0dea1d2c83280bb059a11a431784b320b9123639f87ed0856011c204d02721fa418a167c1c5009a03bc0408de7244e028486f81f480ef053c82f81c5009a03bc0358081020606d403282a300fa0f741649183081207ec3a5846102fa409c3f680d900ee489c130870705760a540a0906509ea0b3c830905d0c76440a215c103036a01943808707022e0c849584409838a040c0da80650592460c3a5874f08c21fb43dc80d90e0e1c5415d814102d6419427885790a7e0b3c830905d0b46442a1eec73b04ed0e168f2807086db170401b4365889612ba19fc6090d850c7e07291ae8627113c87c4311a05a098484242018c220a620dfc60908a905ee8fb873c82d305ec0b4904320de3f0c7fb8103036a0a94033830504a64b520b4c20102d206fc7fa8fbf1eca037c1889019071606040db82f52546075a188c0f5061e0c4a185c0df00ce01ac0fc824d051e011412087370e5e1ee43fd86f90da21bbc38587470176005c0488147059a0e741ee848d09e241f48769080837f0a9c03e81fd061606fc7d3430b83fa01f403382a7061e0c4418781fd00fa019c1538345061609ea188cf4f051a09dc185c3110e7d05a6153903d1fe23ed47af807d036e0d14081828d04f21d0c3dc871502d206040c2901702923e32100c20106163fd47df830f01de0c4e17a87090fb61cd403382a704a609040fc902d23fa4212185c2a706163e9c0dd830f027e0c4c0748fec86270c3c0dd81fd00ce0a9c09f8fed07160c34188c7ed0e6648b2186c07d01de1c8c39f81d704ee05f41449226827f07f403e806701de094c36787370e661ee43f6870b0e7e04fc13b80ff051247747c0430b83fa01f415381bf868a09ec39f87ed0e66019c15381bf24590bd60db8067061e4ac2100c2011fe10af62d1910c84033ed403281b7207a0d1407782a705ea05f415e82010e7d0bd67da810300ca06dc1a2807d02d21c4c100c7ed0e0e06fc958417b82f608047fb42b5806a08f20bdc17b207a3b847f88fb5037e0ad215ec07d010209ec13c81fb051248f481342b5836e0394031834500fa0a9c95887030e121c1c3fd87db0fda1b7415a87410ed609e4160928c856b018c03e91ff0f721d0c6f9827a82f706fc0bd42838b4e12ca0bdc2b105063b3c7d380e504aa05ea141c2b100f606dc141834503fa09ec39e87fd0ed20e1c9464283856206dc7df92591ddd09762c4858b098e155a11fc7b90edd08068218ef91f860a9407281ff84aa076e0da81d9860a468a0dfc30106063ed20bdc1bb234505de3b8878e82db1b9c3fd870e8047008c1ca866d0cc20c646b192cf0402389a05cc6cf04e245b2011c02302da070c8c380b91a0a46cc0ca8d2f008635640328009199205f403f8ddb060a094c0bb817b1c024a5495382611c6d05ee15280df0d9e0a3492b41778172094c011815d1ab20c140048cc90d66020c0b681c302f600748c3866d0cc20c643f982b5138610144de40b980460574336866106321fcc1ca8311080e05b418586b30106070c0bd80fd2366461c03f86bb0cb21ae433581d903fe0a9c11f845b21e2053c05c86a50a1a07a40df813f0e121f6c37b80bb01be05dc68c41bf8cc219643528d6b02ef0e1c86890ce82db008c336866106320e540df824b02da36646ed839102ba35640d7806500fe1fcc3598305054a2c84583840723de0a2413892951c0105b6011815d0cda198418c87f3072a0c4420381bf049605dc03f80830d6207640ff82a703b605b4130825d01a603540d581cb05ea0a0c186919305790c360d58d951a52486c07f91e6857b03a41c5918301762c1c37a82710fda34b438382bc850701ac33080230d761ae4335928708b611740a682830a1a49e41d290ec85eb352407492ca84bb05743f981db04ba020c35d86590d6619b48d9817b006204140d482f7013a08f20dfc02302ee008c12e806b037e030403b42b58d761ae4879845a837f008c12e806b01061aec35991b302f604148b581a882ef19b43308319072a00246648cb3037e0e1c18189bb04a633020b6c39903b219b4330831f037e01fc125815d02ee0a9c188840708120bd40dd830d01a603040b68d951b260c3c966921b0e6e1ee437c86d10176037c97280ff056905b60dd82a703b205b4074838b0176460c37882890ff6489c38f817d03ad05b6074816d071633ec8c1430d83b20a9c17a80830d6605ec07e8105061a36546c98d29061e) (ReplayFast.packedGroup 6 0x2607881c501ca002405d8057052a4a040cd814b0512091c1c187211ac23f7418983fd0dd90a5608c918d0dca0c7c3c74119854648d205dc7c30e423eba023c0770232037c377811900ee135403b82790292013407680db00ee011c37680bb033e1f2c14a844f01451f2e39087ca81771bb402680a1089a1c8405d46ed8e423f6a023c7211f5e011c7bd411980ee046426a86ed1d520a343b546ed82921bb237ec7350e120cd2376c6ef051a1bb2377c7211e891bb60fe82a304ee4afc37787211ef63d1402181850119046603b811909aa052413c411980ee046426ac7211f55046603b811904f31c8476041bf81e2079c04f411981e201dc151804d04f20a24145926b014605f40cf878f0202053c0f387211f5e3f740df81191fbe0984376411988963f3402484d502321bf48e492348f9735846b186c28f8b44742e441bf858a06fc7ef46ed8dda1154304860d144906fe13086cf0dda06fc4f340bb9ac6358405d8fda8f1f3dec390c30509e71bdc8d286f486130aec06c427982d201dc151807d151501de03b901704f20c243e94409a3b21bd2184c24b04b2409c028839101d206b415182ff1ebe06040eb8721249e48e4146808d000a09da17fc0ef04e909e603b901701d209e477082ff01d206b41c88203204e015c2798f8d048e0a243c78041209a0c240be809f01e6102482e47b783ba124416843098722018c07482a3237a075c23087270da60b44317805708120c223c7c06301d20a8c03e807106d21b7437186e502fa1d6438386d3013e077416880f309224172123c2a300fa0b241ee874b000a091a279c1ad02fe00f41b444e3874a0f42204c3fd07e6417c82a836589c60d061d283d286134174079836484f301dc80b80e904f20bfe7af818107220a34151807d0f1e00141ee4279a02e03a4077804d07221024101c07d051607ec1ee407780ee3d7c14680df04061f4c0a48f8d030a0404021808d0dd61c048f88fb50dea0c8c08b42039ebe037c14682a304063e340c280430f1e3d7c7c6804301be061404686eb23e21c0408081171f6a0c8437a42039ebe037c1468de91bca0a8c0a48ee10076052c0388fb520be1b740da81030e5647646db82ff0612050413c827709e60d0410190e486ff0bf41bf407782d20a8c03e808101e201dc3e28259204e097c77090630f961b3c3db47d384be3b823e2c07705fa05a43e28f8d008e409c3e980ed01ca417477086cf20c50c4e050831303e91f4e17e80f101020a8c03e87cb1dc200f403886dd23b21bd47da43a987560ea433a47cd852a1b0a3e5c2fd038a37ac0358fb500ca06d437a9123162a118406c82bb20ca11d4234906120ba43c42d184ad0abe09723e2c2a3250205241448ee101ca3ed40da91ff0dea4afc89182770dc60014038472b80e2468437a407780ee3b8412f80771dc2039407881690f86409c02b872b1f1a066c05087c5029601c482f804107fa4134225905c8e57409c072803d00e21cac3e2c6e50da6015c07881c51bd6379c151809f01420a2414a82c9070643740fa47c381ca0a8c01f828b03f61ee613b873f048f478403840779bd605247c6807704b2418c8138fb50d9e091c3dbc0ed20b901de0b480770e57079c1bc404785460a2c023872a80ef37ac6f381491f1a0134078926b01420a243088fb500ee03b482e844d0d851cae0fd82ef04ee088c395873e8f57037c022828f0f1d1e668c686e500e11e5e07c84ac863b482437b4315862a199c18e40b980ce02e23c9c0e923710f7615183dc856b008415a478f80f247ea3c4c06723151e1e0338e5e8f0b0a944284783835e475a3c0c6930a191df609590fa8eef01f49574773854e4b5a128c2b104a11dc623692108edf01ac4b0476d835e49121a1c07906851dae155923a8ed30024877407180c601c22fac6ab0be917ce35585f28be31aac2f845478d5a151a2e4c67b0b9109060338240812301e4048427780fa09da0b5c07b02d505be03d816e811b01e4046440d80fe10321efc06907bd091603382448493019c124424380ce090a0a3c065028d05060328140828701940a1414580ca0512205c07f0815103e03f840e811f01e404742f18cfe0bc226ec67d09b9136e33e84da89b319f426c427b80fa09ea208c07f08210d1e35783468a931ab42a4434b8d5e0d2a1a4c6af0691135e33e84d684f301f413c45cb8cf6172a2e2c67b0b89171e33d85c68ecf1fd43c047638fea1f2a3b0c8030f251d7e3f6875e8e571fb439547018fda1c023acc7fb25d51d463fd87d88e9f1fec3c341c18ee607023a6c7730ecd1d263b987588e8b1dcc3a2471b8ee61c6a3a1c7c50f851cf63e287aa8e771f143cc47378f8a1e1238cc7c50e311cce3f387968e5f1f9c3c1472d8fce1f3232ac80d0ca91ca640687d28e4b1dc43ef471d8f721f72388c7b90ec51c3e3dc872c8e131f6c3b047078fb61c921c2c7fd07091c0e3fe87288d6f202c35b46d190121ada366c8070d6d19563f4865483831c740e040178da2005a363c6cd002d0e16363801686d3038c0318384836f0d140db82ad06d11be603181ad01ca095401e817f07091bde0338e468deb040c03291ce8de71ab4956452d8d1e14b2378c085226d1bb602f90fc8dd301b487646e781ee43d2370c0f9220510960438424814f020405340a38102028a17cc68505f1)) (q (ReplayFast.packedGroup 6 0x349626385569a43079c1cb4d1d8102020c2b381e90349346636c84d890a7214c4024d13944a135a4fec6790d3a1fc43e4914d0c96171a4f6cf7f03163d2a3bac17f03023cca106c9fd078227b20d6c2710359082e105820d0ce9104623583a307be1dd42084d0f8b42162a682c46f07460f7a680c103196533fe2138e7316b3157c5ac4cfb82560bea67bc1c902e533ce0e280d899d3071c06c4ce584a6097c7744ce18786447a66ec5b50b913366218842f1e693356302860908493346036850a999b03e40788f3a99930ff41fc8fd0811b4acc0464cc5810a0adc06c4cc1a25e144465ec6090bfd32e607f81031e5132d608491669967019490a4caf80be00da655c5bd0d2a19d213bc611012a0a6a0bdc2a3059205ec95441fb854607ec1458276994f18c4168437783920adc1bb4ca58ada02740d44ca395760d6c52f4c9d86ba256264dc94b06b22d9a636c3031f71319625c851709b12f7e09382f6901b15ac4064bab8cce2e6609782f6972f199c17b4b6b8ac6139a5acc4c70aa52c3e0828172951713042734a7f8c0e1b0a533c5c514ab1d8c3eb4a49842244b21ebc05d07a10f361e6802107ad28de02c83cf88860e9c1e74a258e7a1b42508c68f2289283e2ae84c109d1279e1bd87c90b8a194426b49d7898213b24e8c6b10d85270e34b8512937b0b744774961897e13aa49ec4bf09d1246e16e82f891df1a5c18c48d98d0a1b0a450c55f083a1542444c7bd0b3121ce34b852f0a19214e3d384d890a30adc1be484b845a0f72099c13309d9211e32b86c2902304d417c480d825213a2405d15705ae47541a547b58e661ed2404c2d70695201e1028280900704d417d47ff856e4a5a3bdc0670ef6487c8c69221001a090a3fec08101e203623fdc56d2272036404081a48feb157c2ab47f380b202823f6c4291ce60e9c883430b81f20c2a3f4c1c701f20dc23b8c06509f21dc489281468fcf1a1411d47df8b7617f23eec56703511f6e02680a08b03160426385508fb3184422e47cb821205ca1b4c38b03620da23e1c4c70ab615f42a84793820a070c0ca81728e8308dc11c82df05ed1cfe0b991b1021615421b6c5c306d91c062b491608df30ec41d786748ddf0c3c17a91a504811b6e25f84e6892307141be43dd85ba44b21b7c6090c050d961829190863b0c1437b4311847e0dba185c5a303e909e62b486c282d307340b442358c5a076e2dd8602827f00f4038407780a209d2023c3a907a5002603b80091fea011c80c813f1dde0a9412980e903b504fe7fa813f203106b636d8346827f0a941298391027e1ee47df413f835a03a438591d90da61c7c16481d7051205f40c0926b1ec9011e03b800904a63fd4152813f01da03948408eef008e3efc37a870b231a09040fc8279205904fe03b800904a63fd4152813f1dde076e0ed8fbe84070e941f441698576444a09fc0091fea04fc7b28235040605a211ac039009e01447c9902d0202061414782ef022f023408b87010dd505a6004813f1eca01dc1298ff500f60a940a48fbf1f26040c18286f5030a010c0b4830b0e0a1c2c816924f233a4634046811704820a2417481f704690c3618286f5048f46949254169820201ec152830506160c4209fc16900ee00241298ff5054a011c09f8203836a3efa09fc1491f26040404080f500f6019c101824103f240b4123922123e204fa123c247210209e6367908484071cd4891813fa3223efa023c3051f7d002603b81fd054a011c14682770e7e482400482530ddd002603b81fd054a011c14682770e821c1c06f8009035a06041c881d6808f01dc13c8f4f02d204fc02381af1f4d011e07482530722080c7f7805703fa01f41ee8289061a3b3c18e8f810f86030c06080f3200e011c1fe8071201201041f98ffd06ca400a18ec0e9054a019c01e831f06d21b7437186e502fa1d6438386d3013e077416880f30922401a186c25303fa03a403e839107ba0a24152926b02fa0c343c9413f80ee09e41298f4f03fa0a947f6813f25020a2413b8fa70e7e0c1418e413f84f23d3c7f6807704a605a409f8ecf0df23e0209fc13f02923e047d38253009a03c40fe82a501fe0c140de86f720161cc439a9239224609dc0a1828909e2027c0f481e7229504fe12982a5027e052476780e503b23e9a09fcf8104a604fc76786f9863e1b748e486ef8dee0c361828fa6827f3e9c1528305027d09e603b827904a61bba13cc00900ee05a4186827904aa06b407481fd00fa1be402a87cb07220f7414487c3018603040798fdb07fa011c038804107e63f347e983651fb91f4e17e83808f870e4402a825501d20a9404f817d03ae1f0c39147cb84aa1c82023c0e900fa0a9403380468df309541c887210df23dea13cc25304f11bf637e86f6861b002403b8253035a03a40fe82a507220c343e1d20924691ee618286f48f6f10d4047478f8ad213a203bcff100ee40f2376c479095918e631c86c2848f091c232806d20f9011e36e86e30dca1d6402387070da60e0c3db44d5874a14041f4444f806a0f421bfd11904710c4e34086c2852b13e40a3424788ce091c0e69082848f118423480d90576421a004c07704a600220cdc2fd0d91011e0fe91c906fe0902004c009008e039403b81fd05461bbc146803b0f71002600484d500ed00260238077001205a205dd1190479) (q (ReplayFast.packedGroup 6 0x15946c2468f8d1e3632185c1c706151dbe077876e868703741a145418d6605e401986b12362035473981c90045066e01386b1019e0a1c01280cd22d2478c0358541091a040c036861700521acc0688e730c3211ac2bc82a5118e1aa42c684f1036a008c9298b4703360e02085c1cb02152266357889885ff013417f4fd9a0fe41e41f78ef09fa7015c11e4fc78852109c26083a709d93f0e1e884e69f7f12247dcc2b901b1135624284d49f6b125c2cc4faf8cfe1abc1a786cc9f5b07cc2d54fab843a0a427d3c5e51b253356018801d04751e661828f96816b19c42ed40ad99aa17fa055c30504ae03fc01e80ad232202d40558799249502b601e82570e16448c8c686e3249602b40384f9783f2093c1204f9389123e360e685889f0f016c09c4c9b99360d341a9895c92bf0d341a9895e972325f41a98b909f030f1c66e4f7f86ba0d7c51e4f7b90ce239c40a88bb022a0f1c6984f658ac613a272bc3f31cad153634b831a811b00ec046410b821615327afd1a502893d4e0fc82b104811f6e07787da9e9f081411c4f4b8982154a7a2c5bf006d3c961d286e8811b037404680709e3f038c0384ef98902153c2c44eef8c12170420d85fc9c4f159c7134ecf807a03940384eb180b2027a74ec02107d13a6e2b681a89c8f391c1f783f31f9d3a5e2b484ec9d13197432b85129d0b0fac78c4e7f8976135a73cc37b1cef1ef42ce4e1783f2385a73ac731048539be8a7859c9cd7153c0ba4e67835e03a46594e6385fa0dda72fc825101e045440d4e5b80da142c06880cd141e162272bd0ad07f242ea729c1bb0bb9393e03e81fd0709038602480e09c9701e415280df0df5391e0358ebd1c870fac76148c78ae20344066806d00d600a4012866b0cc21acc2a08e9322d2144c27c8769118d38f601280190a6e04e271cc30f0ed9024614780908db31b6434e4e378ce6199c289400381ca0954152875919661b7400180709c6b39641fc8e3a9c5707f43c4401380260f7a713c60f0d85385e126816a9be706bc0ee4def8d060f4a680d31b0af510ce78984331d551de63bc921f22464884005814094231a1487445dd85623a5a2ecc5dd0cc61762453c1af1e4d228e20e85fc90fb184404e845e90f70e8c2054861836a340242fc21d0b9520d63068607084d20b66f785e51bde28446f9882d106a228c6f78df3065a217c43d84990bc221f242fcdef1be6383442f84990bc22182451cdef142237cc4168327106b228c24c85e1114d20b66f78df3106a20b2703c1d102a1284650885391c2d37be6f986a31c0e37ba70bce17142238960a5839a9c2f385c6f9802900320f4c70a4e17870637cc70b8e251be601b41f983f91c22412a712c03d01ce1a6403680290032095c03886e30e120ce418283d307e60fe47e54e17942214d470b80d1019a01ac01480190b160f4c7834e1b8abe236270bcdf301a20334036806b07d6162c7884e1580da38541f983f91f2d3856036806b1d660fac75848358bca178441a4e11805200641e94def80da01ac86083f31e4928466f78df300da01ac5088f1f07e642f241ac4991069380e25c84d69bdf37cc508914500da142c3488def07fa380a6f7c87707e237ba706c6911bd137fe06880cd00da162c6ff85889c1301b425f850e9c0f0344066868f0b15380e036806b1e3e3b1c27b8f109be737cc700c68d228937fe263850e942303440668a110b15051e12491a5028d37ee35980d1017e12b48a48df781a202fc259860d095937ce6c980d1019a02fc036806b0052006429c85350b1617842598f1921720f4c1f790b09bdf01b47ec830520b537ae34886a29bd30b7418d47b784be01ac12c8ed48373370c444416d8f5e1eea0b5c2a50f11038607081b9030a150c3db816d02d5379e0fc8de58566090a3c6c6290b7617520b5c101030a05aa2a6c54d22cd1c76206861b0e3a1e326f1c1b50206051a3b2c065037a1d922c0c0f1032e027a20ac55f082a16026efc68522092b9e1978ae69bb7130c1e84dd58786374e2da85c49b9b0f042e24dc7838a33126e1c5231b730f0c4f344d38ca2134c2e44db186be36c26dbc5c5086e36d639d87ce9b63022c6d7c6cd0e6610ea533c5b514ce17c26d6c5b50f8e1ca42f84dab8c22027414d4da780b2029a0edc087010a076a3f1c7630fc5368e0408085052d36861dc84ea9b3b0bec6ccc1490735365e4338115102936567d683052049364e34686a29b233f1c18290469b1f124c2cc4d8d8196031c04380830cca162c2ac4d8983a20e6a6c3c53b228914c62988a109adf15946b74d85810e0204017801b0c1235e26c0c211223d35f639e84d69af715b422d4d6f8c1a35ba6bcc3d308b9352604080851a9107b6040808303d935de2b1852b127935d67c281811e5935c635b871b032135be04380810946116a6b5c5b50b8d07b62b381ed0349359e20285469ac712ec26c4d53810e020c2ae8d529ac3192426c4d5f84e210148378fbf061e40f26acc7490f59354e26085569a9f00ec0384d4b8d9a1b5c3194d498c1e0a6a6a3c6cd0e5a17126a2c2350c0134f60408085053506b63578351035934e606380c91a6b0e041ca4d2f845a0a724f6c08101061dd64f687751f0e06147a948c58a4e23124f6c9ed1fd11bfe06e86ff00e134b6259845a9a5700ac00d86850d0604e2694c0870106) (ReplayFast.packedGroup 6 0x120421352cb8d0e1b6489952c9877e44ca963c32117ad4b1625d84050a460efc24984d7086e1ccc3d452c38976152a936c6491a254926355926ca36749245668357147926964d28329236526964d2833315294b062948c34969f148c5a752bd96760c8c50152b586620c944df52b18a522f0a957d2ad15ea148c56f52ad8a52149c56d52a78a4e2cda947d28f06420c8c4f452a5865e0cc419289baa5470cbc19889dea53b12042c54d2d8102021c05e80cb1a59314625c8d1298433084291852925393086610852718a13086610852118654a861f485d8a53f01ac0ab4c518a32314294ec51d184d4a6e0358268a4bf15ac094853924be13a2444c6f30ae6222294cc6890d0e2a6a8fdc68922bd4626577857315d540868c48acc95932b3c1ab8a3e947728ec1ab8ac8a03b07140d14593a3f62b3a2c8c591213a165c81045918b26164480e5295a03e426c2ca90a0a527020c04081a6a5231a243438b1ea50f1014943528f93920cb45945171a2e2117259fc6870d122cfa946d1570f62152a945c32511054a261d38426a4b715ac92d52878ae6222486a528586aa0d6c538527f82524a1293ec695062d49ee25b84e6a4f32f84192832f164549d62ed85d7090e0fa2939c3251695496e29c925aa4df1794351526d8d5a31ba934c5e50d4d499e10e835b223d482e356920aa4cb052c1cb52618a72325292fc66522c5460e3448b5ca1730aa48c150b1a16242e41f78f18a4bb0d541ad8a6ca4b704a427752598c1a0c4a327c64f05e1495e89d865305e149461ad8920a4930d541ad8a6ea38f1a542df867497c3471c5f34b4996922f82923c66f0cca177a922c333135948fe19490d0956b2ad4567523d8a5e142291dc35d06b6247291ac3250662271a917c56b025213b2916d0e10d3948962ae84c1244948ae1928b3094970c8452552278d2619d2912c4e7141e0e9c1eb52238aba130402f805b09d94876306863ca437183c31e52198972477e1e191de9afb35f43e75217843a086c4cc5193a326243c1ab8926a42b0d541ae835b122948461928b56a41f148c1e184d6a41b0e9c840520b8976344a902c3c713cd480e4d8832b154148061e391dfa3be1ea426b51fb866626da83ec6ab20f947de19789e4a3c715948f151f589f23cfa8dcd1b90f9d268e10d89a2a3db1a5418d4d138cfa344a8f5c3251289479e34b850ca3cb1a448e851e3894616a283ed07d1009477e3968dd2a3bb0ca456351db80ae029a8ebc32f12c947462f386a2a39f16d43558d46a39b0d7c51f519386be0d64518512780ae0282883d10715be464c5e55107a24e441a8e5c5b51b99471e1908b4ea3830cc44f1518b865e462a8dfcbf3065e2bfa8dcc73d09b946de3438bd8965f0c8459751b38656269a8d8c32d13e946be19889dc93530ccc4d4506f88ee41ba8d5c35d131146a68d48523189d46a628b8c80a34f192c2e24a25944a13728d0c4b910a5380e1e38e02a33b0eb423f8426a3371aac8a65197865e2cea8c9c3211675462e1968a1a96930c845a45189936a0c9c552517da2fa2b82623c4bb0972311a8c3c51b12f145f65e6832f188945ee35585b5248145e6290869ca1f7030c06290faa2ef1a4c2ef51758d0e1a245a251719ce611dc22f44b58b3612d434e4be597ca0ca45a64a5594aa3372099c569079604ca8b6c32516a51f5e3eb87631ba545ae33c867b15f545862948521189d2dce1a78b72a29f07241be48898f66222289cc333135544de197833113d544ae010823aa24f0cbc892c325163944761978be29fef0cbc7fb4b21864a2c8288bc32d1445444e2648036a21b137426b82ef09a5442e1978beea20f2afc1948a98a09b41345634a9f953e2b1254ec3291539440e0ef80d8a033191c34e4c9d869e3272498d019126144063498508a1fb1cf43e750fb850e00d473950f9865e2fca87bc32116bd43d607c84b2953f0ca454f50ef8e861672876c35d06aa25a2872c93506b22b32871c35d1325437e2998508a19f126473747e18fc218ca860c68d0ba942f619683211395421e0f08396a10b132c33a50838786279c3f8508180be0f4a83fc5b50bea1f5c83ec7631ba91eee3d887baa0df120c31e4beb97d60cb450f480b8cfe202a404c34f1011419634e868715d5418e1e19132a0c30fa42ef4e798a2e04540ea8e7918c9417e00f8286a0bb19fc08a8852a0b72fb41908b54a0ab0cbc5e85043a0862fba5e9c32f17a541361948aa0a0870cbc648503d931e0454620502d865e2f92813c34f06ba253a812c1d51cdd40661a7835d12a524ce4998353156d405e322914ca0170f0c66e50098fe21a7277ccef915520d4c4935007a00e0d741aa895ca00f24ac1ac8abea00714746114ffd8a3a30927fbc32516493fd606180c1050e00c40b94ff1820a04e27f7c1d517e92a8e5658aa306522c027f6c34f06ba252a405c34f0d5e202a7f4c34f06ba0d544a34fdf8d122a9a7eecab306a624ba77cc359069a249255ac329154d24c655a8353126139ae3558afe8e3b11bc38e41d984ae0762653c0ed194d396e07491cc8ee306f43b846ef85621bba72bc2a524b11e1607287849003122c72b409186a62002022c0450121392e0338e4a9c9f019c7274d0f838e343a3bbc2ad0eed1dce07487729b1b072c77c4d85839639aa5a3cd771cb521f62b6887c918f)))) (q (q (ReplayFast.packedGroup 6 0x67475684f91d65067606e803b033a3ddc12b8fa7107d067603684f91f16095c182872a832b01ac0ab8195119e4e8446e819d0a3e458c47a419d832a21ac06880cd0b164e840ce882d20d63f8c47a8305065e220c457812906364eb440b8673274a2254808816311ad0676996855d01a203342c584c10aa600940948172832b233c435810f01a203342c593a111ba01ac0128019226e230c09c8c6506f61ef40ac81d103ce06540ce88af0b364cb42a983210ce60c6c44153ad819a01ac01281732757079c0948150a753058c37953a785ae0d3c1a453a190d64e84192869511054e9603580250032055c0ac81e70f2604e42ae8552a0830c0c82053a3905a23d29d0c68d11e94e7e2ae86c29f770c0c1808fbaa73b04e40ab539b83ce05629ccc11509b94e5e34490e0a72b19c4331831aa7270b4c32a4d199a321a72971c60f0c754856050829ea1db0c1427c904a9fd3454c11d4ef99fd23be2872d0ed21c9329e1548ca69caf0c1472b50858c0e42123ecc09d0fb1464e2b592e2a2d748548c9404581be0112545c55d15151de633f916a84e71a446c340b984e602e222cc0650ef1115e22c86c108ad3d4e1808f52a7231cd4371824380e20014121486180f621829c7c67b22994e36116912ca4ef03e493b538b8422172a7b2c5371ec94e26357835322993eb629b8faca70f07542cd538580b201740d0538381a6035431653818102021c22e537f8106021c2ab410d8cca199c086537d8d2a49d29bdc321160903be07780a2a6f3053c0d4501f870e0e4480f4a9fa4f22a7a9bbc329065e2a9a9bac4bb09b54dce0a68268a6e307341be536f88ee12b2953c6950bb52d3e9538b4ea6db13042629166a6d715ac0949292a6d3187c3138286a6cf0b948b3534da69a2fe29b2c0bf01a212b29b1c4c9076d4b4e34b92d2a36346c456a51afa35e2af29acc2dd1955188e311863ca623149c9884baf8d5e1aac5d7515b8d5a1abc5ce50858c3e17fa817c69321093da604393589eb3049c8ad4d019a020a2c1478f689a033d64146902e8a8b008c6808544a6c311ec2c5535f8bb24c3c36f52a1a61e4a822aac25d0aa94d761028284a6b707248b35359874e00da5c3c5290a4e2e1a9abc351069e28fa9aac0ff02814d4e8378e72a6534ca460e5351890e144a8c2c2b7050d340635891851a014d3e7498022a5ff19cc17b52a78a524a9a6ffc0c125fd33466ff8cd0a53b4a742ab534d976a0d8c5b1534b86660ca44e55349a59a155a99bc641266e18ea50dca030a46286a9a3ca1b092627d29a2c695266a19d29a1d33917bd4d061d29338a67f272c4ed836313d54a8e2609314a48b4914560833113c144e69519139157d4cf606180c106f94cee301862304fd04860908036a6730b7c1708036a66b0b8c99a52a5819e4a92540ca810a4629e299bc47d09594cd61728036a66711ec256400380ce000a922c32f24894cc6249859ca65f30342028c66a62712b431e518ba3164c4a996c8dd11ae15cc46751378a46230a2c9c593226e28bc1968bf8a6574abc197931e834f06a40d381df22cd4c7698e92c18a4e4b02994c3bf18894c9e04e8d7aa64b049c17d53238ce60c5a990d2af263e0cbc1908b4f969e2cea98fd2b11796148c5f352b18a4e4ac298ecc450a46321a98dc1e90b5d05c60b88556a633071c2c5510383ca440a98bc1a50296069a2c9c59316091f662b687d8a62b15842a850bd936e42f44f551c18656274a8c5d18b23822f9a989caf5135e0ccc5624c1b990a310c60d928f89264a3a952c0cd20430df418a49a5934a4082947c3bf0a4642ba4e8c60b13a140869479020934b4a944d2528ba51621aa5e9cbd315fd40b68168bcca22b44443f684132229447688e8aee984b149c2908c24a62314845e04c1f8a4e148460f530f8d26175a7e5cfcf1d7a0fcc7e551b78d3a0cbc8db525d8d122d822fac26d0be928ee92e8a3a8beb100c2fa530d843a086c4d0530b8cce4512624c4bb09723122984cbf7065e2c0a983d1b922594c1630986c2a6072a3410e8b008faf09b43eb53018c4a18f290ec4a324394b469689156a5ff03142c6449d894a127406c52fd865e2bf2885d10b15f94bee3438c58a09b2fbc1948b569fef3fdc826528d8d564a3297cc66f25ef130c93a52f58d2619d47a2c5bd1e894bce2df85daa5e3471c01b527b877249ea977c52115c54bb61e484eca5d7017c1e89285806a08e28dcc229046200da8cbc9b7064a272a55acab5064a0cbc59550f797e60ca45ae4ac9a50a2b22816c32f15c13e061948bcc97c32c145fc832116c52cbe5978bbc96430f1c8dc8f8095e340b45784ac397c22bd254ecac3065e2a72561cb211585292e5378a4b14792d2687b8b00965f2cbc56a4aed96922bb2892d1250652465c54c5125a24a2afa3ebc7d725c14936076863105524932974c3d308a9438634e90e11ad54b9e3e4837b1ad64b9c26c4e9b8f5e1fba4d1c21d13451ed63da84368133026474d41b98a4606e24d1c9a3147d49662b69258a5cf043c10882f8a5cb31cc3798c60a39f19ec8e752e3825214e427452e18b6a17ca0dcc49903711f8624c8dc30fc14b7e29191de98a30f1c62852dd8cf645ea96dd0fd0b954b66286850f090a162296bc0c50b1505b60b6859aa5ab120421452d3899219d2968c7b10a914b3e3558c94a59b) (q (ReplayFast.packedGroup 6 0x17fc0f381ef072a07141c186bf0e7e05ec1c080d70a12029404f801d004201643d68cff08a9142630a86bd0cb617fc31e85090cb218c473d8ded029e094c6a846598d0649746478c4327ba324a284c6150d7a18f473e8e131a3618c41468a8e82f71cfc35e86150cb617fc0f381ef03e60e540e286bf0cb21a146b6817b1ae6200411e8031006a1422400c683079a1af430a863d03e61a0460d814f0a02098c2f48e811002338a60dc683079a1af430a863d1cf618c460d4d7383ce07cc0e286bf0cb20074010850987021eb496680d704b905ee30a81e703e60e0c35f86830d7a116c22f83a707a6363402f817b0a1234026b6c6bd0c7a1a04935809f00ae142413185e91d151cfe0f781e70d7a0a6c14c805701420a2430a81f3072a07141c186bf0cae19746b9873f0aa6144c35f865b0d7a33049f984548e7f1afc32b86850cba1cfc0b9850d088633540a7824b1ada354465f8ded07f237726a8c47500ce35446588cd7198606f403e91809aa3039409f80ab0dba35448e481189adb337c6b680ab1be935ce35f86830d7a05ec0b98d8d00664ba20bdc6bd0c2a18f42848e7b1b16383c6f8846901da18c403d81fd00ce094c926817b02be2642284c65b0cae14042ef40b9a8460e540e28685251602e4064838081734fbc1ca81ef038a0e0c32d86bd0a120c240a780d91b8e0aec2ff8e191bfa339c6b98e8304a60c140738b1901722d72184d3eb06123a42284d3ef0cae197406893511d2205a42845351829e4d446738e8307ce0fcc734535181a2195c32e816926a1508e0f386830d0a2bac614811512f950867408dcf19c650561f983f9282a399295ec3f31cc9375e5808e8b1d0212642998af492f7079c4bd4d5587de39126a6cd4d1bae0c146aa49a58cae1a04342865f1349353618183011a994ad634086830d0a4ad495e8adea56b1a0c95a86830d0a2a6419589aaa6ff195c32e850d0a1e121435f865f11de0dcc06c937f25b1507e07a8156934b0c6c4d2541d9c420b42a0dc52913f536d621d8db50b95506628a8154a82f1a14028823b040a08dc35e82ff0535213e42785c4a7ff1a0434193fea82b393402f93f2a7ff4ffc61e54139b7a0fcc6e254118a1e3082a07c31b220d50361fa8e3aa8131b740385405812a0a7aa01c44b0799416e22587f296931a043428b4895f71a04342905b15f525ee340868512f54fbe9f7916527de500c28a810f0d0250149f8940913261a043418685160a502e08a8c44a8131a0434186852249501e2938c28a80b195c32f8316a8070de4a00c6570cbe0c6a892c527224925ee57486810d06309c08a897aa7ff1a04341867722f630e29fec981022a30ca9fdcc390a4631ea9fbc52727ed4fe60f7839aa2e31afc32d86830d7a021400d802f0102021c05e80cb1a52180c1e99171095914262438508a7ef14a461753f580a60d029f9c68306814fc60f48154a7df1a04341931ca7db195c32e81c70a19365e08786bf0d021a0c34292931b2e23029f5c6570cba01b428752778c4e49da8c0c0ed23014fa616b827106954f9e28086dea7cb0b4c89653e393ce4022769c6151a95113e00f844e8f5703943d545458d720a642a247ab81d203b4769438b87160a9c3d553e1897e1a5c287539f8d061acc9cf51358d0e15cc89a40ef8d820a6a026c04d01dd4f7e9a783a7004521ce25f8872a7bb3754293922ca7b735dc2b1852b27b301742734d67897a359a842c5bb21094f5e2b584eca7ab187c3ef53d386024f3a9e8c085057249da9e7c2b124954c8e3329322a79b0ae4143502b84b2094c81545e78bce1a9a7f5c5a901f216aa7aac67d22993d367a6818502fe3d527a6cf4d03163faa9e5cf3507da3cda9e4ca21136a08744d04217842e086457d53bf807e4efa9e3c2bb0c594f1612a9390828300bc1e84103820605029e1c20b04fd4f0629f8174a77f096c03853bd8e0e07729ddc21d26b14ee606080d5095d4ede29b815aa51311dc9445231803a48c29dac2d906914a560e581729e9301f403d8f48a3030aa48c08ca69c9f0aac727523180660f42820c1af2462464273ac305208116462c89294802b003c00a87888b3311d423485989c9f393c73a53b38c1e0a629d8c41d0fe92a5e9d88b1b065e2a5a9d8c329064a2af29d7c6210611166e2b9859aa75b4e8c99a854ca757017c11e53a5a67200dc08e82f6a74716f41f285daa6b319ec4fe86470c8a490289bc6730cce1432862c68526b142f6358860906251f8e24a83c10c661f8c2e2506b825e0bea808c37307293f8e1e185271f1748b42e54f4b8b76175a759d06f0c4217f270dc1e106ea0e4a46bc4230aa1233e3598e1a912b017c7b4446d88da119c23a90c490ff42f443f8323065a2caa43fcacf064e2a9a3d6c1c302e50dc607b806b039a0dc214ac1bd05291e8e07b859f26651cae18d887e8e3715747a5427980d64eaa0cec6af06a6457a0cac37b0efd064e3068278831f233c0c7819510d61a1c28a88950d5e0d3c8af418f919e4e8c0ca818f0296043c06880cd0b164e8446e802500324cb447a886b0a72230c09c8c650ac21e8c8ea819311060c841cd88ae83270c5418d83610ce6154c44a815d274d063e47a806b02a2065446e882d0a72230c435818f115e0c849528882831f0744036806b03ce205c1ae811518ca1eb438d818f0326) (ReplayFast.packedGroup 6 0xacc07a91fd1e7201fc79f8f3b04a603b479681f9028e3c9c120918d0ec9051e79783051e4d00460dd8065061e003491086c924120044124400d801600340a34cd98c6203b415082b71e5e3cc47828f171e5a04648948f8482d701f40fe8e1702d63cb4125825500ee3a7a37dc249234a378a2fdc3fd1d3d165e317863109663cea283c3f31d3d0dde6f18f26857f01b415f41d983b23cba15fc10b090a07346628cf119da0afc79c86df0a9e43ec28391670bf6450215fc10b090a073466280db056e01946788ced00fe118c37d8177057e3cf426a85011e6a33641f483a1081a00d42f58286857f036c032846300fe2c5438380850b2e0afc0ee817d070633dc7fa8377003a00cc2dd9344a45b13c4159922d1e821b3c3cc8f2ca45b1cd489183050289384e0288e12995f06c41538758855b01f415692208407080c1fc8f3487530ea4657522780d2118c03f80eb23ea229c3ac871f0e8e460424c839105a247de1298f2ea35b01fc8fa8fd31e5603ac232806903661d648d651f5854a3cba8d6cfd31e5616540d980eb2359470e152846500d203b424484831e7e3ce403f8fd31e5606cc2ca8759235b1c7c8c0c39103b93a0e2388e831e7d45ee1f88f3aa1d33f4c79d50259f763c9c8128f2ea087053c79e80f51a5e0fb479a5025855211cc78b830524961cd439c9123256e004c0a14fbb9e4e13dc7dd4fe781ea01ac06c8f27038e47d27e9c3f307e23a7c7ddc14f1e793e16145824d059938ae03e8e2a9efb07647934f5180fa01fc7988f3908ee33127a5c6cf1e813c5e12682551e823cb474f8f050d9e3cea782c2531e820fcc74f82b323fa03d47958f2707220c14653912924953bae21e92889db3073423d806b01ee331415d8169010e3d0431b8235095e18243164e8388d6119479c8f3b010e0dc273ec54f225d386672b8f269c27093c7964df5873e11cc1ef4dd789d220345874d979b2e3c141f990ae9b2f0fac1f78f168a07410c57e43098c1e0c221b1cb5717de0d8c5d444ff8a0613fc33a4d9181c6075a6bacbcb12d2045456649b1a3ee26c26b9c05502710f3e02c8683079d35b634194029aa3017409c4d2f80a609d267fc05927e532861ac9024993f187c7a54c1b9f7636422d2c5a50f2d2fc60f185aa972f16242aa80d894e308745384b49967a2e2c1b18bcc934f269c90b89e495f719fc6d8489b806a0f4a048c1d50121217625f922690ab2174197889a909304d457d4845909221541a8884495f715ac9494a8f824e4a4a51bc4970b39269625c851b09b125ee04080851a5d223635686af111921261a7835b1091155635980cb018e021c041855491df182c0ed48a98c2243a2400c6670ce217523a8cd751ef915267a88fe7030a3e120b0c4bd0a91057e0af8161238502d633380b48e7f1a9c0a6870f972e1a8a347c08701061994347855b0aad088e76c85ef1dd5005e00b870f04451cae11693248c471a1c30e4621806613343fa92950aa118769168dd28a13079c0948ca4861308b414c42ed8bbe1b7c2fe40ab81560c24284832f27de0bb41778325073650049ac8b248a130c2417782ed0156043c35f86810d061af4342861d07362f5c5f68bcb0a1204545f38969035218841e1862300ae1cac71f8a3707a600d47e9932707991cae340839b0d7a12645fa86410cb309840a846238d021a0c5e58bed0786328488f462185fe054230ed40106120e0c17782ed01561a043418685220e2bec1e18391193e447a184c3090c41142635f91ac861302aca00839b0d0a187456741e5878e374a05ccce3257a3a02055c30901721a0434186210156310408a898f03ce2fd4a008b48815702e428486210d0207940a78533280202ac31181e7093249e2311c6810d0612649fe41e5a7de02e428486211b2e197c3408e7b27da4fac3188e910c46079432c839511de38bc59483011be10796340868303ca07bc5e5811512d1188e28493eb27da4fbc05c8d97021e188ca0f865886874acc1a146218d0a1a0458243098a1202e46cb86810d7a1a1431e862110c60c241ca81ef03c2196615d816901b2121c74443098612178c4d24623870e38ba310c0b90d061a0431088bf05de0bb435e863d1b2e196431193fe8cb3195c32f86810d061a14a0746218172195c32f8681022a18844c381e706362bea310c2ef05da19dc8bd81150d7a18f428480b91b2e195c32f86810c42204c4c5862312d20c8418d89428c470e540f781e1275d188635e863d0cb61a040f38621064222a432c8bf08c43195c32f86810c42188c39591028c47197c34086bd0c4615345ad46218d02197431084870912270c5ad46598c463acc88145098d0202e43428ae912f62f5c190940116850c2605c86570cbe1a04342830915d225ec5eb832106362d0a184c6bd0c8202e49f7830905de3a2c0a7942086131a043428dd681730c2405c85090d0a2b3a30ec68526ed1426342940126ed0c2619783250172195c32f830906362c92184d3ef05da0bbc9ac417b882e17f205cc6570cbe0c6ca1193ef0cae197405c814f0a1a05ec28740b98d7a02e430a863d0d024fbc1c183090bd2092c28480ab99ae35940558dec8a130aa42348631194e1d1c3a8861c86133a2c740814f01da338c12f813f1c42329a0bdc1ef03e60e540e2806d0a0212149bf8dc71a720c2435e86150cb6))) (q (ReplayFast.packedGroup 6 0x47d407e800b01ae0aec15c8f331e620c3c1a281b7047e05bc23884650a7e3cfc79d858d24e2132c93141439e5e3c9c0da807b001a3cdc8fa8473048e0c4415582411d3e0c3c0a18f32848f3cbc79382ad060a091a156cf271e5e0c141204247801a3cdc79380fd004a00ac00580db01d6036479d847b08ee3cfc3b88f388483003479b8473047f3c9c03d81b5028f03f48fa91e8801b051c0064143856e3cc418882551c5500761828f2e801b00342428f3f1e4e11840de84791e7603ac07e91f508fe3ce403f91e8801b3c9c8fa8033003a0fa4278800d1e76050c74f803901ee3cac13a81af0496091c7974143862200cc1f491f50286448c9e28f2e801b00cc1f4800d1e7e140479e80b10bf5051679f850102890036075803307d213c479391f501fa06f423386c9001a3cba0a1cf2701fa13c40a141b78e2a08fc95f8713241207f4187877704820b040db42ab8622385c7968f051e963cea0d8c1b11e75094673984270abe154a127c5f9050d06c679f91ad1e7106461719247238d05161fe8f3c81c711ec07b80e31e7a167c2598f410d9e3cb412c8f2f0c6e3d0c15486cf1e5a03dc0a240e39e821b3c79680f708f600e479580e923ea038c8b7824b1e5e0e440a28f431db218dc79984b303623d4c2c793bd0e69051601c8f2b072207e4074806b0016379439a92090e0e1d2c15582d11e62165c662858f1e6606c40ee40e3a79602c601c800b01620e941d68f41028a038c0aa4145875a3ce403f8f3b08c647d401c8f2b01d2229c2e88f431e5e18c403387590722094c68540e3890a14042cf87a30b0a1b9c306855f08b902c6797848507d23c9c28284f100723cac035800b19e233b40588f3b01c603ac7a085cd0ba23d0c1598861002205147948f330496384c0418275268a1f920a2c48507d213c479381af028a3ccc0758e2b10c23cc415f8f2881c702c479d846901c505161878f5f279d02c624283e90162038e7a185d11e8102c601c8f2b1e4e06bc916400b83563cbc0058f3b01d6038c74f80391e5602c479f81cd03963c9c7998f2919720ac4187807b23d2123c0a240b19e4e002c79d846701c63a7c0c881c901623cca0c8cf2f054a3ca403d8cb900163cec23380eb1e5e06ac18291e8828b0e2482040b19e5e002c79d80eb016206ac15881451e6e0c3c008878709e2092c12740b180163cec07581451e6e3cbc06a807f00f602c479c8f29075a07247938f33002213c41f440eb81ce03ac15641459e4e002c79d84651e5e06ac1288f2b01d6051427c8f3f039a072c7998f2919720ac41878190828b002c79d82511e5603ac23281451e66072479491f510c105160058f3b07e63a7c1658f3d01823d048fe81451e5909460058f3b08ca3cbc01c81c3038e071474f8f291e7e3ccc07384f904a10b2e8bd800b9e82038c74f80391e563cbc15280e91e5e0bd479f86ef06ee01ec0058f2903923c9c7998365061e0b2a17acf2703963ca40e68f331e5e0c3c17a82cba34a0b2a377c4710dea3cda165cf2f01c63a7c36782ca86ef3cbc03381ab162a448c79380e31d3e1b3c7968f2f00ce06ac1b28cb90392092479943659e5e06ac1b240e39e5e0ddc79981c91e4e3ca407191230f71038e7a083771e66073479f81c9038a3cac07186ef1e6e1bd4794807b1e5e019c0d591f516291bd623a85d11e851bbe1bb8f3303923ca403d81cd1e7e3c9c79781ab08e213e400143779e4e3cbc12b8f2f035603942ee436b84160a1a19ec0d5018212ca188c0e901ca0ab679580391d3d0aae151828b1cb50a9e07293be849f03540608e9d04e9075e7038f2a832301ec8f440058f121d640029408828b051479d825900d200e479581af08ca03ac1818389049e0aac38591f1047e1c4439182ad066a075c175819100f60a9a0c8c1910e2e4754404836a855700e479581af00d2464400582a7854e2c52127c0391e5603ac0d78ceb19de448c38387090dea075c19a835d1ae1092618181f9049e0ac412087352412448c910800b2321051618180391e5606bc79781f9049e0ac412086ef0e6a3ca4891814509e213e479f81cb0b3e4d820fdc3031e4d00e67a082491e6e00e40fd8f3284933cbc07a91fd1e5a0c4412582491e663d4c39a870922460e1c1808f2705563cf479981bb067214840a2431184923ccc07a814f1a5e09d479e8f3500423c9c2e881bb1e860fdc79d922d0dd107ee79781fb208500e68128f431e5e00e423e91c31e750b2e7cb8f2c848f091c0a24249849200e2155c1bb054e0e1c0a78e9f01ca097c18891fe844b0a2416541fb81ea47f4796824b1ea648243a5873522461cc491c838706020ac40fc90251e8607ec798808505720aac06a81c31fce0892155c2b9010a03d403593d11e76470c06c41fba04a03d48fe8f2d19d633bc14592a905960b2419e80ed1a9500e607a91fd1e5a07e403581c51b8e3cc415580390496051c1208735224607ec79b90251e860aec06c8fbb010608961bb8f2883f701ac07a8dc71e6247f47968039055607e4125814704821cc491c81fb0bd617447a185ef1e721b7c89784c709e23c9c37d8f291cfa053c3c0403980d603d46e38f31055647f479681f9029e34bc13a8f3d1e6a008401c8f27060a093c14b824105161cc49e5870307d208944b083c313350926797847f08f2121423085d11e86) (q (ReplayFast.packedGroup 6 0x1924322885284f7436c287854d07ca4cd4039824904c5093e2de83e50ba9092602d805102ad091e16e854c8483184414f423f8ac616c2101c087090233a20ecc6312191075e2b98c608377072c8b341b79b2e0fe4787416f8c1e1844257416b880a1ed46b34167877218720b2c2d706ba08749f482711f56061417841478a5e24f20a2d28306f903ae28d8e02816f0ee49c540b18cce2f7a057c1cd0b1501fe20e836e807300dc86b83c927ad0076079809e802b1844993400f8ce2198c18b400d831e4e846684007857633ca002c4170c121f7a000d1f51e4e001c06d800f1d3e000405b81d880033cbc12980151e4e001c06d800f1d3e018c6758cef003a0e0c00086dd0dc61b9400687070da63cac16481af1b221d641af807b1ae10006129800701b6003c74f807100720004002400da3b23c9c003800d03d61ee40db401d84a6005400e80050073001c79381af1e5633340de8f3f001e3a7c1fc8f351fa60ff479b84d51e790076793800701b6003c74f807d00f602bc7988f291cc6468a00ad1f7000e036c0078e9f1e4e3ccc0dd85dd1e5d002e28f85251781001e0038f3701d6002c2428038801700540058f3b000e3cdc00782031d3d0056075800b1e76001c79b800f1d3e3c9c0de81448017051c0588f391e86001c79b8479001601b403f8167198a3cc42f78f2f03fa0074152800f1d3e095400681190e621ce491c8dbf0e4a09ec30d862f095e10b4207853f02ca005203fc0b11e7201fc00e8f2f054a00160078e9f04aa0c44031800482cf3ccc0dd8f268163001c79b80b11e66007479782a506221b7c27880111e4d02c60038f3708f20074036800f1d3e3cbc188800b198a3cc4058816b1e6a0fec79e93e700733c9c0de8f3e800f001c00ec0b701d5001e793801d1e5e00e479d800f1d3e0954152924b23921b7439c92b701d60c441fa8f3d00e2001c45383df1e5613c479381bd1e7e11ec68740eb9e5e003c0b340b18162421477540138546004a071c4af021a4412058c43d095d00e6007850680270a2c166400f9e8202c47a1816f01623d0c0718f3b00723cac9138f3909063c9c006800b001e13c427c8f3f002601ec7948d850a9e1f742c24013a3ea3c9c03280391e5606bc0718f3b01d611943ac871f001e13e479f84f101623d0c9138f390906002c8c0858f0b15003e01c8f2b1e4e038c79d80eb23ea11940d78459001e004c733400fa3ea3c9c0718f3b08ca00e479581af01d6116400740b181623cdc0718f3b1e5e3c5c0eb40b181c63cec01c8f2b1e4e06bc1c880b11e7e165411f87270da647dc65340e3828e3d0c79380391e5603dc0718f3f08ea1b3c79681af00ca01ac005831123ea3cbc1828f97049248247998f51244108fe188918083af3cdc01c8f2b1e5e3c147968de724121d2c1c88ca6836f33dc79441b181f218dc23e8282828f3d042458147199a03dc0eb414788fa002c0a38f3d047e4a7c06c80851e623cbc1298f3d023206dc1c88f2b007206c20dbc253054a0c440db423f86220a8415d82b91e663cc47978301070e094c37b81b7a4121d2c164828b1e5a1b3c0d8ce9f07ea05be2e88f36828f18dc23e84b30b3e169c79f8f2b0dde06cc0a38f2e82cf386474f41478622002c152816b1efa3cc474f8085057201ac06c410d895e159425940fd8c160a7a00ad1671e510036005802b004a00cc793800d1e6e0434794801508c211cc238846b08ca3d0c79f8f391e76153c21290f11b1a3cac24e82bb1e5e3ccc0718e391d3d005679391f501fa0094015800b03623cfc0a38167002a3d0c0b7848901b206dc6668e671e5506de0b381b11e7e00547a1816f036e051c79391f501fa08fc79581af196508fe0068fd31e6d00560068f371e5e06c479f8167036e051c79391f5004a00ac78b8015035e09047954167828e3cbc0068f371e4e47d40b38311047e3d0c0088f33056e3cc478b8cd902323cec39c92b71a0a37d479c85871e6908fe0a38f2f1e4e47d407e82bb05723ccc79881bb061e1b2a0b3c1471e5e06c479f810d1e523c9c8fa80fd0a9e3ce403f8311047e3d0c15d8f330376059a11fc311021a3ca40d88f3f0a9e3ce429f81471e5e003479b8f2723ea00442088f330bde0adc79841478622003479b8f2709ee3cf427881b11e7e00940158147035e3cac11f82418fd243a211fc0d71a1d051e7938f2f060a13c40a38f2723ea03f48f481b11e7e043479480250056002c03f8f390902153c6ff80d8828f06c479f810d1e52002c06b814700fe3ce42a7858c828f051c79341fb8912343a0dbc0250056002c06d80eb01b211ec79d41b18622043479481b703620bf43ff8f3100fa3c9c0de800d1e6e13e48fa80fd196506c679381bd001a3cdc27c91f501fa0a5438692b7062206c20dbc3111e66003479b80fd1e4e07ec14a870d256e06f427c91f503631b24007c00f07bd05be018807d00fe3cc41278f38828717e49e640158ef600541ef410d82de3ccc015810d004a002c0a180d91e5e003479b8f27036211947418ccd1d3e3cac3e9876c836305bc799810d00161f4c188823e82df3cbc793830f02dd050e0a18f43001a3cdc241848908fa06c20b7c10d06223cbc11f800d1e6e3c9c012802b0016118423280d91e7603dc6668e9f1c723caa086c31102863d0c797815d021a3c9c0da800d1e6e) (ReplayFast.packedGroup 6 0x31c1be4a8d85820b1c5464c398cf619f461c4df5a1ae13b25ebcdf51c062f5c19589e09c070ca41938a0a9beb27045a18333163d2fb653f84ea94a30b7418c454f8d0e153a4f2c6b30cea133e26784cd006d23f61ac8353160e29444e6410182022d544e38333164904060808a21064e2fb2080c32b0652279206fc0df020224ec195896882030c9c199894281bf23f448583291201010e06f804302010ece1d990c4977b46c45de4a2b8a36149450349e99456268416289e89bcf16c40e385a89bcb1a448b14de39bc60d541ae895a9bc72af41ac89289b9b0d4c1a789349b6f01d40f880fa9b2f1abc5da4d91845a0bea6c7c0851f7d36160e487ca8b870e541cd81ef000d019e2e085c314fd019603280671f7935c61828fc892270d3c4894d678f8235664db8219043628fa6a7c4c70a19342e28c8c629a0b2bac28d8ae099ef1b043014cf386be294a08bc04301be0a34080c101030a045a678c1a1035215849ad4cef85f60bdc11682ff00ee03043e591670ac23d62676c07d05464882675c6670ce2175a674c45b1d6211520cac519226606541ff4cd98cf64e22668c04523f248a2666c4bf028e14bc4bf8a7f074a139a65cc5251ac532ce07a80768283006c0a04ca1893232822bfc57f23cd329e8b7815893db27b440a4c8d8066008409c4c6f80320094035939c98c32cac19589ea980f18ac3ef4be19576256408a8b8a973b017c1a04b2f844e08bc01b4b2781920df206ec0dd1a9d2c5625f8b6a935346bc19789a895db128c3204ac3952e2cba558d3a11c112abe6418fef131d2a8e6ac82f0953f2be48b68c8c92ab199c32f866d0ce60daa499c933069e0d744aa4a9d86ba0d4c557492da04e2a74496446988d2155a54ed02706a62ac2084c10902f11ce61a7914c89f71a1c25e85730d3a3a6c27d41938d06064a345c68b16c51cbe1ff877f0e5e1f243fb873882d715cc249816a94ff047c09680368e2b03e438a41838ad6060a42ec68310b9188620c8620944b07cc9db49f18c0e3aca43dc46b10f5268e30888ce849f1a4c127498d8ad24bb24bfc52f27c1251e34993a2922b181c9ea48a780f23d22451c4bf27b5226e35886610cd2176c24386b3225e4f1c011485381e6416a404c6851ef5201e303933a8fd3183c14f47d38d1a41823e0c2e913451eee17191c68f730e941d784ec8f6b1b7c792845a8f5f17f430184871f711e8e11b823b040a03ba3c8c0f10fe51e2654e8aec820706d408147878aca16c23c0c05b04790a1613f8311050a035c950477b857217e440341b7836e365c1fa83f107da3c0a0dbc1b70ef60fec1fb8f0c8ef7429c1fe8efe836f06dc8544777878e14949f14771825e051a3b6c679100a457c3b186471b991d662948d8f0f7a1efc3e487a50e7340646e647338f9219e46e6864b22991c9e36b82ca8a0f183c283829e8e4b19f442947238252056a38fc53710191c5e0b192d08e2b11f40034713a1fa1712388c35f10091c362b18fac836f06dc85b46fb9fd612bc2d446f580be226c11e46f3879a0f4c02c91108ddf31cc0b189908dcf2a8c3738b27065e2d7a373c321064a2fd2365cab517c11b2603c8063240d18e6349850e850b16ec14246338b7616fc143461b8ad2139a2fdc5a70f2d17c616b834f05e107f60fe8e4e8bbb4c2c89645d582c64ed22cdc04d02a1165e10893248b2b148c1e1910c8b0b0f0c23a454f8a3e43822a5c3b90c45141e11b823b0c1e4ae21a4c349274e0d4451f44f7873613da282c4b90d0e346227bc2bb26e1138628e857322a9132e2658915069a244a265c35706a2251a247c35f06a6297223bc06d268111d633e8a2488d305cc0bc81cb0aa110c678184311e010836234820d13e111c637c83e8841b0efc106404780ba011a234c3c3041911962f28dea88c303c4052445981ca3c7c1c8941c86d3096c1b4443980c60954152917e884f02f406381f48823469c402440f87f23c82083c107222510160f790ea85f3158c09784e90ce6130c26291b905f10e2616e90c525e10626307939e80ab015405041838306062429c852f18c506260c18569031214e460e41898312060c2ae85630a2a0e2429c8493250e31d21c4c539190d06269308183830615746378569182e158c64085150a5e317424991348307103c0c185690aba49240c4856309c2137c9978c070a2a14bc2c18c030d0e15cc25e91350d3a1fc43f787f90f661ebc3a186f309f6166c0bf83eb1f3506262b1855d0ad24cbc33c8515080a124c6508be303123624737418986a62e720c1c40f0aba49240c185690a2a06248af835317090626343852f1805060e2ae92490312124c0c1838918d506262b186c10312122c24a8c8518fa16d46e687c70e5217c430a863c8313158c0c48437078231f20c4c6790e661b341a98ba2830715749248515092619e40c184390312192434e915f0ff206348774189831239bc0c0928c831306340c4859d0f76152a0c1c6790f2a1e4439987a50f621f04366869d0b3a060c324854a881f26342b4896f0ac6260c249855d12fe10144c48389878216d46db43778d0a4ce49a7867484f71a4c13d4365953e2b0a18bc60911450c4601a827f050a0ae4777430f8a4a457a17ac44d0c710b2e24b8632857f183486e42b3897e130c9be42ad8d6229fa155c60f0c810a561e58e968517)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17a23cac7950ecd03363b380cd0f2b07cc4eb40cd819a222c29e879504be2752445c32b11060cc4123886a819b033447a883f031e0cac097915310ed20fe297888b168d033647a88dd0a3e1a1c2788767019a01ac012818f065609e4097817302a2454c0e884b50ae215cc41f4811826a204433984e8929f066c00c8027129e0a8c11c49d787361d9a126c24d197d275603582531dc9273e0368e36930f183446c494f8032009c11d43db80d6097c1ed487980d621e24a0c3f91d7d248629d88e491eb14dc472c76700d607cc0ac48e18aba275a457c3b91515225604e8240911704bc5584879845a098a41fc71b10f11ede09a92ff27ad1e6e33e91a08ecf4a943b347958a4e148445e47678ece22bc47a832911051d9e95288831b2622bc19385e5107d1d1673a8fc0884b451c0c743db84a63b8a1b3c2530f6d0a0e06880bf05050a8e30788d885230c0c1808fbc84df35c482441c1842229520b2d23b14720d7c497415f8f8e1f448ea87450e920592067c0b300d64a7c512852f031d02ce5cc82fb1116454c17080b32372033c0668d34827b1a1c34488768167364417d8231173219cc4c68b11014e0e74059852f0a7214dc28a821122a6010c12584250f5e22545aa88e111ca31ec6088c57150a261c249808b000204f41dc84ed0aba31a40b18888827b022c249843b0f2a1e6c3b3874508020ffc148803d1d9e0f6c15180e504de4784676815f0aee0d9c0e9813d038122560218d91016614e417d8b990ce6263458887af0d5e08449198c1c911f1b0439747af86a20d4c49044259b222e64339898d162202cc297853700861abc8a98679084a1a1c3448b3f16822cb4522894109260f046d8442585f636445cc8673131a2c44059851500861abc108915f084a0d441a9891707822472212c6af22be0d441a98f8b1239060e3d78b990ce604bc17d8183111e13b20c1c7af016604bc5cc86730cce19c43368e4f05f61a0c36085690aba08e401081830e5e109424180d704fe17fa447c05f0e811ebe4458b9905c219cc727812f05f608cc01b898d111e1ee41d6856b072a1b0433882fb073607bc0f091270f5e13ec077488f9732199c3389163111604bc6c880b50bd20e6c1ca81ef1726177a445c12f22a634e2410c5e90bb502ce0979153253e34e40978b990ce613ac17d91530cce017c23b86710bbe208405983949043035c2e1472f8bfa180c15c93c289f70adc4aa42bd81ae0e020b5c6af223d010e8b28b990cce458c1708673025e0bec4a7804309d613b49eb8e970a5e15740bc816b1b2208c405384fb174e2e0c4ab8b8f173629741e084930ae6022c7b78f7300020af47a644fb825e0bec0b58b990086253c8a98d39042219cc0978e9709d6145429784ed0aba1cbc170882111162dec27d91b89043124c44a472f972a2df4249888e89f71a1c34e87f10f6619c433984fb21aa0f6420183b682d72e64339812f008613b42ae84eb0a5e145474b894f0cce458c17d821122a62084397848b112a2e9c5c18b8f17360f040b585cb175a1f1c3d889150806435244ac88f172a44d45c6488f911e2c345bd868910e1223e343913516fa21c61e08f8a8e5f2e64339812f00864f5c17084ed0aba05e474b894f0cce458c17d8211111e04bc27585151d2e454c438872f16260cac4ea4871892621c4584472f825e454c3978b7f078221c619589ce8e5f21c4584889507b21cba447cba71706255c24983c11b6a3ffc0c28f989043454c25585e91042223c8598b7f065627541e089ce96ff2c241e08b12911f124c24c8b8090432e9c5c183c1092642ca021c94f025e454c69c8b990cce458c17d821105c219c43398e4f05d20ee402f8477111e0a246c88821005226345bf8ba713b22e0c2498db501122e7c5d085e904be3e8478d8253008633bc7f94ba18c1e486c9b4829a973f0e6c1ca87150bbd2dfe4a7812f05f6393c8a98b990ce6199c17091631a72017c4478d911042263423b83b9042214a443888958a522c245898f8b0eb21a1c2b8923d161921c6344832b1f162752410c03710e22084448488f825e0bec02f894f22a634e45cc82e11c9e22545bf888f006d2086195882096ff04bc1dc8b990cce458c1708673131a0e9c5bf8b1114b22e9c24989511b4e14a433c808b1b621ab468b8b9509be11a244ac12f05f6017c1dc894f22a634e45cc866722c6084417086731c9e225452e8891006e26345888b8312ae124c0458db4912b04bc17d91531a722e6417086731c9e22525c9c625000d2c46097856b14af079c2cd81a8912b017c1dc82110a522c4444a8037131a2e4c249875914ae36d42b8856b254602240d34b11962221c25c9cb0916231a247c54a578a5219ec2e58f8b0e5a191434486cd14820d7c49c494f825e454c5cc866722c60bec108867316222e84733868907722e7c73e8f8b14ae0ee428a8a0f101a2e4c4a786ad06be447a73ec12f1732454c3339163174239f45884e67973204bc8a98b110cce458c5d08e671cfb36448e04e67825e0bec5cc86730cce458c5d084eb27ae253c28a8a5706be2e7c731c21126b1393e16f8b9895470d745514e398ad613ba3a8c14f0b5915263a88549031605fc7a34e2ba3122bda70cc68318423a2a709c34f14a53826659839a9c0f42d485f83eb218d2a8e9cc8115154537fe6ff85ae9c07) (ReplayFast.packedGroup 6 0x133c2a84a2b94562d1a258d13f096133b64358f64999b24341ac89ea998b1abc5c54cb98236054a5e1c6950c4e175a005c00b179e146c5e14973a30e25ca637d127053531a602981569823055c659815497db4b8c15587158e2a0e525d0c4a7093e036206ac0c501aa07d25cfc35706b224725ccca6b06a22dba573c35d20b9293e2ad86c28997132c573835306be293a5cbc035004208e25cac15502b2013c879423f8a6e07cc11f41058982157423481050aad2e4e06080c50b112e3e06092d6971b1f044db494d86b2253233ac6830d66130433a4b819aa205425bfca2316fb0cc457e4b7b8aa21afc33a4b4793f2147c4fd4b3f856e18ca597c34d155904de35e8640824704dc0914b2d8ad22c5427484e7079221aa58ac569098612d443583cb09dd2c362df8b0c9623162c0e58556961b19bc2de886b09d1234e14c88d305352b9e1ac84ca9147228c5734b09a7b213a2576c8a30a562b9e1e88b1495cb124402d8150807304a401c4a5589822952391c1e90e452ac60a2934e94ff2b9c5ea4123824600da172c2e50635295634186b3244602ea522d05515c928968eb892e93fb0d641ae8ac693cb1aac64549d78ae221ca4eac211021e17c24e7c2dd22a6165c8964107820e047441f494f899220fa31fc63b0c7e18343cb42f98a6e0be24a0c60d15d924862958b1492370d7c9c748f58afa353a3c3c4a30f0d1f0e20187c28b3707a43ee8e27057e166a478c12702a910ce3068a10826704cc04e843291d30ca498f48e586524c42471c3cd076d23762b28dde8f1b18a431580d888ff18a43c6847f0fbd235e14d911911a7015c11d48cb8cf6351a464c05f0969060e1dc810f12c102ce09780b303051ca63e3872925c1230e097891a917b04bc8a944c5852a00da21ac2950ff910ce2b58a0f09d213140d3442f81c6181200cc019086610bc21a8ea8826715ac50784e909de131426188bc807304cc01c48bf8f7202d245ec3d100b2069a159c66f056522e60e4901c821715ac38f81290a6e07a42d5810b034500360068df4912300346c7488b801a2792267c00d099d220e0068bec8b8700342e14067801a019a0c1c00d030521e60068ccc90ef0034597486b801a29fa38ac00d0e290be600682f8840700341014107801a041a431c00d1e8920fe00692f484f7003413d4839801a4eb21bbc00d06ed0e260068388905f00348f943a9801a0ea2003c00d000d00e60068038905b00349a2482b801a2e5a412c00d24ed207e0069342903700349d24817801a440a409c00d1ed1203e0069338893b003424e47fd801a4cd23fdc00d23711efe0068dc68f2b0034662477d801a1ff23b3c00d0ff505a600681688b2f00343be40d9801a036201bc00d006d12d600690d6886308446b5436d878e0db41414425824e3292189c61106250f6e1e3877706db191c3248d7d0b890a0e902900884f316ec2ef419b8ada42f20c7ce251b2105ae308809d053904f62cb8d6a8243003426788d7006d038e006836c81a314bc50740cf801a4c1a066c55f067d02fe35690e680db0f2430d4029801a04c4090401988623a92006c7950ece0e6c0068029003217740a582fa805310940064019801a24848a38019031d009e1f7904e803300348a380cd00da14e445e8e0d10ee248446e86810336034405f80290032009c7d38d9304720f4c46485e101c604f41e188cb060a1264827406d801a24840668539228e00344168e0d0d024cb44418dfb118601b4014801907a623a409e83c321d90336700800c80d719143268d1880870f0c6ca402586a61abc392400d819a033c0b58279253620e400684b50506237428a881b0916066c035802502a207442ce87bd06f6010c4128e5f064a32e440f882b1bee4d94a00914880870a0c41f8042804b052c01242838ece0f6c91b8e3c801b23940064279819e09e428a816b091603343b384b5004a07440f9828311ba063c41f859d0f7a1efc1bd87a50bc620e472f88251ac21a72012c06b004a00640a88e3d027220fc0c744b58ece079c4eb42798ece01ac9cd84b5019e239413c44b598de05ae3b3916502d509e60cd8df70e024d920b5c16b04f2033a1b3c39b1b72074473b4279a536034405f85e3096505ae3b380cf091603340cd88390f2a23746fb93650a521c04467839b104a20ac0e884bb0b3a1ef41bd920f105d033e0b588f5019d04f6036806b1c8e3f2c4a08fd4819f05ac41f84b506ce05ac066804380d6055c28a876704f2063c17d91530086084409e80cf101e0d4c4fe882e819f033c3b344b586ce05ac0668767019e20e21b3c16b107e05ac097818e82d701b403588130ece38943b3806b02a2079c0e883db02ae14f428a88dd02d638441b3881722a60bdc4e78571096a1a24441481790d6230c08a8816902738440db43db8ece01ac0f9815082d71d9c0b591d3102505ae45f806d00d6033441c82631c2206dc3b38e250422033441c8367022a218c43c8891091e238c1e1816a86cf01b40358e151f3a3e641f78eb4819b1d9c036806b019a1e5446e83670d820e541cd888b07b6126424988f1117218f42b4856d0abe3e4c45f8e11102606dc29e814b139e385417b811510c5222e06683670ece0e6c0e886bf0f2a237424593651bf615a446988bf0976148c2ce87bd06f6483c4714367849601ac6728367129e)) (q (ReplayFast.packedGroup 6 0x2c19584310d3a1fc43e4837b01d6266418740eb865603ac218c69906ca221c4f1430f8d561a2434c830f220e2f1421882fa81d71a2405b800b0d3a1fc43ea87c901d629344018d6b12a608449928ac881d71a2405b800b0d3a1fc4075887d17a103ae34c80b70656294c344800b0d3a1fc41bd87ef064a1aac33c8c65021e200c4ae80ea94a7441c4ef81271b22294a52dd1cb176d29361bd8999821e049c1928abf18ca2b0243ecbb9240a2f0205bd0d30d1202dc36ac69d0fe21aac36a4295852a0bda0b5c4c126921c6a05bc6890d3a1fc43ea87c902521a6440185b521c2374c05b821107722b240b591cb1585200e34c89991a6a364408042a38d66156c15140b7816e200a00ac87d10260052518c60f0186255414c49a7a42e269c10c8a3081d72b0455e80eb157d26361ac835512450d2e5ed834b16d925ce8e58de292cf12646044953a1c216d430e8211077205aa48cc35906ae24624a5c359069a24e2488c35906ae2442311c6810c450a563398294923b18348a147238a6e1c8a1edc52507b5033635980cc8d171a1c345484b86a2363a408c56b102118862af8620907319e461c48098986263238bc6af0e2d104633d841089c31ab427046438d2e20e221cc0e508710a2e321828a87131a141c446239a56202222cc25f08b10da601f8368856303a46574011856200422fad36d1bad132629086228403259c540416b82d617d43ec418f8402221c059818f05ba212c1ee915322b21534108810f1296247c48e8d6b0f9e1cf44d28b90831f080444380b30992254c0c79165170e0d444b3c5270a5229da4afc9730a4a147c4b849538992221c0598a4c8993221c8e9888712a60804059895f031f221c5a08d39019e0f942648693031e143a4a9c88701661a644a9812703ce459429e815492a7221c10080b312a6257e48f894b160e24724a9c887045a36446cc82629297252c1a98cf29297252c1a88918923f247c1af835112a5247e52d8353123d221e10088870a2a257c2658bdf0ce620342938a5292bf08b4395906b12b7149c64d494d92be25344b348878402221c265895b22b24c944cc8a4104224e5a443c201045a1cac835888719362dbc583d3dd0c92477a529ca5314c60d445b34a5386ae0d345294a4392760d7c521495d8b6a2572536cb0706a624ea530c96306a62db24b3c95f16d1257625c939325cd256e4ad8a6d06a22dc24adc357069a296a4a4ca6306be257248bc91712b60d7c530491786ae0d6448b48c585f20a0c64d42f985f22d941a9895a910f221c5b8835312cd221e1ac834d12a50be61ac834d1291080617c8887118a4e346c8822d040213ec13181490725231617c8d910256221c308897b019e08b49c686670ce641ac4258b3307ca38cc68c488785f208b4835938d0ce238f41e6884b175e199c3398d91025619e48a687f11a32391c06788c50d3a1a244434e4787ca4d8c86f857d25a938f617c822d20d6212c59991651a312cce17c884b22ea2ebc116906b11cb457c47285270a422cca709c611280935c61db86650bb520fe3498671107e203a2ecd3cd0bb1353e30686409947328c8af4b7987860f045bc454b8a42152a05bc0b70f6d34a610890e085f30be45f2c2dd23d92d760648e02907f0f942ef47c38d6634a4263883e85f31f0c8ba8baf05f202cc8af8a4d8a42501a17cd175149a14842938ca311a20be46144a4d975e457a3e1cbe51c264594625904d1ae2353c1e18b5d1632293490587c29c27149c6b8cc4b167a0ca48b28bcc8f8709c45a587c320fd353e344869d0fe2353c1948bf29a9f1f246ea8f8097cb2ebc5f28d19975e4b048af86490d12460c59e91df16ad2f9629780b3025e0bec4b082110772447c5f28b570a5247ea67dc12f25fe3d92651d23f21a5048e09187fb05f50a5616f8123052a203a637d08b0dfa41b25b9cf551781033e40780ce932f35c447f835f132d296652c8a3306a22ab252cc35b1c252546094856b0345247648e895106be296248ec35106a624725b7cc6f12a20d645b74ab7956e2dcc5654ab7869a0d5455b4c6f869a0d4c4b240cf903600c40674c4b825e35da5a0c23119f524960a485b0921f4734487835112492b8e292851b15c52ce659c851b168128964fe8a24973f358c4d28c4a973306640a8401f803e089c90a4a6b8c1e31bc9d949cd939a26e24cccd4f173124065cf8a6b12c923e64cc890106ae23e247dc8fb06ba0d6c47c48fb91f60d7c4ca4b0f898e15448ce850a956736140e48b0f05ed04c69ab8ca2805304c41188229005104c689682fb0262203a51ccd1915660d4451c4029901e00a417b4a419c7a0d5c1a68a409c7b2c1c1a88a429c2b0cbc58f4e11a69631824e6c32b065227326fdcc6f053137de078829a99df33bc99b434b85b209c40b1834a820b041450747018c221c02377c6ef1765295e2b5812914ad37d629784bf0ad201b443581469b8f072c2c54db1901e048c17b4a6b86be29aa474c8e9169d135e32684d693330d7c1ac89989b2b2c7c1978a9a9b27156c23445a58b4a0e6a6c7c35f06b624926b8c35306a223e26b0c5210a4e308a6a7c34d06ae29622cdc68517be049c336859a981f0efc6074d478a4e2f1269ac32523b918fe0f0838101ae189c31f4d19869e0d6c52c45d790c6175a68bc04d035133be079829a968f) (q (ReplayFast.packedGroup 6 0x454c34d48039e3a3c4c2f78ef08fdf1a9c3f5c6a30cce389417b47d59c4a0bea350c0e501ba04fc00046178d4217b41f58616852b0f2414a41d783ae32123d2c671076d1dde6228c63192212e496f4725a1ea0e6a0ebc1d718e50af606b919e815f073415e80ae8e33280450f921914111b568d48ffd18611a6e15e84b28cab12646278c3118ee18761e192db20c5152e3678151036243d4292c4790bbd134633e86cd0e5a0f0c212c5c50ca2344a0cac3bf03290c3e094830e877732ac431882c86af0a2c8af41878d0e147c8af4017802e43da048ca3101421fa200bc01716ae0eec00b8679012241f459e409181220d5c55a83bb002e061c21286d50fde2caa0c3c091002e061c3ea87ef09a22c6c324869b2401061e0c386d489a34f743ea4357956a19541dd86ab002e13445928b3922be0d5c3f78a4689a3005c55a86550776024435588e50e3e07a40939325042250648704425884a29021ddc09119f63fdc00b8091077618743558679239e45341dc87f1124236543439178877714dc88d81291b2a152c71c434b877203aa048cab5002e1aac33c8091148220143b183bb1baa2ad43d28017163a0ccc3bb40918f4a2ad41a580170d5619e43f580910a4a2c8c5a683330b6a473c38c89c522ae134434d93932719149600b834b156a1e943f580910a4a0eec38cc6ab25ba457c108864905f6043c39240918d5619e458e8875166e0ccc4df86d11b221cac9c68719021e04ac49f8b0b0122203c3108b348fd71f543f78b230a4a1faa3f7c34d06661c7c39589cc8fd72c1c59247d5963a0d64199893f0e5626fa3d2cab50696005c355867902021954868869d12ba1fc4520914c8eef005c3d246558d0e1a643ea461d931a2a541ae893a869718741a583bb8d320eea1a5c61d002e1ddc32a83330d560d2c38f869925ba084417d810f169e005c8af828b0f4b221c4df4777802e18741a5871f0d320eec96e821120d51c7e4a58a6c8dab2444521465596462c6c59283db16390d2e30e80170cf2049c1a5865506662f7c99282d304224b7458989c71b22291c1c381ac8cab005c1a5861d069a2904395833313990d2e58d834b1649187635580170cf2187432a898d0d9a1cb436a46558caa1a641b28a971fee0f6c88346558c3a005c35586792236195440287a5065e2a6c94c91788dab2a5c8e58ff68cab0d54553461d802e2c6c5928a95069624ec1ae83c1239d0d2e59183db163a446c58f92910a3e0d2a208c7f10f4a1f2420840178652005a2bec0810535005e00b8bf283cb171432884da82cf0b2c51b8fb50b320aa40d991ba802f0ca400b40df810a020414e401797de2ad400b80df02022f3434493dc820315a43b840eb8a5e12fc30d40df8652005c06f810101d6061c62586ab0cf2132c366872d179a059c5df41878a6607a409387dd009a054a0b3c1e517dd0406194818681d70ca430e80eb02ce1aac34c8679100a0cac3b188870202277c0f289dc830f0c9456740eb8caa059c06f80170d1203ac4ad869c81d71a243f8857d0f9203ac9ee87c901d619e44b28d47030e2f722bec5330ab615f458746558c3a1cac630461d8d322b0c0b386891a6a1a64892834b878218720b3c16701be005c49083b91896473c69a416781be005c88d8c4b1df104f61bc802281bf0ca409e8699263e037c0b38017027a132c294896314d21aac34c86790d6e0d943a6812f01a20d2a0b3c329027a005c88d92b081bf0ca406f8655002e04f434c931f0a2a1a640978d9112c20ee48e7810081bf19540b3813d0652037c64d852514c1037e34c812f1b2223f406f4655827a1a64294836482cf0ca409e81670e561954292832b13c51956395801722360cac4ef4167802e446c09e869906ca1494883413d8d121b5409e80170caa059c5b7418786f6061c6b141678d121a743f890e1042223142978166827b1aac344915f0caa049c34488030d3a1fc43e4813c8cab1954344869906ca34d48838777152d195634486d5002e446c344869d0fe21f2438f40178652005a212c1e90849059e33c812f27ca059a1e2c52112e102de5718ad90a3e2b6a00bc699002e02dc1ddc887020102de1dd8017016e1a2434c86790caa0f143f8869d0a361f564438bd68cab0cac32a43c58d560f1425c894d16e5195644389de878b16d435587c90fd635ac1698a48830f1ecc5dd919b030e4b0a1ddc01719f61f5216dc563025e4bfc27440178d121a6400b8d3527ba441a00bcd35064a216c42b8859158202dc493832b0faa158c29b86ab0d121a6433c85210992438434e83b907820f141dd87f10fde139c56187c9162a19540fb82db1236005a32ac6ab0b6a171493d86548fab02dc34487d5065625cc86986ab0d3a1fc43e4899910fa328c4808dd5129121f6869869d0fe21f244a9837b0d5621f465149998d3204046ea89de92e71f5486980b70d121aac33c869d0fe22574265914c92bb04bc34c8d9120d634a4080495397a237545e0487d9b22043c4d28c9a8fab02dc34490d3064a249c34e87f10cf24e24554471f92e628920b3c5b50d561f243f58dd3096e368205bc0b703d2159c0b381270352054444382fe82cf0c9405b8689158234d4290869927ba441c094853702ce38e2218c3a726290c3e0f485670352025c652871f0a6e376c71c40eb94b62f1205bc689016e) (ReplayFast.packedGroup 6 0x8b411480510b762f9469c80cf0c7e12ac1e686d50dbe4d7c3c6908703921a6a36ac5bb1ae20f8c1ca86f10c0a001c1cd463f8b76182420d842f980e09fc1b741db8852098c00486850c7e10a40ed8268867b12bc23e882f019610ba0edc42904522d0400486b122ca1b5429e81db073607bc0f0815705e6252c8f68d39019e1e3477783cd036d076e214916516820024255833d0c120e6c0ed81ef019e1e3477746d59f4e10a2282c5051dc60fec827450587fa0fdc76e44298852141234dc69b04a61b5415286e907d640141868fd68dd340041868fd08dab3f8480682a506191a8e8668c1918824a3c641469ba0b241441f590668a0b002428286850c7f0ab41cd81ef03e61806303861f122a10fc31e45058a0a0bec30087770bd21806282869a8bff3c1c7428f108a0b0e6c28287ef0ebd17862ff8601010e038a282c5e90d0a43fc1cd80090b760e540f7814b22a60bdc15e87410f7e182c1198dfb11de180c20d880e836b052417d409f80ba0f4a004c009013e06d4238cd9922ca0e6c1ca91530c7d06d604f8471073644b428286670d4606d2238c09f08e2141617b86670d4605440f9853d02ad11c61ca8009013e0e6c0a586a703e60ba422f913118420e0c672885a88bf35245f6443f887e4dba04fc09f124e367204fc0090bc6027a17ac24b070618f430683cd0dfa1b5412b830519923f8204fc0090bc20bd489682fb021e04ac8b2839b072a308429e81ef09f61c649d9809f1a0226844ce850513350bd62f091650a7a055c1ca8ab300b600242f091650a7a3084352839507360bd422f913125020bcc38c838308e206dc36f8457041a400483d8fd10e424142238c7190d4a18bc34282e908e21f4c37444718e2211c436acec508130c142044471854a09ac01d885885eb0bcc08e805b073607bc0f0839522ca1a146a4822b0c1e0bd42cb80d70c4a41bc2de847124361b542ef46fd9dca41441fc906684af095c37e83350e121b8c06e8f6307f23d9a2f0c5e10011088e12f82228e33094c12f8ee48e23200c77246f98df20c141808fc48df331b482246d58cc619945d086ed11c50bd63078d490f7e001c14d8dfb05ea486a135c0e504aa00661688e2100e100268b280091b3a006400486d5022e14f41358429045a239441c8c891512262c62d8c3d1d1a418c3d38710885338246ce426b801209ac1308d9c84d700246ce8e090011045e38c88750e7d00268b28429001209ac00c86d50fca14f40048429045a3a3408b86d50a97247c2a58c94822f08b45a0824b07060ba417e83350e121b8c37c8405013d009e01381168853459421482fb003238942ee86d5116a32244c58c5b187a2eb41e184b90d5e0d4c6894429916a084400c84290fcb380400491651f4e14f23eac7e50725152e8c1915e80130024700854b05f617a43bbc1b5122119566128c948a97002470085e90ebe0562004c0090fa9117e94283d280131ddc1088019001210a662d8c3d0c3a3222004c7eb116a00242f4868d1bd20e6c0f7814b05ee19c43a083948013002433682f7029646d493240e788be10a2004c5e9116e006429d868d046608ac14482e90706084449f86df0b9a252c17b86730a960e541cd84fb156602bc0f080090ab20e0415080e7129a1954649494d9e32490c768494b8d0a0bcc08e8470927f1a3471282f70ce2177c49dc6a1072922de7129152900741441f790588fcb0af419e87e50965006600c8803116e3674472c69907060ba48b28c210a7a41b41298e09045a2394851830126ba31ba472d06d22622394637492784c23822401c0190d32200c17d88b7124e06d60f9814b0f2630848098fe51e4206d472b906c924f1a64488d1650a7a056245bc8b50031102619a86fd0eb63ae42048eca9007006434c88b5116e063c3afc1f30a7a3084790838305d2097c3af82491fca3d3c401475f81ca097c1c182e9051241b415282c90e961d7c19a88e5860a3f92121c0e5054a0b243a591e12412090a45bc15900321dde34c8776916b1a640c785e890b73f94401d06d060a31ba3bbd1650a7900668b280190eee321a37ccf2101ba3dd22e9c6e90bbd11c62e986f9224211c23e9c5d30df100667d3871900321fba38cce0910b5045e08b8ee28d430af49e3401980321a6e17d8e250bb90cee6d68d6a822f3b741f58ede80331a348a28fa707360e540a582f709f61a348a2839b02960bdc3368685072a07bc8a986710e821f4c15e823305122acc8b2869b03c214541c182e900320204050877d0f9a001c1508445022e039e12f833b0ebe1c243a586e30e321a8407382c88e3303949c846a19d9e3e3a08bc8e50446200c1298719093228541e189fa80331a348a2839b02960bdc33687d3072a07bc8a98671057a459434d838305d203bc18989270ba2001c35080871222006408b88b5093222da493c2e90bbe1b7c35088e50446094c10647d3879a377c22880ee8e831d0469c8021057a001c3e94027804e0fe41f9904a804f009c82b491b9ec20fe47ae4001807a00ec00049119d4a3aac1f58ea68d43097c35048fd9de63c8c2f78f148447088c77048e59dda3c2c2f78f00918b0fe41f78fd48d431a8437187090675221e02e805f05f5045e7688ef1022e3ad243ec3fb07fa03747b7487584c2216e2ee814d05f521660208f708d370cf41cd83950296)))) (q (q (ReplayFast.packedGroup 6 0x199c169866d0ce60bec095811d021e048c37e8d9700124d342658839040218044028763192a3754648420180124d341bc8477079a12ac05386a32062426c7b5828f04011bf600484cb002e11dc37488e908511ba634286e9010e108c06746e9911e11a236acba7035a2a12300c60114f11b26004854b002d1ae617d814d04c517361f280ce8a0b0d8c2e681848853456c21444778d0a11c4304872e885319e48a687f1030a1a741458c3a830b1db42688bfc824700241bc812f20d60bdc11482310ce6199c17086b922c64d3436481231012107c8ed8109030a14bc21484770a1d061612e85831ff63e547b681851325107e404855d0a0a11a420f8fc68d93109c4f646b9825e0bdc170867320d608a400480170d921b5428a852f09961ae236ac2f70ce2199c33686730d0a13a421486c10daa1cba364cd530a0a048a35cd17522b6457a34dc901122e0db4335c9191291192603583568c0b425c83985ef2149180661e81ad17110be61b682f88b9b01ac5a4433f8d620cfa2e1c6b3149d12be3018c0704fd0cf69dc84af01ae09fc19e4597a03e1be459445558cf649022a5c5e30b76245430f935e8a57181c40385fc8a0b00cc2ae842308d1123e35686af173511b6310855f0aaa00da233cc59255631aa207c4231b2510268ad847518890e0620d836e8677170430242b7a53a154a142c6af175109766438c750ae6318a027c04f05f500c614b829f0c160daa004c031001236648a9400980620974704803104ba014469c800904c20a1417b8947101d0a166cc803084bb36740184251904620c44198b21104d00c68e980308467303c61b4223985e0efc6044031a2ca00c20c7c52b12420e9445140e78d761acc35c86b100464f7c0734031806219b417b86b30cc219ac0048395073607140a592d8806300248a38030821b00bc1e980e1810234b404380bd0196043422b403197ca00c2056d2dd192102963d7848f12ad00c600480a5015a0e5430688cf073634e40e28031130e02cc1f2826b01c20bec17b83810ce2203c0618627056e08cc3008cc1263a456c0c782230a95063e8ad899704a219248af8a2e81c3002405280ad073602cc0a580e105e6016c30688cf072a09ac3498685031e443c28687e5096e08148428251263a1c62111c253044509465148a05143a4b7c51140e1872a0e6c30688cf225a063c89b40ad814a34e4018800907ce0f9412e82fb05ee19cc33882e105be038440787fb0466015c2f4833b07ca0f9c22b840f0a0205440f087ad03de09445ac878d050a02b212ec00900620f9c059840900b60d0439282f300b609741f286850b2e17a411c820909fe103a204c00907ca102219dd0f50fa90976342826300b60bcc11487e50b9a09a20c7c60d1f2643c431e40319a7200c2083c527283500c600480a5031e1834467825d05ee44b402d81070062095c31285c284bb002434986710736078412e92710bbd09ae2f18268831f0024349818f08ce09ac17b805b020e0824410426b84d6063e00480a504c608a4118810705ee19c44078009045a0c4410886930bbe18540c7836f1275063e201841b031e324419d8c94820f1a14179810688cf09ac89640a5814a091c00440a5814a451c0044409a25a04ac40742f591de18b208bd0cd1832124c64140a585ea34e412580b3014a12ac004838305d21a4c20482fb05ee3644118867105c20f348ed880f07ca4d8c2ef877b02a21eb408b44099a720024342826300b60bcc114810685eb029405985e919ca12ac1e6820d0e8242ca135c5e90169029600491470149097612e8e3705ed09760a5850a84af1a4c43185de822f009c31f830504ae1022070c88708ed0296004824701660f341cd839503de002415e8797038a0e0415d863d0c0e0adc53580a505422acc059862f07060ba417a82fb02ae097400084670a0246741358117123611b407081bd04be1b22070cf770fde3ecc7db80e11f49119e013869b0f09097636082e908ce09743b287eb04a61022233c607106a46745cb80270c7e092c20442f58f2e18f40f78a6b014a229c30386c10c5e13c41c1814b036e467412e850504960bd43e980e508cd14160db919d114e200c07286e90a0a119a374c7190dfa083437448038fa61c6447e8a288fa71f4c1004785804e200c1f983f90f0a41da401c7851fb11fbe7ed83f91f991fae7568ec11d8e3af47508eb701c23b0a3b2c1171dc63abc7648ee11d46038476e450584a61412233c505054a0b443a586d323c247c443e87eb07ee3af478384670ec91fae76181031da11f4e3e983f71dda0a3475247118fd61c441f783f921291fae8478ef507e642323f2d02f129e00da3e9ceab051a3bc23bbc6b10b762172207c40f0eee0fec1fb8f1a8eef3c241fe90b28ebf174431e47418e82124c24c89f28e83286424a89ee86ef1a4c4a3886306ed00268e98008852b212409a82948e7f1c841e68141089e04d440888c909d1103e85a840f218d1c862b5856d07991c5638a839a84f3187c13c47119dee0fac77d40098166002236ac887010e0e9c6d845f78bee177a22fc45f07351a6e182863f9f96231431f4117822e41a231fce431d7d10a697f84ea83b715a422e41179dce0fe4829400980120bec6cc81da8013076c2148117001111c6043841b019d045e8b28117184214f4130847100ea) (ReplayFast.packedGroup 6 0x180408482d904630f0c8494201808e002404380290836005c20c803305e608042f2868d046108060048379269a080450842f38ada111c16fc127034d0806336889b085609848964185808e061410082db81624742116c561262a155c2448dc684030614100804716822f7c09386730ce20b7c1709193079a0edc40f9121010a03249498cf70c590616100800906f2011c5ef872b264a19c416f81850a56005c9a682f30e7e08b416d42f38012011c5ef86710e56080416f81850a56005c9a6837900122f7c338872b05be14ac00b9325024e008c34282d905b61c84119826885b71edc994909285b318d411687210d8506160239325030a05be255873f02dd06160c28047016a2f7a119c04d26f1061628a8047264a098400481270e562f7c1bc820100461a140c281410e421b0c30981510c5218ac40b418580121edc0c242238b8214aa100c0470402049c38785e50403011c9928127010e00a41d38483040205bc256879700ea056a100c009008e4c945ef872b010e00a41d387b704460802116c63704c21c42111c5e30169080628a8185895608441bc80b504c21c441b1934d16920f0c7c5864504220de41308711004e0d8c1808a41030905be0db8261014d033e9fb93fa814f381c05390b307e242b2053c3f707da42ea048c423076d011e7d3804701224e3433688dd0122011c9c686670cda19cc6c8822d0d0a033c0b780a7006105be36080c301ae098c0b7814d1249033e14f80a78fb6098a048c047271a02440048b4105be088c116906b1b22043c1bc80a7019e005c11482df045a0804308897b107d08a629e8c210b06097485042018c224f3414c40cf808e08b45a08091271a19b46ef861112f6033c338867308e23bbc1008451053d08061db80e18ba20992053c363269a2d2420483c309ba1ea439e872d0ff21a7432385c48123011c116906b271a364400483791682029c00b8091269a0f342559329211e1a8c866814b155e406a053cb41008e182c4bd80cf045a41ac9c686710c1619b400488d90ade108c2fe897b1b22043c170867306f20f341db85d1090e09a41bb814d18421be438f8379214614149a64047808e029c070853b0bcd0386053804700120de45a08685040235bc15f84a301c2183406786b30046005c20987ed269a49ac21542018012011c67d8839014e152c08485e3079a0802084c017269a0422100c009002e4d340238cfb06f21bf484940e199f62d0423888c70402033c11485c1085d029e02382db0012029c0568017008e33ec41c934d021233ec41c8baf099620143d38763002e4d34070821102474b7464a40e190720bec896810f05a608cc30040ad968211c42dd8201045210ba053c04719f600241bc8b4101c20d8c16c853b0bba1a9c8a2822904c20f340538e2d198e0fec70e40a7814e1a142e1868f0246184a053c00906f2029c1b180ad09961adc3a68b5713122ea42ea8c6a85b714ec93442d981c200248268c908247033c2678033081d0386091804719f6002426580e124d219ec00b92cf100a1e9c3b1934d0dfa360433d82fb225a043c16981e50c01048e0238cfb00121454299853b01c2132c00b92cf0dfa473c09140e1808e0b6416d92690b762d0434283cd05e608a4214855b08ee0bdc08e87c301c2033c89080bd07d20cf42d88149036d11de35886730cce0b84374442984220024265915b19c210a2179c00905b249a402382db0cf616ec35884cb16820bec896810f023a19cc33386e922b620143d382f30852149c1e184db097631d2214cb3d00123e046224409a69a149c5a442f3879a132c1bc8429269a1bf484842d98b760024023853b0a6e145426582d90422061435786451b2e2de47c54185830a1bf488f42d98012011c29d85370a2a1ac42658b4105f644b4087811d0ce6199c37484290dfa1022119c3c303c908c62de912f0bb5080635882fb225a04ac33986670ce211da023cfa7008d048e61e8c1518a2316a084cba716aa322416c86d481c300bc01985bb0846133c23486c1095d011e10082110012048c26580e1008e0422111c46d0c4200ac40d41099b2e20e464a880519221d8c8058c44808f152c02340e18d92011a056c6af1a0625645c2808b14bd011e00482010422132c0708047015a3252023c00901c24d34100812306f2011c1e684ab02121a8c84d908f0dfa4fea084c0090996048c1008211045208c40708d97008e088c25583cd021214f2111c5b30b821554473881a82131ac4004934d06f21a1427f820100124d34091837905e632442e686fd04c2424a070c0090402084409184cb06f2005c2c280470212038498e8e3081c312ac1e688e92122426c0c282330932088a023c6b1046208a434284710c1210bc33886630b820bdc02380e1103510be304842e8213048c29e80090996080410880170b0a0f3425585bb0012005c35883790d0a042427fc2f709fe053438841098402476c28a81230012005c358823109960de4339866705c20bcc374915b021206142e6814f0eea26222e6c23100121c440a884270b9916161b1931d26b1080635c912d05be19c433382d30cda19cc17d810f0012048c265820110721b249a68d970e5e180464a86d5263a1612397c009269a04ac08e83790a5611dc37485111026324437e941121211bf61e083c317f5080635c912d0ce2)) (q (ReplayFast.packedGroup 6 0x170433c8529190a0ed41e091cf190203f4082915b011236ba300d1650baa14542e080290bce14a45418601043a192c919460193060d74541821d0116155467c86ad1b4e2a2c63345f58a5230322f3c52915ed074e0e991ee8bab175464e85d5005224dc2f0c353157517562e091650baa10442f086af1709178660686790d9a0c948af81870e5a2cc43238c030b8a386c29788af08251756014841115ad17062e091650d32033c2e085d5235617542e089891876045432445d58b8200a457e45c1a2ca4b042ea85e106ba17044b745e1a6b210445fe82ef0c9110461e084110d3a19143b645dda6b2087426545d5805245942e6caf715c20f6c56b45c380522b841b68ad68b830db44bb45bfa0ca24dc55d8cd90fe116ce29b8ca71241166e3e0935889770f0c25d458b897a13a22c2c5e304c9158691a92028a57193c88f4513a3563f7227fc4ff232d1416421833110dd13fe198832b154d05ae2ae816a841f16fc10743818b820e02036c4c300d90be633d884e81770be405d44e986a61c5a271c6b316f513763408e1889b726a45de44d78fe21fdc393892927122aaa269c35d069e23fa267cc8107b630fa265ca8314ea0f6c53d44bb8a4e4b2a257c7910fe6214c6ff43bf8a4e0efc1c4448390262d1a23bc01b102e4e12238d15f08a71aac87c8e6a875f434c19783ae88a312fc2978882871319e41c487f10d3a1914936438986f60e22223c6992655002e0058333145510ce34c859281471bbc051440989821574204440f8a52103a1d8c4c10aba0ec433a442f8ad649fa214cb03069e2eca211c68706622832210c90f10960d74489420f85c6083a20cc7e5006e19cc1f28512882712fc297869725b108ce0a68232881f148462944098bea0ada1f6c51527350f8e1ae834f12710ede35789da876b125460643b18f960ada1d7c52925dd0d0e1a180dc875b4c441978d048713135c8a6437f80520dde502851b14190d8e2938e7e867f002419ec0291c210cee1938bf8862306ac7254295852a27a2128c83d1052209c28d82508613133c1c442f980521a141bf42f38a5e2582176c5bb05d90a565468bf5151a0a5216fc7291ad50b6e4848907120a0f6c48142d9920e0d4c4e94295858629ba116c4b51ec900a65f28028833308b44b4835316e905c62b684cf08321fd498a817103324d846bd428da29e12440d24257892a259a127c67b0f8908c654491cf150908b61ac834d12ad088e00d822284532d740074091899e0242111c02f07a64e020c2d14f26e2154a0a1c01d08a904d65bb835312d5041691281048243158c5b58b0909c504262b08cb481872e241a68bca816b12242c640b199360be45b740ad89d224f433292f8811b00ec22c404780e6098a014c047011a166c01440659f520c1480a4029808e2f7c0048379011a3e9c023856702fa19cc17080b10e56049c68e81e900521f740d1815102aa013467580b5015a0c44084801727064d348b393150b3e019484c9023213e41d47e481af08c646f2058c047011a049c99281e90cb1028e9728c84811b011c00480a30052021400d802b011a2a3c36085e1002e15b42b0936b1f4e23b446a88bb11b64b1446040a3808e028c04680c3016204d41d28120826b002400b83790f6e0b6c9a68c9104623112058c6070b8202c42fe938d075a2002061c5e3014502c60108033006a3bbc30382230bc2108413f80c32625028e04680b1049e028c02380091dde005c1bc8fa7269a04841d287b7184214f4851412190022f7a058c0a3008e00240468eef002e0de42f2934d016204241d283e50fb21edc610853d062232443029091078630f2058c009008e02340518eef002e17949a683790d0a02c414a83a70046284445484490622325c0908c210a7a181484d849918fd04860108033005e095a058c5e50b7a008401780350f6e02c49b183b7099e08a2058c5e5004200cc017841904ae08a2051c0b107620e9402387b702120234004837907ca0f8c25580a3002e3e9c610853d269a1a8c84d40a3804200cc01780350bfa0cec360860b04fe030c06980a305be162c09040b1808e02c400483790286008c0c28685026906160a1804702de2f7a09ac721079a04d46c8930482df19cc3d24143811a0ed40b78047074e0ed40468142816302342e080470162177a0b7c5e52181050e3db85df0cce1a4c896853d02dd0236023808d021206142b68a8f00520e943db81430012005c1d7837907ca3e9c9a6822c830b011c046810900120de40c28029010a2a3c360856112f60a3400b8fa711da235445d884d1126357c440428d951e021406484870d82245411a41859f4e011c04683a50f6e0ebc084800906f2061400b934d07ca08b61168228830b011c04683a50f6e00bc24383e50c5614f440b88f08213021c1d68028811b00241bc8047030a042401184330119080636684751a261cb4269408d9f4e02320a1c6090ada4e043ec8029015317041888380811b00241bc81090046011c0c2856d02fa1a141258ddf067e284400b80a9269a050c2298449192e2f7c99286670ce2176c1308c87093241c47b58efb051a02320a1c04717be049c339867125260edc0144109830a011c100810924b219848e84109808e021c01480350286061410083090012106c00b83a70f6e0de4342934d17be4c9433682d31072) (q (ReplayFast.packedGroup 6 0x19c22b3c029061e159c9dc83151172073498d814d04c60eb434787f10f920844141c5c70c8e0a0a27fc4ff0d4f00a41d7868f0fe218d4902902c89ff00a41d78235025215ac9b584ff0863098c099c0730a9e4dac0948133029e47b418a90db12a21ff48a5922f08624d9a331c66d028a49f22a7c56b025222e418a44ff80520844113822f001a0ee42e5872d0fee1a3a19ec0d312aa0c6a141c3ad0d3a1fc433d863507d20a0c19e84fe8a3f182c477878d05d913ee49886c921c108d611a869922ca147c308866309221a9c2a7861109f5153e34c8c210a9d1a9e29e869505ca386c01482ed0d4e1e3413181ef1f0e0542331c2350a3e198c70d869505ca459430286110ad234b41c0854f09f70a6418a84fb23d91b263438b908a9f00a4108854e8cc7459420743818c220bb43c68e13070221da300d2530e01147e11a91650d32028410886011842147c9ac4601a2ca198c30580a1042200a43004663a2ca00a433180a104221806300854fa6b224b4498854f153a25f2300c0a10422458430092dc8cc71a548b280a10422386c01488ef0b760bb41d8878d080a14549ac8c9d125a2b5c715875888a7386c30783951a924fe46fd837301b246144f8866305ca038a11ac029046a1a54229836d0c22159411186b90c8a11c61d6868f0fe219ec364901708e11b266dc90068c8b1844176862b0c52191235cc3ad0d1e1fc433d80d31df20c5486d81850d5717048a6468fa36e4192322c49d01b2171604a8db686db00a41d680a1042218d41b683e888a708d401483ad0d3214f435186110b8a179c34a82e504c601d403981390d1e07d414c88510052114c77c901f0c8a18b22e2c2350bc600a43518611021a1a6429e869505da171413186a78d2a0b94014807500e61e3409c868e8b8b00a411a83ad0b89043600d810c8d470eb42ee863506db0db4803468f82aa071418a467195fe2f4c1979063178d1246042801b005e020404380ef1af10fa61d69358846b00a434a85e309ce184432c853700da035c0428087018e0324065823506fa0fa400785de81af14dc03685690d2a2c3433880d7092219e206bc0d705764182344c37d26e22fc233cd1ed02b219d603987fc8ce349f499182e319d9196630883af1df219c42298658898b1acc26246719df215a469683af0d2a0b9435884c50b8219662df86458cf645748db44c58d06130431087bb10d613122f3c0290b8b3be473144e78052179c2b1853709ce031c064814106fa1912273c0a1045e089c1088029096a139c1dc8ef9020a17122f3cef90bbb028410883af26b1018604d812d0796018220dc5f116e10e062b483810792106c149845c80d7457c9ac82ef00d5147e014851f0b8732742e1451f925a257c28f8a9c8b8b447c2e0c6ad223911de2b68083005e03240658477270114a63c6800486df182488885fd06de024c448447788ee0f4a27fcb2f157d133e0a6814f19490cf61aa833d16cd132e40292570aa90f8e26585cd06b617721dad1d30339049633088468133049404c40b794560cc405b417b8c121624938817a869b355472e434b806a44aa19ec6af0e710b2e2678c16833b06740e9c699067e38420cec00903a60c940ce91650bcd06760e983250d122aec0ce893683a745940e9852916a1074e19e82cb22ca074c5538b5116321abc7d7818722be1cb45a286470696171219ec2cb154e251458c8b3d0d5e04541ab42cb87c617020e9c1d305960cf209ac13506b20d344ac436397d20d644c1435f87860d8a165c00903a70b2c0e9922a82bf057c6b542cb95ae074e55a83b503a60c941ae91650c0e2d420e9c4ff0cb245941258fdf10da21a457b84210c0a2c0c2f3835f0d3a1fdc3fc86d70e860b2c51b85990552074a32cd165014208442f393588c9f113c9d546058bc6117a1dad1eb126d0286050860500520ed41998a228c0b0ed497e80a08bab27f41aa892e814302845f783b5876a0f740508ef90c0a1752324c3c3071118d631a832f176e12ec5dc463595a212ec56945d5814217545df832f15ad17561da83dd0c6a175419785e7082118d62ea80a10c0e2fa2316cac5030e2b022eac3b50c5a063c31a832f118617545754645a6462daa31ac0a1076a18b40c785d517b118b631683b501420f741df91388c5b18b41978029077e2b82316c3b5014200a431683ad082118b629988b304f5146e44f851b113918161ee83b4831f063c4bf45e18b7620b2288c53f0a210ed605083b51c211756290841086530ca41928e1486532b041948a9a876b028434c833f80521b2a050c33f07ba02845be83b51446028619f80a10baa0f7419885e1067e0f742ea8331126d0d4e49583531559175619f80a1076a134c1ee89b681430cfc1ee860506622b5c3039165076a0cfc1ee86050662028457986990bd212ac24a8259206d028619f80a10ba918161da89f70c0a181e29484108c0b45941da8a1c814335249d987e907360e540f781c506e603640508b3f13e2417a2eac3b522ca0cfc2ea83dd15ee14a42facd5926b10cfe1da833f09fd1756198859b0a5228722e0ca9306a6248a1dad165076a170463e89890a5200a457e835d182631f433c8585191e125c1928b5717521abc0c3915513ae31621dac5d522ca18141da85f48c0b00a4300c5e706ba14a44c143b58c0216148b285d50a2a) (ReplayFast.packedGroup 6 0xa7c14c809505fe0b3c0c6839303b2052c404418d8d061a541b98795167e11fc97b836a807301b401c4167821a01e41a58235031a00e434a800f1c3607640b381ef04ee081411d886b00a205420ecc39302964c8c21a831882cf043403c834b046a063401c85150422003c0b39358807315a434a8038831b01e4086800f08be12ac66a82110cf6386c0c6851526b2078c5c7817301de24cc496871b20ca135c8c481d883c7145470d823504220e540b3c69506e6059c27d418d801e386c03c810d0812456c2c1840f21960b6c0778e2a82cf0364305847e82670f0c50040ef8662134a03cc10d001e117c1c182fd0496386c20c869504ca09a418a82e5042208bc03a837300f203bc4a3854d0c86448417a8cea81df0a2434c8c210a7a147c8368287054a422c925876b241243846b5874b0d0e1f3c1648e5b18a61d0c076859c80f3003c086826900ea099410886951c360f9c28f91d3081e13ec9ac4039961a49d2007c00f086500be34e87f90e861fdc36b87f10ec21a6426d873309264cc41e0887105d610ec0c6838f00f22b2c42b8166801f043401c8265045e003c6a48642801f043401c860f0c76189c077802f018e003c9be40ef8072183c0868695193e09941088269026618ec31386410942250403a80d903c647b418a91b5067a197c7138ef9224e03bc344853707d104ce1d7868f0fe21f246b591be80731a54172810d0072251c18a854d19d60aec701887706e900e634a82e5021a00e409981e91a3a0c3c114809910c64a9c36f83410fb108a601c8283026700e434a81330aca11dc11486b90a3e11c2114c133021a14dc03680d704524df2007c37d001d04ce273836c80731a54172810d0d3212441d781330c2215b404e8d2d007214f426e8e8f115100e62b68695056648bc01c87b525e504ce248810d0d4e1a5417282b326d604a42b5854f245e198c22783a90266099a1d4c68310ee22fc1d444918d2a0b9408682890d320bf41d784910a7a179c836824b04ce40e403981f9027209147d187310e06463a248c65909ce1a8a23bc4a50b89114611780608833089c13243c5a1b6186a1d9c66d0cbe22a21bac54d0cea099a1afc87312fe12147c6831480c301cc03042a3846a037a101d01101b10436086824708a10436228800908a20f741089153025e043c8ac8203021a0dd415183b3113223bc1af43b386ea080c22882a307ba08448a9812f021e456408689cf076649241afc35f08321ea436c872d0d0e35ac62e435f8d324c4460f86550b6a35ac2aa87cf06b21cf41af83c487671ac41d9891488db2f1c19989fe86ff4c44199837e88a3080c8b2810d0865080e101824706ea35241019153023a04bc16e912d0456016c0878685021a1a5443180091116106e20d84278d0e2f641998a0c8837002c34e87f106f610665cf8bcd06662812101c10d06ea352430784190836080c2138432883714bc4bf854d07ca0b8c3fe845110d631a220cc10d06ea3524307841b04061064213c39b072a386c1b981ef17424c0406c4419a48a12ec89c4203821a0dd46a4820307360e5470d837303de474c06c80a10832105220dc10d06ea1a6420d859308470e6c1ca83730c01106e20d80a123a610ca20dcd490c1e10cc1cd83951c360dcc0f780d90832474c6fd4419840a461431989f0882b0e6c0f78a6a86eb043434c85e885b716fc211915e84c34d642e6833106ba0b6a11ac02d003608ea058c0b126b1080e34c84db23160f6c89c410d821a4594086823502f714cc18a90db0afe2c9c13d410d846a106c086839506ea0dcc6a4860f27f203640bd8ba1082a18f42e8927121b6270a0bdd3f923a6183c050801f045e114a086c41b046a1a5c8088e1b062a153417290db272a19b432f82e307ce080c308810d03d60a7c44a8299013611b41b5817b083107ae117887708320f942ef927102d218840f584f68407386c1f390db0d2e080c04180850102021c6d180ef1a4a084496c91d30a2a170c9ac42039c360f9c1e691d31c360f9c2a682e30cbe19b49ca869705ca404401480a1045e098443b8f87083205441f281ef04064d8a202c40508ee143a1f3d0110a5e25fc4398413080a0f9c2ae882a883700a42138447083618448f6866d0cbe22a43618ef90abe1704268902c88ef0f9c06c44278836184411a856901d60f241e5854d0bc634b43fe441b8bc608d48f682e30cbe19b49ca869705ca0c5499e841b04c6368c0398490883747b4171865f0cda4e54014841b088e08d434b8211045e11dc213885509231ff420c83e502d2177a213c3c11f16172c32387cf0e6e109a23bcab726b1109e24a87e307fe18541ec91768837106c88d8234883708d401480a10422089c130841b1df2111c9ac441b8a5e25fc0ac8157084e0a361f2886a846b08d434c84ff0ada184404e85c7051a48dc69081e70a120a7c248853d194a02640d28227197205c69ad8171006d0a3634c84ff046a18442b3847700520eb433881e9194a043c04e856d0d2a1a3c14687f10c8a1f243aa8895005208446b58aff065e106a338c5670b8e0274216824b051214f435288a91a2a0d0c66d45c784c22252146c0d3051a0c522b3c129194a077c6d58851062913fe11a91d3046a00a42f184ff05070c3c1d6868f0fe2159c34a837b0f9200a4141821104c601d428f86352396))))) (q (q (q (ReplayFast.packedGroup 6 0x43c2478a91039e2c12056c02f0d2a0b94262802922d619ec24786cd0e5a436c5488b051d2e08741dc85ca80d702dc146897e805b473c016823080b7379402d806b023e04b401481450bc6218c9be8035047a0992035c05b00521a0c34a81450bc60acc132864f00d61aec05d8021272a4df202dc00d0016049408f810f005245ac0a2805b091e02b41088205160902b601480ad00b7157402d4125801a002c01481250c9e00a48b5867b11c2123c8ab87b111c20bcc33d90db030713ac051c515091e028c4c98c8719422fe2092c00b001a00a4092855d015a0516297827a824b1a541728029028e016c056d16b0cf6123c8ab87b104ba160c2558a91160a087481a90cd131e320c62f8bb1275231c2050c67b0d9a1cb442f83b900d7436c276405b8d2a13049cf86130b7611a436f85f6801f130415b400da3a6003c00681290ad61a0c65281df0c221b0c09283b3028a0c62006c00f00b604a42b5822f044e00341e887b9075612d4406923122361a0c34a85df0a9e198c3e681a7035207ec241405b801e446c218400fa3a6016c007402da59e0282007c00b005a003c548802f8a7249a2016c029042200b48d9806b091e00bc88f406b8252193c470402d8052193c92d400f805a14540568129141e002c92f8029091e01ac007402d801602b492f911b005200b48d9825d091e4e3c3de806b16022bd47da8ad480d7499c017c3b9005d00b60948a0f11c214e41dc8d9724ce003e58082c51599002e005800f00d6006c016823907ba1412035c06b22ca060a035c1d925820764007800b0052060c1c1824b05fa01ac01480830196032406381e70ece0f8a0ecc00f0016031c6a984131aa62234014884511be061c4684183801e031c06490208223060c10240a1a4ce2bfa007c00f0012003c8b280a0820f07cc2d59255202205641b8839281df436c20240a181de0284088810706624ab20e7c21d0409044600580ef039e10840f840ef81de028496040ef8142092c0e7800f0706002c17e806b88424d640358ae110da21a451f8335126e2aec1c4821f04261d7435783bd070a04441ab406ba6b203bc03582ef051629ea035c0ef00d629ea050c00b03b2028420741d9839e002c050842103b210840778a8314fa061c114c6af14bd081633d84ca83e3166c2fa41e389a22b820eccaf715d62aec3578186839f474c007410d89521834049911481df0d6c9dd40e38d2a178c2eb400f801e091c34c8593001e05ec007800b0142111c0778ac926b229c407140ef801e002c0508447065e002c56480e38c922b82050c0a11bea02de171854c8143446c45e8697031e028452a835e801f003c05b80ef22b2038c988802900161a743f8810d13d5038e0078029016e038c199837681c7002c007802922b20ccc47c80ef01c50436086821926b236e4335410d9b72298a071c3b722bd02de45e800f801e0eb434790832059003e05b92450a4202dc92286870016038c8b5800f0cf6073c086869c839f1a5417284c4831b18342b486830a6e128c036878723c6379c0f88ce909022ac415f40b7816e002c071916b001e19ec34a85e305ca00e426285150d1e043635587f0816f02dc92280e3001614848b5810d134e4d6205bc00f01ae0ebc00580e322d6003c34a82e5098a02dc0c693bb0b8218b20c6c69914ca29a40e786ad030d02de1d7800b22d617048af8687016d059e34a8135922a1b7c13c410d865e0ccc4d982c51329038e02d800e816f29fc19782c51469016e09488090d2a00bc1e587fd0635003e005800f00b645641bf80a104221a6c9ac405b801e002c1d6863515921042007c00b001e14dc2b1805b0052230c09792eb09dd016e007800b00b60284058c5370c9e436c5b5405b8ac607a40948d170e45003e45e800f075e002c02d868300161a64050856b015a491426d80b1078213241568a3a815b15ac09485e304ce08cc05640b18d32462c30384da805f436c917400f80161a641d7800f016202dc8c592450d0e00ba05bc2630ad608cc86d880c8163002c1d7805b84222b249ac400fa2d61772005c00f0012016c042800b0c2215f2005c00f00b61a645ae89bd01de002c67d83dd0422454c087802911de0944199851b21c2229202dc00f0012003c1ee824701de1a14005805b005202c405b821101c503be014842681c70dfc8708fe308d902c62b289d080b7003c004800f22a60f741158247023a456405b821100b600a404d915b026a02c49888333041a447a05bc00b19f6003a03cc6b10bc1002e007800900161844305807881371acc184400b801e454c097810f0052091c00589a30835002e0058079801e00a41ee821122b2454c09782cb25ba326c1b18ccd07b60ccc5df400b9a7a003c0149153025e04741ee805b01c6273c16e86850d624b4c0059159042204d49ac400f801e459400791d3021a02dc03c80a10c22037c14f809b0c8501e603c810d001e02dc0b3823519aa3e1c6088515031a18441088e1b073607bc18a869506e603bc23f80d881df4d640778931160e0d4a0c6c21104c1059e0b380a10c2203ac06f83cb0c85059e29782350492190a05bc079001e043434c8167016e0634050853d207218441c18289053e0bfc12c8f21048641b20c6c07902ce1a6466a8f870a7a30420b3c079001e04340b380a10c22037c01c86951c36) (ReplayFast.packedGroup 6 0x189c2ed834120a23f4418a82a5061a453c8004039801a007c8f2803880b72c141aa8bf8803f119400f800d00160f0c622403790ee0992018c6df0f6a117200fc465001a00a4005801f006200dc02d8af506aa2f9a02dc02923660a24125805b06aa2194017405b915600ba023c2010c9619346be85c88073002c622401f8072007c006800b008e321c006867b009a1b3439684250a2a09ec610404d8c961934389920e808f19ec5e58c3309320b1453c80470a9a09ec6cb83b30a2a32844ba4047986619ec61384e11856473c61e85bb21b601fa01cc00b192d00de5e5835515bd00c65fa8355160100be24c81b91b861f84291877f0f7a1664200859d00c603941c781b32171007e23284ab001a0f3400f82890052092c0059329022e413c01780c300624c7c1aa92ae8063279c3bf8401071a090a017c00d00164ca41e684ab022e390488f800b001a4ca41e684ab022e390433d915723aa007c144824b05fa00bc82785150a7a07e42788315048a3f3c1b087310e6a1c0c8918709231e040c19b8475274e2e2200fc00b001a007c017c4ab079a09ec934802da652308408b90ae803f002c006801f005e14f40168dea805f12ac1e6824b05fa02dc18a854d0a6a1bc46c29329022e3f3c8278fff09e641e2016c00d0bca14f200fc00d0052002c00f8073029a01340a7802d04ca37ac11e80b70a7900b618a81a103924e541e68029005e1a5c05b854d0a6a0b9401b9367265246cc1f28091005900be18a853d0d3e0b94678401f84d2002c006802904c608442f284ab079a4ca48d981171c82447a006c00d0ac614dc083800d0a6e007c085802f165a1e1c0c6822721b6098c0a48f64805f003400f802f0bc610641348073007208b2017c00d003e436c01780390a6e00c45b54039831e042c29b8563029216ac2d88315039a1284082858c806300a43278262805f00a429b85631eca13bc261864f07a201cc2f18266803f0034017800b001a007c13985370ac61a0c014869502f62c3418790e5020a365c86d8b6b02420ee425785df23da19b488f8211052e0ae4018401f801a007c017c537165a02dc06b401f801600341398029236614dc00f90db00f22daa00fc537003e04b408f88630d2a158c18a802f00ea436c09085df0c5205a437d402f805202c4131401f9aee035c7b284c30a6e158c277802907a2193c023400d801600340178de500b604b401c8e1b01c2183c1cd818927f20524209825d0b061aa4380801f08a5003e2ae800e8073016c017800b04960bf41c183390eb64724006803900c2386c08f810f1bca1a540358381014205340a4806d0cf102869678029014602a2030ce1b023e04b46f2824b05fa1a540358863076212ac08b80da8073016c005800d007201846f280a5259e043c05080a9029a0f12054c0290286098a050c02900f30ee40164061801a016c017800b023e04b434a806b10c6386c1d880608073016c006800b007219ec304811f025a3794341806b024a13146cb80a5015202b412e915700f2100c3d884b70a8e31d201cc00d00b600bc005806b007201866f284ab022e018202dc02f001a016c0508145084603820a2c0e10c1e0e5420a93f9003e4612070ce1b00521a542c285e307ce0b9413480d380e608f4431803526f9028602d802f1bca002c12582fd07060ce43ad91c90eba1c0c00680a101a615a40a3845110120a2412582fd0d2a0b942628877006e160c12e81f7048a3e448c7902881a7386c6f2824b05fa12ac08b869507ce0b940b980d301b7160c12e9069054a492a069c4c1083e05aa050c00b00b600340698de5014a4b3c2b480291522028458240d3805e00340058de5022e12ac34a806105ca386c2ae80d102e6003a02dc54b00b5028e6e68bb480b700bc02d8569028e182434a8e1b05da1e340f7807502a1016e017800d00b6379400584ab022e386c6f2824b05fa0e0c19c87090dc61a542dd83e70762097428f85831f3e036c03a813f1e31016e0178de5001a12ac005811700b6018612582fd07060ce43ad91c91c36104c12e858320d24f4c37b8245213a42240fb86f080b7034401cc6950b76386c1d8402f828a01ac069802f0bc64dcc01c402f805e002c0068145023e034c262805b091e00a4872806b0cf6455c3d88061014601b2069c00d0016016c0a2812d023e218c03580e1005e002c33d802921ca4b3c366872d0d2a436c0698c95239605e2069c55d0762034c0c240e18cf6060c017802921ca01ac30581a7091e201489d869505da1ac408f812d021e1a0c86d8b0500f20eec16982f104220a642fc80e102dd060e34184e513a105e66008c0b12da2e0c60285730b15051602d81450c1e1a542f182e504ca09a443b807510124cda0a2c05b028a2024030c6830d2a0b9443b806121b6218c01b8079105a083c19e8662828b06a4005802f001a00a487281450cf605e486d848f22ae1ec40c141798d2a0514006800b005e00a4872867b0352123c366872d04ba160c17284ab077205e458285cb05de3e7c7c190cd0ddd06a6005802f001a00a4872814500b623841dc81a7239e32520d3c4c10aba1a5430582ed0c5606160c283148287084496e820515fd049609683c90ffa47b2056c5690286076a03fc8a1062e01fc9d88b8f0396224202dc05b0016003434a82e5098a00bc014916b015a)) (q (ReplayFast.packedGroup 6 0xcc40058afc805f020c017800b05862a12041c0830153002c63e40838016288c04180990137002c8854099805e025e0058c908107002c57e8083005e1de424c800b14720a1470d80b72022153418a83e704fe4e54169836119222a1c5d48c3b035a352c1df8c8b0c2a32f46094083805e002c62c8a8706b63244142818680d72fac57c405b97de445c57e40478a46400a017c00b227a3e9c5118c8f05862a1a015c1d1050a31f48678c8e8037262457e81151875003633e867f15b9002e5f2802f001a002c0358083003600ac040883d10ce08d410d832d115a224c02381ed03e620542a4810f027217c46a9823f0e1a1d4c46a85b30ae21ec40b181611199011e005800d005e01ac433883d065a22b411a8867107a086c04c8d49017a006c13a808311260d3c06580c9018e020402d81e7085e0fb43b388c12652011a02dcd4910ce224c1a786af107a086c02d80968133236c06580bd11e617a42598499206d01fe25e80be80d70034017859322ca00340178593005e002c58291d300fe00bc006800b00d6028c1cd81ef1c36080c04d8a2f0436048a035c06b012f034c9868d9725ba081488f8099012e4ca204cc98b022a30f204bc915210a187c20b891d1c361e5418a406b81a64c346cb805b80d6059c02d407f805e002c58280e100fe02a404b800b005e02641a78bb48133002c006802f03ce365c04c821b223e08140878ca52651026633d8a0313b20d3c35b80990e920f1c4fa889513aa329204bc1e7085e2544284809701c604a4017800d00164f5c2f4844f022e12ac7f48fa105de40da071d0d926d901ae297806a81c300bc0068592815300bc00580a91b2e19ec05188050f4e1b3439680e1130216544ba40e1805e002c051800d145e086ca0582048153002c0178d97005e002c05490e30cf608142aa911f021e19441dc899305e6238412e8bb509d231d2054c02f001a002c10d8a2e80ff01fc017800b160901fe017800b001a0a54054802f00fe002c0178d970706003498682fd01c208142aa911f009216dc2dc80e30586325a071c339106e20ec501875d02260e12070c02f00162a42069cf7f24a102c608a8a028153002c0178b05001600bc048800d046e2a4498685e91ba2073c933810f07722384179858304ba40ea04dc60f20de2452035c111223d00be035802f00121a445ae8a5080d700bc6f2801b017a00348a3806b04ea08d4054406b903a209c41480390786418c41987a90e5a217c40c860b054500be139802e808f19ec0238105043208a2017c691005e44f4035914507ba002410891590a2a14d405880e30cf6026c35a80d2816322f461a409b89a218741ac897880d71a448a2806b005e273c01a91530256047408788bd22b2003428a8535013603840588c43189213641bd87bd1322075c9c340b1917a0f7410882c7016103861ee8009042222f45fb800d179a038407740db8a2e2812017d13d005d033610d92dc805f451c017404d8a460382017cde500d600348a88515005e013461a8af718a6030e10d861c809b274c4fd89af0d5e0332017d1510a2a0a24017804d01862c0c214821b01b503361a784d08187454428a80e0809b454428a868118862b84614821b009a0d3c5c5404d893219ec27092dd185a30fc0668bfd0782030a017c00d145a00345028841141a0f0c01784b9009a344a082cd130ca2232a070c3c31b8612643bf825f0801028604a80fa80d7383403580a11bca44f407040ef93be18744f040e1801a451c07040e38c3a2f3a070c0b101c20cb41608a350c3a28ca070c0e1179218745ea40e18586298c30e8a6481af12fc3dd8878818719ec0238cc5223d01ae34891510a2a458c03580c30012035c09880db8cf6034a06bc00914b2331488f92dd078230fc0cd8bfc81870024050c00d1acd01ae006806b014245443489163228e145489e80c318a6187461a40c38012108433d80c3198a034e1e1804681870024210867b03c6155435b8397040a194c3a6836117c20d2433d84d112ee310c0bf90ce8163283430e8a04814300246b3406ba27a45440a781ef03c2003400482370d22458c28a838300160bf41ca837301b202a40e8823711f60ce438486e3171a0284294806a81430f34230820d1eae037476b406b975e030c058911f026601ac4e98907133e028450b40c38f8202c626889aa8153096412f82531da901fe005807e80b72a4464a8993160a02845da401f8f1e0f44275400d801a002c23288f6801b007c8b2800b0052007c139805b003e459400640a59c361a54299901101dd028610e815e813319ec88f880505de1d8c3d381e4807312e428c91de801b002c006801f02f609cc6228d971a16134200fc00d003e00e404c91510a2a479401491d3073624cc49681d1014212646dc8e7681433fb41a94099801600a48e980a2805f0f0c017409180fe28f41a88ab880ff0d6c1a78a5c80c300a434a86050b0a178c13582e501a500e600f80610016451c6cb90110d2e003486d8e1b080a145401c407983ce0262036d1ed0cbe19b49ca869705ca386c18a80b703d62252035c67b219d0186005800d1f4e365c610803989a23112016c4ab079a14f4016401f803e00e42f18643128e0c549ca807306ea2f0c572403980c20f0c01c4061801a007c8f2853d1842092c34a85e304d20b9403980e310c6) (q (ReplayFast.packedGroup 6 0x24700853b15ee05fc05f8afd009a2b82041c06f0186092c2f4406f84a6020c0378ce48107031c007800b06f2020a063d3f904963ba403b902a8187030c00480c682234bac17940c7a27a003c195833a8187003c05f832b227a2c1205fc3310185003e007824b001602fc0048143022214c46c3853b030a2d143338b3d0a32044c17b40bf8496002c55380d70185003e005800f018e44f45b0400f849602fc0c1824b001d060e00480d6818f092c00581830012035c0618aa502fe031a0c1c24b0306003e00780c9017d031e0638af6830b2eac8b141838d1a458c0058b510016060c59e40c780162a640268aa08187031c191800b228e05fc5ab8b3d01862d120c1c04d16ad05fe29c8e0082d7079c4a8415b85fe05aa069c15b1426002c5a580d306462bba069c15b14260024069415b82b63e9c63a415b80522bbc005927281a70c9c5f140b18bf2115a054c66f098e174a052c0b11369026e05480a5013502a600580a91381034628183c322f9032e004801a80f7032c068886d0052210403d832711610346065807b064222c2065c00b110901f645c80d880f7002444b886d00f601f440540c981a6050a043cd370c62350a042c085010e03240658d44803705fc00d401f874a0f5a00dcd77097e14bc06882f30306056c029801f074a44045c9801b1a5d060e179852f1aee446c25f818300a603d400f81f5074a071c28541838a5e055a0bfc12f02bd05ee46b829882f34ae414f402da1ca067401641738d16318a0b8c05f003d05be1e683d300b209020b5c29f00a21e8a0b3c35d239d0596272815682c3096c07140bb80be02ea054c00b01522d0a0afc00b0d950516005887e821703e408540d781ae10ca0a1c00b03a5001631480048273002c95a413580161e22099c00b264104c612a8242825b14ec5ca85b082570784412412980160d92092ccef0555048e73283ef1c9904862da824e816b02d4909863c816f02dc552411d80162b0a08dc0d32611045600586e682270de4089933f0236045477e411b86f2044c99f90450236407c4f5411b81ca0a943c98fc503fe3fe208ac3790292407c37c89ba8227044c1bc86f91655044e1bc87190292407a088c33b16c5042e2d19332820f1dcc1588746820b2c442c140ef8a7e39ca073c53f0b0d038e147834281c3350469f86c281af002c1da856081a7002c1da40cfa07a2c02063c323017f002c5b140bd805232cc0da40b79286045459d40a986622a6a052c32306562ba204dca0b064a26b204cc00b06522ba49638b42812f002c54f4083852209ba03ccb5f076a2d4a036c53f0b0501ae9e4806b042e4c3451e406b9442085c542406181a63dfc49a4033804200d4358806100d600cc0118379230a00241a5854480671acc33486610d6200840198035225e204c30b82cf0c6e177a035c02100c215e403586c50d6200d41299109004618648c2857b0bde28a2035c6b1006600d435093cd270610ac2bd9169060212341a282531371018617f8275018a03dc8b980e680b71a346c34047839a1e5201bc6cf0c7900c6040808708b500be12e83b508cd006e005833e801b087416b834f04e233743e391d5070e0d1a005c00d001623aa006cbe50019003e5118c9106662fba006c00b001e0034139801a801b003c005805b23a60032015d0b10bfe0fcc1fc90aa804b37dc6fd400d8016003c00d913d001e0034005914700372dfc648400d801e002c5bf80970016003c006806b1bca0262006c691005e002c8a8851522c60034289828500360094368873d005600c4626402b9b1239bc12b8c8e804b1acc2af831280371a448a891630a2a002c1428c3b188e2bf45738988801f003c00d8531004a002c2814025a2ca006e012800b001e006c88d803715fa30ec6098ba9069e0efa00dc02500161a64281802500161a64007802b003500de0078025005e00dc036809a806f002c012800f016e37d434c801b819e0a14289915f1876006c145402d93fa17544b2402b9c360182012c00b001e451c648400f8016003c8f28503001e1814017400f801600ac232800f004a002c2558c21005a14f401b86870d3a1fc41bd8c3b2592304a01bc3cd189a308c9478bfe806330249648c2e801f003c6f2800b23a6140a007c00b1bca140c70d8de50d2a0b940b9800f01050096012800b005745941398502804b002c0178025005618442b6809d0062119402380a50a3a19c434a85db05ca16f401b402b8ada027430881e71a4201e414f8ca5034a089c08d8170804b002c01580250a0502965228c56808f2bc463d4025801600ac6f280a518f2315461b8af9130a011c25c8115004a2e92052c00b013331f44c48c5915fa2fbc61d84991cf100ae70d802b01061a5417281730abe436c15b40838016324463e840f18b21a1c05f402b80161a448b19151001a14541cd8513005500be0058099221600bc04c800b16fd00be01780a50016026401780831ac228e414292fb22bd02660178273012d020e2b18537020d00be0548099001600bc5bf4061817a104a017c061010600ba030c061005e026400580c70d2a474c0b2813513ca061c62c40c793620ccc1988ac680c300bc04c800b00c2442a05fc69d0fe21ecc62c898917524ea4635402f805e002c64740bd8d661a0c2ae80d6810716142f1826b00a2190a017c02f0106) (ReplayFast.packedGroup 6 0xbc34182af0d7e1a1401d81bb21e24c5c5c0403b8896039421e86810d0614f427882af0d7e10b432e853f08d205f404b8d0d0076023c37591e1054e03746e0824b02f1025e23583a310f61e2c90f83de80e300bc00a86bf0cae197473d847b094610f4287810480bf0d341fd940c808b003c34086830d0a035c4858a1b014a34ea01cce4527de34c2017c0450072005431786570cba00bc2868e8908f2017c020800f0a6645c40f28383073607bc0f080d905420066072801880bf005401c80450cae1974017850d1d12017c0388d5b037a395c6ee4071805e3a2434086830d0a0e94840826301ae013202fc4790d06003c02f842d00e2392467f83a52102346c0718dca80e31a1400780e50c5e1a04341804100e23a5437286370da63a6415482d10706034202fc683079a17ec02f8e48805f011401c8015005e025c743809b1cc21a04341853d07de128c1e68e488137002c34086831e4a14f436f8e49122a128c8b280172651025e017804500720fd47308f2507f63922017c0450072026c017809707ea357204bcf2507f6356a017c09b008a00e400a86810d0600bc6b480970a7a0fbc25183cd1ab5026e0228039002a06f401784f509f2025c72b8df0812f1a04341853d09161a0434186850946459408e819522f900be04b86bf0d021a0c342865d001602641cd802f0a7a154c3c98156812f459434086850131011635f86570d021a0c342865d19be32c40228cdb0a1a13d461085ab03e60262022c039008a005434086830a7a128c2d383cd1996017e1cd81de808b337c01c8e890a6611e42788cb1037a1a04341868500be32dc0a58797195a10b49aa87050e16493c8c6804519960344007839501f2330c18e8cbe808b1a0c67f83a5210232a40228cba80bf1a04341868503a20e441cd8151179a140c1e181a51995017671d8e3f07e6332a01cc0150072178c09b4039802a1af431e8137007217447444039802a017400786bd0c7a1a04342861f0072035c51040398d021a0c0e48a030072289a02ec6810d0a026a00ac0b904c61a0c067809719960abc1e6805d19ae1afc34086bd0d0a420402f8035074a0e9c15a8ccf08b600541f88d7319b632b405584f10a7a074c65884f919bd025e02e80cf19ae1a04341868507d6333c67185d119ce18c40058115012e474c1e1819d1881033e05c824b00ba033c6f682a501c238fc02080e500e21b748e4924b060a3592070c05d019e37b407280b904961afc34186bd0d0a0f3415780e12102017c01a83a7056a116c00a82931aa2382c69b8119233204fa067c0b904961a0c1fc83f3019e37e46ee8de1079a33fc5ce85d1085a33f46d98dfd055218c466840cf87e60ff41fc80b90496017434086830d0a0384a0a81a71c6a391400585d11ca218c408a809723a60e6c0ce814b019e34c20d3c6bf0d061af434283cd055e420402f8b9d006a0e9c15a845b002a0a4c6468e051a6604648cc831e81c3098c05cc68100ba02e407081a70bd23a020d3c6810bd25052070c68101c102e634080b901c317a467140b98d02017405c85e91d02069c07041bf837e32ec12a8db2837f096c12641b1837e0e6a08dc11b260502e602e86810bd202e209ac00f145903e607c87be81c3373c34086bd0d0a0a7c0d4405d8d0204d40d8805d19c6373c745804b01c106c60d881b3873606d20d8c6810d0603e437085a7096614f423c8e8882ef388c6cf838b1a11038634183fb07ea38ec1e6844b04b610b40718d0880bb098c2f4404b8d7e1af40ec93f300ba4fbc070403f807e332c0258cba826b084424581e302ee332c0d883d908f207ac32b86810d061a14281917d0b961f3c39b873d07fe1454099851901324fbc9ba88f5026906c60728685001e196c32b86810d06048c71d85df07ea377430a8e45054a06c49c8839b1b361c1c08a850322fa0e443f0812903ba167c0d98e4882ef1a0c342805f27e605dc66781f1056a0a241e6800f085a076a0bbc1f500be07b466983a308d64fcc10886bf0cb6195c34086830d7a1a141e69081085a088c22582b5053632a413685df197e185438a82b9022a140c8be87e105be04a4206849d02ee0c420fac683079a1a140f882b50512017c9f9800f0cb6195c216844b06860fd468f8d150bbe06c467e8cf5072204c20f8c05f1bdd07b634183a7087a0f520bcc05f0d061af4342823706961f9c1ea844b02f1078e34086830d0a03440f1865b0cae14940f5d1650e49078e1dc86bf0d7a11f40f181e527021c520f2c6810d061a1406841e383be459425841df8d021a0c342850322fa0f1c08e41db88960d0c68441d987f6393201fc041007e36ea0e9c5a102a1069e67f81a6839f01ac6e441c98d0a035a0dcc303165100be340802e836b1a04342815e835b1a043428a4a8353035c03541a787f239320d2c05d0681066e34183f907e638ec05583a7013e34ca0c7c565044505be840816e816318dc058418d85fe1fa20c3c52309a102ee341911901761e042754183832e0c2a083c65b0bbd01ee03d8106821301ec21c40c780f60ac2061c07b1c2d000e03d8002810701ec363406f80f61e0a026ca2f001f01bc061824b0bd205fc0618083001e0c9c5fb8083001e0c9c5e6808300b6003c1938be90106003c193804d17dd02fe0608bdf02123d62041c083017e00240618b03017e)))) (q (q (ReplayFast.packedGroup 6 0x45940a180030d0a1a0400391650b2601d4039868322fa079400586bf0cae197400a801903d200340a685ab02d2004c1a0850f013214642cb400d800e00640f486810d0a1a0c8b2917d002a000c2c9807503ca1afc3ee800d0b5a11f46b68013057601f2006c003005a001c00c81e90d7e068c3ee86810d0a1a0c8b2917d002a164c03a850303ca002c32d859f02d2072c00983cd079e133c1b78d4d162e06b45ad8aa5001a2ca2016c00727e2006600386810d0a1a0c8b2917d002a000c2c9807500e6002c32b865d005e0abc1a08d510032053c28780990a3234ec72e8d69016e13e41818e8702d238ba00cc6830d0a1a040039165001600646ba80b70d021a149bd40198d06000c3428681000e45942c98073005e0f4c1ce82af1aa20d0400c800b005a45f428181e50b1e349c69980e9072201a45948acd12d20b5401c85150a662a8c04c8d230442085409d8df30e0e020a01ccc990d0a1a0400391650c2a1afc33b85b10f0e122c6a58114805f001c34086850d0645948be80150006164c03a81e50d7e00746cd83911aea34c40a685ab02d2004a00ec01d00050066001868303ca0f343ed8d070032366c00ec14f029200e200cc0030d0a1a042c980730d060e446ba89691a6206047f88d7e802b1a0c35e818f1a3a050431140078d02001c0018685029e0e6c0af401380161a046cd8d5b1c3e0e440dc40078016000c32b86810d061a1432e801300ea001c6108133072a34e40b4850c800f000c009807500161a0434280150192140c69c8006802b000c00980750c2a00540408019000f000c1ca8715073605a40a480071d0e34ec6b48487015613e472e401980061a04341868503ca04a4281917d1c8a1f841e6811508961dbc09b40158006004c03a86bd1a2a006400a829e8033002c00186810d0a00646e4828f147a06b4177839b029234ea00cc003002b47f47454013801e000c34086830d7a1a1417f941701ae0a7c50d81ce8023000c34193f48007007400c800300220fd41fd83fd002a004c2518e58803b00640018515005e005401d85a302b1006600180110cae1454341868118421974287804b2582005400785e31435004665880110006005435e81370c7a335c1f885d1199d0046001851502b2002c01786810d06168c5a78305197d000e017800319b60064667801119960fac1cf8cd708f632c400781e507360e540a580f9195a330c02480ff03fa32fa008c0031962000c00e800f0021007634183cd005e005435e8685089601641e781370c7a335c1e98cd30bc6122431380ed08c60d2c65f8cbb018606ac0d7877d196d004634186bd079a10b40018cdb00320054342801121020ad41a580350536178c2a585d8802332a400a862f197633441528cbe80071a0c0018011003239141e68cff074a10b468a9081037e038c6e44019805e005435e80410b3e0072008c003007e00bc00a80e50032128c0208e8b0c6e3a441548d69002236346c581ff1be100460178003007e005400c84a300823a2c02b8d6909e218dc74882a9094e10b40728e71074211bc0178485002a18bc38e8df10bde004470780471c5d015e00a802f09461afc242865d0dbe0412020c6810d06140429e403f802a00ee35e801d8ebe04da00cc041005e000c00a862f021600747458da90c6e0064748401d890a1afc32e93e70a02167c0824003805e0054317868300060f34091801307f201041f78e59021618dc6cf8e6900330aa422c40138d060f3402f8123005e0054317805d0216167c99986371b3603cc7288d0705520232001c00300260fbc00a812307f2396431b8e69055218bc007804100320e0c0f2401380be048c341802f002a1a0402e8e3b0b3e039431b853d1ca213c415484731ab621846bf801304aa3772009cd5b002a18dc72882a9085a00bc3178013007e36ec00c806f19a20e0c6cd81831a0d004e00a86371ca20aa4072802f0c5e1a0c34280131a0e015c00e8289013a0b347f8874b1a624784767401d80ae00742c08b9880271afc35e80891b1a1172001c42d0d061a140098e5d0006112c684803b06860a2414786f51b7900ee125825b02f236f2001c0e50d061af435f8223005e0054340863d1cb200ec29e84f11aba018c22d8e5508c6378412a8e530006388c0d7816901e2367a031c6830d0214f4278819b1cb100ee00a86bd0c7a1a0c35f8223005e16846cf803b1caa0e9c1e7809f210203ec6848d33282605a40c5825b02ed00ee01785a11b3e163c72c80150d7a18f40728683055e1afc111842d00c618bc201846309361bcc3d0879f0f3a0e748f88dbf018e102c2068e230a7e17ac0b481cd016a04340ba84f11b06040c6ae40138d061af435f822300c600bc00a83f300e200ec25185a1243a023c3798e6d006a0e74235807b0026371203dc0351b4a00bc00a862f0d0a0d2c9d5824b014201ec0b48e2880273694072842d00c600bc00a862f04b60a9c03d86dd0dca38a43a786d302d20aec2068013014217ac1408e0a811f36940178683074e0f3c04f90811a2203ec69b8dc502d2062c1b48e2880771a0c1f98071085a1a0429e803b1aca023c73683a7079e420468881611b89023e1f980150d7a18f42788683055e1afc111840308d6116c0478ded0356000a047c02f0912005435f865d0c4e162406c809308d100ee1f980710896) (q (ReplayFast.packedGroup 6 0x2c075843d0095013600b911b0a5a006400680eb077210f4224804d000602448e78915008501368b280eb077215a40a3852d001a34b46fa8067003d005e00c852d009a12ac00b805314ae01262968017001a0274048800d011a447c024824b035101268e780430a96012201cc52d001a473c021814705e600e40738914809b45940294019803215a43b8852d01d60ee488d8147001a013430880df1bea019e03080430136473a030c61101be09f4033829d0886180a02ac0eb077214b4046800d0122473c021911f0a9606a2026c0190ad21dc400fc52d01d60ee40068091011a447c026800c8033007c296911b00ea0bcc00e810f025e1b0401c86ad00aa018400c4055a23614b400d829f27f2015200cc00d0cf61b4439d8019078210dc81991cf014a100c08d80431da61f7a00cc019040a01f2052d0330bc606a203ac52d0196446c03a852d013502561ae805080eb14b41dc800d239e010c918844f00160b9c3bb40538a5a057a026c04d007d007e25f8053007214bc0a3801d003e18e2029c0750a2214bc85d90c7014e0fd41d383d100a63c6a03ad0c30a5a01ac03a852d001a0f0485983a50a5e12fc31c40758a5e0254296800d00ea42cc04ec3c100d501d688d90c715da139491883d100a63c6c1fa90bb02a602748078543219212140e38074813b070c9e04049813a0122051c21d007d0286004803e812b12fc5848fc281271474444407b80de125c02f404d843a0102017c039005d012e09e819280930134025804915f601ea047c05f0ae6018a040c53f0b1901d629f858880e3154c06940598aae034a023c55901a5011620e80d28073157406940358ab6034a019c6b301a5009e014811280470bc410e800c80430b5c16a8058803301f410e8080802f000c00d40158032057a008c00f00e1000e8b291d30c0a00e40158009001a183c00b8093079a17b4008856f002a18f432080330c2a14f430f85cf098e010c3eb8002802b00ac00b8093001a183c01080430b6a00549718125266e185413680f30be607043f44015872a18dc3028021002e00ac30783cd0072024c2f680110ade44fc6fd93330dda10fc01180152309008e3ff85590cca13340544021802e00ac30783cd0c0a00e404985ed0022245483785a4802f183c30280210072005c019808f093e183c220844d00221acc2a0802301a63e343b4402180560024307816f006a0084469850710a64da431e4017805610b430280390012003401383c300ea011c022835d019a010c05080168073002430780390319009e015853d09e200346a483830c1e0a242f680110abe034c0518445089a025431e86410c2a189c48a85d10c4a0364021802703c2386c5338131054a0e643d592970c7e101c4308ecc8147183c2f680110abe1814004829b0fd20d2c051863d0c82115c05893528147183c047c29b094e127c1ca87bf073500ce31e86410ba206da015c00b22ca0624069860f072a1814052863d0c820aec7c985d10c4a00ac00892970066471474980a280573e4c004815b0156023c01584df02c90296302818923a602941ca40ab897e14bc88040a581a60af48b98f8d095a1c042a091c5232a028e17f8768814301ac2b4805c801b00346484019801a006204fc00d02e502760069346812300340484061801a018204dc00d014502660068198812f003408b4093801a4ca2047c00d04b902360068d96810f00349674083801a4392040c00d14e501f60068ad480f700344854079801a263a03ac00d15bd01c60068a2e80df003464b406b801a3072034c00d1769018e0068c6280bf0034643405d801a311202cc00d162d015e0068b8880a300344c9404d801a27d2025c00d1341012600689b4808f00345014045801a25d2021c00d192901060068a90807f0034582403b8982034a01cc2ff00a24aea006c00b001900de47080d2805f1544069402d8e36034a00ec52f0db50066014804c8007000c0bd401780060ab200ac0030321004e001820a8023000c361400d828600341da9210801b00241da8afc800f003c99f400380061a0c008800700a60d0400640118022004c00183f703ca0e6c0a493ef1a6d001e00386bd002218f434086851c7e394400a863122ca0452008c00b00261a043418685001a004400b81e522fa149c00e8d9b0722356c59483051bb9005e00684790006004c28a80070d7a0e6c0f3916503d6052402285e30c75005600980030d021a0c34293ef026636646984013802e00546b480071d22004c32f8681001a47b400884851be2391418281e503d601e43188e7a802f001c00a8e91055235a400186bd0c5e18ec31e803701ee372400c824b1be21e6403992090e9648a468a8d6d1c8a07941c18225036100560068013000e1afc32d86570cbe1a0434186bd0d0a010426a93e70b3e17f422a863d22ca0c6c00b93291c7e394431881148027004c00181b3029e3a2a009c013000603dc36780150033000c17f8d2f0d7a0a7c34086850016003c06b8139139228840358042802b004c003865b0cae178c2ef847903d606d2009c00700061a0435e86850c7a004c00a84f1029e05341cd80ab010e0452009c013000e1af431e86570d7e196c32f865d1d2214342d48e871cf6397431881d70dbe138a00ac0030d7e1a0434187510a79004e1ec800d800e195c0834007800e) (ReplayFast.packedGroup 5 0x20401a812c800b000c00880f5030a00a400580090b5e004c0028c35001e009c28c8a06800b002c004837900520012009c0f502aa004607a80c1029a0bdc0a6800b00520bfc00483790f96001c3ba800f1219001e004800b0052001a006c305001e002c01489ca800b001c2c84003802a459400b800300c601a400b80050022017c0378499012605740b1816b00a100160058019002e006c0488013000a010c01f8021003a0ee48e7800c803b005c046867f0d6e1d2401b810f0045004e00e801b0025007600b803b245e0ee400c801b0122007400691cf000a010a00ec01714ae006e00c803f00360d3c034401b801a006401f867f011a004400d806b012e0f046d7911f0112473c10880fd0085006e0198701002d0016002801c802700340088019007e01ac020807b00a2087404583c11b69004600580110026178c306863b0c4e005c69c8d4f174200342a580430b6a1894001809f004a006401580910ef2023400d803f043a474c01082f1021e421c0958809015e4a5c0a8802d00e603bc00f80ad097a0ee417c4013802e004400c802b01221de40018013008624542018045003e023c03f4013802e00ac00c81a9001a024496e40118022152c00c801700560244006802500d60f040518012804b005c0158040803b15a4001803b008a0414022801c803f005c0018062803b00ec01740198166005e00a80a1003e005c5d18057003a0ba404d808d0031007e00a9165003e017a011c0230081007e006834f0d5e061c02e401da3a6005200dc08d0ead00660c3800c802f459400a40138086021c09040038a5a006c2978019002e446c009852d097e000c00f8031023e00e430d801d09561b041ca839b1a7a36649fc81c5004a21dc0db83e10f2900e600980310772043c2968009007e446c108800d0b961f443a4809b0a5500c62968009007e446c0098211001a0bcc1dc808d012a447a00fc0090a5e004c25f834b003e05c4179401f802600241a582350a5a005c00185e910d60824103930f1136217200cc52d22ca006a00bc013002e00a4080812f0221005e29680130422003425f80910a5e4b7402186b10d2602ea009d06b00a6004c245823f0a5a005c0098097091615a400c86110062446c835803f001a03ac0a38df500be0ee403084990086059c03c4019a0d6014c00b8013091614b411f801f012d005e83580530026122c11f911b20d60124296800300a9004e29680190026002400b911b025e026417983b90071005e0808c4b0955004e00c852d001a002c25f801722360134041804b01d60ee421e8449239e04f402180850b7637d430186930025012e02680170032))) (q (ReplayFast.packedGroup 4 0x5fc00140018016000c8a38019000e00046ab8009002200240e880048013000c0068029000e06140008fb100123de47d4800f1396283450283070a2e12e47e2814f1d7600f4009816d09f9004e2bb857502110026001800d0002001c7d48029001e0614004814b004e036c506400d801e00a400b8a1c80030004014800703a200341828dd90022001628a800502b1004600181d1002e00a40078185001200140a8810f024e00445038c3505b21e6a008c02913d60754486400d801e272a000c029001e272c001800d0002003c0c28009000e005c37c830500ca053c76d814b01aa0bec17b8d0f0ce60b8460d8011002a011c90686df207e0fbc3a2400d80060004014800f030a001c00b800d00ca000c0148017001e0614006800901aa4c6460d84f513f2148c503400d9382271428b89be800300a409393250002145460840018052003c4e58017000e003c093800d01fe2f7c339817d05d21be41828065029e3b6c0008197033e004c0368015208d000600086ff1eb500360068f88803300241bc401780b6000a00ac029141a00a42b98a1c80270164038848126320542008c7ad02a10016014800501ee0042002c02905fe00149928127017a01dc05f81a0800b00a4002801180ee013c13a40058006451c00180f5018a03040148005171e) (q (ReplayFast.packedGroup 1 0x512002c0031f4e44f409a80031f4e001400780090016001c502400b8006003c7d3805b143900260018fa7001e288a003c0030932380428a8366800b) (ReplayFast.packedGroup 0 0x60014346800124de)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36231 : (runProg 6 (evenMask 217) (s36231,get4 s36231 0) p36231).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5895 := (m.poolC false [15] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h24 h28 h36 h46 h52 h54 h63 h64 h75 h76 h83 h88 h93 h94 h100 h114 h115 h127 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36231 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,Z7373,(R u1 Z4 1)⟩,⟨(R u1 Z827 1),Z5154,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5723,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2769,Z6460,Z2769,Z2769⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4364,Z7673,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,Z5296,Z1072,Z1072⟩,⟨(R u71 Z2018 71),(R (R Z5849 u63 63) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6682 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4908,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1346 28),Z5415,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2220,Z6056,Z2220,Z2220⟩,⟨Z3415,Z6857,Z3415,Z3415⟩⟩,⟨⟨Z654,Z5040,Z654,Z654⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5539 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2438,Z6264,Z2438,Z2438⟩,⟨Z3654,Z7062,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4134 u93 93),Z7458,(R u65 Z23 65)⟩,⟨Z884,(R Z5181 u114 114),Z884,Z884⟩,⟨Z1909,Z5754,Z1909,Z1909⟩,⟨Z2854,Z6572,Z2854,Z2854⟩⟩,⟨⟨Z295,Z4440,Z7791,Z295⟩,⟨Z1129,(R Z5321 u114 114),Z1129,Z1129⟩,⟨Z2064,Z5899,Z2064,Z2064⟩,⟨(R Z3118 u128 128),(R Z6714 u75 75),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z472,Z4935,Z472,Z472⟩,⟨(R u28 Z1395 28),Z5435,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u36 Z2250 36),Z6100,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3470,(R Z6879 u52 52),Z3470,Z3470⟩⟩,⟨⟨(R Z699 u94 94),Z5071,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u1 Z1666 1),(R Z5570 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2487,Z6324,Z2487,Z2487⟩,⟨Z3691,(R Z7165 u52 52),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4187 u63 63) u127 127),(R Z7598 u83 83),(R u1 Z39 1)⟩,⟨Z938,(R Z5208 u93 93),Z938,Z938⟩,⟨Z1954,Z5786,Z1954,Z1954⟩,⟨(R (R Z2930 u88 88) u128 128),Z6611,(R (R Z2930 u88 88) u128 128),(R (R Z2930 u88 88) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4584,(R Z7830 u52 52),(R u71 Z320 71)⟩,⟨(R u24 Z1193 24),Z5343,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u121 Z2115 121),(R Z5980 u83 83),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3207 126),(R Z6758 u75 75),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4957,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1455,(R Z5475 u114 114),Z1455,Z1455⟩,⟨Z2308,(R Z6164 u52 52),Z2308,Z2308⟩,⟨Z3522,(R Z6899 u52 52),Z3522,Z3522⟩⟩,⟨⟨Z728,Z5093,Z728,Z728⟩,⟨(R u36 Z1724 36),Z5608,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2550 121),Z6378,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3761,(R Z7258 u75 75),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z87,Z4302,(R Z7620 u83 83),Z87⟩,⟨Z1012,Z5236,Z1012,Z1012⟩,⟨Z1977,(R (R Z5815 u63 63) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z6642,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4685 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),(R (R Z5381 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2175,Z6020,Z2175,Z2175⟩,⟨Z3353,(R Z6812 u83 83),Z3353,Z3353⟩⟩,⟨⟨Z605,Z4983,Z605,Z605⟩,⟨Z1553,(R (R Z5507 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u126 Z2384 126),(R Z6210 u75 75),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3585,(R Z6966 u83 83),Z3585,Z3585⟩⟩,⟨⟨(R u76 Z790 76),Z5118,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1802,Z5630,Z1802,Z1802⟩,⟨(R u115 Z2697 115),(R Z6422 u83 83),(R u115 Z2697 115),(R u115 Z2697 115)⟩,⟨Z3827,(R Z7283 u75 75),Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3878,Z7384,(R u1 Z10 1)⟩,⟨(R u65 Z847 65),Z5162,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,(R Z5732 u114 114),Z1888,Z1888⟩,⟨(R u126 Z2806 126),Z6472,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z247,(R Z4369 u93 93),Z7679,Z247⟩,⟨Z1076,Z5308,Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R Z5858 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3022 57),Z6692,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4915 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1351 28),(R Z5420 u93 93),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2236,Z6074,Z2236,Z2236⟩,⟨Z3427,(R Z6861 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z660,(R (R (R Z5046 u63 63) u114 114) u127 127),Z660,Z660⟩,⟨(R u28 Z1612 28),(R Z5549 u93 93),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2451 u127 127),Z6276,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3663,(R Z7098 u83 83),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4156,(R Z7498 u83 83),(R u65 Z27 65)⟩,⟨Z892,(R (R Z5189 u63 63) u127 127),Z892,Z892⟩,⟨Z1921,(R (R Z5760 u63 63) u127 127),Z1921,Z1921⟩,⟨(R u115 Z2863 115),Z6582,(R u115 Z2863 115),(R u115 Z2863 115)⟩⟩,⟨⟨(R u7 Z303 7),Z4462,Z7799,(R u7 Z303 7)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R Z5327 u93 93),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2076,Z5954,Z2076,Z2076⟩,⟨Z3124,Z6725,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z479 76),Z4941,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u28 Z1401 28),Z5441,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u36 Z2259 36),Z6112,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3489,Z6885,Z3489,Z3489⟩⟩,⟨⟨(R Z704 u94 94),Z5077,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5576 u63 63) u93 93) u114 114) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2501 u128 128),Z6334,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3712,(R Z7193 u75 75),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4200 u93 93),(R (R Z7603 u52 52) u83 83),(R u1 Z44 1)⟩,⟨(R Z943 u51 51),Z5218,(R Z943 u51 51),(R Z943 u51 51)⟩,⟨Z1962,Z5793,Z1962,Z1962⟩,⟨(R u57 Z2940 57),Z6618,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4598 u114 114),(R Z7846 u52 52),(R u71 Z325 71)⟩,⟨(R u24 Z1203 24),Z5348,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u121 Z2123 121),Z5996,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3320,(R Z6766 u83 83),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z583 76),(R Z4968 u93 93),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1470,Z5486,Z1470,Z1470⟩,⟨(R Z2318 u46 46),(R Z6176 u75 75),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3546,Z6920,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),Z5100,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,Z5614,Z1743,Z1743⟩,⟨(R Z2585 u54 54),Z6386,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3776,(R (R Z7263 u52 52) u75 75),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4309 u63 63) u127 127),(R Z7624 u83 83),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1021 u83 83) u88 88) u92 92),Z5240,(R (R (R Z1021 u83 83) u88 88) u92 92),(R (R (R Z1021 u83 83) u88 88) u92 92)⟩,⟨(R u7 Z1987 7),(R Z5826 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),Z6650,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R (R (R Z4690 u63 63) u114 114) u127 127),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨Z1288,Z5388,Z1288,Z1288⟩,⟨Z2185,Z6028,Z2185,Z2185⟩,⟨Z3373,(R (R Z6816 u52 52) u83 83),Z3373,Z3373⟩⟩,⟨⟨Z620,Z4989,Z620,Z620⟩,⟨Z1574,(R Z5512 u93 93),Z1574,Z1574⟩,⟨(R u126 Z2391 126),(R Z6218 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3608,Z6978,Z3608,Z3608⟩⟩,⟨⟨(R u76 Z797 76),Z5125,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1813 u100 100),(R (R Z5637 u63 63) u127 127),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2718 u100 100) u114 114),(R Z6427 u83 83),(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,⟨Z3833,Z7298,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4069,Z7392,(R u1 Z15 1)⟩,⟨Z864,Z5169,Z864,Z864⟩,⟨Z1897,(R Z5741 u114 114),Z1897,Z1897⟩,⟨(R u126 Z2818 126),Z6480,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z270,(R Z4414 u93 93),Z7772,Z270⟩,⟨(R Z1101 u54 54),(R (R Z5312 u63 63) u127 127),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z2038,(R (R (R Z5862 u63 63) u114 114) u127 127),Z2038,Z2038⟩,⟨(R u121 Z3048 121),Z6698,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z447,Z4922,Z447,Z447⟩,⟨Z1359,(R Z5424 u93 93),Z1359,Z1359⟩,⟨(R Z2240 u75 75),Z6082,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3443,Z6866,Z3443,Z3443⟩⟩,⟨⟨(R Z677 u46 46),(R (R Z5055 u63 63) u127 127),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 (R u24 Z1623 24) 28),(R (R (R Z5558 u63 63) u93 93) u127 127),(R u28 (R u24 Z1623 24) 28),(R u28 (R u24 Z1623 24) 28)⟩,⟨Z2459,Z6292,Z2459,Z2459⟩,⟨Z3671,(R Z7104 u83 83),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4168 u114 114),Z7534,(R u65 Z31 65)⟩,⟨Z904,Z5195,Z904,Z904⟩,⟨Z1928,Z5770,Z1928,Z1928⟩,⟨(R u24 Z2888 24),Z6587,(R u24 Z2888 24),(R u24 Z2888 24)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4467 u63 63) u127 127),Z7809,(R u7 Z309 7)⟩,⟨(R u7 Z1146 7),(R Z5333 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2080,(R Z5962 u75 75),Z2080,Z2080⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6740,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z483,Z4948,Z483,Z483⟩,⟨(R u28 Z1409 28),(R (R Z5463 u63 63) u127 127),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2274,Z6138,Z2274,Z2274⟩,⟨Z3500,Z6889,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z713 7),(R Z5082 u114 114),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1701 65),(R Z5584 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2506 u128 128),Z6348,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3733,(R (R Z7218 u75 75) u83 83),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4250 u63 63) u127 127),(R Z7608 u83 83),(R u65 Z64 65)⟩,⟨Z973,(R Z5224 u93 93),Z973,Z973⟩,⟨Z1968,Z5800,Z1968,Z1968⟩,⟨(R u57 Z2945 57),Z6626,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4620 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u24 Z1207 24),Z5363,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2138,Z6004,Z2138,Z2138⟩,⟨Z3325,Z6774,Z3325,Z3325⟩⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u92 92),(R (R Z4973 u93 93) u114 114),(R (R u76 (R Z593 u75 75) 76) u92 92),(R (R u76 (R Z593 u75 75) 76) u92 92)⟩,⟨(R u62 Z1509 62),(R (R Z5493 u63 63) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2342,(R Z6186 u75 75),Z2342,Z2342⟩,⟨Z3551,Z6932,Z3551,Z3551⟩⟩,⟨⟨Z758,(R Z5107 u93 93),Z758,Z758⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5619 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u115 Z2645 115),(R Z6395 u52 52),(R u115 Z2645 115),(R u115 Z2645 115)⟩,⟨Z3783,(R Z7268 u75 75),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4314 u93 93),Z7655,(R Z162 u12 12)⟩,⟨Z1032,(R (R Z5246 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z5835,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z6658,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4722,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1313,(R Z5397 u114 114),Z1313,Z1313⟩,⟨Z2189,Z6032,Z2189,Z2189⟩,⟨Z3382,Z6824,Z3382,Z3382⟩⟩,⟨⟨Z629,Z5012,Z629,Z629⟩,⟨(R Z1579 u63 63),(R Z5517 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2401,(R (R Z6228 u52 52) u75 75),Z2401,Z2401⟩,⟨Z3613,Z7012,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z802 76),(R Z5142 u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u36 Z1823 36),Z5648,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R Z2740 u54 54),(R Z6434 u83 83),(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z3859,(R Z7326 u83 83),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4124,Z7428,(R u65 Z19 65)⟩,⟨Z877,Z5175,Z877,Z877⟩,⟨Z1902,Z5750,Z1902,Z1902⟩,⟨Z2829,Z6490,Z2829,Z2829⟩⟩,⟨⟨Z291,(R (R (R Z4420 u63 63) u93 93) u127 127),(R Z7785 u52 52),Z291⟩,⟨(R (R Z1124 u88 88) u94 94),Z5317,(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨(R u36 Z2047 36),Z5883,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3071,Z6706,Z3071,Z3071⟩⟩,⟨⟨(R Z462 u12 12),Z4927,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1390 u75 75) u92 92),(R (R (R Z5430 u63 63) u93 93) u127 127),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R u36 Z2244 36),Z6088,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3456,Z6875,Z3456,Z3456⟩⟩,⟨⟨Z683,Z5060,Z683,Z683⟩,⟨(R (R (R Z1656 u88 88) u94 94) u128 128),(R Z5563 u93 93),(R (R (R Z1656 u88 88) u94 94) u128 128),(R (R (R Z1656 u88 88) u94 94) u128 128)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6316,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3677,Z7147,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z35,Z4182,(R Z7562 u52 52),Z35⟩,⟨(R Z913 u114 114),(R Z5202 u114 114),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5777 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2916,Z6600,Z2916,Z2916⟩⟩,⟨⟨(R u7 Z316 7),Z4546,Z7824,(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),(R Z5338 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z5972,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3197 126),(R Z6752 u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z491,(R Z4952 u93 93),Z491,Z491⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5467 u114 114),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨(R u76 Z2284 76),Z6152,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3506,Z6895,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z720 7),(R Z5088 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1712,Z5599,Z1712,Z1712⟩,⟨(R u57 Z2516 57),Z6368,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3756,(R (R Z7223 u75 75) u83 83),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4263,(R Z7614 u83 83),(R u65 Z68 65)⟩,⟨(R u28 (R u24 Z981 24) 28),(R (R Z5229 u93 93) u114 114),(R u28 (R u24 Z981 24) 28),(R u28 (R u24 Z981 24) 28)⟩,⟨Z1973,(R (R (R Z5806 u63 63) u114 114) u127 127),Z1973,Z1973⟩,⟨(R u121 Z2950 121),Z6634,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4648 u63 63) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),Z5373,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2159 u46 46),Z6012,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3337,(R Z6806 u83 83),Z3337,Z3337⟩⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u92 92),(R (R (R Z4978 u63 63) u93 93) u127 127),(R (R u76 (R Z597 u75 75) 76) u92 92),(R (R u76 (R Z597 u75 75) 76) u92 92)⟩,⟨(R u62 Z1516 62),Z5503,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2347,(R Z6200 u75 75),Z2347,Z2347⟩,⟨Z3570,Z6955,Z3570,Z3570⟩⟩,⟨⟨(R Z780 u12 12),(R Z5113 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1765,(R (R Z5624 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u115 (R Z2662 u83 83) 115),(R Z6415 u83 83),(R u115 (R Z2662 u83 83) 115),(R u115 (R Z2662 u83 83) 115)⟩,⟨Z3818,(R Z7275 u75 75),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4338,Z7662,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,Z5275,Z1047,Z1047⟩,⟨(R u71 Z2010 71),(R Z5840 u114 114),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6672,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),Z4904,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1339 u94 94),(R Z5405 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2207,Z6047,Z2207,Z2207⟩,⟨Z3388,Z6850,Z3388,Z3388⟩⟩,⟨⟨(R Z650 u93 93),Z5022,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5532 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2412,(R Z6244 u83 83),Z2412,Z2412⟩,⟨Z3647,(R Z7044 u75 75),Z3647,Z3647⟩⟩,⟨⟨(R u1 Z814 1),Z5148,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1831 36),(R (R Z5652 u63 63) u127 127),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2761,(R (R Z6442 u52 52) u83 83),Z2761,Z2761⟩,⟨Z3863,Z7366,Z3863,Z3863⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3875,Z7377,(R u1 Z5 1)⟩,⟨(R u1 Z830 1),Z5155,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1871,(R (R Z5724 u63 63) u127 127),Z1871,Z1871⟩,⟨Z2770,Z6464,Z2770,Z2770⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4366 u63 63) u127 127),Z7675,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1073 u93 93),(R (R Z5297 u63 63) u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u71 Z2019 71),Z5850,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6686,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4910,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1347 28),(R (R Z5416 u63 63) u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2223,Z6067,Z2223,Z2223⟩,⟨Z3422,Z6858,Z3422,Z3422⟩⟩,⟨⟨Z655,(R (R Z5041 u63 63) u127 127),Z655,Z655⟩,⟨Z1606,(R Z5540 u93 93),Z1606,Z1606⟩,⟨(R Z2448 u127 127),Z6266,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3656,Z7065,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4148,(R Z7459 u52 52),(R u65 Z24 65)⟩,⟨Z885,(R (R (R Z5182 u63 63) u114 114) u127 127),Z885,Z885⟩,⟨Z1914,(R Z5755 u114 114),Z1914,Z1914⟩,⟨Z2855,Z6574,Z2855,Z2855⟩⟩,⟨⟨Z296,Z4442,(R Z7792 u52 52),Z296⟩,⟨(R u24 (R u7 Z1132 7) 24),Z5324,(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨Z2070,(R Z5902 u83 83),Z2070,Z2070⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6718 u83 83),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z476,Z4937,Z476,Z476⟩,⟨(R u28 Z1396 28),Z5436,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u36 Z2253 36),(R Z6102 u75 75),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3471,Z6880,Z3471,Z3471⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5072 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u1 Z1672 1),(R (R (R Z5571 u63 63) u93 93) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2489,Z6328,Z2489,Z2489⟩,⟨Z3707,(R Z7168 u52 52),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4188 u63 63) u127 127),(R Z7599 u83 83),(R u1 Z40 1)⟩,⟨(R Z940 u51 51),Z5209,(R Z940 u51 51),(R Z940 u51 51)⟩,⟨Z1957,(R (R Z5787 u63 63) u127 127),Z1957,Z1957⟩,⟨(R u57 Z2933 57),Z6612,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4586 u63 63) u127 127),(R Z7835 u52 52),(R u71 Z321 71)⟩,⟨(R u24 Z1195 24),Z5344,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u121 Z2117 121),Z5982,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z6759 u75 75),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R Z517 u12 12),Z4964,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1459,Z5479,Z1459,Z1459⟩,⟨Z2310,Z6166,Z2310,Z2310⟩,⟨Z3524,Z6900,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z733 71),Z5094,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u36 Z1726 36),Z5610,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2551 121),Z6380,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3762,(R Z7259 u75 75),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4306,(R (R Z7621 u52 52) u83 83),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1017 u83 83) u88 88) u92 92),Z5237,(R (R (R Z1017 u83 83) u88 88) u92 92),(R (R (R Z1017 u83 83) u88 88) u92 92)⟩,⟨(R u7 Z1981 7),(R (R Z5816 u63 63) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z6644,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4686 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),Z5383,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2177,(R Z6022 u52 52),Z2177,Z2177⟩,⟨Z3355,(R Z6813 u83 83),Z3355,Z3355⟩⟩,⟨⟨Z609,Z4984,Z609,Z609⟩,⟨Z1554,(R (R Z5508 u63 63) u127 127),Z1554,Z1554⟩,⟨(R u126 Z2386 126),(R Z6212 u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3586,Z6974,Z3586,Z3586⟩⟩,⟨⟨(R u76 Z791 76),Z5120,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u115 Z1803 115),(R (R Z5631 u63 63) u127 127),(R u115 Z1803 115),(R u115 Z1803 115)⟩,⟨(R u115 Z2699 115),(R Z6424 u83 83),(R u115 Z2699 115),(R u115 Z2699 115)⟩,⟨Z3828,(R Z7287 u75 75),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,Z7385,(R u1 Z12 1)⟩,⟨(R u65 Z854 65),Z5163,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1893,Z5736,Z1893,Z1893⟩,⟨(R u126 Z2807 126),Z6474,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z267,(R Z4378 u93 93),(R Z7683 u52 52),Z267⟩,⟨(R u24 Z1077 24),(R (R Z5309 u63 63) u127 127),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2030,(R (R (R Z5859 u63 63) u114 114) u127 127),Z2030,Z2030⟩,⟨(R u57 Z3034 57),(R Z6694 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4919,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,(R Z5421 u93 93),Z1352,Z1352⟩,⟨(R Z2237 u75 75),Z6076,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3428,Z6862,Z3428,Z3428⟩⟩,⟨⟨Z663,Z5052,Z663,Z663⟩,⟨(R u24 Z1614 24),(R (R (R Z5550 u63 63) u93 93) u127 127),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R Z2452 u127 127),Z6278,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3665,(R Z7100 u83 83),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4158,(R (R Z7499 u52 52) u83 83),(R u65 Z28 65)⟩,⟨Z895,Z5190,Z895,Z895⟩,⟨Z1923,Z5766,Z1923,Z1923⟩,⟨(R u115 Z2864 115),Z6584,(R u115 Z2864 115),(R u115 Z2864 115)⟩⟩,⟨⟨(R u7 Z304 7),Z4463,Z7800,(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),(R Z5329 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2077 u100 100),Z5956,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6726,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z480 76),Z4942,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u28 Z1403 28),(R (R Z5442 u63 63) u127 127),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2269,(R Z6120 u83 83),Z2269,Z2269⟩,⟨Z3491,Z6886,Z3491,Z3491⟩⟩,⟨⟨Z705,Z5078,Z705,Z705⟩,⟨(R u65 Z1695 65),(R Z5581 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2503 u128 128),Z6336,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3713,(R Z7196 u75 75),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4240,(R Z7605 u83 83),(R u1 Z45 1)⟩,⟨Z970,Z5220,Z970,Z970⟩,⟨Z1963,(R (R Z5795 u63 63) u127 127),Z1963,Z1963⟩,⟨(R u57 Z2942 57),Z6620,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4610,(R Z7849 u52 52),(R u71 Z326 71)⟩,⟨(R u24 Z1204 24),Z5349,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u121 Z2125 121),Z5998,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3322,Z6767,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z585 76),(R Z4969 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1472,(R (R Z5487 u63 63) u127 127),Z1472,Z1472⟩,⟨(R Z2320 u46 46),(R Z6180 u75 75),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3547,Z6923,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5101 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z5615,Z1756,Z1756⟩,⟨(R (R Z2586 u52 52) u54 54),Z6390,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3778,(R Z7265 u75 75),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4310 u63 63) u127 127),(R Z7627 u83 83),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5241 u114 114),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨(R u7 Z1990 7),(R (R (R Z5827 u63 63) u114 114) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),Z6652,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1299 28),(R (R Z5389 u63 63) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2186,Z6029,Z2186,Z2186⟩,⟨Z3375,(R Z6817 u83 83),Z3375,Z3375⟩⟩,⟨⟨Z621,(R (R Z4990 u63 63) u127 127),Z621,Z621⟩,⟨(R Z1576 u63 63),(R Z5513 u93 93),(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R u126 Z2393 126),(R Z6220 u75 75),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3609,Z7004,Z3609,Z3609⟩⟩,⟨⟨Z798,(R (R Z5126 u63 63) u127 127),Z798,Z798⟩,⟨(R u36 Z1819 36),(R Z5640 u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2719,(R Z6428 u83 83),Z2719,Z2719⟩,⟨Z3835,Z7299,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4114,(R Z7393 u52 52),(R u1 Z16 1)⟩,⟨Z871,(R (R Z5171 u63 63) u127 127),Z871,Z871⟩,⟨Z1898,(R (R (R Z5742 u63 63) u114 114) u127 127),Z1898,Z1898⟩,⟨(R Z2821 u114 114),Z6482,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨Z288,(R Z4416 u93 93),(R Z7774 u52 52),Z288⟩,⟨Z1108,(R Z5313 u93 93),Z1108,Z1108⟩,⟨(R u36 Z2041 36),(R (R Z5870 u63 63) u127 127),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 (R u115 Z3058 115) 121),Z6700,(R u121 (R u115 Z3058 115) 121),(R u121 (R u115 Z3058 115) 121)⟩⟩,⟨⟨Z450,(R Z4923 u93 93),Z450,Z450⟩,⟨Z1360,(R (R Z5425 u93 93) u114 114),Z1360,Z1360⟩,⟨(R Z2241 u75 75),Z6084,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3445,Z6869,Z3445,Z3445⟩⟩,⟨⟨(R Z678 u46 46),(R (R Z5056 u63 63) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z5559 u93 93),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2461,Z6296,Z2461,Z2461⟩,⟨Z3672,Z7112,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4176,Z7541,(R u65 Z32 65)⟩,⟨Z907,Z5198,Z907,Z907⟩,⟨Z1931,Z5772,Z1931,Z1931⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6588,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4468 u63 63) u127 127),(R Z7810 u52 52),(R u7 Z311 7)⟩,⟨(R u7 Z1148 7),(R (R Z5334 u93 93) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2081 u100 100),(R Z5964 u75 75),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6741,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z484,Z4949,Z484,Z484⟩,⟨(R u28 Z1412 28),Z5464,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u76 Z2275 76),Z6142,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3501,Z6892,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z714 7),Z5085,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1703 65),(R (R (R Z5585 u63 63) u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2507,(R Z6350 u83 83),Z2507,Z2507⟩,⟨Z3735,(R (R Z7219 u75 75) u83 83),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4252 u63 63) u127 127),(R Z7609 u83 83),(R u65 Z65 65)⟩,⟨(R u28 (R u24 Z975 24) 28),(R Z5225 u93 93),(R u28 (R u24 Z975 24) 28),(R u28 (R u24 Z975 24) 28)⟩,⟨Z1969,(R (R Z5801 u63 63) u127 127),Z1969,Z1969⟩,⟨(R u57 Z2946 57),Z6628,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4642,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,Z5364,Z1235,Z1235⟩,⟨Z2145,Z6006,Z2145,Z2145⟩,⟨Z3326,Z6788,Z3326,Z3326⟩⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R Z4975 u93 93),(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R u62 Z1510 62),(R Z5496 u114 114),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2344,(R Z6188 u75 75),Z2344,Z2344⟩,⟨Z3563,Z6937,Z3563,Z3563⟩⟩,⟨⟨Z762,(R Z5108 u93 93),Z762,Z762⟩,⟨(R (R Z1762 u100 100) u114 114),Z5621,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u115 Z2647 115),Z6400,(R u115 Z2647 115),(R u115 Z2647 115)⟩,⟨Z3801,(R Z7272 u75 75),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4319,Z7656,(R u76 Z181 76)⟩,⟨Z1038,Z5266,Z1038,Z1038⟩,⟨(R u7 Z1996 7),(R (R Z5836 u63 63) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z6660,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4724,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1322,Z5400,Z1322,Z1322⟩,⟨Z2193,(R Z6036 u75 75),Z2193,Z2193⟩,⟨Z3384,Z6825,Z3384,Z3384⟩⟩,⟨⟨(R Z646 u93 93),Z5014,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1584,(R Z5518 u93 93),Z1584,Z1584⟩,⟨Z2402,(R Z6230 u75 75),Z2402,Z2402⟩,⟨Z3620,Z7013,Z3620,Z3620⟩⟩,⟨⟨(R u76 Z803 76),Z5145,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u36 Z1825 36),(R (R Z5649 u63 63) u127 127),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R Z2741 u54 54),(R Z6436 u83 83),(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z3860,(R (R Z7330 u52 52) u83 83),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4126,Z7453,(R u65 Z20 65)⟩,⟨Z879,Z5176,Z879,Z879⟩,⟨Z1903,(R (R Z5751 u63 63) u127 127),Z1903,Z1903⟩,⟨(R Z2848 u51 51),Z6492,(R Z2848 u51 51),(R Z2848 u51 51)⟩⟩,⟨⟨Z292,Z4428,Z7787,Z292⟩,⟨(R (R Z1126 u88 88) u94 94),Z5318,(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2054,(R Z5886 u75 75),Z2054,Z2054⟩,⟨(R u28 Z3081 28),Z6708,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u76 Z467 76),Z4929,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1391 u75 75) u83 83) u92 92),Z5432,(R (R (R Z1391 u75 75) u83 83) u92 92),(R (R (R Z1391 u75 75) u83 83) u92 92)⟩,⟨Z2245,Z6090,Z2245,Z2245⟩,⟨Z3458,(R Z6876 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z689,Z5063,Z689,Z689⟩,⟨(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R Z5564 u93 93),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u88 88) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6318,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3679,Z7149,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4183,(R Z7564 u52 52),(R u1 Z36 1)⟩,⟨(R Z914 u114 114),Z5204,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5778 u63 63) u114 114) u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2926 u88 88) u128 128),Z6602,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4548,(R Z7825 u52 52),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z5974,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),(R Z6755 u75 75),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z509,Z4953,Z509,Z509⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5471,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R u76 Z2287 76),Z6154,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3517,Z6896,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z722 7),Z5089,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u36 Z1715 36),(R Z5602 u114 114),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u121 (R u115 Z2544 115) 121),Z6370,(R u121 (R u115 Z2544 115) 121),(R u121 (R u115 Z2544 115) 121)⟩,⟨Z3758,(R (R Z7224 u75 75) u83 83),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4264,(R Z7615 u83 83),(R u65 Z69 65)⟩,⟨(R u24 Z982 24),(R Z5231 u93 93),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z1974,Z5812,Z1974,Z1974⟩,⟨(R u121 Z2951 121),Z6636,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,Z4668,Z334,Z334⟩,⟨(R u57 Z1251 57),Z5375,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2161 u46 46),Z6014,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3341,(R Z6809 u83 83),Z3341,Z3341⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4980,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u62 Z1518 62),Z5504,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2377 126),(R Z6202 u75 75),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3581,(R Z6962 u83 83),Z3581,Z3581⟩⟩,⟨⟨Z782,(R (R (R Z5114 u63 63) u93 93) u127 127),Z782,Z782⟩,⟨(R u36 Z1770 36),Z5625,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u115 (R Z2663 u83 83) 115),(R Z6416 u83 83),(R u115 (R Z2663 u83 83) 115),(R u115 (R Z2663 u83 83) 115)⟩,⟨Z3823,(R Z7278 u75 75),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4342,Z7663,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1049,(R (R Z5276 u63 63) u127 127),Z1049,Z1049⟩,⟨(R u71 Z2012 71),(R Z5841 u114 114),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6674,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z386 u88 88),Z4905,(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5406 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2210,Z6048,Z2210,Z2210⟩,⟨Z3390,Z6851,Z3390,Z3390⟩⟩,⟨⟨(R Z651 u93 93),Z5027,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5533 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2425 u63 63),Z6248,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3649,(R Z7047 u75 75),Z3649,Z3649⟩⟩,⟨⟨(R u1 Z817 1),Z5150,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1833 36),Z5715,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2764,(R (R Z6444 u52 52) u83 83),Z2764,Z2764⟩,⟨Z3866,Z7367,Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3876,Z7379,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z5156 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,Z5730,Z1879,Z1879⟩,⟨Z2771,Z6466,Z2771,Z2771⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4367 u63 63) u127 127),(R Z7676 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1074 u93 93),(R Z5301 u114 114),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u71 Z2021 71),(R (R Z5851 u63 63) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6688,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4911,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1349 28),(R (R Z5417 u63 63) u127 127),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2226,Z6068,Z2226,Z2226⟩,⟨Z3424,Z6859,Z3424,Z3424⟩⟩,⟨⟨Z657,(R Z5044 u114 114),Z657,Z657⟩,⟨(R u24 Z1608 24),(R (R (R Z5541 u63 63) u93 93) u127 127),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨Z2449,Z6268,Z2449,Z2449⟩,⟨Z3658,Z7068,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4150,(R Z7493 u83 83),(R u65 Z25 65)⟩,⟨Z887,Z5187,Z887,Z887⟩,⟨Z1919,Z5757,Z1919,Z1919⟩,⟨(R u115 Z2857 115),Z6576,(R u115 Z2857 115),(R u115 Z2857 115)⟩⟩,⟨⟨Z297,Z4456,Z7793,Z297⟩,⟨(R u24 (R u7 Z1135 7) 24),Z5325,(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨Z2071,Z5930,Z2071,Z2071⟩,⟨(R (R Z3120 u92 92) u128 128),Z6723,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4938 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1398 28),(R Z5437 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2254,(R Z6104 u75 75),Z2254,Z2254⟩,⟨Z3472,(R Z6881 u52 52),Z3472,Z3472⟩⟩,⟨⟨(R Z702 u94 94),Z5073,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1689 65),(R (R Z5574 u93 93) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2495,Z6330,Z2495,Z2495⟩,⟨Z3708,(R (R Z7175 u75 75) u83 83),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4192,(R Z7601 u83 83),(R u1 Z41 1)⟩,⟨(R Z941 u51 51),Z5213,(R Z941 u51 51),(R Z941 u51 51)⟩,⟨Z1959,(R (R Z5788 u63 63) u127 127),Z1959,Z1959⟩,⟨(R u57 Z2938 57),Z6614,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4588 u63 63) u127 127),Z7836,(R u71 Z322 71)⟩,⟨(R u24 Z1197 24),Z5345,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u121 Z2119 121),Z5984,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R Z6760 u75 75),Z3318,Z3318⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4965 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1461,(R (R Z5480 u63 63) u127 127),Z1461,Z1461⟩,⟨Z2313,Z6168,Z2313,Z2313⟩,⟨Z3534,(R Z6911 u75 75),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z739 71),Z5095,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1728 36),(R Z5611 u114 114),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6382,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3763,(R Z7261 u75 75),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4307,(R Z7622 u83 83),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R Z1018 u83 83) u88 88) u92 92),Z5238,(R (R (R Z1018 u83 83) u88 88) u92 92),(R (R (R Z1018 u83 83) u88 88) u92 92)⟩,⟨(R u7 Z1984 7),Z5820,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),(R Z6646 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R Z4687 u114 114),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨(R u121 Z1277 121),(R Z5384 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,(R Z6024 u52 52),Z2180,Z2180⟩,⟨Z3357,(R Z6814 u83 83),Z3357,Z3357⟩⟩,⟨⟨Z615,(R Z4985 u114 114),Z615,Z615⟩,⟨Z1555,(R Z5510 u93 93),Z1555,Z1555⟩,⟨(R u126 Z2388 126),(R Z6214 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3589,Z6976,Z3589,Z3589⟩⟩,⟨⟨(R u76 Z795 76),(R Z5121 u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u115 Z1805 115),(R Z5632 u114 114),(R u115 Z1805 115),(R u115 Z1805 115)⟩,⟨(R u115 Z2701 115),(R Z6425 u83 83),(R u115 Z2701 115),(R u115 Z2701 115)⟩,⟨Z3829,(R (R Z7288 u52 52) u75 75),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3881,Z7388,(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R (R Z5164 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,(R (R Z5737 u63 63) u127 127),Z1894,Z1894⟩,⟨(R u126 Z2812 126),Z6476,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z268,(R Z4392 u93 93),Z7769,Z268⟩,⟨(R u24 Z1079 24),Z5310,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2033,(R Z5860 u114 114),Z2033,Z2033⟩,⟨(R u121 (R u115 Z3046 115) 121),(R Z6695 u52 52),(R u121 (R u115 Z3046 115) 121),(R u121 (R u115 Z3046 115) 121)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4920 u63 63) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1353,(R Z5422 u93 93),Z1353,Z1353⟩,⟨(R Z2238 u75 75),Z6078,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3430,Z6864,Z3430,Z3430⟩⟩,⟨⟨Z666,(R (R Z5053 u63 63) u127 127),Z666,Z666⟩,⟨(R u28 (R u24 Z1617 24) 28),(R (R Z5553 u93 93) u114 114),(R u28 (R u24 Z1617 24) 28),(R u28 (R u24 Z1617 24) 28)⟩,⟨(R Z2453 u127 127),Z6280,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3668,(R Z7101 u83 83),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4162,Z7506,(R u65 Z29 65)⟩,⟨Z901,(R (R Z5191 u63 63) u127 127),Z901,Z901⟩,⟨Z1924,(R (R Z5767 u63 63) u127 127),Z1924,Z1924⟩,⟨(R Z2875 u127 127),Z6585,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4464,(R Z7801 u52 52),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R Z5330 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u100 100),Z5958,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6731 u75 75),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z481 76),Z4945,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u28 Z1405 28),Z5455,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2271,Z6124,Z2271,Z2271⟩,⟨Z3495,Z6887,Z3495,Z3495⟩⟩,⟨⟨(R u7 Z707 7),Z5079,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),(R Z5582 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2504 u128 128),Z6340,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3715,(R Z7207 u75 75),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,(R Z7606 u83 83),(R u65 Z62 65)⟩,⟨(R u24 Z971 24),(R (R Z5221 u63 63) u127 127),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1965,(R Z5796 u114 114),Z1965,Z1965⟩,⟨(R u57 Z2943 57),(R Z6622 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4616,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u24 Z1205 24),Z5350,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u121 Z2126 121),Z6000,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3323,Z6771,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z587 76),(R Z4970 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 Z1504 62),(R Z5488 u114 114),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2334,(R (R Z6182 u75 75) u83 83),Z2334,Z2334⟩,⟨Z3548,Z6924,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z751 71),(R Z5102 u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5616 u63 63) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u115 Z2642 115),Z6392,(R u115 Z2642 115),(R u115 Z2642 115)⟩,⟨Z3780,(R Z7266 u75 75),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4311 u63 63) u127 127),(R (R Z7628 u52 52) u83 83),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1023,Z5243,Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z5832,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),Z6654,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u24 (R u7 Z344 7) 24),Z4716,(R u24 (R u7 Z344 7) 24),(R u24 (R u7 Z344 7) 24)⟩,⟨(R u28 Z1300 28),Z5395,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2187,Z6030,Z2187,Z2187⟩,⟨Z3376,Z6821,Z3376,Z3376⟩⟩,⟨⟨Z623,Z5010,Z623,Z623⟩,⟨(R Z1577 u63 63),(R Z5514 u93 93),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u126 Z2394 126),(R Z6222 u75 75),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3610,Z7006,Z3610,Z3610⟩⟩,⟨⟨Z800,Z5138,Z800,Z800⟩,⟨(R u36 Z1820 36),(R Z5641 u114 114),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2731,(R Z6430 u83 83),Z2731,Z2731⟩,⟨Z3854,Z7301,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4116,(R Z7414 u83 83),(R u1 Z17 1)⟩,⟨Z873,(R Z5172 u114 114),Z873,Z873⟩,⟨Z1899,Z5748,Z1899,Z1899⟩,⟨Z2825,Z6484,Z2825,Z2825⟩⟩,⟨⟨Z289,(R (R (R Z4418 u63 63) u93 93) u127 127),Z7777,Z289⟩,⟨Z1121,Z5314,Z1121,Z1121⟩,⟨(R u36 Z2042 36),(R (R Z5871 u63 63) u127 127),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u121 (R u115 Z3059 115) 121),(R Z6702 u52 52),(R u121 (R u115 Z3059 115) 121),(R u121 (R u115 Z3059 115) 121)⟩⟩,⟨⟨Z459,Z4924,Z459,Z459⟩,⟨(R (R (R Z1388 u75 75) u83 83) u92 92),(R Z5427 u93 93),(R (R (R Z1388 u75 75) u83 83) u92 92),(R (R (R Z1388 u75 75) u83 83) u92 92)⟩,⟨Z2242,Z6086,Z2242,Z2242⟩,⟨Z3447,Z6870,Z3447,Z3447⟩⟩,⟨⟨Z679,Z5057,Z679,Z679⟩,⟨(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R Z5560 u93 93) u114 114),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128),(R (R (R (R Z1654 u88 88) u92 92) u94 94) u128 128)⟩,⟨Z2463,(R Z6300 u83 83),Z2463,Z2463⟩,⟨Z3674,Z7142,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4178,Z7558,(R u65 Z33 65)⟩,⟨Z911,Z5199,Z911,Z911⟩,⟨Z1937,(R (R Z5773 u63 63) u127 127),Z1937,Z1937⟩,⟨Z2905,Z6592,Z2905,Z2905⟩⟩,⟨⟨(R u7 Z314 7),Z4528,(R Z7813 u52 52),(R u7 Z314 7)⟩,⟨(R u7 Z1149 7),(R Z5336 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2082 u100 100),Z5968,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u62 Z3183 62),Z6743,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z485,Z4950,Z485,Z485⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5465,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u76 Z2278 76),Z6144,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3503,Z6893,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z716 7),Z5086,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1704 65),(R (R (R Z5586 u63 63) u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),(R Z6352 u83 83),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3738,(R (R Z7221 u75 75) u83 83),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4260 u93 93),(R Z7612 u83 83),(R u65 Z66 65)⟩,⟨(R u24 Z976 24),(R Z5227 u93 93),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1971,(R Z5804 u114 114),Z1971,Z1971⟩,⟨(R u57 Z2948 57),Z6630,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4644,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),Z5371,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2151,Z6008,Z2151,Z2151⟩,⟨Z3331,(R Z6793 u83 83),Z3331,Z3331⟩⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u92 92),(R Z4976 u93 93),(R (R u76 (R Z595 u75 75) 76) u92 92),(R (R u76 (R Z595 u75 75) 76) u92 92)⟩,⟨(R u62 Z1513 62),(R Z5497 u114 114),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2345,(R Z6198 u75 75),Z2345,Z2345⟩,⟨Z3564,Z6938,Z3564,Z3564⟩⟩,⟨⟨Z774,(R (R Z5109 u93 93) u114 114),Z774,Z774⟩,⟨(R Z1763 u114 114),Z5622,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u115 Z2660 115),(R Z6404 u83 83),(R u115 Z2660 115),(R u115 Z2660 115)⟩,⟨Z3803,(R Z7273 u75 75),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4332,(R Z7658 u52 52),(R u76 Z184 76)⟩,⟨Z1044,(R (R Z5267 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u7 Z1997 7),(R (R Z5837 u63 63) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),Z6664,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4730 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5401,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2196,Z6042,Z2196,Z2196⟩,⟨Z3385,Z6848,Z3385,Z3385⟩⟩,⟨⟨Z647,Z5019,Z647,Z647⟩,⟨Z1585,(R Z5519 u93 93),Z1585,Z1585⟩,⟨Z2406,(R Z6232 u75 75),Z2406,Z2406⟩,⟨Z3644,(R Z7032 u52 52),Z3644,Z3644⟩⟩,⟨⟨Z808,Z5146,Z808,Z808⟩,⟨(R u36 Z1827 36),Z5650,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2744 u54 54),(R Z6438 u83 83),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨Z3861,Z7337,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4128,Z7456,(R u65 Z21 65)⟩,⟨Z882,(R (R Z5177 u63 63) u127 127),Z882,Z882⟩,⟨Z1905,(R (R Z5752 u63 63) u127 127),Z1905,Z1905⟩,⟨(R (R Z2850 u51 51) u63 63),Z6569,(R (R Z2850 u51 51) u63 63),(R (R Z2850 u51 51) u63 63)⟩⟩,⟨⟨Z293,Z4432,Z7788,Z293⟩,⟨(R Z1127 u94 94),Z5319,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2058,Z5890,Z2058,Z2058⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6712 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4931 u114 114),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R (R Z1392 u75 75) u83 83) u92 92),Z5433,(R (R (R Z1392 u75 75) u83 83) u92 92),(R (R (R Z1392 u75 75) u83 83) u92 92)⟩,⟨(R u36 Z2247 36),Z6092,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3467,Z6877,Z3467,Z3467⟩⟩,⟨⟨Z691,Z5064,Z691,Z691⟩,⟨Z1659,(R (R (R Z5565 u63 63) u93 93) u127 127),Z1659,Z1659⟩,⟨(R (R Z2480 u46 46) u64 64),Z6320,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3689,Z7153,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4184,(R Z7572 u83 83),(R u1 Z37 1)⟩,⟨(R Z915 u114 114),Z5206,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1951,Z5784,Z1951,Z1951⟩,⟨(R (R Z2928 u88 88) u128 128),Z6604,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),Z4554,Z7827,(R u71 Z318 71)⟩,⟨(R (R Z1177 u83 83) u88 88),Z5341,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u57 Z2095 57),Z5976,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3204 126),(R Z6756 u75 75),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z512,Z4955,Z512,Z512⟩,⟨Z1449,(R (R Z5472 u63 63) u127 127),Z1449,Z1449⟩,⟨(R Z2289 u100 100),Z6160,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3519,Z6897,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z723 7),Z5091,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1720,Z5606,Z1720,Z1720⟩,⟨(R u121 (R u115 Z2547 115) 121),Z6374,(R u121 (R u115 Z2547 115) 121),(R u121 (R u115 Z2547 115) 121)⟩,⟨Z3759,(R (R (R Z7225 u52 52) u75 75) u83 83),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4272,(R Z7618 u83 83),(R u65 Z70 65)⟩,⟨(R u28 Z984 28),(R Z5233 u93 93),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1975,(R (R Z5813 u63 63) u127 127),Z1975,Z1975⟩,⟨(R u121 Z2952 121),Z6638,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4670 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1265 121),(R Z5376 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2162 u46 46),Z6016,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3351,(R Z6810 u83 83),Z3351,Z3351⟩⟩,⟨⟨Z599,Z4981,Z599,Z599⟩,⟨(R u62 Z1519 62),(R (R Z5505 u63 63) u127 127),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2380 126),(R Z6206 u75 75),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3582,(R Z6963 u83 83),Z3582,Z3582⟩⟩,⟨⟨(R Z783 u12 12),Z5116,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1776,(R Z5626 u114 114),Z1776,Z1776⟩,⟨(R u115 (R Z2664 u83 83) 115),(R Z6418 u83 83),(R u115 (R Z2664 u83 83) 115),(R u115 (R Z2664 u83 83) 115)⟩,⟨Z3824,(R Z7279 u75 75),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4358,Z7667,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1056,(R (R Z5284 u63 63) u127 127),Z1056,Z1056⟩,⟨(R u71 Z2013 71),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6678,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z387,Z4906,Z387,Z387⟩,⟨Z1341,(R (R (R Z5407 u63 63) u114 114) u127 127),Z1341,Z1341⟩,⟨Z2212,(R Z6050 u83 83),Z2212,Z2212⟩,⟨Z3412,Z6852,Z3412,Z3412⟩⟩,⟨⟨Z652,(R (R Z5028 u63 63) u127 127),Z652,Z652⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5534 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2428,Z6260,Z2428,Z2428⟩,⟨Z3651,Z7054,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z823 1),(R Z5151 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1836 36),(R (R Z5716 u63 63) u127 127),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2766,(R Z6446 u83 83),Z2766,Z2766⟩,⟨Z3868,Z7371,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3877,Z7383,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),Z5158,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,(R (R Z5731 u63 63) u127 127),Z1885,Z1885⟩,⟨(R u126 Z2800 126),Z6468,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4368 u63 63) u127 127),Z7677,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1075 u93 93),(R (R (R Z5302 u63 63) u114 114) u127 127),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u71 Z2022 71),(R (R Z5852 u63 63) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3021 57),Z6690,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4914,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1350 28),(R Z5418 u93 93),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2232,Z6070,Z2232,Z2232⟩,⟨Z3425,Z6860,Z3425,Z3425⟩⟩,⟨⟨Z658,(R Z5045 u114 114),Z658,Z658⟩,⟨(R u28 (R u24 Z1611 24) 28),(R Z5544 u93 93),(R u28 (R u24 Z1611 24) 28),(R u28 (R u24 Z1611 24) 28)⟩,⟨(R Z2450 u127 127),Z6272,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3661,Z7073,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4152,(R Z7495 u83 83),(R u65 Z26 65)⟩,⟨Z891,Z5188,Z891,Z891⟩,⟨Z1920,Z5759,Z1920,Z1920⟩,⟨(R u115 Z2858 115),Z6580,(R u115 Z2858 115),(R u115 Z2858 115)⟩⟩,⟨⟨Z298,Z4458,Z7798,Z298⟩,⟨(R u24 (R u7 Z1137 7) 24),(R (R Z5326 u63 63) u127 127),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2072,Z5942,Z2072,Z2072⟩,⟨(R (R Z3123 u92 92) u128 128),Z6724,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z478 76),Z4939,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1399 28),Z5440,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u36 Z2256 36),Z6110,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3473,(R Z6884 u75 75),Z3473,Z3473⟩⟩,⟨⟨(R Z703 u94 94),Z5075,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1692 65),(R (R Z5575 u93 93) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,Z6332,Z2498,Z2498⟩,⟨Z3710,(R Z7182 u75 75),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4197 u93 93),(R Z7602 u83 83),(R u1 Z43 1)⟩,⟨(R Z942 u51 51),(R Z5216 u114 114),(R Z942 u51 51),(R Z942 u51 51)⟩,⟨Z1960,(R Z5790 u114 114),Z1960,Z1960⟩,⟨(R u57 Z2939 57),Z6616,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4590,(R Z7844 u52 52),(R u71 Z324 71)⟩,⟨(R u24 Z1200 24),(R Z5346 u114 114),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u121 Z2121 121),Z5993,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,(R Z6761 u75 75),Z3319,Z3319⟩⟩,⟨⟨Z519,(R Z4966 u93 93),Z519,Z519⟩,⟨Z1469,Z5484,Z1469,Z1469⟩,⟨(R Z2316 u46 46),(R Z6172 u75 75),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3545,Z6918,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z740 71),(R Z5096 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,Z5613,Z1729,Z1729⟩,⟨(R (R Z2582 u52 52) u54 54),Z6384,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3775,(R Z7262 u75 75),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4308,(R Z7623 u83 83),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1020 u83 83) u92 92),Z5239,(R (R Z1020 u83 83) u92 92),(R (R Z1020 u83 83) u92 92)⟩,⟨(R u7 Z1986 7),(R (R Z5822 u63 63) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R Z6648 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4688 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1282 u93 93),Z5387,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2183,Z6026,Z2183,Z2183⟩,⟨Z3372,(R Z6815 u83 83),Z3372,Z3372⟩⟩,⟨⟨Z618,Z4987,Z618,Z618⟩,⟨Z1565,(R Z5511 u93 93),Z1565,Z1565⟩,⟨(R u126 Z2390 126),(R Z6216 u75 75),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3596,Z6977,Z3596,Z3596⟩⟩,⟨⟨(R u76 Z796 76),Z5123,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u115 Z1808 115),Z5636,(R u115 Z1808 115),(R u115 Z1808 115)⟩,⟨Z2710,(R Z6426 u83 83),Z2710,Z2710⟩,⟨Z3830,Z7293,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4050,(R Z7390 u52 52),(R u1 Z14 1)⟩,⟨(R Z859 u83 83),Z5168,(R Z859 u83 83),(R Z859 u83 83)⟩,⟨Z1895,(R Z5740 u114 114),Z1895,Z1895⟩,⟨(R u126 Z2813 126),Z6478,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z269,(R (R Z4398 u93 93) u114 114),Z7771,Z269⟩,⟨(R u24 Z1088 24),(R (R Z5311 u63 63) u127 127),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨(R u36 Z2035 36),(R (R (R Z5861 u63 63) u114 114) u127 127),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z3047 121),(R Z6696 u52 52),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z440,Z4921,Z440,Z440⟩,⟨Z1358,(R Z5423 u93 93),Z1358,Z1358⟩,⟨(R Z2239 u75 75),Z6080,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3441,Z6865,Z3441,Z3441⟩⟩,⟨⟨(R Z675 u46 46),Z5054,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u28 Z1618 28),(R Z5557 u93 93),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨Z2454,Z6284,Z2454,Z2454⟩,⟨Z3670,(R Z7102 u83 83),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4166 u114 114),Z7508,(R u65 Z30 65)⟩,⟨Z902,(R (R Z5192 u63 63) u127 127),Z902,Z902⟩,⟨Z1925,(R Z5768 u114 114),Z1925,Z1925⟩,⟨Z2878,Z6586,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4466 u63 63) u127 127),Z7808,(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R Z5331 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2079 u100 100),Z5960,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6735 u83 83),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4946 u114 114),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u28 Z1407 28),Z5462,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u76 Z2272 76),Z6136,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3498,(R Z6888 u83 83),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z710 7),Z5081,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5583 u63 63) u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2505 u128 128),(R Z6344 u52 52),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3716,(R Z7209 u75 75),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4249 u63 63) u127 127),(R Z7607 u83 83),(R u65 Z63 65)⟩,⟨(R u28 Z972 28),(R Z5222 u93 93),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1966,Z5798,Z1966,Z1966⟩,⟨(R u57 Z2944 57),(R Z6624 u52 52),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4618 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u24 Z1206 24),(R (R Z5351 u63 63) u127 127),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u121 Z2128 121),Z6002,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3324,Z6773,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z590 76),(R Z4972 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u62 Z1507 62),Z5492,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2336,(R (R Z6184 u75 75) u83 83),Z2336,Z2336⟩,⟨Z3550,Z6926,Z3550,Z3550⟩⟩,⟨⟨(R Z754 u75 75),(R Z5104 u93 93),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R Z1760 u100 100),Z5618,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u115 Z2644 115),(R Z6394 u52 52),(R u115 Z2644 115),(R u115 Z2644 115)⟩,⟨Z3782,(R Z7267 u75 75),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4312 u63 63) u127 127),Z7654,Z141⟩,⟨Z1028,Z5245,Z1028,Z1028⟩,⟨(R u7 Z1993 7),(R (R Z5834 u63 63) u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z6656,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4720 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1302 28),(R (R Z5396 u63 63) u127 127),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2188,Z6031,Z2188,Z2188⟩,⟨Z3378,Z6823,Z3378,Z3378⟩⟩,⟨⟨Z625,(R (R Z5011 u63 63) u127 127),Z625,Z625⟩,⟨(R Z1578 u63 63),(R (R Z5515 u93 93) u114 114),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2396,(R Z6224 u75 75),Z2396,Z2396⟩,⟨Z3611,Z7011,Z3611,Z3611⟩⟩,⟨⟨(R u76 Z801 76),Z5141,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u36 Z1822 36),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2735,(R Z6432 u83 83),Z2735,Z2735⟩,⟨Z3858,Z7314,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4118 u63 63) u127 127),(R Z7417 u83 83),(R u1 Z18 1)⟩,⟨Z875,Z5174,Z875,Z875⟩,⟨Z1900,(R (R Z5749 u63 63) u127 127),Z1900,Z1900⟩,⟨Z2828,(R Z6488 u52 52),Z2828,Z2828⟩⟩,⟨⟨Z290,(R (R (R Z4419 u63 63) u93 93) u127 127),Z7783,Z290⟩,⟨(R (R Z1123 u88 88) u94 94),Z5316,(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2044,(R (R Z5872 u63 63) u127 127),Z2044,Z2044⟩,⟨(R u121 Z3060 121),(R Z6704 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z461 u12 12),Z4926,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5429 u93 93),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2243,Z6087,Z2243,Z2243⟩,⟨Z3451,Z6874,Z3451,Z3451⟩⟩,⟨⟨Z680,(R Z5059 u93 93),Z680,Z680⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5562 u93 93),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨Z2472,Z6304,Z2472,Z2472⟩,⟨Z3675,Z7145,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4181,(R Z7559 u52 52),(R u65 Z34 65)⟩,⟨(R Z912 u114 114),Z5200,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5776 u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2910,(R Z6596 u52 52),Z2910,Z2910⟩⟩,⟨⟨(R u7 Z315 7),Z4544,Z7823,(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),(R Z5337 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z5970,Z2083,Z2083⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R Z6748 u75 75),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z486,(R (R Z4951 u63 63) u127 127),Z486,Z486⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5466,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u76 Z2281 76),Z6150,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3505,Z6894,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5087 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1706,Z5598,Z1706,Z1706⟩,⟨(R u57 Z2515 57),Z6356,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3754,(R (R Z7222 u75 75) u83 83),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4261,(R Z7613 u83 83),(R u65 Z67 65)⟩,⟨(R u28 Z978 28),(R Z5228 u93 93),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1972,(R Z5805 u114 114),Z1972,Z1972⟩,⟨(R u121 Z2949 121),Z6632,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4646 u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),(R (R Z5372 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u46 46),Z6010,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3335,Z6798,Z3335,Z3335⟩⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u92 92),(R Z4977 u93 93),(R (R u76 (R Z596 u75 75) 76) u92 92),(R (R u76 (R Z596 u75 75) 76) u92 92)⟩,⟨(R u62 Z1515 62),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2346,(R Z6199 u75 75),Z2346,Z2346⟩,⟨Z3566,Z6951,Z3566,Z3566⟩⟩,⟨⟨(R Z779 u12 12),(R Z5112 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5623,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u115 (R Z2661 u83 83) 115),(R Z6414 u83 83),(R u115 (R Z2661 u83 83) 115),(R u115 (R Z2661 u83 83) 115)⟩,⟨Z3805,(R Z7274 u75 75),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4334,Z7660,(R Z190 u100 100)⟩,⟨Z1046,Z5270,Z1046,Z1046⟩,⟨(R u71 Z2007 71),(R Z5839 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2965,(R Z6668 u52 52),Z2965,Z2965⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4732 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5402 u63 63) u127 127),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2198,Z6044,Z2198,Z2198⟩,⟨Z3386,Z6849,Z3386,Z3386⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5020 u63 63) u127 127),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1600 u93 93),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2408,Z6236,Z2408,Z2408⟩,⟨Z3645,(R (R Z7040 u75 75) u83 83),Z3645,Z3645⟩⟩,⟨⟨Z811,(R (R Z5147 u63 63) u127 127),Z811,Z811⟩,⟨(R u36 Z1829 36),(R (R Z5651 u63 63) u127 127),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2748,(R Z6440 u83 83),Z2748,Z2748⟩,⟨Z3862,Z7364,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4130,Z7457,(R u65 Z22 65)⟩,⟨Z883,(R Z5180 u114 114),Z883,Z883⟩,⟨Z1908,Z5753,Z1908,Z1908⟩,⟨(R u115 Z2852 115),Z6570,(R u115 Z2852 115),(R u115 Z2852 115)⟩⟩,⟨⟨Z294,Z4436,(R Z7789 u52 52),Z294⟩,⟨(R (R Z1128 u88 88) u94 94),Z5320,(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2059,Z5895,Z2059,Z2059⟩,⟨Z3105,Z6713,Z3105,Z3105⟩⟩,⟨⟨(R u76 Z470 76),Z4933,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1393 u75 75) u83 83),Z5434,(R (R Z1393 u75 75) u83 83),(R (R Z1393 u75 75) u83 83)⟩,⟨Z2248,(R Z6094 u52 52),Z2248,Z2248⟩,⟨Z3469,Z6878,Z3469,Z3469⟩⟩,⟨⟨Z693,Z5066,Z693,Z693⟩,⟨(R u1 Z1663 1),(R (R Z5566 u93 93) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z6322,Z2485,Z2485⟩,⟨Z3690,Z7164,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4186 u63 63) u127 127),(R Z7597 u83 83),(R u1 Z38 1)⟩,⟨(R Z916 u114 114),(R (R Z5207 u63 63) u127 127),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1952,(R (R Z5785 u63 63) u127 127),Z1952,Z1952⟩,⟨(R (R Z2929 u88 88) u128 128),Z6610,(R (R Z2929 u88 88) u128 128),(R (R Z2929 u88 88) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4582,(R Z7828 u52 52),(R u71 Z319 71)⟩,⟨(R u24 Z1187 24),Z5342,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u121 Z2112 121),(R Z5978 u83 83),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3205 126),(R Z6757 u75 75),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z514 u12 12),Z4956,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1450,Z5474,Z1450,Z1450⟩,⟨Z2295,(R Z6162 u52 52),Z2295,Z2295⟩,⟨Z3521,Z6898,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z725 7),Z5092,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u36 Z1723 36),(R (R Z5607 u63 63) u127 127),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 (R u115 Z2548 115) 121),Z6376,(R u121 (R u115 Z2548 115) 121),(R u121 (R u115 Z2548 115) 121)⟩,⟨Z3760,(R Z7232 u75 75),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4286,(R Z7619 u83 83),(R u65 Z71 65)⟩,⟨(R u28 (R u24 Z987 24) 28),(R (R (R Z5234 u63 63) u93 93) u127 127),(R u28 (R u24 Z987 24) 28),(R u28 (R u24 Z987 24) 28)⟩,⟨Z1976,Z5814,Z1976,Z1976⟩,⟨(R u121 Z2953 121),Z6640,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R (R Z4672 u63 63) u127 127),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨(R u121 Z1270 121),Z5380,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2173,Z6018,Z2173,Z2173⟩,⟨Z3352,(R Z6811 u83 83),Z3352,Z3352⟩⟩,⟨⟨Z602,Z4982,Z602,Z602⟩,⟨(R u62 Z1520 62),Z5506,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2382 126),(R Z6208 u75 75),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3583,(R Z6965 u83 83),Z3583,Z3583⟩⟩,⟨⟨(R u76 Z785 76),Z5117,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1791 u51 51),Z5628,(R Z1791 u51 51),(R Z1791 u51 51)⟩,⟨(R u115 (R Z2665 u83 83) 115),(R Z6420 u83 83),(R u115 (R Z2665 u83 83) 115),(R u115 (R Z2665 u83 83) 115)⟩,⟨Z3825,(R (R Z7281 u52 52) u75 75),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4362,Z7668,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1070 u93 93),Z5290,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2016 71),Z5848,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6680,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4907 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1344 28),(R (R Z5414 u63 63) u127 127),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2217,(R Z6052 u83 83),Z2217,Z2217⟩,⟨Z3413,Z6856,Z3413,Z3413⟩⟩,⟨⟨Z653,(R (R Z5035 u63 63) u127 127),Z653,Z653⟩,⟨(R Z1604 u127 127),(R (R Z5536 u93 93) u114 114),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2434,Z6262,Z2434,Z2434⟩,⟨Z3653,Z7059,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z825 1),Z5153,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5719 u114 114),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2767,(R Z6448 u83 83),Z2767,Z2767⟩,⟨Z3873,Z7372,Z3873,Z3873⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36231 ok36231)
