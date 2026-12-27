import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s45368 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819740903416971292) (lf 7674728336952530599984) (lf 57349)) (node (lf 55528894275619) (lf 8043600165833586163756) (lf 55528894275619) (lf 55528894275619)) (node (lf 120410416455883) (lf 8855446078252865290324) (lf 120410416455883) (lf 120410416455883)) (node (lf 132507192107241) (lf 1130522265135022122) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 614411) (lf 100064886734902) (lf 614411) (lf 614411)) (node (lf 11068316686594672459788) (lf 1008905279020417076) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 132506252353743) (lf 1103473177297993736) (lf 132506252353743) (lf 132506252353743)) (node (lf 136905574121688) (lf 1130534361910591562) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 3422773267) (lf 1008922873824018516) (lf 3422773267) (lf 3422773267)) (node (lf 7986405399) (lf 864791191127326774) (lf 7986405399) (lf 7986405399)) (node (lf 52232909840411) (lf 1130507970007253012) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 6124985642184786214924) (lf 3244321) (lf 3244321))) (node (node (lf 85232590957989897477251082) (lf 8855256896282189807644) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953567408) (lf 7114358842) (lf 12953567408) (lf 12953567408)) (node (lf 13134604253569890156580) (lf 138001863180320) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424597) (lf 1044939577221431318) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335429) (lf 1080949681804935196) (lf 1071984267414585406) (lf 1335429)) (node (lf 10847144912192639614982) (lf 7527136367765052981292) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912724082885) (lf 1117012562409193562) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 1103503966308384816) (lf 974899) (lf 974899))) (node (node (lf 112710479093893) (lf 100064887128118) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 8043699249423435006004) (lf 7449468971) (lf 7449468971)) (node (lf 1794259) (lf 1130522262853320712) (lf 1794259) (lf 1794259)) (node (lf 210014103650366) (lf 134706148212846) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10537312403) (lf 1035951068658057312) (lf 10537312403) (lf 10537312403)) (node (lf 171531867521078) (lf 8855392018564662329398) (lf 171531867521078) (lf 171531867521078)) (node (lf 14832853149) (lf 1103472078725873686) (lf 14832853149) (lf 14832853149)) (node (lf 3375405) (lf 1044917586317459468) (lf 3375405) (lf 3375405))) (node (node (lf 10478020867438799962132) (lf 8486367050803601473564) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14161633475) (lf 9150503900445091135552) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 1103478676735262756) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375461) (lf 999883785980084250) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483101701) (lf 1080958477897957420) (lf 1044957172897398858) (lf 2483101701)) (node (lf 15637815433) (lf 9150539918246993887276) (lf 15637815433) (lf 15637815433)) (node (lf 1695823) (lf 1080990361923141732) (lf 1695823) (lf 1695823)) (node (lf 2056371) (lf 138004280098878) (lf 2056371) (lf 2056371))) (node (node (lf 1187975) (lf 9328951354) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 981883681927544884) (lf 132503030833297) (lf 132503030833297)) (node (lf 9002984002601856041108) (lf 1130493675819008012) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211529) (lf 127552475889672) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856606773254) (lf 6715389547731715719196) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094124061) (lf 8855473083357955145782) (lf 4094124061) (lf 4094124061)) (node (lf 15101321423) (lf 1130517865746268182) (lf 15101321423) (lf 15101321423)) (node (lf 3277113) (lf 7969732107153134878732) (lf 3277113) (lf 3277113))) (node (node (lf 6375596059) (lf 8486484144393913319452) (lf 6375596059) (lf 6375596059)) (node (lf 1630279) (lf 1008911876761583680) (lf 1630279) (lf 1630279)) (node (lf 1630363545429098538) (lf 138004279885860) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408241) (lf 127557308121120) (lf 3408241) (lf 3408241)))) (node (node (node (lf 73735) (lf 981883684142137396) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 1116987273641803820) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 138001460928574) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 1130517868967493702) (lf 8121147447) (lf 8121147447))) (node (node (lf 5435957257) (lf 1008911878976176192) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 864791188308705334) (lf 1482805) (lf 1482805)) (node (lf 1777753) (lf 1103500665357533196) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 8191237149027105013768) (lf 3195157) (lf 3195157))) (node (node (lf 14563844233) (lf 8043591149838238384156) (lf 14563844233) (lf 14563844233)) (node (lf 106115691372703) (lf 1035940071326974010) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976714764496) (lf 1130512368456482842) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3342663) (lf 7969687075554907602964) (lf 3342663) (lf 3342663))) (node (node (lf 1335331) (lf 9150666010240467468316) (lf 1335331) (lf 1335331)) (node (lf 5973352457) (lf 9150566957436944203852) (lf 5973352457) (lf 5973352457)) (node (lf 7449960527) (lf 1130522264866586662) (lf 7449960527) (lf 7449960527)) (node (lf 3375485) (lf 1071984265803972646) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 548869) (lf 918820090991050759) (lf 7969876249829001691198) (lf 548869)) (node (lf 11611185315) (lf 8855256905078282829868) (lf 11611185315) (lf 11611185315)) (node (lf 927853687049044106) (lf 1117009263874310228) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507191877809) (lf 1130534359763107882) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1663115) (lf 918834388870463542) (lf 1663115) (lf 1663115)) (node (lf 97318390243469) (lf 1080962874132086836) (lf 97318390243469) (lf 97318390243469)) (node (lf 132506252353681) (lf 1103478674856214536) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056413) (lf 134705745363024) (lf 2056413) (lf 2056413))) (node (node (lf 14161191059) (lf 1117009263874179079) (lf 14161191059) (lf 14161191059)) (node (lf 855784546461073558) (lf 8043699250522946633782) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1558295504352788506) (lf 1130514567077117972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195173) (lf 7231790286609372577804) (lf 3195173) (lf 3195173))) (node (node (lf 711654513434574986) (lf 954848888547131420) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1597507) (lf 1080990361923141690) (lf 1597507) (lf 1597507)) (node (lf 56631493189671) (lf 134704133701664) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391835) (lf 1044946174291296278) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1335431) (lf 94567328596012) (lf 1044946177378304068) (lf 1335431)) (node (lf 15503646887) (lf 864785693166534700) (lf 15503646887) (lf 15503646887)) (node (lf 121509793849485) (lf 1080983764853407834) (lf 121509793849485) (lf 121509793849485)) (node (lf 13651122103079349665842) (lf 1103512762401538096) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 7527046280383705464964) (lf 1116992772475125814) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 918833287144243252) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 138004279656456) (lf 14698569875) (lf 14698569875)) (node (lf 3227907) (lf 630578716770140168) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283283) (lf 126453166162020) (lf 117110136283283) (lf 117110136283283)) (node (lf 33539064422427) (lf 981884781439172662) (lf 33539064422427) (lf 33539064422427)) (node (lf 14832804045) (lf 1130496975025029142) (lf 14832804045) (lf 14832804045)) (node (lf 3211569) (lf 7010456379322219577356) (lf 3211569) (lf 3211569))) (node (node (lf 86321998758028) (lf 8265060165114212745244) (lf 86321998758028) (lf 86321998758028)) (node (lf 5704884293) (lf 8486457142587358347328) (lf 5704884293) (lf 5704884293)) (node (lf 9076843046387410583718) (lf 1103489671851704356) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3506533) (lf 7969903251635556663322) (lf 3506533) (lf 3506533)))) (node (node (node (lf 2483200005) (lf 819754097288069172) (lf 1071984268622544976) (lf 2483200005)) (node (lf 127555161342088) (lf 9150566939844758159404) (lf 127555161342088) (lf 127555161342088)) (node (lf 7449747535) (lf 1117024657037197412) (lf 7449747535) (lf 7449747535)) (node (lf 9224480056518695862450) (lf 1103496271069052996) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695883) (lf 7114014731) (lf 1695883) (lf 1695883)) (node (lf 132504104607889) (lf 1008905279691817012) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967054535) (lf 1130496974353940492) (lf 14967054535) (lf 14967054535)) (node (lf 3178765) (lf 7674593206973476683784) (lf 3178765) (lf 3178765))) (node (node (lf 1252030385236402182) (lf 7822194192156302082076) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 4094074925) (lf 9150666024534118629430) (lf 4094074925) (lf 4094074925)) (node (lf 1008928926708908190) (lf 138004279771158) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440955) (lf 1044928581433901068) (lf 3440955) (lf 3440955))) (node (node (lf 10671579287) (lf 1008892085149630492) (lf 10671579287) (lf 10671579287)) (node (lf 15503777987) (lf 1080969471202197568) (lf 15503777987) (lf 15503777987)) (node (lf 15906480301) (lf 1103478676869480486) (lf 15906480301) (lf 15906480301)) (node (lf 3359091) (lf 1044931881579446308) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1122439) (lf 98962757812235) (lf 1122439) (lf 1122439)) (node (lf 94569476931722) (lf 7527091336166825705524) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040845519) (lf 138004682154094) (lf 16040845519) (lf 16040845519)) (node (lf 16712130791) (lf 1130525565549002822) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 105560230330375) (lf 9731940489) (lf 9731940489)) (node (lf 3557072917) (lf 1008906378532044854) (lf 3557072917) (lf 3557072917)) (node (lf 8120967257) (lf 138004279689228) (lf 8120967257) (lf 8120967257)) (node (lf 3277079) (lf 1044943974328483848) (lf 3277079) (lf 3277079))) (node (node (lf 118757323341960) (lf 810733701947621404) (lf 118757323341960) (lf 118757323341960)) (node (lf 105565935550622) (lf 1035944469373550650) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709823844560) (lf 1130525562596212762) (lf 123709823844560) (lf 123709823844560)) (node (lf 3162443) (lf 882786895388737556) (lf 3162443) (lf 3162443))) (node (node (lf 3422904355) (lf 7527082324569524437036) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 9150593979034708475980) (lf 1663051) (lf 1663051)) (node (lf 131957436235982) (lf 1103512761730449446) (lf 131957436235982) (lf 131957436235982)) (node (lf 3473789) (lf 7453340383171314171946) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 548875) (lf 954848888546885643) (lf 7969885257028256448574) (lf 548875)) (node (lf 11611185285) (lf 954857684640153644) (lf 11611185285) (lf 11611185285)) (node (lf 1679437) (lf 1080980466318524500) (lf 1679437) (lf 1679437)) (node (lf 1085498367919587536) (lf 1130511270421233712) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 80999653353768227677749252) (lf 981884783653765174) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1062944631225090188) (lf 8043645206227906461748) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069898670224) (lf 1103489669972656136) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 137455329968348) (lf 1130525566756962392) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 12013756563) (lf 1008926172627337306) (lf 12013756563) (lf 12013756563)) (node (lf 1107989974220062870) (lf 918834386655871030) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9224371956933029675210) (lf 1130525562193559572) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260711) (lf 7969660049559096819724) (lf 3260711) (lf 3260711))) (node (node (lf 981871590588432522) (lf 85769020981276) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6644392003) (lf 1117024657037197370) (lf 6644392003) (lf 6644392003)) (node (lf 13208400242012121219110) (lf 138003608223776) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539291) (lf 738675003700281370) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597579) (lf 981879282806915079) (lf 1044953873959813188) (lf 1597579)) (node (lf 11208532105) (lf 9150449846254446313516) (lf 11208532105) (lf 11208532105)) (node (lf 121509793800333) (lf 123152416669792) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 1130512370872401982) (lf 2007251) (lf 2007251))) (node (node (lf 253969) (lf 105562444922938) (lf 253969) (lf 253969)) (node (lf 11216124826914795126800) (lf 8265096207105371308084) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 48933972254741) (lf 1103463281961631756) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293443) (lf 7010438362724686807048) (lf 3293443) (lf 3293443))) (node (node (lf 12147925125) (lf 136347495727115) (lf 12147925125) (lf 12147925125)) (node (lf 32439015923739) (lf 1008906379203444790) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 1130507970141470742) (lf 1826911) (lf 1826911)) (node (lf 3326257) (lf 7969687071156861091852) (lf 3326257) (lf 3326257))) (node (node (lf 120956816359564) (lf 8855355975473992138780) (lf 120956816359564) (lf 120956816359564)) (node (lf 117111747289283) (lf 8265123235300205346880) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175145191) (lf 1103492970386636836) (lf 16175145191) (lf 16175145191)) (node (lf 3424615) (lf 882809985133166624) (lf 3424615) (lf 3424615)))) (node (node (node (lf 13221568645) (lf 864790093561856052) (lf 13221568645) (lf 13221568645)) (node (lf 58827026571307) (lf 8855446056262632734764) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989319) (lf 137997837049864) (lf 6375989319) (lf 6375989319)) (node (lf 958549) (lf 1103503967650562116) (lf 958549) (lf 958549))) (node (node (lf 927828394321723526) (lf 136347495383051) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 3959857203) (lf 98963160858676) (lf 3959857203) (lf 3959857203)) (node (lf 14564253847) (lf 1103486371706159116) (lf 14564253847) (lf 14564253847)) (node (lf 3293453) (lf 7305766411889671651336) (lf 3293453) (lf 3293453))) (node (node (lf 12282224791) (lf 774704904928591900) (lf 12282224791) (lf 12282224791)) (node (lf 35738356244535) (lf 1008911876090232890) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332689952801) (lf 1130493676758532122) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277119) (lf 1044949472155140108) (lf 3277119) (lf 3277119))) (node (node (lf 14966579351) (lf 9150593952646429409308) (lf 14966579351) (lf 14966579351)) (node (lf 5973270597) (lf 9150620994035402981440) (lf 5973270597) (lf 5973270597)) (node (lf 7584211051) (lf 1103489671985922086) (lf 7584211051) (lf 7584211051)) (node (lf 3375481) (lf 7305766428382346068006) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1122313) (lf 98965375500340) (lf 1122313) (lf 1122313)) (node (lf 33538393350187) (lf 819754094939258932) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192783) (lf 1130484879457419272) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577781943) (lf 1130534361642156102) (lf 16577781943) (lf 16577781943))) (node (node (lf 14026940553) (lf 1116998269764829248) (lf 14026940553) (lf 14026940553)) (node (lf 134152566751396) (lf 1080963973643714614) (lf 134152566751396) (lf 134152566751396)) (node (lf 1843417) (lf 137998641659924) (lf 1843417) (lf 1843417)) (node (lf 3195163) (lf 8781587002582412951560) (lf 3195163) (lf 3195163))) (node (node (lf 50029859676187) (lf 7084369465202851627036) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356260897) (lf 119853479051322) (lf 35738356260897) (lf 35738356260897)) (node (lf 7181492323) (lf 137999715434528) (lf 7181492323) (lf 7181492323)) (node (lf 3342667) (lf 127553415413782) (lf 3342667) (lf 3342667))) (node (node (lf 12013838499) (lf 810742497637990444) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 1117004865827799116) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957436235982) (lf 855777395541000234) (lf 131957436235982) (lf 131957436235982)) (node (lf 3383707) (lf 8781505956480817807402) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035913685531148316) (lf 7969930293024530235454) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1035922479140782124) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104516) (lf 8855446081551400173658) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974965) (lf 1103496269726875696) (lf 974965) (lf 974965))) (node (node (lf 95118293082253) (lf 100062269456395) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 864790091615698996) (lf 4228259887) (lf 4228259887)) (node (lf 1745107) (lf 1130514566271811592) (lf 1745107) (lf 1745107)) (node (lf 7449862207) (lf 134705745477726) (lf 7449862207) (lf 7449862207))) (node (node (lf 46731190509573) (lf 119856096428122) (lf 46731190509573) (lf 46731190509573)) (node (lf 8120705079) (lf 8265096208204882935862) (lf 8120705079) (lf 8120705079)) (node (lf 9224371956382669815962) (lf 1130534358286712852) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195179) (lf 6051207673089068548108) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 7822284264148849655836) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 918839883811356736) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 1103473179177041956) (lf 131407277777063) (lf 131407277777063)) (node (lf 3408225) (lf 891797393312579610) (lf 3408225) (lf 3408225)))) (node (node (node (lf 7158066364012550996100) (lf 94567328940076) (lf 1044949476047454278) (lf 7158066364012550996100)) (node (lf 15637733513) (lf 954857685714108460) (lf 15637733513) (lf 15637733513)) (node (lf 8707800064226900869260) (lf 1080987063388291168) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023635) (lf 1103500668712976446) (lf 2023635) (lf 2023635))) (node (node (lf 647199) (lf 119855827861562) (lf 647199) (lf 647199)) (node (lf 11879686289) (lf 8855392017465150701620) (lf 11879686289) (lf 11879686289)) (node (lf 12544308436063486509076) (lf 1130488178260787212) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3449251) (lf 1044919785072312328) (lf 3449251) (lf 3449251))) (node (node (lf 117110136348821) (lf 136347495776267) (lf 117110136348821) (lf 117110136348821)) (node (lf 11584825526706189451290) (lf 100062672486454) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6376087631) (lf 1130512368188047382) (lf 6376087631) (lf 6376087631)) (node (lf 3473717) (lf 882782497342226444) (lf 3473717) (lf 3473717))) (node (node (lf 4228128799) (lf 8855392004271011168284) (lf 4228128799) (lf 4228128799)) (node (lf 112163408068740) (lf 8855419045659984740416) (lf 112163408068740) (lf 112163408068740)) (node (lf 61030076801099) (lf 1103500666968145956) (lf 61030076801099) (lf 61030076801099)) (node (lf 3441003) (lf 936856480001851424) (lf 3441003) (lf 3441003)))) (node (node (node (lf 11074183301) (lf 918833285130780683) (lf 11074183301) (lf 11074183301)) (node (lf 58827831861283) (lf 1116987273641754668) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027448519) (lf 16845283360) (lf 14027448519) (lf 14027448519)) (node (lf 2007221) (lf 1130534361507938372) (lf 2007221) (lf 2007221))) (node (node (lf 3288473613) (lf 954868683447631936) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 9150620987438333214772) (lf 12148170915) (lf 12148170915)) (node (lf 1108007568621060246) (lf 1130512367516958732) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3260687) (lf 8781505937789120135176) (lf 3260687) (lf 3260687))) (node (node (lf 12282224791) (lf 810733698726395932) (lf 12282224791) (lf 12282224791)) (node (lf 35738356211759) (lf 1080969471201902650) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457250336) (lf 855768599447978010) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211591) (lf 7010456383720266088468) (lf 3211591) (lf 3211591))) (node (node (lf 10625612834976808796176) (lf 1035913683316555804) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5973270537) (lf 8265096220299510841420) (lf 5973270537) (lf 5973270537)) (node (lf 7584211023) (lf 1130514568285077542) (lf 7584211023) (lf 7584211023)) (node (lf 3473785) (lf 7674737338654227218470) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1138699) (lf 1116991671687872523) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 9150404814656219037748) (lf 33538393350181) (lf 33538393350181)) (node (lf 7584096337) (lf 134699301470216) (lf 7584096337) (lf 7584096337)) (node (lf 1693419988264583256) (lf 1130522267282505802) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1543675923) (lf 1008918476045942860) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 8043645207327418089526) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 1130496974890811412) (lf 16711950553) (lf 16711950553)) (node (lf 3490077) (lf 5534689831825006821388) (lf 3490077) (lf 3490077))) (node (node (lf 50031738740763) (lf 8264961085922410414108) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362575921) (lf 1117012562409111610) (lf 4362575921) (lf 4362575921)) (node (lf 55531981545509) (lf 138000520839200) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178833) (lf 7453250300183650320406) (lf 3178833) (lf 3178833))) (node (node (lf 15235080355) (lf 819749694074175532) (lf 15235080355) (lf 15235080355)) (node (lf 99740291179273090748661770) (lf 9150566961834990714964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 202317723713616) (lf 1130512369530224682) (lf 202317723713616) (lf 202317723713616)) (node (lf 3506559) (lf 1044957170749915178) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 90117) (lf 85771235573788) (lf 7305793463174249873470) (lf 90117)) (node (lf 55528894341157) (lf 8264961094718503436332) (lf 55528894341157) (lf 55528894341157)) (node (lf 120410282221763) (lf 9150593983432754987092) (lf 120410282221763) (lf 120410282221763)) (node (lf 132507192107185) (lf 1130525563669954602) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1155211) (lf 864791193073483830) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 98962757861428) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353741) (lf 1130494775062216712) (lf 132506252353741) (lf 132506252353741)) (node (lf 2056411) (lf 1103500669920936016) (lf 2056411) (lf 2056411))) (node (node (lf 5570256915) (lf 116557561495636) (lf 5570256915) (lf 5570256915)) (node (lf 34638307680295) (lf 8855301946572114755638) (lf 34638307680295) (lf 34638307680295)) (node (lf 50033349713947) (lf 1103489670777962516) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277089) (lf 6272559594774731063308) (lf 3277089) (lf 3277089))) (node (node (lf 85232590957989897410068490) (lf 9150404801462079504412) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1581246) (lf 131948912345146) (lf 1581246) (lf 1581246)) (node (lf 1603345245796859940) (lf 134703462531104) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3473749) (lf 8781505945485701529622) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597573) (lf 1116978478555529244) (lf 7674737355146901635140) (lf 1597573)) (node (lf 10847144912193109417990) (lf 7822284272944942678060) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 114912724082829) (lf 1035947768177016922) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 1130525564072607792) (lf 811091) (lf 811091))) (node (node (lf 112711552966797) (lf 1080963975187660854) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228243495) (lf 8265060178308352278580) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 1103503963624030216) (lf 1728707) (lf 1728707)) (node (lf 3187075) (lf 138004683096174) (lf 3187075) (lf 3187075))) (node (node (lf 12147925139) (lf 1080987064931844192) (lf 12147925139) (lf 12147925139)) (node (lf 171531867521076) (lf 9150539923744552026166) (lf 171531867521076) (lf 171531867521076)) (node (lf 15101305045) (lf 1130493676490096662) (lf 15101305045) (lf 15101305045)) (node (lf 3457325) (lf 693631310576697356) (lf 3457325) (lf 3457325))) (node (node (lf 10478020867438799962124) (lf 864776897476165660) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15235375299) (lf 8043735284817523802176) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 1130500274499485732) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391845) (lf 1044928582373425178) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630585349) (lf 1116987274648551468) (lf 8191327260602071187536) (lf 4630585349)) (node (lf 96768164659336) (lf 8265123224305089069100) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465227) (lf 1117019159478976612) (lf 5436465227) (lf 5436465227)) (node (lf 1859795) (lf 1130534361105285182) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 126453166161978) (lf 1302673) (lf 1302673)) (node (lf 12953460881) (lf 9150566944242804670516) (lf 12953460881) (lf 12953460881)) (node (lf 9003002017000365523092) (lf 1103473177566429196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 7010510420318724866056) (lf 3227913) (lf 3227913))) (node (node (lf 1252017190627065862) (lf 774704901707366428) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 4362575925) (lf 9150620988537844842550) (lf 4362575925) (lf 4362575925)) (node (lf 15101321375) (lf 1103500666028621846) (lf 15101321375) (lf 15101321375)) (node (lf 3309881) (lf 1044925282898968588) (lf 3309881) (lf 3309881))) (node (node (lf 4228112407) (lf 981870487788011548) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106338197510) (lf 9150593972437638709312) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1630361895557480490) (lf 1103512761596231716) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441009) (lf 7969759141945038684196) (lf 3441009) (lf 3441009)))) (node (node (node (lf 188423) (lf 1008905281637974068) (lf 188423) (lf 188423)) (node (lf 94569476931722) (lf 9150666019036560490540) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714443) (lf 138001997799494) (lf 16040714443) (lf 16040714443)) (node (lf 974951) (lf 1103500669249847366) (lf 974951) (lf 974951))) (node (node (lf 3288604689) (lf 105562176782400) (lf 3288604689) (lf 3288604689)) (node (lf 3557187621) (lf 918834384642457654) (lf 3557187621) (lf 3557187621)) (node (lf 6510288981) (lf 1103503963892465676) (lf 6510288981) (lf 6510288981)) (node (lf 3162391) (lf 1044942874816839688) (lf 3162391) (lf 3162391))) (node (node (lf 10067542152) (lf 8264952078723155656732) (lf 10067542152) (lf 10067542152)) (node (lf 105565935550622) (lf 112157300195386) (lf 105565935550622) (lf 105565935550622)) (node (lf 123709958095064) (lf 1130514567479771162) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408201) (lf 738671705165398036) (lf 3408201) (lf 3408201))) (node (node (lf 2617548835) (lf 6715425585324827770924) (lf 2617548835) (lf 2617548835)) (node (lf 1477229061658427460) (lf 1008918473428697164) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 7449960495) (lf 1130525563401519142) (lf 7449960495) (lf 7449960495)) (node (lf 3391869) (lf 7969786166841337839658) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548871) (lf 918820090991050763) (lf 1044942878440718398) (lf 548871)) (node (lf 12148056227) (lf 9150404810258172526636) (lf 12148056227) (lf 12148056227)) (node (lf 981897982156300426) (lf 1035944469642133588) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132507057856721) (lf 1103486374122078256) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1155085) (lf 954863182198259719) (lf 1155085) (lf 1155085)) (node (lf 792728653582860428) (lf 1116991671687921716) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080987069898670284) (lf 1130500272620437512) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 2007277) (lf 138004280246352) (lf 2007277) (lf 2007277))) (node (node (lf 10403111059) (lf 1117009264881107028) (lf 10403111059) (lf 10403111059)) (node (lf 1107989974220161190) (lf 8265060179407863906358) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610379350219) (lf 1103496267847827476) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162407) (lf 7305577262904345001996) (lf 3162407) (lf 3162407))) (node (node (lf 8043492070650799079562) (lf 981870486714007580) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033730115) (lf 1117019159478976570) (lf 5033730115) (lf 5033730115)) (node (lf 65428391780391) (lf 138002668584992) (lf 65428391780391) (lf 65428391780391)) (node (lf 3440987) (lf 1044949472826228758) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1597575) (lf 864785690750451719) (lf 7969930296323065118788) (lf 1597575)) (node (lf 127005875298467) (lf 8486367059599694495788) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 1117012562409242714) (lf 130306155323589) (lf 130306155323589)) (node (lf 2023669) (lf 1130534360165761072) (lf 2023669) (lf 2023669))) (node (node (lf 7527046286980976582794) (lf 105557411708935) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62125695688749) (lf 8855355988668131672116) (lf 62125695688749) (lf 62125695688749)) (node (lf 1744981) (lf 1103512759717183496) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 1044912088490803208) (lf 3252619) (lf 3252619))) (node (node (lf 10537312389) (lf 131948912345095) (lf 10537312389) (lf 10537312389)) (node (lf 34638576115755) (lf 8855419040162426601526) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832803997) (lf 1103478675795738646) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 7231817308207136849932) (lf 3244337) (lf 3244337))) (node (node (lf 120956816408724) (lf 918820092602056732) (lf 120956816408724) (lf 120956816408724)) (node (lf 6778626117) (lf 954868681233039424) (lf 6778626117) (lf 6778626117)) (node (lf 9076870068535266164902) (lf 1130511269615927332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539301) (lf 1044949473094664218) (lf 3539301) (lf 3539301)))) (node (node (node (lf 4630814725) (lf 819754091852234763) (lf 1071984269159415896) (lf 4630814725)) (node (lf 127555161325704) (lf 1008900881242652716) (lf 127555161325704) (lf 127555161325704)) (node (lf 5302214727) (lf 1117019159479009382) (lf 5302214727) (lf 5302214727)) (node (lf 2007157) (lf 1130517868833275972) (lf 2007157) (lf 2007157))) (node (node (lf 1302663) (lf 9329000506) (lf 1302663) (lf 1302663)) (node (lf 1080969475564863632) (lf 8855446060660679245876) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16577716441) (lf 1103478675124649996) (lf 16577716441) (lf 16577716441)) (node (lf 3195149) (lf 1044926382142177288) (lf 3195149) (lf 3195149))) (node (node (lf 10256632915856606773254) (lf 8043555121041219354652) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4094074909) (lf 918839882200645690) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1130534358420930582) (lf 1843297) (lf 1843297)) (node (lf 3473723) (lf 7969786150348663422988) (lf 3473723) (lf 3473723))) (node (node (lf 12819095707) (lf 8486511165991677591580) (lf 12819095707) (lf 12819095707)) (node (lf 15503843527) (lf 1116998268758032448) (lf 15503843527) (lf 15503843527)) (node (lf 131957301805228) (lf 1130500274633703462) (lf 131957301805228) (lf 131957301805228)) (node (lf 3391859) (lf 7231979450987862016036) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1237127) (lf 98965375451188) (lf 1237127) (lf 1237127)) (node (lf 11476942986) (lf 7822239241346715402292) (lf 11476942986) (lf 11476942986)) (node (lf 8781650092566125297862) (lf 1103458883646619656) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2040055) (lf 134705745281094) (lf 2040055) (lf 2040055))) (node (node (lf 11879456909) (lf 105562176831552) (lf 11879456909) (lf 11879456909)) (node (lf 33538661720085) (lf 100062269489206) (lf 33538661720085) (lf 33538661720085)) (node (lf 15101272277) (lf 1130534357749841932) (lf 15101272277) (lf 15101272277)) (node (lf 3293463) (lf 7969930263337716285448) (lf 3293463) (lf 3293463))) (node (node (lf 14496743560) (lf 8855247889082935050268) (lf 14496743560) (lf 14496743560)) (node (lf 12819284126) (lf 1080980466318344250) (lf 12819284126) (lf 12819284126)) (node (lf 1859683) (lf 138004279803930) (lf 1859683) (lf 1859683)) (node (lf 3195211) (lf 891794094777696276) (lf 3195211) (lf 3195211))) (node (node (lf 6644129827) (lf 7822230229749414133804) (lf 6644129827) (lf 6644129827)) (node (lf 50033081294923) (lf 1035940071327170636) (lf 50033081294923) (lf 50033081294923)) (node (lf 16108085478) (lf 1130534359494672422) (lf 16108085478) (lf 16108085478)) (node (lf 3506557) (lf 7674701312056231444522) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 286739) (lf 981870490002604060) (lf 1044943977952362558) (lf 286739)) (node (lf 12148056197) (lf 981879282807029804) (lf 12148056197) (lf 12148056197)) (node (lf 44535388921925) (lf 1117009263874359380) (lf 44535388921925) (lf 44535388921925)) (node (lf 1085498367919587504) (lf 1103490772168654896) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 81000833945388945089052676) (lf 1008906381149601846) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1062946280693858444) (lf 8265006135112823734324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1080987069898653840) (lf 1103490769484300296) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7986864223) (lf 134705745428568) (lf 7986864223) (lf 7986864223))) (node (node (lf 14161240211) (lf 1035947770123173978) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 8855355989767643299894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 134705744871444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309863) (lf 8191020978444014092300) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 1080949679992553500) (lf 1286173) (lf 1286173)) (node (lf 13356277955) (lf 7822338327135587500096) (lf 13356277955) (lf 13356277955)) (node (lf 13208400238163494748198) (lf 16443572256) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3277151) (lf 765696601867157530) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1335443) (lf 981879285827190828) (lf 1071984267817238596) (lf 1335443)) (node (lf 15637733541) (lf 918828889097732140) (lf 15637733541) (lf 15637733541)) (node (lf 130305886822541) (lf 1080987063388242016) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007219) (lf 1130514569895690302) (lf 2007219) (lf 2007219))) (node (node (lf 385041) (lf 112155286781959) (lf 385041) (lf 385041)) (node (lf 91882494649641645491191824) (lf 954862083760619572) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544308436063486623812) (lf 1130484879725854732) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3318163) (lf 7231799291609604079624) (lf 3318163) (lf 3318163))) (node (node (lf 14295408773) (lf 136348770959460) (lf 14295408773) (lf 14295408773)) (node (lf 11584834534455804051498) (lf 8855446061760190873654) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 6510338139) (lf 1103489670912180246) (lf 6510338139) (lf 6510338139)) (node (lf 3375413) (lf 738667307118886924) (lf 3375413) (lf 3375413))) (node (node (lf 1302559) (lf 9150503880653881835548) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 981890278594658368) (lf 117111747289221) (lf 117111747289221)) (node (lf 16712016103) (lf 1130514568150859812) (lf 16712016103) (lf 16712016103)) (node (lf 3457383) (lf 891817184522125344) (lf 3457383) (lf 3457383)))) (node (node (node (lf 10000375941) (lf 864790088797028363) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 9150593961442522431532) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 137998105485324) (lf 7449731143) (lf 7449731143)) (node (lf 958517) (lf 1130525565414785092) (lf 958517) (lf 958517))) (node (node (lf 1187857) (lf 136348770959418) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 1080962874132430900) (lf 3959873587) (lf 3959873587)) (node (lf 14966907031) (lf 1130507969470382092) (lf 14966907031) (lf 14966907031)) (node (lf 3162383) (lf 7674701293364533772296) (lf 3162383) (lf 3162383))) (node (node (lf 1302679) (lf 8855211860285916020764) (lf 1302679) (lf 1302679)) (node (lf 35738356244527) (lf 105559827677242) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332287299617) (lf 1130494776270176282) (lf 53332287299617) (lf 53332287299617)) (node (lf 3350935) (lf 693635708623208468) (lf 3350935) (lf 3350935))) (node (node (lf 14966841503) (lf 85769021325340) (lf 14966841503) (lf 14966841503)) (node (lf 4765294601) (lf 1080969471202246720) (lf 4765294601) (lf 4765294601)) (node (lf 62129856929871) (lf 1130511269750145062) (lf 62129856929871) (lf 62129856929871)) (node (lf 3408249) (lf 7969849215037097885734) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1188959098322862084) (lf 1080962875676033076) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26941055131661) (lf 8486322028001467220020) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223437) (lf 1103464381204840456) (lf 6510223437) (lf 6510223437)) (node (lf 2023607) (lf 1103496271471706186) (lf 2023607) (lf 2023607))) (node (node (lf 14027202705) (lf 1116998268757737483) (lf 14027202705) (lf 14027202705)) (node (lf 134152566751380) (lf 1116992771199549494) (lf 134152566751380) (lf 134152566751380)) (node (lf 2040025) (lf 1103472078591655956) (lf 2040025) (lf 2040025)) (node (lf 3244315) (lf 1044953869933281288) (lf 3244315) (lf 3244315))) (node (node (lf 32437539397651) (lf 7527091322972686172188) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362592305) (lf 1035947767908483130) (lf 4362592305) (lf 4362592305)) (node (lf 15504007363) (lf 137999849668640) (lf 15504007363) (lf 15504007363)) (node (lf 3391821) (lf 1071939182068498454) (lf 3391821) (lf 3391821))) (node (node (lf 15235063971) (lf 810742498040643628) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 9150621000632472748108) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040902862) (lf 1130507971483648042) (lf 16040902862) (lf 16040902862)) (node (lf 3408255) (lf 1044942877098541098) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1106053) (lf 85769020735495) (lf 1044949475510583358) (lf 1106053)) (node (lf 56628540203047) (lf 94565114003500) (lf 56628540203047) (lf 56628540203047)) (node (lf 1495239061920104460) (lf 1035947767908565082) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 958563) (lf 1130517867491098672) (lf 958563) (lf 958563))) (node (node (lf 112710479126669) (lf 100064887078966) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 8855301945472603127860) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 1103496267042521096) (lf 14698586323) (lf 14698586323)) (node (lf 210014640652382) (lf 138004280361054) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 46732801187861) (lf 1117012563684425818) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120705077) (lf 954863183272247350) (lf 8120705077) (lf 8120705077)) (node (lf 15101305051) (lf 1130488178931875862) (lf 15101305051) (lf 15101305051)) (node (lf 3244331) (lf 6124994649384040972300) (lf 3244331) (lf 3244331))) (node (node (lf 33537051025429) (lf 8043645193033766928412) (lf 33537051025429) (lf 33537051025429)) (node (lf 13624729795) (lf 8486421113790339317824) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 1130494776941264932) (lf 128108608413863) (lf 128108608413863)) (node (lf 3440993) (lf 909811792090497050) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1089541) (lf 1035922481624170540) (lf 1044953874094030918) (lf 1089541)) (node (lf 11879620745) (lf 8486457131592242069548) (lf 11879620745) (lf 11879620745)) (node (lf 8707854109071898132620) (lf 1117015860944126048) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2023603) (lf 1130522266477199422) (lf 2023603) (lf 2023603))) (node (node (lf 647215) (lf 119856096297018) (lf 647215) (lf 647215)) (node (lf 16174686381) (lf 9150539922645040398388) (lf 16174686381) (lf 16174686381)) (node (lf 119311307415701) (lf 134699569905676) (lf 119311307415701) (lf 119311307415701)) (node (lf 3482023) (lf 891787497707929608) (lf 3482023) (lf 3482023))) (node (node (lf 117110136283269) (lf 136348770959466) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362575931) (lf 1080963973644058678) (lf 4362575931) (lf 4362575931)) (node (lf 12913153249393756454942) (lf 1103492969447112726) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522869) (lf 891789696731185164) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 9150539909450900865052) (lf 6375612447) (lf 6375612447)) (node (lf 116561454579844) (lf 9150566950839874437184) (lf 116561454579844) (lf 116561454579844)) (node (lf 61030076604459) (lf 1103503965503078436) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 936857579513495584) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13221666949) (lf 918833289358835764) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 1035922479409578028) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966989007) (lf 137999716098084) (lf 14966989007) (lf 14966989007)) (node (lf 2023543) (lf 1103492972668338246) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 981890281211904064) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 1080962874132480052) (lf 12148170899) (lf 12148170899)) (node (lf 1108004269683425430) (lf 1130514566540247052) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3293455) (lf 7305793433487435923464) (lf 3293455) (lf 3293455))) (node (node (lf 10134659209) (lf 7084360458003596869660) (lf 10134659209) (lf 10134659209)) (node (lf 4362592311) (lf 1116998268757737530) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401054597152) (lf 1130507970409906202) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227975) (lf 7231817312605183361044) (lf 3227975) (lf 3227975))) (node (node (lf 10625756950164884652048) (lf 8855473069064303984668) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5973352517) (lf 8486457149184428113996) (lf 5973352517) (lf 5973352517)) (node (lf 7584210991) (lf 1103496269055787046) (lf 7584210991) (lf 7584210991)) (node (lf 3506553) (lf 1044949473899970598) (lf 3506553) (lf 3506553)))) (node (node (node (lf 106507) (lf 1116991672963498036) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 864790088797077556) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553901350691461298487312) (lf 137997836353544) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905708437736) (lf 1130525565817438282) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1812111379) (lf 112156897542151) (lf 1812111379) (lf 1812111379)) (node (lf 4228309031) (lf 8265006136212335362102) (lf 4228309031) (lf 4228309031)) (node (lf 1794139) (lf 1103478675661520916) (lf 1794139) (lf 1794139)) (node (lf 3522845) (lf 5682263784414951669772) (lf 3522845) (lf 3522845))) (node (node (lf 50031738707987) (lf 819740900799725596) (lf 50031738707987) (lf 50031738707987)) (node (lf 4362575905) (lf 123152013983802) (lf 4362575905) (lf 4362575905)) (node (lf 1603345245797105732) (lf 134702925594656) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3342673) (lf 7231979443291280621590) (lf 3342673) (lf 3342673))) (node (node (lf 12013887651) (lf 7084369473998944649260) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385855918090) (lf 1008922871475208276) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 202317723713584) (lf 1130514568553513002) (lf 202317723713584) (lf 202317723713584)) (node (lf 100064886702087) (lf 1071984266072408106) (lf 100064886702087) (lf 100064886702087)))))) (node (node (node (node (node (lf 155653) (lf 864776899422322716) (lf 7453367415764194721854) (lf 155653)) (node (lf 55528894275589) (lf 819749696892747820) (lf 55528894275589) (lf 55528894275589)) (node (lf 120410416439491) (lf 116555346903124) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192074449) (lf 134705745051690) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269899) (lf 864791188308672523) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 1035926877187293236) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 1103475376321282056) (lf 123709085556881) (lf 123709085556881)) (node (lf 25502318652) (lf 1103503968455868496) (lf 25502318652) (lf 25502318652))) (node (node (lf 10134659219) (lf 116557561544788) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 9150449851752004452406) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275530) (lf 1103490770289606676) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293473) (lf 6493920523659648335884) (lf 3293473) (lf 3293473))) (node (node (lf 120407194837147) (lf 864776894657544220) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953567408) (lf 136347495727162) (lf 12953567408) (lf 12953567408)) (node (lf 1892455) (lf 138001997414432) (lf 1892455) (lf 1892455)) (node (lf 3490133) (lf 7305793441184017317910) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1138823) (lf 1116978478823964700) (lf 7969885260326791331908) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 8043645201829859950636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871749) (lf 8855473103149164445786) (lf 130305886871749) (lf 130305886871749)) (node (lf 811059) (lf 134705745100848) (lf 811059) (lf 811059))) (node (node (lf 6346382602072256233604) (lf 1116992772206690358) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 918833286741590068) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 1130525561388253192) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 5460866824533992112136) (lf 3195139) (lf 3195139))) (node (node (lf 14295408787) (lf 1117015861950873696) (lf 14295408787) (lf 14295408787)) (node (lf 34638710399019) (lf 981884781036519478) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101305037) (lf 1103473178237517846) (lf 15101305037) (lf 15101305037)) (node (lf 3522861) (lf 6051225687487578062860) (lf 3522861) (lf 3522861))) (node (node (lf 10478020865789331144716) (lf 8855301932278463594524) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8338874188302428700867) (lf 8265096213702441074752) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 1103486373316771876) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3424613) (lf 7453340374375221149722) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1409392645) (lf 1116987274916986924) (lf 1044953874765119568) (lf 1409392645)) (node (lf 127555161342116) (lf 981879283478380588) (lf 127555161342116) (lf 127555161342116)) (node (lf 5436465223) (lf 131948912394340) (lf 5436465223) (lf 5436465223)) (node (lf 1859763) (lf 1103490773510832196) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 7114014727) (lf 1695889) (lf 1695889)) (node (lf 16174817457) (lf 1008905279289163828) (lf 16174817457) (lf 16174817457)) (node (lf 9003002018649834291348) (lf 1130494775330652172) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260681) (lf 7231871349203642138632) (lf 3260681) (lf 3260681))) (node (node (lf 1252030385236402194) (lf 7084324429206577840156) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 4362575917) (lf 1080963973644107830) (lf 4362575917) (lf 4362575917)) (node (lf 14967070927) (lf 1130525562327777302) (lf 14967070927) (lf 14967070927)) (node (lf 3359035) (lf 7453250294686092181516) (lf 3359035) (lf 3359035))) (node (node (lf 6375596055) (lf 8855419025868775440412) (lf 6375596055) (lf 6375596055)) (node (lf 13893165251) (lf 1035933474257403968) (lf 13893165251) (lf 13893165251)) (node (lf 16175177933) (lf 1130534359360454692) (lf 16175177933) (lf 16175177933)) (node (lf 3457393) (lf 1044928583044513828) (lf 3457393) (lf 3457393)))) (node (node (node (lf 319495) (lf 1008905281906409524) (lf 319495) (lf 319495)) (node (lf 11544125602) (lf 819754092120686644) (lf 11544125602) (lf 11544125602)) (node (lf 14966972615) (lf 138002668888144) (lf 14966972615) (lf 14966972615)) (node (lf 974903) (lf 1130522267014070342) (lf 974903) (lf 974903))) (node (node (lf 5436088337) (lf 105562445217856) (lf 5436088337) (lf 5436088337)) (node (lf 4094074917) (lf 954863182198292534) (lf 4094074917) (lf 4094074917)) (node (lf 66526963769429) (lf 1130525561656688652) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211543) (lf 7674737322161552801800) (lf 3211543) (lf 3211543))) (node (node (lf 118757323341960) (lf 810733701544968220) (lf 118757323341960) (lf 118757323341960)) (node (lf 12886466742) (lf 1008922871206674490) (lf 12886466742) (lf 12886466742)) (node (lf 123709958095056) (lf 1130517866014703642) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457353) (lf 765693303332274196) (lf 3457353) (lf 3457353))) (node (node (lf 2885984291) (lf 810742494819418156) (lf 2885984291) (lf 2885984291)) (node (lf 1477229061658427400) (lf 8486511192379956658252) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 7449927759) (lf 134705745018918) (lf 7449927759) (lf 7449927759)) (node (lf 3416479) (lf 1044931881982099498) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 155659) (lf 954848888546885639) (lf 8781532989073698357310) (lf 155659)) (node (lf 99517413499043) (lf 864785690750566444) (lf 99517413499043) (lf 99517413499043)) (node (lf 981896882577490058) (lf 8855473099850629562452) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507057660081) (lf 1130507971886301232) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 24740152582149) (lf 954863185621057590) (lf 24740152582149) (lf 24740152582149)) (node (lf 1062946280693907620) (lf 7527136372163099492404) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1008921229322190992) (lf 1103486371437723656) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2007261) (lf 1103512764549021776) (lf 2007261) (lf 2007261))) (node (node (lf 12013723795) (lf 1117009263874179083) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 918834386253217846) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 122610245066907) (lf 1130517865612050452) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211559) (lf 7453151215494289850380) (lf 3211559) (lf 3211559))) (node (node (lf 981871590655615114) (lf 1008892084880883740) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 5033746499) (lf 131948912394298) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 134704670638112) (lf 61029808136231) (lf 61029808136231)) (node (lf 3473755) (lf 8781587010278994346006) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204363) (lf 864785695783780396) (lf 8191291225207982391364) (lf 1204363)) (node (lf 1035927981061849222) (lf 864785693569187884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912724033677) (lf 9150666044325327929434) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056437) (lf 1103489673596534846) (lf 2056437) (lf 2056437))) (node (node (lf 7527046286980775231620) (lf 105562176487482) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446957) (lf 9150503893848021368884) (lf 62126769446957) (lf 62126769446957)) (node (lf 48933972369477) (lf 1130534357481406472) (lf 48933972369477) (lf 48933972369477)) (node (lf 3260675) (lf 5682263782215928414216) (lf 3260675) (lf 3260675))) (node (node (lf 12147990677) (lf 131950455947364) (lf 12147990677) (lf 12147990677)) (node (lf 34638576115739) (lf 9150566945342316298294) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832738461) (lf 1130500273559961622) (lf 14832738461) (lf 14832738461)) (node (lf 3260721) (lf 7305604284502109274124) (lf 3260721) (lf 3260721))) (node (node (lf 120956816408716) (lf 8486421093999130017820) (lf 120956816408716) (lf 120956816408716)) (node (lf 6778691653) (lf 8855392024062220468288) (lf 6778691653) (lf 6778691653)) (node (lf 9076870067985174806694) (lf 1103490771363348516) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359079) (lf 1071984264998666266) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9463472261) (lf 819754097556504628) (lf 1071984269562069086) (lf 9463472261)) (node (lf 1400875) (lf 8486511174787770613804) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 9150666050922397696102) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 1103500669115629636) (lf 991349) (lf 991349))) (node (node (lf 1695879) (lf 131950724382778) (lf 1695879) (lf 1695879)) (node (lf 1466419) (lf 9150593965840568942644) (lf 1466419) (lf 1466419)) (node (lf 14967054487) (lf 1130500272888872972) (lf 14967054487) (lf 14967054487)) (node (lf 3244301) (lf 1044928581165465608) (lf 3244301) (lf 3244301))) (node (node (lf 12282159251) (lf 8264916049926136627228) (lf 12282159251) (lf 12282159251)) (node (lf 4094009373) (lf 954868679756480570) (lf 4094009373) (lf 4094009373)) (node (lf 53332690018385) (lf 134700509429786) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522875) (lf 1044931879968833548) (lf 3522875) (lf 3522875))) (node (node (lf 14966579355) (lf 1008892085552283676) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 1035933474525855808) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 1103486373450989606) (lf 1957999) (lf 1957999)) (node (lf 3424627) (lf 7453250308979743342630) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1368199) (lf 1035926879402246196) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 8043600170231632674868) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1130480481410842632) (lf 1712209) (lf 1712209)) (node (lf 16712130743) (lf 138004280164422) (lf 16712130743) (lf 16712130743))) (node (node (lf 14026940557) (lf 105562445267008) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025196665124454420) (lf 1035927976698921014) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1777877) (lf 1130485979774369812) (lf 1777877) (lf 1777877)) (node (lf 3326231) (lf 8191291192222633558024) (lf 3326231) (lf 3326231))) (node (node (lf 14496727176) (lf 9150395794262824747036) (lf 14496727176) (lf 14496727176)) (node (lf 1581121) (lf 1117009263874179130) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 1130534358689366042) (lf 6913040483) (lf 6913040483)) (node (lf 3244363) (lf 936830091722489876) (lf 3244363) (lf 3244363))) (node (node (lf 11208532131) (lf 8043591158634331406380) (lf 11208532131) (lf 11208532131)) (node (lf 58829174317131) (lf 112157300392012) (lf 58829174317131) (lf 58829174317131)) (node (lf 131957436235982) (lf 1103478677137915946) (lf 131957436235982) (lf 131957436235982)) (node (lf 3539325) (lf 7969849217236121141290) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548883) (lf 1008892087498440732) (lf 8781541996272953114686) (lf 548883)) (node (lf 99517413499013) (lf 1008900880973905964) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388921869) (lf 9150666041026793046100) (lf 44535388921869) (lf 44535388921869)) (node (lf 1085498367919390896) (lf 1130512369932877872) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 81000834017446539126980612) (lf 1008906381418037302) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 864790091213045812) (lf 3288719403) (lf 3288719403)) (node (lf 1728595) (lf 1130512367248523272) (lf 1728595) (lf 1728595)) (node (lf 7986864191) (lf 1103512765085892696) (lf 7986864191) (lf 7986864191))) (node (node (lf 7748434236364146507923) (lf 1035947770391609434) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362526773) (lf 9150503894947532996662) (lf 4362526773) (lf 4362526773)) (node (lf 9224371956933029609626) (lf 138004279754772) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326247) (lf 1044916486805815308) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236565) (lf 1116978477548388380) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624713411) (lf 8043699256020504772672) (lf 13624713411) (lf 13624713411)) (node (lf 13208400242012120989734) (lf 16846225440) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3318163) (lf 855768595756744730) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597587) (lf 981879286095626284) (lf 8781560015069509140550) (lf 1597587)) (node (lf 11879637129) (lf 9150503889449974857772) (lf 11879637129) (lf 11879637129)) (node (lf 8707854109071898132676) (lf 1117015860944076896) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056439) (lf 1103496270666399806) (lf 2056439) (lf 2056439))) (node (node (lf 647185) (lf 112159514787898) (lf 647185) (lf 647185)) (node (lf 11216124835161333678096) (lf 8486457135990288580660) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12544308436063486623764) (lf 1130485979237498892) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3350935) (lf 1044917586049024008) (lf 3350935) (lf 3350935))) (node (node (lf 14295670933) (lf 1117019160485757030) (lf 14295670933) (lf 14295670933)) (node (lf 11584834534455804051482) (lf 9150593966940080570422) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510338127) (lf 1130511268676403222) (lf 6510338127) (lf 6510338127)) (node (lf 3391797) (lf 765688905285763084) (lf 3391797) (lf 3391797))) (node (node (lf 2214846491) (lf 8265096193911231774748) (lf 2214846491) (lf 2214846491)) (node (lf 116561924366530) (lf 8486484164185122619456) (lf 116561924366530) (lf 116561924366530)) (node (lf 16712081641) (lf 1103496268921569316) (lf 16712081641) (lf 16712081641)) (node (lf 3359083) (lf 972881979022753824) (lf 3359083) (lf 3359083)))) (node (node (node (lf 11074117765) (lf 864790093830291508) (lf 11074117765) (lf 11074117765)) (node (lf 32438747488291) (lf 1035922479141126188) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449862223) (lf 137998776573974) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 134705745264708) (lf 2040053) (lf 2040053))) (node (node (lf 1140957193) (lf 918839886428602432) (lf 1140957193) (lf 1140957193)) (node (lf 3959840787) (lf 1116991671688265780) (lf 3959840787) (lf 3959840787)) (node (lf 1108007568621060294) (lf 1103489670241091596) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3211535) (lf 7969849198544423469064) (lf 3211535) (lf 3211535))) (node (node (lf 1499287) (lf 9150359765465805717532) (lf 1499287) (lf 1499287)) (node (lf 35738356244511) (lf 1035933474257109050) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457315920) (lf 1130496975293464602) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3547567) (lf 6051225691885624573972) (lf 3547567) (lf 3547567))) (node (node (lf 999903581552459926) (lf 1080949679992897564) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5973352519) (lf 1116998268758081600) (lf 5973352519) (lf 5973352519)) (node (lf 62129856929839) (lf 1103490771497566246) (lf 62129856929839) (lf 62129856929839)) (node (lf 3424633) (lf 7305793449980110340134) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122437) (lf 1080962875944468532) (lf 1122437) (lf 1122437)) (node (lf 33538124898341) (lf 819754095341912116) (lf 33538124898341) (lf 33538124898341)) (node (lf 7583965261) (lf 1130485978969063432) (lf 7583965261) (lf 7583965261)) (node (lf 2039929) (lf 1130517869235929162) (lf 2039929) (lf 2039929))) (node (node (lf 936845489248239752) (lf 1116998270033264704) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1098977826827436180) (lf 7527136373262611120182) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101272277) (lf 1130493676355878932) (lf 15101272277) (lf 15101272277)) (node (lf 3277083) (lf 1044957168468213768) (lf 3277083) (lf 3277083))) (node (node (lf 50029725442067) (lf 7822239228152575868956) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362592289) (lf 119853881704506) (lf 4362592289) (lf 4362592289)) (node (lf 15504007331) (lf 138000118136864) (lf 15504007331) (lf 15504007331)) (node (lf 3457357) (lf 7453223278585886048278) (lf 3457357) (lf 3457357))) (node (node (lf 11476983971) (lf 8855247897879028072492) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 1117004865827848268) (lf 58829979607107) (lf 58829979607107)) (node (lf 1974385) (lf 1130511270018580522) (lf 1974385) (lf 1974385)) (node (lf 3441023) (lf 7969903260431649685546) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1138821) (lf 85771235967004) (lf 8781587032269226901566) (lf 1138821)) (node (lf 10846928735012479320070) (lf 1080958476085575724) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1495237412451287052) (lf 119853881786458) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974947) (lf 1103500667773452336) (lf 974947) (lf 974947))) (node (node (lf 112711552868493) (lf 1035927978913873974) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 9150449850652492824628) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 1130517864806744072) (lf 14295916739) (lf 14295916739)) (node (lf 210014640652350) (lf 1103512765488545886) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 46732801122309) (lf 123154362826848) (lf 46732801122309) (lf 46732801122309)) (node (lf 171528109342772) (lf 8486457137089800208438) (lf 171528109342772) (lf 171528109342772)) (node (lf 14832853205) (lf 134700240994326) (lf 14832853205) (lf 14832853205)) (node (lf 3260715) (lf 6272568601973985820684) (lf 3260715) (lf 3260715))) (node (node (lf 18143888187405) (lf 8265006121918684200988) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 918839884214009920) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 1103475378200330276) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490145) (lf 936833390257373210) (lf 3490145) (lf 3490145)))) (node (node (node (lf 872488965) (lf 94567328989228) (lf 1044957172628963398) (lf 872488965)) (node (lf 15637815461) (lf 954857686116761644) (lf 15637815461) (lf 15637815461)) (node (lf 8707854107422429315212) (lf 9150666047623862812768) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056419) (lf 1130525565012131902) (lf 2056419) (lf 2056419))) (node (node (lf 81605370723245044590002182) (lf 123151745236999) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106114751766673) (lf 8265123228703135580212) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002018649834406084) (lf 137998104789004) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3383707) (lf 936823494652723208) (lf 3383707) (lf 3383707))) (node (node (lf 7822230220957683957892) (lf 1117024658043895920) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094124085) (lf 1116992771199893558) (lf 4094124085) (lf 4094124085)) (node (lf 15101321435) (lf 1130514567211335702) (lf 15101321435) (lf 15101321435)) (node (lf 3178809) (lf 936825693675978764) (lf 3178809) (lf 3178809))) (node (node (lf 2080595991) (lf 8265123215508996046876) (lf 2080595991) (lf 2080595991)) (node (lf 954875284410613892) (lf 1008911876358930496) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 58830516477995) (lf 1130525563267301412) (lf 58830516477995) (lf 58830516477995)) (node (lf 3285391) (lf 972886377069330464) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221798021) (lf 954862086109429812) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 9150620983040286703660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040730831) (lf 138000118751274) (lf 16040730831) (lf 16040730831)) (node (lf 991351) (lf 1130514570432561222) (lf 991351) (lf 991351))) (node (node (lf 2214731785) (lf 1008911878707740736) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 1116991671688314932) (lf 12282388643) (lf 12282388643)) (node (lf 1108007568620961942) (lf 1103496267310956556) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3326223) (lf 7674728314962298044424) (lf 3326223) (lf 3326223))) (node (node (lf 14563860629) (lf 7527082315773431414812) (lf 14563860629) (lf 14563860629)) (node (lf 4228341815) (lf 954875276826345530) (lf 4228341815) (lf 4228341815)) (node (lf 123710025212113) (lf 1103489671180615706) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260743) (lf 7305604288900155785236) (lf 3260743) (lf 3260743))) (node (node (lf 87046201075363972919820304) (lf 9150620974244193681436) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436383241) (lf 954875278302806092) (lf 5436383241) (lf 5436383241)) (node (lf 7449960551) (lf 1130517866820010022) (lf 7449960551) (lf 7449960551)) (node (lf 3187075) (lf 8781587019075087368230) (lf 3187075) (lf 3187075)))) (node (node (node (lf 221195) (lf 100059450884103) (lf 221195) (lf 221195)) (node (lf 90671650296583557193433100) (lf 918833285130829876) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 123709085573325) (lf 1103472077786349576) (lf 123709085573325) (lf 123709085573325)) (node (lf 136905708437720) (lf 134705745313866) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1812127763) (lf 112156897542155) (lf 1812127763) (lf 1812127763)) (node (lf 4228309015) (lf 864791190724673590) (lf 4228309015) (lf 4228309015)) (node (lf 52232909905995) (lf 1130500273425743892) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178785) (lf 666609712812425228) (lf 3178785) (lf 3178785))) (node (node (lf 85231410240267290920763402) (lf 8486322014807327686684) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362477601) (lf 1080987063388209210) (lf 4362477601) (lf 4362477601)) (node (lf 1603345245797105700) (lf 138001460477984) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3375445) (lf 7305766419586253045782) (lf 3375445) (lf 3375445))) (node (node (lf 15235113123) (lf 7527091331768779194412) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385788735498) (lf 8486511196778003169364) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657386792661942320) (lf 1103496269324222506) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 774704907143184412) (lf 7231979457584931782704) (lf 774704907143184412) (lf 774704907143184412)))))) (node (node (node (node (node (lf 286725) (lf 864776899690758172) (lf 7674728344649111994430) (lf 286725)) (node (lf 10773132750418740527108) (lf 819749697295401004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8043708269824413548682) (lf 1080980466318475348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507192074417) (lf 138004279935018) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1400971) (lf 864791193341919286) (lf 1400971) (lf 1400971)) (node (lf 95119232770189) (lf 98963160514612) (lf 95119232770189) (lf 95119232770189)) (node (lf 132505178579089) (lf 1130496974085505032) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056429) (lf 1130525566220091472) (lf 2056429) (lf 2056429))) (node (node (lf 10403094675) (lf 1080980468130512980) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 7822338321638029361206) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224275482) (lf 1130512368053829652) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178789) (lf 7010429357724455305228) (lf 3178789) (lf 3178789))) (node (node (lf 120407060603027) (lf 918820090991296540) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581232) (lf 126450951569466) (lf 1581232) (lf 1581232)) (node (lf 61029808365607) (lf 138002265882656) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359067) (lf 7674728322658879438870) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1204359) (lf 810742500255236140) (lf 1044943978355015748) (lf 1204359)) (node (lf 12282290339) (lf 8265006130714777223212) (lf 12282290339) (lf 12282290339)) (node (lf 112713566560397) (lf 9150621008329054142554) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 138004279984176) (lf 679987) (lf 679987))) (node (node (lf 7526974222789667537028) (lf 1116992771199516683) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 7449600047) (lf 8486421107193269551156) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 134705744773128) (lf 14698569923) (lf 14698569923)) (node (lf 3219847) (lf 5682227753418909384712) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626131) (lf 1117015862219309152) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638710399003) (lf 8486484158687564480566) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101304989) (lf 1130494776001740822) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 6272586616372495335436) (lf 3178801) (lf 3178801))) (node (node (lf 86322065875085) (lf 9150449837458353291292) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 954868680830386240) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 1130507971080994852) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3457381) (lf 7969849208440028119066) (lf 3457381) (lf 3457381)))) (node (node (node (lf 2483134469) (lf 819754091852234759) (lf 1044957173300052048) (lf 2483134469)) (node (lf 127554490237064) (lf 981879283881033772) (lf 127554490237064) (lf 127554490237064)) (node (lf 6376005711) (lf 136347495776356) (lf 6376005711) (lf 6376005711)) (node (lf 1728691) (lf 1130512371275055172) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 9060565050) (lf 1302667) (lf 1302667)) (node (lf 16174686353) (lf 8486511179185817124916) (lf 16174686353) (lf 16174686353)) (node (lf 14564352199) (lf 1103475376589717516) (lf 14564352199) (lf 14564352199)) (node (lf 3293449) (lf 7305658325498614562824) (lf 3293449) (lf 3293449))) (node (node (lf 1252030384766599174) (lf 7527046286976412385308) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 4362575901) (lf 1116992771199942710) (lf 4362575901) (lf 4362575901)) (node (lf 14967070879) (lf 134705744887830) (lf 14967070879) (lf 14967070879)) (node (lf 3391803) (lf 7969759128750899150860) (lf 3391803) (lf 3391803))) (node (node (lf 6375858207) (lf 9150566931048665137180) (lf 6375858207) (lf 6375858207)) (node (lf 127007486173379) (lf 105560230625344) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175177901) (lf 1130496976098770982) (lf 16175177901) (lf 16175177901)) (node (lf 3482023) (lf 7969786163542802956324) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 98962757812231) (lf 581639) (lf 581639)) (node (lf 11544125578) (lf 7084369478396991160372) (lf 11544125578) (lf 11544125578)) (node (lf 16040714439) (lf 138003608412254) (lf 16040714439) (lf 16040714439)) (node (lf 7986798647) (lf 1103503967784779846) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 1035933476472012864) (lf 5436219409) (lf 5436219409)) (node (lf 4094074901) (lf 981884780365168694) (lf 4094074901) (lf 4094074901)) (node (lf 8120901717) (lf 134705744805900) (lf 8120901717) (lf 8120901717)) (node (lf 3227927) (lf 7969885227341442498568) (lf 3227927) (lf 3227927))) (node (node (lf 14496743572) (lf 8486313007608072929308) (lf 14496743572) (lf 14496743572)) (node (lf 12886466718) (lf 116554944118842) (lf 12886466718) (lf 12886466718)) (node (lf 123709958062288) (lf 1130522264061280282) (lf 123709958062288) (lf 123709958062288)) (node (lf 3490121) (lf 855765297221861396) (lf 3490121) (lf 3490121))) (node (node (lf 2886000675) (lf 7084360466799689891884) (lf 2886000675) (lf 2886000675)) (node (lf 1477229061658411016) (lf 8855446073854818779212) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 132507192058063) (lf 138004279902246) (lf 132507192058063) (lf 132507192058063)) (node (lf 3441021) (lf 7231979454286396899370) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 286731) (lf 954848891969896476) (lf 7674737351848366751806) (lf 286731)) (node (lf 12148121765) (lf 918828887084318764) (lf 12148121765) (lf 12148121765)) (node (lf 981897982089117834) (lf 9150621005030519259220) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132506789224625) (lf 1103489672657010736) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 42334217805837) (lf 954863185889493046) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062946280693907596) (lf 7822284277342989189172) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080978823360118928) (lf 1130507969201946632) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 1941725) (lf 1130534362313244752) (lf 1941725) (lf 1941725))) (node (node (lf 14161207443) (lf 1117009265149542484) (lf 14161207443) (lf 14161207443)) (node (lf 1107986125593821334) (lf 8486421108292781178934) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 122610245001371) (lf 1103500665894404116) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227943) (lf 7674512144379207122956) (lf 3227943) (lf 3227943))) (node (node (lf 981870491076804746) (lf 85768618328092) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5570650179) (lf 136347495776314) (lf 5570650179) (lf 5570650179)) (node (lf 13208400242012121219142) (lf 138003205521440) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3490139) (lf 1044953870872805398) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335435) (lf 954857688062918700) (lf 1044949475913236548) (lf 1335435)) (node (lf 11879637157) (lf 8855301941074556616748) (lf 11879637157) (lf 11879637157)) (node (lf 130306155323533) (lf 1035951066443448416) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 1130511271360757822) (lf 2007267) (lf 2007267))) (node (node (lf 139271) (lf 105557411708939) (lf 139271) (lf 139271)) (node (lf 11215908654132681342992) (lf 8043735278220454035508) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 46734814781461) (lf 666609718516678668) (lf 46734814781461) (lf 46734814781461)) (node (lf 3285391) (lf 666607513789169672) (lf 3285391) (lf 3285391))) (node (node (lf 14295474325) (lf 131948912345099) (lf 14295474325) (lf 14295474325)) (node (lf 34638576050203) (lf 1008906378800791606) (lf 34638576050203) (lf 34638576050203)) (node (lf 8265136760400524181660) (lf 1103486372377247766) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3309873) (lf 7674539165976971395084) (lf 3309873) (lf 3309873))) (node (node (lf 990878240020267148) (lf 918820093004709916) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042086981) (lf 9150539929242110165056) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803303) (lf 1130512369127571492) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408231) (lf 891809487940616224) (lf 3408231) (lf 3408231)))) (node (node (node (lf 10000343173) (lf 98965375107124) (lf 10000343173) (lf 10000343173)) (node (lf 32438747504683) (lf 1008900881645305900) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 1117024657037197418) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 1130522266879852612) (lf 958565) (lf 958565))) (node (node (lf 1695903) (lf 136348502523962) (lf 1695903) (lf 1695903)) (node (lf 3691421747) (lf 1035926877187637300) (lf 3691421747) (lf 3691421747)) (node (lf 16577667271) (lf 855760902866583564) (lf 16577667271) (lf 16577667271)) (node (lf 3260685) (lf 7231979435594699227144) (lf 3260685) (lf 3260685))) (node (node (lf 1237139) (lf 774704904525938716) (lf 1237139) (lf 1237139)) (node (lf 1564735) (lf 981890277923356730) (lf 1564735) (lf 1564735)) (node (lf 53332690018337) (lf 137999044313114) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244351) (lf 7231979437793722482700) (lf 3244351) (lf 3244351))) (node (node (lf 12819095703) (lf 8855446047466539712540) (lf 12819095703) (lf 12819095703)) (node (lf 5436399685) (lf 8855473088855513284672) (lf 5436399685) (lf 5436399685)) (node (lf 62129856929895) (lf 1130507971215212582) (lf 62129856929895) (lf 62129856929895)) (node (lf 3252619) (lf 7231979452087373643814) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1630343) (lf 98965107064884) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 8264961099116549947444) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223439) (lf 1103463281693196296) (lf 6510223439) (lf 6510223439)) (node (lf 2023655) (lf 1103512763877933126) (lf 2023655) (lf 2023655))) (node (node (lf 11879456905) (lf 1116998268757737479) (lf 11879456905) (lf 11879456905)) (node (lf 99517816152213) (lf 100062672142390) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711950553) (lf 1130488178797658132) (lf 16711950553) (lf 16711950553)) (node (lf 3162395) (lf 1044949471886704648) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 819740897981153308) (lf 1269787) (lf 1269787)) (node (lf 35738356260913) (lf 1008926169741606970) (lf 35738356260913) (lf 35738356260913)) (node (lf 7181475939) (lf 134701180551200) (lf 7181475939) (lf 7181475939)) (node (lf 3260747) (lf 7231979442191768993812) (lf 3260747) (lf 3260747))) (node (node (lf 11476967587) (lf 8264952087519248678956) (lf 11476967587) (lf 11476967587)) (node (lf 50032947060803) (lf 1080976068271964236) (lf 50032947060803) (lf 50032947060803)) (node (lf 16108085454) (lf 1130500274902138922) (lf 16108085454) (lf 16108085454)) (node (lf 3359103) (lf 1044939578563608618) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548899) (lf 1008892087766876188) (lf 1044946176975650878) (lf 548899)) (node (lf 810742502000967812) (lf 94564711350316) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 42336231399437) (lf 1008926170412744794) (lf 42336231399437) (lf 42336231399437)) (node (lf 1085497268139327664) (lf 1130514568956166192) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 81000834017453136398098442) (lf 100064618643510) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 8486367063997741006900) (lf 3288719399) (lf 3288719399)) (node (lf 6107603027) (lf 1103492968507588616) (lf 6107603027) (lf 6107603027)) (node (lf 7986733119) (lf 1130534362850115672) (lf 7986733119) (lf 7986733119))) (node (node (lf 1220629) (lf 119855827992666) (lf 1220629) (lf 1220629)) (node (lf 8120623157) (lf 8043735279319965663286) (lf 8120623157) (lf 8120623157)) (node (lf 9224362949183415074970) (lf 1103512760522489876) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162411) (lf 8781316788803793485836) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236557) (lf 7527136358968959959068) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161584323) (lf 8265060184905422045248) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 138004682096672) (lf 131407277777095) (lf 131407277777095)) (node (lf 3342687) (lf 882790193923620890) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597603) (lf 1008900883591462956) (lf 7969930297422576746566) (lf 1597603)) (node (lf 15637815463) (lf 8265096202707324796972) (lf 15637815463) (lf 15637815463)) (node (lf 8117504253868195217548) (lf 9150621011627589025888) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023651) (lf 1130517868430622782) (lf 2023651) (lf 2023651))) (node (node (lf 385035) (lf 119852807700487) (lf 385035) (lf 385035)) (node (lf 12953460909) (lf 954862084163272756) (lf 12953460909) (lf 12953460909)) (node (lf 12544308434414017740820) (lf 1103466580496564236) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3416479) (lf 693629111553441800) (lf 3416479) (lf 3416479))) (node (node (lf 99516339626117) (lf 131950724382826) (lf 99516339626117) (lf 99516339626117)) (node (lf 11584834534455803985946) (lf 1035927976699265078) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 6510338079) (lf 1103490770423824406) (lf 6510338079) (lf 6510338079)) (node (lf 3424565) (lf 855760899175350284) (lf 3424565) (lf 3424565))) (node (node (lf 2214846487) (lf 954848890023739420) (lf 2214846487) (lf 2214846487)) (node (lf 954875284410613892) (lf 981890278997311552) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355549880550) (lf 1130517866685792292) (lf 136355549880550) (lf 136355549880550)) (node (lf 3391851) (lf 127556100014112) (lf 3391851) (lf 3391851)))) (node (node (node (lf 13221601413) (lf 918833285130780679) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 1080958476085919788) (lf 58827831894059) (lf 58827831894059)) (node (lf 14027448523) (lf 137999045009434) (lf 14027448523) (lf 14027448523)) (node (lf 2007253) (lf 1103512763743715396) (lf 2007253) (lf 2007253))) (node (node (lf 2214731789) (lf 954868683179196480) (lf 2214731789) (lf 2214731789)) (node (lf 12282405043) (lf 1035926877456089140) (lf 12282405043) (lf 12282405043)) (node (lf 999917878626533526) (lf 1103490769752735756) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3244303) (lf 1044939576281907208) (lf 3244303) (lf 3244303))) (node (node (lf 12282159251) (lf 6715425576528734748700) (lf 12282159251) (lf 12282159251)) (node (lf 4362592315) (lf 105560230330426) (lf 4362592315) (lf 4362592315)) (node (lf 1585320401457315872) (lf 1130500273828397082) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162439) (lf 6272586620770541846548) (lf 3162439) (lf 3162439))) (node (node (lf 53330676293661) (lf 1116978477548732444) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436399625) (lf 9150666030031676768320) (lf 5436399625) (lf 5436399625)) (node (lf 7584211047) (lf 1130512369261789222) (lf 7584211047) (lf 7584211047)) (node (lf 3449251) (lf 7674728331454972461094) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1187977) (lf 1116991672695062580) (lf 1187977) (lf 1187977)) (node (lf 24741897609229) (lf 8855256909476329340980) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 1130488177992351752) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147481) (lf 1103500669518282826) (lf 8121147481) (lf 8121147481))) (node (node (lf 1204243) (lf 981896878281670732) (lf 1204243) (lf 1204243)) (node (lf 134152566636692) (lf 7822284278442500816950) (lf 134152566636692) (lf 134152566636692)) (node (lf 16711885013) (lf 1130494775867523092) (lf 16711885013) (lf 16711885013)) (node (lf 3391773) (lf 1071984263790706696) (lf 3391773) (lf 3391773))) (node (node (lf 50031738724379) (lf 8043600157037493141532) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356162593) (lf 1080983764853276730) (lf 35738356162593) (lf 35738356162593)) (node (lf 126459072495778) (lf 134701985955872) (lf 126459072495778) (lf 126459072495778)) (node (lf 3490125) (lf 7010510428015306260502) (lf 3490125) (lf 3490125))) (node (node (lf 12013854883) (lf 9150395803058917769260) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 9150666036628746534988) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856716849) (lf 1103490771766001706) (lf 62129856716849) (lf 62129856716849)) (node (lf 3473791) (lf 1044953872214982698) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204357) (lf 1080949681536499740) (lf 1044957172092092478) (lf 1204357)) (node (lf 10847144907794593103878) (lf 1116987273641410604) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1495239061920055308) (lf 1080983764853358682) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974931) (lf 1130522265537675312) (lf 974931) (lf 974931))) (node (node (lf 95118293049477) (lf 100064618692662) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 7822338320538517733428) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 1103500665089097736) (lf 14295916691) (lf 14295916691)) (node (lf 210014640521278) (lf 1130534363252768862) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10182836931262867980292) (lf 123154631262304) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 171531867439156) (lf 954863183674900534) (lf 171531867439156) (lf 171531867439156)) (node (lf 14832853197) (lf 137998775877654) (lf 14832853197) (lf 14832853197)) (node (lf 3309867) (lf 6493929530858903093260) (lf 3309867) (lf 3309867))) (node (node (lf 33537319477269) (lf 864776897073512476) (lf 33537319477269) (lf 33537319477269)) (node (lf 15235342531) (lf 8855355995265201438784) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 1130496975964553252) (lf 131407143297191) (lf 131407143297191)) (node (lf 3514795) (lf 972862187813208090) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 1080958477629521964) (lf 1071984267951456326) (lf 1409359877)) (node (lf 15637717129) (lf 8855392013067104190508) (lf 15637717129) (lf 15637717129)) (node (lf 8707854109071898083468) (lf 126450951569508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056403) (lf 134705745215550) (lf 2056403) (lf 2056403))) (node (node (lf 1187979) (lf 123154631229498) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 981883681524891700) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834406036) (lf 1103472078054785036) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178761) (lf 972852292208558088) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 6641602571436743295004) (lf 1237015) (lf 1237015)) (node (lf 4094124077) (lf 1035927976967716918) (lf 4094124077) (lf 4094124077)) (node (lf 123710025195679) (lf 1103496267982045206) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227961) (lf 127552744325132) (lf 3227961) (lf 3227961))) (node (node (lf 4228112411) (lf 981870487385358364) (lf 4228112411) (lf 4228112411)) (node (lf 116561924366468) (lf 8486511185782886891584) (lf 116561924366468) (lf 116561924366468)) (node (lf 1630363545429098570) (lf 134705745002532) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3375473) (lf 972891874627551264) (lf 3375473) (lf 3375473)))) (node (node (node (lf 7231862348606289805445) (lf 954862086377865268) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884532267570048622602) (lf 1080958476085968940) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 138000521404464) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 1103496271203270726) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 1008911876090232843) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 9150666023434607001652) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568218308758) (lf 1130517865075179532) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3178773) (lf 7969876220142187741192) (lf 3178773) (lf 3178773))) (node (node (lf 14563860617) (lf 7822230220953321111580) (lf 14563860617) (lf 14563860617)) (node (lf 96111964126363120197550110) (lf 981896874993221690) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025179345) (lf 1130511268944838682) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293511) (lf 7674539170375017906196) (lf 3293511) (lf 3293511))) (node (node (lf 10625756967207516225552) (lf 1116978477548781596) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973254153) (lf 9150539935839179931724) (lf 5973254153) (lf 5973254153)) (node (lf 61030076833871) (lf 1103500667102363686) (lf 61030076833871) (lf 61030076833871)) (node (lf 3219847) (lf 1044953871946547238) (lf 3219847) (lf 3219847)))) (node (node (node (lf 352267) (lf 100064618299446) (lf 352267) (lf 352267)) (node (lf 11068316686594672508964) (lf 954862082686664756) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 132505178595533) (lf 1130493675550572552) (lf 132505178595533) (lf 132505178595533)) (node (lf 1121531563521933528) (lf 138004280197194) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 5570224147) (lf 1117004867103031372) (lf 5570224147) (lf 5570224147)) (node (lf 3691307031) (lf 8486367065097252634678) (lf 3691307031) (lf 3691307031)) (node (lf 52232909905947) (lf 855765300913094676) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211553) (lf 6051198665889813790732) (lf 3211553) (lf 3211553))) (node (node (lf 85232590831888008332066826) (lf 819740901202378780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953567408) (lf 1117015860944044090) (lf 12953567408) (lf 12953567408)) (node (lf 1603336999258325028) (lf 134703328296992) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391829) (lf 7674701301061115166742) (lf 3391829) (lf 3391829))) (node (node (lf 1351717) (lf 7822239236948668891180) (lf 1351717) (lf 1351717)) (node (lf 113813212455107) (lf 1008922871877861460) (lf 113813212455107) (lf 113813212455107)) (node (lf 202317723467824) (lf 1130517867088445482) (lf 202317723467824) (lf 202317723467824)) (node (lf 810733704162213916) (lf 7305766433879904206896) (lf 810733704162213916) (lf 810733704162213916)))))))
set_option maxRecDepth 524288 in
private def p45368 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9940a086e30d461bf489981d901ba08d46565133832644c46b690fd032e03ac67551318d0602140c650fda1fa065c0418ceaa1eb190431a806b00da0c3c87a512f8d461afc039512d81fa44ae05e91298dae448e35586e70285447e0e58838a13301940a08835843a20ce37488318f7a1c42357c14100e61b8c12cc7dd0d7d080610086af04b20d9a357c683106a20c488885951c1218fc31a80c303a6073c0e58e9f1a9635b407e86af223d09663418201106a448c8848d6d0b2a38245098a4704ae09644198831222201fc1b5909905f20c1c74f8deb21f20874386870f0d4e1aac378876b0dae02f406980d11b2e035c06e80e521fa33ac6568e8f02fe013422b801501523a0420883f6a247190431a836b061e0e1c890c2371d4508062ca82011c1141d607191068b2b021c13342018b2a080489090751d3e426603f806b06d60be41838deb00ca079c14e821d0e1e1aac36b838722220b0c6cb909901a2110422d80bd01ca3a3a84ccd970d12020c0428ceb035a35b40cb87fca0eb01fc100806b2242444487c836b05f20c1c6f5806503ce0a7410e870f0d561b5c05e80d31b2e035c0728ceb1d1e020c88480d11ada115c2808e808dcb108c2054595a2420d9a100d12104020d9a132c0f701fa41d2100c36d22463a7c6a591212222165434186410c6a0dac17c830f00da089c1328e09225235b407e820504020e243728e811467022484c46e587ea20f451942018dca1a9c35286e30d461b2407e807f00c6080401d801903ca371402c8055046234646758cad01aa0664048420580c60502100c36d00c61b8c37286a30d4e1cf4352912b042e0c741028dc504020062895c36d05c20c72102c217063a08146e24a339ada0fd41c683ef143639c4519817708ca254485980d0a253018c34186410c5a02140c8801f01ee041c68c82f3042e05046e286e305d21a8c39e831ca247352c031912122221a0c320862d224614046b680850322099c00f803301ee041c7048d1906d60be40a582f30dc6085c3518dc50e0e0794893c2e90092081a892c6b30e25448e29886830c7e18d488f51218d0618fc31a81d3039e072c74f8d6d0a02447e740911da156137a88dc7f30f6f1f943db51198e26445e05e86b30db544560e78366a2270df471551098d064422888cd97221f06cc34181b5036e35b46a5910d810a4422885c1e7043944260858190a20f0abc882c0bd22071c9c880c7dd0da543fe34180e7055e1c9c35186d3017a110c22290f68d5f35b46cb90fd21f201f434486830a02291c5098257129605fc0d681ab0de21bd402980a90d4e1abc20886d50ede0fdc05e838b01ca39642168e8ea1fb064c0ca81971a3233ac87dc053014943e63418451089a43de73890ab1d0143d6065836a8f8b17ec35dc6bb0f8943ce07790f1870e0d9a869c65d0d3a416e82d8678a0eb35b441cc6830d7302140c8459590721ae42ca8a458c8218d418746b982aa20e22cacea31072291452c834f0cba1a743f786bd0fa241d43fa86b90f62086418390d30782166c2ca8a54a1a718fc31a84daa0eb19742708678948b291427c86350c5a19f241cca45107241d452c4a458d062914525853321a63a7a83ac68906d6074c2778562907328143328a1710720d3c34e87ef0d7a1f84133836b1c12072c6b6832920e943be2f980cf06cd42b627484792159434e0e990d306d542ce29690b2a1db13dc85e50eb8cae1a42874c2c5070d434e1a78a4b0a62434c52c865d0fc61fbc35e87d121cf13a433c50e580ee05aa871c155061d438632f8678a1bf05dc0d047e38cba1a7a35bc6b70fc641d286ec6790c9a43343e947358fca1cd286dc12d2187196486150d98d7a435e3f08684a1ab433c2aa50c385ae0bca2acc6850ab2430c3f150d389e6432a868c557219f1e64866c6b70fc61a12865c6550ce619f2864c65d0cf1431e332869ea18b1dfc861c7e50f311cde32b849909da14ac09784be83e71a140f98736a183125c25a50bf8cd613cc85ec6550cf91f363e68628a177121c30a47818fae1e0285cc77d0f0f1fc43c350b78fae1cda85ac2c901a115de01980350aed42ce04d81aca1631a6c2fc90af8fde1fc43df50ad8cf2124e2aa87d50fae1e6a245c48b018a124a844c39b211142ae044845f0736103a854c65905e1429e38587dd0e4d42961ea8ee8a1471d74850c7bd0dd1427e06480cd00714276327858321371a143d281f38fae1f9a0f8c1f103e6192226bc66f09ae01bc22f83cca133118420750978c22425623480d0a127149421d467f8cd219fa848c44308f5423e292843ea11b172434846818caa1a02845c45b09214226044845f080d137626e863909ad421e2ae8690a10b116c24880c30a91420e64c8501194941de044839520ed420622c907f80de0e4c1e6507d88b2124283dc45b0a9141e60348459079941de2108457080d41d63268684a0e718fc31890718a5a1a42837c3f120db1414342878720d71fc43f0426383ea098a834c7d30f471f943d1506784fe419634287230f8e1fa2831c63f0c621724830c5250d21417e323863904520c3a82ec3f10a11416e3e890598fe21fba4d2c347069a28ba4a9c9a5068a254a2eac49d093e00e22e9c5d30baa02f282bc2ad0bfd4156169835120a70cec199505183ea08b233cc64d0cf1413e23a847917d1) (q (ReplayFast.packedGroup 6 0x1b728dec6ab23771b5c05e51b98f9e1d6a8dbc7130f2a1d7a8dac06500ce375a8d9c1e104d546c60f3821ea34346848d7c1cf21e146b60728d78a357116c8ca80650dca385c8d4c4d31c2a469e2c6919c8dcb020c34186e4a34b468c10e5169a2d21c428d1c71101fa45a28d0c0af233f190431a830f0ddd46761c683c2a33720e48ccc03304d5465e01e8072a32b1a0c22784532327385c8558e14a32316ec1c6850107f944260429108a29700f4896c0d50d4d444e8558e68815f02bc8a585950402444c8968cc8a31f018c415513781ee03f488f8d54a25b37bc06c807b05360e1c1b28367060e06cc0e981cb1a52380c8968d54a2270804057914b0d1201fc1509137070e0d941b382f9060e06cc0e981cb035a444c139919308aa0364139918f1a3e346c1be9190a32736446b491712323065c4a2518f80c60a8403f918d817a1b5c35586e72317018c0a451899ac242ac6b15113997a32d46728cb901c6444a8c3c06301be02f436986d70d461aac35f86e7230b01cc002814085670acc05e518381220abc8c0c6cb22ff1f7c3945137840202bc89b8ccca2fb03f4415517b8112115c0685137854201fc1c38d7906ca0d9c06b83070366074c0e58d2d1c4644b46ab40af815e015404181f50402443c87881b303a6073c0e5838706ca0be411882331a923a6c22a915f00c644dc6bc8d571bde322c07e82a101ba20aa8bcd16f017944de031915f01060a6c8bc917504da02947038193226d45e60318d4f18f603f406f882aa2ef1f3c3734bcf97a617745e7517581c60df4883517386fa36128b8c37d1b2145be373916d8f9e1b5a8b5c63f0c6a137a8b4d0a102810ace36d82b30d671acc3975167846635aa8b2d1651ad2071468d5165837a07046a251638b7634f28afc07d00fe3552057c0af21e1456603182e9063a050439e91118fba1b8a057c08303ea08040d981d3039e072c888807f054202bc6d18d231aa235c46de80e3225b11548804cf58106064c0ca80a500a633d2057c201010607d488882a100fe073c0e981b3015e35e46968e2308aa1c5c64582391c4d4406031912c8e2f018c02080dd0d4f01cc05e91010d7d02be100808303ea44440f281cb039e074c0d980cf0d0e0a3413780af070e0d9417c8716815f020c34180af01c6039c3538d8b0dca361a38bc2a100fe1c5c6a78d1f1b22444e07e806308aa20ae05e86d70d561b9c0a54717854201fc88987270d461b4c38b825d06fa20ac2f080bca2270a848a851118396073c0e981b31bde35546948e031aea0a6c03e80fd00c6115407180bd0dae1aac373838722b20d92353c2a100fe1a0c22785bb148e097438c86a70daa02f40718d4f0a023642887c0c321e136ae6d58c7f07a636ba377c38706c9080634382010dde020c8898a45221e0a340fac1f504d5443e100915f148a365c88791131b8a0be41838d4b00c644440a086e30d461afc11a8cad00820374039404b83ca01fc21684231cb23a04025838b003145862c283c2a22303dc07e911f1ad929168888a44a283429c1574a4584024504715915d039e29148afc2b706c9457615b8366a283444c6e28deb03c61bbc041820104da1a1c154828d04d600cc88f8d6d00fa45048ad80e31b2d4506377808304d600a48a0844121f203440e98e9ea2b70a5c03280bd220e1b5c1b686ab06ca1c3c17c821ca2530db417c8364a22744a40d986ef04020a1c704807f051238ac14a81d31d3e43e40e78d4b00c6365c07180bd0da61a8c393826d22260aba8acc2f90281444e6cb86ef04020a24889425984b21c2a8abc15b1a3145560de8140a2a700fc039515186fa0aba8a7c7dd0e1544a63778201051243c2377c6ef018e453a377cceb0402452c6cb80d700f61a1c3778e090522453c0e981cf03963a7c6a58d6d00c643e48879129017a0a741178deaa29f08046cb8ceb04da0dac1b382f906da453c0c98197226235b28a7c0d7221e01ec0ec86fd0dfe1a8c35386e30d9602440008005008a00f40a08d19195a056c6a5514d8fbe1bc2377cceb0402452c6cb80d7221e01ec1368683050609ac6e28033006e011c88f8d6d032e024436486a30dde45341b380cf03a6073c2078e9f1a963a0407e850102fd453688f8dc5040209b41b68ceb008e365c06b910f00f635b40cb80910d961a9c37f81d8a2971a1c8a4c28f0526451e0439142a28b0a4c8a1c1ef04d5450610080c306ce0af41c3476f8d0642ac21384231ce239641e78e8e8deb1f743ab42658fbe1b52100c2010b2a382403f8d97221e099406180c703a6073c0e58e9f1a9635b487c90fd01fa450406b80dd01ca33ac6568e8f009a02a42088423085a3a0472c8501071605fc1fb86f50f7a1dba8a0c0fd00c601fc3419129017a093c128817d16ea1bbc29986a30dfa076a894c0fd00c644a289bc07f052a0df4899c0e3227909966cb8265226643c2132c5951c120dac13283071bd60a740f3806505f2365c887913701a60d9c1b681d90dfa1a8c385821ca26f1654704820110060dac13283071bd60a740328d97221e43d403f9137227d200e3448083010a06b440e8253100544fe1b380d106da110489ec1d9227702f489cd1010df944de1328d970d12035c06e8ceb195a020c0269109014a44d60ad81aa84cb0dac17c8d97221e190431a8d4b00c60c3c1b3836d070e) (ReplayFast.packedGroup 6 0x3554320863515de1b7c117830aa1e718b4320863506b62bbc185822f046e0bc433d8a8706362e3a62bc62d0c8218d4884830d15de0e0c5ab835b1a620c5418c82ff150e2e3c6e782f1046619ea16ac11f05aa43cc62b4b8184062e02879d1090c8218d41c0830d16ae2bbc1ad926b1c19315e08f82d51ab6355c1c087e186e62d5a3a1c4830c291c8615a85f50bd10b568d086410c6a0e1c1b283672472073c187424f839643c208fc6410c6a0b543a287f10e42047c87a8743221249a40e5830f06ce0e1c0428683039606340c9926904520d9c92a911f22121a241178235058a0b0c0d885eb0116080492c824f040630fc13ec5d71889093e19f8d2304fa35c463f8063036e01fc12780dd227d1d0e16a87450fe21f8419f8c570d09047e08f87431ab64424698806304da1b846f9824f21e6373c88587130f2a1bac938883903660522938c743023e356c8848d3100c609b43708df3049e43cc6e7910b0e261e5437580f7028d43ce88486410c6a0c348798e0d07022c04935c37d1af943ce3168641045e369c1788a7504062ce208fc74321e649c4935811ea4e30be4934910905fe34c2937ce33089e390a370c08504cd047e88482f924d234c4031808504da18b431a8dcf24de369c11881ed046608bc64782690cf638348ee8df301be09cc0398cd30d82069c3ef8d010dc203e408f8315062e2f52937d10905f249a4042826d04ce37cc13782771c1a334c11a81a702c549b633d8adca4d70be41c1926983960daa879c2f90e8609b46ad859506d635548af81cf049e346c17f8d5b05f20dac6a781d31ad2073c68d81b3019e0d946a98387058a08bc11a85ef1aa231dc10084550e2d1d0e1ae90f3069e1d0a933c1e104d10b5619f82d5069e43cc19c82d30e871d0c13685951aa943ce1a790f306ba0d5c36f86410c6a499c1c08b0122ce0c2a933c23d1ad51b7e32086351aa209bc6ab86df24cb0c2c931c2371ad549861018383178d497e1a78381045e496e17d8d52a1e70d741a7874386ae44243208635061a1b7e1c18b0085ab0cfc19a833705aa0b4c168824f0e861b7c92c8c7704da43cc344862d0c82496c0d582f3238e48d44b4525d84de354292dcd4f24b606cc0e78d1b00c6050437186e90fba1ef439e8711063a442c1be8d53046a355a92dc6410c6a0dac1b38387046a056c18746df84da356c647925b19a644246988d7d036e069c680806302821b8c37487dd0f7a1b7c388811f221601246e782311b4d496e13b82731b4e08ec70647438e86356c6be80dd24b544260e49108a4b74774030826d00e61afc36087dd0fbe1c2c370910b1b9e047c669827704e6369c1178e0c823f021434181a71a02047c0c9818d031e030c00f80a4834f021434181a6a3bb0214341803d007e334c68081a7820e069c0c7474380c201fc92c874306ce033c0d981cf03a6346c6b48d4f01ba050437186e90fba1ef435f86d9017a1144226844723ba358a3a1c06106da0e1c6a780dd063a1d0c3a087950f7a1b1c3888073221601046a9822f1aa149660e583670396442488f862d0c8218d41c382c506d60bcc187822915b617ac56b92578bae080292ac1cb055243c2929c2d306ba0cd23c8c74d0eaa1e4428350d9a1b21d12928c45d249f18142f747ef8fe21fbc3f1524d9aaa16ec6b150f3818643ca841d08318ed492e233924988d2137a923c59f09bd48f607e918e8ddf0aa4377923d0552190431a91af061d491622e80d0a4870a5414b8dc6a4830f5c6ff523f88d2152291ec2a923420e1c91c523b871a006291cc365045243ba908c451089a484291bc0e9238d447e083911ea1f7030c06390faa46b48d491b8cb3032a32e291bc19d032e33ba91accf11a9e066465e523381c632f2918cd87036e34f28fdd1fb1a3606d468f521d836635d40da81b71aaa44246944265817a099438c51f7a43a47dc66451dda32e4802355c6831bf642ac6fc46a380ca0a6c05e86d70d561c3c36986a30e4e46c48ee910aa45f021c133826b04da07848ad522d8d06102c9008411245700f4049522983ce1634112522780ca442c111858d1bf1489605e9223a2da442a910c7cf0e1d487e0a08d28a43b09ec1398d9ea4371c0490cc7cf0d85485e0329152a33701e403e807f1aa6371c0e5919aa42b018c0a152138d06113c22992119bb242ac6eb520781ee03f4903520f81ce02f2906c5d10569482e3f88744a41316347365207a23e354a902c0cf06d5480e17f8b3ea4031a0c04490ab081633642118e60a3ff038c06f8c7aa3fb2f342eb8bcea3f706dc0de8d4ea3f31c648bf82b0a3ef09bc6604b45968a175c59f51f59bb2163472e51f38fbe1b2a8f8d105056147be1eb8ddca3db038c6b9506b8c521a1483587c8a3d7479434f51e98c9a479e3f191e58d0a41ac3f746bd8f421af43f7869ea3c741643d051e19cc2134c74351dfa13615f23f3c7e70d09477617c836506da175c15a51db81da476602a80a4a3af44d48e351d580fe01940f391b104ba1c343ef8718a3a71164068516da2da1c3a8e8c0652361473e1d5909ca39b06d40cb80bd0126472e36987dd0d91472606c827b0561471e041804d014947162e88b8693b71a0c6128b8902ee276a89ac6892269470e344804d009e06ba8e0cdff07aa057c70046e588ae1b928dfc44f08a6397235ac0bd0d6a))) (q (ReplayFast.packedGroup 6 0x351406e82a325524afc95680bd0dae1f3c38792cd818e442c10e91b31a514afe88481cb257634c41518d1f01ba22bc320863504320c4c03083851a5a0ddc4429264a57701c495f92bb259703748ff8d78a57722bc0d992bb25930a8c96152c7818e442c10e91b31ae94b0e03091850f2a1c4c10e8013000e1aba95fc8af039a06cc063806125760a8c96192bf230a1e54389910b043a4b168d98e02a30b018436386eb23094b0e95d82a3115e06cc03080dd01aa32f40d3828519e235d407c916922154afe95d82a3115e06cc0678061257e1ef436c8711043a088c0078585017a17cc960c45521f14afe45792b2a57b45b411152bb915e072c0d9806123ba35f406e80730d7e1f743718148a57336543038d96a56f1a0c1ab8ae6a56b361c8558d84a5671ba40d9806102914abe34c8e08a54f35d41418d70a54b06cc06380610d0605040ec80f7254922be95388aea273154405e913903bd22be0e5910900c2347c69880dd05464abc1c2929f06ee49941ae88aea4cb442468f81cb1a620ddc0e68d45255206cc05e86d30fba1c9c15a85f524c94ac66a092391a954abe88492af196a00f40e68d452552072c69882a31a3e03740d98061255a1a9a897d12f0da54abe88481cd1a8a4aa40e58d310546347c06e81b300c24ab405e86d30fba1afc0d3915319d94ab603f807b1a524aae1428cb4a5531a0c22684511a7a42ac69c52a78396031c0308683060a47746be80dd00e61afc36087dd0fbe1b4c37186cb254202dc14b829d1c1a37cc370828504d609b4669803301224a960c9818ea543072c0d980612542340407c8142a547113405e52a1839635f406e81cd1c7a06cc06780c700c21a0c0d3810719a6063c03d8193017a11342238451245a38ca94fce0d060a34b294ec0fd037a01fc197830502fa49f48bb86f2a53743045ab471f8f2a1c7a94cc6070bd54a5e6d191471bdd4a5694a8d6c850707bc1415295865e3822949c7530ec10a16041828504cd4a4622092131bd64a3e30385eea51b472c05e528b8fbe1b5405e528981ba35ca943c0fb01f2354c8848d26a50b37bc1978e0ca507021c0fa4283810e0a0c134521ba4360762464c63d0c6a2322940c32f02f949fe90c86cca4fb03f40a0527b80fe096a92cd259017949e641c8107036149de03891090c8218d40b1911f061949d63f987478fca1d1a939c06101ba06dc0ec814124e345dc380526d87ae35928ecc6410c6a0c2a3bdc08301d60a248ec46b58d6a1dea935c7950d61499688480cf039a17bc6a292638d32352a930cd6507ae358292fc01f009a06c40c752598f7a1b6292ac34f070548e630485eea3ab1fcc3c4c7e50f111f563eb87d497031b6c05e47e19ab64424698477f88b615a23bec7e50efd093e2788562831b0cf41688334823f1a0c08f82d5049e1f843be91091702383469880631afa06dc0c680cf039a38f48ea8df304d607d401b8dcf081e0a5c7198081089a45d28eac0e300fe0a5491c8e430bde17cc2fa858523e247542288dcf0b3e38c291cc45524a906368848b811a6235f40db80631c1a1f843448683032206340198027006a041c0d8826b1be648e472192550882113c92bc40f1c65495614a807f22e948e631a863f2496459e34380d10bde17cc07685b10c2d43ce1358df2970344248798b810c8218d418650f38c8218d418690c186da1d1492a4b818702291a52fca1b06ae28b23bec24f05aa047c52f877d1aa5297e6ad87e103ea297c50d8357070228b252fc68722ce0a32523c74516ad1df616a824f04320e043be47e18d0e021c041828f10791df616a8d57049e356c3f0824f1ab6190431a830b0e8919f6032910b043a46cc6aa424f85aa093c3778d5685ab047c320863505aa19f4884926903960d9c18782b7058a08a452f85eb24ae296a33ec11f05aa1a0c33e836506d60adc16281cf03a6291c2ca8a5f1ad23554299877d149e08d4278816a8cfb047c16a867d056e0b142ca8a5f1aaa498c3becd53053a47542c285d70bd6291233ec11f05aa190431a8367039e0c3c1b381d31ad2073c68d81b3018e353c1178235247207d46a88c77040235548af845505421c5a16ac2d50cfa356c1ab82d50cfa356c3be82b70e8a0aec32086351702315e114830a970317ac8fe8d6c8efb19f46ad82d50c8218d41ae9265140d1d161ae8357160119f688483830c8218d418682d50cfa2c041ae8d3105fe373c36fc2371c8119f616a83570c8218d418682d51a621b7c33e823d1c8119f63418b2918c20cec31686410c6a0bc46d38a7505d20b8c18d8335168e1d1433e84f70fe2138458f877d21811b7e31686410c6a0bfc18a83191b9e08bc11b82f124d90b5631686410c6a286c15d82b716ae0b5436f9109061a2bbc1ad8d3105fe0c546e78a87045e0bc2464c5a50b52119c2f746dfa1e6356a16acb8d06ca0d9c06781cb039e17bc1008c570bae08a45c3411f8c8218d408f82d50dbe2324884926903960d9c18782c504522e345c385eb24ad232636f826d0b2a0b5408f88c9118a35545c08d5318ae0a740f381cf04c20dac38d82f90f9e1c3c8854b818c5a19041178d5105e22e045434c579a36190431a8d53061e0bfc57746df85aa047c62b86dea4ab0d6c57746df9ab618b432090f316ae1b7c92f8d5105e2498454346df84da232c6ad90f304ce) (q (ReplayFast.packedGroup 6 0x65c3ee87bd198a1bf436c828503be02f46e385510542377491c8deaa30b1b3c09f919e915f0bfc06e835903664b548c281b325aa0374030807d01fa49f493986e30dd2065c3ee87bd0d7e1b6438891ef115e491a8f7c061256522be06e81b323de3304141926319911b3e3578359115e1b3c6ad80fd24e6064c91546cf836622bc36780dd25911b3e45783590d5e03740d980611aa6373c07e927d0d9e49cc3738cc5032606543e78cf70e9e43ec9758dc7053e4bbe197835e915f0bfc45752eb84da018414282871b96366c14c8041055e01cc971d2190e551b3e1ac8d5300fa1abc06e81b3018e01840cb81d9232e1c0c19787bd1b8e1b3c133826d007a02428cbc0fd00fa4a440be46af86da1abc17c8365232e0c14971922aa1e7031c0f081e721e548ae09f835903aa4bbc71b922b1c5e0f4c1ef92eaa5df0f5c976c3e125d738c42648e3aa4570d646ad80fd00fa03740d980cf018601840a186e30fba1b2437e92eb03b6152c2468411085a48ac66952eb8186031c0ca81971a02334c029842d014d4b8e1ac82f906ca0c146ad80fd01ba06cc030819325c6076c891d1230e014b8e3448359035a0be41b28305027e075406780c30a964b8c71d84c91c620f4c1eb8e2f1c6e10b424652e38a96033c06185531c6e0f7c246842d1c5d4a4689186f2a32f0db435782f906ca22be17e8dce8d5f037409f83590366018435788af1aa601f493e86e30dd21f743de86bf0db2465c05e92912597366c959c04100e54a4606e80c3018e0184039803b007a33143bd80a51b960a1c9215289807a4aca8cbc0cf0d06190431e8635242648446f58de30be6074c1898dcf256e0ddc86083f31b96376494890ab0b5122be06e835903664b5445791859aae46146a8828324c635528c2c0dd06b206cc067806103c64b0c8c282a50f2a35b438992ca915f06cc96a88af01ba018493e86e30fba1afc944919719994b5606e829725854a2603081b324fa1ba43de87110dc61f7435f80dd019e4a249618073054a001c02092a52597088495dc5850be54ace0cb8090a54b38241418dc4a51306cc06e9263853a4b0a923c1b3019e4a5c0f3829d017a08948ca85850be638aa357c6af0d120d640d688af80c206cc457927d0dc61f7435f86e90f7a1c448f7c0dd0366033c03092c300e60a5c14e82a5000e010494b8221050a16142f98e08915f03741ac81b325860a5c14e8d57050a3552357c68906b206b40c980dd027e06cc03086831aa601f407e927d0dd21b9c3de87cf0db21bcc0be817f0d5e376485586e523de375a357c07d0366190431a85011bc6074c1898dcf21820d4c1f980bc86b306cc06780c70d06072c0e688af24c60d6435792891b9e378c6b992d72576371c370826b04da00cc01b818f081e064c6ec8081248e0ddc6e592b3050a1ef466286cf0121491e96b928903b249cc38192870f7a33dc36781a701223312357c1cd2212033c94192a5223a4a84357511d8d0618d431f807f010244746fd46afa50607340e59109036601843578df31aea03749719283019e18d431f82a7248e3822357d2d506b2498c0e581b300c21abc00291dd02820a7c8bc46afa5aa0d6493181b3018e018434192cb031e03dc35752e5a33a38c296ac07101ba47fc06a92d51af14b2e03892e52596072c97292e903660184971d2e301794ba614f82951c194b960e681cb221206cc06780610c6a18fc97292d525c602f414f82a11c86491e92385f2a5c70d6493181b300c24b8c36b52e7997a069c67852d582de047c06780dd01c2362c65e86e525aa361a972c19302de047c0d9806101aa4b9412886a6a5cb03541ac92630366018404886cd25c71f3c3738148a54b4a0c1ac9263039a072c0d980611c7a364470180dd00fe0a7c97180bd0da61b5c3ee87cf0dfa1b9c1ba92a4a5c7073406780c70d064b7c970ce7b2156103c734839507a6394a1acd263039a072c1ac82fd1c794b7e067844b089e39a474f92dd8b3e17ca3aec5bb1cf50d6645781cb0366033c06380610d061d749448dcf1ae6484496b92bb1b8e1b84135826d006600dc0c7840f0326376404083590fbe1b2c0488cc5050a372c1bb8299220d0d6636a86ff017a0d640ec52bb915e48440e58dcf251205bc08f81b3019e018403f829f017a1b5c3e7875b257637642dd8deb0be616148ce8dd70b2e379a96bc03d007e33140d38cf6a57722bc06780c70d0642ac2078dd7072a0f4c6e952118d0648423aec0cf0eba4a8622a845121f2458695d85f28ebb4a0c93181cb22c21d5c3ad875d0fba1f3c3de86c90dae1ba496b8df325420a8472192dba55a390296cc2a71c114b5e17e9262a5ab16ec91c8d96a5a70ddc15a52bf85fa38ca8b0c2f924c6072c03092bf05fa45826d5c0cf018e01c43418db32156103c1ca8daaa2c3033c06580c70d0638cc855840f1c6200dc1c4916104594afe941926302de047c0e592bf0b764b3e17e8df2a57f0be493181cb00c24afc9678585233a4b442cf82fd1c614b4617e8e42a59f033c065822d0be607b46e252bf81024a0c93181cb0366033c96785f301024a0c0308585233a167c7188d85257e37e2967ce431b2e382495fc29f0e2d4aee2cf92ad1cd9498e88481cd1a8a072c69888af1a4e498c6a492ad819e16642f948af839a072c88481b300c222bc95d8d1f1a62) (ReplayFast.packedGroup 6 0xd6436793030b9a033c2f792e125f54c0e6ab93018bbe35aa97dd2b91af14b8606786cf0bde17cc1af92cd1c4e165c3028e1507ae386a966c0cf0bde17cc34486830c7a18d42ef86090b5237042b28e8b21560a0c2a88e7f1c0e1404954c32f16dd1abe87c80cf0d9e17cc2c285d3039e0d7c35781b300c21f846be90f31c7a01f406e911925131a0c22684511c6642ac71850f98d9e174c0e790f905460a5c70685df1c8143e636785d3039e373c14c92071b951b3e2e981cf0d9e1c2e38582a5054e373a385cdeb0546390a367c70b0ba6073c1af83590366031c03086cf1bd635b46cb8e431d3e43e403e80bd0da61f7435f92891c1209ac0f791ef1b894a261ac8d6d00fa06cc03090f9017a1b543ef87190de2033c06180c70d060cbc0f3825b04da43f40c085011d0242ac2078e71072a466e1e98e588d9f1c2c2e981cf06be0d6434186cf1bc638f46b4919b1c060cbc944844f08a6444e8898e7aa513466c70181e706b235a403e81b3019e031c0308683017a1b543ef871904c216ec970519b86b235a403e81b3019e032c06380610d0609ac01b81e1081e39ec22791190b0a16341e68e688d9f1c2c2e981cf2512466c95486cf259a073c34c90f2a59b11540d9806100fa02f436987dd0e4e073c88c8699018e37cc706826704da175c15852a98ba6073c1ac86991ab5466e2e981cf25120e1422a8359036601fc8cd8d531ab6353c6ab81e706ee4bea944c4550e160d6406780c70d064a2408f8d5325524934855840f1ac24b261ca92b187a6357a954c3590366033c06580c700c209ac142803703c232e403d91190b0a16341e68d60a513115438581b300c201f405e86d30fba1afc8cd928923de4a9a944c4550e1606cc030807d017a466c36987dd0d92174c0e7869900fa031c6f98267050a09b49448cd2a45b1a646f9519b88aa1c2c0d9806100fa02f436b87cf0e1e1b543ef876b0da61f7436485d3039e033c0638683233642ac205840f08224aa41ca846d0dca4ac496692c919b2065c91652cd80fa374c6628043032e024a964c061256f16348d852b19b0a4aae1e98d80a553174c34181cf08aa06cc030807d017a1b543ef876b233642ac34c8e37251f0f5c718519b80fa1154341869918c238cc28085bb16ea0ff469ac32906621a4c69a4303860641aa62ac5bb16e91c2e2e981cf06be0d6434180dd01be03540708d4f1afa36446cb8d79197a362c14286e51aea361c19785bb0a022dd22e9c35f0d5e0d640d980c700c2346c6938d4500fa174c954870b1a5209ac01b8c551a960a948cd911901be03549558d2ca337033c06585850b1a0f3469c4c558d5e0d6468d835f1a8a031c067870b1a52349c13392a90ba601f40d980610be617bc2c28c5522320a5c15d8d2ca233446410f470b8d5e0d7c6a292a91a4e174c1ac8d1b00fa06cc0678061053a1c2c6a585f30bde161410f87130f2a1b6c05e8c5581be038469686091a811c2e3578d27053a0d7c6a292a906b2346c03e8c5503660184341870b1a7a14042dd8b750d260ca41988d1f01ba02f436a87df0ed60ff469ac38f072241aa385c0cf018e1a0c855840f1a721b461ca83d31a69177e067928e86bf1abc0e881d31a62347c1ba86af03a2349c2e983591a3601f40e98d310546347c06e86410c6a0c4c0d980cf00c21a0c1af821f0b0a177c2f98d2d1a96163469c90ab1a7a113c05e86d30daa1f743ef86c90e32466c694832f0b7609822efc5d306b2346c03e8d1f01ba34c40d9806105520e1452392f31a96177c97d45d3818e07840f3826b1a510d7e03086af03a2074c69883591a36349c68f80dd06be01f415186410c6a0c4c0d980cf0e261c2c3ca87dd0db61c9c368929f070a0ad452385f50ba617bc6a546d183a21abc68f80dd06b2346c03e8d2703a634c415181b300c21c4c3ca86db017a1c3c3e7871b0da2033c341863d0c6a466c69481e7065e09842f08d4b0be617bc30386090b52350485584431a79466e1ac81d11a3601f468f80dd018e099c142826d251232d21afc07d054606cc06780c70d064b34389870b0e1e1e543ee87cf0db61c9c3a780bd06be0cbc694826b04ce00dc136840f055e34f4696844f08864ac2357c6af23364b2495b52ff8d06113c22992b4a5e309b413350a7a14e088a95bc359256e356c978919aa5fb16ec6f952fb854a018406f80bd0da61b5c3ee87cf0e4e1c3c15a821f0bea173c2c291fca5e70a5c06785f30bde16142fa821f214f429c15a52b78d5e466c1ac80cf1a9e4bcc95b8297053a0a946bc8d751b2e165415f85eea56f0d646a782ff256d4be61358d74a5ef074c6be52f185fe4bc297ac7e50f971f2c31452f1a1e606cc03091a5019e031c14b829d054a38346f98e4325e2099a979d19b0d5e033c1b282f9256e0a5c14e82a51af235d46cb859525e30aec2f748319062442a964c3592592353a975c0df25854b2618282a3256f06cc030927d0dd21ef438892c6a4c7079c197924784da096a8cfc7cf0dce49f28cdc6af1ae546161ad92b6915f1a0c57c835d169d1b3e34c8dce8d5f0d6406e86af0d9e074c4578d532336378c8c2919f05f20d949038deb056e48440d980c704ce371c1509100a40f033c2f786071bcd467e8c286af0d9e22bc0e98de32422481c8cd83591aa603740d980cf00c249f493986e30dd2)))) (q (q (ReplayFast.packedGroup 6 0x1b468c880cf018e1a0c6a285011a7a1b442075191a62e4c14956835906be4a0c8af81b300c204fc0e78cf51be6390c15080bd0daa1f7c3b5932d232238ca996d317019e031c341840f07a60e54717417382e61b0c0e986c3039e4cae1e0916aa6531b0c0e786af06be064c98283592506457c0d98061017a1b4c36b87dd0f9e1afc37393272567065c98c8061196a1dec9598d22a64f06cc030931c8d87064c98b9305255a1abc1ac835f2506457c0d980611be6390c6be82a1032a065c05e8d0119a61b543bd90fb0fbe369c13686a50e321b0a6d5c26d1b554c9606780c3018e1a243418687014a02ac0118057081e10d26d5c35906be4a0c8af825b04be07946e285bb1b554c269848e08a6474ab41ac80cf018e1a0c98992c9081d4c86208840aa63f35d40ca8cf8a63b050c68f531b9a5232d469190fb248f0794923531980c2050a98bd2ad06b20d7c941915f260a06cc03092d9017a1b4c3ee86bf0d5e3706030822f046e4acc6e0531583d607a4835531386be4a0c1ac9311823e49346b6530f8b760ff2986c6991d014c2e1ac835f250635540d9806103a234a493e919706a20762984c6991c054b6614f92d8a60f0f4c6fa5305a55a0f041af928306b206cc030845308a211148df8d6d1c12080474f8e8f0dca390c0e88ceb065e365c6a58197232d4c0e07e8142a5b7103c6fd52ad8d5e033c2f7860906be4ab4955c3d71d151abe1af86af2556383496d80aea5570d7c35792ab232a38ac96dd2ad1c4d4b361a6906aa58b0a7c1978015002e060c1fa8260a5570d641af928322be1abc6f7829f0366018405e8e270dae1f3c37383590d5e355c1af81b300c24ab471586991c46074469680fd05fa0502950c6991c451abe950835f255a1abc6ca52a18d5e0d7c0578d7d25560d7c94180af0d5e0d646cb8d4f1aea0e141978b570b764a82955c35f0d5e02bc1b98d7ca543033c06386831b0e42ac2078d85072a4aaa92bd0ab1cf50cc6349833120d51b3e17c918e8d870d7c9418df306b2457c06780c700c21a0c02081e5003209741c485bb24ad1abe1be86af06be033c2f780af070a1b0c3679283240e0d648af81b300c21a0c34392c5254235b4704929521f22d3c5ab828f220e43fc1f98e8f0dca3a02950c35906be4a0c8af81b300c24a82962c35906be4a0c8af81b300c2390c950c5d9220d1b3e1af92830d9e37cc1378e410466369a367c2ad019e17bc1af928306b21b3c5ab8a47252a08a48fe46cf819e17bc1af92830ba238241378dc504663a8a361c35f019e1abc2f780af070a4a0c1ac86830d860df45dc8b5917a6094c7048d551be61a640bd817706ba380c0e892731a511b0e1af9283019e1abc2f780af240e0e141ac81b300c20df48af82b316b22f4c2f092951c851abe1af92830d0e1abc36780af0c260e1490386c304660a328dfd1bf1ce2112c7404cf59c7a074469846c38bea0d641af928322be06cc03086890d864a8467a81d1011606b49628273259a48ac69852cd86ee43e452f82b30bc235b2962c35903a20d7c94181b300c235546f98d29032e0ddc07e919706ba49ca361c061008201cc36187cf0e560ac4969826f1be533d61af928306b206cc0618061254207449628d231b4e35446608cf51b3e0cbc8cb52c584660d7a950c2331b79484636980bc8d9f484495082730d0e0d7c9568617019e17cc2cf85f506b24a0c8af81b300c239b43678ce908961b9473f52b58dca38ca950c35f255a4a0c703521186be4ab49418e070d0e0d7c956861725064a8414786e5019e17cc2cf86af0bea0d648af81b300c20a5496281d324224ad41bb8d611ac6112c15952c586be033c2f9859f06b24a0c8af81b300c239a473d844b23e14ad614a868706be4ab430b928325420a3c37285f506b2457c0d980610d060e149088377065e0acc5a78b5707e639fa950c35f255a4a0c1ac86ef070a48446b590f91c0d484696d835ea1f30ddc1978a0c8d5f0d7c06792a10bea0d641af928322be06cc03090f9015e1aba87cc35906be4a0c8af81b300c243e4357c6af240f4ba414c8df2a1f318fc1af80cf0be6167c31a8531039e137a367d2831c0e0a54357c0bd0da61f7439385d386fa0ad21afc3590366033c06380610d120d7c2e981cf0d9e17bc2fa90f90d5e354c6b98dcf1bc6484403e80dd240e0e146e58377056609b46f382670c0a371c2b28ddd065e15445a852078d5e481c36746afa1f2033c36785f30b0a0d7c1ac80c700c21abc95a8d691b2201f406e92c52606388c1bb92f303c2079c9665303819e17bc2f986830c7a18d42ef86090b523a1c85584431cf54be62ef8e9aa58b06cc05e86d70f9e1c3c063911923624b12966c26b1c054ad687c80cf0d9e17cc2c283590366031c0308683256a353c06e9189259a09ac01b81e1081e44640408d62a59b457c6aa81e722314626341844d08a2462295ad0f9019e1b3c2f985850bde06cc030868300fa4b3497092f92232113422892b4a5f3037c0708d790c12362a970c0c703c2079c97c52cd81ba01f435790f9019e1b3c2f985850bde06cc03092cd03c6446422393030bbe182474552cd81ba01f435790f9019e1b3c2f785f506be06cc03092cd26064b84881c0bd06ee440c15a5303819e17cc063844d08a24bec1bb92f303c2079c13586aaa5f7389c2cb8e14a5c3) (q (ReplayFast.packedGroup 6 0x49f26d5ce711b0a46fc224819724011abe0c98d1122c2033c1af81732252074c8b181d100961abc1ac928322be06cc06180610d0602f436a87df0de21c643b593171b5642ac95980fd03060cbc9158d7ca56734c469e9137a58a4c3a6d5ce31065e36aa688d161019e0d7c0b9912903a6458c0e89283248e3442894c04b02e60d641af928322be06cc067806122c24acc8b181cf04020a846ba8d29226e4b7c0bf86f30de21f3c3ef86e70dfe44a296fc35f25064acc8b080cf02e6458c10082a11aea1abc35592df00960d648af80c3018e01840c9931f032e33243bd80531b3e029c020841100e61afc3ee87690bc60fea959d16106be1abc0b992df00960d64941915f0366018434180bd0daa1f7c378876b2636073c10092b302fe005407e8d391a5242ac98e52b386b20d7c941915f0366018405e86d50fbe1dac02586af0d064c8c99390ab2566005407e931da61e34f2959c35906be4a0c8af81b300c202f436b87cf0dce4c740c9835906be4a0c8af81b300c202f436b87cf0dce1b4c3ee86bf25661aba993c19302e61abc1ac835f2506457c0d98d851a72065c66c877b0e2e36ba991c19306b20d7c941915f036635d4694819719921dec38b8d9ea6371b543ef876b0e321bc48af81b30d064c6c0c0817f002a4c541978e311c8642ac9878e32a63706cc06180c70d06064c98a9317263638c46be90ab032a065c7198d0119a616ec02983fb0822029a98dc683065e36ac5ba90ab0ebb1a643ae53179b2e390c87e832f04da060c009825aa62b4c246f9530b8dba02f2983c6991cf54c1619785bb0a02140c12f826118ce1a541a69314a5ef35142808d3ca1f73a7c28090f683ab39c434c8e68809705cc1af81b3019e1a0c0ea81d303a2012c8b190fb250233b485592dd232f49bc19791972523352c2278d3ca32f01848cb4ced83a2074c0b9835906be4a0c8af81b300c234e467680fd25214a069418df925ba491a8b1d163053e0a8471892dd1c85458e9418df31bf24b7496c50fb809607540e881d302e60d641af928322be06cc06780610d0602f436a87df0de21c6467690ab25ba342487d817d002603f413091631a9543ee0ea804b1a121b5c3e786e703a614c40d9817b065e4cba684c6d70f9e1b9c36987dd0dfa074c1af92831be64c2c6ba4ced9a7237e471880fd2501012e0ea81d119da458402592ff1b2d012e1af928302e6491c05d817502ee064c357835922be06cc06780c300c206540cb804b0892113c9008d3d1a12336c3bd90fb1b6609b40f2825b0e364b3e3e786e72631012e0cb80bb02ea05dc87b90fd19d6110c1f983eb04da0a247478b6304be3714025871b255b1f3c35452478d56113c7044ced83aa074c1af928322c233b48c8d2d9266133b60ea81d303a245840bb819302e61abc1ac835f2506457c0d980c3018e018434180bd0daa1b5c3ef87cf0de21c643b586e71a2236ac8558ced1b2e4bdc6c392c50b760fe412f8411011e09b40558cbc99db05d40bb819303a21abc1ac835f2506457c0d98195032e4c646768cb50ef64c6a6d5c1931b0a06540cb8d0719b21dec87d92471b5d34461ac835f2506457c0d98061017a1b5c3e786e71a524b3c93e41d582e61abc1ac835f2506457c0d980610d864b7c8c881d522c2080415080bd0da61b5c3ee87cf0dfa1b9c6888dab1a8a44a46c84dab86be4a0c0b986c306b246440ea916104020a8435792df22be06cc34185011b5642ac8808d3c9b5705cc1ac835f2506457c0d991011a7134461ac835f2506457c357817325be06cc03086c3232207548b08201054202f436a87df0e321a0c0c981771b5634447344dab82ee064c1ac835f2506457c357817325be06cc03086c3232207548b08201054202f436b87cf0dce1b543ef87190d06140495690ab1b0e06540cb8d0919b61dec6d590faa55b05d40d993191a7146461af86af02e64b7c94186c306b2457c0d980610d06073c368832f053e02f495686d50fbe1bc438c916102fa004c13091911cd23a7c855875ca32305cc8c852df819e1a0c98292c11cd24b7c92b53058bde4b743048e69088e3982956c19306be4a0c0b986c3039e1b4414f832f06b2457c0d980610d0602f436a87df0e3245849568e691d3e34466c890ab032a065c73d8d1119ca16ec87d826d04bd4ab636891918a021a6487bc68321ed45860b9835f019e4582368c6831c6238f485585011c651b0e35585011c0505ce9919317255a0d7c941868302e61b0c5ba86d103a637cc721932d0b7638ca368d19126551b0e0b99191262e06cc03086c30da2074c8cb8d308da3464498292ad06b20d7c941915f03660184368930701791b46361932701fa1b42361d191255a05d436181d3260e4ca20b9c17323224c5c98292ad06b20d7c941915f0366018499a9337017a4ccc9955337a3224c5c357835906be4a0c8af81b3019e030c36986d50fba1f7c37e86f102fe03f46988d1f03a635140ed854b0aa23504248860f1a914cd60b99191262e4c14956835906be4a0c8af81b300c205ec99380bd260e4cce0e993319be60a84721530786be4a0c1ac80cf018e1a0c0ea82010542380c2808dfb081e0e549835327a62e06cc36b87cf0dce4c9c29881d3265f4c6467a53278dae1f3c37386d30fba1bf48c88359036601840ea93270da244a60ec912924f9) (ReplayFast.packedGroup 6 0xdc0f7840d1b8a10443b78041012a33aa8b3c1730a023a049918dfb05424b040e0807d00c2459c05e932981ba361a8b3c1730a023a049918dfb0542070402580610dae1f3c373870f261a459c719532382e6140474092c1038201f4998932326514cc606f80d51c2e0a1466d532f8b16161c835532980c2021c0fa826b1bb200a401b81e1054a44642c283cd23e9459e1b582f92652459c6ec532980c2442a993c2fb1bb14c8e06481730a023a0496081c100fa01840fa826b1bb207bc1528db3263f02f4020912ea63b02242318683081e00ac95ad2b50bdd05ce98e845d02e617bc3028e9aa63b05cc743931d0be605cc1eb8e690b2e3a6a98ec1731d0e119c1eb8e68a2cf0c1c93e92f6a2c3037c06a8ccc9ba7018438783d32362374a8adc27120d51b0e1eb8e3684ab0f7472341738a02012c0b9845d0bde181473f817b8d06459a0b9c04b0d121a0c343916102e6022412a4173a2c217cc2f7817b02e6456c28081c100fa012c3448e330d8639d41b392f701fa4c7498d85651b0e22fe2a888bea63b012c1b582f90d0e185c70b8599052a376484cc1e721314c6e87a90b4a2c305cc8ad8501038201f431a863f08ce118c36184dea2b714040e0807d22b617bc98d92d122c14c6e0258e331cea37ec1b380e1088e021c0fa82671bb20afc9178e16a2b701f402580c90882118c7198e7522b637ea0b9c50100961a0c0b9845d0bde1b2c8b3c089081e00ac95a46cb88ba17bc3028e7e8d53021c135802922cd05ce02586890d061a1c0b9808908c60956205840f00561b2a0b9c173053e1aa428081c100fa018497b8e7501c2111c05e86d70f9e1c3c12a85f30b0a0f5c72e92dd1bb20c140f382248d5314040bd804b0d0e01ac354845d0bde18248b392b51bf6385c98d80d10106336c147827310514c6e70b8dfb069e1a1c0768d87070a4c4e66d828f25bf09cc87c52b58d06022498e840aa2cf1a1c043826704d603440f792de8d5301ac02586890d061a1c354808908c6102c20786cb81a20e548b3843e8d53140473a86a90be60f5c72e85971cfd1aa628082559cea119c1eb8e5c82e714040e0807d04aa4b440b986aa84ab37ec04381f504d644a40f092b482f705e40bb817b04aa1b2c6a2804b0d5238f41b5836705f20db49398d90a5b717bc91dc5f505691aa619786a91c0600a4012826a8d9748ec22e804b0d0617bc36580890816103c24392518056034291dc6870d960224341846308161a242078395087e00ac02580d122cf03ac8b35161a4821aaa365c6cb0a0209540bd817700964bdc719836b06ce0be41b692731b0d443e14a91868d971404341832f22c200a4012802b019a09ac96d425582f605e4025806100d609543548e3d06d60d9c17c830706da378c365845d0bde17cc2fa86090b0a443c71146cb80960dac17c836700c23a1c070923b0d9639ea91dce8700fa110c91d93231c0548ee743844300fa021c133922f056e388a354c07d00961a1c1978e03010e07d413392d104d6378c73d81e103de0a8c6de80410d523a1c22e93128d5301840708443223202f42c286d50be61f7c23386a5247639a212ac06b00961a0c280916104aa1b44354932d24a242ac73f510f81be0a5c85346a980d6458412a86d100960d9c280817900fa1aa436186cb8112118c06885ef0592443a361ce75088e4c9a354c25500d64584280817926361b0c22392d11ce9095603591610a0205ec0bb817900fa012c03086830782114498f932908da1174996835f1c66035401e80890816103c208838901261b3436587cf0fbe1aa436a801904aa02f2996c45d0c7a18d4928836b0be60c1c2d4532982f2140403591610782114498f868700fa05e42808451264e0224341846308161a242078395087e01ac02580d101d60f5c8878e36a64f012c0308e331cea03841b582f9060e3764991c29d24494c7e035804b0d064c6c22e91971bf6022420585ef263b121c068531b80d6012c34486830d0e4c6c044846308164b442078df3072a10fc06880eb221d4c6e03e804b1bf638cc73a808722b707d4133836701c209ac6ec826d03c2456c15b8e16a2c314040bc807d00961a1c19791610d86021c0fa826704d607840f792d11cba4ad422c93138bde034430492df81da0a4a968c08704d600dc3418463081d4ad60308e5d1cea376423380e1088e0a8c2f9922b8b0a44628b0c32f02e711441e0850100fa0184341916108da11748cb8dfb1aea0d64044840b01ba00f420891cd053205cc2f7519788ba18f431a808703ea17bc2f986050b51458628086890d061a1c894808908c6102c2078037072a10fc04583d704d60d62894c3d71ce934463078e409a1317bc96e8e150c123982676cceb0dca3a3a357d3071d010d7e71e8e3719a6140495a43599c0633246ff85010dca37ea0b9cdef0c1237fa025c04b01be03741af8d79046e3652025c35f06b2033c34181730096358485592dd2625012e025817306b20d7c941915f0366033c03086832252074c0e8916322c21abc67690ab1a12344437887df0daa465c05e4d1182fe060407e832f1a613426067835f02e6074c8b183592506457c0d98061248e342405e46afa2c244a40e881d3009605cc1ac835f2506457c0d980cf00c21a0c68886af1b5642ac948926f01fa0cbc5ba81830bc21bcc3e786e725a2))) (q (ReplayFast.packedGroup 6 0x18494f81491a594cbe043804b0d121a0c133826b04da07840f7932f08ca15243549332a65f1b5c3e7870f0da61f743938707054e01846318e151b5e0104103821f055e08741678343265d0fbe153807d037e018405e86d70f9e1c3c36987dd0d7e0f041f78dd923ea087c003807287df01f403080bd07de4b2a9accde10abe3772965c0870da61f7435f806104d607bc96543ef871a018405e86d70f9e1d6c9ac4175810e01f403080bd02e6012c141828504ce09ac136802903c205d466083ef1cb93306344868308ca152406884c901e615a21f7c6d50fbe1a9436987dd0d9201f40308daf19b201041f7417580fa018405e86d50fbe1a9436987dd0d923304020935b1bb233141c68174a6b701846d9c58d2231330636a87df0d4a1b4c3ee86c900fa01846d98cc1071a00f40bac17501214d0e153807d037e018405e86d70f9e1d6c6fd8dc726b637e42699342a6b701848d353598b1a0f0a9abc17326760d3c32086351c123a0404381f51bd64d5c8df83f309a60c4c6a590c101fa0c146cb8aef02ee49ca9abce09010e07d46f5834f0e1606fc03e93571ce2134c9918d4aa6af012c34183d907ae3a5c747935588b6157c2a453538da61f7435f91ef25494cee234933b25064d462f985991c0d4cee0258469037e4ce49a4933b269a134c9a08dc71a524d3e18292c2a69b4d2c72e8df90886465c730534b8782112c2228dfb232e39d29a4c2990546372a99dc04b267211a40df807d00c202f436b87cf0eb61c3c99d9345268f4aec99f534588d206fc03e84d32682371c9a1d3231a514d0634385ef0be6165c3548616a67f01846eb8df9010e09ac0f0821ea67711a4030933b071a4aec1e1533d9bfe157c700533b878237ec8cb9128a6731a0c2348549266b1a2431e86350bde17cc30486070b524cce2648568a64703f4182918ea44b3a7c150845300fa012c03080bd0dae1f3c37392251bc60dac17c8307260b49f46a252258542114c3b7435f8bba2e320b9c35f02e6394e34190ab1cd20f4c1eb8e5320ee3a1a0b9c35f02e603746c851679bc63a7c31e86351cd233b62d6836f8b1a2e1a0b9c17306be3a7c73d844f00fa05bc025806106de38f42c58e03054233b46f1836b05f20c1c8b2917d25ed33b60b9835f1d3e162c70182a10edf01f4025806106d6364417c81b52449162e03e804b00c2021c0fa8de304d60dac15281e105f2087438987950db602f4206c1b51b210dbe0b9835f1d3e113c03e8061037e0a9c05e86d50fbe1bc438c836f2506380c2dd832f260a0984009817c86df05cc1af8e9f089e01f40df8061054e02f436a87df0e32378c1b78e030b760cbc0f3826086df0d7c6f181731d3e113c03e81bf00c20a9c05e8503081a388c18185f706de3a1a2c3c5b920d50dbe043804b00c209ac35481e108b244642c68e688607021c15380bd0dae1f3c38786d30fba1c9c63382b523e20dbc136826903c2446410e858b0b0e0c0a206c0870daa1f7c35286d30fba1b241af807d00c20a14133826b19ca09b40f0803d07df4cc404883ef02eb05d400c435f82e6012c8b3876f081a33b499180dd01aa03841af86a3015d4c8e3b7817322ce10346768e430542022496081c100fa018434180bd0da61f743649323015e383436883d71c6e4ccc1af532184e64c82991c173258201f40e0876f22ce10346768e430542018405e86d70f9e1b9c36987dd0dfa012c4ed933b1c6e0dac17c8307237b49f46a04ced838201f499191bd0d324b0414f8061017a1b4c3ee86c90d0642ac7388e2b07ae02243418ced1d1e4cce139845726434c8499851bd8d3246f2991c0d501c21a64676440da2ce012c2068dd381ba037c07093350d47276c6c5440d8ede05cc2068e4305421a0c8b390ab2582070403e8061017a1b5c3e793390d461c3c150808900961a0c29983d7266641dc22b93230816103c01580d11ba612142ee85d718711a8e7218e311bae1a8c70a533982e64b0403e81c10ede103472182a100c202f436b87cf0e1e1b4c3ee86fd0d06459c855804b13b64ce499dc6832156012c29983d71c620d9c1b681df1b094ce69998e6093b7022434189daa6670a8402580611bba38dc0f3858d06d60be4112440d82e6459c3b781c100fa0cbc34c840ca647115c0bd5251872a03ac21f440d881a03540708cec881b37ac0f3829f0d0642ac04492c100c202f436a87df0e32096c8de8e2b233609cc1ca8ceb084e10328dec683215639c4044804b07ae3a3c4edc45701e64944207476f8d06459c855804b0c6a18fc3b789db250637cc1b5830709bd276e8de81730ede390c8b3808900964ccc13389db0e160a6c1528367056e372a4edc683011209ac01b840d0822103c22b826704da18d4855863d0b5a4b040e0807d00c21a1c05e86d30fba1b243bc933126460a1405186150a664cdc4ed847b1bba163473053378ba2175c8e2817713b1390e1008e42a37b1dbc3419167215605cc96081c100fa01847048dc71be60a9499991bd0e1e0a94025836b05f2489a99ad1610dca386a8cdd19b1ce11dbe8b3817326661dbc94192aea667022402580d301be0354070835904d600a406884571c360a1466f476f82e60d3c38591672582070403e8061017a1b4c3ee86c90d321dba998c03d01294c8e66f83d719b11dbe044807d0d063824133826b04da) (q (ReplayFast.packedGroup 6 0xf040ba81eb02e601f4025806119da390c22983d7271247143ad87cf0dae02f40da81710d46361a0b8c1eb078205d46768e4308a601f402583d7271201840b991c50eb61f3c36b80bd02e205e40da87570fba1b240b7868907d24dac9b4808b007a024c1f881ad13214716341804b0a9247141c4838d04be4e36341938b8112103a9c4c2a1054a1c2c6e38ddd010e03cc9acd0f501a1471622986830096152403083c307b216349ac517d8bea175c5b1417583d605cc2328469238a38c48d0804b03d605cc23291c51c620dac17c84691c86110403e80611b0a06d40ba9283060e37e48be8d3882eb05cc23291c503d638c46c281b500960dac17c84691c861184220807d00c2375c1528175017a45b491351c583d605cc234845b07ae38dc8d0804b03d605cc22d83d71c6e0dac17c84691c86110403e80611b1606d48e29283060e37fc6a0917d854245f28e2c3d702e6116c0f58d8b036a11a47218461088201f40308ddd054a16340ba911903ce37fa5c4cb630bae2e325b1d1c517112d8614d82a51b95264e34486870116105421d8b630bba2d820f5c1730096190431a834f03d6034c06e80df01aa03846bc9369065e32f4041899327064e049008d871b0a35cc03784d326060c4c68f8d97270f0c149c2c5bb15dd4e0e22d84651cc1264e0f580dd01aa038465e808301be35e49b4832f01a6012c4c9938126d61b946c5538180da03424c9c17308c2264a9b5c3c10c7a18d467685ad1b0e365c6b985bb06dd0fbe73a8e8f0b760fba9b4cd75050a32f299bccdf050a37fa745ce09050a33aa676c63d0c6a4daa4c9c1eb01c2035406f817308b611a49ab8e751c36337c1428dff065e16ec1f780df01c2386c463c2371d1507a637887190ed607a21f7c3c10c7a18d46768ddc83d705cc025868307de0cbc0f583e9011242ac230840b0a92231c9c0899326fa36ac9b493790bc243da6d5c68708da11249b690f693270224341817308c2103c1ca90ab1c8e012c2a4802b049a05bc344868713264c0c70a83dd2402022c139828f1b0a06b40cb8942932702243418461081642ac1f4816f0d1218f431a90f70b5a11249008e610116120c6d581ad266e264a9c0c8c702e607ac22283eaa6db4db42f743eb81121a0c230840f072a012c1f58548a6ff157c727c3d907a6393a463c68302e6012c0f584610a92022420783950816104485583ef053e06fc03e8061017a1b4c3ee86c9118e391c021937d1c2a0f74900827301294df60448683081e0e54015840b0d0e276c06880eb211d4dee1f08e64918f0f5c1f5c3d907a6393c2af8e4a83d70fbc19781bf02e601f402580610d0607ac22085490a96316c1f58e5d00de134c69e80fd02861b8c37387dd0f9e1bf4379817d1b0e077c0cb837719b6385c0418cc087d705cc1f781eb18b61a0c02584410a920cbc227844307d60fcc5b188c711964dec9b48e8f090a03429b4cd0905524da29bdc8cb118e012c220834f0c8218d49bd9303237e4d9c6f584d3060a0c4c577537b869e190431a937909a60c4c860838516ad4de61a78e151b0a0e149bbc37716ad4da634385ef0be6120c73085970c2d4c0e31e86350bde17cc660936898b71a0c02584410a92112c12f41eb87de0a7c0df817300fa018405e86d50dae1f7c3e786f10e321dac37381eb18b607a472e84d3260634f262dc1eb07de0a7c03e81bf00c202f436b87cf0dce05cc62993751cda4d7c62d93231cba134c69e4e6da5ba17cc2cc8e6ca6eb01849819366a6e74b742f786071cd9316e34181730096314c2a4854b07de0a7c03e81bf00c202f436b87cf0e1e1b9c36a87df0e321b4c3ee8779065e0d3c298935f03ce09841f8932326ce316c9b785e90bea42449b88483070a2d2c1ad910aa6e347846a0536f80c248aa9b3ce7109a6352a991c1bf00fa4c8a62dcc5300c202f436987dd0ef20d3c02586410c6a316c8948e7100de134c66083131a960c1444051298bde182473cc6071d15316e341804b18a615242a590910bea0f842f78e97099239c2629c46508d239c20f5c3ef053e01f40df8061017a1b543ef876b0e321bc40b9804b0d064d9c0f481eb0a92097e1ec83d71cf2157c73a41eb87de0a7c03e81bf00c202f436a87df0de21c643b5936703d205cc22d912883d30cbc14f81bf00fa140c96285bb07f20984465825f0822004c0f281eb03d209b434a817d03260d34047906b18a6316c02a80aca6db17cc2cc8616a6cf4d9c74086cb22514dae2f785f326d3181c2d4536787de0a7c03e81bf00c202f436b87cf0eb61b543ef87190de205cc96283d726c54d962af83d91d2d4d8e02580610d064d5c2a483c307b216142f98e8f0abe3a5a9abc45b08d23a3a1f7c17326ae0fba9b0d27f01294d5e34184610112103c01b826b265f11841f4932f0d550fbe0df817300964cec9ab83ef08a646fc227924700de134c04381f52522484c1828d8725aa330470b43efa6ae0a9c0df817300fa018405e86d70f9e1b9c1f7928324824cf66fc84d3260634a2920d28324824cbe02586830a920f641eb933ca4834a0c22d924087df4d5c153807d037e018405e86d70f9e1b9c0b9934302ea0fbc9af932f1cba134c9918d3ca65f05cc0df82a700fa018405e86d70f9e1b9c9af8503265d4d7e0308dd709a64c0c693532f854e018499780bca6bb) (ReplayFast.packedGroup 6 0x3a1c70180f31c7537060df807d00c202f436a87df0ed61c6437881710d063a3c9a990f701e60cbc0f392c507ee22ec0c0825b0822023c0c9826d015633aa2c4c70b02e2012c341863d0c6a16b40ea85890b1a244c6118b73065e1a642e88e031c9630922c4c6d50fbe1c6437881bf02e201f43418e9f18d24d4c19781e70302060c12d8b730d2e040c080834d0b1241aa1c7c17b071e1c2c6e081d508b239e674386991d1d370631e8635078216b493181bf00fa018405e86d70f9e1c3c06481710d0637042c68b73065e0d7434c8e03236608926e0c1bf00fa018405e86d50fbe1c6437881710d063a7c6348e8f26a6115c986832f03ce2dd40c0818304b616f434b810302024b321c7c1bf02f601f4030846308ba119c73a8ddd1cc20e3415180bd0dae1f3c3ad83c30663161473c85ea82f70cc41c78441088a1124221817b21ed0e3e1c7833100fa0184999817b0e160f5c6e0533388ca4a3a954c75916c31f7c3b5438f8662012c1c784450892110c99c90f6871f0cc4236804b0d121a0c1c7854926721c2c9998b609c77021c0684b6187ae375c9918d39099a4dea398c08908150e3e198846508d21c2c1c783d71bad0e3e03e81bf00c202f436a87df0ed61c6436987dd0d92118423280c902e20f5c6298e5d0e620fec1fb85bb00122d82198c17100fa018434183d706623a441c78e3d1c6207048558e3325521c2c72180bd0daa1b5c3ef87cf0ed61b9c9ca801507c238ec26881431a614aa62f786071c813a4634184470886444a1c7c33107ae0e3c38581d524c61a0c855807d037e018405e86d50fbe1dac0b8939b1d224aa40ba539b80de01f40df8061017a1b5c3e7870f0712005c1e6858527330bec1124e918daa1f7c3b5817100fa3a449a9438f80961a0c67685ef0be601bc85586070b0a392c1c78de7037e05c403e804b00c21a0c15180bd0daa1f7c3b58e7f1c0e0fdc20a832f19d222ec07580d0871f0e3c6f34e4b810e099c1c8c2c101a10e3e00b81bf00fa0184151911886630f5c0b8807d00c21a0c06484411c9638f46308e31038242ac2338e330e16390c05e86d30daa1f743ef86c90de21dac9ca8009002a0e3c1c8818302fe0d049cc83311be54e66142826719a609b420a8094a72b4c3c1fb8df3082a0a1466952a9a61e4c1a748c6991cf6380c1fb8285082a3392725c3d700c205c4725844100fa06fc38580bd21e2075493183e108824c8c34c8d4509a23a42878c6d50fbe1c6437881bf00fa43dc9a992c521e1498e6f186991bd543c636a87df0ed61bc40df8441018a03240b8807d21ee4d4c1fb832f0822104c20a81811cb233ac0c98057014d392e0df8441019201f423184671cba375c15180bd0da61b543ee87df0d921bc438c876b0e620fdc00492c516c337e4142826719b209b404a473185460314064807d0822104c20a8e4719b20a1402b8df924c602a20f5cdc7050a33120bac46d0d1215940b886831d3e365c9a98551255105ce66982851be505c6025817303d605c406980dd01aa03846be8cbd0106362c22d935882e3012c39890f10e622d84941817102ea07ac3418e311c1a42ac96e920724de392a398cb610e6205c43418173009605d42a48071272a0dac18393990abe05aa9ccc689266639829cac2a902ea05c45b087311a12012c34181730a924df40f5926f27294cd637e81de96c32d84976c04b0c8218d4871836a96c32d842e6817103d61a0c71892ed215649ba5b0c68302e6012c0ba854903d6390c99a8b61272f012c8784b6182e607ac0ba86830096152499a81710a9601f46e78e311c1a35f485584d32682490c0da8e331a6237cc72583f301fa079c98c86e30dd21f743de86fd0e3a076c0bb82608e6307ac0ba81730d06012c2a4817116c24e4c7218449250611b403e86890e620dac17c8307272248f62b484c91bf234e4150923ca72b458c7255393809618d431f92dd1c620dac183936b89e2136a5b0c46d02e6012c0ba81eb16c2390c22490a725d94cb617f918ea5db1c2c72550a78d06152434486410c6a0dac2b484cd061d392e0b8817303d601f40308dc19c62134c69880fd037a44aa5b0c46d02e205d40b9868702f62d842f785f30c2e165c97d82971bad2d860b9817502f611b40b887310ec3012c030868706ce0dac2f785f306da0be42fa86170b0a165c97d90a71bad1cc60b8817303d64bb20bdc46d0d06012c2a48689266633b20b8c1730d06012c0ba854903d605c41eb817b0e6202bc1ec8dc08e630f043418173009615240f586350d0e18fc2f785f30b32185c2af84db265a39020bdc3d702e205d40f5817300fa01840bd8e4308a647145b0875b0f9e1b5c05e81b5234235f20bdc3d702e20f043418173009605d42a487610e62112c1e9825f0112103c1ca85ef02f6392a3b0c63d0c6a17bc2f985a90c0a377414b8e1a8e630f5c0b883c102e61a0c02581750a9207ac030863d0c6a0f646e083670bde17cc1b685f50b0a16a4302936b1c360f0c3b082b50ea61cc29b5c389071a4e3473a4dc19c6e157c71d417187821a0c0b9804b02ea15240f5807d00c205c49be83d726d6390c8df938905424e446e080bca72305bc0da91fb1afa4e3e183836a9b831b4c3ee86bf1b814e2694186830a9218d431f8dff1be6157c1b5830709b54dae34485ef0c121d5e278856882e3))))) (q (q (q (ReplayFast.packedGroup 6 0x1f48538e5308b611849ab913b1ce92456234845d1d0d0e3e0ba817b250605c403e804b00c20e3c8c880bd0daa1f7c3b58915183337cc71b8e4313b644ec719491580fa018405e86d50fbe1c64378817502e21a0c6d7832f16ea0f4c0c181810d321a5c72c8013020604046348e8f20ee096c986834d0b7a41aa1c7c07d0d06118c22e8e751c6e319448a8dfe82eb05ec025817503ab06fc9c84175983211b40bd928300fa012c344868302ea0d3c1b582f9060e0f5c0ea929104020e3c91e8548871f01f40308e03071e0a848bc529180961a0c96e8e69272615220eac3d702ea05ec025836b060e0be41b3836d069e3064236928302e21a24341853103aa159472192dd0bde361498d8e6d8aa224420bacc1902f601b40b8807d0096018434183d722c602f436b87cf0dce05d47368d351c8638f471890ab198234447194d35a50601b40b8804b0d0631542a4937526fa31841978b75117616ec6608e5c98c3018499e4c558d0639a47018e9f21560cbc62a8e7a82eb01f40308c1902f60f5c8b180bd0daa1f7c3b5928302e21a0c948817518c237cc7218e31215634d4719529198324dcc0bd4e5382e201f474f8e031ca644ec73d41758a621a640ba48f7882a23da60cc17b250601f4025806118320d3c1b3836b27220db417c830707ae4a4410081d522720a8405e86d70f9e1b9c1c78465233f49f469c438f80c24c120eac07d00c20e3c15080bd0da61b5c3ee87cf0dfa1b9c93e81d4871f01841c78d29233e1c02948c06108d2119c7348d391b0a154493e9225a4e2077a89dc38d261d43c69128e0283ab075468f4c1987ae30640df858b08ca38c260cc3d702f64a0c60c919102e201f40308683017a1b543ef876b21e231846f98e311c8642ac2328e331c7a34d62dd93951a6a2dd2878c17b250630648c8807d00c202f41eb846d02e21a0c34390f10d3244e41978b750b7617442ee8b7716e618442cd8e6908c2397289cce0308ca37e2853d2832482380a6d7c69926a530660bd928302e201f4030868308d2118c233858b07ae38c46318df91cd2397448ac32f053e2dd405e85bd0d2e1b543ef86f10e3206040c1801302060404966825a8b1706fc0e08e3c82f7012c320863502f60dac187858b0bc711042f1891519da134c6d7491584024b04229844f23c2276c8df84d31cf5178e220846d088a429c748458b82f6012c87a81710d06178c2c589151bba03cc4ed923901a237641008087123216ec6e349158b16178c0bd804b21ea18d4320836b061e05c4341863d1832080489c81b5081a362c26980f31b0a16b4068858d122944e60bd85e318324ccc1004c198096290c1b3458b8bc605ec025836702e21a24341846d214e15942c58d731bc6154460b8911263617bc60c85d10401162e206804b06ce0d3c2c58e4314870b142f745e38bc6290c0da840d08b6362a521c5e302f6290c100807d227644e46ee84591bad44e6025836b05f244e23b7c0610edd44ee2f1817b14860804064804b06ce44ec6ee89db1bb20e3497e82a12522371a89dca4302f64af410045e3819205ec02590f507ae178c0da840d198236122f1c3d708da05ec52182010c6a1904025836706d60c3c1b6817100fa018434486832666375c6b984d30aca378c2a88c1703be178c89d533380960dac17c807d2273018415280bd0da61b5c3ee87cf0d7e1c3c3b7c073000e08722c5c2a500fa018405e86d70f9e1c3c953804b06ce0db489c876f0b16380a953c04b06d60be4030821d2216078c953513980fa01841529138a5fb05ec6b9804b1486080406280c921ea05c403e8061017a44fc36a81970fbe33143b58285261e371a95ec04b02f60dac17c807d00c20a942c6926294870324025817b06d60be41b3807d00c211a422e840d148637741989263053a37fc948c2b704cd498e95e80bc948705ec234845d0d12159423380c900960d9c0b8868307ae39a46c2855116de305c15b82671486094c6fc440d8382103292bc29d22150e3e6ba81d58aa2077a0bdc17b03aa38dc079817100961a0c1c792391c86244c718806f215646ce7198e6581a23446341808725fa2462489ce431b9e1a0c31e8635078216342d68913122a03421c7c17b03aa38dc6e781710d0618f431a845908ba38c42d68e430b1a308c2e88d11184907560bd817100961a0c3208635037e0e3c22081d50a924ce42a591b31c8e42ac2698313252246147329213060a17845944e65a6ea1b8c6cb87dd2669391e3418441009615248df8e6120ee157c72383df1cc946ce3418441009615241e08453237e3a3c6e0d07726fd07563418daf25823a7c229844f24ae07526d7c4410d0633b42f790ab0c123a1c2268e74871f06fc0bd807d009601841c78dc126721c2c05e86d70f9e1d6c37391b3238a4d7c1c7817b1b8206fc03e8061009605c499c870b017a1b5c3e7875b0dce46cc8e286d30fba1bf435f86830a92152c3208635264636bc26983131a3e46140ef4daf9b0a076c8f78193032e36bc3bd8cd8a3671a0c02585491d1e4d949ba4dc182e21a0c31e86350192116c232846908c24d5c9c18ddd1cea16b42c68c2316e616ec1ab85d126862ed46128589857e099a1c7c17b071e44a493181bf00fa01840bd838f22521c2c05e81710d0616241e090ab1b8246cc197875d16e946ce037804b0d32) (q (ReplayFast.packedGroup 6 0x604009819304b609b4139826f0f9733148ed8d9a8ec31b5c3e7870f0da61f74393845d00c2442c8d882f90b0a17a42fa8605056a4614720457f82ea04040b886830c8218d471b832f06160e048c28b4e84ab0f0412a845d232e493c7034255820604046ee8dff1c6e0a8c043826b04ce06fc0eac1e104da1f2a081c175020609548d0410382ea05c403e80611c1a06fc12a8e2b054e02f436a86d70fbe1f3c37887190ed61b9c0ea8e1502f6040c94191371bdd040e7068e2b037e040c6e541d582ea38340df807d00c2095471582a7017a1b5c3e7875b0daa1f7c3b581011c36012c341857f250607541ec8e5326aa387a2bfce2b1c36458c22d91c484ab05d40808e1b08ba17bc3028e26820305d40b886830c8218d42368101088202ec222844908863a4487b8dab0ec2095485584d31c6637642bf933a84ab111422184410d063974044840f072a09522bfc3131a7a0706197830515cd05ee3419192820305d408091a108da05d434381010c2a0f5c0b8807d00c21a0c0bd81c12506464469a81bf017a1b5c3e786e70afe17dc34c8b7718aa0cbc630457f82020704941919100fa01840b883d708da05d4343861502f634d40df80bd0daa1f7c3b587190de205bc341857e838305ec23681750d0e040430a83d702e2070487881bf037a2dc42c550f182021c2c0bd846d02ea1a1c30a83d702e201f403090f11c86373c69a85f722f2021c2c291f1223209b493350f182021c2c03e8061017a1b4c3ee872702f611b40ba86870c2a05c434190f10bee2ddc887c357056943c6080870b02e20f5c23681750d0e18540bd81c11bd60f8474bce9709a24c8c6a54d358d06390c7188df30bee42ac8784c638d32378a3e5c07d00c202f436b87cf0e1e05c4883821d05f246122bfd0f71c124a549628b7708ea0fda0e0c63d0c6a39c42d6917882f711b40ba8687020218541eb817100fa01847068e151c5634d40df82a7010e07d405e8dcb0dae1f3c3738103a542134c9ae410187ae11b40ba807d02de012c080836b05f2040c0bd928322520c1c234846722ca34e48878df882f705d4081804b02f61d8492182972682375a0bdc04b06d60be403e806108d2119c6eb8e69052e070491780bd244637e2081c04b1c2a119c9a092dd0ec205ec6f7410187ae11b40ba817100fa018434187cb0afe4a0c894920708d2118c233858b18c639747348e311bf202f419786d516ea1f7c2de86970de21c640c18013020604048ad825a8aff0f5c2bf81bf037a162c7188b7189a634c22bfc3d70f9646cc0ba807d009615fc7188dcf26820a5c6f981e726de17ca2bfc46d07ae1f2c2e6817502e201f403086830d0e0a6405e86d50fbe1bc438c91bd0c2e48f41978b7503060f74009825b04de49045b985710cc6163c3d687f10f4215fc5b852418b2e4dbc6eb523d82ea11b434391bd0c2e01f403083d70f960a6405e86d70f9e1c3c8d9923d1bf201bc2cb83dd079a0e4c6fa523d80964d049a351bd87ae1f2c2f791b382e201f403080c908d2119c2c58dd71c620a8c05e86d30dae1f743e787270e1e46cc2c285eb0bea47c415a826d230a099c17c910b1bf146ce6eb806123624cfa3e5c5cd02ea05c403e804b00c21a0c7068e1518be06fc85584672682385c96e8def250a372c9a481e716ea4dbc05e85bd16e61b5433187df0b1e1bc43d781830fca040c08087caa33f174461151798bee24528b1ce0d254238aa894c68726d943c671985bb185134d634192851c562dd448cc5d116ed24563418c290bba30920eace0d0d3238aa0bdc29d1b9505d60b8804b0d060aa40bd806d250605d422081d5122a4a0468492c11a6a390c227825f01e603442f089189a6b4b040b8804b0d0631541978e471176330248ac1d508820f04225845104be276c91c91be84bf1a0c7438e7526fa15220eac4410d06111422484431d2243dc2a492dd26fa39720bac17b009607540ba817b250601b4154817100fa05bc02580610d121a0c12f891506ce0dac1b682f9060e43c4684820122520a8405e86d70f9e1b9c69a80f313b603440418919035a16ec4098d87032e336a894c04b1bfe35d469480f301fa03449398083032e3322878c07d00c2306463282a1017a1b5c3e786e71a6a11648cf4d3580c246f248ac25f02ea05ec941806d055205c403e804b00c2429c6849163017a1b5c3e786e7225234d448a90f0a25338dc72180f313b646ca48ac683122943c69168e08a14f4e0c1c78c6518d236be34c8c5498d338dc22c8e3098cb0e3c74784591ce130666ff84591bf10e3e22e84671cc1097e0ba817b250601f402583c104be0d3c1b582f9060e0e3c894820118ca03f463490f127120a848c7438f84be05ec025836b060e05d4941817100fa01841c7820118d243c422d84611bfe39d41508c1898d30f0431a863f0a62137a632c25f02f6012c1b5830702ea4a0c0b8807d00c2350469489db054234f460cc0bd22762d8436a438f878218d431f924884bf05d40bd928302e201f402580610d060e3c8949191017a1b5436b87df0f9e1dac3ad8c1918ca394c2a4937d2482097c1c6913b26c5319603e806102f64a0c0ba838f2252464405e806d02e2012c3418daf122b0cbc45d869901a203cc747438f82ea05ec941807d00c20e3c48a9191017a1b543ef876b02ea24540bd928302e2) (ReplayFast.packedGroup 6 0x38405d80df01aa040c068868316ea190431e863508b216b45b985dd017237aa0bac0ab01be03746bc80ab01aa03749b441038d06386c71b8e8f266e0cbc34c8b751d0e16ec73a846104bd02ee02580bb08ba48e405580e101be040c706832f02e21a0c0699161010622e406840bb8156038406a80df02e2386c71b9337065e231c71b86830c8218d46ee80b986160bec57340ab82ea4e5c055817502e21a0c0ea80b904aa02ec1978b750bc20e146cb810186ee2d3a05dc0ab01724b04080868324de390c71e90ab08a6391a05cc1d501561104025876b017201b496e931d017638c42258e32817711042f7804b263a05c4341832f0d962dd445d83ed01a2121c5af40b98ed6075405580b9017601841f587cb2512373c71e8e3109a634c407e93190dc61ba43ee87bd0d7e1c4403991b10086161463147cb82e205d42bfd1d907021aa21f5c76b0afe0754055844100961a0c225845107d638f47198dc10a910fae0558451089604040ba8171065e1f2c1f58c5a8f97093434186871cf61b941478ce504e6284a3b5c1d501561104080817502e21a0c32086351c6e44a41978ddd0ed639848558e75089a4dc48f0830506262b9a3b5c0ab0202112c2288e7507d63a1a2bfc0ab088204040ba804b1c3615fc684931d0896385a2bfc1751c1a02ac0b886410c6a15fc70a817b089a388c269838506261aa68c288ae8aff02ac08081750896114470b83eb1c450756055810102ea05c434186410c6a075496082550716114c2279247010e07d41c78e47070a4bfc85584d3062638cc1fdc377115d0e3e34191128717190431a8e431c12021c0fa83851b2e0ddc18588ae84ab465471541d5815605d4025817f1be6075435583e9089a4cec70141d588a24d2c9978e0282ff110496893412699040e70d86a91bdd02ae0558175272d02ae081810102ea05c403e80610d0615fc0ea9283240e02f436a87df0de21c643b58255071624641c78e371c8638c48558e331a2216ec98783fb002a005c208817f04ba064c136827319a603b4055438fa14e481c2bf807d0d060cbc5ba88bb030606041c7801301f603f40c9825b04da09cc13792010f964acc34c85bb18aa134c72e491987160954080857f00fa0184081817503aa4a0c90380bd0daa1f7c3b586d30fba1b240b88683123238dc721913b1c66022437284572642334a48cc38b04aa04042bf807d00c2040c0ba81d52506481c05e86d70f9e1d6c36a87df0e321bc40b88683065e2dd445d81830302005400980fb0326096c136827304de0e3c3e585dd07851f2e68c8ceb1b8a01643e5438f8d062dd4343861512323a3a1c5c2550afe01f4030810302ea07549419207017a1b4c3ee872702e238246f992070d060e041b9920d176d0956080857f00fa0184081817503aa4a0c90380bd0daa1f7c38c86f104aa0e2c71b845d0be61664720438b80da04040ba817100fa012c341832f1176060c0c0801301f6064c12d826d04e609bc1c5845d0be603442cc80ed19d10e2e6868cdf1b6e44a402c80c5014909569418dff08ba4d420eac1010afe05c403e80610d06095438580bd0da61b5436b87dd0fbe1f3c35f86f10ed61c3c0ea838f18c238dc7188dcf1c8642ac71991b1261e16141c58c63a10238ba630c57f00fa05c41978183184b00145bbc06100e50e3e0ea810102ea012c1c78e3718d21aa46f9438f83aa15fc03e806104aa1c2c05e86d70f9e1b9c1c78deb26be318a1c7c1d5020215fc03e806104aa1c2c05e86d30fba1c9c081817502e22ddc612838f0b0a318434185dd0bae443c5ba4c619ce2420472c83df1d2d30960ea825502e2382435583e9268636ba5bbc6871bfe1854747838f0b0a175c48a438f810e02f436987dd0e4e498c88c82f903c24614134826d055d0756080857f00fa018412a870b017a1b5c3e7870f0daa1f7c38c86f1020605d40b883c1071e07545bb832f1b9e4adc7214b778c6a18f42d6817100fa1a0c5ba88bb030606045b9801301f6064c2ee825b1a32466c136827300b633ac3e5c0ed0149075631a82550c7a0f042d6870b0afe040c0b8807d00c21a0c0ea8dcf1be6390c043858d184644640f085d10ec309a413691f083ab09542bf807d00c21c2c05e81d52596371a0eac17102ea040412a838f0c6a18f41e085ad0afe01f4030870b017a1b5c3e7870f0096075435483c10d063824913858d06ba2dca0eac17102ea040412a838f0afe01f4030870b017a1b543ef876b0206032422d876104d6075413347619c1248b4729438f8c6a18f41e085ad0d061a1c6ee86151d1e16348cf8c2484ab04042bf817500fa09541c7876125d22ddc3e58dcf03ce4dbc2f486051c811f2e03e8061017a1b543ef87190de204041c7810302e21a0c19788bb03060604009819304b609b4139826f0f961c8603080bd0dae1f3c38786d30fba1c9c885936f06b61c825bbc1010afe01f403081750ec24ba405e86d70f9e1c3c36987dd0e4e09541c7810302e2377471b81e722164dbc17c85e9230a48ea3b0c1010afe09541c7817500961d847188b71a68237ca3b0c57f04aa040c0b8807d00c2190431a8299017a1b4c3ee87270ec217d415a830b23091d86080838f0bdd15fe0df81b51af9095612a857f02ea4ba4081817100fa018434180bd0daa1f7c37887190ec2373c19788bb0306))) (q (ReplayFast.packedGroup 6 0x2d405580bb0be616646b540bb878202ac31e86350be617bc2d4860524d902d605c80ab0096018434180c908821174234846707d602c405d81910066041c135840b016a39746838081007e1a9a05ac0c90d06012c05d81910066442422e80cd016a1b2c2cc92aa88174ba49038dee816b0324341804b017202ec0c8803304d6041c07b9109015611a4058845d07d611040309349016a01fc05e86d30fba1afc1eb83eb1bba485c68640bb815611742339260817302ac08f804b0d0602e405d8d5b1c8602140c88035081616ec71990ab081e38c422b86c2881702cc05dc0b900961a24341868701761f2c94183ed10561aac23680890816103c92893808f9702ec055804b0d061f2c48b80892156103c6b080350321245e3e580b90176012c1f6891696e701846a58e091bd639c40e1830503ce22e437487bd0e2208942c283cc92331a0c042804b032203dc88480ab023e0184040844f0b76371c694830502821ba43de86d9017a03746ba49178156012c6b08d6d0d5601bc0438171998205c23e5c0bb0156012c34187cb0112103c01a839510724ac23e5c0bb0d06012c3e58549078202e438586350c7e245c884936a922f0f048df80ab00c235b46a98d630d5616341c68283078635443af81e30f2a1c4c10f47cb817202ec025833107db1a2434183ec8d5702ac98840bb8156047c025868301761aac94187cb18ca30642dd89191cba116473a47cb819a02e4941882b22121a0c064804b032200cc365863d0c6a0f043e548af9a5249cc6ba482b8156047c0258d651ada276c92646ab815602ec41580b1019202e408f804b0d061c2c3558c65115e44240c8803301ee09ac60c85bb122e246685589db1cc1245e46383eb08b23972457cd6508b23582415c0c90156047c025868308b64d5c2308d651cea06442dd803304d637fa355c0b90176012c35589db1cf11aae05580b101721c2c064811f00961a0c3559109032200cc07b826b118e03749848d970b76361a355c441019202ac08f8d6d1aa6358c9268081050a09ac65c81e101aa4d6a05dc0cd019202e4055804b0d0618f431a83d7017602c4355928325b222bc884819100661b2c41590ab0f9520ae94180ab08da047c235859b26123a8c2dd838f8d320e3a355c0ab07ae02ec05880b90e161aaa05dc0cd019202ac08f804b18a6330423080bb0b763972355c0e10882032402580610d0622bc8848191006603dc13588c707d242ac3558dd71a7201fc182882a918f1104055811f00c202d403f80bd0dae1f3c37388b90b7637643ae8d3c917301846a5875d1bd502d622080c900c202d46e38d2901020c1405e916f243d22be0708441019202ac08f80610d0635846b690ab249a358c141828504ce02046a88cb904da02f40208415239602523e5c2370b451de60e18d4b1a7a1dae2dd8d288ebb0c140a046a39c1216346e34331815635b40b8c6991ad102e6055804b0d121a0c0818171020602ac02586890d060cc435183310172040c05586df0eba17bc02582c727011d7619885ef0c0e02e4055804b0c8218d4676806f216a1aa418991091ad51b7e34486830d0e02140418089197210ec47b8d628663040c05586350c7e11a4233833107ae359488484de866302ac23480b108ce1104064810307d6018405d807f053e02f436987dd0d7e0cc2365c6410c6a0c3411641758546371a05cc1030156012c3448683017205c66ad8e37010a44c40c88027020e05d4233928e8173040c1f580ab00961a24341817101721a8e6b283ed810a44c40c88027020e05d60ba80d08173040c1f581710156012c344868307ae02e496e8d61010a44c40c89381020e05d205cc10307d605c42f78607015602e40428d6a81731a0c08183eb02e233b4855806f07ae17bc30380b9053e01fc055804b00c24c0c0588e91017a1b4c3ee87791cfe181c2fa810307d61734055811f07e2424474d855125710fae06e80e11b1505c605584690162119c22080c901720a7c03f81030096018434180bd0da61b5c3ee87cf0d7e1b9c19883d71aca44240c881711a810cc6055804b00c21a0c6b08191020e454c683417181ee050a05cc1030156012c344868301724a0c6ff8d55010a44c40c8810702e24e040bac0eb036105c60558d55010a119c1eb80ba8207117491c40b38156012c3418d5b1be6021405940b9809602e467685f30bde01bc2cb8e4b1c0d02e60b880ab0192118c2348467017202ec05a80b10546040a0b8c0d501c24cda081c0810882018405e86d70f9e1d6c1eb8331233902ee055804b0d0635840598df8817302ac02586831aa602cc6e340b58156012c3418d631bf602ce8cc81908163070c0e38d45221235a2055c04b0156034c06f80e1017202c48b08e1b0106468422e9358816302e405580e101aa037405a80b10166034c0b8807d00960184351836b1b16361c65e82f901060a1487a80d11aea116422e8d85040244ec3b687cf0dce1c3c9538d73060e49f468f40b98156037c06e8d7901721b7c02581710156037c06a80e10176040c05c89db02ea034c341832f16ea22ec9c0845b0eba02ec89080b982ea012c0b880ab01be035407080bb0206034c34180b919a6390c04186e51c6616ec48b91d304bf373c72186830c7a18d42d68e3103ab163461140b98d06012c05580d302e205d419788bb1172) (q (ReplayFast.packedGroup 6 0x1b643de8793088237ec6aa8dff1c0635d428085510a75012e02580b3016a09441b3836b06da0be418380ab017247ec05d846107d902ae059804b06ce0e1c12b80b304a2012c1b5830705f20d9c1b6928307da02ac05d84690401095e059825100960dac18391fb0169094697680b2815702d4055811f243a16ec91840bb8d060214025819101ee44c40c99109016a02ec93981c51b2102ee68f81bb1a8902de2348cec816b02cc02580b5016e02ec39080ae817702cc05a80bb016e012c1b5830705f20d9c1b6928301121a0c128913103220e2c1f6819301ee118c45782a10401094602580b513b61a0c85580ab24c102ee0258dd2816f02d405b80b30176468205bc683215602cc055804b0c8218d41b589db061e442493040b5816602ac08f804b0d0602d4941836706d60db417c830704a20fac99480b7010a44c40c887cb032603dc08188af0b760802128c0b3016a012c1b5830725060cc4128804b016649dc1b542518166012c1b380ab023e1aac6aa829504ae09446ab840f0bde4c6c15f8828881f18d431f924a866302cc05a804b06ce0cc41c3838b8d060214025819101ee44c40c980b3223e0dac18382f906ce0db4941806d00c20fb445780c5088201fc89f80bd19e200fc1c54331816602d4025836b060e0be494180ab1ac61aac8af8d1b0662355c8c3844108964b746b04331809602cc1b582f9015601840818d650886463205ac0b30c8218d405a80b702f744241879268816f03740558d4e816b02cc02586410c6a02d41b580b722120c3a05bc0b70156358c6a98297053a0a946ab8d551ada0a0c14285950206354465c826d1aca01048f7841526c102d605a80b9a72e02ca05ac0b30156012c03086410c6a0dac17c830f2212358c6a98081016a178c05e40b58da61b5c3ee87cf0d7e1c3c3b740b38156012c0308683017202d46ad87e1010a44240c887cb006600d407b817b1c6642ac2078e310882118c22b8461016609ac8c88e3d00fe07143b080bc82f702ac05a87e11ab602e43e591dd023e02040bd8dcf250637cc20585bb1c861b2c198877980c21a9a365c44108964b74718438b80c244ba0bdc0ab016a1f840bd8331836e35f20bdc0b9016a02ac3f08d5b0d0602140258191020e34043e592170d7e1f7437180f7263102d605c80ab00961a0c05a90ab02f64a0c20587210d961a0c855808907d202ac025833121ee35840c88035081e11841c743318d060224025806106620e2c0c887cb006a03dc207844108ae11843b0911d01791d8603086d70f9e1b9c1eb81431a810cc6055910906611c860368463256a44a20bdc683016a42ac055817b0d9702c4230938d10560e5488484cd1c9e35820bdc0b926921a0c05a90ab07d202ac365817b1ac2375c06f910918a51b2e05a80bb0d06022402586cb032200d420783d708ae118473c46cb81760e2e055833186624b249c6433188c20cc205dc683215602ac0258463271a00d41ca88391abe0f4c6b040b58156047c05a838b25061aac8848779016a0e2c94186ab0d0602140258191020e03dc05c87cb22124b6405d806100e21c8472e8d3d1bf601fc36580bd25821d8473d4721816a0e2c94186ab0d0602140258191020e03dc05c87cb22124b64030807101021c8405e91bf089a113c74f876189920592390c0ab023e4a0c46346cba59e1b5a1c5c0bb016a02e43858721221220ac05c80b501761c2c39087cb2212245c05a870b017202ec390808522121f2c341804b032200cc07b86cb0c8218d418980ab023e1d8412688b904aa113c1f9838a91731b840408683010a012c0c880f70f96442403080bd0da61b5c3ee87cf0d7e1b9c45c891916e64b5c0394b738102018405e86d70f9e1c3c36987dd0e4e1b2413680ab023e0ac488385cf230a446411183f1000e078c18280951a460a1c65a491980c234b43ae8dca8ec31a0c042804b032203dc01a8027221224645b94721815635b43558d571ac635846a98081089e1c840e180b109a6346a390c0df010e02ac08f8061017a1b4c36b87dd0f9e1afc38787211a360c14931821d0b9e07843b0472181be02ac3908105242e33ba390c06f010e02ac03091ef00e6354401d804303de00e41c98d5e817702d405c80ab023e02ec94186ab22121f2c3bc92d90d561a0c042804b032203dc88483c1237e02ac08f80610e42020405e88c78dae1f3c37393190ed71dac6a5472180c237ec69e807f22551b0e70b8def0b7638aa05dc0b501721c2c05d9109105602e405a870b01761a0c042804b032203dc019863522121f2c1e0863f0d961b0c05a80b90e1602ec884932a8d9709ac46340bb878246fc0558d6d1ac6354c05d81b91a9d02ee2c680810156355c06f806105f6498a05ac0b90156012c34180b501761c84036912925ba358404291310322034408386ca8e4302e405a80bb0e420214884804b22621f2c3418191004e041c62d4c618102463a62dd34900961a1c2f985ef01a21b2c30b85971bae20ac629d34f1a711b2e34486ca8e434d240558d571ac635846a980df0e42134c68d81c3269d1c86055804b1ac24d046aa81e70102355c06f80b11ad246243904c1989fa41aa365c0ed036102ee05a86cb0175245e6ec934f1a7920ae0e181b91a3d1f2e06e80df1af11b2e341804b22120f0431a863f26561b0e9b585488177) (ReplayFast.packedGroup 6 0x2ac8df91b50076021c135802904ce09b41428283049a1a24320868707161f2c21d817901de0344185815b02be15040d78383246a20ac17d81eb1bc237746b9855313521054993482b92de0d5c4b847cb81e61e4e22d80d0871702ac1c5876f809632b438ec699194902ae01d804b0c6a18fc38e846908ce02ac3b78c76815700ec38e846708d2012c31a863f0156323c3b7c38b09bd1c76043826b0052392c2f740ab80fa02ac081803b010e099c1368285050609348da80b7269a05e41c5871d1bb234f473a8cdb05460c1407e80db231d1c7605b86350c820c4c8da807d050a040c043826b03c2099c13682830b1603f438e8501056e1aa238ece871cd236f467286cd871a011c20a80db012a0064357d2ad0d99162e343868908761a0c97b8d41196a10545af835d161105e60258c9901f7012c6418c9d18fe31b41518047082a036c058d28d012900ee31e8635007602ac98881bf037a162c7198dcf1be6390c69884d30b7616b4718825f0b1a05e45c340ab81f6356c0e180b10156346a07dc1bf037a162c69880ab89a602da01dc0b522be02ac07d93110d5e00ec6e78d3105fe03f484c46f390621ba201dc6410c6a0c4c05a832f0076376469e8e8100ca079c07e830515de17741f6d169044900ee3208635062602d419786d101de00ec0a5c2fb0ec102360468c550d320fb2046c50125ee0c146f1403b865e1a0c43e888115ce2bbc1f9876b0b760fd407e8deb03ce4c8c0a586e90dce1ef43e786ad0e3a1bcc00c825b02fa00ec046826d03260294675476185fa349a1b7c3051a72352c3b5836e8dbf090475146d18096320c63a938719591abe07d9311015602d40258c871be6371c694806501fa0c140a586e90f7a1c4411d86a39b3e078c10e45e3848216922c3ce0918ba1a0c31e86351bf216b43518aed164e2cfc0e0c32d064e140c0bac6950b0d03ee320863501560c4c02586890d0e040c0e0811f1ab6358c63b8d531a36359403480ef060a03ec23380d1010605d436f43eb8d2e0c941958c188383040c320863501560c4c344868707d603ec03783c108ce17cc2cb81c11982020c21d8e410d060cbc44088bb119622d41f893268383040c320863506261a243418687038203bc06880830876178c71986d11c6e23dc66945e38d060cbc44088bb119622d497b83f1060a37620e0c6410c6a0c4c0258683190631d4647908303810fae08186410c6a0c4c02586890d061a1c6438df31bf6371c694806901de0c1407d846701a2020c450889102eb10ec1f8888881f718d431f80b709bd02ae0ba80ab262203ec2f184d307820fac077806b0d5e38cc3688e651c851c862a88c168d5f134c1e093110d5e0e3c19780ef00d616ec46580d08d5f0cbc26983c101de01ac34190fb11760342355ce9f0d121aaa2f1c6350c7a16b41f580ef0d5e38cc6e78e311c86244c2c685bb0bc51abe31a863d0b5a01ac19786af1bb23974740858d16c6230c85a8b5506b6055457646af865e18d431e85ad04823a8c2dd8b872412379a355c5650d563a3a207c5bb17110fb617d8dea81f705d405583eb088202d48af840f09a6116c8da80fb1c66376472e83ed1d0202f436b87cf0e1e4c9c91440fb8c6a02ac31e915f02ea0fac20784d30b5a116c29880b501f6373c7188e430b1a16ec12f85e3970e05dc89a89d881f746d422080c5027e1a0c19785e301f62dd42dd8d9701ca02f436a87df0de21c6498b81808bc70fbc9b840fb865e18d431e85ad236a110407d85bb03d22e1c3ef86d5017a03946b9858d1b0903ee22080c51bd6365c0f380e5017a1b543ef86f10e32096c13690fd02fa03ec8ab440f881e0f0422c85e30d12159422080b50d5e38f46f18e9f1b223a1c62a806501ca4a2c0f446af8d06140485386ab1afa390c2a885bb182d1aae341832f0d322dbc2a88d96881f090420785e38d5e38ca207c40f1c7a3a7c19785bb22cd103e280840f04be16ec721440f8d323a8a1f5c04b0d0618f431a8c83191e3264656832f0b762dd484184d30b5a0dbc64a40ab820601ac05a804b0d121a1c1f5811f1ac631dc6b28d4f01de03940558ced01a2134c04186df0aca35a421d83f10aa223e21f5c17507d633b42f984d30b2e3a6c081868909a615941e0806b0096103c84186d10a0203bc1978e751b0e22fc068440f82061a24269856500d6012c341840f065e323c71b8d7d01de154448880d0881f040c035804b0d0622ec5b780d109a203bc650854d19390fae08180b508d2119c1f580aa87db39d40728d8687d709441c5c6350c7e0cc60af84d484af38dc0728d7c84a3012c63d80e5193905d66fd81751c12113c6e380650096321c077806b016a457c6ba825104ae02f406b8cc90106034212bce09089e371c03286d70f9e1d6c98a84d31bf20e3435183c284a338240258c87245a380c89c845b238105d60818dff0096321c0778d551bf601ac05a86890d0635d407280ab267203442b28e030a0239b205ac0b5053e0a746e740b582ea37ca055c467236a11a4220810322be02f40558383016a094492d8d5a84a311a402580b90177323c1208e4081730be435493270a020bec6f140b58882119c8da80bd0dae1f3c38780c9016a19f46a940b58882119c8da80bd0dae1f3c38784690c8218d4185910b1b9e37646f185010d5102ce46485ea8157)))) (q (q (ReplayFast.packedGroup 6 0x2349a486890d060e140558181081f11a43ab8548830303a403281bf00fa05c419781e707161b543ef86f10e32096c13691c705e2064c0c0817d01fa4bda1c5c36f1c36362c74380e325450dbe22180bd01ce46b2178c0e923ad05c634485650d0637bc6ba8e031bfe03ee1bb85010aa22ec2055c03b070a1a2434186410c6a1a1c21d81ad015611a405dc5490ad21334189825e81571a1c14786890d061594055832f06de14044c58b5f16de2d3c509808f03ae32f2055c6890aca37bc6648d751c0637fc20a83770aa22e5a046d349037e01f40258c83193a321c645806501ce110c05e86d90f7a1d4419781bf00961a243418c7b03d60ddc234854925de15a418284cd18e900ee01d80c70186033c0d9808d1ab6358c6a9808100ca0a8c98093111ada0a0c1428267089e354465c826d008e02ac05880d71a9d02ae20884151aca0aec247408d811a012c05d408d8096023464c82411cfd02361c5870b02e200ec06386890c8218f431a85e306260234141828504d606b401b80ab0bbe01f40258683190631d46568c7b18fe31b40328305089e011c0cb80d712fe47341f88976815700ec063808d04d600dc133826d050a0a0c31a838b02e201f40d980cf019618f407d82410b4a0f32046c08d0c8218d42f18313071605c4344862d0c7a18fc055840f0b160134120823b0b4a41e484082f1070600d426484bd02ce04f40c98e07065e1aac357c5bb25351aae6f58d4b00ca4a722c5c6410c6a0c4c34481ad0b160cbc35585bb21820e0c5ab46ab9bd6365c6758d4b060a1a960cb896e8b171a0c7048c5d1b8e33246948d75060a065c4bb896f038225fa207c0ab0c7a18d434382410c221694703832f081e3a8a046c6410c6a178c189838b02e20f0401d81b3018e18f4046824d05060a14133826b04da00dc2c5876f0bbf09042d290788b170f0403e863d0c6a03ec12085a50b150236984832f011a177a2f1c1530075177e3418aef15ce16ec87d45898a021a64355438b8076177c73f803b019e17bc2ef8103018e1a2432086350d0e0e2c1898589050a099c21d82bf035a178c3b08695860a35222f1c6a902e605dc41545898c8218d41c583130076033c2f985850bde040c0b8807d036602d412f838f065e16246938ddd1ae6018c07e844301ca02f436a87df0de205f40c982bb2649162617d81e700ca033c2f9858502061a243438173044a10d4387839300ae1f3c38d825b04da4c9439b83ba871f01f40d98dff1aea371c694844301ca0194182926284bf1a24343843b035a0e3c19781730b120c146ee8d7304be33122c4cd1f1a82097c65a438f9bfe35d46e38cc91a5210540cb830512e50e2e01d91d9071614041c186a88717074497c436f99ca3644743825f832e10544c341eb8d12159402586832106329464e8c7b02f315445b741738d062bbc57383f115c505c603e803b019e46d467691bf02e238cc6e78e431c6243cc1c6858d02f234c407e81eb0b7637cc0b982831b4e011c00c86a50fbe1d648ce41eb82f234c432086350626373c0678ced1c8638c42c6863d0b5a480a0bccdcf019e33b47218e310b1a18d431e85ad0d121a0c09f8cf51afa140412f85bb1be605cc1428197035a27020b8c6350076033c676863d0b5a031c320836f0076033c67686350c7a16b48da807d018e1a24320838b06260e3c0b8824d05060a14133826b035a09b40f081790b12375c6938d7303d6366c1c680fd032e011c06b80190d5e02422c4c04b060a31d41208d4882f3012c0bc8c830482379a0bcc58702f2090490445878d062bb4593817712f905e60258c9518da31ec2c6819712f905c631a863d0b5a02ac0b8824102f2379a1c7c04b0dbe32b21c5c6350076033c676863d0b5a19040e8876f04820c2c1c186a90a02378c17d869486df376474091f506de0c4c69e830515da2cfc19783570ba237ec57f858916810dbe0e8930682f30c141b7832f1a5105c62c380b9865e4e12055c04b190e0cbc368403b8076021c1358029015602e46ad8d6d02e200ec043826b0052012c05c8c7701de03440558d6d1aa6358c6ad82850d12190431e86350d0e16b46b0858d02f20c4c68d830510fa10ec34c845b1ad105e631a80ab0c7a16b405c8d6d1aa6358c6ad803b010e09ac01482850d121904343838b0f960c2c21d82fb115d02e602580bb00fa02ac01d808704d600a4133826d050a0a0c12686410c6a06fc0bc83c119821b3441880b90626178c120858b071e3a022c5c6870c221a2421d858b116a22ec1828de6917721f445cc5dd168922d66f583051169178e31e86350bc522d63418e8f1d1643ec20a8b089063012c07d8c988d9b03cc8e940b98076021c135802902f2330414286890c8218d4185815b035e0e0c91a80b9105503ee0258cad089e320c03280fa82f306fc03e80ab0e1600ec043826b00520a143208635237e05e418988310f961b346ec8d3d1cea336c06d93228d9b1a1c34482850876021c133826d04d618d431e85ad236a078412686cd115e1d841828d41196a0d744c948af850a093443e88b503d622bc6ee487d8d0621f459348b58b1a398466c88af882a1774588487d967e0fc458746cd80fa352c7478e8b254a39c407e86cc906301f40df817922d51a5628085031d3e319c9048b3f15da16e4193c32d064e1a5483541798c6a) (q (ReplayFast.packedGroup 6 0x38c1bb81bf00fa0954227830380ca021c133826d220d095603280e306ee06fc03e868304aa152412d87010e061f3c3de86e70db202f4225936704cb03f43ae425b8a96077a12ac065010e4d5c133826d21fd02ae01d808d04aa1dbc12d840f01d209942bf81bf00fa038c0329349089e02f436b87cf0eb61b4c3ee87270dfa02ac1bb8503065a0c0c0ef92d30a9617d483e4303889e01940df807d1d0e17dc181432d889e01948d38e6884cb02ac74f4255870a1a240d6825504b702ac6c842558d060ddc12a80ab18ce33940cb899b130a07044d142558d063a7c6758501032e266a0c1d349037e01f434486831b9635e412a8e2b00ca02ac711818304b615242788569065a09942698d2d253e4692132c6350c7e385426d858d235646dc132432d810e07840f18269050e368a132c0652731096e0328d79010e116c232826b1c3638540f080e51b65060e03281bf00fa333406b80bd0dae1f3c3ad9323235234b207dc0870d0e451413340bb80760e140469349037e01f431e86350d0e03ec0c081ef00d202ec04180e901a2110422d84650c2a46d42d68265065e0d642c586d50fbe1bc438c825b0026079c0c181e91bd5096e12d826104de16ec6e2823f1d4509967048d751bfe0ddc0bac5f7179d02ee01d808d070a03ec3448687051e06b40ba8831030200ec1c293490d0602ec22d85490a96099205dc03b011a0e1407d8689035a05d41978687051e1b440c086830c8218d405d81e700ca0cbc9a481bf00fa1104232832d0fbe1b541b7835987de3982196c32f00fa1c640f4825b04e633aa0bac687051e1a0c7048c5d1aea33241bb8197133625144c289a30a060cfc196817483df012c6568c8718f616ec1979376830300ec04683850ec20d642f18101269206042c48de281f74d2434186410c6a1b0c6e58def250a095471588c516ea2d5c34c835b03d2430471187df06261c3426992291c290236046808704d60784133826d049a00ec9a481bf00fa03ec6ec8e171b0e01941bb80e3220e4bcc0bf40fb80760234043826b03de03ec06785f30bde16c4122438b8b0a07849a481bf1b9634b494f806501fa0fb20a2c7130f2a1bac0a240fb8d0e021c133826b03de0a4c0f0802904da09349a481bf00fa012c0bf80fb08d20344074838f191503ee1c29349037e01f4344868304be0e3c07480d108ba119c2b291b5071637746b980fb1bc50e2e03e81bf26920e2c36b87cf0e1e1b4c3ee8727273216142f585f50156364407192d2871f012c6418c7b23fe01941bb910684bf012c3448683191635e471180e90a02034422e85651c3615445d8835716dd0236046825f019e17bc2f985b11cfd097e04680cf0bde17d42f98585018600ec9a481bf00fa190431a83851056074418986a904be0e3c19786950d4a1c6c6b991ed1a4e0ddc969806316ae1cbc1f991168e370cbc0df807d00ca079c8d887130e1e1e543e786db0e36098412d83f304da02f48e380e303264a7468f46a5a69206fc6e58d2d253e01948d191b08d2b012c6418c8b18f631d41bb830515c10e3e0e880cf0be616142f79349071e1814703425f80760e143208635011a033c2f985ef1056074418986a90b0a4d240df807d0d121a1c14781ad04be1814703832f0d4a1a54418cd7325be331234ac06503ce20c434a82249063079c03287130e1e1e543e786db0e36098412d83f304e648cc05e46a58c8218d41898dcb1af24a7c3528ccc905700ec34385b10c2e0d661ac840e8ec300ec1c28dc706b205c2046c03b0c8218d40468e171bf60cbc1858381264e0dcc57047458d062d3c3448e7b0a66093c5a841dd9bf6385c3439312811b023422e803b269206fc03e8683070a07746e38dcb1ae60cbc1bb80e311562d5c5a783f30a0202f46f186d30a921f742a5933483bb00ec1c2808d08ba4d240df807d0d0601941ac85490a96157c13281dd065e079c3a2857f0ec2363c1b9845d16ae0fc45a5842d090636042f483d11b2a165c6c2476180ca11741bb80e316ae0fc41f98b4b090648ac2f4474580760234032835926920e1422e86830a92152c13281dd065e157c6bc8e1f0afe0dd422e8b5707e22d2c21684831c2217a41e892fa83bb1a0c22e85490abe152c1c293491bde35d4700837701c615fc0ee8b5707e20fcc5a59345085a37e41e88df483bb06fc03e86410c6a05dc0ee87030f7a1b6405e83f3269a1d1436fc4d30625099603281bf00fa1a24343828f035a1b7c19781e70ec21b444158cbd04e6036450d825b07e60992415c82b065e1b4434481ad06ee038c87c8b57130a09cc1f992352646056c65a482b809631ec96f8c6c8ec30cbc6bc8ccd032e0dd44c246df837e01f43418def199235d40cb80d906ee07744d1899b0e060fcc92c45df8db202f21acc06500760e149a481bf00fa178c1ac832f0d5615fc2808d9106ee038c5ab83f3017a1b643de87510bbd1aae0558e2286b3022c23683590afd178e3448687051e06b42f1832f0d561b442808d9125be3392368c683169e284c1bb827319791aae3418d79199a388c0cb85011315178e3418def199235d4701819706ee14044cd410180961a0c6438c8b18f6420c1978100881f02ac6f1408d811a371c197803b1b961a2434183851ae60ddc5a78501081e378a2efc2fb25dd162e221920e815714042bf408d8076) (ReplayFast.packedGroup 6 0x234941840b070a04040a18171038246fc0c180f10d0e08c414681da83df09bc87c4183865e06fc941915f0c7a18d411c82310b4607bc0c181e98d0e0a3c7158d9723ee43e20e0d2830472381a0b8c143007602341c28101037e4a0c205868703820cbc0b8823904620a340f482b304b603a413342b38886113c74742678d121a1c04180a9238e10d40d58393025e0eea12dc03b250602341c2814303820cbc34486830d0e10ec12d88b7118a0fc4459425b80764a0c0468385020208c411c814303820cbc0df840b22be096c11480bb1d4507a6343828d0c6a457c31e91bf0b4607bc12d80e903d1096e7518183a2fa060a0e0c6870c2a1a0c6f78e0918ba35d46ff83770bee2f4c5dc81c116b1050e01d808d070a04040df92830816457c3438179028611742f785f30bea1814703832f045208c4354828d03de096c0f581838306097c6bc80d91979097e07180d71999096e22583f326f107be03388ab22e638520f5c0f103d31a240edc6350c7e471c0d5913502c2136a0c1c0bd0da61f7436481831af2368c6668197008e09dc0484183a3ee47c20b8c6890d061a1c027804d2386014491a843d131626441f88986828700ec046838502024a0c205915f00da1a1c89480c9019e11a42f1817104be050c2f582390c2d050e3448565250605e40ed825b037e08a411886a903d6050c28080e704de45c48834101a506012c645810103de11a489485ef0c0a32a2046c03b0096060c01d804b011a08d464c408d811a00ec941915f046a06fc941919100961a0c6568c87089e16ec1978b75118a07a43ef86d50eb202f41288267192a0acc0259283190e0cbc2dd8b8d22fa166c6544267889e012c1c682670567183c6544267918a2e342eb83c2811b00ec04684690bde181c11a825481b7099c6c580db1979099e07280d719bd096e22584431cc109560258ca8811b00ec025808d030708d4647408d8076023473d930d0096326431a863f02f213540af84de811b00ec941808d070609546c88e03065e0dd40c14255a55e0cbc34c818306ea365a046c03b2506040c11a808c83d71a0c6c58e871bfe14041978375169d076e344856500ce37e47348e611b0a0cbc2a888bc82f3119c96e41438d06367c6de8d71065e14040bc408d8096321c19781ea807702346a980651ac6020401d8d5b2692355c08f83851a9e06e41bb80e30286076c9888d6d010e113c05e86d30fba1c9c88392d304da173c13481e12231076e6ad8d53023e190431a81db08960fcc6b086df07f5076e07181b900ca020405e86d70f9e1d6c0ed80e30372019488141db88d217d42f48d6b0b0a165c8ce8d60828700ec0468d571a9e038c6ad837703720e146a980651ac602049a486410c6a35a48c480bd0dae1f3c387830b05f6221c33e408d811a373c01d8e0d052e0194719807d0d0635f40da80e30286390c93780bd0da61f7437e872703b60df415a85f50bee38dc12d908483b735f40da807d1c1a038c6e78065052e49bc05e86d30fba1c9c72183851c66012c64786831c7a1404720823f1b4e078c1be9119056a173c5db41439c1a35f407181b5070a373c14b806500fa0df40ed8e3d08d2095413380bd089638c40a181e721e62dc20a1c04b191e38dc078846901c60a5c03292f3056617d40a1426788d2038c14b86d30fba1c9c96d42559c1a35f4071836f0da61b5c3ee87cf0e4e1d6c12a82b483b701f4341844d0a02441c46d8b4f176e09b412982671be5050e07181b50096323c341854909a6152c69880fd02861b8c3ee86fd0e4e076c1588193032e09b48e38cd2856711a40da80650bd21614269821f1a621c4c07e87950dd6050a12ac44308d217d42f48e410b0a165c972417386ae05ca05dc32f0d5d02e605c835d06be2d8a05cc8b9168102ae23285ac811b023401d9349037e01f43208635070a02ec06380ab1bb2385c7408d8700ca0ddc071930d1cf607441898d3d148e0c14570832f0bc217446fd92f1056502ae05d80c700760e1404686410c6a02ac29881d1062602e4133826b01f60c0c6b98c591af2365c68f830506e60952181c26d0c8218d418986a9269206fc03e830306ee038c52383f3064e0d64693806306590d665238065065b174415943279bd6019488343038c8218d418986a90a06372c62f8e2b253e09541b890c120de0d5c57180a30bba0e2c2c342558d52140c1938a468173190431a8313070a4d240c082551ae635d46cb8d1f060a02e212ac6a9037e01f41bb80e3148e0fcc3b58063017a1b643de875104aa16ec9918dc684ab06fc6f58e09060a4bba0c0c6c3250a4a6a055c03b030202ac35541838d062d3c5ab850102eb16ec74f40bb807602349a481bf00fa1a0c05d8dd91c2e3a046c3806506ee038c0ba930d1cf6060c2a4825b0e061ef436c872d017a1764969418388820c0a0bace171b0e0ddc0258c9900d23a041c286871bf60774197808301d22d5c3a280d10ba2116c30a8b58817700ec1c2808d0176060c055817506e6365c62c8d730c8218d412a84d30626347c3548a47060a140c193c5b9064e2b8212acd9718b235cc341863d0c6a16b46c2858d176a2d540e08bcc82eb4d240df807d0d060ddc07182551bd6484c0ba854904b61c0c3de86d9017a018c8da84d31a4d05d66f5863d0c6a1a1c22d84650c2a37742d6817484ab))) (q (q (ReplayFast.packedGroup 6 0x73c1b390f505f20204643829d029203ec04180eb011a0344100844102961f2c6608251192a02f48b69228829700ec100804b19061a0c31e86352106052c3668c950b5a07520a5c04b194a31ec3448683193a159439040fb809631ec63b86890d0e06b463680fb032e420c40e87cb193a10ec20a89ae8293012c6438c7718f606d434480b50b76020c0648cad035a31b4080c5ef032e0afc40187fc81f7012c63d811f0d121a0c0d68c6d032e270a05ac04b1906321c14e85bb011a32b201dc04b0c8218d4343803b02de442405a8381061a047c07d8c991c66385c69e92bf06e62b840a592831bf6094c0808148829703ec6c380fb016a385c6ec83810c8218d401d9109061a34f495f8e3306e62b8444281c300c60a64354816f023e038c0a58dfb0dc209b48ba85390bc239ec74081cd02fd052e8858253228105264fd814386ae27e207dc081007605bc320863522120c3408f80b50702050c07d87e11afa383403181b70292373c9418231081637cc6d385bb04de390c365917482930df40b787e1036e018c040811f0d060bfc14b8af915c20fcc8ba826d04a61b846f940fb807602d40a1808102de190431a9109061a047c1c086870d520fcc1f88149250608c4205828d029605d407d8d711aea0dcc17e826f13f503ee0e18063081605bc320863522120c3408f838101f6069c0b941759af237bc17e81c082e7070c03182fd03c1052e04091091a3e34b40ba837702e5052601d816f0c8218d4884830d023e02d41c086a907e6050c04080850302052c9a4814903fe060c0d981cd0322076c0ee81e9228607820f4c1b31ae633c496380f922d107860718377220e02f457086d704a61f3c67c86e70281077631a803b221218fc05d41db8d52317c6bc92971c460dd42de84fd15c20c94195869720d506468848d1f1a5a038c9324183a21205bc08f818303b60214344862d0d06190489881910066041c0d882f30146085a0bcc07b01b209ec023809082930e1488481810c8218d41898143010205bc08f93490d520fcc1fa83f102ea070c0ee80c302f235e46b98d71060a4b8496387130f2a1b6c35880bd01b24b9c07c814882f3070c9a49109030203ec0d3817901c60ddc05e91070da609b43ee91c70dfa064c0ec40fb84be03ec0f0837723ee441a0f0cccd1b4637bc13b8047016107768848181269205d40428683032203dc08381dd1ae635c4678830503c6012410e801924d61c4a0eec683010a064408391310326070c9a49109030205e40718377227905e60c08dcb19fa368c94f81e3106a05020bad1091a3e34b469181b901c60ddc883826d04de1b846944143810205bc08f9109010a012c3208635191e322c63a829900c6070c1c291ff18f6050c1bb86e103ea09b4189910707e60fea0b9d28300ce23a469c81790ed5050e04091090096322c8ff8c7518f6018c0e18377028631c407c8173039a3294226912a82e7012c8848c7500c644c40c9912303b1050e0258c87191631443418687034e041c636828f107209cc52f8a25039a28342de83eb1949050607c8140816b00ec0b780b505aa08d405a92830096326464381430b7632b20b8c1751c0505260248018817300d400f83ba816b00ec05c8e330096323c8848635010a1a24341863f016a0a1413580331072063c0e681b10177058426c40b5810235f40b787e1036e373c8848181023e02d46f985bb1c86040c71b8257088602f436b87cf0dce1c3c17f8171028102e601d816f2212190431a8313023e021434486830c7a02ec077817304820e0c2d281490dc20a1413582bb006620e40c780cf039a06c405c81610ac6124205cc6890d0e10ec05c818383061aa20a4c03b017609040b9823b0e16077473f9109030205bc08f876b03860bf40f081490dd21ef4388910b0d4507760b7811f020e20e40e693091d4616ec73f40b981723a020edc04f010a1a24341925e8173174405c4173807602ec081823b048202cc15d86e1070600ec0b791090c8218d4189811f016a05cc6c38dfb264e07061ba81c082e71aa4884818102de047c344868701020fcc1f88e0703b6070c17e81730876069c0f0910b0e261e540ee41e185fa070c6b98cf71b364a1c1ba915883bb1b6c37580bd028203e467880e51a19076e6938d1f06ea0bec0e0cae104a627ea0c1c3f103060bf40b9c17315e9060e6938d1f06ea0bec57a418180c60194693417180ca03dc0098839044a033c95d40bb82de047c88480850096320c64c8c7b18ea0a8c0dc8305011a32b42dd8c8704d600cc41c81cd0e39023604080650096040c64e8251088602f436b87cf0e1e023411281e103ce09ac643408d809616142f58607195100ee01d9283011a358c98881791ac2112c05d8d5702f235840338d5b2506355414f804b18ee457c6a781b901c60ddc118925d220d02ee046803b25064c4405d8d6a8287012c65480bb8b324a62046c03b011a012c64782391c810236046838500764a0c02586870176326470b8d871bf607741bb832f16ae1d140a18e810ba217745ac8b550b62184a0a1d2830d0e05e4234912903d60406118828c817702341c2803b2506190431a86870202050c0b880f10382060c22c82390462184c146848f03b6471c89a830d030202ec6cb81ef1b89076e94186890d0e07a421e80bb045242020c1c6890076) (ReplayFast.packedGroup 6 0x435a38bc4e5096a045c0d84713827209a2387c12f04b51c2e15f83868e13435c168920b06711c0e16883388df7020403d841a8de7020403f86f28df304e40ea46f7856e0e0220dc4770835068e0eb81a28de715bc2e14509892e1422378c0650ebe46e489291bb001e087a374c081089e1032373c52d2166034404181ac8afb147c10041418e624e2c1ca908e8123018c2be90a304090116022806301ae02440a091110d9102460ce80908dc7149c0d846e1809a029a36fc545094207d236ec1c90216062236dc5c908791b6617e82048daf04440c446d586ee06e403946d38942146c29e81f48da313340b6425d84de079412e462d80b618b2366c52921d51b2e1cf839d0c910e5e1cb83b68d8711640f746b189320782357c46703dd1ab616b90a883e707cc17646ab85fe08121ccc29d03ce01fc03291bb24420e62354c7112142462a306c60d0d211a962e382908d47074c3e5469983a6425234bc03f16ed1a561cb83ba8bd3436419942f18bd20bc2343c2ff05a91a1616883328cff14a412d4019a142006233ec60b0d2119ee1c983b68c7f00dc1dc463d8caa1a421ccc399043918b625d83ba83e307c410b4629837a03f490a45e98e220c9c18e425d852a47e412e45e3a136144a086c033021a076c10b45e186da0d8a2dec39307750e6617c8368872f0e641cb86488b73479434d459587e615522c5c0d9008e09ec2c4431188320fac17b4309861218ec18840bd804602f22c4c07b230502c603d80b08b0f019488c458380ca498a2c0c1b70e2d135e26b84d88aff0a64969457d889a46720a0c1b7028115ee03786cc8a7306dc96a451980f64cc228bc04b210514561f090a48a27193c2c0417d80fa05f210ec0650439025603d809484bb01fc12e409180f602421fcc08107f10f0e03383c284430194110422580ca089210fc065043d088e0328222828f018c0a343f781020fda049c07b0125025e03d809685db194c17644b98ca212e225bc651096d12d632884b484c301fc13043fd81020ff2259c651096514464d289528a07193c2c144fd8c9e15ea262c64f0af9130e3eb87cc89831f5c3d844bf8fae1e9225ec7e50ee510563f286f6881f1f3c39f440d8fba4842205c7dd0ed110263aa874c880f1d5439d43fb8eaa1c921fac7550df50fce3cf879c87df1e7c3c743ed8f3e1e121f5c79f0eed0f363cf8766871f1e7c37c438b8f8e1eea1b8c7c70f650dbe3e3877486bf1f1c3b243598f8e1e9a179c7f105e50cbe3f887b4865b1fc43d6432b8ea61e5a193c7bd0e810c963de870286271f7c38443038fda1a1217bc7eb0d090bd63f4868485e71f2431440198d5a0062039c0dd00c201ca178c06524ad0b5607e806322a90ace33590ec850b195433f426b8112101a056c083015902a604180a884d3196417a426781121022116c06d04590996043826a84c7021c131425f810e09a212dc657097d095e341851284a31a0c28a42018d06145a0fac6830a2107be03783cc814f020c05340a5810602920f5c657098907a632b84c083c3195c25e41dd8cae130a0edc65905e5075632c82f68383195433d418b810a062a0c4c0850311063e042818e837f1a0c28c408d87d202320d3c06d20a106460258c988307012c64a41818096322a0bfc04b190505ee0258c7482eb012c63b41738096323a039d21b00e505c63e387228293037c90b41038b920a32059c2fb016504068bf871881f749c40ec40db837e019413240bd806e085a05bc5490942145a059c2a300ca06fc97780b3221502d617f92c281671c3c3e7874e811b00ec320863502f600ec046836501f600ec046836b039e033c1b286830c7a18d405980b5165202dc16282410bde30a42d280db040102de0258c7505fe320a05ac0b3023e00ec046836b039e06040e981b325ee14046f18e03053a0bfc379927c816700ec046836b03a6033c1b280b3016e290c98840b3807602341b580c70366073c05980cf06ca18f431a80b4816f140497c8170816b0b1412085ef02e502ce0258c7519060bfc05a408d8076190431a830f039e0d9c07d808d007618d4320830f069e02dc05980bd0a621a240d6862d0c82056c1799235132225a419e91e913be057c86540bd8d1206b40ad80bd246a207206dc5d7184502f608f840d0d1206b407781cf21ea0204341815b246a270c40d85011bc636447018ce5053a052205bc6350c820c3c178803b039e4572059c03b0c6a190418781cf21ea1a24341863d0d0e06b405984d3016e16b410093110b76371c6ba8cc91bf2065c2c6881913821f2c1f8843b135902ce34481ad011a18d4320830f0d0e02cc6a78d69262232e4081843b1aca15942a8841501b626a2059c689007606b404686350c820c3c0e783670d0602cc05e81011b2102f634481ad0d0602f4080c5011026036e0ad9234817b0324701817102023392059c03b081a023407786350c820c3c0e790f50102034422080b31ae636446ba8cbd00ca0a7428085bb148a040c23380db1b16361405e8415071a1b741fb814b8ea61dc2059c03b011a18d4320830f039e0d9c87a863d02960b1412080b302e7169410085d11229052e077840d010214046f18e0319ca019414e81970293035c89f408d807618d4320830f039e0d9c04680fb856e1652046c04b1906019463b803b18f606d431a8641061e)) (q (ReplayFast.packedGroup 6 0x1f4c87349538a5a10ea48bc083010a14ac0d64911875a12ca47bc34102ee264c18148958b8a2252470c3590e71232629184eb0e89231e7b181971dfd22f618183f5034922560448083090610ea409c087102622540cb81991ec922564098083010e3c0c0ca8f349103125c25a484d8112021428e884c90ab094c1f88fe91ef20c147e6484d8936080203cc41700f10ca601e8b7680f3213403c83291102031c1b18855217e209444a882506820b4c4638409066a05dc48d91e51179231e1a08302917b022404284a1037e14c48634895810602143288653199e3564487887b033204d467f4855a17e22a2426c07911022154279884c90ab220403c885491230bd435d85f89113171c147488787161d2a42ac765109b0d74454480785ea0d6427e407980f20d3c1c188069027020c04380851e4e3e4c0ce8f56900f220403c835d06ae221a38cc7190b811fee2e68509a3ca1a720fec33f03f901e603c8417818e0d561b5838286a715bc2624119841e0a4203cc881018e0d8c08c832910020d0432682f711620fbc1f6888100f2031c1b181190652200444388550112020c042811702ba04d444783550da61494463888902ee125c28483531e510d56488889503ae3ed208cc329100e031c1b180790652220404480850682046446384a1037e14c48f4411986820b4c0448083010a05dc7948fa5066a1d243c0831910aa046427885230a4a254c46c88d5022e125c1a9c417096d046604180851e5223847ca819d1eb2057409a891711b101e61948881018e020c04288f709e20574409884d06c601e408c880702ee22f208cc0851002221c44a817703ae3e5203cc84d102623dc0af815d09da13c42668329110202240418079010a232444888010ff6223c443817703ae0d4c1aa8f531e463e6c7d08eb702321134896489186ba2202426c8f702ba13841948881109a262c400484d910223dc0ae884d10260d040bb8383069e2242426c2cd05a60b440ed884c91230cd4204864d0605204e47b84e110c20ca4440889110260d0448ac66121b923de06388610652220447b891510260dac430889106ba22c6041897d11623d9c0cc8f3692fb020c04288bc922b031c47b874506522204042891506c6254c400888f110e05dc1ab84e71f4d254e4a9831909ce23624a9c97d100d245606388f70e8a0ca4440836b122a26944a9816c934b020c042817706ba22f645e8f949327102492949159002223c0bb84e71229262e33083170ffe075410787fd067e43724bec177122b020c04289151ec1254e18b87ff03aa246611d8386922f020c042849709ca12d448acf9f033a3cc247bc0c706d623da489c491087523de1c188f7026a215247bc861118e045c3268329110223dc400888f110e0d040bb849705ee0e3c1f781a10a0e075c2988563112923de403864d06820c6446c8497122623dc39149138ac614c41ae91e8918f231c44848db805a007432c86570279231e18c88da900f0c6440348c38a66141a430c089010a1b9e25082008653231c32680c711861cdc44080c9004a020c04286e711d206a40d68117025a1484194888f109a22544488497067a139439143298c9a0c5c42f885b10ca218424b84e5096a0fb44388089010e02141f88ff51f520ca417b4911911e139444a48f791b2139447048e98106021429381ac90ab2154443831b1099215618c831710a9232647083511129231e44088c30e6e020c04281a9025a1d94454890f10f60b4c328833d062a23d41c18387069e0adc42281fd1275231604180850351230e041808502ba06a245fc19d032a3cba440c0c706d62202391c7230fcd1d9e3b384b291030e0c44048bd9eb2067479448b1832a065c7834881910242fc469488191620c6444048bb82aa12640f084d909b6119483f45e98bba43343f9887c83fb094c2f441fb83f607f432448b980fe0a545c048b788960e341e192a907f922d628f87ac91670204226840c915f04c40ea48ab8396062243ec6630d391fbe3f787d0906b0eb484e48318ade144a415c5fb103b1aec3ec481b8b3e08b240cc0f901fa3bea401c06322551fc615e85c9013a0a3a080c295055e040493d47ed8bee0ad23cec45f0f391fae0db918c8f1b0fbc3fc878d071617442df861d0d351fa607580a88fcb094c2e88ff08fc314b405181b08faf1f5c1c347df88d217c23eec4f90d011e5e29187968faf1a8c2b447cf93120d1c5a647cd8ada13123e5c56d0bae13142c8832d0f411f263f9856d0f8f1e8c26247bd87e61fe23ddc4f90f73149c2b147b5825a076a387c52b0e1d1ece29186908f63148c0f047ad8942095a3d3c10703111e962e8869c8f3f126c0f0479d873607ba3cbc5690ac60e1c3cac6a307051e3e32882f48f1713f43c2c4bf0f711dde328876709710efe02d83b8876b0ed401183be8eeb0ab43b9c4790ee30bd435d85fe8edf03b4054476b80ae1da62138395076d1d9e1f682f68ecb19ac85e47618a66155a3afc51d0936096a3aec7d321911d6e3be87a309fa188c259475982aa1d5633984de8ea70b5c3a047518ce60c323a7c49903d11d3617a838b0b851d1624c825a8e8319cc0aa830c8e7f1964348473b896a0fb43ed86788e5f1e642aa472d8ce6055427684d88e4b125c3c587238f0212d2390c3f506051c763e986788e37083c3564719865e) (ReplayFast.packedGroup 6 0xcf45ad4c1b8bba306a747c31b1d170c5c57b4daf863636ba743cbc906322cea57cc31715f13a061a190d69cff128c01c4e7b897212cc1748b969cf30c6454b4e758cca0d6c34e4e5d951e0c645354deb9bd62a526e5ce5d152529b618c8a6c8e2f14b43e9877d0e2d33fe6e58cfe9ce319bc26a4e6d875a12da70fcaaf1c3e2ada4b3c967068e2a5a734c5d721a539960e4810b0315398618d8ba89cbb0c645374e5986960d0c4d34e5392da0d1c54e4e4f89e21352725c4971c8f37ec25a4e4388c617ba720ce15219138f618d8bc89c6f15b44034e3388f23422715c7b71c4f1f042fc4e238cc6175c34d4e1f95721e345584e1b9c363042334c6690b45386e2eb8c0a981b17442ee8c0c9c2f12943244b7396e642e42594e15875a1d6c3e94e1180ba0eea706cc3b0a6630aa704c1d721a1381e25f8c289c07118c30a4e0189ca12e26ffc315114936166c288509bf70fb43ed90c89bf317448694df597960c5459e4d8b8636362a6f9c315168d37be1c587f70d3937ae18c8a709bcf0c6c6244de38c9a194455d4de18bae21f26eec34b068626726ecc31b1779375e19e834b1319374e18b8b2e8fd7018c3f54dcf83ae34226e5c33d069626423c2c7850989371e1a58343134537161d688309a7334e453d8dc18682256a6decdbd06960d0c4cc4dbd92be0d1c5474db792d20d1c54c4db383ae06826d7c31715f936ae083813c9b4f075c5eb4da3953629dc18c8ade9b3f364c74c85511d11366e48583171119365e93a869c9b2b0cf41a589888e130cf43844d918ade1d326c7c33d06960d0c4c24d8b862e2c026c3ca83068225926c2c31910913606866875c9a730d1c19d895899ff2a1c1a08968821b0414086458981b21622675c66319d531c614c8c708fdb039c3f648bb89da22ea678c0e322a102460e2809099930a5c9754cc588da3312650c34121bd0256023809494870194678478d8ba21e3241cc525148515fe071857e8d9f073469c4519919233fa0c8c52d1941060e0e7938e82ff0d6c863417b83a60da20bac0d50a3103f60148265004e032c41c915f00d601a40bd817501fa01bc0c1802b0d0603349c5819108963324036817f052e06f401d91ff0d9e0daa381c33d0e05044e0e681129afb1cc4133849b072a07726bcc03704bd1c0e03e807f0e0535d623b85549ae70aa41c24d7185520e1a6b6c56d177129162d98a449ad70eac2814d698ade2ee26b2c7c10bf5358e17f8d589ac319142d44d5f8c8e0c3a6adc4630bd935660f1821c9aaf074c2a44d5580b204f23e7c7cf06760d044cc4d53875e20c267bc34b069a27da66dc87b1266209447f811b075e340a662c3d719ed14566628eef0a2a3bca662ccdb1989354633984d3061d14365b185fa8227044c28640fb81fa065c06b80fa8dc303a43704d4f8936095a6a5c1cd0f4d35262ba80389a8b197482d869a9a83139486e4d3d8b2e1aba36cc0dd16ed03ee0db837501f61b6269cc4610a1e1522667c527199d34d601f80df16ed34c633785a29a5b073c1b44d2983da08b2693c057014931962c68c649a4714b40d84d1f8a52077268cc497096534463cc855a9a1b125426f4d09a19e156a683c6310c56137a680c1b701c6200a67fc06b00de137406680cb0ebe152267ec1c5242933e6184889299ef409c1ee903899eb14a424c81dc99e301ec14b80d9261533be037806d0cde16a235ac3050a71025613d809488f71ad423d4ced84a64152675c5d70b1d33a62eb835b10f93396323863b09bd309606f8297081a200c35f8c2499bf397c1ee8e4499b70f641eb904499b3079c2c34cd3853a474245dc6731175333e2e38690999301a46648180999b195c1dd4cc9819a01b4034802b271a02360468190998b40e41f0903a9983190c31b84da997b196483845ab8cde1fe22d3c5ab0c6e169a65cc5290e8932d677e81b71df132b600883c2995332a47cc81991e7532a60ce81951e59329632e869a99431724051843e993b0e341fb4c99837a440264acc951d5e3a940cb8eac992b325475481991d6d32560ce81951d4d323e1018502990f321c4494c8b8ada13f239fc51f0e7d321e23c88a299070f5c77a4c7f8cd607023fcc06f00d6126426d4145828a08922cac69f0b2a1fe263dc66d038131de290869098eb01b403582d7061d1cbe5db872e98e30dcc15a4c6d852e161a634c5210361319e0f18c65854a087a631d09f03dd317e06285f28a1b143435c4c5d89460e8c3244c5b8a3e100436f4c598cb2423262ac4850ac9314e08386b898a30bd41c585be98530eb4611c56f09f930660aa8673179d305e2938564979f12840fa879d09bd2ee61d584fc8f1b14cc3c686230c3e16fc88d869a8f1b14cc3c68b72976f138c5dac3ad0eb52e5e31184af0a252e363e085fe970f0d345c34b8987d61ea25c3c08f16eb0bd41b7841e8f1717442b7878b0b7d2dce299850496e31724051828e96df0e0415485fa96c712fc3e14b5fa1361f325a2c2b7070d2d061d381e8964f0d348664a438112020c018801d14852c2643d811b10492b9e32882d313592b8e307838694bf0ebc84e4a4788ea17e2522c6690381290e1dd8436942711cc2aa49db89f242f23b2c4ef0ec92256292889493b3416434e49c386ba1f924d6c35d03f926961d784fc932707fc84e498b87da12ca4bec64d219a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b440b15223975e0d5c5b6410f861e043c324521f81860d9a81eca8b04a62b72641d03d1906411a90ec6731c2d049e0938038a4370b6416d8038a42f074c1b3520d85ba48328e6c06d2399484e52984e31481484625091d4a41f1174246520d85be00e2904c45b0919481e8e2861321df43bc01d4c2580ca3092901cb5b06ba2c12900c4730ab547fe5c785dd171547ee0c281aaa3f319cc25282df0c9147de8ad831b23b547d60aa90a309ba128c0f751f18d4221f46138533186d254e0518952a3db055418451e1825a07528eed15b23b60c6c18a915fa2be2c8a8edd15d175e138c5e1515d89ce4572829c35720a547665a6835d15ed475e1ad835715e51b6e29686daa3ab14840fa51d186ae37828e3c473238d473603580cb23970d9c18451c78752138c81550b18ba242c28ded1bd175928ce849814107fe28ca7c2c66f0b493ace7c38eb307ae3e122e1c24d0b85471629386908b870fa42e151c381860da28e0c63b217946fe2b785be9bf70eb46fd4e159c2a19e26fdcdfb1a31362e6c58319063629d26c5cd8b153146f618d8ab8a373469c854482b8ba220ac86451b78b961a428daca6304062b7a713c7a31c4d35c66b885faa367173c13851b1890a11f40684deb862e2afa6d7cdaf1bd509d613a90c8a35b19bc3248d498ae635228a0c3a7228146ae1d881dc8a0f189c28350a58c9e42928d4c29901ce441a88ed11d1461469e105821300713cb67968ba0a34b19cc87151a38ba209c28d0c533118647548634dd99bb22b127d0c31b15652be67d08acc94db2be418d8a6c95f32be45484f67946244744fb4df39be62b72796cf6715593c8e7968ac28d93102c3644275a1ee1f4a138c64f04e2433486b8f230f820cbc2fd826f232509c613887c10f461edc1a9827523253cc618c8baa9d173a2c18c8f3114d53a2e7458a8e9e5f193c79750698cf241a41a949d993b21efa8cfc56b0a2502860508d22a33b14c48f5472f89c61cba3cdc4bf0f35466e8f183528c7b14b431e5199952a0d144f851978756323a3c2c3f11aa509c62b785fb04e209e43c29192a32b193c40344f7825e13dc12d4def9bde464e2b785c0a3230d0c1a48a288e5f11e4397518d88f22edc7134f2f9e5e1f9a8c4c64f1e45461e26c84db08ca15228c2c4750831460e46e8319112545fe067848ca2fb20742ff517988c21cc270fc4a30c912abe54f8aaf156e0fc470f47878f0e141a8b9c2ad0bf545c686687f30d4145be2308266a2db44fc40e90e0a2d70dc42c8516982a648fa8b3c49707e2138c1d48473096610641b78782a0bb125c82e51658c3e1d9a461c497118544be8978a9d068a27da8b1c6610cbe2c728b0c6650d39457e2718b34a2bb13a45d2515ba2b62b342718abaa2b713a42738ab0a2b3139c58c5157855a1dc2489c083011202fc0648912a2ab01ac0348168a2a70c5c44951518ae2173c2e041af810a020c0d75145872a099a652c5d119491e361f8878ca28711cc274855498af19c462b5141892a078289fc5d70bf144f67d0831706362bea89dc5d10b7e187434e42858b660a125b9c49716e5415e6478b6320ad44e614d9106a26f13840f4463d8b8a18f289ac4e10ebd44c61a48954a25f0d0c1a48a308aeb19c42ba86489f433e845e140a580a603ac0524f2d9e5a2eea896c34b0692253a895d0690cf144a627090dc862311cc1885123a16e12fc17691170a25446e28e849b2235448627a8796a23f0c5c58541a3811e068a88ec315141536063268d80a1671934859511b83c21d7c88cc395077d41e63269078a22f0e9c08b81dca227147424d805d00b20772249c4932191443e15d82929317262c3d44fa79f4e24fc1a2895aa2170d0c1a58349128944261a4910384064272880c3af0ecd24462718910a1eb115c87a50ff872a384287ec5dd0cc61a6a87dc4970ecd43e618b8a02a1ef0ebc3ad50f589061cc2879c4e5165d420e2929082a1e30bd43f38359216e439e176862509893e4e7c987a8a1bf0c6c4c150d9859e199c17950cb89d22fea860c2c5070142e62748a36a16713a46c050a78ce20c3a3b3c6510ecd42961a48d809f2b3e5461450a38ce6055426c5099875a12e2848c2c50c2942362418564a10b19b47f45083890615827cfc6511f3d41f616380d0a0f313846c0506f82aa416e1148673061d414618c8a949feb01540564f659eca1f9a6c8c31b133d070631d81c09aa70ebc32882f70fce36441f584bf083a09dc6a94fb585ea0e2c7da4fe98b6a07027e6c31b14413ed62b885dd0b7d201e2b788069f53023c20e4fa7869a0d1c4f34e079c0e1f9a797c4bf1aa53a3e18d8a9e9cbb397455d8f2f175d39767478e5c9f4b23841764f9b9f360bb27d0c31516693e7e2738d809f37189c25b4f9981da029a7cad06921913e4e1f684b89ef310740ff808b05213d9e18a8b1497370c6c5cd4e0388ae380a7b2c4bf17713d8685f8adc9eb3115c1334f57869e0e027a9c31b17313cde2398d089e6b0e6c22f82669e630c6c5914f2f862a2c8a796c31516593ca629991ea9e4715bc8ef4c518ade314277ac5290842115c0f0849d09364e2a75bc66f0b593abe15d86149b8f36bc6fa4db79b8e36da756cbbd06322cba754c31716753a9e326864f15a93a8e478831711053a7e326865310ed3a6e19e8b589d2f072c1b34e918686) (q (ReplayFast.packedGroup 6 0x15b46b5869f0a6212bc3e9867909c2139c4da8499214512be16886530f461cd497a84ff0a260bb424a84af137a0e9c08b89b50a3a07726b5c6530fe61fd43d1873525ea1f5428982ed092a12bc33c83a7022e44dc4da4817858a205c01286170c2611742e680d10d3a121c3f989a90f4635aa715ce2b13a20c5c4bc89c91d6619740ff8f57069e3bc434e4f5783fe47b410c82290f96272a778c7f30fea1fdc3d187d50d76140c33c83db0bf139660aa81689c5729144e581ff0bae27241c387cd055214323e1c99d0f86274432690e91c560aa415b894d139e263472c87c10bf63ace2e889cc9cb30cfc8664e2b870e26726ffc447038e46a26c2c36106fd35c61b887f69a9f0d3c6b947c393921f0c63f89ce8f8729144e5856d0cc6175c6a782a9056e17ec4a687c10f861efc3d184c120b21f342c88de104060bec4b186ad12f1353e52289cb19f21fdc7ab8de099f3175c2b6835906e233be35d84fd19d60f3c2fc4c7f8b6a31fa3e4c7c91bc133062b78359071646fc2624c878ba219741c1834f0f4a1fdc35d8d7098eb482c19a473f8d061cfa492ce2b0b7d0bae3d1877d219a140c17584b692472d0c5e8831515b11e4e078806903a61e4a490c0f10abe482248ec2bb042d240628e8d4e91bb17e472c8c2281ff237433580ff11e221dc3398dfe91e342fc47848dd81fe237442886750ce63a8a46ec31b01fe19cc6c2489d869e1fba449c2fd1fa121b6037806d00d63e0c7bb858d1ef9218e28e869081ff03fc41bc06b00d22056276816a81ff03fc2d5c06b00d205aa07fc66f0ce619ac32d8025019a030403684e101fe24d42d590e9127a17c424885d708f23f723acc06b00d2058a2d5c8a5019601bc03582ff05f616ac1b58f7c8b57242c065806b00d2163434e87f30efa058c08b84b907a60dac758410f823612e207fc66f0ce603fc42484e1004a21b487087d120b20334060806b21d221cc2f884910bae39a471182fd1ee503fe01284e10cde19cc1b680cd018201ac0348317113a223487087d30fa21f6c3be905907e6043c0c990e902c6228c2f88c870922045c2eb8e231ee63bc42ad84b501fe49ca087c06b00d2009c00d813d02c5009685f8925021e218c012867322a5009685f8925004a043c431864700da01ac1879152804b42fc4928025124616ac490806f00d6136c26f84e10a622054870410f804a248c85f89250b56248432f806f00d61d64087864709b6137c270853124ce20563e890591c45043e85f89250b562484326810e8eb342fc49285ab1242193431d810fa4ba42a43da891d106e07fc40a87cd069a426a07ec67318e9009646e8893004a138433990bf124a01bc036806b06120c3c1a786470eb200a629887ee804b19cc07e806f00da01ac00d80250052330426d86310c8e043a46ec5ab124242fc492806d00d601a418b831910c62374162824303fe24742b684c50f520d641f687d919de05a408b81351202139c84c4cef8b56248485f892509c243822d5d0bf124a01b403485ab124616c4677824924de0b148c145ab99f213b42d54cf9a216247485f892500de01b448083ad19f23adc2b5926f09fa224c1ac86610fb219e267cc0690bea03340608491003600ac1dd806f00d6247448083ad1d6633e493b910ba17e249427084e7221549e6330906899f301b4035834f05fa33e293bd0bf124a49c62e690d2a4df01b4035926d8c8a18dc187526b859a0bca933d0bf0cf22492916c7a30f6e1f348dfd19303fe0934146510b8b56240272cc413237d36ce1a38db29ca7396472947cb8cc61f2a3f6c29b0fd9332617f8cc88db7028c36d44f78a5613da7d3d10b1f4d025606c80948ddf146c377479f8a3a1e7a753c6531d4d43ae33689da887310ac875443788721a3c21b410f8ce6043c1878e1f245948e60db9238a4cb1c44362926396ee001c10f526180fa326292fc64f21990af615e80d0a4bb083c854525b80b60eda577c17715dd49660ff8502a4af0d04866525189ea158a2abc1d70aad493627384e917fd1fbe3f790c8a49714cc863443d8106022421e5249810a022410052478f3a1b0c21a415782ae136c70184d8a43b483490e414d829a0c3a91dc15521461d4632387508bcf0f2c2f38d30a3ab18e431d811481d303a4054513da27a372a36fc5210dbd061e2908186a2bf125c25b46dfa3aa080436f81cd01a145660a9816a90c345648af418790c2061c01c4fe389460e9270fc6731c3d3f1e13282908e13094c384427f84a609fa7e1c33b13c91bbe29e87ac83031bbc0c04f4b88da0f9a70bc66f1c2d017e095805e9e8f022491d4f419e823f8c7a582771f8d3d067a0826f04f63d1a7a0cf4104e63f0a0a1c35b0285490e1ab8334a48314c43d6517f8d2249e40d640b7816e094280fc0c322fd3ede7db901b0aa2407a91ec1cb0d7148ee1ca80389f1b13a42738b649ee73e342a88f72a47303e490a5235857e0a4a342c33d0d0948ce81e89f6a4630e84135522f8c8e076a8acc4e922b148b6035803889ff1d1c97a84ff0669378e3298de2a2df05641874e0388ca07ba254c6b90355099e19f9252830f1484254818704ce45bc10042678a42475412b8267030e427a63bc68318ed06160c282568e63380c398520f8c2e483c30952038ce2483432451d7a3ae480a915c39318c548a61c9921aa44f) (ReplayFast.packedGroup 6 0x196401483830e82299c11a82411a4a4a5e0af8e92a52b0dd41b98d76a52315440dd81dea4ff31e41be8c88a28b195432b8479228905d693f81749a23195c32a865915762b542788d11159949ee93d8abaa51f2a6c278847915254a3653386611c29344623c8bb71a214a2e7418e1d0bee0dcc869528989e211e45375287a1c6195411485b680530d3c01452858b5a16da4eec3d707ba2774735528187ae39aa93ecb3b058a2bf26e6c3d31c9934966928dcd05fe34ba93dc3af1559349617e82fb1a4949de07080df1c3149ce97182b4a44b36d43078da09713107c5c4850294d7195c32c815514d546fe21180ed08ae123a8d4c241070d277672a805d22091e564ee84e1022e1a3432a86570cb246fc1c38167047609043ca92251b7d460e6d683d71b69277631591bf13ba08e403a9273220a195403b8657077600c403484e10c6619643189183234a13540a991dd0a8203428c1d1bf00ea49cc882927693bb46fc03a9273220a195c1da83a70caa1a2c32c8e6b07aa3a242168ce713ba08c411a8dbf1c4a0a4c174827b13d6139c4fb49dd99ce045c346862f0c56195432586590b5249dc8d48d930362139c0ce8e53230638dc4ee527789c218ac31884daa4e7138408b92731caa12c48d48166a4e746fc32a86570cb208fc11c824124ee49cc1748a8f09ce2a7293bc62b0c66195432b86591b5212c48d4830f1cb949ce31986550cae19648d2927309623972939ce0f06fa35fa937c3df07c23922933c2a5052e38a2912c2e922b548761ec8e44a3cb1afc5bb51bf89c2045c0b651a98caa195c32c81551cb9466e21683b4a307195432c8ad50236275a6fac6550cb237d456a51778d1a150c2b151538d1a150424085609d17139c745514d8d1a074c2b1514593a2046c60151378cb2195432b915b2426080c865cc0909c630d284cc4e72195425e3458611213218ac318909701a2119c26a510b80a216f2882c6570b79428e2698166a137033c345845b212d2c2608b868d0caa195c32c81af1612243a84cc62b0c6201ac03784da8557039c155507b8cca0d741a08508a0ef466c3d24fdd85720a4a7e8c2a919813e96327909a9f470b348544f978afa3e266a581f484ff0cfc13f4f838eb61c7231fc0210c7d3dde90e80388b170ddc14c858a9c5738ac8f74f758932218e339815509b503a632b868310c5013602680e880ab01543b7472d89321cb27aecc2909ce44aa7abc8c90a4613ac79cc05b03c13cae1ae82d306653c7e23485ee9ab7181c6ad4f1d8846014c3b74f1b8a56077278cc07f00fa3e8a30dcb5506ba2bfa30cc619071616fc89d861b23c918663fb82f50c321a72778c229048935362da86809a3719448664cb79a3635340ce8cb69a3706640ca8cba8fdb1fb40cc81951e711fb6795819d1f2d1ece3d98f0a8f2b05543ca83868f673dac0cb8f5c8f2b01ac2b4856300f21e5225dc933108a080c43d41838cae1eca04bc0310771023606b808d0fda12ec04b816a811b1fb406b80970a4612ec2b4808d0a4612ec2b4856308b6195c68d408d8d0641dc01d8183011a0e1a759c1fb04bd38ae97182ae9a370e1c215c69108561834079848e8fdb035c04b84f502d91c0622b91448dff0b4c19a4439839a0622155c29b220a1fb2080c1e504de040204bc09701de0e1a0bec1b7244a081204bc06909ea025c0428796812f148c38084f50ad2158c22d806906da152c3a287370a86056c7ab8439036a077c38286b3012e3c8411c823f04823c6c78c8f1f052e38ec157826f1e39025e291836d0a9610e40da81df0dfe47cc8a686fd09ea15a42b1853d20ee1d140ad8135022e1cdc85f870108da0e9c0cb8ef10822120c04b8e2b01263a9c000800502fa0cfc68d8eb305ea1aec2ff85f905561ba2759cf75047e3e2268dc33f12d627541688fa5191d10e629184f50ad2158c22d8eb30a4613d43a2815b0e0215a468d84389ee716140f1821e9eaf10b43704e2b832e011c0494701836e0db42a581df0e0245dc715918a9de3116c759d0e9091d38ae29184f50ad2158c17c845b00d2105c2a180d091270bfc4494d6b83a241ea67cc2d700b2076a00bc011002e161a5b7c455089215525b1cb6315ea0c6c5344b6386320c5c54649cf82aa05aa4e6c9b5241a46924e5c05d042d26f690d80390246076a4dac573079216a24d4c64f21ba18748ef469b8cbe177434d498d8c8e18ec26c49798ba2389c1a948dd869e1f045b7481788ea0eac3e1c5f916c613f2138c99d04e243a44e789cb0bae205c15482b7129a27244e687c31ac9205e1c0834f1bc21fdc67c89c88a1b04d40ea4271933a43a44ce8271148a27444e789c90cba27342e8850d0b9225343e187c10fe617ec6a787a48f871edc8c98253131914364e789cd0ba227444e4865d1352172c15b8381069e1e943f987f70f461edc35d88dc895f1f246a7850c84e326743e184af12c609c41c347cb875a139c2b5d12b0a0509c613889c903fe0aa411e82c5045e273c3e589d11d6614344e5865d1fc217ec3e087bf0f464164262869d0ad60bec2d2867112f114362eb850d0f991f2e5228c7b139625e43e582fb0f9113fe114830884e32724107894d21d2273c2e68271139912be3e1899d131a375c71589cf095e31fc4e844af83fe0c5c4bc90c105a219744e482c51b0a0d3c40b85b11396))) (q (ReplayFast.packedGroup 6 0x22aa895c40d0b0e1afc00386d88b0701fc0408f031e1a115c71d40038446160c8a7800323c91c062108700a1a3116c9278f14a0e3112c2228f0d1e1e02243c9506588423c22815d34f1df13bae1ec84cd1e213b7e7758edf07ae40aa775c3cf07a63baa7e0c69d0cba47c2024c5c7057601227d5cbbd09ca2e9a7c8cf27067e0d1453d4aed8c362bf41ae8b528c370d6c1ab8aea899f186c1ad835715d9131e26784c70c91050e0a189fb06ba28322c9c56d0b253d8e644837719193d56694824a9e8b2ebc4d3811b153905660ac8f338ce613620c2c52103093c9e1a18349067a28326fac52d0869373e0ae8dcb803231ba6cfc0f9231d35960db918a9ac311542064d119d4239ac2c68de4996f014c09e476980ae195c3b44ca98cae466a650c05b027931461ee8d329613015c8824aaf872a0eea54bc3471b9d280e5378a0304062cba547c549016e0342535c3d7079e3b8a07dcfab20363e2c7e080fb1ea100860108937806e0eea46ac1d71941213e42d831b11a9204e409885e905304e449b48279052213c19f882693c7046c25b49378a5606ba483c12d035d24160eb920091b32364483482d904e0c6c41646a58d4a247441a47fd920a0d2c3fe49058ffe0d3441348d9994a2412410c4770ab5204e18d88d8887f020c04281a9104210fc40948cb84a6232a08cc083010e0462465c0890106021c042808f1e8a3c9c1f8817711951ff61a487fc90530cf41a488288d4b020c04386a4923b0074017891c8203039c080411f823e1a4205bc6830192031c0448085016d23363278c50918f172483848898c7619142d148478452092241ac083010e22223d9c8c71ea91dae7998f9103323d8a3a6cca90f6515f631d8d60894f146c100443f908224dc12988cc8873083c8f04281806a129c2be843903e905ee8958c22823b10fc21d83a707d21e2a075c0eb014d0126107828c8033045c32a86570cb200641748049062e05ec140874d023a2c848748e5c823b1d5c32b874d023a2c62140c17b0032012418d831705d20b9c3ca81170eae1d3414089a9165d0a06154864b106a1dcc93e417b822e0064024831b0f2a0b9c1748317070e0a044d48afc8093006417482e702f601241c386550cae2ebc41a8bca8503278c3b58dbe809305ec00c82e90caa195c0248baf0cae19543ab8c0321d2305408ec4791d1208f46da40498092045c11d816302da08f426892808093006408d817b05d2045c34686551b6a012404581b1134e1d5c874914513c1012600c82e90f2a36e408d811d02f60b9c08b874d1ade1d5c024828102be133463e8dbb037601ca140c1631a4208d417f8d98809319540248b3482f7045c0bd874d02f600641748281022e1dae315863321c605541188162850336841be8d6e82f700641b682e905ce195432b86591cba20d46fa40498caa192c154884716920aec5059065050100663ca81170caa196400c8b0900921d5c5668a6b06da05ec1bd83750e9a1daa535c6550cb200643ca8a6b022e012454e8a97151e34448748ade952f045c3a64a8f87060d3c32a86590eae2b3432b8abb022e1a343188a7906aa074c0e581ab04ae25b45618195234129ae32c8655022e2c240b3815502a629ac1aa8a9c94d7059c0aa8d8d0cb219543ab8acd00920dec1ba876a8eaf1a343ab476b8cae195432c8abb15aa0eb41b688770d1a18c40eb896d036203ac87d8ac30dbe47ec3b583631c59211e32587728e9b18ac31990e302aa08d40b1417b8092195c32a865915762b546c68d8909e22b3423c83ad15be0aec32b86550cb22aec346864b0c6227dc89790d121f61d9c2988ac30c4607d41f48add207a1d32024c6570caa196455d8ad50d160e1c54e92950092211c2788acd08f20eb456f861713c629ac6bf8d7b02f62a3c0b1927f09a20f5c6c14a8f8c56195c318807502be16f426f4a6b86fa1544705817b1c41211e70e837d1b19006600c8387022e1a2c32c8847152a0c640248a7102aa278c0b3861709e22b4c23c8ac4908f00643ca8117070e1a2c32c88470c2e38946c98e891d260df49474847870e195432b865913c63974535928d108e0122535c3870cb21a2c30a85b10b9a29ac5338a970ada198486490d30fb20bec8b54a6b8b9a4a5486949e38c5618cc87181550472058a423c3190cb2211c53b83190cb24a2494548478c5618cc94340499b120df470c4019822e19641548a8f06da0c6400c816d02c629ac27884d102aa372c538928100924a6c53b85cd176e3592024c65906320aec4f183451f3d00663ca862b0c6601d411a823b0482006494b830e80330c641b687950caa195c32c8e5d14e2212c42383ad1d2637946c98dbf1caa057c0f180490776351c1c480f9003248e2547c79525322a3c557868d0aca196454982411b3d2abe0778069070601d487482b704824a7465b808501a24a5c34685650c56195c34586590c62137c88283cb078a491c5e78aaf1b3e39541d68ac4996f1a342b281170cb206ac91b8cb71b3e258a94ec1170d1a18ac32b868b0cb218c40a981cb09be06ac8829237087e32dc4ae896504ea257a938c3af18452a3e3ca811702da058c268815502a62a3c1a78369250249c4874929b8c5e18ac32a85b7046e16b2940cca725023a22547c6570cb20e0c54a8a8f14ce19847ae8a98a5331e5408b92270c66) (q (ReplayFast.packedGroup 6 0x7bc2c284a5029e3be411280f7196632c40e28447231e01f40078efb1e02044429d4147829e3be407b81468b3b053c94e41f983f23c3a2a8c027005a004c06980e501a21174787453b8b3a168432442a3804e00b407891d2844b08941518f1705420cae9418f02860b129408a42a385461174233846908c63c3c78581f99e263c341eb81f885470894013802d0066004c06882651e060a54782928b058e17b2112cf01053a3c0c019826483f3468475241f7996632c40fb81f9098e3c441f082391d4908761f08f1083b33c040f18f0b18ca1c5491091252526114c152858d00ca3bf41e1801103b23c4c0be8f0f01ca0f545c092391e21076677e81bb2376038c78282411e2905f678a817d03a30904782417d847e3bfc078845b01ba3c2c11c8f0102fa434478b417d9dfa078c034801318ca488439580e199e238ec78140dd8992428a06dd12b1e01004e0d980e11e02036c78780e51dfa004c78981d103a6073477c8f071df62064151830500fa463c237817c8027036c7878efd0aa2111c07280e11e0201940d980131df2073c0e48f071df60a8c03e85df064a0872009c0db1e1e111c77e80e501ba3c2c0708f010026072c78382a3060a07642c2879d1e1a02043f5401381c23c040098ea5044a0a5c782823b1dfe078c77d80db1e1e3bf42a8844701ba3c2c0d982ff0d0e1bac3769125065608842c2879d1e1a140429d42259df601f440c80db1e1e111c07280e11e0206cc996401381b63c3c07280dd1e16038478080cf07c20f747888f091e2a41fc26485850b2e13447898f171df20ddc152801324c23c1c0e58efa82fb0dd40be421d86ea077a0ecc0e11e02036c78780e50546004a072c0e51df9037606d8f0f01ba4a3a0a2c5850be1037606e8ef902be036c94d8f0e81bb036c7878efd01ca111406e8f0703963bec93080e11e020a5c78280dd1e0e036c787844507ae3a940708f0104763bfc17f81d881bb036c78783d71d4a3c5411f92a11dfd036e78a80dd1d4a3bf40708f0104823c1414b80e301c23c0406d8f1306ee087403e800d1df607240e58ef91e0e0514182822481b7036c0e88ef881b7073477d81d31e0e0384780830501b60896419822486ef11441bb8f0a844b038478080dd1d4a08fc112421d81ba3a9411f8eff01c23c0403281b30bbe2e0485091250d56087477c46ab81c23c040e78f0705f6356210ec0dd1d4a08fc77f80e11e0201940d981451032072c10e8f06828b038478081b30d5503760708f01028a3c1c0e781cb1df23bec06e90a10d0d037678a81451e0e074c78981cb1dfa03746b08f0b06ee3bec03e80e11e0201940d986c523de3bfc45e85de86ef11542268f1706ee3c3245ec0e11e020a5c45e4d61828a3c1c0e58efb00fa3bf406e81d31e26073c77c88191e2a038478081b308a233f461290a11e0a1b148f7823d1dfd051678a80e11e0206cc06780c30546485477c81c903a23bec7898efd00fa03740a28f050c1e0dd46b086fd03be152c2484d6181c23c0403281b311661034786845508a23c5c7858377873634f20a2d2151df23bf406e81c91df601f40e88f131e2a06cc06780c306ee05140ef854b0922038478082a300ca06cc2fa86050afe3c5c6b08726828b485477c8efd01ba072477d807d03a23c4c0708f01054601940d986fd064a103493284510b0a0514785521581c23c0415181b31dfa32be06e80b4917b08f478245878c1212420fdc1fb04c90516226814481c306cc6578f05046a3a9490a88bd00c24a8c7838f130d8a48641928efd01ba0dd40ef86a901c2152c77c8f0f03923bec03e92a90c123c5c2c3845523754aa606780c309214a960718efca42b4a948889214a54f00dc0f74caf99b24a9488892151e0e493c7528caf1dfd48560d981cf03963be440c9214a54b1afc9518cd91d4933c614a826f19e14a8e78a823704663c1477f929181be47ba927c2331e29479611b8f149ab73c248408f0a995f037c1b982991c5609b413782631e05326606785f2917b074477c86a9827e058a2c3c2a71e0e073c0b140078b0e103400391e481c30384948431d87ae3c2a16ad07f249d076677e80e500d20b542c2858d1e2e3c542e98f0d063a03bc782829706fa35640ec8710863b118c04480d103963bec03e8c99052e356c78242d583c63bf40db86a90441076677e80e5036e32bc8508325064e0b540ec831d069622f210ec2fd03c60a8c10e8711244242848dd800d04094a8617e8efd036e336478081e305461aa410e529f846a0dfa94ec2fd1df108966ac8efe828b1e7478640138386018c182800f2376463c91080130449003e006800f028931b603f81e718d90c1e77c83071e0d4a6e1ea8f10a533079414e821ea52b0f5c78745e1852a09bc2f08e2aa51f0f5c752528d834e4a2e2cc8f14a51301a407780d0a50f0f5c1ec8f0f0abe3c4293ec1b905321032927c3dd1e11491e078816c8ba7019c221808101ca0f5478882411e0a47ec91c840d0dfa1c9c8b584790ba548e60db815f1df146860408f1504823c148fd8efd01ca111403381bb081a46828fdc29723e308e478051a19dfa15440dd8f1504823c1407286fd22d70df40ef514582be3c42895c59b1e2941c622890711e25336611c8f14915701fc66c4003a4ca0c9405a81d91df2064c00182fb1e0e44ac03e8efb0216) (ReplayFast.packedGroup 6 0x3c5c22780e4804f051c78980b501c23c0414b92a5001a3a9400181451e0e0024785806f004e1a620a3c0091e1601bc0098447089a3c3c072d17b1e19000e0048f0b09a63c4c223845500063c3a004c0e5001a3a941ec8f11037a002477c84cd00fb07e47894009801203840a3400981c23c0403e8f0f0386003475280b5052e088c8a786bf0e2a4a4c9528b7700120f0a0e1c58d000506f60de80e58896114478680e51e2506f603e8f0f016a03847808297254a06f4001c0031e2d039603e8f0f08b6003475283d3250e419424640e180da004c0708f0f22f63c340e180e51e15070e0708f0f00da004c22c80d100623c542cd86c281cb0384787806d016a004c0728f1308b638ec78180031e2e16ec0e1845b001a3a94943849083873c5478192a50bea09741198efe81cb038478780b51e2a000c78b81f905364a940068ea500c21ba435f823323de3bfa070cf1501ca0382032c29500c9039605a92a5001a3a94030859b0466168477f8f130082111c0728f1703ee0a6c11681c30f3a3c3404086a681cb166c009846702f902d60ec8f0f1e0a074403780b51e2a004c11e82371dfe3c0407286bf229e4a646338f031e2e119c71d40e5801a3a9407291ee83b33c1478a82371e023c540e8845900063c5c009806f1c763c0c15080b503ce0034752823d043e3bfc8a7804103b1074605a8f15001a3a940e880031e2e479478082a5047a3bfc02081e3043e453c0eccefd0d7e1b620e8c0e11e1d02d60068ea523ca3c0405a8f0b036b163478b8003252902d678a8585016a3c3c307845909221d942db40b5801a3a948f28f0101ca06d423284671e263c5c15283e11e22134405a8ef8836b0034752858505a905f603780d1006207ba070cf0b00fb0034947406584de0ac2007c29b2375003678a8efd001e3be403181b700ca3c3c0728241047208fc7828f011dfe47ec1be82ff1ab21c44910912521420c94395820501ba0ad40068471170101960e880031e2e003c77c8efd01e205f47898455047e3bfc0db806300d2004c95291fb04723c0417f8d592442160c8dd400fa28a003c78780f102fa3c4c032823f1dfe3bf403480130a9e01f422c82411e0a037438286b301c101f6007807d1e1d0376952916a80cb3bf40dd817d1e25003e77e800f002601940dd81b51e263bec2698f0b0ba63c3428786b880cb01940e8407d847e000c77f8f1719b20762032c26b01ca11b414f8f0b02be03747898567088e3bf41be81df0dfa47ec154815500fa103403291f080fb01f446f8efb24d20dfa14fc3d5228909ae77e8553228907e60dd8efc838707140e38306829f178478141459df2070c815411587b20f7c6ad4003822a3c1478a81451dfa03c4752845d0c0a07e4780826b1df2053c14b806106fa4a943688f1309e60ddc0dd80030b0a16da135c2ff0a71053e92381459e0a181422e8013029e455406880871e0605140fc8f00828b3c44302845d028a09ac1be8efc828b0514669426b852e4a94910872b055e09bc77f823f1d4a0f7c1ec8f091e1608961c98d3c829f181422e84911e0a157c7898efd06ee06ec0fc8f01028a053a0fcc5990bd9053e1be92a50026019414b8c6d00063c0c752808700d2034208acf150c0a11746598cb101e6045412085971d4a3c2c0a783d308563c220a7c48f0a4a124208acf1508ba18142f840f780c2069c6948f031dfe01fc14f931e81b703cc9224027801e00bc00e803101123c3478a844b1e16165c631400f802600b4013803501b63c2c08a8efb001e1104228844b088a3c4c7868f0f0a1e09ac8d886ce801f003c78981f90546053c77c822501ee3bf40db88028547009c016801301a60394068845b1e1d003e08a8efb0546003c17c9268801f003c780814f1df2071411280f7060a463c03f832a8547003c78082a3060b4a948f28f0485473c1c07b814f1df216740e2822503f2463a048c5851959003e15180db1e160c1478b858d029e3be40e2822501ee0244007918e860b053c77c81c5044a03dc2a8880303f300cc03f82651e0506f62c68016816b071405a40178de2005c1e1411588ae0c1478b81151e02053c77c81bd044a00b4009855103f24a2405a8ea483f30c1478b80db1e16118c234845d03f1115e0a78ef9022a3c0417f8f05022a3c0406d8f0b029e3be422b8f070a7641c475285391df914ee78292a50a75115e95281151e0214ec06d8f0b029e3be4013802d0026110422280d11e1e03c475286b51df90c1606d8f0b022a3c042c6814f1df20c1417f8090860b053c77c81151e020bfc321409181b63c2c0a78ef901ee009c016801301a603940688f0f08b6115c78980911e1904560b78115029e00cc11682df060904560b78687029e3be40de807d01b63c2c031822525163c5c08a8cd908a608cc752840d1dfe1afc8f7468781b6053c95285511e0a08dc08a464381b63c2c229853b829e3be403e81bd01ee08948c74115a3aa22242d1864302290a8e0a782ff1df1036e06d814f1df2051c89580db05f2053c77c8033045a051e17f8f0081b7036c2328f13029e3be422081c508b23c3c07280f7044a117c6308f0c81b7004c29d8f0f01b60a8c75240db8d0e3c14952803503de161411281472142499406d46878a763c3c01680130af514ee29d80dd1e25177e78985a18992087229dc0e5006a)))) (q (q (ReplayFast.packedGroup 6 0x21bc43880770be20a7c2b484ef091d17c643788710ce6126426d81f920fe07822efc4f50a461dfc08f45d389ea1c3a2e0c3730f8916be34e90af0bf913be1b091b0823f093c08f804b15b6148c2938ab70ca213bc54c8387055233fc3b844ef80962b6c2918ab70ca2149c4b4834721ae41642e08de115ae13bc53a83190ba513be278886f10e209a208fc46d00962b6c2b2852508ea2aa2025c11f00962b7208fc11f09f213bc2b38ae30d0113be27c811f0f7613bc5548db70d0216bc56b8ad10abb193c2b68f6489df047c0a2404b8096148c2928ab71552139c277404b8096047c2ae404b8096193486487d519fe1f9a025c11f0ac6138486487d906be177c08f8c1715a205142368aa9075609d41f38ab70096060a2efc5c515a22aa42ef868f023e158a2aec4e10ac5062e2919250828b1494846411f828a120c554818b156e047c3b28add09df09d4568418b8cae05142af853d0a86232424c870f028a2b0408f855f0aba13bc4b4818b150e05dc6b38690823f05142ae876515ba13bc2738ab70a7a1cdc32b8ac112d22a1c0bb811e828b17c4270876515ba139c0a28ab68be313bc2f886110eca2b7486487d30f4616c45688ad70ada13f41d685ed156d17c63b28add0a6217342f885cd0eca2b742988145156e180e2738d448be313846a245ed8a4613ac2b444ef95a2193c2e389f30b8a2aa434783ab09de2b742ef856908da2e1c4b48737156e178627382748bbf13842758275156d13be34787dd09de182c2b445d38eca2b722e0c357150d039607290368b0f017449b82168a770ed41dd80572125131626288e10a7511466d1845116060c6c5a44451862a0c5c5eb43c3878631342ee8c4e878717442eb8c4a80f701ec030914a843711742c3401581aa00f45bb86bf22221bd403d8061038a114467e86a7002a462c10d83c28b4319bc26d41858a8e06122cec56d1c4635c4675458b8ba2389c611458393b217e206ec5d701b9154e29481e08aa313ac29e86d30e02159a29dc2d1067a0bb229cd1c12151143e1a785312475141e28f8c18893f07fc8f0447184061e8c39a90e688df0eb43bb44618c66469222fc4690be5115e3018690885713a42378535092510363f987470f12141c19a43998732251419d894287330d1419f898486ef0d341a08a1e828f11840a3432b80de48a20c4c189031e07340fa431d80b61a52183c5b318f50c168f18c2285ab037c36c837d24e50ac620990d480a706b402981aa8557094c8a842a3a08a40c41ee8ef28543042473f429fa53e0c22135c5410ace116426e426982aa19cc114905f061e136c32086330c8a0f24901807502d50986291813504b6191c24e849f234e09a212ec5c1110e0cca10fcf890dcd062e083818a843b014c7cc420580a6029a0fcc66f0452438c8f681550c8e136426d921f08ca074c06841f7a27a2be20f3c4770bf107762e2906083b3306c60e41d18b8e084488741c78b8e0afc30b41c38766347a0deccf90d5906d62b983c90b45069e16b91a4829f17241494147872a4e2a0a2c5230ad100260048f4d1e8609bc7a44115839a1ae207bc6530e11039676f83dd1dcd03862e385c9091d03762b687c281a703cc84540b5893619743af81dd09c20e9c0bd409189da1d1203fc5cf0bf101f61d383e90db5009e12982d306ba0cfc1994017874e4962009c63b0f6900462e48952801f038c007400d833a162a004c0091fca09dc7e4400984f609cc7e2400788461dbc0118f588007000c77c800d0d51000e001800701e63c3c0068ea507c23c44268831c800f002478584d11e223c140038f01052e0034752800301a60f847878011022a0c942c292648023002478584d31e2613447888f051dfa06ec2a780dc801300347528f05000e3c040048eeb1e25002614b845103f2000c069800d1d4a06d400b4007801a001c78584d102d9001e00180d3001a3a9400386bf23de493c77f400782aa3c140038f1300120a6c14a8f17251a3c0a004c00d1d4a3c1400180d30026002478380110b0a3d5411981a7029e3bfa008c4510dea000c069800d1d4a01841e1801103f21032004c4510dea000c069800d1d4a01840e3840d012203da003c00d0da1000e00180071e1e0024785800d1d4a009c77c81c50bbd009e0038f0f00123c2c0068ea509a20872001c0031e06021c0048f0b00de004c068800d1d4a018405a92a501c23c0414b80091e16117c78684651e2622cc39380071e1e119c78b85f7056a0db4009802706ce3c1a013c0b501c23c0414b92a5001a3a9403080091e16117c78684651e2622cc39380071e1e119c78b85f718e1000e0038f0f0006002478580b501c23c0414b800d1d4a4a94030801300fe079c45588b90b0a1c7c1ee8f0907261e743578f0d1e2e16ec155826106da0d5c1cc8f06800f0024785800700fa134c65a4007804e3c340408007016a03847808297254a009c7868081001a3a94030800300123c2c2c290811e12010c3534007800602d40708f01052e003475292a500c2001a013c0091e161164001806f001a3a9405a80e11e024a940098e3b1e061e742c2870118da3c241ef8f1109a2132477c81c51e25000e00180271e1d000e0a38f13016a03847808297254a00347528003028a3c1c0048f0b00de11242218f171e1a022434c402780260024785806f004e) (q (ReplayFast.packedGroup 6 0xd8c07e90a9101e2234323863b069a198489484da80d3033401284e500d20d8c32e86790fa6006c419806d08f20b1415b881f107e0d3492f892c80db033401584e50cba19e43ed83f3106615542988807047a42a2034c0ff004a0334272806f00da01ac0348163022e0ddc24a861f09be14c43f7834f0612032c18b883686ef03342728e46819b20cc154801b058a0adc49e88430b56033474f8877069213c43b98024819b20cc00d82c5127a0adc015823d05520d8c854850d1046191448583771a361f0440285fa805716ac3ac84f11066006c066806f00d200ac16289530c5a29aa065c83300360b1406588a2906f03fc012883300362124162866110e6032e274806f00d642b439d85311a1900a6036806b061200a40654833870e006a3a3c4f10b55146627687470a311c4e09c87130c8e096a403c06f00d63392402c06f00da17342eb8eb712690d8e035806906c51d56051814e8e8f04d43a34609867620ca1b1c12d02c5032e037806d00d617c43aa40c1827248bc78d401b8182473400d831906c6032c43f43638182006c18c91cd112e0eb441b888c8197030419d91cd00360c6444b864d100e227a00dc0c1217e47342d580cb0056006c4528363119e0d44428880507a61824036806b10da3dea441c3590a052146037806d00d62142436c2ff1f9d21464498f7c900b01b403580691d860bfc75840c1a17e030442891cd1d450306035806902c601a406088e303fe01ac08b813511ae0eb428187a907da12e42d3c4e102d503062d380c100da01a412182cb24ba2a64323863b022e238c037806b100a138426d4805915a4784286880511ae0d0423745a7819601bc03580690b4e239c8e68883115a0d8c1ae88eb1f023ac47be886d0c0a0f5c7bf48eba39a220c456835d01960d8c037806d00d200ac00d889305fe3b0c1ec83d31fa63f3c304c4ed0775169e065806d00d6169c8e588828b4f23c4037806d00d219842d882470492169c0ff860911c623ac28a84e120d131ee3278e3698e344b44f8834d12c931b61d58b8698d30b0c1c34c678476058a632c3c320413156276813518aa0752630c233250931561c3823b02d931361d5856a94d731346628a6b1dd13136777902f07a640e260ec265051d16fe2e785bf0bf11ece81090170b763fba3b5c4f10acd06663b587b2832b06540cc81971ed9065600181951e79306e345861097d74a0c1464b8195660ea4552476b8ed606740ca8f24960705540b34af993d60cf45084ae3987a139c6004adda06240ec1e7904495b7031c1b346198ba2186256bc64f0ca23022568ce1f1eed2b2629381aa888b11142248443206919b633690ec95832b041a1834b132d2b06546834712b92ade3f98e2295530d0419e896c8913122430a4a99841e0752543c08721291a9e06f80610536114c3534a7597b60eb45f545bf882616fa537d0331fe616ec81449f3837607147b84943867a250a4edc4a109b126d610187c8930b0d34508496992d206a2088c6d70222032c28f8281243525a663481c892a703cc24847218e4236ca4a2c3af1f26269221ac43b1a4e10d249bc4770bfd238604a91812391237e24c809109da1b44099839303c1025e00e8096918711e454b41598a86056245ec083051522c64588824917300d4011813c8f2305dc24b87910dfd22ce844923109b522ae02e85bc90e3437c4ab43298412084401c40d581aa0ca23d8c4990f6121be54b896c90670d4437f48199a361e6432883a908e6138c3bb855b033a2dd23fccf5315491f765d485dd17551ef62ab87bd21f91f5e562896503ae2a523e2c4830c2d135e369853d09ad1f0e0b7853124a649d486347bb846e1e5e941828a8eff2d8c796474781fe1fe23a2cc3d1b4e278226bc4a10f5a1b7426b473589ce2ae2391d0c5021d1c7e5e48de715a51c565698ea918911c261ab818c8deb18ec31986f48e0b3aa4569470189d229ba37ec63b0deb190432381fa8de3375c37889628313062410046f19bae0d0454041118222063a376c33d219904ce092813300710a0620182808b27197c2c946eb8896327210dc0f3043506d633781b48dd309b47c846e78a5246aa36fc4f122ed1b462768f748d6b19bc4da46ab8b8e48d2354c52518a91a5624c8f568393072488646879c621a0c855803a8623194418846818cb2336a321c4a10dbd068e2e38fc6821b0d140d1401f803e043231cc33b248515d616e85748c1719343298ac28c0729b479145fd8a4a15a2213c057072a109c1dc45f18c72357a072c0e51dbe0f641ea83d11db9039607285f107be0f6c77245f1a0460f8476d40e581ca40922cac3af09ca3e0a282c13501210fbe32687e721ba12fc30e8bb88563125c17b90fb07de0ac428242bd82ee230a025c04b217e2b7415e8d8089df197c86e42bd857a2adc39b8cfe857b3d840258e4115a1012e0258ac909d23d82134c61708da1652025c2690096276c56e4269809619ac56e411f8ca21c8a025c4f109de2adc0258adb023e14c44378871057a2a6418c8a7504d22b5c2eb8602857b047c2a185410cba1934298886f10e2177c4b4886f10e20e0c1c3834f057a47ac1a689f28bbf149c3eb838289df13d427785df15320c644e78a748bbf13d443788710f2d13be27a886f10e213bc53a83190f2e2a62277c5df1192056c27a85230096) (ReplayFast.packedGroup 6 0x6d426a91690b41233e2f083ab18462c7a316c3ad07562d720e7c0cd039d0c3e33a8ae2839f18b40e7862d18aa0c3c4674017802e0302316c30f0c9a18b432e90d721ba482c2738914919f193486b920b0cba24546a088ce8c5b0c3c27681350e9e26840ea83a703fe427431684e9186524564ac8b20919f294461c8b33004e2df225ac64d0fce43743c0861f0cc212d4590462d8c5a19348ef8e86861f0334467430b85ae19c4114830b222a0c3a46bc3c90b5909762b7825c919f24546c081cf1342139c32e88cf1ac22b944ff8b1f15ee0d5c46b41cf89e2105c0e748cf9e6219742e88a2f06322d3451191d9119d28be18c8d66839f22bc1c1803306d60f240e74915922a01b632690cd0fe6360433a8f8d10c2493432e806c922b13b439b8c55026a07543a781ff074e42747568a2f09d22452094c129103e07520e1c2d90252070c41942f19fee0bc47ef4d1f86323822656caed195900ce419803294e32bf41a18a70942f46448cc494f929e263c1a68a16929f0cfc1a0894e947f28fc4c7834716a52dae68f8a8995120cfc4fa4a9b96d63a6c54d4b6b86760d0c5444b5596aa2d4c19e8a94947f0cec1a0899e80db0d743d24033907e00cc03649a1826a23224accc11147e009c5b547e983a60daa144c2890fd122be10988ae927f379c49f833f12b1259e4b3834b06862682082c16d020a05aa67cccb119652c3e22e85ee83a3027c0e84a199b1e34e2506ca0d068a0cec50c4a2b9b2228aa57fc61f0cc2197c8b18b0f22022cda514ccf91452267a539ca73062e39e2539caff063629ca694c24b1a52092236ec4a10f5a07d436e8f3509b91e9e3d381da826f0cfc5a8402b826e084c105802a9ab314c49084137a152075409b8832839f074c0e784dc95073564541833f13e100ae419802b03b527e670f8345067627e270fcae1067e27ea374cf270dd23f0c4f34e0994462d340138baa9bcf0d341a089e49baf14f40c5433985a6094c0bb83388ebf33ac3af46cd8b921b326dbc4ed0ba936ce0c0838496b320cc09481da94530d345144a2f8c9a2bf44bd8b2f19f213a40eb8f37161a13b465c4a1d945e0cec1a28a1c945f28bc19f8b589b4f19d4456c8ad10c1368e27885de9b370d341a489589b230cec1a28a1680ab19643da812d23c2190402a4d5b9ab6430237ec659041e012437e90a89ae30ea45f74d6789ce2e9a6b0c4e71635357e18b90509ab743a41b24b8395ce2e0a6acc33d0692285a15cc2b900ee092a6a4c4a502ad349e1a687769a3f0d2419e8a1c8d470e1c1c185630d4615a2571c4e915c5343629f8564944b28941a6899a82a30d840a841578ce6055a23fc48708fe034267fc2bb199e171c341861721ea481a67cc345068e253a678c3f11f692d5619d8343150528ae514833f16a52836515833f16a915de2bb91f88f63146c348439987321ec41a0834d14190616250818499d7126c10fc51d043d339606180c50a91336e076920e861332840b1415182a20c2250ac345142904ee3458616825304ec09445d58a52175412d81e1076204ca2eac529093a175409983b303d51ec61a383988d2b1a543d84cd99e72096a3d8c3b90f61331602c816285bf0d1c70441f1893607c20c7c107031d04a60948038829b0b7c0a64cb59c7a2b4a0f8c6570d06444c0f84cb39b222592658c34706962a52656c7a5178d32761b080d095a30d840a884fe959f2f1418d8ace951f120c3aa801121fe0642436c2a1024621b2543c68f03c127368ad89bd862e21824c5c4a310d924f62e487b905e924d62e881e6881b0d041ae924b0a6605dc206408d919213ac3d881170119098627a82608f8b17143e241a589d61ec20d0c34d24bd02360d0808d034924b629e89da8e7f171439f490b867e497a02ac5270dc6333c0ee8055009a489c2b248f182de14843d648eb8b8e0aec14648e7814614b40d648e38b8a32f246fc6ff21ad235e2e888cf84a637ba37fc35d20b2482c86385310dfe05bc48048ad8632476a3dcc5d101f9177e47485df0f71229629381ab0392059a451c52518b10b2616490ba913f01742ea489785860342197c7a1065e464a449c1352185085615c80d0841b14340ed8215041a191c373883e8ba709149448246825f072c0d541138a56174c09784f50ac6044c0d5401b80362a1a446c01b15a121fe00d88de8653006c1944133803604ca2efc01b0bbd21de00d907c84c3006c13042a180360a82439c01b1a9121b600d91ac83f3006c0fc485d80362732428c01b22f5036e00d80da9093006c54748438036426a41fc01b1379061e00d81868c87006c321483780363d1a419c01b243520be00d91b09047006c906481f8036469a407c01b1c75201e00d91208723006c1c8469980361a62351c01b0d45201600d90b481a3006c0684039803600e22eac01b0ba91d6611e86148e8f3cd40df47178e2e19e2316c61d21b917f609687e08b57188c4d24555875e165430e861f131613f228cd0f70e390dde2708363890617f2093c6611a8103fe2e480a3052103f635d8fd10bf5033611481a68197127c1a9406f89da1d7a036c01b237101ae2e2908e80d30ec42a9402b803604dc093401ba17e006a014c3d31fad009627489a880371d1c28c8025019a00ac419801b00d20adc11e882f00d6217427480291b3501ae28c806f00d6))) (q (q (ReplayFast.packedGroup 6 0x51c1c883390b9217f407e84b58cc23d7207ec64d174e2eb43e782f500da03f42e78ba88723032c0a385fd067219841c8915d0cf23e543e988e50efa2a6408b8131110200cc1408bb2872319345d387cf05ea01b45a843398a5214120a3c147067219d418b84511abe468c4f34339819617240a386610cea0c5c2288d5f0f7217443fb869d06ba29ea0f0c4ed0932154a0c1ccf9174d051e0a380cb072207247d381830cc219d427684990a5207841d383388723051c065873703921ba40c1419b95220d2c4cd4147819607240a380cb0336060c3308ce91eba36f20c1c6610cea0e420a3c0cb0336171427684990a5207841d38511096a060c0a39082896b198425a8a148a2314a424c81e1074e198433a8551067307dc19c8d5e896b12d4674833989d205ea0cdc6610e6e07240cd8338872307dc6a08e5c8673028c33a81f71cba1e2453684970e2d066e352818518b60e443aa81ff033507262788362833719843c490691abd032e18c85bf0a22032c19c819b02ca268432681c905ea0d64549806d0fba23345cc91a3144107264d78a2507e20722288c0cb09e20ce40cd81650db907264cc89af0a2228a41d7878a82cb13c4293812d0dc606ac02681650392001e27886d30a7a001c2b345bf863216fc06583391342015433090dd09e21b7403684e70fb923369388bb319e22f123eecba714461f7446645bf81960ce40cd805507310ce618c8a2683370c64513819b0672032c330864d0872437486687e705ea1f043f984bf071601b40f5925d15260b34656856f232a41ac2568b930b7e2ea20cdcac10672032c330819b15c619e20cdc6610fa62e7c3d18ca51eba1e8c652864d133e359c0cd8bb2973f13c436ec51b0a7a1b72560c439144d2a4e5d68bc924e22e7a513c6750efe0ce43308d5f0cea3a2c66043398672032c0d283a7134228568ca8d5e8673032c39b89a115260ce20c1c183133b0d9401d4339862e29ea065c319019619d48ed8ac1142a032c1cc84e9133a289c33a864d060607dc204813500de0ce250ac31901961cdc8ae4137826e0cec50a4ac186322b04065867523b62d0609a8a989583032c33a84e903ed2a4e19e8dc08f1319d40fb84e51cb912d66ee8a9283232e4c68c8b948197198486e80cb1582064451f419b8efa066c44041918cc219e43e9906903fe12d427687888197198486e8ac1025a19840c886790fa61e8c0654ac19582198433a81f71abe39742ca8b629583198486e87370cc219e43e987a315811e2632681351f462d020f5c1eb0f11070e37381c30f69347e05f82ca9a1b174452347898cb2171c54c820f057649740ee813105260b04053419b8f122e64866819b20b933e63dc8bac99db15bc27e914105e533a6658899e95832b0467c419f833e20825a0c56f0f464bd46118495168133061d5817a994b32945d34137826e289a652cd69172520de0e181da832328ac54c8d5e802f005c37c4011832220dc00842c18b8e0b0437a828c97bb0d1c1a18956976317444158df9194a37fc2fc4ba3988a33a461f4b4d981635b45ee41cf839e274a511cb9307e22e8a155ca23175a2ea41558b4c80ff11e403f4b699452346a507c33b068a283a5a5ca21067e2d2a51dca3b19da2da25a8c5c905761f74660433997620ce45a84ac19ad22b0261cc47917c52df61a3833b12dd2d761a3834512811a0632a86808387191c0e14ae18a363432164c5c505911556272855488e30d24238476b867e366a035c48300d51c4e29587128b87150c3b542818a3e0a02062c0c50b852b5e3268ad68dcf127437342eb8ca60baa46dc64f0fcd2176339885c86230ea4188468191b61a02539c0410da92846071927c9323147c7cb498981be38aa491c65321b1210e53989228db7262490945c38192210a07fc0ff0b861b6a4c4c4e7217126164c48341130926264c4833f129125464a8834d067e26424a8ca1b06822542036c06d15c213845ae83990f6a191c38784e714212d7610784390a1a2b8e27387ce95c301b45708399136e436c8f08a2b13f207fc93c4ae180da083c21c850d11b21f3c7ca8a3e94232844511833f169928461a2833b142127ee4b8834d13f528be570834112e126de4db8a2d067e2d5a4dbc3450676286a4ccca23069a26624d7c9af132e0d3451049af868a0d1c4a3495992b228b41a689a292b30d141a38950896b12d428c87ce896b12d45a58341132d236646c8b570682268a46cc3470676264225ac3470676261a0e7c9af0a3226da081c5c7030501b60e784b500da497410782b70dea040a036c1cf153204c425a85c9023200cc10789590dfa497431d8647022e143438d83c900da393c2a1854101a112d60e786fd039e2d140e7820f0a1a497432283b50e3618ec3238a990262045c32690cd0fe601b427884b5006601e44c685311b02139c46c44b5879228bc7f1406d9b4e01b425a4a2f9c9e14f48bc49598b9202747ee48d7a0263b5c1e9900a919f19bc32288d71065168613280fe8617191431d8647074a390c2d641eb8c8249720e7c1cf21d20c2c0e78d5b039e16840f5907906c6360432682f506b2139c4ac8d61119e2c1a4acc64d21ae482c68f41eb826a098427a8523003a00c444a83b903d516862d08da71b0116860e785b1026a19bc276849900de32e43a7850d03b6025c10988330656) (ReplayFast.packedGroup 6 0x1fb4001863f032e3d6a35cce17131600e231fcf6907a63daa151c2a30c7e0f7c1ed8eee8c7f3b8c1f0902e85d720a409c82ea84b71f741da80970c7e04e4389889f04b5100e954848b006a100c8df86b903591f76295852d07691f564a89069129d1f3e76883cf1da51ee62ca8089072a2d623dbc59904851e9e20280d08f23311c4ef8b8f1856193c47b4789a45e07a23aed04f17ee30548e38c3c895b016c1dd40d79d963b347608eab1d6a0a7406b82ff0fd50c8e2568323000a00f439e9111190633f47904717856a4b8c5bb45bf98260ea45fa4029805216fa377c9df18262e3c3c88c2a8dbb277c6098d2714c11b663e9877d0faa12e44c287e68daf4aa41b546c581be0a5c157872b2432488493142f19f1e3f7c17f82f08c3711644a942619482098452c45bf8b7e3b222fed2050bdd16fe76283cf1d8d00a601483dd07ae3f52014c0291fb109261168248895b0c8c19386c50db20354256459580b601740ea44ad9e7a0f5c79d441581aa1a5c001438fa09a3fe42dd904085e717442c142eb876220da160c64507490aae5b38253147109861d68f93185108361298a40838711cc5fb41a38f92302a0b8c6ad0476273a0a3c65105ea0d641d6810d89fa188c3b340ff8ada2512036c67309e20554496400781fe001c0a3806d160205944bf8347114209840d1406d821a001c07f8b0102ca25fc5988347028e0ce458f84e500da13bc59f410d81fe001c588816512fe2cc458083470c9a2ce42aa8b1f028e04d40b88a0700de2ca418183f515de04320b8cb11166215545a08b1e82cb001c07f816502e2051c4d082eb03473e7c58f416582e2051c21c816482e3001c07f8b310e6e2c7c2728b39028e10e44fc849f1351051e07f8d8a823f0b0405381a281ff0834003864d01fe2bf40368b37023e186c2f4411f871e2bf207fc0ff041a051c003864d02e2070c08f81c91c0e27fc8d18b20823f14948c481ff23c246541d3864d21ae482c2b785c903aa42a421e8131059a044437782ab023e12b433b82f285570aac57b41c3800e051c326817105ea0d640e1820d231207fc8f080ff09e21b7486b920b232a15bc85482cd0b2a19dc83584ad055725d45728b1702ee18e20b8c20d000e05c417582aa82e303fc00386d702ca05c21c7c3450dae2812175c5fd13f108360a386751cba36bc32e8f5c83872bd49388af6828f03fc4d08daf000e03fc39b820d232a0e9c0d240ff81fe001c32685bf028e27e486687e70fa612fc0e18c2901fe16fc003814713f2193486687d30cea0bac4308678828f16fc07f8147000e193436b838f082a2cbc2b79195023e435c256867724d6497220ac007028e03fc2df86d7071e139408f8afd1136070c54c843924ba1f4c08b813112f62bac20a88d510660a04592411fa31243740ff861f03aa045c08f438f8c9a2bdc4478b1905ee2a6421c925d071e045c098897515ca23544198281162d1b5e21c82aa8b7f03fc19c814681ff19d407f8e5d0f123e546d740ff8cea07dc2748daf028e03fc8ca85ab874e078207fc147000e1d743db87a314e21ba42b78c2306a60e9c0ff80ff04190bae0369162841b2f74533834b12e1070e003820d00da438459b41478386001c1758147055619d44308595a1ba01b457f42eb8c9a001c0e1814705561f9c3ea82f7071e04d45a082eb0b2a25ec5978b0d140a2bac036810d166e05dc8709135164916568c481ff0a190bae32682f506b22bd46b48afc85572df4517417196ba27ea0a3c1c3000e1934096814705560bd40b887b523c20b340ff918915d62a6450281fd04ff0dcc13f42ab800e070c21c89f8841b43cc58d414795ea051c57e41c3800e19340e182ab17ba0bd41ac820c85571cdc33a81f716c636bc2aa8e5c841b2d8c6b48dae8387001c57a8afd14ce051c4b8834b075646520a3cafb0aaa1cdc57b40078632001c5e3820d0556051c0e1833917560bac4ac8b571a361fcc03681c9179a2f4c1ae8de085d7051c1558525025a06ac0b7800716ae08344db8a2d0c9a099e181840904cd070e0038bc7041a28b43308bc103862eac27286790fa6242c5ab41c3800e2f041068a2d0cc2193427486790fa6070c59389a28387001c5e38147055604d447681c28557001c5ce8147041a198415582eb1756139c28c45518faa236a175c00711da0982155c661178226dc4be420d8632001c0a3820d055619344d18b5700da07ac8fe907a841b0c64003814705d60aac3308bc111b208346a08baa841b23b409a820c85d70c641558007173a2f1c175814713422eac1d7806d179a236463d45118f461df425ac4fd0c4612da175c007173a2f1c3308bc10b2a2eac5a08146855710e40a341838b560baa0a3c0071b1503f623b81e7104235d42ff8b6f053606ec89940078632001a065c08701060a42003c0fd0196051c19c8661000e060c0e482ab1eba2f245b487f319590aae0368e09110e0aaa0c1c00701fa032c0a383390cc20e6433a91db21b9001e07e8147025a060c27886e3000e22920c1c14723c207fc33080cb067203f433a91db0cf241a43e98a2b0d6d03f606581470bfa193407e81c903062f244cf85d120f62d4a0c1c14701960ce42e480fd039212d40c143918dae1e9a0c1c661175a060c3fb91d90f4903f606581470bfa0ce433080fd1f5628fc86e40fd8196)) (q (ReplayFast.packedGroup 6 0x111422b82aa82630054094831c81ff03fc85482d9059a07540988123022e0054094839906ca2b5c19591d704be05c420280b7014a0a9423783030db621842718409004e2dfa202c3b5015a115c7e58f4f201210147f3445787520eb45f8444587560eb45ef4441816e029461480b2880b09dc36d432b802a0c761cc88ad1b0109865738c4681ff138485482d9059a07540988123022e0054094839915ae0cac8eb826101fd0a965c281fd14b105c618e8a4081ff04a400a81d52152191c320863b0c8a0b6407f832b23ae2b5c0b082cd0262045c1cc83650cb20ed4181840902e210140b784410b2a18fc1529209017e20fa220c4c90e8d101619a8b7f132a1c845ad42a58b2a0e9431f850b054905c685482d9002a0d940ea8161025203fc320832b23ae0ed412f839915ae1f9c3c090cd0fe6138408b86590a5e0294152863f211205c42d8801f08ae1eca0b8cfc10bba05c207fc12903aa045c091813121520b64195801523ae1384166839906ca2b5c07f8261816e129405982611c0e0c7207fc1d502c2138485482d90262045c00a83b5091618fc26480ff0792007c68f883e81ff122c2db8fb701fd0cae00a8440825300541b281350a1a076c10582130c8e18ec16d844521da475c4588129080a13b404887890d1e0cac26d84d502a635ac91f846b0eb21842235c445026a076c16d86450c76191c2868213041600541b291d7116204a420284ed0f121ee4195825f094a136c26a8153247e31843d944058dce14740c484051af9111600a8006888313841cc8d8086d708c42be4351869a0d144d34323879e402a18ecc1303fa2db2187c00723ad0c2e34187b085e32bb42678fa50ada13f46b683ad0c5a2c1c1a88b928587406476a83d720210a9633e860d04950a2e32791de816f0a0428f80b7007103fe6018be9186a03fc61b4283830a1e9c3214171984e220460740fb94c6313c5c88b4915ce305200ac0fb002a0e1c278823b046a09040b881d52152056c20b898d04d6150c2e941fb83f60a2a07dc01501f6246435640fba1d203ec00a891923c103ee5a28015123242fc1c38417050642a400a81d5009e20cc16c863b0c8e48dc1b682e101de08d412f86b518aa05840ad898d09b60bc46a587df21160a941e2879d251210dc0e980fb0eba0f6c537924c850746a400ac28321b60052141c283070d063e0c783ad16322ffc5fe866720ed0a26322863b0c8e3f8c26f86cf0a9214840d54283802a1ed414184170511099e19f826685472cbc5bd8c311386292a088ca5702222cea14ecd71180d0a2617782db002a0b0c109816302a625a4068828918b614b42544283a3c2005210dcc0507522fb20c7cc33075a3002088cc071706311200ac111002a13c44e74111802a0e0c278816b02a60daa06bc4eb034a0e4c34a4015802a19048548db3047a095200ad0bf002a1ab433d81a6802b00541c340d38bd2310a059c9d718422e1447b8b3c814b2d1c4a88e0d0ddd00561628015070d007e125859b0485005600a8c55003e186c06980a503aa076c3bd82db054a10dc1cd881e814b007c62a80150c36034c05980a481a7007404180890b7a10da052c79d056e02943f582130b7a10dc954857a816700541e58953002a19bc62a8659016642a418e820b042608f426382a2816700541e488af10650056874801480b319742b5401598aa105c185801f0b6e044469480b32152076c02c803304160a8492e877b045e0b0c154865b0c6e16dc0ff811706da0a0c140818f1e32005423692a912a6034c10d88510dae11041d283a701ae1fb414e83c30e2640fa14ec6d9061e2184273924d1f1a30341ae85ae81af045c270815d0bfa0f0c36e8fe1053a3bda00ac2830ef608bc2db81ff00b20b845358515155e13840ae84cb0bd600542fe84450646035a088c01f18aa105c18580b32152076c02c85b704160a8432c831d0b2a09240698a6a81670b642db82490c76191c45780330fd6083c6bc85b705de07fc088836d045e11ac95480d304360dac26a84e10bfa0f0c7f08ffb1f5a02cc810446b858616dc4578a6b155e16dc28a85eb08d6319a2fec65d0faa4372235c153099a11ac068430b9ab60c2c1058213072e076c32285fd0afa19ee11783868bfb19bc11e8c610bfa0e02252c791168d0e5e32c82ef10d90c2e33781d52152191c16d81310b2a0e5c1858f1f11110e5e3f4837e861708dc78f838e803f42fc185839705ae19cc32c86cb037a1ab438d820b019a318c701802d094a007c2638f32872f0c2c33982d7037a43a42458659019a16dc62a839714d50c2e85f90e909160e1c20b830b105231543f5820b042608f43a6867b098f1964263839f107d1d36177874d0cf51fae2db87ea905343a42458c550f9e0c2c87485b68db3193436c90c88b2b165426f47ed9d9a3b2c75c80b31dad1fae854824705b208b2185c41706160f243f5820b042620fa3f5c41703aa42a4098883286170e1c874848b18aa0c2c3e7c3b514d50c2e20b823d046e075485483b502620c2c019474d89a2058a00acfdb1dde3d447c59039002a411a2cac15d09a90e3e33788730b590a962ca832a853b0e3c4f9829d00f63cfc6578f20853b0a9414e8ffa8e270f64825448f88b6123a33dc5150cf60a8a31fc63f0f9e0f4c1ee900e8c7f401c76783d72005000e3a68c9507a6) (ReplayFast.packedGroup 6 0x39658e80ff14762ea2019c003002a0d94019803b0282196407241418066000c02cc0590f6903963ee83b502722a648db40598c8e0b02019c029074601640a08003072a030400a865901ca10e424583650b96077401983e909c231dc0ea40e5800610e4245839503ca000c0b880e483cb01642e5848b00520e8c0a08003072a03041f4801506ca19642708c7703aa06a60d4863e80b3000c1ca83a3005200540b291d706ca122c02c83c3202a40741e7900c83bb404c191901a83ab2bb4094814305e20eb419f8345026e2dcc5a741a9800605c611f91e0828316cc33440599a6219bc63091e0805300541b280030052048c01d80590a5a241c01588e3028101660018029024600541b28171005600bc043801d005a01e440d89070d1e148408c816500b2291449d891b11fe21144698855115105c60148467079217ca0a0c3c90bd5048e044839b005502965c28b3d14b20984604404985ea1ddc3b38359172d00a600a8365009200ec00180290a5a32f40528433025a06c2052c0030f6a04b43238645035e0e9401540498052000c72180490c7a18d47f4404980060224015803704ca390c024801502ca0e5406083650cb2475c3da91e10c820b3456b8171014a048c026c3ad201500a60018029009a004e0098fe880b3427c2f9404d8052013400188af0f6a191c32282d905b613dc1da83a5213e17ba014c01500060134014816523ae0d9400a816523c200ec32c812300b20304059900a8247180409187dd0d2100a600191e10052122c12d81408053138400191e108721ed402c80290bd5016639b83b4805300540608028809b000c3da863b009a42f4279804d80064784096808900560e54231804d0282123403b816c809b138400a800323c207fc3da863b025a10e4044802b072a03041d0802308c60d9402c804d0c7e1dbc80f896905110136026815f03521b3c26f41238c0a08fc31f405995da475c09483ad00b100a6245802906d61f3a014c1ff06ca166411f863f00522bb417d89f9024502de32780b68347283c5a5414181ca08fc0194131a132432a08fc34712a900ce56e8033205e0f54813403387b60f4481c40038006083c019853909e600ca056c5d1182900ce001803324ba190445180ac81d71edc12540ad8066000c0f580031532045c107850d002a0d941da811f000e02cc05685b7078617ac81940ada4ba0b6431d86410c8e2a6410788af0cb20b842c280ad01d63f2a056c0ad03f503ae13680eb04ca3d3c7f3804703ca081c3838313229e1b0466980d51f9e08d476740ad8dc2087400f863e8067000c92e82d90066099402440338006497432080ad002a316445785c9023200cc16c820f0a1a2a6408b8365023e001c09884311f8d04c616c86450c8e083c098814102e716dc63241418b9204643228647041e0f240da88cf074a10a43dd41318b9217ac1328291085217bc1e383a4823f2bb48eb812904260eb425c878307da0d643ed86790c3a13f2056c003041e143492e82d9002a0d944578007023e475c1da848b015a02ce2228457181102b6803904f0e8a3ec2001c003016602b4069c4f91a9902b60598003002a0d944578659015a22540ee84830b8a00cc341803b000e0ffc0a091d7246e05ca056c015115e000c4d080d3076a02b456b839906ca001c05291d7088a3d3c15584451c5e0e6432c90a91f96191c166863b1d6605c47f382771c0e2982069c0150006268456b80b3014a16c41da80d2814b001c8eb80a481a7005400391d7000626841b28445201502ce00189a101a61d9405940ff83463042059c015000e0e6456b80b281a7000c098801501fe001c00189a115ae475c05289a115ae0e643f38781097e001c8eb852501a607fc8c484a5050213c426b40d395ae07548548117059a034c0b840ff80061d9407f413189f20a1207fc01501fe2bb400189a115ae001c05240ff8006268400a839901fe04c41528539055707fc32787e72312427425f83ad16990a96003864f01670f0c8eb90d720b221f40594213a3ae139c094413181fe000c4d0801507320a1432780070fce1e0425f91d7088a264c32781d52152045c16684b502e104a68ec835706b62b92091cd81088a427207fc4f10005034e1d684b4816f19446f882ab1809000e85f80028167001c1e18bd11cea2d0a052cb85167a311c16982a4800703fc109820b03fe005409483990262475c00180a5016e0a04016883e814b2b5c220400381fe082c12f8131002a475c0948ad703fe0e641b283b50fce12fc05280b32196000c222919e8167402418e8fec814b00541cc812901fe07fc09891d715ae1f9c25f80b30426082c27080030c8a15cc0ed883f022e243c2378932800700541cc812901fe07fc09891d715ae1f9c25f80b30cde029425086830426082c1b286590006192441f82ef116102ce56b80b301a6311a059c4450f9a20c462540a595ae029405984451061000e2518031026200541cc812901fe2b5c3f384bf1fea0ed48eb81230426082c0ff83650cb216c433786b5079208c41d281730c7e31741cb901f059a0e440b8800308ae275c41889de8247005407f812915ae084c10581ff07320d9409891d701f6097c195840503b6048c05b8441814a4624059440587322b5c3f384bf23ae0b3416d844102e10cae1da848b209e401c7f5831d8b7e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a2057c367019e0d9411485f3015e08d411b8254816b147405a4107835a06c4083923c86a319343e983510aaa1bc42a8432b86562aaa1a8c95d24ae29f20c1c7a303050d361a5833d131d0d163d1832f9ad2012a195cacb0aaa2ae2191c9c913aa24d44e942ef9ada0bba18ecaa7075e2ad2178c5d7148d0bbe2748a1308e60eac6b48533083222dc1f14183875e060a175cbb503b90b6e63890cc85af139c1d482d6813f398455a405f813e017a16cc52311750b5e32690cd0fa6459433c42cb89ce36f2160c67523ed039627380e482d30554278816885571b441428f350ebd086e5b5882b0cba012c1a4821a81e7062c2f680f3091d0a960aa8162854724fc3b5834b12850a4635c80390c8e0f2426f428991761474142c49909da19cc0aa918684c305540b4886300a248aa12dc4f1160508be18b89ef004e2a0210dca3d149e286c19e8d4083cb2a240f2419f8fb60fcc3e9877d09ca067c700421388ea107a107c9ed069a2582106c95f24ae29fa105c34b067a25ba103c34b069225020fdca9f1a322a820f7c4e703b907ae27490f883cb2ae4565812714ed07760ee834b069225220eec9eb069a257a0eac17512b907062748b32837b13a456541b589d22a8a0d1c4e9034625341a4896283470d340d141a989d22af20d3c04b062e13a459841a3869627ba0bac34d069627a206ac17501a9063e0e680d0830306cc521417389da1d3a096c32f06a504065d08bd507e22eea066cc3513ae075c5e5400382020334001411f825a269c1a08b5a8203000c08f810082e33a5c0d6416588ea30e20abc64f0bc5004e0098c46828324ec41288d3108a23fc465891a827311d45c4413794c2465452c412d868e0cec4ca4111803a044208fc20b0cb21d4c0d38155045e08c40c081630aee19cc16b80150cb206f43a9815515b6485c44682a100720e7c26f4119853645d2088c031077610f2084c10902ad0406356800281ff0864060c56d0b2102de88d875e814b317c244407fa1fa177491687f280b30d445188351023d015608085fa809b2db419d8bae807703cc165403386ca475c46b402b807a0b52014caaf2125005e7d9837d1ffd004e5c2825314b1000e001801300aa004c3b280170bd6000c00a816506ca475c0b9401780061ed433780130006191c00b852724921b4c29e802b0736393a00bc12d09e22292009c003002a005c015801d0052241c3478165023214b42908917011200bc1db80330076004c522814103c900ee00180170056005448b89070a4214b43478119003a059401980c9017e12341db85b50b6605040f781a8806724ec48d88ff124e459c487401780661bf400a80030066004c014803b02ca475c1b2804d074e0e4c0ea801715ae029405b9020802f1f741d3813903b606ac166816f002e4082026c03704be00540b283650182004c8eb80a5026e06d40268142807700cc014801506ca000c32c85b50b62016421c816501fe14b403f83a705d60e541c98ad7014a00ec33e8171022202de8ff8143016e29746258ae7168501fe01980ff0b8a000c296803708720054014825f02ca01642da85b106ca196406080a5026e050c1d68e2f0cfa37d41cd90030c7e01fc2c682391f9d050e60985dd181d04de8068ff1075a048a07fc003006610e400a802902ca01642da85b106ca196407f83a7072a0e4c1da87dd007604e437c867d03b606ac11f82cd02de044400bc017188617746234017a3fe005c03f87a118ea17744db4111a02a40741eb8ed881ff05941b280c115ae0294222900d00fe02de64585dd06b226dc17a407f941a46546254059802a16d41874033806e00a400a8365000600cc09b81eb1af2016407f83a705d6050c05b8111034643343f981dd00fd04461b2902081ff00a40018059026e07ec07f407f80fe044207fc01506ca05940b981c10f6901660198003006e00a40f58d79026e00541b2820700b20bac05b80ff005200cc001803703d6016409b839305d60e9c1038d79002a0d940ee901523c207fc11f85031db20d643d187c106ca063a0eec1a3093e42720c7c0b707ae17e40ee4123982608345b64059800603041038033006e00a40f58d79026e00541b280b700b203fe515811105460bd486686bb0fe611e42fc807f8ba22f1c5d18b3880b301640018123005200cc01b81eb026e16dc1038d79082200541c4836500fe40347f390050b76113c1fc876d24320f0434386590cd61b2c8f0823d047e0bbc7fe8ecf1a6a3dba03fc2070066000c09b80c1006e07ac00a83ad23c207fc03f835301fd03966068e1a80b3000c107805880ff1e8c3e087a124160eb40c7891501fe01fc072420f800600cc103852d080606a600a83650351081e0018037006607ac09b801503f60e9c0a141fb802a000c0198aed006e07ac09b80c102520eb40a141eb841e16820a1caed0c9e133c0a18c8b06b2077432782f5236626da0eeca1d05e904de01481370369075644487b4826f0f240018029004600d4018838f04664782019c1dd00660e4c0ea800301820054091839d006e00a409b843903cb0d9412f900b20421ecc10d83ad1c3504de00a8439026d07761e48032826f0504290812915da050417881f5143a04dc298872e83ab00cc1e490bf0b6d068e50e89b70b9e28320a0c14305e20cfc1a28a1d026e26dc0d1878d169d) (q (ReplayFast.packedGroup 6 0x2d140f740f3804607fc0cf831712e207740798399041a09c2079c19f062e25c40ee821901e609c210cc801100e25c20eec317004607fc4ba83af213a2d14103419f804607fc4ad81dd033e0e644b1820d8cba0eac274856a820b04146aa41dd8ffe256c01181ff03ba201c079896283bb297c4af40238006013c01180a70ff10426658834312c9029e0ee80a70636008c08480a70c9a2594562847309d22a5a084c1090046013c06b8dae82eb17342dc4109814e008c18d896515660d1c16b40a78006029a061c2272349029e0278023133e32c4053864d1b5e1cb429880d7177a433c8a140a78006013c011899f19620b5c5d3402382ea1ab40278a1903ba042410681750432013c276872d0da2126432b8673109e07e432e82891176380c06181d30d1e1a2401191ed139e029c11c823505263acc86e80091f9a06d210cc04f03d608360ba80d7009e042410682130636139c54f421389ce2e4a106c04f021205d4036820d06362a7c6fd8aa0841b265c5c98a8d172a046c725410982ea1ab4106810902ea013c18d81eb0da21cb41e085310c9a47a4866834f06ae1ebc8f682190452164c542420d82ea0424027820d0e5a14c48f4834f23da1b441e0864d219a1ebc10c8593045203cc5df420d809e04240f5c2c11b01042608481dd8d5a05d20b5c3af096d04260ba80d7009e05d46c084e103ba05d40278d8109c2055408490e50c8e26340ac88630a8205f206bc0d70da104260aa91a50e822c0c11388b90212485c26e816b00ea318a0eec22903ab41bc3238159038f0d9c8f6419f8bc2257a0c1c97302362c1a0bac04f000d03ce27483ee81d329941a08956816f045c0b9404f81d2000c05b804f01e62a941a589aa809f013c00180e909d227241a58ac481e703a400180b718e209b4027836d21921f643e886bb20b203cc0ba886915a6219c0c1417586960c8a079c0e9000602dc3858c70816f013c07480b721662f8a05bc0f3016e3602079c0f3056e05d402785b10b8e1aac66d81c681e719740cf90dd016f13a4270804f01d203cc001864d18662b1418b8165165e1dc439686d105520dfc05b84651aad067e0ba804f01d2000c16285b105d6360412582450dc2098c00481eb13e105d633a8175041a05d432e804f01d2000c32682db21ba1f042748c2f05e230ca0bac2c5009e03a407980031b0213a45628317039e2cba074c17509d2075402780e902ea1384079819f17ce077488f419f833e0adc0ea804f06da09c41a580e902ea1384079864d062e43343e082ab0426343459842ab89c22ccc109cd85055508362db82b704960914370879683ab03a40ba84e90006013c5518acb009615bc2e88816833f05d4001804f034605d4274819f01d205d427080f3062e013c0ea8be71616077647c872d0da2055429883c108ca43942ce80d115a22f920eac64d219a1f9c3e084bf009e03a40cf919714a23434527419f81d2013c0ba8003034613a4001804f0c9a0bdc1f5836d154609c44f78acb011e2a8c1d5821281d31c2c0ba8003009e068c0ba84e9033e03a416280f3009e0c5c58582eb039d067e0ba84e9033d073e6c28288833f03a4027819f21f20bac2ae8a4c833f193417a8359232e03a6001804f01d2067c55140e982ea000c02780f3009646541d384e101d2126454340e98cba000c32690c101d20d3c79481a8833f000c32682f506b20cba0bacd8102ea0d2c19e8987009e0db46c08175069609c486487db07e61f641af87d3097a1e8c1774175a1921f4482c87d90d763604001836d21d205d40ea885710b22aac13681839762012a0bad0c90fa6000c1a240f381e6013c33a813101e605d402781831b020d2c4d590c9103a0c8a0c1c0f302ea013c0018ac515a62a944b28ab3219236045c0819e81e703cc027836d03060e7402781830c9a0bd417b83ed039e0d64027818301e60db40ee84e906b235a45ff41dd89ca0ebc4d282710c46278a0e7c4e709d22f620c1c0f3009e05d4001836d03ba36041a5827104da197486487d90fa21aec82c81831362202c4048bb1039d060e3ed83f30fb21aec3e981831372204440680fc83bb36041a5834903ba09d44a3417582ea08341a6804f0cea08341a8c1311b010836027817506da08341a8839d869613a41384351809e0d44175870b0cea193436d82f504060d6484e87cd075629d21a8c04f0cea26f2106c04f02ea0db46c0833d069609c46ca8555130d05d602780030c9a03cc5628aa512ca2e042398b870e1627c2079c04f000619d48ad90c90c9a1f4c1a8820c809f05d487486ad0ce613c412d89cf070e013c11a80f3029a04f21cdc4f104b6273c01a807502790bae16285b11de105d6874800302ea17b40c5846d0a6206941d3839905d60e443824399968a000c3fe880685d72d1417583990723193432e839087330c5c8818a0885d72d14001864d0cba0bac1c8d1eb1a9e1dc2175c96b15562e1c4fa417580062d141c88c7103ba07bc17582750cc205d44b942eb83de0bac38e439187220c5c1cc8b1b05ae2c321cccb4507220c5c7cf8b0713fe0e5e10191ce8723000c1c88ab305ae2a921c8c39100062d143268f9f153e257c4f5847518d90e46874800315720b5c555438f869a361a1b5cc8700950d6e6388d80850743243e982eb1b0109560188282806b00d46a44069893a) (ReplayFast.packedGroup 6 0x36042eb83db112103a6645896721b9017e0da805f015f028c296817101fa1d0202fc1b50e6e017c0e882c10576006c32e86790fa61df40ac81ff0572077412280f3044e09540c3405f836a1cdc0aa8673003609b402f841101460b0407e91a5061a02bc4638e9319ce03a406a8ca681fb190431988c680bf06d439b82c10cba19e43e987a300be193c8668bb505ca03f20ded1a5037a091a0dac1b5005e007401680311432318c36881ea83cf0eb472a41b5836a0b040f381ef8a5222ea0f3c023041221fc28e81e58e5a1b4423284ed1aae47b411889ce80bf140c3e6805f063a146473041598cf21f4c3d187cd189a017e5cd8aa68037017c0f282bb0b62171c2788155006a43940e082d902d2008c1469063033e420c0ac801a838313c40e089cf047246920b4c5c700060844119823f234a05a40e0813c83cb2d1433a85b700be075611484f103a9017e5a2805e82f743940bd84da8133055427686d10e5a0a1487283cb0a3a212202fc05f0b92079415d809904662faa04cc05f03ca0aec04c85c903ce07bc14641e7a34a0b7431986410ce6053410881e70a5a19f400841ef8dea46920f3c673000608cc11f814d1aaa0a920f2c15500060264160805f0cea16dc11490a70c8218cc46381b482f70f2c068409980be172429481e10da21cb445d83b10766166c6a885b11226208a02fc00303de0b040f3805f0b8e16c415d865d0cf21f4c3be81e505260a3404c81dd01e614840c28c190a8a203a079c17b01e60c6c0fd41dd80060b0432e86790fa61e8c86e8c4d05ca35b40ee41e580060b0433c87d30efa1e8c0ff8c4d02f6144c311856d09662f6a0bdc1e5075a3a3a02fc15503de0ed40f386730cea16dc11490a723da053493686410c660b740bd823d0482017c1b39217018e0a420bdc6750b6e08a40aa90a705ba18cc320926d0ce605348f6921f03e6090c0bd807510460a441e486990b5907ce33a85b70452429c16e86330c8249b400181ef058219cc0ff8211040e07cc427882305220f2434c8c6083e70eac2b585030c3a1ea41e681f2840f2a6c4d441f388ea205c1f185cd07823ada0f7c73703cf000c01181ff047e079c50c82c11351079e0aa881483cb0eb41d58b928383190431991c4837b01d441141b5943236020d4c3670ea1069e43284e510bd03f655c80fd156905ee04388bc81d305843f040a5802a02360128da3004a1cdc0d380e90e1609b41b682b706fe0d3c052865d02f60cac01281932192434c3e987d90fb6176425e86bb07e6023428c800115610236864808d0fa5029607481a70e160db40bd8317014a197459085191625029618b81a9014a09d458c40a5804a064c2aa865d1116029433c41a9862e2c1c0d482e71b01069e07481a7004906a632e90c921ba1cec3e982e50c461f1a0d3c52d014606b493486f681d303a40c8c737004903a60748da30049049e8be90c881fb43243ec86bb06e21f4c3d1865d0ada322c89f85d7079e163a074d0e902f60e1c154821b1b01028609580a08017373473140019aea208449b86fb126a079c299853701c60a6c15791070e5200040058b610b120ff420d40a58fb60fcc3ec86bb0fa612f437d80fc811b2ed454f4025800e005401280e9014a02341b683170c9e06a2012c0e9062e012c0c8865d024e0092074c08d004a0644294865d0c9e03a43f390d721ba12fc2708701034e193c8c482e319d906a60d484e904e223dc540408d802a06d42708025032214a432e808d062e012c0c585ed06c614c423690b110ea1a8a046c0e9036a00942708363032217b4236818b0a6202943278b45037a02345948a011656080c4bc408d8bda11b40c5853107220c0c4c08af107ea05dc04641bd872229da0dac191073236020c8c003032205ec0018191004a0ddc0da831700961cd48d18b4509ce27aa0dac02503221494270865d0d46223c7ae88a08323000c5a2828282f719d44e641278b5605ea05ac53d049d02960038b4500060294012851f054606440da83170096049c24d80b513223604270879f1dea06f421284270239049e18b804b0c9e079409385d1234641ec4f241b5800602940da81a309c21d7c3cf81c107d20e9c274878b166106d600182a30cea21846c041a3854636020c8c003054600946c084e10502147c26b40a5800e1c2c012873f0c9e0a8c0528191062e012c32e830321ba1024274822e83230294012873f0546197432782f521ba0d642748b3114060d4a052c2c5004a171428f84830f8a06442d880a5086a10042f941a18c9e080c833419f89063aba093c2a312ae257c09389628323120c57088950a4a17141648615086a10044024183841e0d2c1078349129503a610580e8804b009400340f384262e4c1d68190804b00540c1819f01e60c5c01181ff161625cc1a58024830703cc5b190e9033e03cc18b8b13062e2d144fe820712e6008c0ff865d03421f043f981a30306189414541a38bda062c23685310bfe353c34f4183862e008c0ff864d030607ca0cfc0f316c603cc0cf8a690cc2008c0ff804b036a41a20cfc0f314d2198442d802303fe201c3e58a9e81e703cc1b6800681e7001c079802303fe07bc01181ff009646240cf865d03fe41a41a987a30f8234340d1870b0379067e01181ff231219748348399033d07be1a591ce83bb2b1c2aa8ab4833f))) (q (ReplayFast.packedGroup 6 0x456c0f58b03022e068c0ff82030db60adc6c2824b00ea03ca082cc0f182a0794601400f8046002485f81550ce60be41b68321081e006c114905f02a205ec27081470c9e30546018909121a11e471990d511221dc40dd8535001d01361d68104804700240018023210a0134086801b0266394c89781bd015e05341068a9d22b62ab41bd8d6d0f364802106c56d05ce0d0c8ed894517410136026820d075a31ea106c04d075a00240119085037a000c61b81a715b106f60aa82290b62217435a8075198a06f203fc5b1108d013600d800900464214601820d0166171402682bb0246303c105807f18250136842922300062aec0aa8a41009a080c607820b0f9a198c35e420d8012006c0119085232a304a105c5310a66141c5fc4123857608a42d8885d04220912026d085045216c482d926d1f0a304c5b6922302460b342e6825c8047006c0048023009a000c85f8209875a04ca026d0bf009907c6101828a839f11e40f1404d809a008c00d8009039e0eb40f841f98cc6175c17a85c10a1107c60048c03181e079623c864f03c7175c448404d860e08a4011804d0036002432791a5039e190431981e503f2231c27083ad175e078c60141e5839e0eb43278baf18061dd452041cf875a3052011d0bf0045041632787e70f020bd41ac84fd0c462442011c01b00060024011812702660414086cacd06862f0a082c003225e09b4082834310f2035a082c8f301ad008e00d80030012073c0868023020a31ec61b410589c60412011c0091806008c607410d839e013400d800903ca193c17a8359021a13840fc41e58452000c3278baf1576300c23c9057148246940fc80fd09c2078e46189ba834f138c0d341cf801230f400d8c1509c6000c56f81a78c9e1ddc1748048829b2f441a18ad882672ebc1a18aba824f2f5c1a18ade81af11e43978bb7231a138c3b187990f822dbc1f3855b0bfe018406f837b037644e2026d0bf0916006c1da80d704da000c00480b3038604cc2c282291fae049c54d804d029a476c1a1915a829b1d6c3b187c107ce17fc1bc86c4824f006c00480b3076a122c0e18133024e4272099c5b7205d049e004801b01660ed424581c30c9e435c90580d704da0be42c2822903f23f5c27081e302aa47b41108f87069e1c34388831321420c9c8938629063e1ddc0c68b6c820b193c17a87e706b21e046458c0f1cf62b6206bc00901ae07e433990bd03a1035e00d8009000613cc059912f0209006e00d812701ae006a093c4f5030e175200dc01b024e053416281ce824f049c00481a70cda04cc0e841a7826607ba0a6c2c50299049e00d806f034e08a40a882848037049c0f781270036079415d85c70512407c64c861483cb0024093866d03a317ac24585b7078641240e1d04f038630f200dc01b024e07ba099c1870da20f240994105a32a041409b401b8cda006a0dad195213a38dc025820314b5068e32782f506b21f340ee8ad880371cdc00480031f4e049c05f81a30035069e0c3849909da05cc01a82608347193c17a8359017e1f340d183ab146902fe32780bf1c6e29720d1c2030af22ee4556412789da07e2074c4fd0c3a47aa05fc64f221238dc56c402388f2037200dc3ab17e50026004801b01d2007400181b511d200b405f8677004604f412d4023803a00bc001821711d2008c29280bf09c2158c298856908da22540aa8499034a07bc1d384ff069e049c42090b11079049e3f187f30f460744611804a817f00740178003042e23a40118895005a02fc09e8839087e11b41c382a9024d02fe00e802f0006085c4748023031614c40aa81ef113a13fa004c1b5003603a400e802f0006085c06480c7017e02240418031005a021c33a81a303ca13840d3813d0046396436d83bb086e124416282eb001208e402f41a78006069c4138675118a045c0f841e581d2006c00188271b0106d600d80e9003a00bc0018217036a079440984e7105a007401782170106021c4748023112a347c2788f4083cb23a401181d503dd06d600181b5034703a4090c84d018e0a12082d109009503a60748015003603a409081e502e2068c27082070a4a0e1c011823b0209081e2b1856902aa273c3c9829e83f7417c0bd4105820a05b20f9c20303b9079633a81e50346456c0d184e1003604840f28b03022e0a8c33a81f183ba080c36d41eb8ce605544ed90e50a8a151c06841a38242006c0d141e5803605c20eec64f21e104860748da301d20774270867302aa061c4e7816721ca01d414f812105420d8401c8255230d077639b801b21921f4c6c08bb515f242944858a7e83a31e8c2389117191d03a6001815501d2006c0b881b58582006c3748d80830f0b7406140e989e243940ea80e882e305c40bec1ef1b6e0b7411591a482e31cdc449867301ae008c0f881e482b32b6c3a9401b8006006a0a6cd85013103ce3398035230e128c01c409f84ca2dc200dcb450035017e0aa91a50be226344318e03078a05f200dc05f0ce208a40a6801b0d6a47b456d83290379017e02f806d09e20554339801b21ca027c2e386a50576184c3e2861708ba22cc8fa90ef0d32421c3198740813f017c0aa84f121ca027c47480e984d647d42a180d0813f017c16c80f3013e197c0ac90e10fa61e8c0744159859631ea04fc967013e139c0a340f38c9e0eb46de809f237a) (q (ReplayFast.packedGroup 6 0x42140048bf108e60532022c009000242140098123188630d45e581d715aa07bc099813102360114610851f1832311c29887bc808b04243b0403180261c2c000c031002600045a2876500122f2c753871f15aa07541a18044806300c40008765001232d427881d5030e2b3c0b881330bae139c734850f1a8901160fc8c42806303fc000c0fd008a002433a80310e6e00043fc813316aa0b5a000c0450cea00240188737026203f41da81930916004c13682b7070a0d3c0008c33125e24ac5f790d30fde0a7421584730a6e400408c8fb8800319d4098864d21921f4c0008ac50dda2dea000c16506da09b4864849321a61f6c29a85370bb60fcc2ad90c90fb21aec00085ff11f623f483a4031808a00240188dd9014242ca018c045001219d400982b70062027a07ec1871b6e011433a8013001204c40b4817d196a376423c80091bb214b40aa849301fa14c4299905b183206620bec0a30b920adc8a44169801201140c38db70cea027e098838f1b01000623b865d0cf2124c3e987d90fb614d425e86bb07e60002042c7231209011604f8085217e002456a8bcb0686055438f8c3517e211dc753801304da0be42458169027a12ac2718457076a3e1c3bb8b75008a34220b4c00915aa2f2c1a18bf11d4e075c0a688190265053639685310ab1021604f90bf001202140098c3515aa2f2c1a181551d4e1c7c07e905b039e310a042c009013e42fc0c38db71d4e1c7c61a813108f20212084d0c5110102866588109133d027e00482f906da027c85f8c49186a2fc423b80a102aa0c8424580b3076a1cf47c38fb922223592050c013056e00c66c28030813f002400982b7217e30d456a817d1b0a061c098809f170a30244eb80a11842316c06882650fe1008e0118e91151504ce0a68c08810b275c54b8bca8027004c09981d50012285c0998085001205a456784e709dd03fe6d1818701fe05c41cd40858266004c0048a170eca3a9c56a8765001201b461081d5188602140e4819f97e233c4623408580121d940ea8c431796021462441718a4621fa0a8c5d1188d04ce00981510a4613d41034013826605c4009403180620a120cccbb306362afa0c5ccb321921f6c1f981990fae062a0ccc31b0236392c5d9418b8ec22afa099c01309d20024099417b88fe10ea050c11b0e4a0af2009d0bf00122b5485f800914b20d240508c490ca606f46218013188e15c42ee871880631a0c32b851d006222ea050c0a102f605c685f8009158a292c1a4817106a105ee05090bf001230d20b4c00902e205367d08ba6827b275c39b8c08814342fc00480a115aa13a4099ca831b01028685f8ea7001202841148a83234a47b4166834f001242cc52c8b8503fa311a050c5f50012061c05084e1026213a42ea81d0814311e405083492166078c62140a194aa45b452c406b8ba2012a014c5c70226028c24180a1005201aa093c11b06061f9c2038781075a3e6a086c9df0236304a06bccf72261027612982d10692193c0fe8d4f034102261a481f280fb162c03e8924810b0d0c0fc4049813a03d2018c4990aea21fa016c64f075a0122011c33b067a2a7200dc1770319003e33f83b903d10026001800f0036209c5a2801b0006003c00490bf11ea0d0c43d401b801e0224041802d003a00bc04280030012006c01190eb11d22d1443d88d3104a12ec10b819905a2045c09e8ceb098a0bb40c5891b0c461ccc29881770f0d008e85f800f0012008c00780c700060024522887b124e026448783ad034d006e00d800f03aa031c018802d003a00bc278815518c606a4431401ba17e003c004801b004700c4016801d005e318c368810d121d006e11480c7038d003e0018009001e43ac011816901ae008c00790eb0036000c004912f1ca604cc09385c705760eb454783b50382395467f4127801e008c87580030012035c0a6801b0266049c0aa84f104d6059c10491f5022e14442988ab681af008c00790eb0006002406b8169968a01fa011c00f0036008c0a8c0ff020b000c27885df073503fe11481510ce2055427881fa80bf171c30b8613090217ca01ac4f1006a061c15d85c70f8a09940b4828c8047002400d800f0046035c02f80ff21d6171c3278baf181e2db41ab86630aba2f7c3fd819e80bf008c06b805f0012003c07fd0eb00060eb43278e37020a2b6202fc00f21d616dc00d8009175e303c60a8b6d06ae198c2eb91d10f92160c3fa81ff08da13c426082b90b8603fc02f41058c9e42743f382e9097e1e0425a40bf860a1e92011c0090036003c01181d521d6072405990eb000602fa079c56d03e1008e00790eb000600240798a9d15be27dc545835703aa2b642eb8663004503ce004800f21d6006c00180d7020a2ebc6078c1514822db41ab89b481af0754007402393b245ca007c01b0046003c85f8009000603cc87480d682eb2aa4545834b1329035e001807f04da05d419e8879159a035c56f417597222dfc46880d681e72aec19e8b6c81af0eb406b407f80fe27dc19f8a8a80ff0d2419e8a1e801f0024011801b001e42140c3807f01e604361d6864f1c6e051c2718c36820b0eb405f40f3830e01fc16290851b0a193c6078c030cc615745ef85c5041611fc0ba909080ff0b14001870b05d601fc03a8216801f0024011801b000642fc0aa8187001e16dc082814709c2) (ReplayFast.packedGroup 6 0x40400188528203033400083171109033685f80cd217e040400188788203040485f831511e5040e09780d0820342fc00a887912722344381874b07161bcc49840cd8002229a048c001014a000c33a865d012204640cc84e51c290246000819080df342c67d85f71a2d00c62e287428027003c6eb85c9034a13ac0098427084228cc2b340138002003c4ce86cc801f1cdc000800f026a028475381590026068407e82f707d611cc1d5841907d2003c39b8499043e003c09a8013034206a429980010e6e06840ac84731d4e0284003810105ee03341f583ab0831004e007813502b23a9c0008737014206941d391190da6004c09882f707d604048c2401380022674081400f919200c439b8001093213b4037817301221a3c0b6816700a2054c732800f072604146b5923f000e3abc009410589aa39c431d81db01420564036855d01fb04140da8ad480631cdc37084ed02da000439b86e1040a087409a815903d60efc1c991c3074e0284276803101fa0dd4003815683d713b40d2879f034233940d4853308e607ac82140cd986a03342ac40a19ca6009405041f1967a30d461081211709004e24581c3002627844d989d113be1e344e340f3869203ca0a7c3b50776015c0a741ef905e15820f5c1eb07be0f6c77641eba05a0f8477041e98a12433446e41e5869646520f1c4ad02c5075e04e8001014a01b20eac34b2139074650280a51415073e0008b3c839311e45db8b8c8347068c6f041c78a6645c20e0c35d22c106f60008870836b00046e3414d829a2b7a0d4c0010c05069e00091dc834715b42eb87f30fea1fdc3d184c119dd068600081f6833f067c85f8acc833f19d45628199800202940fb4195800604c20c5c00115d2000c54090bf062e2dfa0c3ce6b07a639520bec0011659013e0278a0a814f104405341718b76012a080c0070202180c3bf83f11be505a62ee804a8213042453c416580022d1a0acc0010efd032606485f281030204225813c809f013c59e415797aa46545e5407d8ba214b42e4807c82ab06b402980e181da03820a6cad3011b023433a81318002114202ac15502ae2e945228131146e1c2c02a8bfa82630004098833f16c904c658c8159156205943298131029a2fea0aacc0300022c6418b815482cb0c5c601415982ae00545d2415780022c6418a815580062ac202acbfd1802055402a8a3682ab193c0018ab1069205361018b5e80ab2ff42eb836d0c9e198c00186f715620d3c284833d00aa2ffa070c42f01c21dba09ec57f14221c9a099c27b01a9047668a8d130d2101f62b780a3023a11b403e4131948a2ff2046c001011904963aa914716e101a61ab806882470fc430c40d78c3e3ca204ec09d0002000c421409d813a2e2a02ac7a50fee1aec6f7907700aa0bca04ecc43013a193c0008b43078619941ae869d0fe61bb406b409d8e160272090c66506ba3ca204eca5d18962e2c06b809d188502be33280ae81af005456c40318586035c018411980023972084c98302362c8a082c0011b5d024e364809281ff000438a40fd81fa03fc75e83d51d7d03fe1eb83d91f7d03f67dd8ebb07c23ef206bc3e107b2403a063c0010459030e06b8cf712d9030637285168167175c3329059065a378417d80c0815f009c1ae8d968157000404fc0a5000d02660008024810b1abc361861080db000442140698ca60cec2e886190dda435c3f9920b0d421404384405f8ade055a027c203000629e2022c3e9094d00e610182d1067a094c41887a10f56482c1fd827f066500d624c8cb90aa630d408b83a700062b3401c89d1069600d40ff804f11061ce201cc4990e1d00d603489270a52126466c80350072000c5668cb9022e30d41a580450f421eac905840700be294c2e4806d166a208c061406d80060be40fb82b7051a09347958b7e80bf080c027c00105da0b3c59a40458932154c1d38c35184630ea01ac125197100c676883d51da500be2bd85ac803b11a405540098c9e06d2000c0010012056400a8009803a000485f800910d6239418d8932803b00040188b4511d21ff401a8229148a007401780091d4e24cc10b804f0a4a47b4127834f0a62479a018c035148a0004063800910d62304499891f067a026432e8030806b00d45a2800111d242fc00e802f001224cc10b804f03de041201ac001001221ac460833d0002002485f8933123e24a432f812100633504481400180060002009c1951f3a065445f8f5e8003004c00082bb0b8e011401890e903aa070402f4031800201148428009006a00c405081d505b23e7c09940358002421402280131d4e002456a89d706962d1403681d51842310c16c8035033d011604280450002421400980090062376439b8123015e13a40998acf0ff2438423983a90fa61f643be835f09720f9c08b80710549021601880450012004c000908502462b3c6598dd909d243843e987db0efa0fcc04287f9120a450c54a85310e5a04cc1d4810e810b00240009085006201140098123159e376427490e10fb60fcc3e8905902aa32cc33981ef0266062c28f8bcf0a621a6c2ab8bc6808b01140c98001210a004c0048c351d4e2b548748bcb027a0d0c05784e317e211cc62391670622435461083e91ab101160009085001230d44eb80311796075c56a8ea71ca601145f8809f026604c40598084813f)))) (q (q (ReplayFast.packedGroup 6 0x343ce84d11cfa351c22681fa801b329c0178dbf1cd600340c340878166329c0438e55030e0f7c2648e92816719542db40ab84062a72043c655210216dc0178dbf1c7e39ac006cca70082002471282990d1a195c3458d930372021c2258e7d0ed20e542108ce724b6003408e4087994e002471280df042100be0ff846d010a00bc64880870782015434686550cae196407e81190a061ea41e683ed07c613840d3879522be06a429e8562810f002470780df0cb218bc31586550cae061c72282330b6e31841ec8dd10b0a1734726829724ca0e1c6bf8325026203f408c837d231a06840ef855f03763942017c6570cb201748828087192602ac05e826d076a10440174087816601740438c97071a112c0048c89220a07fc346862f0c56195432b868b0cb20ed47088411022210b405e828f18d60934653823318c232042e68055026203f408c918d025a06841fc882f02960602059c657076a196405580bd04da002432a8411085a03546658ce7046616dc661858519760df436240ab80ba3332043c657072a10841de40858caa195c32c80550349020e32a86570cb2069202ac009070d013e32a86570cb203f408c83af02b100be21680d519ad00b61ef8e5480430bf4582401d8caa19640d04009810600b401782410012225c02784e122b1002612082370156020c004862f0c5618c406783cb003a00842ca8dca809f013c1a7802d0106021c15b868d112e074c0e587ad010900be0168083010e0b14055868d0cae1a2c02a821b194e00bc749895302c2006408e4055809e00b416286550106021c32b82b70552192c32c80c50166305455d8a4100aa0d243b940c5805a0adc32a82c5069e0004325865918922b5452c8b3d069219940a8850881670eb405580090cae329c72a823500ea1ad41dd40ab805a020c0278087056e0d3c03880010d1a0d543f481cb22b21eb427080858002196404280911506437486986930fdd021632a86570c96196403f81f1028e2c8c0f58bf88107000420b802c809f0e0c016402f801218bc31583cb0b5234c45878235250100b6004862f000200bc15d85b1058e179c04280d10caa195c325865901fa04640ec86df225e06840d383ad0eee00b487d801905d206a42368a9d030a21ba01dc6550cb23d9a017c02f00760aa43ab86550cae196407e8131023207240d0402f80120aa434686550cae196407e8131023200bc11e82370196013c0e481a10dbe13c40108560809f195432c8657023203f4004862f0c5614c400e872f042a1b7c0d0402f8caa196432b8119026203f4154868d0d1600bc29883ad0e5e39540d083b50dbe15040888214805f196432a81310caa196432b811901fa1a3434583ad039239540d083b50dbe13c408881ee804318bc31580db005d002600486550b6e020c32a865900420274004804f0262175c2f58ea0809f0aa432a8659056e013c0a680f314c5021e34684f10d45013e00086550bae12bc2fd804f01661efa041c0210caa196456a80fd056e29641a48009189202742eb86630c9607a2010c0090bd63a8432a86590042020c0eb8c3e8107020c2e88c408107195432c81d680431774055827c8013196415d81e70012021c041891d1b7e38146738277019220f441d85dd1d4100260f38021001221dc06281691a0d002601081e7001203bc315863110ee050c062833083cf0904004402180120904162802103b3195432c80fd0dbe0242010c0210012076411d82bb0caa054c6df8de51a8e0bfc02741d98c5618cc8b741698af6119c60d414389a215ec84b4009858a0022042c0070109002600480210576195432b8659023203f412380bd1c22079a042c2bb0caa196448e84bb1b7d002615480210c1e08f430386550cae021404e800918fa36649128dc3003216341ee8cf31b5a36a4019c05b0b79002632a8033010a027433182bb0042183c30386590976013c004915910ee0da48a991371c720bec6ef40098cb21954897809d0d1a18ac32b864b09c200241e084c909a22f3c10490d7065a163c0a18169028e248c24b81d88013196432a912f013a087c11083dd001203f2110cddb1d1a163472f421f9902324c2c68caa838f195c1ee83d71c8a00641ca84ad1a090216003803388c2008611a82c5046e000432a86570d1608b401b8021010a001c01940cb8d16032c68f417186760d5c299830320da3ca40e384090c4205c4199421b89ce086a10ec525022108262b68571188d068e5c282031515053e0d68c53036104a6708814e802f005c1b983751f5d04160e2820881a700045d380030232034c5228ba881a7034c5d681290345034e5d380d3012231fc5d740d3820a034c5d741058006041210dc4e900a904f63179284819b033409e4219819a367a10bc0cd0d4d084e0668a10842303343bc420f819a3402106c0cd1849082e066847a841303344014207819a4c2a0fdc0cd0b0107e6066917483ef2f5c8eb8b5b14621f945ea40b58a3602d20f9c9d7186a10345c241eb80aa04845b6419b8686066a0edc317164906d60da827704f637b20dacd9d04e636820d2c0fd075a04620ccc45b031d06464f085d113bd05b6328830282af00540074101955a25b404789f6819b00040ab8101019a0c6c001884a82af033418c8100820b19d408c41018202005400080cd014a226418b88688203) (q (ReplayFast.packedGroup 6 0x338c0998dba808f19640048e2101be17d432a865700862ddc74c86c70c0a1acc74e829b056a0db40d240338012195c1da8e51070e013a00ec01d1a0e31e40048c890caa195c32c837d070e058c06980fd075a00cc648401d9946004434686550cb2007464f805518f2158c2a781a0803b00240ae8387003900b60128f44803b196432a80fd0cae0464004927f18de1a342788091075a3d14648919b03610046008801d005a31cc6e78c9e805b0024006813b0d16185400e802d0022011c741815d0032342a023c009001a04ec3458615003a00b4008862b0c620f5c1ee8047044a165400c8d04808f3934268801e805b34fc683822518a1007e7228e4907ae324200ec01f005a00740e28e8507ba328a016c0091c320f74644401d8d160024006813b0b6204fc683879d0c2a007c69e8389006e018c2fa802d1936328c64b801d0826011c14b80c71901011e22382070416052c29983f6805b0f747428e73089a031c1068dda803f0024006868b0c2a04ec09f8d071a7a00dc11285b11c9232447078e51088e071410680c71ba10076004801e8023004400e401fa4ee039c644401d801a326c00e87951a150076004868b0c2a04ec315863124de08942ca40118d1a13842b083e1194601542a6801c801b007c00482430cae011c0168c9101720ed4006868d0d161964708805d006e0e5405e843b002232dc6e5402d801a011c64d802d0012195432c83cf1926329c2db859700cd011e016801f001a19540468ddb052e011c724926f07a63a0c72f8e890b6e16147248043001249dc5bb86bf229e088c17f84d11a7d011e006801f011a376c00492770d1a195432b868b0cb20ed405c8e890b6e16140238e1100ba00dc1ca80bd087600441438ca11bfa342c66982590d2d0236016801f0cae0f741eb808d1bca37446ea83b5161222ac1128411198636646f4829b0bee2382046c3d707ba00b400680090caa196402389dd0b6e16140468cdf0b2e00bc72b408d8d1a195c3458659076a02e4708805d115600dc1ca80bd0876004414388b91bee341466982590291011e00f8046805b007c00680090caa195c70c8c891b9249dc01686bf229e0f741eb8e0f1c26389445582250b6e36849338f72805b00241ee8e0f0cae0f5c7098393161212b420a401f801200b400f80b3049501ee03d82ad026101ee32a865901562f2a016c00103da08cc00f80090491007e00680090caa196400f802d194e326c2cc8067995600be2fb8387026100b6016826d003e003400486550cae1a2c32c802f0b36166411982932306019c7468e5f0536114c1e983d913123924948836d06f20ed409487690d7e046420883891ce6102c87d83f680cf195432c83d71cde0a6c2fb898906da04c2017c00d003e3a240178ea10b3e4a02017c62f0c56173403385a2805b007c006802f005a166c2cf8e891d42019e03389dd1b7d019e2fb829b0cae0f7472a83b5161210444708ce6805b0034017801f250216641199183005a39bc1eb8e8c805b195c0168e5f08a60f4c7249291076a1afc3608411081647cc04a8cdd0ed239cc131838d07f216ec6fe402d8caa1964016402f803e003432a8659194e326c2cc8233195631f4016c5f701fe02348da401f801a00247128e191912166c1eb8e12802f00240da8ccb197e09bc663400d801a00bc0048655002e00b42db8067193e01ec64883d1003e324a03dcc7d193e002434686570d160ed421681110526016c23e8485229a0342033c655005e005c01680090b6e007c0048657018a0324058402d994e36fc749802d019101062cf92a71035005e0068017005e002432a86570cb200041258387048616dc09880fd023216642cd80670e5e06842af8dbb1c42399c74e804106d206cc10b4067800214c46968d06802f00340178ca709e2005a023c0090485005e32a85b70012005c12180090caa195c32c859b1a0e0e1c298813101fa046439781a0802f00248d7400d808e005c0178c7d00121384006824300120e1432b8c791ec6034c64681b919120a6465386550cb216642cd8cab1926114c03380fd03f209e40a3401780f60034017801702c6002400f8009070a195432b865901d6069400480cb1c2602b472240cb8012032c7058d771c5234ac22982a703f5032e03092910d7e02b47168d7f1cae114c10940ad8cae19641da80b9085a32840c992910d8247cc020817919a21b5465d401780f60104023800d005e00243198c5702ba0e04121801f01d602b4003801707a638b47078e571afe06e410b401780120e0432a8659002e34141748a9c815b00241c08655005e11b432b864b0d1619641d383b5085a348c14980a1000e098c098813722ae07da03dc00d005e002432b8da11b4a0a640568dad07a636a41da8421085a36c465f844b00f606e46b740ad8012007a023c0ad005e002432b80c5008e327c058ce1d1cc60f4c72683b5085a10440998ce0808f002432b80c919123234649829900ce0f4464883b5084210b42088c9718d6112c02380d904f602c40dc8c788193002432b83df07b2391470983b5085a10440998cd6818b31f46d683d91b7102b6004800d005e007a043c0ad1825016e32b821b226d00b6346868b005a441402d87950239003604380b3194e38fc74c800d1d260f6401690811cd500360048e25194e00bc6df82991b26) (ReplayFast.packedGroup 6 0x8e400680090caa19641c3802d00da020c72b8dd11a6639446818d7f0bca0a6c17f81c50067038c10c4021800a195411f802b0b6e17d411c80090d1a195c1c381b1004216f46834021805a00840418cd4805b00240418e0e8043003400480210536499c6f4402191c21044053802080570014006862f0c5618cc11c905b0b5a0f040058055000a01c400c846d07ca0d7c3ec87630f46195432b8659010603f408c8c291ba234cc86482ff168d006600680050012195434586590c2a00ac0b08387003201bc098402b8c5618c426c401f800a18ac32a8239027900362e6800500e2002434686550cae196400683870106046400f84e7219235143ec853106be3d2c2b2401f800a196432a8009001a0e1c03b80750cae0464041868d0c5618c400e802b02c2056c2b18699003e16f426d402b801a00ac32a86590cae00241c38119003a001403b80830d1a1b8c016815f0066159422e8ca90206007a019c005001a00ac34681ab0caa196432b8009070e046400e807708d2063a016c00d00561a340d5856302ce042c29e81148057196432a8009001a0e1c0108001014213c400486590caa00341c385cd0d1a192c2b4836308da22440984021800a195c04183b50dc233546bf80091c1e001432c865500ea195c1be8f45134e340c0cb8dab1ab9007632b868b043a23a404b8680801b173400280090d1a195432b868b0cb218c40068161070e068407e8119231a0244098801d249220d408881af0281007632b8655001a00140af801d1a0e14c432c8009070e173407e811903424634098809100ee01d404184e100021a6400f83bb072a00ac7058d2b1aee0dd40108b048057196432a8131000200ac58288ef004234dc6978d3b01023472015c37306fa35ea010c00500121a2c69282fd060208e4134401f8002002432a8e0f1afe34cc716837d0041007632c865500120014006838701fa0244041815f0002119c00580411ba2383c6bf8d3306fa0bfc582400d8012195432b8659001a0e1c0d3400d8caa1964006809100aa03f2006c6570caa19640068055034203f408c801d225e013200ec00500ea195c32c80831c9a0ed41dd80a3085a22e400c8d0e801b0024002868b19c200740068292803b002470e8001003a36e413d838700750076002800d847e3a4a005c0050cae442a002c0050016134c00f400b805a007401583d907be0f84006800b0906397a016c01d0cae195432c80328057007400686550cae1964016802b090600ce02a81a6805700ac639801d000a195c1da8c9107a2134c649402d803a0034004868b0276185464d83d507b6324c1128c90805704fc00fc5a7003b002400e801f008e324200fc657076a0024006868b0056007c216861508be0012015c01f0cae0ed4004800d085a16c409d401f8cae1a2c1da8411003a002432c801f1c2202f401b8c1c803f31ac0048c89001a17d43458c7d0526238414b82951902098c642401d8012195c00e801f0056387472683b516120e4c2088ce11c2204cc6dc402b8992001200fc01d000a002400f84c91c39007e00e83dd003e00142648e82803f010c002801d001a17d42648e931b1a181400f8e94803b00342fa80090cae00741da818700160f7402183d31cbe384c3028d831cde007e14d82d48017195c1da800b030e001400685f50012007c707855f241218146bf80ed1cae335414d802a803b0074016800907a6384c006818707ba397c3028e6f053617d400483d31c26010c019836d010500b600581870cae1a2c3468111000a0034004801f1c1e391424380df0c0a395c266829b08a634cc93081991ab9007620880090cae196400e8e631c2600b42168cd701aa09b413d85871b5900b60048e130cae1a2c3468005001a04ec30a8e5f099a34dc016843b1cb6015c22183bb006e00f46ea820d036e360a01ec599018d00b60e38e5e803b195c345868d02220184006800907ae00742418031005a14ec7398037089600fc01e8db4807f00dc6c480091c32001400685f50cb2272c02480cd0d3238d201ecd890012386493b8061000a00342fa9291019a1b1c71a86b30d320194024825f1bf900b66c480091c32001432b83950ed212b47088cdd01ea342c6da8699033a29cc71a401d8cae02e41eb801d0822001400484cd005a386469f803d1ce60e543b48e1119ba04cc6da403d87ae002470c800d0d16185409d865701721a3408883e9089610ec02b83bb006e00fc2cc803d1bb606cc106403f801238640638ddb041a06dc6c4403d800a11a434686310a92034404d8188805b195c05c83d7003a10b40028657099a02e43468659005a04540d68308805b10b42108657000a1a2c3468111001a151c0bd401d8822001400680090d1a18ac3188e831c3a120c210842d01be39dc670803d09b635ac27d81890dd6064c04940118b1a0272005c00b07be4872002c009070e195c00e8005010a00441da80091c1e394434686550cae19646bf81bb06fa00b4681815d0ac6069c726402d8cb2195407e80010cae00fc0398193005900460088005001a000403c815308fd00160048005008f0e1c041403381be1c5a002c00d00220074683803308b200240238e0f01be000469981c5199237440208e570536115408280050421011e68386570726078a019c0090cae38840198411008e394458483931c22))) (q (q (ReplayFast.packedGroup 6 0x844ef865311ee009e05a80088043001c4ef82d10ca630ec18190d7080e00041768b47021a10340184005800e00140b282f9000e2d1c33280210006012c3298a61171e0cfc8f582670a6223c4706401f800e2d1c2e88b48803b001c00182c5002e0adc00f80250406007404383490ca6009c2ef81270321009e0038003058a005c15b801f004a080c00e808709c20eb428187a907da043c0088190803f001c53185d114c100760038003056e01fc16280170ca61f9c25f8087004a00740a384b1191e1b6a00ec007004a194c3f38781216e0adc00e800708de009200ec6db075a080c7cd401780d60532003c001000d00466d182e10226046400091d71d220014012801115e6149c170864f21ae1f9c17a920b0f020dbc0c6816f159206b44738117011605641d7816b22be107424a80450011004600091d705c2199418a8005000200941d68011026202fc5ea4011803a007c01485c705761cc44ce400b80024472002c005019e0004005852709e215a42b1853f039a22940d680531e3a03844ce8010800b13c4000800b0a4e15a42b18027000a004400b88a51e3a2672013c5270a7a053c45280ed085e04ac054400b86aa0e0c2ef8527019e074c0e5800b02aa305a012c027179600946d180330012275c0178b850ca623dc0e74033816a0092018c6ff001100960008b3d004a07cc00484a10066147c5c2835d005e0cf401881f50f860802019c001167a00940f98009006630244eb8b85186a00bc19e881917e100c61f48683170a0d74017833d188e18640188c4880672e14017833d0ca6237a017c00315a90096017802480631714008402f9b462d1461a8b85004a2964000802f15ae3154753402f967a19941ae854b067e099c0f891eb02de1484920402d8ca63a02015c4ed0d61009e1b68025800603f200fc5c7003d00865a3835d171d0016002830a803f001463b401d800a333a00cc005118d005e002917e80230014348400d8a3e0022005c005238a0e0c63b810706aa1fa49348009025e15940b080c0800f001c052800b002a0032005c0170022029400584e91bae374a008c017002202d410d400d968a00341ad4017968a003400580a500120c5c502897b15d605dc07b8b38801b1cdc0068011a1921f4c0058b450d6e19d41a4831703a1003627085df0435002e00a90e9014a0dac5694009a17e0024000800b001a0294592400d800600040528dea8013000c0048b45035100260018ac3184229241a48009072e2f82004cc2100122eec0008b2d062a000c561400996f2000459682d3001a30b42e280090a5a41cc615856f0022292419f80270e9212fc00a8ac30406448c6e28bf880230afc092400d984200240068b790c9e29240018ac305a205f44d68c2a801b01f46154009a17e0024005c00303510026000800d001642fc61080030c1600240088c2b0ade174440b893d17c1004600690bf001630840088003158600245248203002e44240ee83a7022e33d200bc0031586080c4e38be10756023c09c4011801642fc0018ac31842271c5fc83ad03aa080c5a28a48801b42fc0068c2d004a307a005c01100150036005800d002300940ed400d801642fc610870b217e29241018009231230aa005c003217e2b0c0128abe8013000c004834b157e00241a58099217e2b0a004c18312c2066c00489c7137e002c52289c080171c2c4e282e5095d00260008977062e2582002c00b001a001400486570d16004430a8085002e01442de801f1cd60f547444017801a002434580110c2a195432c8e491cae00bc70740118016138400286550cae1964078801108b201540d3811909ce00748bb80d080230024008804700310046002800b001a0024317862b0caa195c3458011046208fc2d286131a2202740728ea0802332a432b83b500160034004868b0526004400b805b0062007c71240118016003400280090caa195c6e18dad1b7e007c11c85b10062366410d80108033003400280090caa19647228e55003e0e1c11c85b11ba201b42c68e56802f0004005800d0012195432b868b0cb20ed4654829300b60e1c018800700f600ea005c005002e057c00680090d16002c3098005002e056c11f86550cb238746dc8d0f00020ba46c6838706fa03f404f8a9c8017005c00280090032007c005815f070e020c7264019802e4a5c0024017802e3a4c0108017003e002c00c4021801a005c74a80091c3a0a6c6a180050d1617d43098615047e36e411c8ddf1ac6488439591c919c232a400cc0851c99005e00c800d000a002434580170c26008400680090d1600143468ea11a8e3894744829b089205846c9811d01f2083a010c0f10abe422a00bc021003214c40068005001218cc345801f0c2a08fc2af8161124208e403a90e90b62469400b86570776001c1b2865523ae020c7164017800a0034004868b0c2a11b4038862f0caa19643188007013a005c1d283a707ce1d8c3d18c8b01f9005e004868d0caa192c3458423052606c46bc801714a6255416f8a30803f003400f4021899200660108019001a0024345861308da0014317862b0caa195c32c83870262020c07e807501ba39540eb85bd0b450086002823f04720034004802b004236846e18d211b763664679829b05fe071422a80331add00ae31580050c6202ea010c019000a01d40108ca90056) (ReplayFast.packedGroup 6 0x360028031011a018c1ab870900d21864350816f001a0fa4015401980be001400586510ba2006400f807d219a1fcc73a803c803f01bc00cc00500161744328807d219a05b43c787f308120e2c0e080670016001403e90cd0fe617441ab87a52276048c350862107d214c431c816f012e029a005c00100160b8408c800900160b84011809b00520c3c00c8653003e00dc0fe8004803f0c3c18a8653003d0066187800900160b8401186530032007e0368013009d006618780090052002c0178315003e01ac00c805300d2001200fc2e10046194c3f38781004a0ebc00f804b05d200d2014c0990017002c001805a8017000c00540138cca14242e880048017004c02e80570046378c86b920b011500260018de3008600240058013033e01d486690d70fe6482c014807100b6000402b812102fe023c02840299bc602aa005c043000601cc0148055001600b401240298086011c0018043068601546f190d724160b441a19053049a23ac01281ff009500260018119008601540018de30012004c03a805b06ae00a4032848300b60d5c0098075013e14c460b80aa805300a4298809e805b00e40024009808601cc1a180550006378c1ab8011005a0bdc90583ed0e1205bc02c84b722be125430f80a1233a0022039c04700870094001805d00de008c02a8de321ae482c000830f0d0a0934025802503fe080c475804280cf0004027406180020c3a02ac05500bf000c08c405982360202028c531015900f6000803c808f000402840358c9e142430f8e6c805714c4054400f8566011c39b802b03fe009402c800f067201cc01a4059968a011e00182b3005607fc012807f006b4624002402b805611b42f682b300b200ac03d80470e6e1434009802509da078401a83a708f200140f28060808f143402c802b08da0acc01285ed00f6017c02381e1074e442202fc19f08f2053202cc2b3004a126428684ed00b2017c1d383ab0aa6056202fc50d00b2019c02f82b30e6e01cc84e802480cf1434159873700b201cc0128067001d017e159873700e6009402f80910129017e39b81e1074e0acc039805e80b3143402c870b00ed019e0f083a7013901661598087004a01641d383ab00ca019c05b8088805700ac2948505056607841d38737004a0014041919480ef0acc0f083a700b3009403f809c80570acc39b805902e600ac08b81350d1e028c042807681471cdc159800f056e0a4c634820480ef009403b80918756027203bc09503ba019202cc2b30e6e00941d3807702ae005402c809c80ef0e9c39b80770566009403f808700260d2c002858b00c101de1d382b300bf0274012402f85c204c2014c013005e435c9058091004a00a4293805b000a01dc3c28d53066e0fa402f409f804a0bd41ac80e881230d3c04890c100b902461ab805a811f05bc304805a8103027c0194071800614ac29380a50102023c0488de3023201c40d04091800614b40ac40818006149c04080a4811f000c01140818a660682023c04508f2011a038c1a70561005e00b802e80bf05bc0544055875a009200ec765000601546d1838707060d3c5a28001011e02146f18665003a142202ac1171191012e02f8004802f005c0514029802600bc014807100ca009404885650ace028429184e100aa020468c878306de3ea41f8804a81230094009807101220194042846d07562dd2038c0130156017404280710d5214940a2856508da11f417a90d70d7641640578057193a35cc2ff814c815f199400b869c815702ac02d40ad812e0022055c013010a0c0c204800100ae022e04590548013095c00440a984a20022053c1bf0011029629080088143146c004409789420022029c6830011004e02d80050026002475380a9029a025c86b920b05ea0dbc86687f3004a15bc02980a70152053404b8ea70fce130c16980a080a702a40a6870b00ba0d5c05280970b8e009430f86270d3e0cd4829853102de09342dd87ad116a2404290806501023de402940138152053404b870b1d4e0bd41ac805d06ae004c0cf80d702e1004e054814d0e1600940098c2900a902a62fa8017014b029475390cd0fe6000402b81c100b5029e33280a0814b2d1401140a3800a016c05780a18002015a04fc315037902768ca80048017002c017409b85a20b3c01e4099807a0c54037409780461c2c03f409580ca080c03340878e16003a029c02502b201cc797811880a30c5401e4005800201440028053062a000c0254007800e021a008c0070021002e003800a804b001c0124093800e068a048c0070201023e0038108811b001c0c84023800e008a01ac0070069022e003923280ff001c03f4085800e030a041c00702e90206003927a80fb001c08f4059800e016203dc007038501e600380fa80ef001c81e4075800e44ba039c0071ca501c6003887a80df001c5ad406d800e2f5a035c0071629019e0038a3480cb001c5564063800e26ca030c00713c101760038a9c80b7001c5454057800e29e202ac0071575014e0038bd480a3001c5a3404f800e2c12024c0071481011e0038a62808b001c5294043800e28c2020c007166900fe0038a1e807b001c579403b800e2db201bc007141500ce00389a68063001c4ca402f800e27da014c00712d900860038982800b2d140038001168e000c5c78a61067e012c0128203000a)) (q (ReplayFast.packedGroup 3 0x26c04982ec800b0044329800d067a0004002802106ba004a002c00324aa001419e865321ae482c00d8026800b0cf43298007000243343f9800d008219941ae8004800f0094329833d001a17d423c804d000e2242008c011002b2d1400140058f4a0012008c2e100fe0044012865305ea0d641a9800480230044012820300920b8403f804d0089003600690e9000500360018b45000201e2004c015000700240018194801701340124003800a000c005805f0ca21744019806f20f6019a001c0090016006402f800d0ca2002c00180aa801b1944002807d0606102486687f3001a1744030811b0ca20bdc1f680350049) (ReplayFast.packedGroup 1 0x42fc0078009000200342fa8015002d00060028001031600ec00882e10106002a000c003168a0004002803f05c2004404286530fce42dc001801d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok45368 : (runProg 6 (evenMask 217) (s45368,get4 s45368 0) p45368).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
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
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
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
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h36 h46 h52 h54 h63 h64 h76 h80 h84 h87 h93 h94 h100 h107 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s45368 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4064,Z7707,(R u1 Z3 1)⟩,⟨Z873,Z5214,Z873,Z873⟩,⟨Z1899,Z5771,Z1899,Z1899⟩,⟨Z2905,Z6480,Z2905,Z2905⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4316 u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1102 u54 54),(R Z5333 u93 93),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2064,Z5978,Z2064,Z2064⟩,⟨(R (R Z3123 u92 92) u128 128),Z6672,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),Z4562,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1351 28),(R Z5439 u117 117),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2310,Z6136,Z2310,Z2310⟩,⟨Z3471,Z6888,Z3471,Z3471⟩⟩,⟨⟨Z623,Z4963,Z623,Z623⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z5573 u93 93) u114 114) u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2585 u54 54),(R Z6320 u80 80),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3710,(R Z7263 u52 52),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4112,(R Z7796 u52 52),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),Z5236,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1951,(R Z5826 u114 114),Z1951,Z1951⟩,⟨(R u57 Z2941 57),Z6522,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z291,(R Z4356 u117 117),Z291,Z291⟩,⟨(R u7 Z1145 7),Z5365,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6016,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z6710 u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u76 Z467 76),Z4654,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 (R (R Z1419 u12 12) u20 20) 28),Z5470,(R u28 (R (R Z1419 u12 12) u20 20) 28),(R u28 (R (R Z1419 u12 12) u20 20) 28)⟩,⟨(R u126 Z2384 126),Z6178,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3527,(R Z6915 u52 52),Z3527,Z3527⟩⟩,⟨⟨(R Z675 u46 46),Z4986,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1703 65),Z5606,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6358,Z2659,Z2659⟩,⟨Z3775,(R Z7304 u80 80),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4244,(R Z7840 u52 52),(R u1 Z38 1)⟩,⟨(R u84 Z1015 84),Z5275,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1977,(R Z5854 u114 114),Z1977,Z1977⟩,⟨(R u121 Z2960 121),(R Z6596 u52 52),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4400 u93 93) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,(R Z5393 u117 117),Z1224,Z1224⟩,⟨Z2186,Z6048,Z2186,Z2186⟩,⟨Z3352,(R (R Z6791 u52 52) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z514 u12 12),Z4922,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 Z1510 62),Z5500,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u107 Z2432 107),Z6216,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3585,Z6955,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z720 7),Z5031,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1765,(R Z5634 u117 117),Z1765,Z1765⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6396 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3827,(R (R Z7481 u52 52) u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4284,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R Z5308 u117 117),Z1049,Z1049⟩,⟨(R u71 Z2018 71),Z5918,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z6636,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4444,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,(R Z5418 u93 93),Z1288,Z1288⟩,⟨Z2242,Z6086,Z2242,Z2242⟩,⟨Z3413,Z6860,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z587 76),Z4944,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1585,(R Z5537 u93 93),Z1585,Z1585⟩,⟨(R Z2501 u128 128),Z6268,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3651,Z7064,Z3651,Z3651⟩⟩,⟨⟨Z811,Z5054,Z811,Z811⟩,⟨(R u36 Z1836 36),Z5730,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u63 Z2839 63),Z6436,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3873,(R Z7632 u52 52),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4077,Z7772,(R u1 Z7 1)⟩,⟨(R u84 Z891 84),Z5219,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1920 u117 117),(R Z5777 u114 114),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2914,Z6492,Z2914,Z2914⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4328,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1114,(R Z5337 u93 93),Z1114,Z1114⟩,⟨Z2076,Z5986,Z2076,Z2076⟩,⟨(R u126 Z3198 126),(R Z6682 u52 52),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4581,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1388 u92 92),Z5456,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6148,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3489,Z6893,Z3489,Z3489⟩⟩,⟨⟨(R Z646 u93 93),(R Z4969 u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1659,(R Z5578 u93 93),Z1659,Z1659⟩,⟨Z2629,(R Z6330 u80 80),Z2629,Z2629⟩,⟨Z3735,(R Z7281 u52 52),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4200 u93 93),(R Z7806 u52 52),(R u65 Z26 65)⟩,⟨(R u84 Z952 84),(R Z5241 u114 114),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1959,(R Z5832 u117 117),Z1959,Z1959⟩,⟨(R (R u57 Z2948 57) u61 61),Z6530,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z296,Z4364,Z296,Z296⟩,⟨Z1182,(R Z5369 u117 117),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z6024 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3321,(R Z6716 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z476,(R Z4676 u114 114),Z476,Z476⟩,⟨Z1455,(R Z5484 u117 117),Z1455,Z1455⟩,⟨(R u126 Z2391 126),Z6188,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3546,Z6923,Z3546,Z3546⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5005,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u36 Z1723 36),Z5612,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2663,Z6370,Z2663,Z2663⟩,⟨Z3782,Z7384,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4254,(R Z7848 u52 52),(R u1 Z43 1)⟩,⟨(R (R u84 Z1021 84) u92 92),Z5290,(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u7 Z1987 7),(R Z5860 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2964 121),Z6610,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4407 u93 93) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1228,(R Z5399 u117 117),Z1228,Z1228⟩,⟨(R u107 Z2220 107),Z6056,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3372,Z6813,Z3372,Z3372⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z4927,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R u62 Z1518 62),Z5506,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2451 u127 127),(R Z6228 u52 52),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3593,(R Z6980 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z742 71),(R Z5036 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u107 Z1805 107),(R Z5640 u114 114),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2818 126),Z6406,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3833,(R Z7520 u52 52),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4291 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5316,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),Z5950,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3046 121),Z6644,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4453 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1302 28),(R Z5424 u93 93),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2259 36),(R Z6096 u52 52),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3427,(R Z6867 u52 52),Z3427,Z3427⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4948 u117 117),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5546 u93 93),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6284,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3661,(R Z7074 u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z828 1),Z5197,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,Z5736,Z1871,Z1871⟩,⟨(R (R Z2872 u117 117) u127 127),Z6446,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3877,Z7654,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4083,Z7778,(R u1 Z14 1)⟩,⟨(R u84 Z902 84),(R Z5225 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1924,(R Z5783 u117 117),Z1924,Z1924⟩,⟨(R Z2925 u128 128),Z6504,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z268,Z4340,Z268,Z268⟩,⟨(R Z1127 u94 94),Z5344,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2081 u100 100),Z5998,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6692,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4624,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1392 u92 92),(R Z5460 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2342,Z6160,Z2342,Z2342⟩,⟨Z3503,Z6897,Z3503,Z3503⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4975 u93 93) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1678 1),(R Z5584 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2635 u52 52),(R Z6340 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3741,(R Z7293 u80 80),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4221,(R Z7813 u52 52),(R u65 Z30 65)⟩,⟨(R u84 Z999 84),Z5245,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1968,(R (R Z5839 u114 114) u117 117),Z1968,Z1968⟩,⟨(R u121 Z2952 121),Z6576,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4372 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u20 20),Z5375,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2151,Z6030,Z2151,Z2151⟩,⟨Z3325,Z6755,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z480 76),(R Z4687 u114 114),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1464,(R Z5490 u117 117),Z1464,Z1464⟩,⟨Z2401,Z6200,Z2401,Z2401⟩,⟨Z3551,Z6928,Z3551,Z3551⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5009,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1743,Z5625,Z1743,Z1743⟩,⟨(R u84 Z2699 84),Z6378,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3787,(R Z7453 u80 80),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4262,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,Z5295,Z1027,Z1027⟩,⟨(R u7 Z1995 7),Z5874,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6618,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4415 u93 93),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R u57 Z1242 57),(R (R Z5404 u114 114) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2224 107),Z6066,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3378,Z6849,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z525 76),(R Z4933 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1554,(R Z5514 u93 93),Z1554,Z1554⟩,⟨Z2463,Z6240,Z2463,Z2463⟩,⟨Z3610,(R Z7029 u52 52),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z749 71),Z5040,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u36 Z1820 36),Z5645,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u63 Z2827 63),Z6418,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3858,Z7598,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z141,(R Z4300 u117 117),Z141,Z141⟩,⟨Z1078,(R Z5321 u114 114),Z1078,Z1078⟩,⟨Z2038,Z5960,Z2038,Z2038⟩,⟨(R u121 Z3059 121),Z6652,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z367 71),Z4462,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5428 u93 93),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u107 (R u76 Z2275 76) 107),(R Z6112 u80 80),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z3443,Z6877,Z3443,Z3443⟩⟩,⟨⟨Z603,Z4953,Z603,Z603⟩,⟨Z1609,(R (R Z5560 u93 93) u114 114),Z1609,Z1609⟩,⟨(R u57 Z2518 57),(R Z6296 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3670,(R (R Z7200 u52 52) u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z845 65),(R Z5202 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z5741 u114 114),Z1879,Z1879⟩,⟨(R (R Z2876 u87 87) u127 127),Z6457,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨Z3881,Z7659,Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4104,Z7787,(R u1 Z18 1)⟩,⟨Z917,(R Z5230 u93 93),Z917,Z917⟩,⟨(R (R Z1945 u46 46) u54 54),Z5820,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2933 57),Z6514,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z287,(R Z4347 u114 114),Z287,Z287⟩,⟨(R u7 Z1137 7),(R Z5348 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6008,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u63 Z3231 63),(R Z6702 u52 52),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z458,(R Z4636 u117 117),Z458,Z458⟩,⟨(R u28 Z1401 28),Z5466,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2347,Z6168,Z2347,Z2347⟩,⟨Z3519,Z6903,Z3519,Z3519⟩⟩,⟨⟨Z657,Z4981,Z657,Z657⟩,⟨(R u65 Z1695 65),(R Z5602 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,Z6350,Z2646,Z2646⟩,⟨Z3759,(R Z7300 u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4232 u114 114),(R Z7825 u52 52),(R u65 Z34 65)⟩,⟨(R u84 Z1006 84),(R Z5271 u114 114),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1973,(R Z5847 u117 117),Z1973,Z1973⟩,⟨(R u121 Z2956 121),Z6586,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4390 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1220 84),Z5379,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2162 u46 46),Z6040,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3333,(R Z6777 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z485,(R Z4715 u117 117),Z485,Z485⟩,⟨(R Z1472 u61 61),(R (R Z5495 u114 114) u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2415 63),Z6208,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3568,(R Z6938 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z713 7),Z5018,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5629,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2731,Z6386,Z2731,Z2731⟩,⟨Z3805,(R Z7463 u80 80),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4271,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1041,(R Z5301 u114 114),Z1041,Z1041⟩,⟨(R u71 Z2010 71),(R Z5894 u80 80),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6628,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4432,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),Z5410,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u107 Z2238 107),Z6076,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3386,Z6855,Z3386,Z3386⟩⟩,⟨⟨(R u107 Z538 107),(R Z4938 u93 93),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1558,(R Z5518 u93 93),Z1558,Z1558⟩,⟨(R (R Z2478 u46 46) u64 64),Z6257,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3644,Z7059,Z3644,Z3644⟩⟩,⟨⟨(R Z779 u12 12),(R Z5047 u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1827 36),Z5710,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u63 Z2833 63),Z6428,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3862,Z7613,Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z194,Z4307,Z194,Z194⟩,⟨Z1087,Z5325,Z1087,Z1087⟩,⟨(R u36 Z2047 36),(R Z5970 u80 80),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6660,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4528,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z5435,Z1341,Z1341⟩,⟨(R u76 Z2287 76),Z6124,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3456,Z6884,Z3456,Z3456⟩⟩,⟨⟨Z615,Z4959,Z615,Z615⟩,⟨(R u28 Z1617 28),(R Z5564 u93 93),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨Z2570,(R Z6308 u80 80),Z2570,Z2570⟩,⟨Z3689,Z7232,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z853 65),(R Z5208 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1894,Z5766,Z1894,Z1894⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6468,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z3885,(R Z7685 u52 52),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4068 u93 93),Z7769,(R u1 Z4 1)⟩,⟨Z882,Z5215,Z882,Z882⟩,⟨Z1902,Z5772,Z1902,Z1902⟩,⟨Z2908,Z6484,Z2908,Z2908⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4318,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,(R (R Z5334 u93 93) u114 114),Z1103,Z1103⟩,⟨Z2070,Z5980,Z2070,Z2070⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6674,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4568 u114 114),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1352,Z5440,Z1352,Z1352⟩,⟨Z2313,Z6138,Z2313,Z2313⟩,⟨Z3472,Z6889,Z3472,Z3472⟩⟩,⟨⟨Z625,Z4964,Z625,Z625⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5574 u93 93) u114 114),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z6322 u80 80),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3712,Z7264,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4114,Z7798,(R u65 Z23 65)⟩,⟨(R Z942 u20 20),Z5237,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1954,(R Z5828 u117 117),Z1954,Z1954⟩,⟨(R u57 Z2945 57),Z6524,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z293,Z4358,Z293,Z293⟩,⟨(R u7 Z1146 7),Z5366,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6018,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3318,(R Z6712 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z469 76),Z4662,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 (R (R Z1420 u12 12) u20 20) 28),Z5471,(R u28 (R (R Z1420 u12 12) u20 20) 28),(R u28 (R (R Z1420 u12 12) u20 20) 28)⟩,⟨(R u126 Z2386 126),Z6180,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3531,(R Z6917 u80 80),Z3531,Z3531⟩⟩,⟨⟨(R Z676 u46 46),(R Z4987 u117 117),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1704 65),Z5609,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,Z6360,Z2660,Z2660⟩,⟨Z3776,(R Z7341 u52 52),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4246,Z7843,(R u1 Z39 1)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5285,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u7 Z1981 7),(R Z5855 u114 114),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2961 121),Z6600,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4404 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1225 84),Z5395,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2187,Z6050,Z2187,Z2187⟩,⟨Z3353,Z6809,Z3353,Z3353⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R Z4923 u93 93),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u62 Z1513 62),Z5501,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u107 Z2434 107),Z6218,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3586,(R Z6957 u52 52),Z3586,Z3586⟩⟩,⟨⟨(R u7 Z722 7),(R Z5032 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1791 u43 43),Z5636,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6398,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3828,Z7508,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4286,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1070 u87 87) u93 93),Z5310,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u71 Z2019 71),Z5926,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6638,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4446 u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1290 28),(R Z5420 u93 93),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u36 Z2253 36),Z6090,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3422,(R Z6861 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4945,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5538 u93 93) u117 117),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6272,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3653,(R Z7068 u80 80),Z3653,Z3653⟩⟩,⟨⟨(R u1 Z814 1),Z5193,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5732 u114 114),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u63 Z2840 63),Z6440,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3874,Z7639,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4079,(R Z7774 u52 52),(R u1 Z11 1)⟩,⟨(R u84 Z892 84),Z5220,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1921 u117 117),(R Z5779 u117 117),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2916,Z6498,Z2916,Z2916⟩⟩,⟨⟨Z247,Z4329,Z247,Z247⟩,⟨(R Z1123 u94 94),(R Z5338 u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2077 u100 100),Z5988,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R u126 Z3204 126),(R Z6684 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4582,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1389 u92 92),Z5457,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2323,Z6150,Z2323,Z2323⟩,⟨Z3498,Z6894,Z3498,Z3498⟩⟩,⟨⟨Z647,(R Z4971 u93 93),Z647,Z647⟩,⟨(R u1 Z1666 1),(R Z5579 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2631,(R Z6332 u80 80),Z2631,Z2631⟩,⟨Z3737,(R Z7285 u52 52),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4201,Z7808,(R u65 Z27 65)⟩,⟨Z958,Z5242,Z958,Z958⟩,⟨Z1962,(R Z5833 u117 117),Z1962,Z1962⟩,⟨(R u121 Z2949 121),Z6532,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z297,(R Z4369 u93 93),Z297,Z297⟩,⟨Z1186,Z5370,Z1186,Z1186⟩,⟨Z2136,Z6026,Z2136,Z2136⟩,⟨Z3322,(R Z6729 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z477 76),(R Z4681 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1458,Z5485,Z1458,Z1458⟩,⟨(R u126 Z2393 126),Z6190,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3547,Z6924,Z3547,Z3547⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5006 u114 114),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u36 Z1724 36),(R Z5613 u117 117),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2664,Z6372,Z2664,Z2664⟩,⟨Z3783,(R Z7390 u52 52),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4255,(R Z7851 u52 52),(R u1 Z45 1)⟩,⟨(R (R u84 Z1022 84) u92 92),(R Z5292 u114 114),(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u7 Z1990 7),(R Z5864 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2965,Z6612,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4408 u93 93) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1232 u87 87),Z5400,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u107 Z2221 107),Z6058,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3373,(R Z6816 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R Z519 u43 43),Z4929,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u62 Z1519 62),(R Z5510 u93 93),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2454,Z6232,Z2454,Z2454⟩,⟨Z3594,Z6988,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z745 71),Z5037,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u107 Z1808 107),(R Z5641 u114 114),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6408,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,⟨Z3835,Z7531,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4292 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5317,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2024,Z5954,Z2024,Z2024⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6646 u52 52),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4454 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1305,(R (R Z5425 u93 93) u114 114),Z1305,Z1305⟩,⟨(R u107 Z2269 107),Z6100,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3428,Z6874,Z3428,Z3428⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z4949,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5548 u93 93),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2507,(R Z6288 u52 52),Z2507,Z2507⟩,⟨Z3663,(R Z7075 u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z830 1),Z5198,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1873,(R Z5738 u114 114),Z1873,Z1873⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6448,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z3878,Z7655,Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4092,(R Z7780 u52 52),(R u1 Z15 1)⟩,⟨(R u84 Z904 84),(R Z5227 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1925,(R Z5784 u117 117),Z1925,Z1925⟩,⟨(R Z2926 u128 128),Z6506,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z269,Z4342,Z269,Z269⟩,⟨(R Z1128 u94 94),Z5345,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2082 u100 100),Z6002,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u63 Z3228 63),(R Z6694 u52 52),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z431 65),Z4630,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,Z5461,Z1393,Z1393⟩,⟨Z2344,(R Z6162 u52 52),Z2344,Z2344⟩,⟨Z3505,Z6898,Z3505,Z3505⟩⟩,⟨⟨Z652,(R Z4976 u93 93),Z652,Z652⟩,⟨(R u65 Z1689 65),Z5598,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2637 u52 52),(R (R Z6342 u52 52) u80 80),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3754,(R Z7295 u80 80),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4222,(R Z7817 u52 52),(R u65 Z31 65)⟩,⟨(R u84 Z1000 84),(R Z5264 u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1969,(R Z5840 u114 114),Z1969,Z1969⟩,⟨(R u121 Z2953 121),Z6580,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4377 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1206,(R Z5376 u114 114),Z1206,Z1206⟩,⟨(R Z2157 u46 46),Z6032,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3326,Z6756,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z481 76),(R Z4688 u114 114),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1469 u61 61),Z5491,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 Z2404 63),Z6202,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3563,(R Z6932 u80 80),Z3563,Z3563⟩⟩,⟨⟨Z705,Z5010,Z705,Z705⟩,⟨Z1756,(R Z5626 u114 114),Z1756,Z1756⟩,⟨(R u84 Z2701 84),Z6380,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3789,(R Z7454 u80 80),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4263,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,Z5296,Z1032,Z1032⟩,⟨(R u7 Z1996 7),Z5878,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6620,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z334,(R Z4416 u93 93),Z334,Z334⟩,⟨(R u57 Z1248 57),(R Z5405 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2233 107),Z6068,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3382,Z6851,Z3382,Z3382⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z4934,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨Z1555,(R (R Z5515 u93 93) u114 114),Z1555,Z1555⟩,⟨Z2472,Z6244,Z2472,Z2472⟩,⟨Z3613,(R Z7053 u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5043 u114 114) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1822 36),(R Z5647 u117 117),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2828,Z6420,Z2828,Z2828⟩,⟨Z3859,Z7601,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4302,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1079,Z5322,Z1079,Z1079⟩,⟨(R u36 Z2041 36),Z5962,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6654,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z370 71),Z4463,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5429 u93 93),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6114,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨Z3445,(R Z6879 u52 52),Z3445,Z3445⟩⟩,⟨⟨Z605,Z4955,Z605,Z605⟩,⟨(R u28 Z1611 28),(R Z5561 u93 93),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u121 Z2547 121),(R Z6300 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3672,(R Z7201 u80 80),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z847 65),(R Z5204 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,Z5745,Z1885,Z1885⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6460,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,⟨Z3882,(R Z7665 u52 52),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4105 u117 117),(R Z7789 u52 52),(R u65 Z19 65)⟩,⟨Z935,(R (R Z5231 u93 93) u117 117),Z935,Z935⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5823 u114 114),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2935 57),Z6516,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z288,(R Z4348 u114 114),Z288,Z288⟩,⟨(R u7 Z1139 7),Z5349,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z6010,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6704 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z459,Z4644,Z459,Z459⟩,⟨(R u28 Z1407 28),(R Z5467 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u126 Z2377 126),Z6172,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3521,Z6904,Z3521,Z3521⟩⟩,⟨⟨Z658,Z4983,Z658,Z658⟩,⟨(R u65 Z1698 65),Z5603,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z6352,Z2649,Z2649⟩,⟨Z3760,(R Z7301 u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z35,Z4236,(R Z7828 u52 52),Z35⟩,⟨(R u84 Z1008 84),Z5272,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1974,(R Z5848 u117 117),Z1974,Z1974⟩,⟨(R u121 Z2957 121),Z6588,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4392 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1221 84),Z5380,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2177,(R Z6042 u80 80),Z2177,Z2177⟩,⟨Z3335,(R Z6786 u80 80),Z3335,Z3335⟩⟩,⟨⟨Z486,(R Z4716 u117 117),Z486,Z486⟩,⟨(R u62 Z1504 62),(R Z5496 u114 114),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2423 u43 43),Z6210,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3570,(R Z6939 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),Z5019,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5630,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2735,Z6390,Z2735,Z2735⟩,⟨Z3806,(R Z7469 u80 80),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4272,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R Z5303 u117 117),Z1044,Z1044⟩,⟨(R u71 Z2012 71),Z5898,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3018,Z6630,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),Z4440,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),(R Z5412 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u107 Z2239 107),Z6080,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3388,Z6856,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z574 76),Z4939,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u63 Z1560 63),(R Z5519 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6260,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3645,Z7060,Z3645,Z3645⟩⟩,⟨⟨(R Z780 u12 12),Z5048,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1829 36),Z5712,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u63 Z2834 63),Z6430,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3863,(R Z7625 u52 52),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4308,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R Z5327 u93 93),Z1088,Z1088⟩,⟨Z2054,(R Z5972 u80 80),Z2054,Z2054⟩,⟨(R (R Z3119 u92 92) u128 128),Z6664,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4529 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1346 28),Z5436,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2295,Z6126,Z2295,Z2295⟩,⟨Z3458,Z6885,Z3458,Z3458⟩⟩,⟨⟨Z618,(R Z4960 u114 114),Z618,Z618⟩,⟨(R u28 Z1618 28),(R (R Z5566 u93 93) u114 114),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z6314 u80 80),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3696,Z7257,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z854 65),Z5209,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1895,(R Z5768 u114 114),Z1895,Z1895⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6472,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3914,(R Z7687 u52 52),Z3914,Z3914⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4070,Z7770,(R u1 Z5 1)⟩,⟨Z884,(R Z5216 u114 114),Z884,Z884⟩,⟨Z1908,(R (R Z5775 u114 114) u117 117),Z1908,Z1908⟩,⟨Z2910,(R Z6486 u52 52),Z2910,Z2910⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4319,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,(R Z5335 u93 93),Z1105,Z1105⟩,⟨Z2071,Z5982,Z2071,Z2071⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6678,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4576 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z5441,Z1358,Z1358⟩,⟨(R (R Z2316 u46 46) u61 61),Z6142,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3473,Z6890,Z3473,Z3473⟩⟩,⟨⟨Z629,(R Z4966 u93 93),Z629,Z629⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5575 u93 93) u114 114),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2613,(R Z6324 u80 80),Z2613,Z2613⟩,⟨Z3713,Z7265,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4116,Z7799,(R u65 Z24 65)⟩,⟨Z943,Z5239,Z943,Z943⟩,⟨Z1956,Z5829,Z1956,Z1956⟩,⟨(R u57 Z2946 57),(R Z6526 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z294,Z4362,Z294,Z294⟩,⟨(R u7 Z1148 7),(R Z5367 u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6020,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3319,Z6713,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z470 76),Z4666,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1449,(R Z5482 u114 114),Z1449,Z1449⟩,⟨(R u126 Z2388 126),Z6182,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3534,Z6918,Z3534,Z3534⟩⟩,⟨⟨(R Z677 u46 46),Z4988,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1706,Z5610,Z1706,Z1706⟩,⟨Z2661,Z6366,Z2661,Z2661⟩,⟨Z3778,Z7364,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4248,(R Z7844 u52 52),(R u1 Z40 1)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5286 u114 114),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨(R u7 Z1984 7),(R (R Z5857 u114 114) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2962 121),Z6602,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4405 u93 93) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1226 84),(R Z5397 u114 114),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2188,Z6052,Z2188,Z2188⟩,⟨Z3355,Z6810,Z3355,Z3355⟩⟩,⟨⟨(R (R Z516 u12 12) u43 43),Z4924,(R (R Z516 u12 12) u43 43),(R (R Z516 u12 12) u43 43)⟩,⟨(R u62 Z1515 62),(R Z5503 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u107 Z2438 107),Z6224,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3589,Z6976,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z723 7),Z5033,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1802 107),(R Z5638 u114 114),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u126 Z2812 126),Z6400,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3829,(R Z7510 u52 52),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4288,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1071 u87 87) u93 93) u117 117),(R Z5313 u93 93),(R (R (R Z1071 u87 87) u93 93) u117 117),(R (R (R Z1071 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2021 71),Z5934,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6640,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4448 u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1299 28),(R Z5421 u93 93),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2254,Z6092,Z2254,Z2254⟩,⟨Z3424,Z6864,Z3424,Z3424⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4946 u114 114),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R Z5544 u93 93),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6276,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3656,(R Z7070 u80 80),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z817 1),(R Z5194 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u36 Z1843 36) u52 52),Z5733,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u63 Z2842 63),(R Z6442 u52 52),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3875,(R Z7641 u52 52),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4081,Z7775,(R u1 Z12 1)⟩,⟨Z895,(R Z5222 u93 93),Z895,Z895⟩,⟨(R Z1922 u117 117),Z5780,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2920,Z6500,Z2920,Z2920⟩⟩,⟨⟨Z259,Z4330,Z259,Z259⟩,⟨(R Z1124 u94 94),Z5341,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2078 u100 100),Z5994,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3205 126),Z6686,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4583,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1390 u92 92),(R Z5458 u114 114),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2334,Z6152,Z2334,Z2334⟩,⟨Z3500,Z6895,Z3500,Z3500⟩⟩,⟨⟨(R Z649 u93 93),(R Z4972 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u1 Z1672 1),(R (R Z5581 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z6334 u80 80),Z2632,Z2632⟩,⟨Z3738,Z7286,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4204,Z7809,(R u65 Z28 65)⟩,⟨(R Z969 u87 87),(R Z5243 u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1963,Z5835,Z1963,Z1963⟩,⟨(R u121 Z2950 121),Z6570,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z298,(R Z4370 u93 93),Z298,Z298⟩,⟨Z1197,Z5371,Z1197,Z1197⟩,⟨Z2138,Z6028,Z2138,Z2138⟩,⟨Z3323,Z6732,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z478 76),(R Z4682 u114 114),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1459,Z5486,Z1459,Z1459⟩,⟨(R u126 Z2394 126),Z6192,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3548,Z6925,Z3548,Z3548⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5007,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u36 Z1726 36),Z5614,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2665,Z6374,Z2665,Z2665⟩,⟨Z3784,(R Z7397 u52 52),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4256,(R Z7852 u52 52),(R u65 Z62 65)⟩,⟨Z1023,Z5293,Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z5866,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6614,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4412 u93 93),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1235,Z5401,Z1235,Z1235⟩,⟨(R u107 Z2222 107),Z6060,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3375,(R Z6827 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z522 76),Z4930,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 Z1520 62),(R Z5511 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2459,(R Z6234 u80 80),Z2459,Z2459⟩,⟨Z3596,(R Z6990 u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z746 71),(R Z5038 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1814 u100 100),(R Z5643 u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2825,Z6414,Z2825,Z2825⟩,⟨Z3837,Z7572,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4294,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z5319,Z1076,Z1076⟩,⟨Z2030,Z5956,Z2030,Z2030⟩,⟨(R u121 Z3048 121),(R Z6648 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4456 u117 117),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1313,(R Z5426 u93 93),Z1313,Z1313⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6104,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z3430,Z6875,Z3430,Z3430⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z4950,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨Z1606,(R Z5549 u93 93),Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6292,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3665,(R Z7077 u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u65 Z840 65),Z5200,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1874,(R (R Z5739 u114 114) u117 117),Z1874,Z1874⟩,⟨(R (R Z2874 u87 87) u117 117),Z6450,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,⟨Z3879,Z7656,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4094,Z7781,(R u1 Z16 1)⟩,⟨Z907,(R Z5228 u93 93),Z907,Z907⟩,⟨Z1928,Z5786,Z1928,Z1928⟩,⟨(R Z2928 u128 128),Z6508,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z270,Z4344,Z270,Z270⟩,⟨(R u7 Z1132 7),(R Z5346 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2083,Z6004,Z2083,Z2083⟩,⟨(R u63 Z3229 63),Z6698,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z436,Z4632,Z436,Z436⟩,⟨(R u28 Z1395 28),Z5462,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2345,(R Z6164 u52 52),Z2345,Z2345⟩,⟨Z3506,(R Z6899 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z653,(R Z4977 u93 93),Z653,Z653⟩,⟨(R u65 Z1692 65),Z5600,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2638 u52 52),(R (R Z6344 u52 52) u80 80),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3756,(R Z7298 u80 80),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4224,Z7822,(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),Z5266,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1971,(R Z5841 u114 114),Z1971,Z1971⟩,⟨(R u121 Z2954 121),Z6582,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4380 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1207 u20 20),Z5377,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2159 u46 46),Z6036,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3328,(R Z6762 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z482 76),Z4702,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1470 u61 61),Z5492,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u63 Z2409 63),Z6204,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3564,(R Z6934 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z707 7),Z5014,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5627,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u84 Z2710 84),Z6382,(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3801,(R Z7457 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4264,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1034,(R Z5298 u114 114),Z1034,Z1034⟩,⟨(R u7 Z1997 7),Z5886,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6622 u52 52),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4428,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1254 57),(R Z5406 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2236 107),Z6070,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3384,Z6852,Z3384,Z3384⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z4935,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1556,(R Z5516 u93 93),Z1556,Z1556⟩,⟨(R (R Z2475 u46 46) u64 64),Z6248,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3620,Z7054,Z3620,Z3620⟩⟩,⟨⟨(R Z754 u80 80),(R Z5044 u114 114),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u36 Z1823 36),(R Z5648 u117 117),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2829,Z6422,Z2829,Z2829⟩,⟨Z3860,Z7605,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4304,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨Z1081,(R Z5323 u117 117),Z1081,Z1081⟩,⟨(R u36 Z2042 36),Z5964,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3071,Z6656,Z3071,Z3071⟩⟩,⟨⟨(R Z386 u80 80),Z4464,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1339 u94 94),Z5432,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u76 Z2281 76),Z6116,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3446,(R Z6881 u52 52),Z3446,Z3446⟩⟩,⟨⟨Z606,Z4956,Z606,Z606⟩,⟨(R u28 Z1612 28),(R (R Z5562 u93 93) u117 117),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u121 Z2548 121),(R Z6304 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3675,Z7209,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z849 65),Z5205,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R Z5748 u117 117),Z1888,Z1888⟩,⟨Z2878,Z6464,Z2878,Z2878⟩,⟨Z3883,Z7674,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4108 u117 117),Z7790,(R u65 Z20 65)⟩,⟨(R Z938 u20 20),(R Z5232 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5824 u114 114) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z6518,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z289,Z4350,Z289,Z289⟩,⟨(R u7 Z1141 7),Z5350,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z6012,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6706,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z460,(R Z4650 u114 114),Z460,Z460⟩,⟨(R u28 (R (R Z1415 u12 12) u20 20) 28),Z5468,(R u28 (R (R Z1415 u12 12) u20 20) 28),(R u28 (R (R Z1415 u12 12) u20 20) 28)⟩,⟨(R u126 Z2380 126),(R Z6174 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3522,Z6905,Z3522,Z3522⟩⟩,⟨⟨Z663,Z4984,Z663,Z663⟩,⟨(R u65 Z1700 65),(R Z5604 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,Z6354,Z2655,Z2655⟩,⟨Z3762,(R Z7302 u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4240 u117 117),(R Z7830 u52 52),(R u1 Z36 1)⟩,⟨(R u84 Z1009 84),(R Z5273 u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1975,Z5850,Z1975,Z1975⟩,⟨(R u121 Z2958 121),Z6592,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4393 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1222,Z5390,Z1222,Z1222⟩,⟨Z2183,(R Z6044 u80 80),Z2183,Z2183⟩,⟨Z3341,(R Z6788 u80 80),Z3341,Z3341⟩⟩,⟨⟨Z491,Z4722,Z491,Z491⟩,⟨(R u62 Z1507 62),(R Z5497 u114 114),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u107 Z2428 107),Z6212,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3581,(R Z6941 u80 80),Z3581,Z3581⟩⟩,⟨⟨(R u7 Z716 7),Z5029,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1763 u114 114),(R Z5632 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2738,Z6392,Z2738,Z2738⟩,⟨Z3823,(R Z7470 u80 80),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4274,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,Z5305,Z1046,Z1046⟩,⟨(R u71 Z2013 71),Z5906,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6632,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4442,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),(R Z5413 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2240 107),Z6082,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3390,Z6858,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z576 76),Z4941,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u63 Z1566 63),(R Z5532 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2482,Z6262,Z2482,Z2482⟩,⟨Z3647,Z7061,Z3647,Z3647⟩⟩,⟨⟨Z782,Z5049,Z782,Z782⟩,⟨(R u36 Z1831 36),(R Z5713 u117 117),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2836 63),Z6432,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3866,Z7626,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4313 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1097,(R Z5329 u93 93),Z1097,Z1097⟩,⟨Z2058,Z5974,Z2058,Z2058⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z6666 u52 52),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4531 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1347 28),(R Z5437 u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2306,Z6128,Z2306,Z2306⟩,⟨Z3469,(R Z6886 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z620,Z4961,Z620,Z620⟩,⟨(R u28 Z1623 28),(R Z5569 u93 93),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z6316 u80 80),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3707,Z7258,Z3707,Z3707⟩⟩,⟨⟨(R u65 Z856 65),Z5211,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1897,Z5769,Z1897,Z1897⟩,⟨(R (R Z2902 u54 54) u64 64),Z6474,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4056,Z7697,Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4072,Z7771,(R u1 Z6 1)⟩,⟨(R Z885 u20 20),(R Z5218 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1919,(R Z5776 u114 114),Z1919,Z1919⟩,⟨Z2911,(R Z6488 u52 52),Z2911,Z2911⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4320,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1108,(R (R Z5336 u93 93) u117 117),Z1108,Z1108⟩,⟨Z2072,Z5984,Z2072,Z2072⟩,⟨(R u126 Z3197 126),Z6680,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4580,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,Z5454,Z1384,Z1384⟩,⟨(R (R Z2318 u46 46) u61 61),Z6144,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3488,Z6892,Z3488,Z3488⟩⟩,⟨⟨Z632,(R Z4968 u93 93),Z632,Z632⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5577 u93 93) u117 117),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2626,(R Z6328 u80 80),Z2626,Z2626⟩,⟨Z3733,Z7267,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4192,(R Z7801 u52 52),(R u65 Z25 65)⟩,⟨(R u84 Z945 84),Z5240,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1957,Z5830,Z1957,Z1957⟩,⟨(R u57 Z2947 57),(R Z6528 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z295,Z4363,Z295,Z295⟩,⟨(R u7 Z1149 7),Z5368,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z6022 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3320,Z6715,Z3320,Z3320⟩⟩,⟨⟨Z472,Z4668,Z472,Z472⟩,⟨Z1450,Z5483,Z1450,Z1450⟩,⟨(R u126 Z2390 126),Z6184,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3545,Z6920,Z3545,Z3545⟩⟩,⟨⟨Z683,Z4989,Z683,Z683⟩,⟨Z1712,(R Z5611 u114 114),Z1712,Z1712⟩,⟨Z2662,Z6368,Z2662,Z2662⟩,⟨Z3780,Z7366,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4253,(R Z7846 u52 52),(R u1 Z41 1)⟩,⟨(R (R u84 Z1020 84) u92 92),(R Z5288 u117 117),(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u7 Z1986 7),(R (R Z5858 u114 114) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2963 121),Z6604,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4406 u93 93) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1227 84),Z5398,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2217 107),Z6054,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3357,Z6811,Z3357,Z3357⟩⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z4926,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R u62 Z1516 62),(R Z5504 u117 117),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u107 Z2440 107),(R Z6226 u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3591,Z6978,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z725 7),Z5034,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1803,(R (R Z5639 u114 114) u117 117),Z1803,Z1803⟩,⟨(R u126 Z2813 126),Z6404,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3830,Z7518,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4289 u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5314,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2022 71),Z5942,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3033 57),Z6642,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4450,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1300 28),(R Z5423 u93 93),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u36 Z2256 36),(R Z6094 u52 52),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3425,Z6865,Z3425,Z3425⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z4947,(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5545 u93 93) u114 114),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R (R Z2505 u80 80) u128 128),Z6280,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3658,(R Z7073 u80 80),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z823 1),Z5195,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u36 Z1844 36) u52 52),Z5735,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2857,(R Z6444 u52 52),Z2857,Z2857⟩,⟨Z3876,Z7652,Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4082,Z7777,(R u1 Z13 1)⟩,⟨(R u84 Z901 84),(R Z5224 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1923 u117 117),Z5781,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2923,Z6502,Z2923,Z2923⟩⟩,⟨⟨Z267,Z4332,Z267,Z267⟩,⟨(R Z1126 u94 94),Z5342,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2079 u100 100),Z5996,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 Z3207 126),Z6688,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4584,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1391 u92 92),Z5459,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2336,Z6154,Z2336,Z2336⟩,⟨Z3501,Z6896,Z3501,Z3501⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4973 u93 93) u114 114),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1677 1),(R (R Z5582 u93 93) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2634 u52 52),(R Z6336 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3739,(R Z7288 u52 52),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4214,(R Z7810 u52 52),(R u65 Z29 65)⟩,⟨(R u84 Z997 84),Z5244,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1966,(R Z5838 u114 114),Z1966,Z1966⟩,⟨(R u121 Z2951 121),Z6572,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4371 u93 93),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1203 u20 20),Z5374,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2145,Z6029,Z2145,Z2145⟩,⟨Z3324,(R Z6733 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z479 76),(R Z4683 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1461,(R Z5488 u114 114),Z1461,Z1461⟩,⟨Z2396,Z6198,Z2396,Z2396⟩,⟨Z3550,Z6927,Z3550,Z3550⟩⟩,⟨⟨(R Z703 u94 94),(R Z5008 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1729,Z5615,Z1729,Z1729⟩,⟨Z2697,Z6376,Z2697,Z2697⟩,⟨Z3786,(R Z7437 u80 80),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4260 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1025,(R Z5294 u117 117),Z1025,Z1025⟩,⟨(R u7 Z1993 7),(R Z5869 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6616,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4414 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),(R Z5403 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2223 107),Z6065,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨Z3376,Z6848,Z3376,Z3376⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z4931 u114 114),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1553,(R Z5513 u93 93),Z1553,Z1553⟩,⟨Z2461,(R Z6236 u80 80),Z2461,Z2461⟩,⟨Z3609,Z7001,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z748 71),Z5039,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1819 36),Z5644,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2826,Z6416,Z2826,Z2826⟩,⟨Z3854,Z7597,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4298 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z5320,Z1077,Z1077⟩,⟨(R u36 Z2035 36),Z5958,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6650,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4461,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1322,(R (R Z5427 u93 93) u117 117),Z1322,Z1322⟩,⟨(R u107 Z2274 107),Z6108,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3441,(R Z6876 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z599,(R Z4952 u93 93),Z599,Z599⟩,⟨Z1608,(R Z5559 u93 93),Z1608,Z1608⟩,⟨(R u57 Z2512 57),(R Z6294 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3666,Z7137,Z3666,Z3666⟩⟩,⟨⟨(R u65 Z843 65),Z5201,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1876,(R Z5740 u114 114),Z1876,Z1876⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),Z6452,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,⟨Z3880,(R Z7658 u52 52),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4096,(R Z7785 u52 52),(R u1 Z17 1)⟩,⟨(R Z915 u114 114),(R (R Z5229 u93 93) u114 114),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1931,(R Z5819 u117 117),Z1931,Z1931⟩,⟨(R Z2930 u128 128),Z6512,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z271,(R Z4346 u114 114),Z271,Z271⟩,⟨(R u7 Z1135 7),Z5347,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2089 57),Z6006,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 Z3230 63),Z6700,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z440,(R Z4634 u117 117),Z440,Z440⟩,⟨(R u28 Z1398 28),Z5465,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2346,Z6166,Z2346,Z2346⟩,⟨Z3517,Z6900,Z3517,Z3517⟩⟩,⟨⟨Z654,Z4980,Z654,Z654⟩,⟨(R u65 Z1694 65),Z5601,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,(R Z6348 u80 80),Z2645,Z2645⟩,⟨Z3757,(R Z7299 u80 80),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4226,Z7823,(R u65 Z33 65)⟩,⟨(R u84 Z1003 84),Z5270,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1972,Z5845,Z1972,Z1972⟩,⟨(R u121 Z2955 121),Z6584,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4389 u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1219 84),(R Z5378 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2161 u46 46),Z6038,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3331,(R Z6764 u80 80),Z3331,Z3331⟩⟩,⟨⟨Z483,(R Z4712 u117 117),Z483,Z483⟩,⟨(R Z1471 u61 61),(R Z5494 u114 114),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u63 Z2411 63),Z6206,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3566,(R Z6937 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z710 7),(R Z5017 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1760 u100 100),(R Z5628 u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6384,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,⟨Z3803,(R (R Z7459 u52 52) u80 80),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4269,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,(R Z5300 u114 114),Z1038,Z1038⟩,⟨(R u71 Z2007 71),Z5890,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6626,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4430,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1265 121),(R Z5408 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u107 Z2237 107),Z6074,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3385,(R Z6854 u52 52),Z3385,Z3385⟩⟩,⟨⟨(R u107 Z535 107),Z4937,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u63 Z1557 63),(R (R Z5517 u93 93) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6252,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3642,Z7056,Z3642,Z3642⟩⟩,⟨⟨Z774,(R Z5045 u114 114),Z774,Z774⟩,⟨(R u36 Z1825 36),Z5650,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u63 Z2830 63),Z6424,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3861,Z7607,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4306,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1082,Z5324,Z1082,Z1082⟩,⟨Z2044,Z5968,Z2044,Z2044⟩,⟨(R u28 Z3081 28),Z6658,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z387,Z4524,Z387,Z387⟩,⟨(R (R Z1340 u92 92) u94 94),Z5433,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u76 Z2284 76),Z6120,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3452,(R Z6883 u52 52),Z3452,Z3452⟩⟩,⟨⟨Z609,Z4958,Z609,Z609⟩,⟨Z1614,(R Z5563 u93 93),Z1614,Z1614⟩,⟨(R (R Z2556 u114 114) u117 117),(R Z6306 u80 80),(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,⟨Z3677,Z7218,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z851 65),Z5206,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z5750,Z1893,Z1893⟩,⟨Z2888,Z6466,Z2888,Z2888⟩,⟨Z3884,(R Z7683 u52 52),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4110,(R Z7794 u52 52),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R Z5233 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5825 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z6520,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z290,(R Z4354 u117 117),Z290,Z290⟩,⟨(R u7 Z1143 7),Z5363,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z6014,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6708,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4652 u114 114),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 (R (R Z1418 u12 12) u20 20) 28),(R Z5469 u117 117),(R u28 (R (R Z1418 u12 12) u20 20) 28),(R u28 (R (R Z1418 u12 12) u20 20) 28)⟩,⟨(R u126 Z2382 126),(R Z6176 u80 80),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3524,Z6906,Z3524,Z3524⟩⟩,⟨⟨Z664,(R Z4985 u114 114),Z664,Z664⟩,⟨(R u65 Z1701 65),Z5605,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z6356,Z2658,Z2658⟩,⟨Z3763,(R Z7303 u80 80),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4242,(R Z7832 u52 52),(R u1 Z37 1)⟩,⟨(R u84 Z1012 84),Z5274,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1976,(R (R Z5853 u114 114) u117 117),Z1976,Z1976⟩,⟨(R u121 Z2959 121),(R Z6594 u52 52),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4396 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,(R Z5391 u114 114),Z1223,Z1223⟩,⟨Z2185,Z6046,Z2185,Z2185⟩,⟨Z3351,(R Z6789 u80 80),Z3351,Z3351⟩⟩,⟨⟨Z493,Z4921,Z493,Z493⟩,⟨(R u62 Z1509 62),(R Z5499 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2431,Z6214,Z2431,Z2431⟩,⟨Z3583,(R (R Z6944 u52 52) u80 80),Z3583,Z3583⟩⟩,⟨⟨(R u7 Z719 7),(R Z5030 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5633,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6394 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3826,(R Z7479 u80 80),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z87,Z4276,Z87,Z87⟩,⟨Z1047,(R Z5307 u117 117),Z1047,Z1047⟩,⟨(R u71 Z2016 71),Z5910,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z6634,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4443,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z5415,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2241 107),Z6084,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3412,Z6859,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z581 76),Z4942,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1574,(R Z5534 u93 93),Z1574,Z1574⟩,⟨Z2485,Z6264,Z2485,Z2485⟩,⟨Z3649,Z7063,Z3649,Z3649⟩⟩,⟨⟨(R Z783 u12 12),(R Z5052 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1833 36),Z5715,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2837,Z6434,Z2837,Z2837⟩,⟨Z3868,(R Z7628 u52 52),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4314 u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1098 u54 54),(R Z5330 u93 93),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2059,Z5976,Z2059,Z2059⟩,⟨(R Z3121 u92 92),(R Z6668 u52 52),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u1 Z402 1),Z4548,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u28 Z1349 28),Z5438,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2308,Z6133,Z2308,Z2308⟩,⟨Z3470,Z6887,Z3470,Z3470⟩⟩,⟨⟨Z621,(R Z4962 u117 117),Z621,Z621⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5570 u93 93),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2583 u52 52) u54 54),(R Z6318 u80 80),(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,⟨Z3708,Z7260,Z3708,Z3708⟩⟩,⟨⟨Z864,Z5212,Z864,Z864⟩,⟨Z1898,(R Z5770 u117 117),Z1898,Z1898⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6476,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z4060,Z7698,Z4060,Z4060⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p45368 ok45368)
