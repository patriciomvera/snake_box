import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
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
private def s29918 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008892084880637963) (lf 57349) (lf 57349)) (node (lf 12013887651) (lf 1117012562409111592) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 891813890416492552) (lf 1663051) (lf 1663051)) (node (lf 7986798647) (lf 891803991053746214) (lf 7986798647) (lf 7986798647))) (node (node (lf 900799099506311300) (lf 1117009265149542484) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 96768634421388) (lf 9371900852629469298742) (lf 96768634421388) (lf 96768634421388)) (node (lf 48934106488855) (lf 765688907835981836) (lf 48934106488855) (lf 48934106488855)) (lf 3326223)) (node (node (lf 11879587985) (lf 136351656640566) (lf 11879587985) (lf 11879587985)) (node (lf 105015642742935) (lf 8634085142770878251080) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202699612367) (lf 7453367392674450538516) (lf 140202699612367) (lf 140202699612367)) (lf 3506497)) (node (node (lf 88521223397517) (lf 8265042150715703230492) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 101166210834470) (lf 5033730115) (lf 5033730115)) (node (lf 16644882632) (lf 882806692772347936) (lf 16644882632) (lf 16644882632)) (lf 3539315))) (node (node (node (lf 1597573) (lf 128652189450280) (lf 1597573) (lf 1597573)) (node (lf 56628003282983) (lf 8043645201829859950636) (lf 56628003282983) (lf 56628003282983)) (node (lf 182523896823820) (lf 8191327221019652587528) (lf 182523896823820) (lf 182523896823820)) (node (lf 16711884985) (lf 972874282441506864) (lf 16711884985) (lf 16711884985))) (node (node (lf 95117487743109) (lf 1117012563684425818) (lf 95117487743109) (lf 95117487743109)) (node (lf 11745452199) (lf 9371981917422762115126) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769417) (lf 909804095912099852) (lf 66526963769417) (lf 66526963769417)) (lf 3375389)) (node (node (lf 14161207443) (lf 14227783764) (lf 14161207443) (lf 14161207443)) (node (lf 12819259563) (lf 9150593983432754987092) (lf 12819259563) (lf 12819259563)) (node (lf 12986944728738332016672) (lf 828752501456273430) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244369)) (node (node (lf 4228112411) (lf 8486511165991677591580) (lf 4228112411) (lf 4228112411)) (node (lf 5704851525) (lf 5903624711100845686792) (lf 5704851525) (lf 5704851525)) (node (lf 69826438324327) (lf 7969759141945038684196) (lf 69826438324327) (lf 69826438324327)) (lf 3506557))) (node (node (node (lf 1409392645) (lf 981884780365135883) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 1116987273641639980) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 8191020978444014092300) (lf 14966972615) (lf 14966972615)) (node (lf 140204243271870) (lf 111063023091786) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 647215) (lf 116558702215196) (lf 647215) (lf 647215)) (node (lf 106114751766673) (lf 1008911876090413120) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765696389844703002698) (lf 6125039689778361270292) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3408169)) (node (node (lf 116558702747780) (lf 136354072559706) (lf 116558702747780) (lf 116558702747780)) (node (lf 96114251527134608588390430) (lf 1144037459110920278) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1053968771877191842) (lf 6051252716781923729434) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3440987)) (node (node (lf 53328528793629) (lf 864791188308672552) (lf 53328528793629) (lf 53328528793629)) (node (lf 98530627489893313900199942) (lf 828744803935240200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203773485231) (lf 8191210142822503530532) (lf 140203773485231) (lf 140203773485231)) (lf 10469212171))) (node (node (node (lf 73735) (lf 954873081225707592) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 7822284278442500816950) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972254741) (lf 7231844329804901122060) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 8191327255104513048646) (lf 3178761) (lf 3178761))) (node (node (lf 1187857) (lf 15704342568) (lf 1187857) (lf 1187857)) (node (lf 169328146415636) (lf 8043735289215570313288) (lf 169328146415636) (lf 169328146415636)) (node (lf 1843413) (lf 6494001592850987663380) (lf 1843413) (lf 1843413)) (lf 3424565)) (node (node (lf 10671595675) (lf 981870486713860124) (lf 10671595675) (lf 10671595675)) (node (lf 35738356162593) (lf 9371981940512506298464) (lf 35738356162593) (lf 35738356162593)) (node (lf 16577847527) (lf 101165405175834) (lf 16577847527) (lf 16577847527)) (lf 3539301)) (node (node (lf 8265006124671624773776) (lf 116554004594728) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933703852101) (lf 738665111048454152) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023651) (lf 828759099599880230) (lf 2023651) (lf 2023651)) (lf 15033491552)))) (node (node (node (node (lf 548869) (lf 1144000075715018763) (lf 548869) (lf 548869)) (node (lf 3020234789) (lf 1144040757645852712) (lf 3020234789) (lf 3020234789)) (node (lf 129207314800843) (lf 999900281473581064) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130743) (lf 8191327237512327004198) (lf 16712130743) (lf 16712130743))) (node (node (lf 1138699) (lf 123151745466379) (lf 1138699) (lf 1138699)) (node (lf 4228259887) (lf 1053942375477067830) (lf 4228259887) (lf 4228259887)) (node (lf 103367511432038939215151174) (lf 828759097855049740) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162391)) (node (node (lf 1812111379) (lf 12885606464) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 9150639012831959007304) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1144037465621479582) (lf 8781532965983954173972) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3211591)) (node (node (lf 10537361549) (lf 8265096193911231774748) (lf 10537361549) (lf 10537361549)) (node (lf 13356277955) (lf 972885279906660420) (lf 13356277955) (lf 13356277955)) (node (lf 13355992209000575549482) (lf 999900283084193824) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3424633))) (node (node (node (lf 1204363) (lf 864785690750451723) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 9371846803936382615596) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436465223) (lf 5903624713299868942348) (lf 5436465223) (lf 5436465223)) (node (lf 1007707) (lf 972881985465417790) (lf 1007707) (lf 1007707))) (node (node (lf 702640716170477700) (lf 1035951068926492768) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16040452263) (lf 8043681241621995257920) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930389) (lf 7231799298206673846292) (lf 136904298930389) (lf 136904298930389)) (lf 3522845)) (node (node (lf 1220629) (lf 128657088397396) (lf 1220629) (lf 1220629)) (node (lf 12752142506) (lf 9371981933915436531796) (lf 12752142506) (lf 12752142506)) (node (lf 15101272225) (lf 7305658333195195957270) (lf 15101272225) (lf 15101272225)) (lf 3375445)) (node (node (lf 6375858207) (lf 9150638988642703196188) (lf 6375858207) (lf 6375858207)) (node (lf 5704818693) (lf 828743704423596040) (lf 5704818693) (lf 5704818693)) (node (lf 110621361574202983892762670) (lf 792723699739787300) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3408255))) (node (node (node (lf 9463472261) (lf 1144014369970962486) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 8634058105779951190060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 53331750412361) (lf 6125012663782550487052) (lf 53331750412361) (lf 53331750412361)) (node (lf 3187075) (lf 7305793463174249873470) (lf 3187075) (lf 3187075))) (node (node (lf 1302673) (lf 126454307012636) (lf 1302673) (lf 1302673)) (node (lf 864788446912544912) (lf 8486484164185122619456) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 104576584825607806998102042) (lf 720657309608706068) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3244331)) (node (node (lf 10256777044239291965446) (lf 136354475212896) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 140200686117047) (lf 1144042956669141078) (lf 140200686117047) (lf 140200686117047)) (node (lf 195719646969892) (lf 7305631313796454940698) (lf 195719646969892) (lf 195719646969892)) (lf 3244383)) (node (node (lf 10625612834976808796176) (lf 1035927976698888232) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 927851487757353094) (lf 7969669054559328321544) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1949872) (lf 8191237164420267802660) (lf 1949872) (lf 1949872)) (lf 12214919222))) (node (node (node (lf 1122439) (lf 1008916276754251848) (lf 1122439) (lf 1122439)) (node (lf 11068262641749675245580) (lf 7822320307239519846454) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1531272257522401300) (lf 7969714092754625363980) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293449)) (node (node (lf 5435957261) (lf 119858310889516) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 981894675970048072) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 7969741118750436147220) (lf 1826911) (lf 1826911)) (lf 3359031)) (node (node (lf 14698143899) (lf 1116978477548240924) (lf 14698143899) (lf 14698143899)) (node (lf 175926222913568) (lf 9371999958209550696550) (lf 175926222913568) (lf 175926222913568)) (node (lf 16577781927) (lf 8191264180520473935898) (lf 16577781927) (lf 16577781927)) (lf 3441003)) (node (node (lf 2617548835) (lf 1053958868151468072) (lf 2617548835) (lf 2617548835)) (node (lf 12101460473106039095364) (lf 7231871349203642138632) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1859763) (lf 855785095410728998) (lf 1859763) (lf 1859763)) (lf 15704580202)))) (node (node (node (node (lf 286739) (lf 100059182333963) (lf 286739) (lf 286739)) (node (lf 303109) (lf 7379517379178834346028) (lf 303109) (lf 303109)) (node (lf 1053962173398212746) (lf 882780299124572168) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1144050661371723958) (lf 855785096081817648) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 614411) (lf 136348502523990) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 8634058111277509328950) (lf 7449468971) (lf 7449468971)) (node (lf 48934106603593) (lf 909828289194442764) (lf 48934106603593) (lf 48934106603593)) (lf 3293463)) (node (node (lf 3422740499) (lf 136352327729216) (lf 3422740499) (lf 3422740499)) (node (lf 9076653868811560468630) (lf 1035944469373567060) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 909808493958610964) (lf 1843297) (lf 1843297)) (lf 3342663)) (node (node (lf 10537312397) (lf 9371900838335818137628) (lf 10537312397) (lf 10537312397)) (node (lf 13624729795) (lf 1071975466825269336) (lf 13624729795) (lf 13624729795)) (node (lf 131407411765419) (lf 7969885240535582031904) (lf 131407411765419) (lf 131407411765419)) (lf 3539321))) (node (node (node (lf 1597587) (lf 1053936877918584843) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 8486457131592242069548) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 6493920523659648335884) (lf 6375989323) (lf 6375989323)) (node (lf 14093884496544902529118) (lf 107764488208452) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 139275) (lf 1144037459715145824) (lf 139275) (lf 139275)) (node (lf 35737416622121) (lf 954868679890862144) (lf 35737416622121) (lf 35737416622121)) (node (lf 123159866671304) (lf 6051225691885624573972) (lf 123159866671304) (lf 123159866671304)) (lf 3277089)) (node (node (lf 5704425477) (lf 15033172054) (lf 5704425477) (lf 5704425477)) (node (lf 104465551409306) (lf 1008926169741606998) (lf 104465551409306) (lf 104465551409306)) (node (lf 876643) (lf 972878684648833046) (lf 876643) (lf 876643)) (lf 3490133)) (node (node (lf 14966595743) (lf 954857684640038952) (lf 14966595743) (lf 14966595743)) (node (lf 954873085387358340) (lf 7453151213295266594824) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040943791) (lf 882806693040783396) (lf 16040943791) (lf 16040943791)) (lf 1105931))) (node (node (node (lf 10000375941) (lf 954868679756480523) (lf 10000375941) (lf 10000375941)) (node (lf 129204361732267) (lf 8634085127377715462188) (lf 129204361732267) (lf 129204361732267)) (node (lf 6107603027) (lf 7305604284502109274124) (lf 6107603027) (lf 6107603027)) (node (lf 3260675) (lf 891820483728162884) (lf 3260675) (lf 3260675))) (node (node (lf 1433739) (lf 11543085096) (lf 1433739) (lf 1433739)) (node (lf 1499315) (lf 8486511185782886891584) (lf 1499315) (lf 1499315)) (node (lf 14698504347) (lf 828752501322055700) (lf 14698504347) (lf 14698504347)) (lf 3457325)) (node (node (lf 100065692762246) (lf 136355146301546) (lf 100065692762246) (lf 100065692762246)) (node (lf 12819292319) (lf 9150593986731289870426) (lf 12819292319) (lf 12819292319)) (node (lf 61029808365639) (lf 7453223280784909303834) (lf 61029808365639) (lf 61029808365639)) (lf 3440993)) (node (node (lf 106113677910173) (lf 1008911876090232872) (lf 106113677910173) (lf 106113677910173)) (node (lf 1035941177349128326) (lf 7453178234893030866952) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974899) (lf 8191264186018032074788) (lf 974899) (lf 974899)) (lf 13422878792))) (node (node (node (lf 1122313) (lf 116557561380948) (lf 1122313) (lf 1122313)) (node (lf 97318390292645) (lf 8486403093894271664182) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916693) (lf 7453223273088327909388) (lf 14295916693) (lf 14295916693)) (lf 3244301)) (node (node (lf 3288604689) (lf 136350985551916) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 1117002666804428872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451415) (lf 882806691967041556) (lf 69825364451415) (lf 69825364451415)) (lf 3244351)) (node (node (lf 18143888236565) (lf 7379517370382741323804) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288670369) (lf 666609718919331852) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805726941383) (lf 8191093047033168429088) (lf 135805726941383) (lf 135805726941383)) (lf 3260783)) (node (node (lf 6644097059) (lf 123151745466408) (lf 6644097059) (lf 6644097059)) (node (lf 14564270279) (lf 7969741112153366380552) (lf 14564270279) (lf 14564270279)) (node (lf 8523817079) (lf 101166210482214) (lf 8523817079) (lf 8523817079)) (lf 17046683659)))) (node (node (node (node (lf 1106053) (lf 116553870016523) (lf 1106053) (lf 1106053)) (node (lf 11074289796) (lf 8486322023603420708908) (lf 11074289796) (lf 11074289796)) (node (lf 5436432397) (lf 7969885227341442498568) (lf 5436432397) (lf 5436432397)) (node (lf 206716307161176) (lf 999900284157935664) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1663115) (lf 139646433148939) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 8634085132875273601078) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882121) (lf 7305793435686459179020) (lf 66526426882121) (lf 66526426882121)) (lf 3244315)) (node (node (lf 12013707411) (lf 126457259802696) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261814) (lf 8634058127770183745620) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332287299617) (lf 828747003898052630) (lf 53332287299617) (lf 53332287299617)) (lf 3391821)) (node (node (lf 2214846487) (lf 1116978477548617756) (lf 2214846487) (lf 2214846487)) (node (lf 15235375299) (lf 7969624018563054534664) (lf 15235375299) (lf 15235375299)) (node (lf 130857655943338) (lf 7453232293481722200100) (lf 130857655943338) (lf 130857655943338)) (lf 3391869))) (node (node (node (lf 872488965) (lf 954863185621057590) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 981879282807259180) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 7305577262904345001996) (lf 7449862223) (lf 7449862223)) (node (lf 140204310388927) (lf 909835988728627270) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 385035) (lf 94568469331996) (lf 385035) (lf 385035)) (node (lf 11215908654132681342992) (lf 8634031095177303195712) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1117015867454554312) (lf 7305604288900155785236) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3227943)) (node (node (lf 954848892909928580) (lf 17046683734) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956087) (lf 1144034160575987798) (lf 69823350956087) (lf 69823350956087)) (node (lf 15772475619) (lf 891795194960723990) (lf 15772475619) (lf 15772475619)) (lf 3178841)) (node (node (lf 12819095703) (lf 1035922479140667432) (lf 12819095703) (lf 12819095703)) (node (lf 116561655931012) (lf 8781316786604770230280) (lf 116561655931012) (lf 116561655931012)) (node (lf 140203773485287) (lf 999900283352629284) (lf 140203773485287) (lf 140203773485287)) (lf 9060401163))) (node (node (node (lf 13221666949) (lf 1053947873035026443) (lf 13221666949) (lf 13221666949)) (node (lf 15772016811) (lf 9371981911925203976236) (lf 15772016811) (lf 15772016811)) (node (lf 14295916739) (lf 6051252709085342334988) (lf 14295916739) (lf 14295916739)) (node (lf 3449251) (lf 972885277557784644) (lf 3449251) (lf 3449251))) (node (node (lf 1433759) (lf 704552) (lf 1433759) (lf 1433759)) (node (lf 1466515) (lf 9371981922920320254016) (lf 1466515) (lf 1466515)) (node (lf 120410684874907) (lf 738671708118220820) (lf 120410684874907) (lf 120410684874907)) (lf 3244337)) (node (node (lf 10404098780955983101962) (lf 819740897712603164) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200551833775) (lf 9150639022727563657306) (lf 140200551833775) (lf 140200551833775)) (node (lf 13208400242012121219110) (lf 7453277323980437848090) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391845)) (node (node (lf 123708011454609) (lf 981894675969933352) (lf 123708011454609) (lf 123708011454609)) (node (lf 40136939708425) (lf 828752500516749320) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 8191327236412815376420) (lf 811091) (lf 811091)) (lf 1106006))) (node (node (node (lf 79791760605864921497911300) (lf 1008922874092453972) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96768634470564) (lf 8265096208204882935862) (lf 96768634470564) (lf 96768634470564)) (node (lf 14295802005) (lf 828753600296828940) (lf 14295802005) (lf 14295802005)) (lf 3211535)) (node (node (lf 10805715085) (lf 119858981978166) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 8634058121173113978952) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202833862875) (lf 7231979442191768993812) (lf 140202833862875) (lf 140202833862875)) (lf 3350935)) (node (node (lf 1279039888305635340) (lf 8633941003393546321948) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 869299194036617376) (lf 81372115501076) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2040039) (lf 747685504442744864) (lf 2040039) (lf 2040039)) (lf 3482023)) (node (node (lf 15235063971) (lf 139646433148968) (lf 15235063971) (lf 15235063971)) (node (lf 119310502109321) (lf 792708306576998408) (lf 119310502109321) (lf 119310502109321)) (node (lf 8523800679) (lf 8191210143922015158310) (lf 8523800679) (lf 8523800679)) (lf 954848891969896476))))) (node (node (node (node (node (lf 90117) (lf 1035913685262712860) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 1035951066443415592) (lf 15235113123) (lf 15235113123)) (node (lf 7181393995) (lf 909828288926007304) (lf 7181393995) (lf 7181393995)) (node (lf 7986667575) (lf 7969885243834116915238) (lf 7986667575) (lf 7986667575))) (node (node (lf 109960357789828) (lf 1144030862041055243) (lf 109960357789828) (lf 109960357789828)) (node (lf 1433647) (lf 981884780365398070) (lf 1433647) (lf 1433647)) (node (lf 47834326425623) (lf 7969759128750899150860) (lf 47834326425623) (lf 47834326425623)) (lf 3178773)) (node (node (lf 792721505079361672) (lf 139650191573046) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 135802505322647) (lf 9150593976835685220424) (lf 135802505322647) (lf 135802505322647)) (node (lf 140202699612319) (lf 882786896194338836) (lf 140202699612319) (lf 140202699612319)) (lf 3522881)) (node (node (lf 10805813403) (lf 8486403079600620503068) (lf 10805813403) (lf 10805813403)) (node (lf 5033746499) (lf 882796794684669990) (lf 5033746499) (lf 5033746499)) (node (lf 1925227) (lf 891813892027105312) (lf 1925227) (lf 1925227)) (lf 3252619))) (node (node (node (lf 1204359) (lf 136348502523944) (lf 1204359) (lf 1204359)) (node (lf 56628540153895) (lf 8633941012189639344172) (lf 56628540153895) (lf 56628540153895)) (node (lf 182524299477004) (lf 8781623031379431981064) (lf 182524299477004) (lf 182524299477004)) (node (lf 136905708208312) (lf 882809992917844030) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 95118293082253) (lf 1144034161180262490) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226795) (lf 9150639002936354357302) (lf 12819226795) (lf 12819226795)) (node (lf 103972048137830297584173128) (lf 8191264172823892541452) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (lf 3391773)) (node (node (lf 12013756563) (lf 119860995244116) (lf 12013756563) (lf 12013756563)) (node (lf 12819259547) (lf 9371954912317672259668) (lf 12819259547) (lf 12819259547)) (node (lf 15101321433) (lf 8191093041535610290198) (lf 15101321433) (lf 15101321433)) (lf 3260753)) (node (node (lf 6375596059) (lf 8634085118581622439964) (lf 6375596059) (lf 6375596059)) (node (lf 598085) (lf 6051198663690790535176) (lf 598085) (lf 598085)) (node (lf 13503516619794991923246) (lf 828759099465662500) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3539325))) (node (node (node (lf 2483134469) (lf 1008906378532012043) (lf 2483134469) (lf 2483134469)) (node (lf 1333091880732491784) (lf 1144008871808516140) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040714439) (lf 8781316788803793485836) (lf 16040714439) (lf 16040714439)) (node (lf 140204243140798) (lf 118759604551760) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 81605370723245044590002182) (lf 10469687324) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460909) (lf 1053947873035206720) (lf 12953460909) (lf 12953460909)) (node (lf 12765696389844703002650) (lf 828750302298767380) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3457321)) (node (node (lf 47830836371475) (lf 139652607492186) (lf 47830836371475) (lf 47830836371475)) (node (lf 11732696719070564040734) (lf 1053968763756265558) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 6644342821) (lf 6125039693076896153626) (lf 6644342821) (lf 6644342821)) (lf 3473755)) (node (node (lf 53330676293663) (lf 954863182198259752) (lf 53330676293663) (lf 53330676293663)) (node (lf 98531217785703672605851654) (lf 7231799291609604079624) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773452495) (lf 7305793448880598712356) (lf 140203773452495) (lf 140203773452495)) (lf 1105960))) (node (node (node (lf 188423) (lf 109960223178824) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 864791189785149494) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531272257522516036) (lf 7305631306099873546252) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211529) (lf 999917870841004112) (lf 3211529) (lf 3211529))) (node (node (lf 1140957193) (lf 16643981352) (lf 1140957193) (lf 1140957193)) (node (lf 20669825044) (lf 8265096218100487585864) (lf 20669825044) (lf 20669825044)) (node (lf 1843357) (lf 828753600833699860) (lf 1843357) (lf 1843357)) (lf 3473717)) (node (node (lf 10537361555) (lf 1008892084880736284) (lf 10537361555) (lf 10537361555)) (node (lf 175926223028272) (lf 9150639026026098540640) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911047) (lf 999900282681540634) (lf 16040911047) (lf 16040911047)) (lf 3457383)) (node (node (lf 1008911880453079184) (lf 981901273039798312) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120437257) (lf 7969732104954111623176) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023635) (lf 7305703377987562766374) (lf 2023635) (lf 2023635)) (lf 15033171979)))) (node (node (node (node (lf 155659) (lf 94567060045864) (lf 155659) (lf 155659)) (node (lf 3020234789) (lf 1117021358502264872) (lf 3020234789) (lf 3020234789)) (node (lf 129207314768067) (lf 7305766411889671651336) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114783975) (lf 7305703380186586021930) (lf 17114783975) (lf 17114783975))) (node (node (lf 106507) (lf 123154631229526) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 1116992771199778870) (lf 7449485359) (lf 7449485359)) (node (lf 103367511432038939215151126) (lf 7453277316283856453644) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211543)) (node (node (lf 3422724115) (lf 119859653066816) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925142) (lf 9371999941716876279880) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9371954918371161129118) (lf 891794095449096212) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227975)) (node (node (lf 88521223348365) (lf 8486457122796149047324) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 972886379418288198) (lf 13624713411) (lf 13624713411)) (node (lf 13355992207350703931434) (lf 7305766425083811184672) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3449251))) (node (node (node (lf 1335435) (lf 954857684640038923) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952419553286) (lf 954857684774584364) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6376005711) (lf 6051198665889813790732) (lf 6376005711) (lf 6376005711)) (node (lf 3113082) (lf 999903583229689918) (lf 3113082) (lf 3113082))) (node (node (lf 774698310208405636) (lf 1053965465221333003) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040583343) (lf 8486403099391829803072) (lf 16040583343) (lf 16040583343)) (node (lf 136903762026697) (lf 675621313334919188) (lf 136903762026697) (lf 136903762026697)) (lf 3178785)) (node (node (lf 1946329107) (lf 136353669906516) (lf 1946329107) (lf 1946329107)) (node (lf 12752142490) (lf 9150639019429028773972) (lf 12752142490) (lf 12752142490)) (node (lf 123709958062240) (lf 7305703369191469744150) (lf 123709958062240) (lf 123709958062240)) (lf 3391829)) (node (node (lf 10805829787) (lf 9371999917527620468764) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853827) (lf 7010429355525432049672) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040943847) (lf 7969786163542802956324) (lf 16040943847) (lf 16040943847)) (lf 3441023))) (node (node (node (lf 10000343173) (lf 1144014369366392843) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783114616842) (lf 9150566939844758159404) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6510223433) (lf 6272586616372495335436) (lf 6510223433) (lf 6510223433)) (node (lf 3195139) (lf 891817185193279550) (lf 3195139) (lf 3195139))) (node (node (lf 1433745) (lf 128653330300956) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 8634058116775067467840) (lf 1466419) (lf 1466419)) (node (lf 14967070923) (lf 7969714097152671875092) (lf 14967070923) (lf 14967070923)) (lf 3309867)) (node (node (lf 84023517546408279781031942) (lf 139653010145376) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200686117039) (lf 1144050653250650198) (lf 140200686117039) (lf 140200686117039)) (node (lf 195719646969892) (lf 7453205266386399789082) (lf 195719646969892) (lf 195719646969892)) (lf 3318163)) (node (node (lf 10625756950164884652048) (lf 1116992771199516712) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8486430125394151096454) (lf 8191029983444245594120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1007735) (lf 891802891542118436) (lf 1007735) (lf 1007735)) (lf 12214255627))) (node (node (node (lf 1237127) (lf 1053952273296474184) (lf 1237127) (lf 1237127)) (node (lf 1351106279510458404) (lf 900819986804178998) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 119311307530437) (lf 6125057699778824273932) (lf 119311307530437) (lf 119311307530437)) (lf 3326217)) (node (node (lf 2214731785) (lf 123156845821996) (lf 2214731785) (lf 2214731785)) (node (lf 65424633159703) (lf 1008916274136924232) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332690034775) (lf 828759098391920660) (lf 53332690034775) (lf 53332690034775)) (lf 3424567)) (node (node (lf 14698111123) (lf 1144000075715117084) (lf 14698111123) (lf 14698111123)) (node (lf 106115691389105) (lf 9372063010803357253738) (lf 106115691389105) (lf 106115691389105)) (node (lf 15503777959) (lf 828752502127362080) (lf 15503777959) (lf 15503777959)) (lf 3457387)) (node (node (lf 2885984291) (lf 1117009263874179112) (lf 2885984291) (lf 2885984291)) (node (lf 119310502125765) (lf 7305658325498614562824) (lf 119310502125765) (lf 119310502125765)) (node (lf 1728691) (lf 882806693175001126) (lf 1728691) (lf 1728691)) (lf 16644104312)))) (node (node (node (node (lf 548883) (lf 105562176487464) (lf 548883) (lf 548883)) (node (lf 94569074278532) (lf 7822239236948668891180) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053962173196812426) (lf 7969876220142187741192) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2039929) (lf 891813893100847152) (lf 2039929) (lf 2039929))) (node (node (lf 1155211) (lf 136348770959446) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 9150566945342316298294) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882133) (lf 101164465651724) (lf 66526426882133) (lf 66526426882133)) (lf 3326231)) (node (node (lf 5570224147) (lf 116561655005256) (lf 5570224147) (lf 5570224147)) (node (lf 136902151184567) (lf 1053958868151484500) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690018385) (lf 972858889278717972) (lf 53332690018385) (lf 53332690018385)) (lf 3490121)) (node (node (lf 720662262378037388) (lf 1008892084881113116) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161600707) (lf 5460866824533992112136) (lf 14161600707) (lf 14161600707)) (node (lf 129207851638955) (lf 972865486348484640) (lf 129207851638955) (lf 129207851638955)) (lf 3187075))) (node (node (node (lf 1597603) (lf 864791193073483830) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 8634031084182186917932) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 828743704692031500) (lf 7449731147) (lf 7449731147)) (node (lf 14093884496544902529086) (lf 972885284000301124) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 253969) (lf 1144037459110920203) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 8043735284817523802176) (lf 35737416605737) (lf 35737416605737)) (node (lf 136354476007636) (lf 6125012668180596998164) (lf 136354476007636) (lf 136354476007636)) (lf 3326241)) (node (node (lf 10182981046450943836164) (lf 15435874390) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1564735) (lf 1035947767908483158) (lf 1564735) (lf 1564735)) (node (lf 811075) (lf 999900282413105174) (lf 811075) (lf 811075)) (lf 3539285)) (node (node (lf 10671579287) (lf 94563771711528) (lf 10671579287) (lf 10671579287)) (node (lf 109964384813188) (lf 666607517010395144) (lf 109964384813188) (lf 109964384813188)) (node (lf 17114718439) (lf 891813892295540772) (lf 17114718439) (lf 17114718439)) (lf 9060024331))) (node (node (node (lf 11074117765) (lf 981890277923356683) (lf 11074117765) (lf 11074117765)) (node (lf 11611234467) (lf 9150593961442522431532) (lf 11611234467) (lf 11611234467)) (node (lf 6107619411) (lf 7453178237092054122508) (lf 6107619411) (lf 6107619411)) (node (lf 3293443) (lf 7969885260326791331908) (lf 3293443) (lf 3293443))) (node (node (lf 1302663) (lf 12885426216) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 8634085138372831739968) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 7231862348601457147924) (lf 122610245066955) (lf 122610245066955)) (lf 3522861)) (node (node (lf 100066162565254) (lf 139653681234026) (lf 100066162565254) (lf 100066162565254)) (node (lf 17114325175) (lf 9371954915616207143002) (lf 17114325175) (lf 17114325175)) (node (lf 56631493189671) (lf 828753601236353050) (lf 56631493189671) (lf 56631493189671)) (lf 3490145)) (node (node (lf 123708011454623) (lf 1053947873035026472) (lf 123708011454623) (lf 123708011454623)) (node (lf 1646665) (lf 828750301493461000) (lf 1646665) (lf 1646665)) (node (lf 1007715) (lf 972867685371740196) (lf 1007715) (lf 1007715)) (lf 13422362635))) (node (node (node (lf 40134926016521) (lf 981901276059746388) (lf 40134926016521) (lf 40134926016521)) (node (lf 97318390292621) (lf 9371846809433940754486) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564368581) (lf 7969732107153134878732) (lf 14564368581) (lf 14564368581)) (lf 3260685)) (node (node (lf 5436088337) (lf 105565330604086) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957927) (lf 1144024264971305032) (lf 101717107957927) (lf 101717107957927)) (node (lf 105784551419033653416149022) (lf 891813891221798932) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3277119)) (node (node (lf 18143888236557) (lf 7822239228152575868956) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272048) (lf 747674512212148236) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407143297191) (lf 8781388857392947822624) (lf 131407143297191) (lf 131407143297191)) (lf 3285391)) (node (node (lf 11208532131) (lf 126450683002920) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125705) (lf 828759097586614280) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121147495) (lf 972878685722574886) (lf 8121147495) (lf 8121147495)) (lf 819740897712504843)))) (node (node (node (node (lf 1138821) (lf 9060401192) (lf 1138821) (lf 1138821)) (node (lf 94569074278532) (lf 8633895976193365557292) (lf 94569074278532) (lf 94569074278532)) (node (lf 5033730061) (lf 8191246156226359771144) (lf 5033730061) (lf 5033730061)) (node (lf 25233924184) (lf 7305766433879904206896) (lf 25233924184) (lf 25233924184))) (node (node (lf 1155085) (lf 1008926169741606923) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 9150593966940080570422) (lf 11879702695) (lf 11879702695)) (node (lf 53332287332425) (lf 891789697402585100) (lf 53332287332425) (lf 53332287332425)) (lf 3277083)) (node (node (lf 14161191059) (lf 128656283091016) (lf 14161191059) (lf 14161191059)) (node (lf 16644513974) (lf 9150566961834990714964) (lf 16644513974) (lf 16644513974)) (node (lf 1585320401457315920) (lf 7305631311597431685142) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3457357)) (node (node (lf 4228128799) (lf 1144000075715493916) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 8190984947447971807240) (lf 1613893) (lf 1613893)) (node (lf 129207784521898) (lf 7969741127546529169444) (lf 129207784521898) (lf 129207784521898)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 954863182198259723) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 1008900880974135340) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893198023) (lf 7453151215494289850380) (lf 13893198023) (lf 13893198023)) (node (lf 140204310257855) (lf 108863999836230) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 385031) (lf 100066027552796) (lf 385031) (lf 385031)) (node (lf 11215908654132681310224) (lf 9150539929242110165056) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1794139) (lf 693635711844433940) (lf 1794139) (lf 1794139)) (lf 3260711)) (node (node (lf 116558702747794) (lf 123159932829786) (lf 116558702747794) (lf 116558702747794)) (node (lf 69823350956063) (lf 1035951066443415638) (lf 69823350956063) (lf 69823350956063)) (node (lf 15504007331) (lf 7969885235038023893014) (lf 15504007331) (lf 15504007331)) (lf 3277145)) (node (node (lf 14966579351) (lf 1053936877918584872) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 6051207670890045292552) (lf 1630279) (lf 1630279)) (node (lf 131407411994831) (lf 1071957877390688292) (lf 131407411994831) (lf 131407411994831)) (lf 119855827861515))) (node (node (node (lf 13221798021) (lf 1116998269764829248) (lf 13221798021) (lf 13221798021)) (node (lf 15771984035) (lf 9150638997438796218412) (lf 15771984035) (lf 15771984035)) (node (lf 14295916691) (lf 6125039685380314759180) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 999906875724660804) (lf 3514795) (lf 3514795))) (node (node (lf 1695903) (lf 14630469672) (lf 1695903) (lf 1695903)) (node (lf 3422855189) (lf 9150639008433912496192) (lf 3422855189) (lf 3422855189)) (node (lf 1843419) (lf 7969732111551181389844) (lf 1843419) (lf 1843419)) (lf 3309873)) (node (node (lf 85232590831888008332066826) (lf 864776894657396764) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551833759) (lf 9371999951612480929882) (lf 140200551833759) (lf 140200551833759)) (node (lf 16040911075) (lf 882806692369694746) (lf 16040911075) (lf 16040911075)) (lf 3424613)) (node (node (lf 864779649745649808) (lf 1008916274136809512) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933703852103) (lf 7231862342004387381256) (lf 48933703852103) (lf 48933703852103)) (node (lf 811059) (lf 8781623046772594769956) (lf 811059) (lf 811059)) (lf 704523))) (node (node (node (lf 9740205152083120300038) (lf 1035944471588290644) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 792728653582860428) (lf 8486457137089800208438) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 972894631594852500) (lf 8191102043237306908684) (lf 972894631594852500) (lf 972894631594852500)) (lf 3244303)) (node (node (lf 11879456909) (lf 123157516910646) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669479) (lf 9150566955237920948296) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025195679) (lf 855765298430066708) (lf 123710025195679) (lf 123710025195679)) (lf 3375425)) (node (node (lf 1279038238836817932) (lf 7822320292945868685340) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115221553312) (lf 972858891627593748) (lf 106115221553312) (lf 106115221553312)) (node (lf 1892553) (lf 7305676353091263610912) (lf 1892553) (lf 1892553)) (lf 3359091)) (node (node (lf 11476983971) (lf 1008926169741606952) (lf 11476983971) (lf 11476983971)) (node (lf 13490495625) (lf 7969786148149640167432) (lf 13490495625) (lf 13490495625)) (node (lf 8523800663) (lf 7305793449980110340134) (lf 8523800663) (lf 8523800663)) (lf 85770967367708))))) (node (node (node (node (node (lf 155653) (lf 1053928081825431563) (lf 155653) (lf 155653)) (node (lf 1351717) (lf 1117015860944044072) (lf 1351717) (lf 1351717)) (node (lf 99740291233317385788735498) (lf 101164197216264) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 17114800375) (lf 8191246172719034187814) (lf 17114800375) (lf 17114800375))) (node (node (lf 109960827576454) (lf 119855827861590) (lf 109960827576454) (lf 109960827576454)) (node (lf 3288719403) (lf 1008906378532274230) (lf 3288719403) (lf 3288719403)) (node (lf 52232641372183) (lf 8191120057635816423436) (lf 52232641372183) (lf 52232641372183)) (lf 3195157)) (node (node (lf 1204243) (lf 109964048269376) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 9371954905720602493000) (lf 135801968320663) (lf 135801968320663)) (node (lf 1144037465621479630) (lf 7969876226739257507860) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3547567)) (node (node (lf 86322065875085) (lf 8633977032190565351452) (lf 86322065875085) (lf 86322065875085)) (node (lf 5570617411) (lf 972868787232243750) (lf 5570617411) (lf 5570617411)) (node (lf 61030076604459) (lf 101165807829024) (lf 61030076604459) (lf 61030076604459)) (lf 3375481))) (node (node (node (lf 1335431) (lf 139646432772107) (lf 1335431) (lf 1335431)) (node (lf 56628540203047) (lf 900814489246040108) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 5534689831825006821388) (lf 1695823) (lf 1695823)) (node (lf 1040507) (lf 891817192172601406) (lf 1040507) (lf 1040507))) (node (node (lf 95118293049477) (lf 1144034160575987723) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452267) (lf 9371999931821271629878) (lf 16040452267) (lf 16040452267)) (node (lf 12691792317210438565960) (lf 972854491232206860) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3440925)) (node (node (lf 14161240211) (lf 123159530176596) (lf 14161240211) (lf 14161240211)) (node (lf 12819194011) (lf 8634112170965712289876) (lf 12819194011) (lf 12819194011)) (node (lf 15101321377) (lf 6494001593950499291158) (lf 15101321377) (lf 15101321377)) (lf 3293521)) (node (node (lf 4228112407) (lf 9150593952646429409308) (lf 4228112407) (lf 4228112407)) (node (lf 5704851525) (lf 6124985639985762959368) (lf 5704851525) (lf 5704851525)) (node (lf 13503584176538449985582) (lf 7305703376888051138596) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3359103))) (node (node (node (lf 4630683653) (lf 1035927978913873974) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 8265123224305089069100) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 828744804203675660) (lf 16040845519) (lf 16040845519)) (node (lf 140203706269886) (lf 122058139484240) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1187979) (lf 119857237147676) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 1144019866924793920) (lf 11879686289) (lf 11879686289)) (node (lf 12765696389844702937114) (lf 7231844334202947633172) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3162411)) (node (node (lf 10256632915856606773254) (lf 126458870415456) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953575607) (lf 1144040757645852758) (lf 12953575607) (lf 12953575607)) (node (lf 23891558468) (lf 828750302701420570) (lf 23891558468) (lf 23891558468)) (lf 3490139)) (node (node (lf 53330676293661) (lf 100061329932328) (lf 53330676293661) (lf 53330676293661)) (node (lf 98531217821735768226848774) (lf 7305586267904576503816) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9372022478413690945710) (lf 882795692287361060) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 327691))) (node (node (node (lf 319495) (lf 981894675969933323) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 8265006136212335362102) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531272257522515988) (lf 7453205258689818394636) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3227913)) (node (node (lf 2214731789) (lf 109962706092076) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 8634031099575349706824) (lf 1499191) (lf 1499191)) (node (lf 1745053) (lf 7231871355800711905300) (lf 1745053) (lf 1745053)) (lf 3506485)) (node (node (lf 120407060603027) (lf 1035913683047612444) (lf 120407060603027) (lf 120407060603027)) (node (lf 175926223028256) (lf 9371999954911015813216) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040911015) (lf 7453340374375221149722) (lf 16040911015) (lf 16040911015)) (lf 3359083)) (node (node (lf 1008911880453062800) (lf 1008922871206674472) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933166948361) (lf 8191093033839028895752) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023603) (lf 7453277330577507614758) (lf 2023603) (lf 2023603)) (lf 15436144742)))) (node (node (node (node (lf 286731) (lf 94560953106443) (lf 286731) (lf 286731)) (node (lf 335909) (lf 1144042956669141032) (lf 335909) (lf 335909)) (node (lf 981897982089117834) (lf 7969849198544423469064) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114783927) (lf 7969786166841337839658) (lf 17114783927) (lf 17114783927))) (node (node (lf 221195) (lf 126452897726550) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 1144014369366655030) (lf 3154468903) (lf 3154468903)) (node (lf 1777753) (lf 7969786150348663422988) (lf 1777753) (lf 1777753)) (lf 3227927)) (node (node (lf 5570207763) (lf 123158187999296) (lf 5570207763) (lf 5570207763)) (node (lf 9076626847213796245654) (lf 981901273039814740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1144037465621381278) (lf 7969885233938512265236) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3260743)) (node (node (lf 10805813397) (lf 8634031075386093895708) (lf 10805813397) (lf 10805813397)) (node (lf 14161584323) (lf 972888578441543754) (lf 14161584323) (lf 14161584323)) (node (lf 131407411962059) (lf 7305793446681575456800) (lf 131407411962059) (lf 131407411962059)) (lf 3473785))) (node (node (node (lf 1597579) (lf 94563771711499) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952352403462) (lf 8043735273822407524396) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 6124985642184786214924) (lf 7449747535) (lf 7449747535)) (node (lf 2089087) (lf 891820490707484740) (lf 2089087) (lf 2089087))) (node (node (lf 774704907479523466) (lf 1117015861950873696) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 1450033) (lf 8633977051981774651456) (lf 1450033) (lf 1450033)) (node (lf 136904298930377) (lf 7969669061156398088212) (lf 136904298930377) (lf 136904298930377)) (lf 3211553)) (node (node (lf 5704425491) (lf 139652204838996) (lf 5704425491) (lf 5704425491)) (node (lf 12752076954) (lf 9371999948313946046548) (lf 12752076954) (lf 12752076954)) (node (lf 1859683) (lf 882806692101259286) (lf 1859683) (lf 1859683)) (lf 3424597)) (node (node (lf 10805829783) (lf 819749693805658152) (lf 10805829783) (lf 10805829783)) (node (lf 117111478853765) (lf 7231790284410349322248) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114718443) (lf 8191147092427720228900) (lf 17114718443) (lf 17114718443)) (lf 3506559))) (node (node (node (lf 11074084997) (lf 900825487650652224) (lf 11074084997) (lf 11074084997)) (node (lf 10994736874783047434250) (lf 9371927868729675431980) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12396644407632502259728) (lf 828747003226963980) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3227907) (lf 8191246185913173721150) (lf 3227907) (lf 3227907))) (node (node (lf 1695889) (lf 136349911810076) (lf 1695889) (lf 1695889)) (node (lf 450611) (lf 9150566950839874437184) (lf 450611) (lf 450611)) (node (lf 14967070875) (lf 6125057704176870785044) (lf 14967070875) (lf 14967070875)) (lf 3326251)) (node (node (lf 819742003734659206) (lf 136354877866086) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200686117023) (lf 8486511200076538052698) (lf 140200686117023) (lf 140200686117023)) (node (lf 23891312676) (lf 720660608143589402) (lf 23891312676) (lf 23891312676)) (lf 3342687)) (node (node (lf 87046201075363972919820304) (lf 1144014369366392872) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1035937878814244998) (lf 5903651732698609958920) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 974947) (lf 7969885242734605287460) (lf 974947) (lf 974947)) (lf 12886007872))) (node (node (node (lf 1368199) (lf 116557292945492) (lf 1368199) (lf 1368199)) (node (lf 1351104630041640972) (lf 8043681236124437119030) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 119311307530389) (lf 6272631652368769122316) (lf 119311307530389) (lf 119311307530389)) (lf 3178765)) (node (node (lf 3288473609) (lf 126455380754476) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 1035937872303800392) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701915) (lf 7969786154746709934100) (lf 69825498701915) (lf 69825498701915)) (lf 3522871)) (node (node (lf 8043492070650799079562) (lf 7822194192156302082076) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389089) (lf 666607519896076296) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526599) (lf 7010501426313609642016) (lf 131407143526599) (lf 131407143526599)) (lf 3162479)) (node (node (lf 2886000675) (lf 1144030862041055272) (lf 2886000675) (lf 2886000675)) (node (lf 13490512069) (lf 7453232278088559411208) (lf 13490512069) (lf 13490512069)) (node (lf 135255098540210) (lf 891813892429758502) (lf 135255098540210) (lf 135255098540210)) (lf 16643981323)))) (node (node (node (node (lf 548899) (lf 105557411561483) (lf 548899) (lf 548899)) (node (lf 11544076450) (lf 819749695953223724) (lf 11544076450) (lf 11544076450)) (node (lf 8634058124478159274122) (lf 8191237149027105013768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 206716307161176) (lf 101166881570864) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1269899) (lf 139646433148935) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 9371927874227233570870) (lf 7449468967) (lf 7449468967)) (node (lf 53332287348809) (lf 999900281742016524) (lf 53332287348809) (lf 53332287348809)) (lf 3162395)) (node (node (lf 10134659219) (lf 13422477384) (lf 10134659219) (lf 10134659219)) (node (lf 12886417590) (lf 1117009263874195540) (lf 12886417590) (lf 12886417590)) (node (lf 53332690018337) (lf 1071938082557263892) (lf 53332690018337) (lf 53332690018337)) (lf 3195211)) (node (node (lf 1302559) (lf 1035913683047989276) (lf 1302559) (lf 1302559)) (node (lf 15235342531) (lf 5682227753418909384712) (lf 15235342531) (lf 15235342531)) (node (lf 130857656139978) (lf 828753601907441700) (lf 130857656139978) (lf 130857656139978)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 864791188308672523) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035927981061849222) (lf 9150539918246993887276) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 7010429357724455305228) (lf 6375989319) (lf 6375989319)) (node (lf 14093884496544902398014) (lf 999906881764573252) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 647185) (lf 1144042956669141003) (lf 647185) (lf 647185)) (node (lf 91880723694654925561987088) (lf 8265096213702441074752) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136354006204616) (lf 828747003763834900) (lf 136354006204616) (lf 136354006204616)) (lf 3162407)) (node (node (lf 117108525670533) (lf 15704342614) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356211759) (lf 1053962166686400598) (lf 35738356211759) (lf 35738356211759)) (node (lf 811043) (lf 7305793441184017317910) (lf 811043) (lf 811043)) (lf 3359063)) (node (node (lf 12819095707) (lf 981879282806915112) (lf 12819095707) (lf 12819095707)) (node (lf 954873085387358340) (lf 7969660047360073564168) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17114718415) (lf 101166076264484) (lf 17114718415) (lf 17114718415)) (lf 100064618266635))) (node (node (node (lf 13221601413) (lf 1008911876090232843) (lf 13221601413) (lf 13221601413)) (node (lf 129204227498147) (lf 9371954890327439704108) (lf 129204227498147) (lf 129204227498147)) (node (lf 5839151123) (lf 693631313797922828) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 8191246189211708604484) (lf 3318163) (lf 3318163))) (node (node (lf 1433735) (lf 13422362664) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 9150593972437638709312) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 7305649324896429572116) (lf 122610245066907) (lf 122610245066907)) (lf 3178801)) (node (node (lf 819742003734659206) (lf 139654620758136) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325167) (lf 8634112174264247173210) (lf 17114325167) (lf 17114325167)) (node (lf 61029808136231) (lf 7453232287984164061210) (lf 61029808136231) (lf 61029808136231)) (lf 3514795)) (node (node (lf 106113677893777) (lf 954873077803057192) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453701) (lf 7305631303900850290696) (lf 44535120453701) (lf 44535120453701)) (node (lf 1007699) (lf 999889283538616356) (lf 1007699) (lf 1007699)) (lf 14228185172))) (node (node (node (lf 9740061023700435124228) (lf 981901273039798283) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 954863182332723254) (lf 95119232770189) (lf 95119232770189)) (node (lf 14564368533) (lf 8191093036038052151308) (lf 14564368533) (lf 14564368533)) (lf 3293453)) (node (node (lf 5436219409) (lf 116560447045686) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 8265123239698251857992) (lf 105015777091751) (lf 105015777091751)) (node (lf 105785658228184424664121374) (lf 101165002522644) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3309887)) (node (node (lf 15944730714125) (lf 8264961085922410414108) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272032) (lf 738671711003901972) (lf 106115624272032) (lf 106115624272032)) (node (lf 135805189808295) (lf 828753601639006240) (lf 135805189808295) (lf 135805189808295)) (lf 3309935)) (node (node (lf 11476967587) (lf 128649974693928) (lf 11476967587) (lf 11476967587)) (node (lf 13490512009) (lf 7305703361494888349704) (lf 13490512009) (lf 13490512009)) (node (lf 8121147479) (lf 999900283486847014) (lf 8121147479) (lf 8121147479)) (lf 864776894657298443)))) (node (node (node (node (lf 1204357) (lf 123154362794024) (lf 1204357) (lf 1204357)) (node (lf 11544076420) (lf 9150404810258172526636) (lf 11544076420) (lf 11544076420)) (node (lf 5436383245) (lf 972852292208951304) (lf 5436383245) (lf 5436383245)) (node (lf 16712130777) (lf 7305793455477668479024) (lf 16712130777) (lf 16712130777))) (node (node (lf 3020136461) (lf 1053962166686400523) (lf 3020136461) (lf 3020136461)) (node (lf 12819243183) (lf 9371954895824997842998) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769429) (lf 7969885229540465754124) (lf 66526963769429) (lf 66526963769429)) (lf 3293467)) (node (node (lf 10403111059) (lf 136352864600136) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261814) (lf 9371927890719907987540) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457315872) (lf 6125057705276382412822) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3490125)) (node (node (lf 6375612447) (lf 8634058096983858167836) (lf 6375612447) (lf 6375612447)) (node (lf 4899512387) (lf 5534689829625983565832) (lf 4899512387) (lf 4899512387)) (node (lf 1071985919098699946) (lf 8191102056431446442020) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3441021))) (node (node (node (lf 2483101701) (lf 100064618528822) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 1035922479141011500) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966972619) (lf 666609716033650700) (lf 14966972619) (lf 14966972619)) (node (lf 140203773386943) (lf 972886383511928902) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 385055) (lf 105563585773596) (lf 385055) (lf 385055)) (node (lf 11879702701) (lf 9371900858127027437632) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 7969687075554907602964) (lf 52232909840411) (lf 52232909840411)) (lf 3309863)) (node (node (lf 116558232961156) (lf 126458467762266) (lf 116558232961156) (lf 116558232961156)) (node (lf 11732417495893667069982) (lf 1053965465221333078) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772442819) (lf 972859988790345750) (lf 15772442819) (lf 15772442819)) (lf 3359067)) (node (node (lf 14966841503) (lf 1116987273641295912) (lf 14966841503) (lf 14966841503)) (node (lf 47834058006599) (lf 6124994647185017716744) (lf 47834058006599) (lf 47834058006599)) (node (lf 131407411994799) (lf 855774094523088932) (lf 131407411994799) (lf 131407411994799)) (lf 123154362793995))) (node (node (node (lf 7231862348606289805445) (lf 1144019867529101376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8633859947400709554314) (lf 9371999926323713490988) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 981901281160872082) (lf 6272613637970259607564) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3547567) (lf 972886377069412422) (lf 3547567) (lf 3547567))) (node (node (lf 1695919) (lf 15033172008) (lf 1695919) (lf 1695919)) (node (lf 20669939748) (lf 9371999937318829768768) (lf 20669939748) (lf 20669939748)) (node (lf 1794261) (lf 8191093040436098662420) (lf 1794261) (lf 1794261)) (lf 3375413)) (node (node (lf 10404368998033204142090) (lf 900805692213231644) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 9371810785588483047582) (lf 9372063002007264231514) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15504007367) (lf 891813891624452122) (lf 15504007367) (lf 15504007367)) (lf 3457381)) (node (node (lf 1008894837821505680) (lf 1035937872303685672) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 44535120453641) (lf 7305649318299359805448) (lf 44535120453641) (lf 44535120453641)) (node (lf 679987) (lf 8781650068370359042084) (lf 679987) (lf 679987)) (lf 14630838362))) (node (node (node (lf 79174032212100) (lf 1053958868151468043) (lf 79174032212100) (lf 79174032212100)) (node (lf 96768634470540) (lf 8634031089679745056822) (lf 96768634470540) (lf 96768634470540)) (node (lf 52232775721031) (lf 7010528436916257636364) (lf 52232775721031) (lf 52232775721031)) (lf 3260687)) (node (node (lf 10805715081) (lf 126456051843126) (lf 10805715081) (lf 10805715081)) (node (lf 105015642841239) (lf 9371927884122838220872) (lf 105015642841239) (lf 105015642841239)) (node (lf 140202833862863) (lf 7969849205141493235732) (lf 140202833862863) (lf 140202833862863)) (lf 3408193)) (node (node (lf 1279039888305586188) (lf 900805693153017884) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1597507) (lf 972862190162477082) (lf 1597507) (lf 1597507)) (node (lf 16711999689) (lf 828759099197227040) (lf 16711999689) (lf 16711999689)) (lf 3424627)) (node (node (lf 12013854883) (lf 1035947767908483112) (lf 12013854883) (lf 12013854883)) (node (lf 14564270217) (lf 855785093397463048) (lf 14564270217) (lf 14564270217)) (node (lf 8523800631) (lf 882796791798988838) (lf 8523800631) (lf 8523800631)) (lf 85767678558219))))) (node (node (node (node (node (lf 286725) (lf 1116978477548142603) (lf 286725) (lf 286725)) (node (lf 303139) (lf 1144037459110920232) (lf 303139) (lf 303139)) (node (lf 129206509461699) (lf 972878683709308936) (lf 129206509461699) (lf 129206509461699)) (node (lf 16712130791) (lf 972868784883367974) (lf 16712130791) (lf 16712130791))) (node (node (lf 109960827576452) (lf 123154362794070) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288719399) (lf 1035927976699150390) (lf 3288719399) (lf 3288719399)) (node (lf 65426780905495) (lf 8781415867995595816972) (lf 65426780905495) (lf 65426780905495)) (lf 3227925)) (node (node (lf 1543675923) (lf 116561118134336) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 8634112164368642523208) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008928926708908190) (lf 8191237155624174780436) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3162439)) (node (node (lf 10537361557) (lf 954848888681562140) (lf 10537361557) (lf 10537361557)) (node (lf 6644359235) (lf 122058139721822) (lf 6644359235) (lf 6644359235)) (node (lf 13355992209000575549514) (lf 972878685319921696) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3408249))) (node (node (node (lf 1597575) (lf 819749699241558060) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 8043681230626878980140) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465227) (lf 5682263784414951669772) (lf 5436465227) (lf 5436465227)) (node (lf 1007723) (lf 104465953325118) (lf 1007723) (lf 1007723))) (node (node (lf 6346382602072256233604) (lf 1035951068658057312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 7822320312737077985344) (lf 12819226791) (lf 12819226791)) (node (lf 123709622493385) (lf 8781650055176219508748) (lf 123709622493385) (lf 123709622493385)) (lf 3490077)) (node (node (lf 7748434236364146507923) (lf 126458065109076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12013887643) (lf 9150621005030519259220) (lf 12013887643) (lf 12013887643)) (node (lf 123710025179297) (lf 828753600967917590) (lf 123710025179297) (lf 123710025179297)) (lf 3342673)) (node (node (lf 6375596055) (lf 8634112140179386712092) (lf 6375596055) (lf 6375596055)) (node (lf 696389) (lf 6493920521460625080328) (lf 696389) (lf 696389)) (node (lf 13503584176538181550126) (lf 7453277329477995986980) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3383707))) (node (node (node (lf 4630814725) (lf 1035927979182309430) (lf 4630814725) (lf 4630814725)) (node (lf 10994466657705893576714) (lf 8486484153190006341676) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6510223439) (lf 6051225687487578062860) (lf 6510223439) (lf 6510223439)) (node (lf 3162371) (lf 999917876880851032) (lf 3162371) (lf 3162371))) (node (node (lf 1187975) (lf 123155772080156) (lf 1187975) (lf 1187975)) (node (lf 12953460881) (lf 8265123235300205346880) (lf 12953460881) (lf 12953460881)) (node (lf 12765696388194831515674) (lf 7305631310497920057364) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195179)) (node (node (lf 10256777031044682629126) (lf 128657893703776) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17114341567) (lf 1117021358502264918) (lf 17114341567) (lf 17114341567)) (node (lf 23891558436) (lf 7231844337501482516506) (lf 23891558436) (lf 23891558436)) (lf 3539291)) (node (node (lf 53330676293649) (lf 1008906378532012072) (lf 53330676293649) (lf 53330676293649)) (node (lf 98531217821735768159698950) (lf 675614716265152520) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1958065) (lf 7969876235535350530084) (lf 1958065) (lf 1958065)) (lf 11543085067))) (node (node (node (lf 581639) (lf 981894679258415176) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 9371810780636921724982) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531270608053633044) (lf 720652911562194956) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260681)) (node (node (lf 3288473613) (lf 116559775957036) (lf 3288473613) (lf 3288473613)) (node (lf 30239992635415) (lf 9150539933640156676168) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159933780124) (lf 747678907372978196) (lf 123159933780124) (lf 123159933780124)) (lf 3522869)) (node (node (lf 14698127515) (lf 1053928081825529884) (lf 14698127515) (lf 14698127515)) (node (lf 1441187619047604256) (lf 9372063005305799114848) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16577781959) (lf 891797393983979546) (lf 16577781959) (lf 16577781959)) (lf 3391851)) (node (node (lf 1335331) (lf 1035944469373550632) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 828753600028393480) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859795) (lf 7969786164642314584102) (lf 1859795) (lf 1859795)) (lf 15435874315)))) (node (node (node (node (lf 548875) (lf 100064618266664) (lf 548875) (lf 548875)) (node (lf 368677) (lf 1144050653250650152) (lf 368677) (lf 368677)) (node (lf 1053955576127045770) (lf 7305793433487435923464) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781943) (lf 891806190077001770) (lf 16577781943) (lf 16577781943))) (node (node (lf 352267) (lf 128649974693899) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 8265123229802647207990) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348821) (lf 882806691430170636) (lf 53332287348821) (lf 53332287348821)) (lf 3277079)) (node (node (lf 1812127763) (lf 126456722931776) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651826838) (lf 1008922871206690900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1144036915530023070) (lf 8191246162823429537812) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3293511)) (node (node (lf 10805813389) (lf 9150539909450900865052) (lf 10805813389) (lf 10805813389)) (node (lf 15235326147) (lf 999917872787210328) (lf 15235326147) (lf 15235326147)) (node (lf 131407411962027) (lf 891800692518862880) (lf 131407411962027) (lf 131407411962027)) (lf 3506553))) (node (node (node (lf 1335443) (lf 1053936877918584839) (lf 1335443) (lf 1335443)) (node (lf 100617059360931) (lf 8265096202707324796972) (lf 100617059360931) (lf 100617059360931)) (node (lf 5302214727) (lf 6272559594774731063308) (lf 5302214727) (lf 5302214727)) (node (lf 69826438225983) (lf 909834889216999492) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 774704907278172292) (lf 1117015862219309152) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 26941189365801) (lf 9371846814931498893376) (lf 26941189365801) (lf 26941189365801)) (node (lf 1117015867454554312) (lf 8191029990041315360788) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244321)) (node (node (lf 5704491029) (lf 14630469718) (lf 5704491029) (lf 5704491029)) (node (lf 11946770586) (lf 9372062998708729348180) (lf 11946770586) (lf 11946770586)) (node (lf 843875) (lf 891813891356016662) (lf 843875) (lf 843875)) (lf 3473749)) (node (node (lf 12819112095) (lf 864785690750451752) (lf 12819112095) (lf 12819112095)) (node (lf 116561655931074) (lf 7305577260705321746440) (lf 116561655931074) (lf 116561655931074)) (node (lf 16040943823) (lf 855785095276511268) (lf 16040943823) (lf 16040943823)) (lf 3539327))) (node (node (node (lf 13221568645) (lf 900825483422728203) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 8486511174787770613804) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 7231817308207136849932) (lf 5839167571) (lf 5839167571)) (node (lf 3252619) (lf 8781650082664010203198) (lf 3252619) (lf 3252619))) (node (node (lf 1302667) (lf 139648446742556) (lf 1302667) (lf 1302667)) (node (lf 417811) (lf 9371927879724791709760) (lf 417811) (lf 417811)) (node (lf 14698569931) (lf 6493992585651732906004) (lf 14698569931) (lf 14698569931)) (lf 3440941)) (node (node (lf 86871553228934) (lf 139653412798566) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819292335) (lf 8634085152666482901082) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 7969714100451206758426) (lf 1892455) (lf 1892455)) (lf 3408225)) (node (node (lf 10625756967207516225552) (lf 954868679756480552) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1035941177416278150) (lf 828747002958528520) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 974931) (lf 8191246171619522560036) (lf 974931) (lf 974931)) (lf 12885426187))) (node (node (node (lf 1630343) (lf 116554004594699) (lf 1630343) (lf 1630343)) (node (lf 1351106279510409228) (lf 8265042165009354391606) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916741) (lf 7305649320498383061004) (lf 14295916741) (lf 14295916741)) (lf 3195149)) (node (node (lf 5435957257) (lf 128654404042796) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 1053952271081717832) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701911) (lf 855785094202769428) (lf 69825498701911) (lf 69825498701911)) (lf 3162431)) (node (node (lf 1286173) (lf 8633850931400998748188) (lf 1286173) (lf 1286173)) (node (lf 106115691323553) (lf 101164197568520) (lf 106115691323553) (lf 106115691323553)) (node (lf 127008828350631) (lf 7305649331493499338784) (lf 127008828350631) (lf 127008828350631)) (lf 3244399)) (node (node (lf 3422871587) (lf 119852807929896) (lf 3422871587) (lf 3422871587)) (node (lf 110514274869385) (lf 747672310303211528) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023543) (lf 909828290939273254) (lf 2023543) (lf 2023543)) (lf 17046757502)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109955994943499) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 8264961094718503436332) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436432453) (lf 891787498379329544) (lf 5436432453) (lf 5436432453)) (node (lf 25233924214) (lf 972878686393663536) (lf 25233924214) (lf 25233924214))) (node (node (lf 1400971) (lf 139647037456470) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 8486511180285328752694) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769431) (lf 7453340366678639755276) (lf 66526963769431) (lf 66526963769431)) (lf 3195163)) (node (node (lf 10403094675) (lf 123158724870216) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 8265123246295321624660) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332689952801) (lf 8191327227616722354196) (lf 53332689952801) (lf 53332689952801)) (lf 3342667)) (node (node (lf 2214846491) (lf 1053928081825906716) (lf 2214846491) (lf 2214846491)) (node (lf 14161633475) (lf 5903588682303826657288) (lf 14161633475) (lf 14161633475)) (node (lf 130857656139946) (lf 7305658340891777351716) (lf 130857656139946) (lf 130857656139946)) (lf 3375485))) (node (node (node (lf 1089541) (lf 900819990092513334) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 9371900847131911159852) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 7231790286609372577804) (lf 7449731143) (lf 7449731143)) (node (lf 140204310388959) (lf 1071964475802632260) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 253963) (lf 10469310492) (lf 253963) (lf 253963)) (node (lf 11215841098488869093392) (lf 8486457142587358347328) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136354476007624) (lf 7231817312605183361044) (lf 136354476007624) (lf 136354476007624)) (lf 3211559)) (node (node (lf 85771907383428) (lf 16643981398) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356211743) (lf 1117012562409111638) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 882787995705966614) (lf 7181492323) (lf 7181492323)) (lf 3490135)) (node (node (lf 14966579355) (lf 1008900880973791272) (lf 14966579355) (lf 14966579355)) (node (lf 116561454579844) (lf 8191020976244990836744) (lf 116561454579844) (lf 116561454579844)) (node (lf 17114718383) (lf 972878685588357156) (lf 17114718383) (lf 17114718383)) (lf 116557292929035))) (node (node (node (lf 11074183301) (lf 1035933476472012864) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 9150620983040286703660) (lf 15772000427) (lf 15772000427)) (node (lf 14698586323) (lf 7969687071156861091852) (lf 14698586323) (lf 14698586323)) (node (lf 3350935) (lf 8781541999571487998020) (lf 3350935) (lf 3350935))) (node (node (lf 1695879) (lf 14227767336) (lf 1695879) (lf 1695879)) (node (lf 1466531) (lf 9371954901322555981888) (lf 1466531) (lf 1466531)) (node (lf 122610245001371) (lf 7453223277486374420500) (lf 122610245001371) (lf 122610245001371)) (lf 3211569)) (node (node (lf 1269787) (lf 774704900767809564) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 9371981937213971415130) (lf 17114325151) (lf 17114325151)) (node (lf 65427854647335) (lf 7453250302382673575962) (lf 65427854647335) (lf 65427854647335)) (lf 3375461)) (node (node (lf 123705863938193) (lf 109956934729768) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933166964805) (lf 7969714090555602108424) (lf 48933166964805) (lf 48933166964805)) (node (lf 1007667) (lf 1071946878650286116) (lf 1007667) (lf 1007667)) (lf 14227767307))) (node (node (node (lf 9740205138888510980100) (lf 1008922873824018516) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 8043735279319965663286) (lf 97318390243469) (lf 97318390243469)) (node (lf 119311307415701) (lf 8781388846397831544844) (lf 119311307415701) (lf 119311307415701)) (lf 3162383)) (node (node (lf 9731940489) (lf 12214517814) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091735) (lf 8486484168583169130568) (lf 105015777091735) (lf 105015777091735)) (node (lf 105785658223678075989245982) (lf 972878684514615316) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3326271)) (node (node (lf 18143888187405) (lf 8633895967397272535068) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624206496) (lf 101165002874900) (lf 106115624206496) (lf 106115624206496)) (node (lf 9076870067985174806694) (lf 7305658338692754096160) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342703)) (node (node (lf 12013838499) (lf 136347495612456) (lf 12013838499) (lf 12013838499)) (node (lf 14564270277) (lf 7453277314084833198088) (lf 14564270277) (lf 14564270277)) (node (lf 8121147447) (lf 1071957877524906022) (lf 8121147447) (lf 8121147447)) (lf 900805692213133323)))) (node (node (node (node (lf 1335429) (lf 126453166161960) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 7822284272944942678060) (lf 1368103) (lf 1368103)) (node (lf 182524299526212) (lf 999873890375827464) (lf 182524299526212) (lf 182524299526212)) (node (lf 16712130745) (lf 891809488611885104) (lf 16712130745) (lf 16712130745))) (node (node (lf 80999653353768227677749252) (lf 1117012562409111563) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 8634112154473037873206) (lf 16040468655) (lf 16040468655)) (node (lf 66526426865737) (lf 8191246158425383026700) (lf 66526426865737) (lf 66526426865737)) (lf 3326235)) (node (node (lf 12013723795) (lf 139651399532616) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 8634085149367948017748) (lf 16644571321) (lf 16644571321)) (node (lf 1585320401457250336) (lf 6493992586751244533782) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3178833)) (node (node (lf 2080595991) (lf 9150566931048665137180) (lf 2080595991) (lf 2080595991)) (node (lf 565315) (lf 5682263782215928414216) (lf 565315) (lf 565315)) (node (lf 1957999) (lf 7453250307880231714852) (lf 1957999) (lf 1957999)) (lf 3473789))) (node (node (node (lf 4630585349) (lf 100061329932299) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663433) (lf 1053936877918928940) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 7969660049559096819724) (lf 16040714443) (lf 16040714443)) (node (lf 140204243271902) (lf 999907981276201030) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 647199) (lf 109961632350236) (lf 647199) (lf 647199)) (node (lf 12953460911) (lf 981890277923536960) (lf 12953460911) (lf 12953460911)) (node (lf 50033349713947) (lf 6051252713483388846100) (lf 50033349713947) (lf 50033349713947)) (lf 3326247)) (node (node (lf 954848892909928580) (lf 128657491050586) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732696719620923834398) (lf 1117015860944044118) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15772442787) (lf 8191327228716233981974) (lf 15772442787) (lf 15772442787)) (lf 3391835)) (node (node (lf 1318945) (lf 1144008871808172072) (lf 1318945) (lf 1318945)) (node (lf 56630687899719) (lf 6493929528659879837704) (lf 56630687899719) (lf 56630687899719)) (node (lf 140203773485263) (lf 7969849213937586257956) (lf 140203773485263) (lf 140203773485263)) (lf 10470088732))) (node (node (node (lf 1105927) (lf 1144019866924613643) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 9372062976718496792620) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 828750301761896460) (lf 1744981) (lf 1744981)) (node (lf 3383707) (lf 1071965570347958342) (lf 3383707) (lf 3383707))) (node (node (lf 7600842271574581133446) (lf 15435874344) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 20669939732) (lf 954873077937373256) (lf 20669939732) (lf 20669939732)) (node (lf 1794205) (lf 8781388850795878055956) (lf 1794205) (lf 1794205)) (lf 3391797)) (node (node (lf 10404368998033136959498) (lf 954848888546983964) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581121) (lf 8634112177562782056544) (lf 1581121) (lf 1581121)) (node (lf 15504007335) (lf 909828290133966874) (lf 15504007335) (lf 15504007335)) (lf 3506533)) (node (node (lf 1008911880453079196) (lf 1053952271081603112) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933166964745) (lf 7453223270889304653832) (lf 48933166964745) (lf 48933166964745)) (node (lf 13651140118577370775602) (lf 828755801064947750) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 14630469643))) (node (node (node (lf 900799099506311300) (lf 1117009263874179083) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119165653132) (lf 9150539923744552026166) (lf 95119165653132) (lf 95119165653132)) (node (lf 52232775720983) (lf 7453250294686092181516) (lf 52232775720983) (lf 52232775720983)) (lf 3293455)) (node (node (lf 11879456905) (lf 128655075131446) (lf 11879456905) (lf 11879456905)) (node (lf 100617327796375) (lf 8486511190180933402696) (lf 100617327796375) (lf 100617327796375)) (node (lf 140202833862815) (lf 7305793440084505690132) (lf 140202833862815) (lf 140202833862815)) (lf 3440961)) (node (node (lf 88521223397525) (lf 8043681221830785957916) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 101166076616740) (lf 4765294659) (lf 4765294659)) (node (lf 2040009) (lf 7305703374689027883040) (lf 2040009) (lf 2040009)) (lf 3506547)) (node (node (lf 15235080355) (lf 1053962166686400552) (lf 15235080355) (lf 15235080355)) (node (lf 972888033719779464) (lf 882806691161735176) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986798679) (lf 7969876236634862157862) (lf 7986798679) (lf 7986798679)) (lf 981870486713761803))))))
set_option maxRecDepth 524288 in
private def p29918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37a7e2c05b07653d060618f41028d105604c84149d073a0c2264fc380da0a6c06f4fc19eba073a7dec1a1011a3ef27dfc2e90d793ef608782e91eb53ece7d984148cff030c33f8fbb8e961dd42d34fb98cca1b227dac42700c20e0c7da4fb780c23ed61ee83c28cf719ec0614fb3804e037a208c099087e104233dc67b0cca01e2340c68101850d0e31783429f6301840a34faf8b0a1012740c5171d01193e030864e9f5b19dc0614fab843a08a27d4c62106313e9e288844c9f4b018411e803d00e93e8e16183769f43199436c4f9f81d608fc14386bc9f3b0d8415d4f9b8a2e1132790c62f0b4d1af60308f490e961af41138011000e3c827a4c0610cd21a447a44f3f9e7e08aa1a0c62f06811bce3b986f29e4f030c79381ce9f33097c1644f2b802e030c795864a8d971d2c3654f97822a3e520a8c06b02a13e5603581bb029d3e3e03581151f1d3e4e0fa827c9f2301ac7c7c1ad029d1c4637c87109f1b014c7c5c2751f1307d410946798cf2030a796c0c31e5a0562740c0c3089a3a0433b4f879eee0da27c2c0fb05913cde0f98f369f0701ac0dc814c9f030184071809f00ee19943384f7f88a613ac2614f0980da3c22123c08f048d3df634686ae9ef701a40258efa9ef3188418f46758d961d2c33a4f4d812603ec13b8f4c9eef1e2437f4f758f0e3daa7b9c29b04613dc630b8f6f8c561e1c3cd87988d871de43614f6d80d604540a84f0985363c227b5c5f10c2d1cfe3cd873e9ed317dc30b47518ea214723c4c78b0f113d9e33f80c28e571e6c39546358bf613bc31a4f658a5e39ca3d2c7a70f4a3bd2342c6850f2a198a32bc0f70cad1b163c986c49ec7013475a4f6183da155411646b98f061ae27afc2f702a53d7635786658f0619920a9c06b02a53d5e032823f1ead3d6e03180c31e82052a7acc099082102ae04980aa80ff012c03f4f57807601d2337c7950cdd3c3e78782b69ceb177c3158e750ef53d5632f86349e9b014c05346c78f2a1b1a79fcf3f0d713cee0328f4c8d6b039c13382b68caf024c02480a68cab1c4406186570d01192635a86bd0c921954330870f1e751c2e33d80c28c9f030c33b867b0c92193c330870b1e773cec03c4f5386fe030c1e1867b1ea31e0c3854f4f8d7a1d2c3874f4d83da08a27a5c10f1e793d2603a800502893d1e04f82b50cde1e5436b4f45809601f27a1cf4101853cf679e80c28d1b1e0c3464f418d1a3cfe3c1867a9e7b19f475181448573030c33f82b90db7195436d4f3b80120f0a344c7930d113ce6031803d01d63c3603a80c31e1a198279bc2a700da0bd4118469b8ee61a6a79ac7070d553cce04980a89e3b3c7435a4f31833e0512797c7930d691a5e3ca86968e0f1e4c3834f2d8d2e3cae3ca86789e531aac0e54f279e1a1aaa792c0c905913c8e07b807c8d7704540a6468f8d1e1dcc35d4f21828a01d478fc6891e3b1e4c3304f1b8f2a1a1278cc6550d793c5e3d487678f361d9a10ec6bd0186195433f4215842a007c10e4f1587f2020a789c1ed044d3c4615a8f0f81861b54786c7930ced3c2e03682a71e1307cc118408380d2020a783c47702793c162fa8a429e0717c43198e699cd21852780c06f07120f3277fc0210066084a77ec6330cbf1e9432f87978f2e18aa77dc0fd00f939ae2f88e6a8ddb16cc320465d8cba1bb277cc1fd03fe17b232dc4650e62186432d878e9def17cc30a4ef58be23b82779c2df0f0e1b7e3cd86de9de31e1c30c47518ea2196632c87890c293bbe3c486590dfe0d8a776c2ad06c53bae06e850c9dd3182418986229dcf3a5401a4ee58bfa18d237dc6fb0dd31e9c3744ee3838a0d92770c6250c691b8637083650cb21bfa76fc7a50f4e1b7276ec2df1d2f18ac74b86e09db7088c176477d8efa177a76cc6a50e5b1e2c396473d8e7a1e9c3504ed78c0a190276ac7291da71e9c39e47358f4e1cd2768c32b065a0b5c12e4ecf9d9217b2766c78b0dc13b2e1bb82bf858e0afc06f4ec9805e00c42a04ec784060a9412e4ec585420972761c44f08c53b0600e803107613afe0fb81f5065d3af6195832f012e07d4151825c9d7711047484eb9868e0caa75bc06901fe01f275ac06907fa020a759c119026d39fe1c88e7e9d63026421d839108293abe09b802f04313ab635a87930da93aae06480cd0a0d3aa622081bb0a0d0cfe14482b9067e1b54377c7930ddd3a9e06680db03b90f2603783c880ff01a407e807e80030024002800108520f6c24083c1028e3a963868ea38ee61a3a750c3cb1d3f15742b385ec9d3b06ec282860d02a93a6e2a68e998c561d6c74bc78b0f393a560fb81f90bd93a4e037843b0791345e30285049a1f111406f4caf9a2e32bc2408d0e9d2306c42834e8f81fa06b40ee4e8d81fa3a2e034807c83cb03f403483f900fd077e0f280c903bd3a2630286229d0f01a407f80809d0b01a41fd80809d071c1c740c7930e3d39fe04c843b081914260d8852503b9141628480db0a0939f631583630f321e6c37e4e7b8c52100c73cc4c11cef18ac39e8e758f4e1e5a739c6170a8e1e1c3acc79b0eb139c61358e6f8c561b443bc879e9cdb18a420184c69cd7185c3198e698f0a393e3d387a49c9b04940b6445b8bee186222cc45908b600d26fcce4f1c9a15546fc4e6783f60a8411c4e658c5213ac22984c087d3125422583bf07d1) (ReplayFast.packedGroup 6 0x1c6c851c3a7084142861a3909ca13f0b0c2e4509d8b5a190284dc091011e424284ccf6f0c31425e046808b212b07140bc50939efe19643a050918a62162a847c451098d4236032870f1ea23c64385800d0451422e04884330ea9422604980f901bd421e00e8212a10b0e241f583c8a1070154799508180ae086283fc3c31f9e01e20ebc441035641c426a81d70a0d41f61448361067941ee29c8594a0f30a241b08f670dea0cf283bc03f07b20f0c83acfcf00ed41ce00e8f32a0e313547265035813e40d40e5506f81fe3a160278e84a0db06941748144a0d713741db5069809a0ff4040506780aa02aa832c1b9029d3ffe29f8ffe8ae312ec283456d8ada15c42f650638c5a143a830c5410bd9417e306863e87270e541c985ec9e5b023c1478f2c9e3b3c74114505d9d1a06b400e814ea0b716d431f50599d7e086282bc1e91f4a3c74113505588561d52829c06b0372037a828c02f026d413e1728152a09b0f9c03b904b8cd61c9c22650498376055237dc6fb06c5411e2d685989fc701ac7f1504585221c2a821c0191e6541060288f32a07703ec029903aa07f06840ac503d86ba0b44197503b84ee02aa687c1bd1a1d40e61bf83c0a06f16bc06f50358cde1ab2819c44107a1343e1558d0ea06311041e7502f9eba072a816c441079140ae73b8e64a0531a540ad502785ba1b7c37e8362a04b14640e5502387da0f22810c56307a1407e347822ca03b051c75186509ebf06bc7af501b87120f2280cc03307653df628a847f03963df40a35017890a052a794c7551e5140562308132a02705bc09f501187120f42807c025042540362a783d0a017014c79950098ca61b72803c2e5062940161bf83c29fd701247994fd98c7a0aac1ae4fbd9d32152a7dbc7370ef53ec676984c09f5f06e40a94fad87120eca7d5c62b0e060d921c6c38f071a17b27cfc1a30ea93e7603a8f1f1e6102a602980a89f370bb437486dc9f03012c7454f47850e08ec073804304ce3d1a7b0c71d0f393d561e98ff2861f01440c580a8860f0c1c2f2830e9e9f3d3c1e14f2188723c827a3c08b1e8d3d160328faa9e7f019479f4f398c4a3d52750c06f1d41195621786548c93019c3244f0383323ce2772c42b1f353abe1448f9c9d3b02447d74e6b85263ef23d3c0671ec11e8e0458f808f431894735479f80ae3aba3cdc1991fd51e660378fd88f2b06647d8479383323e7a3c5c4291f6d1e0e02b82128efb189478147798c4a3b923bbc06b1d3901e6030807880eb018403a407780c201da03dc06100f5162e313858a8b13189c2c445878c4e161a264c6290991131631484c4898318a42604159811a0562113c065044d0926047824882b702340ad415f811a057a1e1c0670785027e045809e8783019c1e043c780ce0f1a1e2c06707890576046815c845b0194116422980ca08a2115c0650455052e031814a828f018c0a3414980c605220a2c06302890936047824c880b024420246318c4a18c2263c629098d130e31484c28c671894319424b811e092a3bac06b1e891dce3c5877c8dd71e2c375475b8f161d6a3b6c79b0f311c663cd87188d471e6c351464d8f061932343c7830d0d1d563c98fac8c8f1e4c32347058f261db2381c7050e051b9e38286e68da71c1436946a98e0a1aa23a9c7550ea51d163aa87448e6f1d5439b47318eaa1cc238ec7550e391c4e3aa87128d4f1d54353476b8ef21daa3b1c7790ec51c6e3bc871a8ebb1de43ae46538f4e194a3b2c7a70ec91be637c87768e9b1be43a647278df21c9a3a5c74b0ee91cee3b9873a8d631dcc358464b8f2a192a315c7a30c551e763d0862a8f331e6431547818f3e18aa3bfc79d0c55177e3c085de8ef71dfc2ef46538ef6177a00bc653002d194632880168c9b193400b464b8c96005a323c647002d400e0d0828f06793c4e0328f129e63043c0318f30a003065c8004f7380da3dca7bfc6291efd18d631286349d8f025c7634ec5812e3b12206c099081902be04980ae846301b4118440f8132103a209c099082508e60368238846b01b411a423380da08ca11bc06d046d097604b825c879701bc1e5415580d60552042c0690109029e04980a6815b024c056414f80d6053a040c0690101393604a8e4c82db02540b643cd80de0f321e7c06f079d3a4e1c88e9283cb013c0f24e6780da399a35dc06b0d754006046810902e205627ffc53d00691b4637187790da13d5e0768f569ffb06b40a9414d80d606b40a642b5851203c41b082b49df701ac0d68efa9ff708ec15b40a9812603e40544ff98362149c0ee4ff78a4e077a1e8c06f07a13fd634686f09fe7188425b4ff18a4e06c42864fef8b5a191237ac74b0de91af60d286bc8e2f1be438b46958f261a527f6c21d04593fae08381449fd300c41db4fe7841a39ca7f2c2a91fa701b47e94fe3835a037a7f0c0c9019a143a7efc2a50b8919f6034804d010112fe25f8e74818719f40614f23809201a47914fdd809a3a327edc04d1d6d3f661fa80809faf114c73d407d804a007c03e4efb829a007477d4087809e021a7eac25f056d3f4e2b282329fa3023c7ad4fcf8e0e198232ac061012219547da4fcd8d2e1c227d7c3831f5d3cfe79f80c29e270a347894fcb8e3e113238ac7090f2a1c527e4c0970532037a33bc061018619dc3c9866100f2001c7d54fc7858a)) (q (ReplayFast.packedGroup 6 0x47ae316850c8973208c225907700d212e48f58c1c89730f4c83b84750971208e8de844b23fe0f7c8fa8822a40714bc2a251f785263efa411d1ff07be47dc225907700da009484088232403374c11e8e06a3ff41dc8f5844b00de39728fec63d0fdd47ee36f82e2a3ef112c0378d0b08960f7c8fb91f9a36a33628fbc06d19ce08f483b882323eb186c3c787530a35410e1ec8e30876b009c00c83b49a93031c8214c5198a235240ba8c6298a305dc0b88c50a3e71a240a251f18fd61f642fa861b0f0e1e1436f873505be177424451ef8be218c28f6c23d0f8547ae25084951121475e83b84aea22b067c88a4c2387a646fa606c06d00d22fc40358bc90c1a18dc305863b1846475c6064bcd8f0e2e5e36f82dc972b2e545d08b9302e62e7a5cacb95172e05d45e64b9582ee05c45ca51bf804e00641d951bd87a646de25b9077a0ee46fc1e991bd0c4201bc0368ded0f8646d48db51e9a3c230028f3c2d1061941fe00a800720fd4796161837aa3c701bc8f183dd07c633fa8f1c06f00d22ebc1ea8baca3c30f741f18e2ca3af0ba44225077a0ee46fe2bf87d0a0ef475c83b91bea3bf0dac2e38ed6a0ef01bc0368019004a477c1ee8e0320ee1f0a8efc3d300de01a460c91bd8af246f28eecfa50cc208943aa5077847a08646e65027859a409a68ec4811a39378e1bf90769b2f365c1208de2a3b701bc036806907b60f9c5f551d9a3b221a42488886a3b3123c24d886297f708ec11e8bfaa3ab451c16e4c2380de01a46118555183147467d082b6a37f46fc8eb8069183a1f0c00c802523aa08f48e851d78afe474a8eac7c300da00640128219041a366a8e9c7e10fa212543ec51d18432374a5e5c06f00d601a46108bcb0902306a0a5c22d0d1e052a8e7c023003204f28e6c3390ef2472e1b191c98e061eba8dfc621237d471e27283b0a38b09c416451c3868e0dda8e0c06d00d60d4c1688310a37f15fc2bc806f1c7646f63f287d1077e1f628ddc06d00d22f9c6f082411b2946e611f823d1b4546de0378069180208f46d951b58032009410c51b389a210328d8c3fd010946be745801f046146b6333870d07ba0f040048076a0fb066c83e51ab850e3d12324c649045146a6168832aa34f06cc0a751a586fe0f5c1e051a383d2468614a8228a30f01248c34f15809e3c528cfc021004e00b4019845908f5467622183caa33715ac88d519981b603340f15197819a032c31e85c4a32b0e2c20651938c1a19028c8c4bd02bd0d0e0d482970685463e03181a71ecd46361cc85eca317135c73f5189851a08b28c3c0f70101461611491850d7d1b3612486cd230b1be42d15141a282168a8c1c5ed230310fc2c68399081d45fe3c0876b0b0d45f60a78310a2f71efc09787d4a2f301b4119802b01bd1cf63c387590a8905e639e8178a2ef16cc8bac60b0c7d45ce0258082a2e3451c16f516f8a62151289dc5cf0ba244ea8b6c60d0692190a8b5c3a30a8945a62e88616a2cf06bc87651658a5e151420f91638e3a1d7a76cc4ed098105f60be8ed908cd3fa600e8fe8a2c30ce41b240af80aa02ba8afcddf1bde16146fb4f1d9e3a01e28aec4171bd5456e39a848aa2b3026404b85e10b351bb630586eca2af00ac1185015a02a14728aac57f0961454e73b8f7ea16317d485851518e62118a8a7c4031cc9330e2838644996b330c65a81731865453616f86e70f2218628a5c0930036025c0159132a293151c8a3c75d0dc545160498097058609f28a1c2cd05bd45063a58f66a27f32fc0b98c2a82f705ec315513d8a62151a89dc46522730b7c89bc6e70e6544d600d802b0425156e2ad85eca267086413f51318f0244be3ae8544a15f42bc2c4512d8132025c823512b8bee0bbc30c865d0f2144a627684c298ab05dc0b88c54a24f432c2314c6982ea31a2892c2a103f608ca891cf1f0289448614d911aa23f0e8c4ea42038402080c2f6511d811e0a147b3511b83e608ca88cc06503d2191a88bc555078944560878f40a22702442188754a2230a4c0d4870aa21f145428c8c1ea21b03ec13980aaa21717e43195109820206bc06f5107820244160d880dea20738cc1f18e42a203110c1e750ff8532165412e47a58f4a1e1287ec5310a9543ee20c8417186d43e67b7845aa0eb41d41e050f7881a167287ac3150c4543ce07c8c3ca1e3015c09e467583da027c33a8246a1df067c0878158a02b1d4c3ce4045808a4052876c0970546037a342c3e508c21a1403b50eb820e043c61346858d0a04ca874c525031e07827a0c0631e813ee67dc8246a1cf098c872c1ed048d438e02d8218a1c3016c01a50df850a07ac1308248a1bb03740668233003e020286dc1b3023a0552868c43b21a13d0e0cc8f43029143662c48333048a0ca286bc34505a20ca286ac52f0a8d434e227848f08c9050628e87530f5904ee0a0801d027543461c883ca82f71aa40bd43b98eb61da21d7c3af00420ee2867c2cd0dce0b72866c62521971cc43ce50c98e561d642a285d908c5132627884c8a18f081416e50c58f021dac2c550c38e8243063c48616a17f177416f50bd84ae0cba32dc4930cb542ee353879ca17313b426250b78be218627e3c2bd1f8d42d62db80dea16704bc0bd50b189264262857c76b0f0142b61998364a157095c2cb50a98c56172c30c50a784ae0ca2852d08f0e86) (ReplayFast.packedGroup 6 0x3d5c69487bd1bf51f86037806b1c3a34ac3dec3b5020e117c099467597aa19d427187e08ceb19d4225818d07c62f54173811101d60f4c02f8c0b03321ef41b581cb0d5e1a34803879a8f7b2f5427283d30222063433a83e317aa30346058107033203ac037805f004e00642e383b11c92395c14982e9085a138c79e844b0f79303603783d300da009c00c91c71bf5302e037806b004e00648e38d348ceb2f54173818d0222302c1e9806d00de38042e38e5f052a19d2605c06f07a6009c00c8e5d07ca471c7284bd585ce1efa33ac06b00de34e40368e0101d600ec00c802517923e946e5821304be09dc1388c9b0cea383a5e4c199020e03ac01d86630cce3c6c35881330396117c28891d685cf063408880eb018e01bc036806b003205bc0bb817105ce380469c8c9b1ace0664053825f17923d341398dcb1c1e3e940f4828d1f712f26035806f1a7201b47008e1f17923d5c11f8fbf0cc2392c362832521ca383a173c11102de06341f183e702ee01bc1e98d4919320b9c64e4bc980de0a1c149828d1c360c9470547e180de38ec22587e0978f08f46d24bc58032403a5e1c62d06b92ee626e83b0976b009c00c84e1076106360c684e10faa0f4c0378069004e00641d883a1181d0636034806f031a3002456c495093211d683b88ac831b01a403783d323a63fcc60c41118222308c0378069176a063423a8f54976b30045ff83d5180911d661181110046006427084e3027211d25d9c06b00d22f0c1ea8bc688eb01a48f18bb282232ed41f18111031a01bc23a8d0a8f270ba43c94bb7a05e01d223ac023003211d409e4bb58222308c0c683d300de38b43108cff08ea12d25d8c78d0c3504461ee83d91846044403587d9090a34da5d0c1811e6514b637382e288f32ea467983dd19e90b9e013801908e60ec20f8c1f118020f9471641f187be0f5c5ff41ef8bea18620c6c11100de00945d08bb1031a14b40f882e708f239746c8851703dd11e61e9806f00d647641f283e71ca234e423c847f10d914b65d8818d07a601a429691d907be0f6c23e83d710da11e4608452d80da01ac012852d07ba381c69e9081090a374c11e881a831b034c063818d03b92ec6011801909c6138409c4baf9de6185a5d5c0ed047e0a1c3aa8f410cc2001403a4ba180de2e845d58d0d07ce342a5d5c3df07ba344a5d0c06f00d22eac5d74b9f87ba390a5b6c3e71c7514b6035806917ae30745e48517090a221a0f8c4e900de01ac0348bd51832443c5e2847f110d04460f8852d16da04425cec1ed1e892de68a3854c96db0f7c1ec83dd07a6009c00c83b31cb1044608881f10a5a01bc01282e716da0f9c84091ed1b952db603783d31cba0f8c8df8e5291230a3479d4823847a415a296c1f107a601bc034852d1832305c1f091bf181d14b603483d30a5a155e60e83d5237e304a296c06907a60f6c1eb91bf1821121e3d28f6a870b08ec8d541f1870a0444034852d03e2307c1ea8487182907c629181f08a5b0e140378069182e155c296838500d201bc6008621091a1fac2fa86150f0a1cd424484530fb9155e296838500d201bc6008621183601b45f5806b178a035c069855705ca0ba4605850f068e0c622abc557107a1ee630691c08aaf035c069850e8a5b1234034838500de01ac5e2806d17d630040f88c1b0a4e2f540cc80f30c4213e402f87b10fd61f643f785f51ed61e1472787351dc218c4244829305d210b422a8f3c870b07c4088838507b2473c254848d23e10e1608881f10a460e1225ccd8507ba360a243c477239d0e16037802300320e147838e54870b0f4c1ee8e5b08ee0ed20f8d1bd03e212e4088838507ba0f7c2ab438583e212e483b88ad01ae034c0358069070a30845e487b91046229c443850d090e303430a806f00da1e1c3ac852d0b6615da411c3bf110d1ee60348c1307aa30720f8d1bd00de01a40f88385183107c60f8806f070a1df672983e31cb907c625c9077115a07c4088455780da0094840920110390ef62e882de870b12e483b8385115907c60f883858932221a0f8c3d3004e00641d8847705ce01bc0348025183207be84081f103dd0b9e037806d1c06476c70041ef9b9a0f9c6e54111822201bc6858c2323c5044608884b903de0f748fc806d19ce07c611e881c83df0f4c08883d907be0f7425c81f119ea344c3108527199203ac5bc806d19ce33d40358cab00be1f643d887eb077e120c24383bd0c2a1e1408981ef052a0a4c68a8cfb0efa47f20f8d1bf1a0d04460348bb709720f4c088907723a612dc5da411180d201b45d2806b173a2ea406b805f23fe2e840cc9205176a2ecc8f1842907aa03cc3108111077e120c24381f105ce07bc048808d17622e7c175c4d723290b9e034806d174a0a541438bb90b8e2e9a0f7c19901863d9c3588f1903dd07c60348b6d00da2e940f481f102261d5c2a441ef833208b4172831d06be073a089c1f103de194a088c06916da01b45d2806b173a017c3dc889105ce0bac14982e90e163d6c7a880130222044c1e385570aa6481a175c06910462ee2173c555052a1c2c7a883c700260e1c1c28f5b05d60b9c903c6150ca61e12902c4810fb147fe2938bab976a0f6c5d9482397561e8431e88968a5b0e6c2968544897301a4288844b104612e45d951f58e1a3d44751870b0016051a25cc5110971))) (q (q (ReplayFast.packedGroup 6 0x130290ac5fb09e23ce28e3c9a915b607148e3521381b60d72908c7870e7e2b2c7328ac2909b029c426520f8bea3bca906c031004204f2905c44f0ee5482616682e09f0f3e1c30c5205848a3cea8ffcfc70b9147f6398875e9acf1e5c8038ed31acd47e673b908ea3e3182c2bb51ed8926127c57751e3893a476e2498b3ca3b30ccc19c91a91545475e18591d3836604740b651cf8c321e1c36f872b1ea9471e199835315461b848a151c18c4a3dd28dfc493132d443e5b58b590c4a443a8ded0c10ed146de3b6877f0f0e3b341dec3bd0c2d46b609789a6a34f1cc423351a1a196119a887ce77221d46763108bd2a32317b4195860906b9462676682e28dbb1b7416e51659c2a35f428b8e18a25708345065117825e233a888d1fb0f0d443e2288ed8a187114476c85f1218537e62788df8a213118c24483d50a35440e302905a9dab11448478ed508c52cee2788b3aa1d343243c348bd825e22f2243c4ed090d37e619c8df89eef0da47bb8616a1cf3cec55c50e5a206301a862c021043141fe21f85c88cb7113c32d5071893a11a2160c2c105011e963d286188cb717d432d506b8936123c5774659963e263455c8b2b16263b8c2fa84970cb21bfa82bcecd05bd40d60d580dea05f3b348a14f758eda3dd27a1c0631e85403e2478b46a00f189c8624861814e21827f9cf3b15ca12545894feb8c0a190a7ecc117027d3ee624d849d091e2bc27d2c49b091e24527bec49712413d5e0d581e09e77189c79d4f55a17e119279dc531218905ee097817a9e5b18942f890989e573dbc30d4f078bea4262779c49721313b9602d906a9d8f039481a4ec5833a3df275ec1a11e59326e0778c9a9d5f03bc8d64e9d81fa0212734c3a322c9398e07a82ba9cbf01948884e5781d6072a32ac0ef0ca9392e0d191909c9310dc88b4e1f836243a270ec29d2211132622984c89c370a3c1234e0f81e63b92705c0f11d5d369e2178e9c8f4f0a443d347a380721e8a68dc1fd1a35315e02d8c56981b06dc6064d97836e1ef26c7c11d234d363619c87789b1706f47ec479b80c61e6a6bfc0ff0f312f262af8bc89af706dc8384d778b1e3b1a6b7c5550c91359e2ec84c697ef111415280de97bf2fdc5ef823f1b4d2fde11d823d17ed353e2209084913b189431488a4911f02444478e65113935262f283289a7b07cc1184d3b85a20c2269cc4a90c4534de1a491929a6b082c86a4d2b853608da694c02f003a086268dc2f3046934560f982349a1b3c7c03b42b584c20ad2324d07f0c91342e0f6918899f7015c09f4c69874e43f233ac67518d2353a655c4f11fad327619782711d79326e1f385190899326607b8fea98c70e9c4b64c5784e23e223f0c5f10fc1308e2b1919c983f07ec7624bc79b2e08fc5e34c1b81fa46c2606c43d09ae142a4abc20d041e255a605c10103b6138c0f142ff813201ac18282ff1df217b41cc803495ab302c55a849315a9302e247849715752f5612b8278979317842f38ef917870a6c1194bb7811a043c0cf8f2a976b03fc8d84bb3810a020c066888780420f221dac5f3076921de4438877092e21b2443c49d0926221a39ec2cd1ce90ed6297873d0c2d03562aa91a0814f0f4c05380d5237e01ac5d983d907ba34da06ac3b507a646dc1da80d5176a18843f54bb5876a0f4c30984e1096922b622884628fc339a4318438583d20e123dec4d702d91df60cc80f11e81155e2d3836b17850ed61e983b5014e155c1ee83df07b22ed472c467582ee05c462b4671a0ee1faa1dac0a70aae0f741ef83d91cb20f4c06b80d30fb21214731850709ba0ed22abc557240a029a2abc069014e0f4c2ab44b78bc617ac18840d580d203541e98c05014e0f548df8bfe81ab308c06a42e7834e0636242814681ab029c1ec83dd1c61029e037818d014e308c8f08e3a814f0f4c8df818d07a601bc06a8621096e063403780a70a520352088c3a7219103563be83e707ca3942053c18d022201bc03682e71b0635dc0538d7f01aa0e7413b8d6f047a031c00c8f3300de138c40e844b1b1d0e76063801901550356037806b1a36041c0368d7700760f4c02f80270032318c04580e301aa19d4338809f04be2f146b78fa503d2198c3258f1b073a04cc6c6845f076119d606a806f00d6346c083803b07a61a1c099845f076a36341f18d8e81ab01bc63180e300d6346c083806d1aee00ec06a80c718a21ef46c581a505260ba48368fbf0d2208f437a8d6f067a0d7c164825f04e219d46bd47bd81aa031c037836b064a35ec7cc867580da01bc6bb81ed051a022c1e9805f004e006412386c90c9a0e741d98d8c814f0444037806b05ce346c083806d1aee06347ab82870cc21b14344906d1b1619d40538c6318a20c948738d7a814f04440c682e700de19d40b7806d1aee3d5c33486db050e08fc07680c700323f54053467580de01ac68d810700da35dc7ab86631e3600ec1e9813308be0ed41d08d8c85cf04440c6803b07a601bc036806b05ce19d43de80bd0332066c6978d291a7234ac1f183e71eae08fc69a8d3b0cc2198c3108f2f1e360ed422f81330022042c113912b0fd51ef60c6811101d600ec1e9806f00da01ac3de8e011a72387c0838f57047e19845db86890a221e544568bc91cb91ef60c6811101d600ec1e9806f00da01ac1f1844b03961abc33286870fc2) (ReplayFast.packedGroup 6 0x4704920cb5b0c52114409783a7234148d690f820d137a15e44dc522ba40a40f60b6903d065944e689c8468935304bc4d490fca21348d43af4f7585a2435c1a286090626307c1844eed841a26fa5e6c4ef0c6126ae16686010ca5269e1998eec8e6f1d4c39b87310bf6113c277910893230b44307830c931b124c24f8aea92df2a6c91f8a5288b72f3422d496d8c4a18aa1dac6050c7d0b861da896d05c243348bb896f14662c9453e820f0a5e452491e4977859a263437182dc92df4334200896f12ed2636298875d0a8d25de313917f0efe167c766863f0c0a29fc91f8a3492df189c3bf917f0f12167c31f85ef0c2d0b861da896d09be43348bb82e1246e25bc4d38977074e083c29782cd0a9747542a542e192da43341da9237025e10041d390e722860b8450d496d89be0ed44d58f75132225b44c686250efe1d6c298820f0a8d3dd61da89ab1eea28cc04e8b2d080218943ce871d08420e8c57291c10afe2caa7bac9ab076a3dd486784010c4e1e043b5913318c628d42bc8a309eeb3dd4867ca3718c7083c90f49ab89be0ed491589ab076a137c9158c630c4e10049174c6398c6433a91fc20f247b0b3416e523b8c4e48ba91cc46121f948be1d3879d0efe3cec38e875b08420994634522b876a489e91b812f0802489c170c09d041e0e9c873842105c21c6c2eb8780a31b0e5c8c6522794ba0e9c312879d0e62119c2278a3ea3c718943ce871d214514b610786250a5a18aa52bca5f2266295a8e3c7810ed644ca8d6c20f05c53dd63138f7495ab03740668ad4a26714dc2d08586a19f14c43139130a18f433c31549ab935625bc312820f074e3a6a838c2d1068a0caa737c20f18d12b56164907e957b0274737826c93171e7438e84208cb3127409791ce899f0ab42e443b58132137c1da84cf09a20cb419782d705a219644c59103081e009c0108fc7043209e24c5d22f20e20d7232cc0c901b6103c0108f332265133e26784df076a2af48bb8d49219a46b419984db0cb2189c4c5898f15762c848f1862a9317189c56a90c7131626242f99099130f125c4c34ad58c4e2adc2f98ad52131431e313862b1cfa1b9c8f182ad14f209e416690c69f5707147d54abd899e2af45968b2b0c4a17c484c922b16252af626f84cf0c4e2af44c8898f0be242644c3849709b6262255ec4cf076a41c455e922113d52af63138401238e2af43c0875d0a6245fc8b585a1154e15ec55b4ad595aa2ac28e3c4db0c4e471c315876d0f0e478c7b48a78a3c71b9c38181c506ce0da416582ad244e0b728e3c62705a218ac3b683670f0e3dac59149a98ebe1d843738731201e0b82267c4df076a133c6a490cd235a0ccc26d9237238e04bc4d4897912ee478c22d82cd0f0e1e4436f870305ba0d8c10282ad04f1471e91c91c716c548e68f191cea46f189c3c0875d246314c48dfc3a70a89133e26f84cf246248dc4d489ab0c4a46fc795523789b62d8c09791db239d133e26f83b520e2133a917c0cb01ba0af4207827d00423cca838c2c320fe09e413e840f00a600cc10c43678d521c0c0e2832f0652055c199909506ce026c156827ca01f177423344cfa462133c5b589a90c4a04bc1d3879d0e62403c23444cf893a48bc2678add025e18941d3879d0e6241c2267c49d099d48c61da84010c4e1e743c083a70e3a1d74210923121f9133e26782ad244e268a91ac73108d148c6102809b04fd489e1028278a25716848bf51118be6185a267c12f093a44ec26749a3825e44ec88844cf893a07147c343b5848a100426783b509b615e42bf8f3b163e2c947348ae4932f083486a43b5899e0ed48d68997165a47045954997848a100479d44cf876a46b4161824509be10044cb84db0af23cec2bf84cf1346269c4c28e69889639a2267c3a7025e133c87386250bae44ac1704997876a46b4161824509be100479d83a7132e26ac31284ce932f0ed416191ad0802091479d83a7025e48c4873922716d62a8c31282cd0f3a0b8438e8996a44f0e9c09790e722862a94312879d0e62489c2345231868a13448d451ad868e190c26891838bca3ae24cbc421040a026c14044cf8f3a1c74210809b0502081474d43b5848a137c2008997219a133c8bb8f3b076a2cac592852f0be639cc10689e8876b3cec1d383b513522a8c097914321cf1b9437387310c56175423343b5a2ee489c79d91cf076a46b2267c6051fd618fc19084cf230543361a98ff38c1a190a4cbc24509be10044cb90e71e7626345968b13219a48ac59584db163e15fc7f9522b892e136c58f50cd8c4a136c9158b1e932f091426f84012462136c91a8f3b074e43344d1848f132d433609790cd167a15fc83550cd889e123c23390cd16c948d61228f3b246a265c4d5844f0c4a48b291acf3b025e0e9c234872f0e621d743ce86250ba644ac2a55231848a137c2008f3b2462489c5b589a9168e189409783a7089e4682913c4db244d48c679d9231025e473c5b5862524670e9c865d0cb08d1473e89d91cea46326a4917c997135617d43129098a45b0e9c893522b838a13bc80a5229872210ec2075227893a124c79d8b3ca44b0e9c231503d82da40f26a4cd490c85488e16684531ce9264e2498992a443083490fc627243b14c490dce990a8d2f361668bcca2ff189c298917ea4332d3c24b8b34a223444430c521789e2)) (q (ReplayFast.packedGroup 6 0xcc7ac843f1d6228a4200821b213e19744ce8ab91345274e314902a934710045ac862919f1267606d80dd169e2b4c5b191030af2177c59e8b6516be0d7454c82391bf119762608f59087e086c84f8413004200cc51486130cba417c82d86450bde0ccc777821913a60c5c30b820d16fe3dba32eca29098219748e08b5a8cbb28a4260841307320e5c314865d1ee217bc2fb85ed05a22a9232ec5f10c523dc210dc4c1082600840198f59019a3ac451484010156086c4ce8ad51a12268c32e8ab98af215fc923862920562d0c7348aee93472d3c5b18a5116ca15e42bf820f167a2d7c58084f1077e373a32ecb5914b62dac314820f161613b432e8dd4933b28a4260841300663d6406e825d073200c421f80db1d620b8404c84011572342486b8c7509ca05b4768899d0666268c5ad8a4916aa17c41078f64934718a43cb8ed31cca2d244d184ed1e7131d65a78a51153218a48994ab98982104c0198f5901ba097401880db05c213940b68c75157133e63cb8ed32491295e312913294530b842708a5705c213047ac8413019a00cc010857909ca3ccc10c857f22061004514840119f2318c3098401225648d2514cc6319f228a2540c20f041a26da52bc4c11eb2295c82d85e505c2139454050c3949648fc5494a8188263d6401880db080205b48614a5785c213942608f59087e295c84f84130062036c06e84012455295e17084e509822a0420980311eb2036c0b6803301ba09741cc843f1d62100455c90d7133a189c3c0876b18c6295a8bfca93159a0ce45ae5133841e431a78bc5fd1e2d433e29d85eca0af083c10689bca07b13c42768b3ea04f307c1944f1786723ce24cece7d0bca15dc4ce8c1f054e0cb273ec32f06560a8c12e4a8189820b8473e8f59087e427c68484e51eb210fc84f84130066037412e83990062036c758816d20e20cbc2f2899d087e427c2008c631502487c78b820d137139f62608f591cfa416c2f786529cfb13042098f5901b60374170840109ca14c40188e7c9eef17c47bb5007841e26d256dc53115b53dde2fa8b389cfb40f4122900698eb416c2f2832e9653055c592c33306592b6e2f88fe713f52aee0e28f769573104c0198f5901ba097401880db20792ade2f483289503189c3bf878918c6444452c496780b20eca3bdd0990efe174482b44c189ba0b82177c49716250b864b382ef0ef628cc1708b1908260e641cb8629041e130459585df218e29f2260c2ef12ce0b8458c862909811dee170896705de2c642098399072e3d6421f8629213e2ae42608b2b2206177c2e48b2d14fa0ab419c8e7c89831dfc3c49111164a45dc7b58b2c85df0bbc4b382e109823d6421f8579213e440c2008627219e471c6318a3089830b847ac82ef08260e5c1cc803112ce177c2bc910301b60374200907f055a15fc922862709821dec3bf8e7d1d9a0ce491e820d13d91dee55b8aa71cd22ad22efc2d10c1217b2208cecd24790bbe177841112ce0b847588f590826037421f8033006200841cc838b213e09742ef909f18c628d22efc43f213e100406e90d701b6189c3bd84e302da0cbc16585e5133a177c3bf8ecd041e0b723bdc43f21ae033484f80ab04361dec530c5f70ca51dee5408a7714f2284c10784ed1baa372432ec41d18e9194e3138f708bbf28dc78b8a3089832a0453d8a7714f213b44bc42ef92ce2b6c5948abb12ce433453082cd22ee2adc29b862705c217dc55984011eb210fc32283331562114c3bd85df0ca61d1432e878509820bbc23f861496532b6c4b382e1219a3d6421f905b0c8a17bc1998b291ddf41fc597c2ad164d2ca63138b1b14fe2c542989222964f3bbc30b4adb92ce2b6c597840122fe16845948b2695b7259c56d4f178be246f48994ed585a20cc256dcadb1653189c3c0875d0af6487c8b7820d223d2b6e56d91c116512b6e31385f31ee125e68998f170c61259e4b382e11daa25e24d1c5f30bea2d0a4bcc967219a104491b82e11eb2416c2f7843f0c8a0ccc7ac840120fe0ab490884e3204e2b6c4e98ac312f2083424989a2a04f0d8c37f87890c2e2a8c505820d204d4846156924b15b62b4c9088616a4970d8c37e86ff0e7e1e2430b924996c62d1c7328b58a40b45443af50c3a40a0cba76ad1031eb110461708347082219126a4c20f041a26ba684c3470c8a352421f85b71a12105272dc3a71da939560c4827e99f3481413f4c159d3245ba585c20f1d351cf629886270e7a285a4cec2310aed259e1708b0b246e33e4271899d0c52259a585c2e1246e430c75884011eb2104c066803300420e2c10c85790afe02045859247074e305427884ed167930566e48e5b1caa305410683dd13bd491e5a78b551cd22be2585cb6516d239a458550c399f248dc86189530c4a138c4b3c967074e443e1068e9aa1870b8491b8401248e492486191c116c5430e92390c3221d49268e08b58a48f2d6c5b58b650c52114424e922c945329545148e6914b14916271922aa487055c920c245065d18c62d085f90c61489e2289126a40f0b3490351d998c629328c8c493168133e667c92269a1300cc12e4ad595aa3d6267cc2e102de104c0188f5901ba036c21f909f207a48dc010813f02da0e2c1cc8397248204bc921907f055a47648c88321074e3424683862f19f147663128adb23b239f2921c2e1246e) (ReplayFast.packedGroup 6 0x17ec16684e51cea113c58b460396a6180c52a453789be10444758a2105a22ae41998a910c4e1e5c3c08e4f0eca1d7429b8a95242a28ec10790fd074615fc5754a958af22d32548c62716a62d04229879708063b4c54e4a21882223ac26f85310c4e2a4454a8a21148a28ec55f8a169443104426f88eb152a083c51086270f2e431c7698a85080633e2510c62714412afe19c9214952b2d4c54a8a54953b131c9218f3a952b14c43138603953a180c5a04a9195ae2b1c5608a650bf6488a510d133151d23ae51084df02ae494c20888eb0c4e1dfc766820f247a0b742ee91028c07083c16684530c06402491e4a899fd648ec2834a778ee61dfa511c603059a4022510c4e524a6181426f85310c4e104493682cb0efe3b3451082dd041e291450b8a3b08a21dca510ca2f247e29e238ec0991f6518c61078eec882318c420884df09ca1c724c6c20d200d1c764c686251eea1dfc7668a21126a3dd4312876d0f5213b438e83330f2e3b4c7bf8add02ae025c768829906ee06fc494848f20292886548923f149126367ba905f0c4a1e043ae898d147239bc586498d8c4a1dfc7668a7709370e9c247898c882318c47ba849b09be2e5c3bf8a2112a63dbc5218411151928865268a950823083c2084773859a180c3b948f9859a180c90547138e261d7a0a0c1411dc11c7631a8779151118c624d84df0c622e5c47c871d09da417c3b6862b0f2e1ea43698ed31b1a288454482d1165209144fa8a3f04d7083c1354a218f2e3b4c3b687a90c6a399419984bf157214bc2bc8a9e8e3b2e5c3cb8ed30e3a29748a78a428e3b2e5c3cb8ed30c561b9c3698c631692083c7bf923d02ae2a94168832f141a0914135c2b304d512fe3cb8ed30eda1ea42fd86351efe1c7425f48f9972e2b1447c905f144523e682f876d0c561e5c56187a90dce3b4c10786351efe0ccc0ab8ed906551c76199815705960caa318c49b09be2e5c318871d0eda1ea493e8f1711f22ae41998635125d1c768ec8b5a8c632e5c5678acb1442083c55f876d0f021ea43ae863118d22b2438e857d20d52ca62768329065e0ccc0ab8f390b9e130a56ecf7f165218d2562cac5159e3dbc56e4edf9b1a3b7c91e527d89da13bc4974abf89da2afa2c4c5310b111b3e10786cf04d949ee10689768bf317e479c52798da61d8293bc6290c4e2922933c2a51dad48ee76b84451fd5305621e850695c3119c8fe916e91df0b34107854ba2920b7224dc57f24a6126c48d8ae111de174c2eb83a309be2924107854a91df494c4774ae18c5223be3bf8ecd11de48fc47f449b8c4e126c1d18c148e3b0e8c87e820f09ca287a24dc57f09361c7427284df15c141ae26f8aa88e3b189c38e906aa15b13a48568feaa0d7189c3cb8ed30806399448a471d8f3a1c7422583a30806107a24dc57f09be126c49f862711d2083c933449b8c5211441d3849b20d6449a24dc49b080648ec47252758c0a43d2939c3a7131949c61079268a4db39f4197802f24d949be1c983d0a4db00cc22e8202a4d70e9c45691fd0a9949a631392679d3231a292cd2591225496e92d8916a4cb17d484952638b3e13a41da52618242054292fc43d1eb1497678d8708a4b712444985259892a248253bca771459307e60f925785ea0ca292ac02f00661172929c35315714946066850ca29b0d1c8a6478d8c4a189c5b54763887a103a2acc78d0ec61562927cb67207a39ea926ca5b05a20cac1998ee10ba20b741048a0aa49707ac32686c9048d46260fa918894ef29dc16682dd0412278a924d0f91e5a2a7224dc4510806118e24d83a10896118c20f871b0e5d491e2fb8f70a48b056434d8650a46f007c01983b0a2d32d540b09168a37b18a43138b4ea2d30d4c8669193225316d42834b978c4e2e5a854d0a90dce46f416e4fb988a244a2684d16905b92c6631486271631033e0678d08931b113c89347d1814e1f42250c98d1f721284495498da48a263491b5245961e2c8424c8ae28d7b34c46f98c071c2e38a414982e901da1af291bcb0309222cfa91ac14f060d45f6302834722163b5c2228507019e45f2915cf59244f10f421f83b4a43f10f4286521786560cb404b82d6a423025404b832c8943125c2508914a04f2d540b18b55204e05840a742d785ae0b6401a4a638c3217dc2fa8a62a29b0cb419580970bca45328c1d183221547561a38374a3973dfc47c51c78c52189c5ac502b95262a2c8158aa2a1531e4485451bd8bae174484c5189853209728bec1b71a1145361a38ed1065a0a94320512b8bea17dc542502785a20d4c3069027062135de1948d770bd9442e1a38642a207189c54790d98f2e3b4c736505f8806162a815c4eb1cf53dbe31487971da6453a7a5c0631e9514de29b85a121b2442a777c1d506ed2afe2778abe9db30b2c16e4eb182ae0caa319d1cb0c6537e61a282d122f9342606c81bd1da12c962fb8ef28b17189c3cb8ed30f021dac27690b91db2055c2ec85cf0b163ce41228b2499f3114c90b4ab98c120b4455c46cfa3121b3a5cbc6250c522d6a5aac2d106a60caa585c2d106a60ca2580c20924792b56314922695a71db437e836895730cac194816102c6307c8be4a29a47a2a8a4d1c5f10bee2a923bdc77b133b172c2eb914c8cbb3dac260ce730f0e176c5cb42e18ba2475210dc2e109c213042098399072e)))) (q (q (q (ReplayFast.packedGroup 6 0x1948ee4c69852e3c82631c0631e792fce0cd90789763018c8fa4bab8aaa3d3c06a4b6b87c600fc03b47959d5e0f7475187950026001483a4b5b809a3b9a5a9c6050c7e0aac7f54b4f80b20ec25a0c5b521692cf627e905a96630dcc594c29f220d2c960ec83769647071428e4b1ba1ae0d1413883768583028c16041278bc617940934aad81ee02aa555caab0b422ab258bc6970cc52c56228846695af36fc56b8dda962706bc0c94b0f8b56165a586c62f1b5d118e04a8097065d107e2258463083e17547b04add9c4638d43178e36957f026455f4adb837a0caa132cadb1c1a32341328daa95b72b6c130826719052b6e63982631b412b5e3178dd8959f013404140d1818a03441644ac581ba2b12565c04f01052b1e06c8f24958b03341644ac3805e421a55fc38b00692ae62d286f90ded2a960a3800b0ea92a8e0838146953b0b0c1404a998636479254ac58504912a461cb840c951f0c34832830894fb40f459b84ef16a129de1598a008dc31b8416e4a5f980e385c11f8df294bb0a9c1194a5b8556171252bc485222912e625c8bd294ab183c52185ec94a300ec03b48b191622f648dc8d94948b0c3409085ec94870b4c5214a2b819603342e248b1916228aa521c2d5006929061548232947f01945d547939a6637d470c8c091c561e4c6c448b1848208ec5f348a39162228c2758896927749f449d84f1126128ee7d292589467250c517c4eb127128ae6f091b917e5288e02c813c8f571bac3d5411b8232046c2f64a1d85aa0c2250dc161065924d64918493125d24a649484931269268e4d1892a893f127c4904a17a3da2b9424c8b129347247424889369063138c1d4482f87460b341078b7905b91976107865c8f3b032c064835c8b0f14c42c3473d853a0d722c5c3530dd9150e1a991928a6b13a429540cf82c2033a137d27904dd14ce2fd8efc897f1884696446186aa16dc320441189fa19121d4c4110b160b2c16883a908c22d8c5288a99041e0b7437387911ed111862728533097e0ea42c582d109be11845178a17148a17dc228873c88c3189c230913314f114ce25f85430752162c168862724910ea62728a5b0b160b442a184bf0752127453e8b2d14ae28ca1d4c58b05a212fc52d8543134605bc26f8b97143a292452e8831105e28cc50d845109da23e430c85330a6a1e1c3c2872b0e7e393c45684651f723bd41d4812d0f3928765cb91331e5a2a923cec1a124891dce15f837a8b17162c3b98a1d09ba2d3c8de8b3d18ea409c5b284f10f39288631390d885c30b842a347738ee614c451085f11fce287426e858b15b632ac4f84a218ee6162c2988a21147617d47f389b69443287426e858b1522083c3b985310b16409c8958e728ee7162c2088a1d09ba2d442988627167e114c3b99027249d1e76229879d242a1d141998eb1098528762c58a1d14a2083c25f854314822d92230c627041e1dfc766875b08c128762c58543097e28842988a1c9443189c5918a550efe3b343ad8a22943b17c47f388dc8b1728ac5108a1d092e296c2c584ed147e17c43148a4294b7288482f858a9487083c79c877f0f3a0ccc766874506560b740ab85dd0985162e272858a943b28ac7968a1c94731c9c3594a1d944228ac3148a1d1472290c5aa8157145226cc10690a894873c1c5214a398c523c1c87c8a14946f17d475c815721251e962f887a49427284c2a34a21945628842f88a3909ba296c5248531146d296e1078a21145629062f8865c947328ac51085f10c4a137c84c8497093a2c3251bcfe7136928862c584dd144228ac8138b97241e2ce251ad15b0f0928865158a21146e189451584df146a28b48588a38946f162c5158a2189ba288451a92771de628e251aca1d092e48645418627226528ae27284be9453125c9324a218bea17dc541458b897e150c26f8b97144228dc6318b2c897f104425f8a53041e2d8c9348a28897f10442a1878d09be28ac52f8a5b149614c42c584bf148128ae20885430f1a28a43cb8ed30c561b9c3b687a909be28ac5b58b59247e13b47dc8aa302ae4932515d2711453104451a8c631655288e10791ad247242a2510c49d1e55287610790a894271d745d8496f81ea0a2c78748f98bee481a3b9ca9b144625ba2a1c54308221dcc47c8977143a189c5094a1d94a22cf454c820f0926116a509c77f21623b3451d923f150923e62088b63167e23e454d897796aa059c8b448f9889e14c43138a768ee72c7c5908a2f161e14c410785f51ce5150e4bb8543093a137c854820f24ee43e485891691429150e4bb841111f2471c3bf8ecd0eb6150c2478b471482083c230d0fd08c20b8a2a1c411238e1dfc766916921861dcc56a85310a8628a23b9d1c70efe3b348618451205648f43b9820f148123e64bb841102ce2d5447c8aa314b62d1c166820f091e113c16e86e5074e454247cc41112ee059c5aa86270a621dfc3ad8a13041e290447c8a1c942731a44bbc4111442284c8b489769427059c5aa897792ee083c5198a2b1426189c5924977a152125c589897714e9288658a8a351656189c1078a2116aa431c53f4a2182ae059c8a98b1a928f124c49848eba26e119a301c5b7057e3bbc06f45379f621d5a208c411128e137c2988627082214dc7ba917d0c0623ac6558a3b080648bc2728b0e91d714c43138b31151e) (ReplayFast.packedGroup 6 0x29161cb84d308290c36184830d037229140a74c61868e0dca62fc20f05c1313e8648ef0989b2f841ef8dca9893007c80c4bcb91ba15e44a48bab841a0b825cdc0fd03b92ca62228b28970f111421e907a95b706dc56d41cd8a2e073258bc06101da0a14061465d8be21972587c4db09c605b2556c049155914de2288531074e1514201853690e714e4587486d962e21b44394b238b5641ea58bc17710e528de0bb8171189128d621b8d6e9343038c03c4975a39245824b1c96302ea05c46304963989e05dc6a34885910a30e243dc87b1859229e0108080912f30fc65e81731995223665b8173198922166638173197121ee6598173198121de61b8c2d187210dc0f4837f07ae2eaa439cc5f02e23132436c1751a8921ae2c2886a90d3455c06f4803807a200a431c03d00ed218611b823305f63be2424c039013d21160878146907b046c09b48399d2a420241bc10f02b50bae21e82ea904f10f48ca481b83f63f4a407c4bb02d90e3e1c783b290170a247934803848201d23fdc383085e0f0a3fcc03900ed1fbe04e88f08fd30b7c89786e28fcb00c400e83b28fc3023c0468c4a8fbb023c14282611e211f3607990248f7f25d44b1822313411ede0fd82a104611ed607e81e28f4b10ec1c883d08f1f003c00a8f448ea713bc3a8c909038a230a39bc38b0ec50bc6031806505e11306154823685c313042e682e08983130430b472b81da474403c4685887a103233dd07f0b5e1652338c05b157d196612c824f075118660c2816c8c23018433d45a18ad640422a9c03b021205c4075815b162e01da28ecd1b07a249bc01982fb0469146e21a91a48a2b10a424091a48907025c15080de88eb10bc1c183c088ab04240cb815a867714540ce8e56863304746cb41c780761a120e0c1a7202d044e2d68596814f1f6483b8475014e125c3f540a7814e1fac0f787870dbe48f410687c281af03b403c40d38afe2132053c0a70f721f22053c1c1063219c428e80a70c26034c0368023063e37e418d40a7891a11d40f787851c9e035c069850d08aa1234089847501ae034c286806d0046029c6fc8848814f07bc3c28e4f014e01bc036806b09de18d471f8df5066636fc18388450af620da089c47503de1e142fa80d701a61434037806d00d6017c28d855310d21ed44248833170e1f843d28d331c7e37d40e38297086e0cec2418dbf02263fb22a9c47503de1e1472784558fde01b427784550c69148629c90aa8a3b0c6433888970be2189424690988a3701b403591e686330c6406b80d30a1a11d4037806d00d61fbc31286710be21cac85b87851c9e1f6427786351cc2382469f8caf0a3a0a4c2418dbf020e06940a28113203d0c663f783190fb111566d08df48633115444280d701a6143433885fb08ea125c0368e0900d634fc0378e61090628d45e5851b01d606643ee84970bf61e9414983188a3711d424b85fb0ea11156011801909be04da0e0d077038218443f541c18ce2070423a8e0d08ea137426f87bf0cb21f5218cc6190f1e1d4c3c287350f0e1cfc2298a291cca146c245808d084e3d2a0e3c7910e061e3c3a981c70a4203d41b441c9820e115424541c1839211d40e085ef0f9a18643d2878f06721d4c3e48b230c1e1efc3f287d90b42137c3ee41c98fb207242f78475038218643c787530f9a2c8c26f87be83930704069861301ae141c3f7860b0c1a0c64037806d00d62e1c6998e3f1bea120c3f287c90aa623e20e0c1c10fde1cac0e4887b08ea19c43ec85e50e6e1f722d0c5ef0bc218643f087870b3e168439f87e91cca10042ca47378f4a28a41998eb08e5719c4308ce1f08e9072623a86711c3e072228ec06d00d638241748d3e8967164420741c989ba035c06981c10a1a21ec23a86710fde0724307861300de01b42598e091cc236fc3f241c98c2618440e4857b10c1072630986110392029c2bd88628393184c308854f06be17bc30c844f0f0e1e143c7872b1c9e1cd43a9873721a63b0c77a91ef0912146c28e812f06fe066c21b80f303923cd41e141c18ce21edc0e086370bde182c30686190f0e1d643fc845b213e083c106880a8ff3211484f88271a6a203a3dbc60b08ea125c40d888c838321ec33885ef0bca11d4069802323060d1c32281c102da1edc272887710e628dc43647b7868e127430c878f0ea614740df84478b8e0dda0e0d1830c1a21ec23a86710bde12ec26f84dd09a221dc30c87870f1e1b7c39587531006146c0e087b7107a1eec3fd41c18a3a1fe40e084468f6f00640638f331d86107420b8ca2888f146c28e80f30032031c799806d00d21edc3fc8839228605dc223845b18f631d45cd487b88ea19c470c88a690071834305884509be1374401887b0f7704bc8a147b78f7613743db481b8bde206c1068f649c33386470fc4970fb1386630685ef0c321e1c36f8e191c3e1f248a184dd22f5387e2f280d3004605b475c4e1989be38363ec84eb0fb9229e45384749bb7113c2444dbf8aaa1f8251ac7a505d228d40f74da180d60ba46994d8981d60724451cf5d00ed221623a88a309de13b444248a78fde13bc3ec4869907a13bc424481d80de01b46f684851be911d640e847510d2229c29785f31fcd21a6053857b10d1162612285889a5b42ac12b8ab699f315cc5204cab88523aba646c28b1cc5320e07c8e1e98eb)) (q (ReplayFast.packedGroup 6 0x30ac4488ead1ff5456e7b386f505ca41f28abc19903360c066128301186945461428261056d3e9e61e915301c203fc5c98c3d020230a48a88c2d01963e9c61c915704653e9e0808c2901fe2e4c0cc808f00c230f407080cd01920f743ca848510c63104330866b0cca1d543939117052230d4621863d1f4e14328abc033019a0f428a9c427085230ec3d28c38a2a3023c0cc828d047a208c78191f705ca10ac2168c33186a3104621914f86d6362a123c285048d44fe242907e9d0310ac7404e63837a18f4731850ea26f30cc79b8c2a954b1c8438f868d154943761fa856b21ba0f2a899c01b0132031461d8081187a0fd485b8c38a25f01a407f80dea2570f7461e511d83360a243aa5117811e0a3c3855115884e10b461c8c3b1886158c3d25113847a30cc17c8c2ca1c30e34870480380da200c03a8c2b006e07cc01f8035071a30da881c1a521fb30cc17c8c24a1b304740a750b7a1b242dc61850f98b8e310a86cd06f21f542de85b90cf8332065c864cc252187363c61350b79036019c048842701e61d5438f90b701e63c5c61f50b79e2a43ea40dc283050a0a1c1458c2f185a206c62150b587aa30dc02783d301053d86066843f18763a1487d4cb9a0be019c61880f5048200f403c86611e5e32e4616828703d2401c1138c4305ca111421f8c411876444c792c1a703463d846124cb9a0be30c407a8241007a01e433486db0cc21c1c212898b0a9e42c46218445087e310461d809108ea12146128cb91b1e0c046138c3503423c92858cc31048203d41459125056e0984617509381fa43cc5c9905f048200f4835508786d630ca83fc155184941e62168c429d1b01f406683f500660f225dbc3c9019a02022b0d05d185a0a1c07e806718363a1461f8c3706fe3f747468c2b006e07a411d8c3d085203d428a8bb70e121c3c61386c71e32089c1748c350ac241de1928c2ea0bb3d2c62182a90aca08cc00f8e8c9e97167c82e8c2520ee3d2c6185077a0de30dc21b8ff9183630fc8d2870f1e3203f47ed80851d1630ac00f9077053615ec1195077985a0a542aa81e9045a30cc1748371186a06bc6054f4b81fa3a2c07e8e85186e3fe421b8069004201346158f4b185a306c0428c3f07a6469461e87091ea203d43638721089a34442898c41036210f43b184830b06437c6174f4b84763d2c2aa870f1e32468a82ecc3d035a41746188c0b20eb0dc4619505d988610dc7fc80fd1d0a30dc1bf905f07823d4439081ad183603d461f8efb089a3444288851303c6310469b921e9ff33fe482e8c249ff303f42408485187e31041fe85271ff21394258506b81de01e2832c0f50899417e1ee83db07aa2e4c61f81e5186d3fee1308ffa8edf3d9461681f301ea1dbc7a8874b086e019c4c5854f224a446c61782a7223a30d40d28c25046a413617c8c329317262c3c546cd85221b3281ec2990592095c10d902b887a2912813c7b7204b0bd4619501f87de021a5cec08f173940666179017864a309a807c23b201330ac61e8f65852a155421b80f5200e2e4c7b18fdd187e30a478b83db0e421c947a8874b07860f142d1837d070611f47b2500781ea0a5411f8fed87ba28d27f3c42918793f3e2c185a29f7f0a1c0328f451ece3c3c0f381ed0e96097c61785a3064a160c1908e7c9f73168c2c1840e9f6730a4081819b1a1e30d278ec003001a3c727d8ce9318753e867df8c249eeb10a47d0876f1ea20f0c1be801506fe3dd461b4fa1832a0a2c07a84290b46169c2c1862d1f420f0c7a88721089a14443b18c0d0062309c0d0819f186a309418081549f430df43b14f75851610a4413876309ae160c6138ee50342067c6158c35184a3dd46168555047646127bac3011e9d2dc68928c2e93170e0c1bf8b7113153dbe1b08c349ecb160c61d876318813d8686d8c269e9f06540a94f4b8aaa0dfc21b83c68ac307ac123c261048d156e2b0855a9e7b0fb46114e599682172265accb518260f7472c4cb587aa0f6460e486d90da32d279cd117125922e6473812f11713cd687d8d029a233cb4688841b18793cb620e8f27882e30ea792c2890c2133e62218cf90ae600cc1e84f21833212040a44f17885214641ed844c9e2310b477a4f0780a204fa77ec05b076d1e9e17287a6916f235c09788b69deb03bc8264ef388860f42776d125224209fa76ccf4117623b4600983c09d870cbc0da83289d6317a42c7832e91a7237446981c5116d3abe07f80869ceb03fc0424e6f8996209a6a0c0591117045409e4879825e403c76e43bd825e0ef2438c87109261274445487190e2125c43c4897825e3b7233ac675112d32fe049809704fd25d64ba8d8c9963081413d4c5ba27e32c262ccc591a8205d465f44c388a6130a569c1c515a531460ba8c5a910b31444424e6389b61432730c097012a0d4c76a4e578132025c2cd4e3782e6072a016c02d00360eca715cf510785387e30590ce9c33095c5ea827f1c1b03ec79942cf859e04ac16f4df981fa19f26dfc8f5025e22ea6d0c4d71d2135be7d082ba9a8f176c16e416782ce41c26a2d09f075134fe7e784749997095c86b4cc795c604bc4c04cc58a5e44c2660c0ef16d532e60aa802f047128ce461812f124124ee49d8a33129532de0d881ab23052cc61a3923b1fd62cc476b4cb3864e35ec6bb4b3196624752657c0a30501) (ReplayFast.packedGroup 6 0xe440d981b5036e309461a8c4122c211fc1e483f3187d306e61e822500e630b460d808d0006002c61381b3036a309461a8d0d20d93c7e3938e0e983701cc6168f1f1886306c78f8c43187a089403e8073185a065433b823f22f93c7e61e8225031a30e40398c2d00ca065406d82950e1619945b58c371d4b0e248114e6b987a08940398c2d032a06b40d581af1e42309215ad0f91861089607780f3056901f62a7818d187201f45c983f5031a30e406d83ce80fb01f47354221a1f630ea03ec073185a0a4c1128221186a3c7c03e4e6b8a9e063461c80db1cd6404461b4e6b987a01cc6168065032a00fc5b58ea50cc2088c3448755011a002c6138145036630920c6cc3d00e630b40328195031a30940dc81b3037606b461a8c27188230a4149808d01e639ac5c983dd1d0139ae7358f429fc70f5481c4e6b987a063461281b3184e02340ca8073185a01940d68c2901e606e461a8293037631041e98e80831b30f42148073185a06547358c2901e606342428c41037a06dc790cc35184e43ac14982e923a93a367468b92831b30f47358c29085203cc3ca8b93031a30fc746c0c9236139ae61e842900e630b42b081ab036206bc5c98c27188230d407784851cd5063661e842900e630b4240818d185215840d581af1726309c61a80ef1cd5063661e80f31ff201cc6168f21031a3a32798c4351e6230e27a1c0c901093cc621c8431188630ec1c88c229e3f3c7c03d4f03a10a30da752c073185a01940ca8f0d011a309c0d981b51f4230d2746c2e91869147607880ed056b30a42b08b92831b06540dc81b5037a3094875818d188101f60dc81b5234a3092039c07301b23f8c619407380fa01ca0a4d025186901f603e82e5056a310c61280c901b23a3461c851d0a9e08cc00f803302920202746c0d91d1a31a62b5823280e730940398c68856b4774064801f1d160ad40398c2498d330a40d78c35036231040d58c2701b20ad4119823123ba153c1728c431e621a443a58c68856b30a40d781ab03fa07ec1984073972601cc0758ea5188647740f981fb185630bc01e80750cc219a434486db1e060ad461a4f03832a06d48d690eb028d3a965c9912b1d4a00f48e48c2a9d4b01cc78180eb032a3a9403a800b22453a960308073032a03ac7818f9d1e1a309c14b81b51869221e443808080fb032406c91ae80e7032406c8073235e43f4752807d00e53a9606c8231003e0324745807280fb01f42a785650ad6310c61c851d81923a1461b82e50ac230a461e843706fe03cc1ea8f43078630d438681b5037a3a8c87581c1188101f606480d900fa08ca0a4c56118520ff474290dd187e30dc61c8c3d1e423a9428a4073832a03645c980732236449411b8c2b23b230bc17291131886023c1488c2518660bd428e8c3d1852454c07781ab21d6318a039cb9300c206542a785650ad6310c61c843700e630940dc81b3037606b461a8c27188230a414b862f011a03ac33f40738aca310c2b58c39086e2e4c8138073188206f40d88148a04f036411881f3185630cc8138579062d409e5c98c33048230c41b8836b02931474614407398721214621854f032a0b940a486930e220f141e38073001e004c63182970522409c61a51dd81b23f4a15ac2b522f94766615824122f93f8e17c8fe2a25710b461e43c5890a0f12781c2e50f6e30bc148808f01b208c40f98c2b003e08dc0648e8b17263c0c21b856b187114765c980eb186a065406c80610a3a0b9469e87b7046e30ac617856b0aca30e46218437222e199489588628a3b2e4c0758c3501b647246158241186230cc2e38c431e8630e42b5851c9e87065414b84371e86121462081b7184e43ac8eac08d18c53d0e5d88f43011e47460078c2f078e153c89251c9972603ac06c81f32336446c61c854f0aca310c21b8de321c630da8d2cf31184d387e3db808f185d14ee1728230828703bc308402b83f630bc04781f3185630948d282a7090a31040de81e70a9e01c48d6802b0a7630ec0a18c3c8a7703340fd81fd0a7600cc8dc8e1f1fc2135c19751b989a643dc522402b985630942428c4103ce00ac012801f01be10f461e8c3b0286192e7458b9282870e0c033803d1f6a195438481430c9546b62b281fb185e07cc6158033005600947798c39090a12046208c3f088a343c31e8fa71fe2040a8d2c1fb185e07cc6158033005600941488c43230a343c6208485187215cc77951858522310c1428c310aca3e9a813d027185d460e3db8c2ea0bb3c5c6144ff99e2e1c9c3494fe3846200bc0a84fdd8536448411b911318553d2e0808fe290ef158461480f307760f4c1fe83fb187e30dc43b8f17008f011c1bf80f30852019c39087271ea214548d283c3184a11f42a78c41224a06ec617808f03d60a443268681020a455c0aa4efb803e08ca60dc28722f915868c18c391e96310c8be8c1b187e3f9c07e8e85186e41746168f4b1886206c7fc91a50ac21c3c6128f191df60b947ee518387ea3a727eecfdd03d2089c11d917d8b8e30c27eecfdd185545a62a78c3d054230bc047829b18620aa462180630506037406c80f5085a1a0433c86f90d2e168c2d385850c5a18bc61d8c410a1e12ec26b8c2721d6057a8b0c1a500c60ba40a5870b1eb61ae4008822c8297002c006814a9d5b03d414182a7054630b46178f65201e))) (q (q (ReplayFast.packedGroup 6 0x2ec082830306ba0d7c15f8c3105761b5c34b8e4b193919262c8832e8b1f10c47e78575186a048408f803114b6153c2b68c390b1e103c61d458f85ee00a401180731f9e037c0708575186a0524616811d184e02ec217858d032e30a42b090f320be19245c9458d811a3cfc1728fae886300a401180731f9e037c0708575186a05246168065023a309c0468121023e02ec08280310c7218f42f68c410346163461d84311ff10bde014802300e63f3c06f80e10aea30d40a48c2d00ca0474613808d0242047c05d80310b1e30e475083d307da0fd461b8c3d172600fc11f8c3318620bdc1b58e1d0f3a30a40cb864f1df6198462087550c7a41e22c7c029004601cc7e780df01c215d461a8149185a019408e8c27011a02ec08280310b1e310c2aa900f086e30c48978e1d172630a461e81971866030c7b3865505ee0dac34d874b18761e740af862d097616a42c184148b1f05246168fcf0aea30d4090811f0ab6408c617858f0b8a171c2c88c31187a30ec11f8b930ac242dc614458f823e04842ad8031005e18e42c79060a047047408f92408b1b16342074ff981861a6c7254fdd887a30ea7e7cf6f0aea30d47e78c3305ee3d3a7e7c425029230b4032811d184e023405d80c31ece1a6c3a58fdd18863fe421d843d187215547e7821a9ff30474613808d017610940a48c2d00ca030c34d8fdd18861c2c7a880cd020a007461d8e4b1882110461c8c3d0aaa0e0c7da83c317260f4c0404fdd820a111421f864d18813f4e7798c389f673f9c61c4fa7885630f27b7c225187915d608e8333023e0caa0a4d04d029115be2b785750bd93d4e03981529e8700bc1194149805e08c205dc0bb050600bc0a482308c9b392c61d414981761934621829702913c861ee90b51725193605d8283005e3f4a05dc283004600a40178073185a0a1c1468c31185e02ec3268fc704b919366168293186a02ec14a8c430c9a32767318c408c9b30b41468c2f052a310c2c88c3b0b060a4c61a8325184e0a1c618807300520a0c05d912f1726008c70e8c290182041401884bd1c961a6434f86650e2e101400483831872308c1e9864e817730b414a8c43087e30ec2218c39070611146208023187a0a34617828718620a4c61a80c1017602e40828031003a00a416b8325184e12f472586990d3e1c5c20284170b0630dc64e8c2b03d2193401e906f1725163e31c858f0bd93c7e31f85e10b293c460d48f4f05ee30d2781c1a70346432277dc06108560894385866516d53a360a78c249c5700cc3d283cd1c5630ea735c19d1d0138ae1f690fa9aff16146174d0d86ba18b42d34cf9834a19940318225222e30bc330800b0eaa0a4c60dcc2d0aca44925b8c1a500c608945d88c0b0cc219943838689028a002c0098a95188633e461c84290f16445c2a78b70981708945b58c37071a01dc1e983dd187215ac1e64bb1834a018c11280030012001401e814518561a4c34691210e22153c3c58c390ae6310c54ac42d052e1c2a522cc3512df069461281a12185221e039814e85ff15541e140d7847e035a023cc3907a60bfc2a78555185a0ff48908c3f1856011c70742ff98720dfc21483d307863d443908e0e80bb30dc61c837f0852019c04c83d3044a01cc21e85c71886221c614805d00d203fc8978fc31f920a746168c2f186a15540cd8e2b222d017604c843d0b8e310c61c8c3700e62e4c4b7854f0aaa30b4890829b1f862f24615805d224a34ac1198c2f005e00cc7d391b905fe30924b7c429044a378a443c0730ac204041ff852720ea078a3eec2250fba3c5c61c47dd87a61f747078c408fbb30dc28c83f50fba2e4c621803f1e211f7628c81bf044a110c03782ad07ea158c8088b93020630dc5b586670d623cb404c8fb31a1e3dbc0e747a7888601cc14f912f003635fa0dcc22500ca158461483fd1e2a30dc0dc83d51882205c740464f81d601da241c4830352067461a8c29210e01cc605448387ba089421b80670522023c06187550d023a8c33087110906193c2aa8c2d224234ac61582e5007a01e47ee8c25090a3b440e0464f811e0a4421b848300ce08947b38f190d021c441ee80730c9e0f146128fdd185a1e9c0a9448380ce0894340871107ba01cc2a7864f078a30940a78153222634a4615426187aa3d4a101c291152906e62b08c29216e30ec21e809900e606e461880ff1f86171c6168555188506e62a7818d1ec630ac11d8c2d010a020c0658efa831b158461490cf031a206c156854f0ac230a485b8c3b085208940338069040a06e40d98c2f0406310c2aa91251859080e065843d0b2228ac522863704060a0412e41b9887a0264214822500ce01cc06f81b9185a15546218d0f054a30d461783610fb906e60398483055230bc621808f04c225ba0d9c08f04c23c3a0cacbb1078106367b18c2a80e706545c9807307a6063461c80db0192221a0cac073187a063461c80db07ce0f8c7818c3e80fb2dac61b4073987a01cc0c6911480e730f40ca8e6b185201cc61a81b9036a06f461290eb188201f461f847f028e3c7c349407d98363a32039cc3d044a01f460d8b93036639ac6148073185a01940ca82931a1a30940dd8e81188134360398c2d00ca30f411281b3032a0a4c38586b905d208b40088c62836730f4112818d187201cc61680db0122023405c8c3b184e) (ReplayFast.packedGroup 6 0x1644326457381aa309405a8c2d03ae0ba461a8c3102920934621815700fa30e4018801d004600a40398425086a10bc06f8c411876465c2c8855785ae0cba0ebc07d18723f9c6188159186a14741268c4301aa30940cf808d00fa30e405d81051eb6121462084451cc5056628e857302b1052628e824d188602d461680d5184a067c03e8c3901760414018807301ba0aac1528c35185e0ba40a481d702be10d421784bb188230ec20a85c10a1d093605a8c2d01aa30940cf808d00fa30e421b8557049a02d461680d5184a0a7461a82e91ede1632126cf6f00fa30e421b80b5185a0354612819f011a09342abc6491861093606a8c25016a30b42c68c3305d230d403e8c39086e067c05d808d00c63d9c3a5824d0aaa01cc2ab458d80fa30e421b80d5184a067c05d808d020a318a126c07d187210dc06a8c25033e023405d810505ca3dbc63140b5805e02d4126851d178630c2126c0b50ae600bc2c682a1054e0a6c6178c35186209340eb458d816a3d0a2b9c07d1f6502d601780b5054e12d68128230824f18f47f040b59ede153c2af8565016a01f461c8c43086e03540ab8127184a067c046806301760414018801d004600a401786811eb61c442428481188230fc2b98c311ee62ed461e82d514aa0c2c5c984590c423ed425a8c3b07ee01722b9c54f186a1594621855f016a01f461c843702b301f461c80d5184a02340cf810501763d6c2408c3f090a31040318f670dea19e434b8bf3067a0564614835f02de3fda0ebc07d18720354612808d033e041405d8f5b090230fc2428c4100c63d9c37a86790d2e40fc801816f17e60d7c7fb8c28816b01f461c8c43086e0354612819f011a018c05d8105006200bc03982e50d3a30c428e82310f6e19e47b380dd185e1a5c3a5815f097643dc20a8c3b0b0a392c2d49063188101f62b98b93016a153c03e80d5184a02ec01880230052192c61682e9186a075c05981a70332067c6208c29184e11041928e1d185e30c40f6823f04523cbc330858c83af0354612807d0c9630b461982e9186a15cc5c981d7016a153c1728063017600c400e8023005201cc348867718620dac61e835d044a18b430582d70aba158c2f68c43024a309c046867e8cef15cc5c981d7016a153c05d80310a3a08fc35b844307920f4c78e86768d6f02ec28e81d7016a153c2b98b93047e2e7461780d5184a01f41748c3518863efc04690168d230a741518c31185e147411f8b9c8c9715ac05a457387ea00c400e8bb68adf03341e441d7816a30f42168563188502d601880b507a1035e20b918b187502d606a8c250176041421284410876310461d8c3d034e02441128f41187a089406a8c2500c610942208c41034e02ec21d8c3b01221d54330803108fe0f3461f83eb07e630dc5b58b9280fb01f42208c4101aa309421281a7187a089408280bb087630ec0488c6280fb00c41e481d71d46199c3258b9300fa30b405a8c31187a14745b585a1186d02d6017856f053615ca03ec64b1726075c75186670d223c641e980bb01ae01f461880b50add192e0eb86930e4e15841f783f3185230f461f87dd186215bc3d3907880fb0fb403e8c3c8adb15b403c40d7847e035c2b6c007044d075e1e980d5184a192c61a86b7016602fc0d38199033e15bc6208c29184e30c42b08123024a2e4c0eb8c2d047e30f405d803100e60f442a7856d0456310c35f87270df211342d3851123d5075e15381d68d6f035461281050289192e06a8c25020a06940a2456f81aa309403180bb006215bc14d829d053230b461a8c2f034a023c3258f6f0e151a3e3478d0a8adf035461280bb020a00c4011802900e6037c89780e102022e4c6148199028a318c751808d0006199c6138077024604941e98ea083af00a4011807301be0354612802f034e06640cf8c411852309c0eb81230ade08ca2b9d12b188615cc119469d853600bc29d464b8d72403468543319eb60936172823482931a7437a86cb0d321ae40f682e91c36089c159900281ab00c406a8c4306623f4c0a480d518860aa4616824d054a30bc00e80cb053e30c42ba8f1305ca3d4a2bac23f0c9509360a480d518860aa46168065023a309c1528c2f03da0a7c618851d0aea037404680bb020a00c435b86b90d8e1a5c385824d02be10bc2c186d6866303546218121023e156a06ac14901aa30c408e829d0532047c19846d78976105461d40d581aa30b461982f91ea503560a480cb003a035411f900f17261e6461c46498a3a15541c290088b1b01ec1e983c881ab44ac032851d0aea052408e8c27011a048408f80bb00623d9c36d8f1901aa30d42c68b930ac2382c614458d8aea0474613808d0176052406e803100e6163461c8555209e3cfa2c6c3d10792153c1e9867681ab03741518c2f03da03542c6457582920374065811d184e048408f8031004600a40d18197034231046148c351a1e158470e82a718862e4c6188c2d0aea30e42c7d00718790526090811f00623f3c0a4858d987215d674f83d085ef30ec15dc54f0f49052615d8c4305ee00a401180731f9e037c0708575186a0524616811d184e02ec2aa84370b1e30a40cb858c8b1f03842b090f30863417c51a8b9285770474090811f0b1e0aec75885ec857710c47e78073023a047c2ba8c350b1e192461d82f70052008c06f80e1184e)) (q (ReplayFast.packedGroup 6 0xc14612418d9a5630f40b5cc3302cb0b9417c82f505f60bcc6128b711869056611f851d0cca01ea0a5cc25034a3e820a4cc3f07be3cdc68a8c3505f2309424081a51db10496154856522f103561c48f3c8177005444340b5853612d203ec2f318650056018807d187202d46138015084a10d421781251881005661e8015017630a200ac0d51ede01f461c856120be2e4c00a87110cd601ea00ac07d1872417c0a48c430296310400a8445016a309c0188475024b056461d40d58292310c0928c2d029631040118029017630a42b08b29172608fc61840bb8292310c0b58f6f002a035461280bb020a06647a041499ede005403e8c3901aa309400e818d186230f40a48c290f2a3adc5c94149829205940a58c41004606346188c3d002a03546128125185a3dbc05d807d187215548b08c3500521584883836f20be2e4c21e8ac51c9208f461d870f18561d2c1388d7f0b45052661e807d1872049461685551ede005406a8c25017605240cc8c290ac210c20c6c07d1872049461685551ede005406a8c250176403c0a48199185215842c78b9282cb00540928c2d00fa30e406a8c2501763dbc0b28c430aaa458461a829d18623ab461e4165802a049461680d5184a02ec08282ab054a30d461781a505d23f4200acf6f00fa30e406a8c25090230fc0928c2d0296310405a8c27004600a400a8199034a30a461a85610a4e09345c98c4302ca30f48038c31220e0dbc8cc41658a4e032c06e8ff11d220d2c0b28f56802b0494616807d18720c7461a8015053a0a8c1558c31185e310c04781ed0aaa403c8d54015802a05ac1158c42802b03546128125185a005461982e5063a30d403e8c39090230fc0a58c4100c602ec039870b0d02199437c818d06620874618914f06d63434621421d870a08fc10e4331824a30b405a8c2701762e7483b418d85ca155411183bf188601ec8a78b93187a0634618401581aa309405d810500290c7606a8c25024a30b405d810505d2005600a8c4302d6318a10ec5731855005610e8125185a01f461c80d5184a018c05d855504561c2c79f8f510d72403c1168c31002a07a41e18c2b187a0f747ed8b92845701f461c8125185a15542cf814b188202d46138031004600a4039808f01221f9c6178c3b087a135c20a80df1fc2164c8f8421d824a30b40a58c41016a309c03e8c39006201cc06e821d011e02446178c3b054a135c20a8c430a1e164c2aa91f10fcd087610e8c310196049461680d5184a018c05d801d0e161ae41158c43054a30bc2ba8f12845701f461c80bb0aaa403c115421d824a30b403e8c3901aa309403180bb053e0a646218c2f0aaa023c10e8d0a824b049418e80d5184a0a9c61a81a522d10c760a58c41024a0a8461782a91886023c05d829b1862147406a8c2500c60a9c61a81a50d021c5c19887550d560374039831d18520d840d285070a22073a198c0b5184e01f461c84bb09ae369c61d431d824a0a84617808f01760a6c618851d01aa309403182a7186a069434087170552310c06e814b188202d4613807d18720c742408c3f0a4e075c7488c3b0976369a18ec125053630c428e80d5184a0a9c61a81a5054230bc04780bb020a00bc1984125816a309c0928031003a008c014802f046208cc2af8a54849b111431e8ff083af10f46d041c1887a056626b840c829700bc0a58c2d02b20a9c29d815901aa30940d3807d1872121405a8c27017604147b78f5b011e41da0accc3500fa30e408280d5184a05640e086930e221a340a58c2d034e121403180bb1ede3d6c88b91d082b3052c61682e501aa30940d3802f046a45a4118414b81aa30940a582e903ae30d20a5c07d18720564621855501aa30940d38485017604147b7814b1eb5075e0eb8c3100fa30e40ac8c430aaa0934274807305ca30cc1b5835d076a0c72126c07d18720354612810505320a746178c3505d21a3c0e0415982b205ae05a8c27006205aa0accf6f02b1075e06a8c25034e01f461c84850176041428e81d7172615846148f41011e30bc05a8c2700fa30e406a8c25020a0c9461a82e903823fd483e41d78a3a035461281a700fa30e424280b5184e02ec018823f02921554621815902d7023c0488c2f187610fc2c8816b0829056606a8c250176069c03e8c39090a04147a04149a11a1e3c1e340b580fa30e406a8c2500c602ec046819f016a30b42ab8c3103ae14742a781491882121421a86810e220f141e383d3002a0dfc7a28c37047e2b2c5c9414980fa30e47f3824d1886056461a863d0052155c6188149004601cc28e84f701be0354612819f011a018c05d81050cf21a5c0af84bb1fc115ce7b18b9282b3155c61880b5185a035461282e902b1155e1268c43016a30b406a8c25033e023403e8c39017604147b78c3d085230cc52b8c6318820b94174914f186913de1268c4301aa30940cf808d00fa30e403180bb084a10fc22286811876310461e871109ed075e1268c4301aa30940cf808d00fa30e403180bb186214742b986810e22075c21f84451876310461e84f78706121479083c083af055c018801d004600a42ab807d187203546128073049a310c618814903ae02d461682e9186a398c62084850052008c06f851d033e02ec04680630ae61a043a686790d2e0414018858d0c5a13dc25d84bd1876164420a458d9456) (q (ReplayFast.packedGroup 6 0x153c2b285690abe310c14581b3037209046158c330ede3cdc69e82f90b4e168c61a82f3184a160c31785ed034a310432a8c3b087a134c38e41b98a3a011c5c9834b006e002401e878b18561c3c0f986db1faa085a0d9c04717261984383898a824b059461c807d055a011c5c98073223630ac01e8241069619a436d90b1046606cc8bc407d986201f461e8125185a0a6c0b2c56b0609049661e8c3100fa01bc03981e1024a10b42138c4318760a7c04c80de824b30c487c8c3103720494617828d187a08940238b9300c2080c047870b0d72342c17281e100fa01bc00a807302ca30ec04c80df053a0f1c61a4165986206e40928c2f051a30f41128047172601840b2820383c2049461781ed186630c403e806f037201cc05f8a45053a0dac06f85c705920264621825f1876161436641e1824a30bc1468047172630cc61e8225186201f40dc8061084a110421d8443188230ec62181651e22069c61241658b0a023c8a04125808e2e4c0928c33047a30ac61e8225186201f4037806100e63f240b28c57088210ec221837106d630dc6208c3b188630a461a83e301220a540cd8e80824b30f41128c3100fa01bc0dc8073186607847e48125084a110421d84431856310461d8c4303d202448d182951e3208847a241e1986630f41128c3100fa01bc0dc8047172601840398c2f011e0a3444886b91e32080c0f080df084a11047b38c4104433c448c78c2483c330bc04c881f03c230ea101cc2f011e08940238b9300c20a7c14e8c43186a291454a41e18aba158c2ce8c430b0a2082092cc3d186201f403780731f92315c21d822080fb01f461c8047172601cc61e81e11876049461780971f8630b42e38c4321f60a542188c57047a30aa092cc390372011c5c98c3d03c230ec7da870f1e3204941018c2d051a342c14c865505ca3d3c6124203824a091403e807300da0a6c86b8868824b09140f08c3b1872011c5c98c3d07ba01f40398203185a2f2414d9179024a3f0c2ce857b10d6310a101c1b9008e2e4c7da87090d8e07b414686550b8e310c5228203053a3e621e3c2e920fd0a662148047172608940308c3306d630d452282e9222e1ae468541e180fa01cc04c8fc3185a30f461c80471726171c6218295086208f461581e105862f1415f41e18b8e310c61e804717260a54218823d185605946178483188210a411281b91cde378c61b41658532471203ecc390372011c5c9842502ca10542e38c43187a0f1c6168bc91dda0ff42b4857b03c230ec21e8c41090630bc81e807d0bd907860238b9307ba08940398fb51ea21c8422684170a2230dc1d7847309ca30fc0f0905c878f097c212804717260a54218823d185609c4617848303da0f1a218c047172608947f64415858605921fec7b71e1209fa0b2c1b90b8e310c0238b93187a0f741128ac5084a01841fe8c2d042a30ac619837106d630a461a816503361edc61788630cca445a1fec04717260f74212829518660dc41b58c29186a066c32a8c3b087a3104707862f1f761c921e3c6cd188216147ee434b87ba41aa0dcc1b918790cc61f38513209641aa0dcc5c7188606e461685551872153c19890d11876105c7808c3686630fb461b854f0f4a3cb461e431d87da30dc0238b931e063bea0dcc54f00e60a6c8bc81b91dda2b120dccd2b224a435a0cacef904650176145870a808f0174621804718720fd461180210105011e02e8c43008e30c440d8c3d044a158461480bb184a06640318429001e30fc1fe8acb1ec630dc61583d5032a1c2c7a88331070a30b411d81b8832b023c40b8c2f0476306a007c42903320f6c2408195001e3b6202ec0471862206c61e82250ac230a405d8c250332018c216805d18720c7461f8f1709022a9218ecc39187a0d2c616900f063906561ed819480bb0fd47d88c3d159643ea023c561185244cc02e80471885017661e8561185201cc3d383c7187242dc61d40479cea41bc61b8c3d0ac230a41fa8c39008e42dc620805d18750f1e21f829f225d0f167ca8c40832b06642408194870b10a41ea900486970ff42b08c29216e30ec2148bb5010a020c1988c310196033400f80210e1e0a2c119874b0a9e3ee218ecc39063a30b47b285551856468c35c86d9191a0d7c7bc8c32863b0ff418e86d91ea20cc621480851e2a020c0658c37003e0f541bf82330a9e0f0a18ec56118523234705835f186a30cc17a8fa8860330e40668c2d063a30ac1808c43200e2e4c43b8084863b0a1c0338225084a033400a80731eca310c21f84451876310404883831e423c0c7b387550e163c643308f51078244fc23e82e5187e15b48348b9286030a1c156843f187611146208f210122089421280dd00e63d845c9803d197218440ce8c288367310c2228c4100ce089421281f303f630ac617828503663c940d381a906010c167158c688457110411583d0849b089415382a1055230d46178c43034a023c54a422b87120e44110421d986608746188165187908761478245011e455c07582e500da018400a82ad043a0904615915b03e61094126831d00ee08ac61b805b06090c76212806d002a00dc01f8c37060b2afc2d08c3b085e30e2126c6610dde41f2115c3d307b23cc461c8c410ad640c210ecc31204a30d410e80951da908768ab82e50a3a0054168907d0de21bd43328f491006) (ReplayFast.packedGroup 6 0x2c0038c2d029602ec612807301c2011c5c980611e1a001401e8c6318560b940924007808e2e4c00a8c2b03d201cc070800b0012001c3308f2f044e1b140088c31048e30bc11480bb184a052c1928c75033e309a00ac00900e603840088c31002a0d7c6b78007801201cc0708047172601d403e8003000d00560088c310012002c05d8c2500e6011c5c9814b000e067c0d38199184e310461490f300fa198479780151872401c6218d8b05ca3c4c83b401580e602ec6128199185243cc0d38c41033e309c00480cd018e031400a815901ae30da0acc05b071200d40f382290a9e404203ec073017630940cc8c2921e6069c62080e1008e2e4c5b5807b186e417c1f38c391a9e30fa003c0111862002405d8c2500e603840668047172601843aa870b1e1a28fc33086b9000e01ec11483d3077e153c1e78c3880230024005814b001b02ec6128073020230a40cc8c3d01c203340238b9300c21d547868661007e01ec03e800d186d002600580bb184a01cc07080cd008e2e4c030823f1862040461e8c290332052c3aa870b0cc23d445b58011186e00240028c6304461e2c7528c388297023c0469018802301cc07080cd008e2e4c5b58077186e0f9c006c3dd187e421461c400b8176309403980e1019a011c5c98061186a06940068c31187a004461682e91046002c6154011801a30c40088c350293011c5c98f09185600f4039818d0176309461e81a501c201847b987b703fa30bc2b491170cca302a006c011008e2e4c0068241047e052c61581f31859003603980e1008e2e4c05d8c25186a069400691f71859003600880471726003401e8c2b024b07cc03980cb0461003605d8c25186a06940238b9300c201cc0708f0d002230d405d8c2500e6032c0478003001a30bc0928c2b03ea052c0a486611e5e056469e8c2c82b30ba4113414b80e6032c0238b93047e08c4616414980e6038402380751725049600880bb184a30d40238b930482049461682e91021049670f8011986a00440928c2c828b149c0eb4125824a023461380911876023c6178073019a4494619855f0c1e0bcc2f684d91521049605d8c25034a01cc07080cb008e2e4c03087550e1619847a88c3d024a05146188c3703660904615919b223630e42a78384828b02ec61281a5008e2e4c030807301c21d5433080cd018e031400a81251862040c61982f305f6051461590930b4230e20a2c1f321c10496023816b1725004617280bb184a30d40d2807301c203340238b9300c247dc411823f185630c461e800b80161d543858c630cc21ae4002801116d601dc1168c3707ba153c8088c38801701cc61e80bb184a03840238b93011e002c617814518ae3a8c61b866716d501f61f3807a80f3125c24e8ab080e7052461c812500e611047818c4080e7052461c8047172601f403c8c2d047e049405d8c25034a30d4039806f21da30bc143851d029619843348f2f0db6224415b8ffb0a9e097c6158eff07a1052e61e81491872011c5c9807d00f230b411f851d036601ec61b83d32035049661e814b029230e403e8079185a0a1c0238b93047e14740928c37007e0f8c3088f1d01220bda092c14b029230e403e8079185a0a1c0238b93047e14740308389024a1c2c0488c3b02b2153c78e81b987a63a4a0acc1491872024461d843b202104960a48c3902b20f240ac814b029230e40238b9300fa01e4616823f0a3a110c21d8c43187602441e6854f024a3efc61a4159808e2e4c03e8079185a0f4c0ac41b3807e0f8c8354125829601f403c8c2d050e011c5c9823f0a3a005403981251e7d052e61e8fa7188201f403c8c2d050e14740238b93047e02ec0a58c35029230e4037842d084e310c61d80991a1d05962b19100829330f41dd807d00f230b41438047172608fc28e8073200e0c041ee8429188605246178097054a037c0358c2503721ecc0b2414980f230b40238b9300fa08fc8038c4307760c0400a8149186a0aac0d981b9184a414c04a8c2703460f120dcc01500e6067c0d38199184e31046148183099a05b20d9c079185a023c214804717260f7403e8287047e14740b2c0610eaa080a0a4c079185a07b40478429008e2e4c03e8287047e1474030801500e625bc38586b9044e04961748e8c80f301f428e804717260184092828305520a841538c43185e30d40478c3d085a06cc61c83dd00f230ac0f9876f0292153c2d385a30c5e16146208c3b21c63dd41308c368293011c5c9807d0a3a049414182a918860a846178c3d036630e41ee807918560594216808f1866052431085808367059461e812501ba16842b58c3721a23c9a0b2c1250552310c03e8c3d054230bc04782a7186a0a0c28e804717260f4c03c8c2b03c205941108c3882cb0f4c216851d008e2e4c0d9854f1a2a05940f98037043106ce0d981b883c301f40928283054230bc61e808f044230e40f0821c844315ac18e822b1881087661b8047172601f4619851d024a0aa462182a1185e0a9c61a83d300f230ac61e842d01ba01841dd837f07fe088468a821d05f20bec6148c25049a3d441e08485188219047f84221808e2e4c030801500e6153c3c5814f1ea2093461242038cc201ea03cc03d048201e433486db22a107860238b93048230ac0f990e282cb440c3084125987a01f40238b9300e6059461c8429024a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13a4034848900de2074693406f80ee199c35887b100de01ac22d80bf086a072c697880306c9122607580ed1f0d116e03b86670cca1ac472f8365070f06740e5406980de01ac0348bc1090a300202fc48d03de1e4438187850e6a17d43d8851100da01a4244848b00be0d941b1819901e2072c35786ab0cca1a3403b879b16de2f9c22d88f9070e446202fc7b10a2201b4035806900be0ccc0d28803060e2f9c40e87c90a4e0cd46ba8df101d610a4794458d8a220f4c3f5858d0fb1200e036806b06660ba418387c88b1b01ac03485f5092607bc6988c070f221c0c2c681990fc303ac45181ca8b1b01b403580691f0e0d9415683330b1904f622f8559004600643f088030fb204f42498cf6900715643f547e1891a473c3f547b98c0e188a2acc57f0fa1034e42680d30af6215a069c0d300de01b42ac91b50f7236cc6ca85551b751ee610688128ab31f8403580d300da1ee419983071066167c2f988130446444429785588f73167c40188330f721f843d0885c9007034c40982230b8e46d48dd47e1909a15fc42d47dd9b5a2f9411f8d9c8f6709045f840d381a60c7a3d3c4571c991e6619385ec86770d1c908833a8f2b449469d45dd9b4618846d542dfa1ce0b7c2eb85dd23411e3e1a9909c8edf45bc1dc85868e4b1c9462d474b8e9605d40b98cc88e97001c0b88c66812b025481a472598b205dc0b88c4681cf039c64980f51911039e07380e91c291c7604e80068adf0e241f7856e8e2f022c0488c5285730d8415c4713892612744f8470f885a1132384c047087e42aa37ac05304311bc612b827c896710fc25946ef812e2fda36cc08d1f3d1526297820d0a911b5e27684eb15e51b461a383288d9b3e5418846bf8c822ca432146bd811e0a1438546b9a1ce0b7a35bc3a7221246fa34ecb870a0d1a4606680db03b51a3e297916a8cff0a642bb454b841a152a33bc09b196119a66db8e17047637ca32ac43f081909ee049827a827f00c4010813e8c9b24ac09788cc8c97071480a4649a05e1a92147c293051e377a30cc11f1f05184653e8b5c81cb065c072434183520d020f9c2d503e5154e0cb855284c300fc130400f81e6003a2fdc0f31e2d170e2fd8bcc8b57023c58b426980d209a22d4c4291fc5169e07187f88b430b0c13c459d8072268228dc47d0a3511560b88454845705fc115458f81161f822c6ca5f0d7916160348b5a8aeb18a46b343c7878e268a2b9cfa524b515b65748afd09de2bd22b4c0f92105158607c8ba08293135c0a4455f80ae3b9a072c0e51c6d15760cf88448aaf098c424454780aa14ee1c583b286830a5c1a04521835218bc33f40c1818232d41ef83db07ae3042060c0c10a420f941f08c168a4339441f38c0e81830304729451da3d238ea153c2a7046d13de1d3849d189d1366874861a87d31c4c1f4448389de120a25ac5b31a6d127e280905a89330b0c17d8a9c890707144ba44698c1a2d54168835323ad10c62978e9922d510563a585a28183030472e43fd825e11a21e3c3c70932127a1e3c913092624521e2ca3b24b624921c7c05908ee3b0409e43858dce42fa19dc34705370a6c885431d841a0c163c0862b0eba1b9c1824309841e1d6436f83059a8e151a180c48f00e50bee10a8f9304310be67ff859a85ef10a43ca42b78332072a15ac56509810a8630584fd0b8618fa14dc37506e62ca4320429987260f2214ac3a7223d0a36464812f124d0a1e07c80ac84df16b469b426981fa459a130c3e506763d7432741c78212071a126c77f0ba61512123c3a715c108b67ef8a5b065108ae08b81ab02d908a61c983cc844f254c26e84e11276250c7eb8938844b10fc8ca422194fa2d9a0d9c20d03660b8a10ec26f0a8d084e28281bd0dd9080e12b827e83fb0e6420941fb868e48ea0f9d07121ae0d1408e9125062107b62d5852083d316c481b41e18ba639ca0c6cf77031a17d42fb8a830bde06d61a986408367451c2a4418d9eee17d42f985b3166505ae0188021026d056604c843d2209052e59984ef1699049609289491256123c49b4149836e3052092c125128e2492092c49d1ef9035e1618372818332d41f18c18817b18246c7830a81770e3c2ca40b584d21b4416e407d9d2e2c0203ac0ab032501ce227922480bb06f4286404784ae166a01bc5e90bc20c22015c42b03521d5200ac1170c310046078805c801b06d4589400b81e64152004c055157d001e00682e5002230b405d8c25000e01cc0048f09185646148c14009808e002c004400d808e002c0398103002230b400380bb184a01cc00a8c35001a30bc8c28c2b03e602d2006c015186a0044616800d017630940238b9300e603840fd8325184e3e7401b803d185609c4109401580e630f40088c2d001a02ec61280471726001c06080bd01c20a5c5d88c4300ea198467c91f280230044003400d800e00346168011850e0a5415a400d800e03040238b93001a30d41448c31187a05ac0a4400d800e0304006400b800e01cc080881b186100260818072800f001c7f38c3900e603348958c3d1886109c61d83912041001e0058007185a0024006d0250176309403980e10196011c5c98231046e3c2c6158241186204042b58c3d185230e401587948013002403e86610d8a02ec612819f184e002c0038c2d029600346188325185e44dc0f582468013) (ReplayFast.packedGroup 6 0x15ce22d80a709c213945448333117e241402f8fab122d1266246805f0c96245a244c453042d04f62d6813c88b7116c48e4213a2ee084c34e445b975623520bcc179098d106e20d845b0832105c647445b9c5e1074648441b9926390420d8e30880b0a146ef41d189fe190a09cc9df027227620a6c5e70bd619fa053c0a7068e484420286050dc20c4c84e814d13aa29a493d8ae4829b029c1a39211080a3b5c7f581d103f6181484e80cf08c210440a68215229a06dc65982bf06ee13dc2b984b104ca23920a6c34724223b5c7f581d10dc207ec302909d019e04ec230831306be18b412f82c31f4614240d884f701c22a743108d29029a139c266857319fa33b465e8cad033e0cfa0e8c4ff07022c9435b40cf868e484430181d11f46033a208c12f117d0e061638380880b101405341f389b61834838916d03e613fc0b64405868e1bb42c043fd89be0d1c90883771dde074435b83631986178433d8d4487030afc35b841086c70d1c24c910a86ab35ec0b682d91aed029e48980a706aa017c1b1848f063a275a1b1c05f074e443c4ed4355814e0d5402f83810efe1d6c39683fd132e15e41b143fd92ba0a541fe438189be029c1aa805f08b612243bf8579080a0e0222dc05f093649cc22d401980321bba04ac01901290cee00c833a8abf00642af46bf80321afa370c01916610a6e00c829a85f3006417c41598032056236ec0191d9507a600c81e8801300640044671803219c2368c0191cb11ade00c8b408cb7006455f46458032290a301c0190c0518de00c877285af006416b45b98032485a2c6c01922cd15de00c8fc88ab30064883454b803243b2280c0191c3913e600c8fc689ef006484444af8032343a15fc019057d037e00c80de806b006401a445980321162244c3a70911031e2d68257018d126e2d690ab04ae17a42f09047065e052431f4355814e12841aa4499a2521902053c4af093204bc30283a709ee0d4c86686ed213a13e422d80a7089e126c23344f7825e181402f90f5091a432a267ccff1a0e121465444af89c622fa053caf7014e2c1a24dd1fd24050ef63b6877f0f0e3b341de40c7818e18fa24cc4e3123a22fc097865b1229122e27c90cc89132b5457a445b95de029c5744433873a42aa202c75b0e5a0d8c69a829524050e0602f849b14490dfe749857686ab0e9c02f877f224e1cb42e7909906a90d8e57f830115d90d56581830115e10b261d384f70b9a173c9028544822304447784217841a14bc16689ab0db907be00c8b3d23fd031e82380c7022504e6201876e814f0e9c201853724c61dba02fc62500be247a034c257156e011a02fc6271236017c302845b0272175c2e98217014e16b426f909d0af207bc1a9823706c601a42a589d480d30ebc2478355059204bc03440a780be181410b845b0272029c2eb85ad09be42740f7857906660d4c1d7823706c60dfc553897b13aa071410686e086ff174c1aa812f0d6d0d564c1895d06aa25c21b1cae3130229bc1d38cc721ce1eea02fc45b0c4e017c5848a170272189c02f845b15ca0d8c09784df1309017e22d8489094212bc02f8129075e2e244ce82ff874e2b9a02fc48908b604e43138629075e017c26684cb095e12845aa8b8d17120e042d68b23208e2e448188e6708662e2c5c284050e2a0bfa02fc48908b61284866805f08b604e41d784890c5216b431f8f1f095e178486884d116f62e245c78b9102262e2c5be84391cce0dfc08481a3170a0bfc7e6815e8913136c09c445b89ba04e21cec0191ffd0d8e313877b16110b26535897d0f762b7a0f7c4f90c7d01ce8df91fd00e504e60f782c90dfe133c09c4355874e088c5c142c98c5207bc2eb85cb0f121bac30b8afb1dae15e4199835313b22bdc76d8a6c827318a43138af903de04e40538aa906c60ccc09ed09d1fde17942f0813d065507be31486270b5a2be209cc6290c4e2be42d681ef0bca18a43138af902720d5412c832882730064164862910ce04e432284ff01be07bc305862715f217848558a2715ee183453684e3022617244bf8e6701f62764111809d16e504e631481ef014e2aa43028afb0b9604e2164c6290c4e2be40f785e12156029c06682c90cf5085e1aa85c10c8107be31481ef15f6029c554862715f2175c2e585ad213a15e44ec833306a62bdc53682230b920bb415686fa83df18a40538aa90c4e2be42e585ad213a04e61998b2f0b91031e29e8684814f189c3148347014e031c27c8af9213a006405380c709f218a43138af909fa13fc1a392110bca1b4412c80df03b23b2a063c629018e189c57c80a7027217942f086371d7204f60a48594827318a4063862721422be2063c0a7068e48442808503018e006415f81318b5a1722063c6271235029e1a386450c4e16b448d405f8b7245d2013c6291cf1006600c87c2804b3764610823d1c11008e6b58db90a2e36d200cc0a70046017c063801909c63ccc24c402389c2138c1ce8019004e0edc0128217004604e48bd820d19a6336420e8006825b33845d3823d199d034e5ef8d991bca09045f640bf847a349202fc7d10afe017a037c429078101b625d840c80bf0c7c02f406b8c521dfa034c3a721cd017e02f87d509c2029a02fc7d10ab2034c09e80a7025a04c409783d300da01ac288858d091a1fac3ec85f503de113c3c8870300be)) (q (ReplayFast.packedGroup 6 0x4252126c24d0b9a172c89845bd9932420c1ff45b5874622ba290d1b70b96175c5d74381852e1482164c0f31cd50b063068498848f1a74795413d848e04f416080cf8b7a34dc13780cf22d90b06123813d0c260b24161914505821e6c1a686d0859304f416483a90592254c12342c989c604f6123813d03e716840f98a9c849f451484f885d153107ce1a3824f1f4632dc27b85b5213d04f60f98247068e04f45d58c5f136e26cc4dd8627241d07ce3098247068e1bb490881f305920e0406d831b12fd0b2618d8c60848f1f442728247130e47044c1820d059214c43e18a1285932d941648b2c8fa3091c3e84385874e26a2123c4e309c2261c8e08bab12d627b4506812f2462091c1c2876093132eac4c145bf84ae386400e802109ba26142f485bf21792616023870908191f464c286130b422a744c4831b049e1f424c4d1e501ae3a9c07c858c8fa30d148388fa31d4e1f424c3c98505862f524c2d1c118be2eac4df498393da0b2450349819472383a4bfd21106ea074c15f497d841e22e200cceab00311e3e306878e86230b4418847958c5229322f9c60d06a61e5458543bd9ee217d42f98995077a2c424bdcbc70a722f72183d0d720e244948e9830692eb28747ca830692df189c4ff48eb825e23ac3dd496381fe0a024a9c3470279251e6db8c070482385a42ec1d310b924fe0ec81e89273386402a82029253172c86045738ae60caa31dd12524ad170653b8a4a8807100c4a0459992d202744de4539978e2fac11d8bf483f716b4305857b0a7207ea0f7c63b0c7a07ba063c2570b32031a2dfcec302d90af62e085bf01bd0a8e06582bd05461bea48fc3a7198924768ed8b1e891f2d1c5b1848f165507fe2478a7e822708d43db81ff0225246e34e8a0513ee123c4f54915934a263c2478998920f0e9c59042ff87460bfa185c60d06163e54321488d92c6223400345998bc2044a29ec5970b3214f4206434b807a0d2a43dc87b06552416312862916b9097606c825d1d850d761948ec306b908e606e823891ff137449d48af874e244a308c0dd2425052e0a58610912718943148b1c873b395c0f4839c9103125447d487190e22204457848f112523e60d38d628297052c5ab84eb168918460a58b60844329f4110861109d62d2a451c3d91b952136451884c8e4b1c945ca48e584462322470cd111e6a3402460cba304762e923d8c4e5075d1c96392823d0f6121ee6c78306906720cc43d487790ee2f9a45fc937128213c44aa486b98262e6420e8c1c903b141443541f183e2207245ecbeb07ae2fa2451c8a317de0f946fe48a387ce0f845f448919c0637fc1ea8e06910f00841e6487b9c7a2e7c60348779bda0f746f8486b88b6391a1cec5970b3202641ce47b38f662fec5f1823f1b551ece6f387b31b3521a65f18dd307ba3732433d201047a0f8c6e3485d83b21ada42dc3af018121364268bf090af36cc1ee8db4909b37fc1f18e06909321245f783db17d521261ef83e71c0121164228bf08acf2fc470183dd1c0d0a662b38298908b37fc1ec8e028daf032c06c81dc84e309c48c4456d97ba2f841ea8bda88b7116c2b686d71609207e01d8039000d073e07581ce8a3b147440f9043180920ce4198c0507b63002419c3df16d9208681891010769207640e8e32903f47841ea8bfe903b301c1ec8e3c903736d4602823d1be11b0636082428eb346745eb433188560cc224bc4971e55093630b87870f121d6412645d98bb2119a088c4930221161e2018586902f32fc27c8caf01bd161e84d858721220a44925465381de01da24ec65311fe194c24e89290bee185c3c484dd00d624fa329ca6111ee17d432946159182124c461449d893a23fc24e88e10bee18543c386df1027083491e4811917a241a401cd2b098217223f5c23f1af9180e11f8e10893b189c795435186a2180a164c49d05911c3e07a870e8aaf038c2ab41e18b9607820e6c0f303990bde07582f68e2f023438b461985fa18623ecc32519650c4e31390ae817b0c4c05e47d580c23c32198c0ef0661107e1d0841e81e303c488e400b833a002a0e6c19d03991f460d584f68e2b1c5424e8986829b178c0a647c980b20eda24bc4970f9229e224bc49d092e29d23b7c2cd0edd0cfe1b0833e85df127417747c989262a123e1c92d093a46423d8c87b146e31446a1414b829613b459d479b86360dca290c4390a411ae6166812f074e1ae23b9c15714411bee37d82788edf04bc89c427d81f209f21aac1b706a91a46348852a8b6f0d642db91928cbf197c2e1471381ba0f4234ec7130d3901e603c8ac109262ad238ac99313111bee805827c83a318341ad81d08deb091455e46ef84ae0ccc19446eba24a446c13c46e18192494234ec9e1092e27921a7c34f06a2037a33fc2790dea09f2325c939092e252a2ded16d088a34da2ddc2d1068a475c83843118622363c8d4449985a22d541a98d8f062100ae144802a88b715b427684f115d5115e276897486ff16ec2de80de83f70dfc83d40a7814e116c22b84dd0c0a07ec2708347213a442c1b18e91036e3e8c8a6445788b61814053846109320d4c86686ed213a138430182d106a6181454484570bbe3b240a7831110c20c2a301c2d1036e0caa2b9d1d30621126605384dd08b6181405384e509c215cc1ab8feb21ea13a445f84991209) (ReplayFast.packedGroup 6 0x15fc11242f1857604ec00b857f07fe193407e8c991d16008420688e0857704ec00b80cd088610fc2bf85bd044b193447040ed89b6089429584e30ad2138409d826d002e0f4c28885c7050215fc44280d50c9a415c66a8ccf19b2336c66e8ba319ae10d4076847d1d0611d2136c5c709c613842958335042a15ec77e827d03ea08640268ef307fd096601d8ef4844305d4084808d00ce10dc14580c30d3601b6036815a83ab007c82841a5811e41120b4c8490acd025625d8504806f332c10a813d04b2435c8388345006e16442e482d108c60afc0b4826f04da0254665821504b602f41af905703aa06946ee82bb09c2088215dc13b0c9a337a0eac4d1117e37020d2c58305ca07540d2426d88c62b6c15f85c883ab0a5c21c83430c5e2ae20d2c2970b060b9426891d31a46069419e86f70df2075421b8e7f1b9d075614b82d10b460aec0ea4259812a435c01b85910b26332c10a826f04b60d1416880bd0b060d7c17280cd084a19ec21d843d081204f4183905706e217341108ddd04da370204ad0d7006e16442c98ccb042a09bc12c825b048a0b442319071068a02f42c1835f05ca059c0b08095084a19ec21d843d055a04f4271890520ae060c1a0826d1bba375c1788d72868335b46e08dbd05e3145c1788a5284db0a5c0ea87710de60cf41a0819b1ae1075614b85a50b4618bc2a78dcf0baa15546ce40958dba075406f403785a2118c8388345006e058404a85af03d20afc7774095a1ae096c1688b230baa0d1422c85950bc2239201bd0d704b60b4459185d5068a02542f088e5006d025686b825b05a22c8c2ea8ccb042a09bc12c846320e20d1405e85950b3e16bc04a816909ba0afc06f837704da03f409d813d20ae19345ba8ccd1746333c11f85fc812b435c12d82d116461754665826f08c60d1405e87ab068a16bc86b825920e2025422345cd842a138409e85cc8f5708541638fe106ee09b407e813d0442238c82b87dc88b30d14168887a826b04d422c465f899a14122feca05141e197c4fb42ed8bfa0bb43d5877891cb0b4431d83108e13275c02f831c85f3095c16185a10de219fc694833500a607e475f82f90e1246ca46ec335130921a64348c4d07ce0f6c5ee48d181fa3a12457c8b111c5229e18a8609063d21863128f3916ed207e40f80768e2b1c5448a4671988a0ba463c45ed8bda3a54091867085530aa42b28860912b019c048842f0e1522362bf9172910b0fec56548799806302425e8bce808f42f42f4804690bb0e9c43c47d19892438a3e1c6890e0e121421a8ed105cd1ebe01f8077198203ac6bc4539a4aa3a520a8c15102a600740648e8a817f02fc3d787c3047614e42408bbc8f872f742408bba8f5f2f1c120823f1a391e860d781b11fd51c764a588fb0672243205fc71d0902347c05f8bbe8ea31d44498479b997e03423cac8e511751a468188691079d1e468c6840c8f0b3c8c4b1808484bb09740b68e7c8ee7030430f82288ecb0a7476b474b87b62fe238ec5391b491c0e15384c11dad19465ca865107ba221237fc3cf079a033445346fd979e35841ee8d5c8df740c4880863e8dd30f3471e42d585aa3b3a36dc60d069225d48b6430d8bc60c3235accf519e20f54679469d8666035a33ac88d110a0f54328c74b1a9a1d2c62a8cba8c1f29745208ed68be7223433a83d71109179e27b82808bab449452e832884fb09f437d4141892a05022e7c6091a711736478813b0c9a02b438e88cc8b7708cc92a819486cf095c853836706661ebc31a458b8b1617ca183c3070c1e16ea2e2c0a7155d161e8df91fd0601151646e88d911be0fa446a4521874e235a245c20f041a2342185c02f05a60c2a05ec2d1068a02f48384467a31a104a186c5e70bd60c321f4c3a307d21a3a1fec52f0a8a33143af85d5234d0ef66e18dc507ba15b213dc60d04f50e7e1688353214d0d7606c80db0b8909ee1a98d3a812f025c13d42ef85de247219bc33711f2346219bc19f034634ca19ac0332189093e1058613066e0cd4161824f07f90cde10584e504160cd416186130f360ccc271909f0b3e1e844c44335842a04f2178c20f1ce10b6e12b835c859f2634170426d83a624fa123c2ad0261082e00b820505c104462fa8110840f0e9c23341fb8dfa1bfc494876c831b429c4d38bd48257082c136401783f6005c095835305a22eac26e84e1040e06341958157048e483c514896e848f137412386290c4e2cd2123c4dd17563dc43cb85cf1da627d473689ee831b2eac1a982d1237a3dc419585cf0bea06343b989f4840f04ac3c7801683f7005c62f8bab02560d4c168824d074e26c485381fb13d2189c12341fb85a20d4c853860d0916464c58c85730aca0ef2095c2072382317c1708521049a08441cf84dd03f616fc5cb8f710f2e17d43b2899b112a2d2459c812b0b0d07ee26e8c5f23821e540fd4207a3822eac12683a713d907ee62f91c11e0a3dc200bcbab002d057e43987b703f5005e0af82e1040e08441268521074e0e7c16d82cf066a17dc92386170c521e1437482f1002e0cdc26e84e113f50cde4f284db13c50cd662f849d138616fc4d642cf92be256426e92470c5225820afc13d093a270409e895b18be1ae44d785bf139d005e2fb86170f221c0c3c386df0d460b3c55d90971dc6005c3288337066a1b6c34d815f0d6a))) (q (q (ReplayFast.packedGroup 6 0x3946a982211bd610640e1427f84fe338a0b9cdf101ee31e40b982eb883a37aa0b9c1730ade37b20b9c0f718f203f46ba80bb1be6018c6f882bb1bd610646f7838b104e070425d8d5302e6065c175815b020a043c7ca8d2685d71a7c39385fa857703dc06ac22118f102ee05d8c7901aa0a666f58221883a37c206ac29901fa35d407f8de1017631e40458df101aa37b4214806700c60384066804f07f210646f7838b104e07041d884bb1aa611dc0cb8ce308aa088434d8df701860f1c202429980c602ec63c8df1083237bc20e8deb0e6e031406680cb02ba35d42ac81311fe1057663c8be71be20d2c34c86af083a37ac0ae822d81ca10646a981c385d637ba0aecdf10a223aac25d84191bde135c6a98173032e057205dc0d500c60aac07080f717ce05346f580bb00ee00ec67183f7071d02ee6f8806301aa37b40a68deb08520aac07086610cd61c9c226851100aa03e46ba80fb1bc237c421480670556038406680c9018a0fdc1168de9053237dc31b80bb0a8e37ba05dc28b0e0e019c20087fb211602ec2a781c31556171214cc63d0dc108b6199836101e20de4427414d81ee2f9c6f682ab01c200fc03b86610cd619943938df101f235d407d8de10852019c15580e1082e11346f785110292354c046819701e2004435e8de91bee0aec6ef40d580c603341f882992061018e6f880cd1bea018c2898df301aa37b41f88165079e053474f40d58192032c0668df11bea145c6ba84f718f203f45f38039020237842898df3055603546f7841d06fa37ac6fb838b051608b439588b105930fdc7e2422d9be210746f58de104be099c1318d951bbe016c7c440d59be2145c6ba80c90196033427b833080c737c46fa80631bda035463c82c91aea0d04116837d8202378404580671be210ac07080cd019210741e38deb1bbe0e2c8ca8285081e160c1be86c70d9619e48c781a31a4e43646a9437d8716437c7728d948593022c0338df105560b241168df106fa2f9c07f8de1050a377c1a08df1078f1074259838b1bd50df60ce822d0b3e37c421580cd17020d2c3a48419083a37bc6f5838b232a12cc25d828f09ea14cc279434b855609b2116cdf7045a378407f8be7020235d41558df11c1e1c84136c6650b4d08b604580671be210ac15580e105161c3c38f87550db2069c13640d580c637b46fa80d51bde37c46fa84171bd637bc04880f91aea03ec6f080671be20aac11681391bbd08b602a80fb01ee37c41168f8b067b2f9c458834b1b2908b63358727045903566f8842b0556038406a844c845b0aac6f8842b01c2113206ac0f91aea03dc5f38df1055603843908f51001603ec6f080f717ce37c4066828905160a146f48df71bbe1644207837d231a1e2c31c854f0459018e03180d51bde0e4419e8c7901f60f1a19ecdf500c603546f78391067a2f9c07f83c79bc20a2c1428df70966377a19ecdf108560aac070904b06790d760b98d52867b0aac2d340d59be203546f080fb0663106463c40d59be20a2c6fb80d522b9018e6f88df50856018c63c80f701f603e46f0833117ce35d46f882ab01c2002e03087210e3e1994005800300ed0cc615590651be1018e6f88df508560384066808b0662349c03181a70d021d3420e84191bd637bc73f84bb09e611fc8428df2866337c46fa842b01c2033406580c5066235d407e8f4b17ce3784030833d06871b646c78d52867b0aac6f8871f0e1e10746fb80d51bd50cc60458df11bea0cc4005833d068310646f7433d80c22f9c1fa8e9286630aac6f880e10cc2107420c8deb1bde3a4c1f787f917cd0aae6f880cd07a60aac6f983e107b637ac80d8dec85570aac0668331210a37aa198cdf107c62f9c183c0f705ff107463c42f1882e37ba155c3d31be221dc6f680f707aa31e41558dea854b013c15242bb8b220c84815855b232d0a961528df08557013c152c4190a7637ba13fc16f02e6354c08b87bc84db354c6c78d26844b1c7c64d42118c1a1b347f541d385a246a45aa90bd06661e347d5417d8e62176209cc285059103b60758f288153216c053409b89c614ac04d80170152074c09c817d0422001c0768d05083a344a108c4e309c204ea076c09b0c2603b427083c682fb03b427083ae8273138427180ed040d026e07684e309c214ac04d8df9027205f4103c411122505f6076809b0a561384271817c82730ebc09c417d8b8e0ebc6948335042a09f467d8f8d0966238209cc1650181026e29584e109c603b409c82ff075e136c0df859f0422026c106831f1b61026e4f58969140204bc228817d040e026c2cc872f040609fc3b585891415084627184e10a56076409d864d010a334c6838d031a0a2eb41068211066104e607681d30e1203b42e3852b02ca074c112857909b6138409c82ab054a09b405f8f5f116109b602f8295198a277209cc0ed0b8e14ac0b281d3044a15e427083af09b6138c136813b027216c415280bf052a25744ea812f099d0a9640186090b7504e6053859f06ba28ac09c81db1dd2130405fc0bf0f6504e614a813884db06b48e9814f003a00c42dc42259d3a14aa0e9c52b01da059427083af1d3a0302076c52b09c2138c13680ed0576005c26d82f1044a171c140827d0afe15ec1fa82a5224a13dc0e9831f115d089626d852b09c2138c13680ed05e239fc143813b002e) (ReplayFast.packedGroup 6 0x37d40d8818b173504061e981731be637c422f83ab07f60fb45f38ded01c231e41878d750a32070c49840e18b4e199c35880e108fa12046fa8d271f1e35d428c80e51aa610640e08dee81c3169c333873b0cc21a2408084a51bde14642898d751bea3e3c0e080e11a4d073621585131de9070e23e84811bea3e5c69341a98a32144c6ba8ebb1be905ce23b815d9bd637c4001841d18f21394820414d80063e020a1c505127637d209cc30f18f104061ef80d481c315746a940d59a7e169a061ce8517cd027e1868e9e80bb3e4469340439be600f678a8deb1be21074015cf2318f1005600180848013105c6f84003802a31e407b8be701f637840048df5007a35d46f882ab0056000c6ef402b80c2023c09c4003802a31e407b8be700c203ec6f080091bea00f46ba819d1be2145c21580030bd217942f580e10f320c846a98de9011a0d8440540159be210746f580151be2033420c802a807b032406580cd09ee31e400a8df1083a10646f5802ba32a37ba00acdf1097600540158d53007a31e40ba8ce3008601641754043800612ec00a802b1aa600f463c817519c6046426e9012807b000c25d802b09ba354c00a816f01f235d40b88ce302323c1a015cdf1001237d42158003064637a419381a91bbe00ac63c80f701f603e45f38de11aea16ac28b83610d62073a015c003064637a41938ddf001237d40d48df1085603840158de101fe2f9c030834b222d00ae001801502de0c9c6ef808f064637a414780091bea06a4156802b17ce03f46ba817702ba338a015cdf1001237d421580030bd217942f582ab00e200e40a18419116237bc20e85ed1bd500566f880091bea10ac00182ab01c200f463c808b008635d407e810117ce3784030803900ba018c69380c3106e354c00a80d5013e37a4015866c818700e4030808b0d321a6c332867301861674157809e81ab0c8c0014063823e3e4202ec0091bea000c0d181a70352354c6938de905fa436a021c0091bea06746f8851701c2072c0048df51be20aac4c0403d9be200246fa842b0006038407b80fb01f22f9c6f08d7500c200f430c8de906c20a240e683430d5500f66f880091bea03e46ba851701f6378407b8be7055603840668d27056e1abc35586b30cca1f0c39387af1bda1c3c6f590110ac637da004c003055637c4070803d1aea03140048deb00862f9c3d7803f0cc2199c34a86b100ba354c06a841d1b12072c63c851101f63aac6f084bb06c2056c6f4810f00c5035606a8c79007a35d402e8d5302e2338c02880030232053409b40d5801237ac01e8d751be2032406a82f082bb012c759414d801237ac6f8830700ba354c0b780091bd6000c01e8d75018a0aac6f880e117ce1ebc01f841d0cc2199c6c48c790d2a1ac407d81cb1bc214441b08eab1bd212ec30c815b021e349a02ec0091bd6000c01e8d75018a17a42f285eb055637c4070804317ce01843d7841d0cca31e407d814d1bc21e648c58ddf1bde109c35e404380120aec6f5400980122f9c07b8c79008637cc1fc82a4808700245f380f718f200f46ba8df10192010c06a8340808700245f380f718f237c402e8123008501766f8803d1aea000c062851900122f9c07b8c7901fe3784763805d024710641c58dee818b066c0cc8de900c71864693404381ee31e400185e50bd6031402180411b2a338c08c8584801300f46ba8df1019a018c69380091be602ec7528dec81ab05dc13f40bb89020bda004c03d1aea018c693819900e201840018df101c2353c6f6842902ba03ec02a8de101aa199435e8ddf040202ec048808d1bde354c09180088177000c038803d1aea353c6f6815d01f6378403080631a4e06646f8842901c2015406a86650d7a377c05d83211bd1035603880031be20cf40fb8218817701c401e8d751a9e37b40ae80fb1bc237c421480631a4e066403082ab06c203c435581cf07ee144405386e080c7000c08f8f94807b00f46f580c5019a032c2ac8de1019213dc63c80fd17ce000c2f285eb055637c42d386610d8a10646f7838b03821d8c6a9858300ba1e8c0ba8ce30232016401a855f0402365486f8dde80bb000c06282671b2a016c16b403d819a032c06484f701a9005600185e90bca17ac13187991bbd003e28c8fc10c9d000e1108deb017637cc0b98be7038631e407c8d751be2146407d8de100c2018c15580e1019203141258ded085201746fb828b0e1e003c77a871f1a4e000c01d803d01e21d540a98ce31b2a37a40cb81150606354c1c6855f09aa005202ecdf1049637b421481c318f202ec6f9817317ce03e46ba80fb1bc2018c15580cd04da193c00182251bd218f409384db00b9089603080f1044909b66f8824b1bda10a40e18c79017637cc0b98be701f235d433587271935092e1108deb019a3a92110c0bb1be605cc5f381c318f203e46ba8df10a3203ec6f08063055605343d7866b0e4e1c3c20b8df71bde0e442b190328387031406680630196070c6ba85591bc205cc5f3808b00c213a41558df101c2106420e8def1bd60e2c39b81c10b06354c1108df7085a0a2c2d386610e0a1d542d285a3034217e2110c0631be210646f7841d1bd61cdc2c180c5019a032c0e18d750ab237840b98be705560f1c6ef828504c6092c13686c8838705cc5f38039017637cc03182ab1be2146432786670d62)) (q (ReplayFast.packedGroup 6 0x14c05680ab155a05bc0108be7008a071c2068683016612ec81440538072338c7378deb087a038c6a9801518f237cc001825f027200840248053081a1d8c5f38d950976160c1f285531aea056414182511bbe07ac12486c90cca33046f841399cde37ac00a8c7900063ccc0b78139031e35d209cc03919c637cc0718d5302120114343813e81c7005463c800301c637d409c816f20e6365a09ccdf11be6038c6fa843d09ae46546f5803919c605cc6938107008a1a0c3838515027105ce0718df5036e10f404c8003023a41241a7923481c737c400a8c791be6144c0718173030235d40ce80f303961acc39380871c1d05ce00a8c7919320352071c01518f203540b78c98802b00e46718015020235d200ac03919c6005405dcd5302ea010200ac01501aa37d426b8be71be602ec6f683df087a038c6f8804102de0c64748817f1a4d02ee00a80d51bea2f9c1c881b90175005600a8299029b000c80f4015802a0f4c6f68df30072338c6f8804101d205bc0ba8d53029a349c0bf81d71bea144c0b9417f8a2205cc6fa84d71b2e00c4342417388521f0c7e5414d83563a3c08e8b0e828f00e4671810182ee010206acdf30072338c5f3803b039a37c2061c38b177239fa043c3db037237b2020cdf105d637c41a080c30712021c6f98df10072338c02080d51bea144c2158ef517ce39fc02783ef1771035606181b9010e37cc6f881011aea146406a8be707de3a4a080c0c303720e240018101017702642d38e7f038212ec05d8d528187021c6f8803919c6010420c8def1cde37c46f684291be6000c6fa85131dea030a043cdf105d6051c00183f9010d051e6f880e90072338c5f3841d1bd605342d386610cd6106434a87271bde02640ae8ded0852113428881471bea05244138d530976115405d8d74828f03a4214844d1c1e1f0c6ba81471a4d05761f58e92829b37c443b81b9068102ee01c8ce302ea042433086630d2a19bc0ad803919c605d400181a3034237d46f4843d0b1a140405d41478a2206b40018ffd03ba078c0a1c6db09be050a09fc03919c61a6480041399cfe37b208ac51b24ba0112087c03919c606ec0d881b71a4e35d46a98171056d03961f88e9281c30bc46f8403981ca00e46f581a91be100e66f8803901c21f24072813e81c3039400180e1071637bc841833081c3117c6f6813917ce043c6f983db022a038463c41399bda043c6f983db0386048e1fd870880730164001803917ce0fbc04040399be2045463c80390712043c6f980050a2210646f78099087639fc9148ef5000610ac2168df51bee13ec1bf83d0822b000c0729040821f04546f8810f1bd611dc0878deb01ca000c8418b4f024631e208ac00501ca129c09d410f81ca06a2080d01f17cd0396271800481ab038c2d381150cce37d435883868177377c2ab8de080a31a548774005820201446f580591116349c6f881731be6001428c8d75021e37d40288deb02ba0f4c05d8ded09020fec5f381f719563a8c2ae8d5309ae37bc06a81388027111406f400580a237ac6f8815d02023504693800508520fb46f64005821e37d40288deb02e637cc00284810299001600280511bd6016408080bb1bda004c0cf8d5302fe3f6205dc0511bd60fb40ae401382e637cc6f8815d07a6000400986610176194c5f340bb9ef600160288deb02e637cc6f8815d07a6000c6ba800507de1dd46f68d27090210a40cc80130e3e17ea009c7070d120f040098146800b35d40288deb00b2001411080e518f100165f38df11aea03cc0878df500a237ac0b98df302ba0f4c0b7811518f206146a981970f9a1ac433388631b2a001469380bb029b37b45e58389206504562d386670d6208b2002c11502de2f9c0878df502e637cc6f8815d07a604040c28d53032e1f3435786ad0cca1a5c327800502b612ec3bb8f8d042a14e481d867e821f04040878d27022a01445118dea821f05cc6f9847f029a37c2072c1011fb20d74463407b97ce002e707819d01e61c84391800b0cca1ac42d3807b10c6073c63c82b11b2a3d346f0405182e637cc6f8800300a237d40728d75021e349c3ba8be704020982087c0f30316354c08782011d89062e0d4818505fd03960288df502e637cc6f880e51a4e11fc0a6c5131261039600181ad01c9014600180511aea06c46f880e583160772028c39b02e637cc6f8815d0202000c28c814d1a4e06ec3ba8be707fe330475484410cce143435d86b1082e3a240c88def10e2354c1c887a509a6039474f8c7900a21912110c00320810536110814d17cd08866f881731be614640798cc10cce1ac415b820182de06a20c8c14905e100460018011051237dc2578de882e737c40c881728353000c20e904118f106460d48deb083a064463c41a987ee05720c5c18b05fd05ce080813a82bb057408083c51be5057625881019be205cc6f981010402245c0d48ded02ba0e246f881731be60404289902d1be9080600183e107ce37ac5f38059010107de65580bb1d4635d42ae822b1aa506a60b98df31be20f6c08081c30e1104060b98df31be204046f584dd03ee37b40e1841d035231e20fbc4171cfe37ba0d4c173020213746f583d31be637c422f81f71bda0fd45f38cc10cce1cec0d484a483ef04046f583d302e637cc6f8845f077616a41ff870d0e76129428c85131aea) (q (ReplayFast.packedGroup 6 0x13744a0845309d61e5c0138ed308023dfc0ab804680a302ec25580c512a2415c47884e5119a014406a85d30a5e253437a887281ab03544aa824704390356312921a818b12ac05d84a7126e2524031c4dd0b06250403189d28187083447140bb891a186c3c384e5002e08140f0876c8167177c1a982d1096e0484108409f8cee425204cc037049d024e225842322c61a3a043c20d24d501ee3db8f0b04f101de7fe8faf06ed01be456848d0a5501b6103828d077e28ca031c40312a10186168857280bb13f427f82be80ab2c346dc40538a4a026c2e440518fde2332024c60317f90116106820f1359010e4ab8a81038a3522020c31b0077088c0004039958a2b1c2bb402b85de123a00acacf0f09004619c863280170fb4780400987ce36a2001ccd119d609045d44001801235d400a8deb000200446f8800b1bde106463c8569071201540018be707a600e4671803b01de01dc3318f1b02de15846a981090266117c1db40119be2002c6f7915d00020e241e48c231e0200246ba801100c6027c7fe4011800211046fa800317ce37c40778df7084a153c01c8ce3007601840058def0122349c0d3802b0022378414583810faa37a4458832500b64162015c00317ce03bc6fb800b1bde02446ef915f052210548c740119bee00042208df500062f9c077854f00c200246ba800b1bde024400883811bd100461b7917713221842001c001029a00aa000c011000200246ba81ad0006076c0a98d8f20e100460048d75000206b427180110286054a008c4e3001235d400081ad0006078a000cd271be200e46718107001637bc6f6838300ce00246ba80910006106420b8c791bd601542b490670ac205bc6a9819f002203bc07a8be71bc2079413982771be6377c6ca8481000207ac80e4011833e00e467181071bda00246ba800b1bde0044345868d0d2e22540ad8283097a37d40d884f7088a37dc14582911bc209cc6ef4011833e00e46718ded001235d455184811be607945f38877007601dc02886608013000c004819d1be2051c079851718f200546f5908302de072c3578041028e31e400a8deb00aa00447d640418022051c63c8ded0082461c43b4041801637bc1c186651ea237c4079803919c601bc0218a5117cd00466f8800b1bde45740228ded07a6051c63c80091be2145c0ce803919c6000c1f78be700220102022c3d3028e31e40048df1033a002c6f78003070600546f583f71be611f4037870d0d6200443e64043801211f4021404180761f82004c00b1bde00242138df0802305bc8414009801237cc01c8ce31be21464008825917cd00466f8800b1bde45741fd8147008900266fa8009008200440a3804510ed00f670580f10da9004601c8ce31bea00f45f3803b01d601dc33086950cca00ac0048ded028e31e402a80491a4e066400881b700d901266fa802b028e31e402a809300821c240048ded001637bc21783830072338c01e8be7007603ac03b86610e0e0f0c2ff866500ce12340488003170206ec0088197018a066c6a98de9023a436c25783031bee0e342a8803503ce191c085810d1f6e0722008c093001637bc21780670122000c3aa82830022037c6f084451bee06948868dde808b461c63c404187ee00ae6f5801580160382004c00b1bde353c0048dea801700e4671802b1aea002c0808c78801700ac6ba80411bd637c4079800b087610f46f68df500a60f540ce8517039605bc64c807a8017002c6f8802b1aea005401c8ce3008a01246f68e7f1d26462c25d83f31aa6154c5f3404980160054291805d17ce2ab412f8c9902de01246f8842900ce002c0158d7501e600e467181491aa60234084819709be141c7ac81bd1bd23af46ef8591221a37dc6f08297057101766f880411bd6002c0158d750072338c66086610d2a0174288814900db40046a9405d9be201046f58cc10cce1ac42148067001600ac6ba80f3013200e46718003021e037c141805d1aa6135c0e0850f1eb200841cc82bd215602aa02ec08d032e05c4076400b805635d46f880f3008237ac6fa819d0a2e014c0e5816f19322f9c1f1800a80a701046f586af0cca33045f3803d002901160208deb07a60f547498dec805700546f8806d008237ac0158be7198219940778061008a31e400a800300ba349c7c88053035a054c00e8d53011a021c0d181a11bea37a421e815906b23fc2043c4290132000c385828301be10fc6fb81a50516377c8868de080bb10a400a805d008237ac0158be719821984344866501de018400182e71bea149c0a481591aa60a0c046819f0e15017601c8ce3020a041c02e402b8056011601c8ce3017600540298d27028a37d401c8ce3020e01046f58df1008a01b60728dec808b0f5421482e7090a1a4c38890388083005401c8ce3008a31e40ae8ded1be20104074817702ea35d46a981e517ce21dc40f866100a6349c3e181451be9014e08e8f90808b00541fb8546802b005463c80b30092021c0228deb07de030a022c0d502de021c1c8843b01c6354c0298df5034600e467181091be60114341869500d9035600a8c79016601240018f32810f005463c80b30092000c79980531bea37cc6f6847d016600e467180e31aa604240b781151bd637c404381228167014c06a8df480a710f401c8ce301c6354c084801518f237cc0018e6f1bd6) (ReplayFast.packedGroup 6 0x17a093c57f075e15fc02f80c11d3a021473a84db0a560ddc09385c88267336c56b8f38804b043449d802481fb15f481940f5821a01540018ee906e21b5c7538231079202fa06bc88100bd0156086857900a902ae6e68dc707aa374a02ac57f00063ba438480ab11ee180411180550266035c07a86ff1e02213207acee9000623dc05586010446015409980d70e1203f40a5917301e9035e19980d681fb3ba447b805522861b8c3ae80ab0736152202ac0ab1dd223dc111805511861c24094812f124203f40a0815b879a3c048cf41419dd2000c38481690213399c68d817481fb2b2c8c380850dfe11ec06480fd0f4e19d207acce719d20f8467240d79cce346c19440ab8e123ba40628a8680ab3ba402a8579150e15fc062870880ab15fc02a407b9846427a02ac07b00aa01ec01080831dd2153c01982350e120f3c8808f0109c60334272909f109a0f140558215021221aa02ac7090042020c02a407b80f6000c2a78709079a139427183c51dd239d45659187002a03d48b98acf06da0a9c448819304460c941328a1480f7153c38483cd00ab1ec406040058502013417d40038006188c2f187b91d123ba42bf810d00f6035c1e2847b09ba0154272879f02d614141e6815d000a20cc22d40d7821a08340ad84e309c2001c09d821519a101ee086820d0afe000c0ad8e8900f6138c27080070276085466d407b841a01ec40e8cf71b6e137469490f080f733dc8b990e48007000c31185ef1d123ba42bf817d02e6001c06b82c300f605043e888b0828327144e68141138d05ce77480030afe3a240be87b91e020854022815b10d229cc2968a1080070b34001852f0736056c3f440559cea01520a5c845117a0f941ef8dfa80ff0f341e780330471015623d807f06f5000e0ad87b91d123ba4001825f042a14b45508631059a2dfc76e40038006188c2f787b91d1201545018a09137227cc0a0c4ef0afe479406b88d5037e0ccc0a0405580061ee47448ee900aa211c5438aa1152e286410682f9153e44f43ab8e4f0d3a18d202ac00302b61ee410692090dc61d7489e80551152293c17c8b5e80ab1ee4744894f041a056c8fd87a924121b9439886e30eba44f40a590d300061ee431186350b860ccc06b8215146205cc02a414b8006188c2f287b91d122d1451e8b430dde1de40a584dd09be2c4435c899482e7137468b40ad8afe0eba002c00500a736e411e8c08800713840018007a3ca0b0c029400382e6138c09d82150afe056c3dc8ee9075e001c0bf8003015a14ac26d925f11c1001e14380071192027447640038c4645640b9815b0bc2000c2e3852b0b2a0dd40de843d0c6d000e001810c82ff032c1638237022905ce2bf8e75010a07641bd415b82e6056c3dc857f11be031448c417da0de23441bd4175854e0ca20b9c15b0f723ba40868223000205761538d2b06e5056e2bf87b91dd2056c27088fb11fa23dc1f4805e82b73ba40ae857f14d21ee453d8a7507d22494271815b12e505762bf8ee9075e23dc2bf87b91dd205744e48a71028708340a1415d825e05744b884e30a5e161c537415d89220e94719415b9dd204bc47a40ef9dd215e41618a9d01de3c8c3d941598a021afa092c125093a05648e0864b003318345aa8353161643340db80190c8104962708159126a18a430981251ee217442fa8921112e138c30a415989ba184c26d812482a71adc06f8641053a1722069c7b312f602fc25187390e0e11d4069412d825a2304120823f199905362b1902d0769052614f8764828f1e843da4145859a3b7c19c91cd04760bb2070cc1d22e603820a1c3a30a9a1d8437382dd0bb6175c7de413f874e15343b086e705ba175c48f41398eba4352099c2cd1f36450a080c6250639021e2978813041a4522037c05f00de138c27084db074622e447388e9162a1cbc3ae868f0af223b2029c52900a501be27084e3021a01bc0438e75041a0ebc02f83a30af204043108db10a3a0cd41e6410180be0ebc34880c0810f017c10683af074604ec0438cf119a618845678d05175a0f9c68140878af2017c106806f075e0e8c14685490eae1d8472786e705ba136c00a82cb0ba2021c0298133114e0c54080806106660d4c79c85351dc104ce34881f0810f187431082290a3901be02f8139021a083426d82c3074604fc09988cb118a44f429b80870ebe13a4246873100a601ba09fc0c5017a23d209cd14505f104ce0978123841a0b8c0d9817d0dc9017e090805f06090486106810c823b2eac086411591620432087c16b12cd0436086810f11ae0454471849311b10456087852111ae15e446f891f07fa18a445b84df11b5043e08784e50416238a086c115021a047445b810f8afe15e4087411d822a15e42bf84e30a89045647190a9040a005c27288d70a421362086c77b11c615e446f810d08621a3c2eb9170821f13842a2410d8afe2352085c96513921dbc4f34109843e219a082c4ff03dd0406179863a81eb39d4777808481e7138c16d82a3214d03c6694816c81df345473385a081db0a9c00040e988e60eba072c85717b1038e60f831081c333d43108d1281ab083415983090d8103161d1820d16f2204a05dc20b0c99014615e8432804f129c25580bb129224dc013806312a1009e02884ab0176129c013862509362552013c051095602ec25389371292))))) (q (q (q (ReplayFast.packedGroup 6 0x425c354896c80af003402b80770fda02440f687e71cd215fc3fb40778c4a136c048808b0f021c6c21083a709ba249202bc0750c4a003402b880509b601dc45540578c4a015c006808d0116136c26e880102f6249202bc00d0c4a1fb404880770ffa13bc4bc805680ef42ec84b40758c4a003403c808d01161fd426e817b10a100363f680790122138c26f800d1136139443a841f0afe2192006c075011a024431484e5001a47e441d400d801a13943148077105601f440c40778c52023404891f880eb137c00683a90c120b4405184e500ea01fc8c6807680ff003403f8091011608542458c7080ff062405182d105ca02c405c808d01220cac03f87171abe0bd47c68f231aaa35444118bd080ff01d41688609231a139426f800d0752028c03bc59308ba177a03ac07705a2182426f800d02c62d542828163011a024403a8791127635a203ac163003a03348cc807480ef00341d480a304b602243c1865900ee04a40468091030a3e147918d5917a23544120807e811300341d480a304b60b4430484df011246342c985df023604d422e40a3801a0854168800d065e022c0478189091631b201cc0fb007101fe045808f0d9e203202bc5790fcd003626f80a300fe0034302922724561e4412b81110646163a006c07f00ae137c051808b011e02dc07a800d0212163c6428323022e3d643c886f10c121cf208bc0a30116023c8cc8c8118ba145c3f14109864a095c0c991991eb103d605184df00fe02dc73f808b00ae04440fe84131eb213941cb843f233204242ef8193022e0c9c23386070fce399c49d80f4822f022c0478c87190a18bc63e4111840634b48c088dc816f0234045808f24be303412b8c4a80ff028c04584df0122023c63f8717064a095c0b08a8900fe466463280b70cbe328a05bc08d0122022c0478ca10a2e226c2ba88aa80ff028c04580910e2e023c63f8325192e058426f80890a16328c27284f90212060c6458c6506c2214c276885480af028c02b8077830e1c5a02bc4df014601dc02b841309ca483202bc203080e015c03f40779eb2080c03b908081470624088862d0146097c05880b701120234048808f09be031c915818f1aae352c1398d590da20d5c19f8d648223062427284df02120234048808b0222226c852892482230244045811123c621d2088c08d0122022c85c84ed0e861d1438d876b0f5a108484d83a710a221f46c690bd05a220ea084c89d011a024445291f9110503d663d8ca70aaa327a052c209103101e603c80a5000612a43eb8003091a03d427187c081eb03bc3528ecd0e5a04bc7aa40ef811a022c85940eb8116023c09540a5814a01e4270887f09b6201c04680910116227c84787470d5242ca052c4e300f301e43f680030fbe02943eb84ab00be02f43e280c50f950296048808d0006123472d40798fc601e426f87c080f313743eb808d011604bc85986a50e5a434c3ed4051811a022c0bd4047849e0144052807901d6317c531878701de011c0888a1e808f1cfc24e820b049e044426f8047156503be05280eb02222492023ca29008e3992075c051049e2422028c051014b13941054051893a082c62f824d05c207ec1d38205014a18a402884df145901462e584df00a2224a052d247092d014612b8bd50406063465f82ad01f6029416c8b2700a20ccc50d404782ae100402340e19066017a056c86902d208ec11e87b30e9625ea03bc0330a7e01da03fc21903f201de12a807680f70ef42b683e3114501de2cb86550b3500968c389630101004e7098e2506c2360a007c1b10025000e2bc857f1dd2000c791800f00fe0d7c5658083159e2ecc1e2805f003e08d44488025153a122c6e3841d18e5009674e8e751e4601c40708ca51ba638846c981771e8d000e00780ad0afe000c10a833500f60502001c0030c3e01fc00783c5021a03bc02f8773018217a468d9031079a05943d283cf0df61ecc01980310042483406680db06d643fc1ce8831041a04ca007c4e5001e009402acf23009a3f6c17d4025801e009401fc05b066a15fc1d940258afe000c02f800f0f3e11ec2f585790ee5003e09384dd00fe043402a8ee906be052c012893b01ea3db44468077041a348c6ec8dc91ae22f940758199007e0f940078dd481eb137449d847b24c208346918dd91b9212046e78e7f1ba2105c6ea40d787ea2eca03bc00303aa05ac02a8ee91eda01fc08683710dae3a9c07a82310afa0f4405f4025800601dc1b58025075a035c09b8119022e0caa06bc8851dd2000c03b810906e2043401283ad1c1a015426e814b0af201fc06b872502ae24ec1cd81730e8205d440986e30eba130c2a4893c82eb01fc02a8ee9239623ea0b9cecd0eb6204c2a488fc81af233c46288c91176189424440258af23ba403b8109110a052c09384dd1e0201fc08680551dd2009449d805f01ae12544a283bf04463812084cd2b1ee615f4624407780ee15e47748109000501de03b88850296049c26e807f021a01543d98121017e0fb449d805f17ca0f9c6ea40779dd201da0a5c1270c0a442a093c07f09ba3aac2848505238601fc26e800323be141207ec0fd205901fe27084e30af204ec2bf810d00aa3ba40938bb31d260f3c03f8f01079a03340108f330296017c42682231b7e23820a5c28d00be23f449382cd0742124489c41418182) (ReplayFast.packedGroup 6 0x3fc07240998c0a18840a980ff10d10236316805d07a62082004c0510c5a2634004805d011a08542bc808907a6208446d890b125e0acc1df8da4811b014447440098af20224028862d00ba2b24523820f042a27f406a82b300121772044c60501120cea045c7a1069a3e8a031c6210a39014631680510116018c046805c8123074418a408d8af20f4c4108621002a1384054408b80a2001e044800680a31814045836300a1022e3d0808b00a3018c0288314811702248f2406381160d5c316805d0af20f4c04580c72456018c38180010f4203247f5903109fe06dc04684e5010a147425c810f2106234c328879480c715e41ad806281173a24316857900ba0f4c04585ad225a04c41da84f9058a40c4913808d08e6021428e408ba456022c046c62d00ba0f4c1d78579104214748c3841a811718b402e857907a63a2425484e51042077c04582c5011a1474047d187159e0a02046c3d30fca043c442816d08f212e437e81711189022e1e980850a3a1f94087908302da21b446240898c42000a03dc4b1000643d203bc4a9000501d6001927480bb250c03a80a700f615fc2bd807712a644b42bd857f026201dc02e83471fdd01de3c7811300ed01ee4a18075014e15fc5ac9221140101e65a88ad3159901de4a68a01062e00ec549407580ea01dc127860d069216dc13784b500f20b0c375806080f3317c4da9221149101de067824e80eb0b3c03a8613063e162a03ac0c7093901ae078907080c71814321830b0c1e25d202bc60500721834127405186a643341a88a8880730144020801100710146020892b129200444a886270efe1cb418089368083138449584e3119a00444a880c3070900460088911006e2404028894d100601040864051920215ec08680c500bd0046008805712a214c4028894100d61d6c27291bf1255004602889410c5223343bf872d00222174270892a8023004402bc051128218a402b887303da0914478862b0da609ac4714057929a01444a0806b0eb6265c086405189ba24ac1d382df09be1932008c9510072004449540399292254403189368023030c934400d8022317c0064011801a00443c386170bea20b401c8057073e0034008878700a100e60088787001a3da401c80110f0e0234425403980ae003400887872222057c3f34011807201d402b800d00220e7c028cf6b00ee185a008c05700f6081401c8bd50112003400b84df0122031c02882ad00f2167c272883b0022220a01cc07b00720224052882a81131c64045407b80ea1b7c684800c8073139401c40778bea226203ac00d00ea01dc10284e5002d01de170800c80eb1e2438c800d011601dc03a804680f3015c028835f04ae34b426f808880ef1c640458057001a01dc4418c5f073e20aa03bd1c1001901d626d806b10e9015e02b807b0f0e1c6403a808b10f901d62708057001a014445580750c361e1c351873f212e223c26f880480af003402b909a80eb049400640578ed21e2403c4051801a01d404c805700a2093c03b8f6b011e22d203ac07500a10266102820d041e003402b8f6b00a220940f9880c811b00342f8808c812300342fb85f5107d023e13784b5024a3bdc3f3408d8c2e003202bc0510f0e015c26e87670d46426c046408b8122022c851408d801a093c046808b02ce026440290b310f9015e0068057049e00dc86b9071068a09c469483770356060c0b64075806e093c0064057827a0032028c0510fea138c02b807500ee216203dc00d00f3049430d4077a27a0ee484d407590aa01443fa800d008e317c41482d10f1e137c853885f10a60ccc2434057841a2052028c16f0073082c006c7ed001a01e440a8051105215e43f380eb24f234d2006c00d00a21f1a006c7c5001a015c3e5400d841e1fb42bc8051042a1fb4304800d011a0244045808f0fce00e46368c71188e4494635807518ee1554637857f21a101d62c887d9043500e60288215001a01e4048808f0cae01dc03a8d9f224a36643e2803917bd01d6028800d0cae01d203bc57f0fd901d62a390d100f61f4a02bc2cd0116023c159820901690146006809100ae014403b807501461ffc40087fd09d6399422987411d9a00643f9923d1cf608142df88048147015c3ef80790f9e014403b87ed0fc602340489097038a1a843538ed30e0242b4262407789c201d6046809100ee1a943508ecd1da601d43f680510c0a015c00687ff10ea04bc8a1884108d22d5486682c11af60aa40da4077801a1f0407787d680eb423c263845310dd01463f8807500a2015c046889b012201dc264888880ef015c44e8e7680a301dc02b889d00a213843eb40898c2214f203ac057113a003404680910112202403a87fe811301e402b808d0122022c04488a510be07140bc84531131022602b889d0112425c3548057113a18aa044c05700f20234048885300eb39dc85c405780f2023404580770112015c26e8851216604bc324405780ee01d43f68057011201e40468091212e071435286a71d9a1c0491e836906ca081415683331fd60a0426684cb1906352a02bc0570fe1022602b808900f2217c03b84db1166425c26e86a511061cb409790d31131022626d808900fe210a044c4dd00ee01e403f88351076425c09786a50e5a434c41f407f96aa13348664077801a1f0203ac4db0fc5015e03a807700ae)) (q (ReplayFast.packedGroup 6 0x1426f807300310016002805f0286005a002c00f000a022403a857f042a01bc03583170a5e2dfc90d4017800a003c00b808900d60c5c10a8b7f00e1005e023800f000a01d4039857f00be01844ac89ad002e271a030c05f0a5e23bc03c4047801e001403a806f0afe26e44e4882f00bd00de02f821503be2b2c07280430971003e03f80750b02433416883530a8601fc3c780050b6e183403a8821001e188413d832b1af6065200bc3a3013a024a007c05f0b02003c041801f002e3f94059400f842a122c4344005800a01cc24d4005800a181401c400580c201d42308237229601cc04584e7093e022400780370c82190c2e38503099a037c1968005020609d418a8114806f01cc04584e7093e11848a5807506ae00e406f84f90afe001402f8821075e01f2007c0730116139c24f807508c2452c0ac827d001e00e402382690afe0cd477e882100be018c054400f80e6022c273849f22960564044846100ea1904321800f1906001414083351dfa00e41e8807d006d022e03984dd0072025c0458362812f018401c857f00be01d44108099058a025c042807c8133018404c8038813f11bc1c69060813315fc047805f00ea208403e809781d243d2048cd830c42364203fc57f007101f603180c080f326cc4db83e9137101d62bc803880e7006c01c400581ee0012038c11d014501be08e894c80d7047482b4039823a00e2030c60d06a63fcc1a886ed05a20cac6bd807f05aa05b202bc4dd0011011e0d785010bcd01062568002807f137c00440299c6a38bc25e8d5a803700a42918029095a12a41d78029076a12b402f84a90036085431081650a3a01c48b980c509c625f4030402980ea00a401f800b07120fb40a6403f8052074401f84e11fd2053a01fc01b06a63b5c2e38feb005222140e8803f0a220434271805709c239bc057813b0c26040c02080ad008d015e1a985251fd5010676b923b0aca183c1179178805315fc014857910420172014c0d7005215fc74e402989c614ac02b84db008200a427e801b155a3a2400180910c0a15fc0a9917301fe01ac2e4863d06a9010600d8957007e010401b406b8be600da02bc57f1d12000c0488b0f09c6006c556803f00be45cc2f98957008302ac0208dc507ae372a020c3db07c2370a01fc215003700fc00d833501fa02d41da403f80ae006c020803f00bb03041ff805e80af006c26d8605009a138429c82188083006c2568acf003612b40208821054202c2020c4a9095a017c1d780628037010416280410c0a015c0018e89012215e42bf8b3d09f200b437d805f003602040604057808218142918643167a32fc0a4835701bd010614080571d12000c13c8097012201ac02e84fd008101ae04b827900ae15e40018e8901f201ac892860506220c52035c1050a55017606f854b24cd015e27084e30a460ed45a98579095a017c09d8c9909b618142dd862100e622c445b4047817e034c096812f1185010604d83b4802f007c01085408023147402f4009801213940088017124500460638010802f0e9c09080168023002402089430072139400840418072010400484e3008d010601c862d0131005e3128e9a8013082c00b80410012250c312857f014a01ba01ec3a500bd005e00b80c3128500de2bf805e802f002400b803704162b3201bc03704162d4201bc20b133e005c01e91c716b201e415685c1133e005c7d583330eda1d3c31586e70d5214c40e28037048a0c4c79d8057128645fc31781d30a3e055c20c909480af18b4376805d0862253201ec20b007a292c02b849b1285015e4cf80571526120c59b405785a20d9c59b403d8416267c00b803d14ee01e201ec20f0bae241416e82130dc604e44a6403786520cb41658157013e0b7200bc0370b0601ac03e80cf007200f43c386df002e081416e82cb21ae07d4561825c806f01ac067803900fa015c4a180370cba2922035c07d20e2033c01c8017163606ac03540cf817a01f2062cba901ae221435a407d8416033c549807d1142280493d82f916b101f60678a4b1526280403e862d018a017203ec90500f9033e06180c78012250a061c101021902e61f0805e816f0e8c02f40b588864082058c3350791028e86389ca810f18846d840738c42059423c4061874636c2015d155000500460158011008d00ae4bb801189c6005c10a802b1cc200ac2db8011167a074426d84f90b9216cc00b911b06a60182015c011093a427489685ad020a18fa008c02b00e6181400840738c0a183424e8038805700ac271820a805700ac30680468057028c043860513d627dc01586050c1625342978072810f181430580871299028e302860b129a14bc015860d14fe01cc545402b8c1a011c302891b0c1a02c4051860b129a02d401581130076254c18b40b58c4e181448d820d243902c64928605167e113c3068a9b0c16253425083d30c5a241c058862900ba18143068a9b124a137c47587148163085c5024089811200e402bc3472422184c02b80b10c820c6c01b90d705a2126407182531fc902c602b829a814f1fac5e940a5841e0c12051c1ff1515026601e87870eda47043148942807b00f430b85f51ed62eac4fc403d8c361e3c092400d801a00f2046c00d0ef901460068f0e8013014410a8579131a0024316808900a203445638ac500ba1814046809902a6) (ReplayFast.packedGroup 6 0x4ec0098cef00e602dc06983cf0035004e005807709c604ec05b8073002602945d4803d00e6002c03b84e3002604ec05b80a50037022400c40139e7236fc19c80d0801b388c02f8e24801701d400c807f0016004c016801b006a017400680c1008a031c19c8015052a0ebc7118e3301a601ec1e78e2c806b006403f8013001600b4106801a805b19f489a8eff1586013401c8034803736dc03d80b91b663c046d8401380fe004a00bc0c501ad004e03a804f0032005c03180ff1d5e01ec05c8012802f005c33e804d0072086200bd1870501003603f8017001a023c0588062802f006403a800d017201ec00580ff1d5e004e04088871c59003600680b1011d003603f80c1002601e4086808f001a17940598aa124f62da400b82b301be296200bc07f011e17840608013021a02cc550927b16d219ec01688130dc61b0c1068e17002e090a009c10d0026006c06e80cb021a01fc016808f016608d468a8c49003e020402189468037006c11b805d8166023a00dc10d00270004111805d0182043403f808f001a02cc5468087003608342e48165013636cc05d8df90025017603f805c801b003400c806700f602e404780b3018238b401680d300c1019e442804f80ea0172006c075018201fc04780b300c6385c2e48165056a006471e84290016019c02f8e331d0a013c4688039017a08646c38e290cd20032031c07f0032002c07f8eaf010238cc010805f0dd101760058018808f08d411b80330e25002e023805d0016023471e404780c602e40238bfe80c738cc0358c0680c301ec7168443088238d456e85131295017603d8071180d010e0218c0100c638b2021c06100de2ffa01cc01f01060054066803300ea0f2c91b805c8007000c0214037800600da007c00f0071037e00180f281b3000c3cd40d780061c7206ac5cf0071034e001861081a3000c40840cf897e00e2063c0031a910316001875281833a2401c40bf80062b1205ec0030f3902ee0018d8a816f12b401c40b58c3a00e2059c609007102c63038038815f000c56840ad8006077a055c003121d02a600188f28147000c4e840918c4200e2047c6230071022e0018a64810f000c533407980062b6203bc4a9007101060018908803300e42bf80191c8601dc0208e3a80ef01d403b86ff180901de03a80191c86018c7808e30808301bc0308c05159638c200cc0411c6200642da4041875e00660018039008233d4254807500ee38ec2398057002201e48c38019192636140bb84e500061d4400d88c880f300940514041871e38c42da8039021a01048b9861d08da01dc2b58839103501de01c84a92062208447f8e4480830e3c8b98010805700e4246862101221d6403c8d80802f01bc7094007800a24b2001c0390006188401c80770006005c0039154802f00e42bf8039011600ac00b808f00ee04ec03a8003091a02945d4803d19e6021c00d810a805700e400b802b089e01d4002808f0006123402084650e521ccc72787350dce02f40ae80010f2a1eec89d88fd120623ec2e184ef0aaa376a020c039002e113c0478077027601d402080a5175200f467980870036232405e88eb11f900ae01c8017011e01dc09d8075124e00ac02080a500362ea4679803d801633c40358cf4805700e403b802a802f005c03b8920802f00e42bf8039002e01dc00184b1000e00f2052cacb010a020c6788cf5019a008402f83cb19e5005e002808f00ee005c01c8003091a01dc45b9232813f36c45ec806b1b6900f601e812281330f2c0084053812a04340128052811f00e403f80770006138c2584089975201c467940778072000c2398039000612ac04c803900ae15e4001862109ca12ac03b8005012a004474983cf079a036c018880f0111022e05e803880b70f3400840599e02388c0358e26804b0094517894a804b13c4012404b97fa36bc1208e10805b00e42bc83ce804b13b44984015807215fc00a80570c52022a00ac02500720164238802d002a0172016c57902b500962378c490096086402d87e5005a11bc0258c49006a0e2401280e080b700e4624861f0fa215e404f4059807201fc23d84e500960164303805b1d0e023a02dc05d02d60f3202cc07f08f645cc02e80591d3e08a202cc47b009613942f4883c809700e42bf80390042016c23d804b00b215e41e6405b807215e402d804f003e029404fc0390006188c18a82d109ca24e404f40a58072181c30f8f0101c1016602c805c8147025472240a1816e331204ec0d91dd502260448029805201ac43c40998006188474e8bb506f5025e044887900e238fc6ae84bd1c71024e0498bff00e238b2049c05f00d63002034c08719e1002669685af242207a427c86f104ae0ca416c832d00d20324050880f00120b5a021cd49150218c4022804308ad02360238c008117122c182408981123902043cba900f233ca003c4e30116023400384e3011602ec001897d042a02ec1d780b7010d023602080ba811701dc01c40899c8a12f46b0405f87aa017a03ec44900bd01ee1ed805e80f30f6402f407187ba017a037c3df00bd01ae1f1805e80c70f9402f406187ae017a023c3e700bd006e1df805e8013102c0044007800e00e200cc01b028d005e09d8860801f17746d98cd11a4235ac6dc8435020e12140464005807215fc302800500e6003c272807a801f))) (q (q (ReplayFast.packedGroup 4 0x16a001c0030f62000c004800d1162006400580b50b8e03640008011001e02fc1e6803f206243441c9809f047a21e41938e54801f40c486883cb072a00fc2ca883109f20584014400d846e08d406e803318920262004c00300aa001400580191e463c5475a801f004208d403f91b10196032406680bd102e0f2c01a80451b66017c6d840038026002c00d8027015a01d40048bb3230e45cc73a80851e2a2b3c041805701ce032c06480cd003a00644078571000a08dc4368337017a00043df800d00ca01f48b28023052608ec001825f00a1002600d8075001e032c11b80010192004c05680050dc202f40128039021a08541628009014e01243c98017044d00960058027019a0f3c23b8010801f01d4005801b004e003c0b5847700b5003e00280750036002c0138013015a043400780010f2a00e419a83cd00ae11cc8058025012a01a40158177192900e600d800f0002004c002805300ad003e0058013015a04340028075091a011c69582371a2a0a0c04e820d001d00d6000800b001a0ba4338841d019d006e03f8013003500b61538d2b1a2a012a00dc4b10015004e03a8013001602dc039801b0dfe0f3c069805917f9006e005807709c6006c6df828d002602dc0368e2501da088c45b401b801601dc271813b016e0294005807709c6) (ReplayFast.packedGroup 3 0x196c04b4003800202cc00e80028013000405980850106032c00f801d0466000e1688a8e800301fc0008075000600040058151003203a40494003879a0f3c01880db02a9000603a80010152043400b80aa80030434001800b004e00240068001124d0036005802711e90026006893311ee0006004800100410036006800f028a0082007c00f0c4a002c227848d245900360098009001a006c011810d11f600044a24023815e028c00b808a8037043400d88fa801b0024006810d0043003c00dc005129e005e401803a801f0014481400d89de0104499810d11ee00061118339005a0002001c10d0012000c19a800b0592)) (q (ReplayFast.packedGroup 2 0xc00580b700ea02cc1688228800701d403f80010012002c25880b3001a000c017803305a60f34547801108d60652006c00b0962002406e83cf08e60042001c001016608cc8f380010466000c186800b096200240598d8f001a00c408f82d5079a42f42728037002100366c7814f1f2a036c02b83cf0022) (q (ReplayFast.packedGroup 1 0x1400080c3129d00060018001000e0434106813e8003000400a400380fe1894050400181220034000800301aa01d400580b700120ebc008400d8002) (ReplayFast.packedGroup 0 0xea)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29918 : (runProg 6 (evenMask 217) (s29918,get4 s29918 0) p29918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h50 h64 h76 h84 h90 h93 h102 h104 h107 h110 h114 h116 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u46 := (R u110 Z2348 110)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u54 := (R u62 (R u50 (R u38 Z2789 38) 50) 62)
  have u58 := (R u62 (R u57 (R u50 Z2970 50) 57) 62)
  have good : Claims4 f s29918 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4095,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),(R Z5170 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z6841 u28 28),Z1871,Z1871⟩,⟨(R u57 Z3033 57),(R Z7613 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z190 u84 84),Z4584,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5472,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2198,(R Z6977 u104 104),Z2198,Z2198⟩,Z3390⟩,⟨⟨(R u71 Z368 71),(R (R Z4811 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1384,Z5689,Z1384,Z1384⟩,⟨Z2441,Z7146,Z2441,Z2441⟩,Z3618⟩,⟨⟨Z680,Z4995,Z680,Z680⟩,⟨(R u1 Z1666 1),(R Z6411 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),(R Z7445 u28 28),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,Z3841⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4176 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,Z5239,Z924,Z924⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z6878,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨(R u116 Z3117 116),(R Z7723 u104 104),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z285,Z4644,Z285,Z285⟩,⟨(R u71 Z1167 71),Z5502,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2259,(R Z7022 u104 104),Z2259,Z2259⟩,Z3451⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4859 u12 12) u76 76) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1484 93),Z5772,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2479 u64 64),(R Z7205 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3691⟩,⟨⟨(R u7 Z719 7),Z5037,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u38 Z1723 38),Z6733,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2836,Z7508,Z2836,Z2836⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4339,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R Z5283 u107 107),Z982,Z982⟩,⟨(R u71 Z2021 71),Z6898,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7754 u28 28) u104 104),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4741 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1222,(R Z5618 u107 107),Z1222,Z1222⟩,⟨(R Z2316 u46 46),Z7069,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3509⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4881 u12 12) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1578,(R Z5801 u107 107),Z1578,Z1578⟩,⟨(R Z2556 u114 114),Z7293,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3737⟩,⟨⟨Z762,(R Z5089 u84 84),Z762,Z762⟩,⟨Z1787,(R Z6754 u28 28),Z1787,Z1787⟩,⟨Z2866,Z7536,Z2866,Z2866⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4474,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,Z5433,Z1077,Z1077⟩,⟨Z2151,Z6938,Z2151,Z2151⟩,⟨Z3351,Z7827,Z3351,Z3351⟩⟩,⟨⟨Z334,(R (R (R Z4764 u12 12) u76 76) u84 84),Z334,Z334⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5664,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7096,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3566⟩,⟨⟨(R u93 Z628 93),(R Z4913 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1614,Z5846,Z1614,Z1614⟩,⟨(R u116 Z2644 116),(R (R Z7357 u28 28) u104 104),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3783⟩,⟨⟨Z808,(R (R Z5148 u84 84) u107 107),Z808,Z808⟩,⟨Z1829,(R Z6801 u104 104),Z1829,Z1829⟩,⟨(R u121 Z2955 121),(R Z7578 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4119,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z875 26),(R Z5186 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1911,(R Z6845 u28 28),Z1911,Z1911⟩,⟨(R u121 Z3048 121),Z7627,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z194,(R Z4595 u107 107),Z194,Z194⟩,⟨(R u7 Z1137 7),(R Z5477 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2210,(R Z6982 u28 28),Z2210,Z2210⟩,Z3422⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,Z5703,Z1389,Z1389⟩,⟨(R Z2450 u107 107),Z7151,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3644⟩,⟨⟨(R u110 Z687 110),Z5014,(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R u65 Z1689 65),Z6615,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2741 u54 54),(R Z7450 u28 28),(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4203,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,Z5257,Z940,Z940⟩,⟨(R u7 Z1984 7),Z6886,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7737 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z295 u102 102),Z4656,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1174 71),Z5590,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2280,Z7045,Z2280,Z2280⟩,Z3458⟩,⟨⟨Z440,(R (R Z4864 u12 12) u76 76),Z440,Z440⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5782,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u110 Z2493 110),Z7220,(R u110 Z2493 110),(R u110 Z2493 110)⟩,Z3707⟩,⟨⟨(R u7 Z725 7),Z5052,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u50 Z1732 50),(R Z6738 u28 28),(R u50 Z1732 50),(R u50 Z1732 50)⟩,⟨Z2851,(R Z7517 u104 104),Z2851,Z2851⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4366,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,Z5288,Z1046,Z1046⟩,⟨Z2035,Z6919,Z2035,Z2035⟩,⟨Z3318,Z7769,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4746 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1229 u84 84),Z5627,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2321,(R Z7077 u104 104),Z2321,Z2321⟩,Z3521⟩,⟨⟨(R Z518 u12 12),(R (R Z4887 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1586,(R Z5813 u107 107),Z1586,Z1586⟩,⟨(R (R (R u50 Z2584 50) u52 52) u58 58),Z7300,(R (R (R u50 Z2584 50) u52 52) u58 58),(R (R (R u50 Z2584 50) u52 52) u58 58)⟩,Z3753⟩,⟨⟨(R Z779 u12 12),(R Z5097 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1813 u107 107),Z6760,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7543,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,(R (R Z3990 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4486,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1097 u30 30),Z5444,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6942,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3357⟩,⟨⟨(R u7 Z338 7),(R (R Z4776 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R Z5672 u107 107),Z1358,Z1358⟩,⟨Z2401,Z7103,Z2401,Z2401⟩,Z3572⟩,⟨⟨(R u93 Z641 93),(R Z4919 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5865,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2648 116),Z7385,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3805⟩,⟨⟨(R u1 Z814 1),(R Z5153 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1839 u52 52),Z6810,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2962 121),(R Z7588 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4034 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4131 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u50 (R u26 Z884 26) 50),Z5210,(R u50 (R u26 Z884 26) 50),(R u50 (R u26 Z884 26) 50)⟩,⟨(R Z1921 u102 102),(R Z6858 u104 104),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z3069 u107 107),(R Z7688 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z5484,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2244,(R Z6995 u28 28),Z2244,Z2244⟩,Z3428⟩,⟨⟨(R u1 Z401 1),(R (R Z4836 u12 12) u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1393,(R Z5756 u107 107),Z1393,Z1393⟩,⟨Z2454,(R Z7158 u104 104),Z2454,Z2454⟩,Z3651⟩,⟨⟨(R u110 Z696 110),Z5020,(R u110 Z696 110),(R u110 Z696 110)⟩,⟨(R u65 Z1698 65),Z6699,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2761,Z7470,Z2761,Z2761⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4239,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),Z5272,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),Z6890,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3232 u64 64),(R (R Z7743 u28 28) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z4670,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1187,(R Z5608 u107 107),Z1187,Z1187⟩,⟨(R (R Z2290 u76 76) u107 107),Z7054,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3472⟩,⟨⟨(R u26 Z460 26),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5789 u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u57 (R u50 Z2512 50) 57),(R Z7253 u28 28),(R u57 (R u50 Z2512 50) 57),(R u57 (R u50 Z2512 50) 57)⟩,Z3713⟩,⟨⟨(R u71 Z740 71),(R Z5063 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1760 u102 102),Z6742,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 Z2855 120),(R Z7523 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4431,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1053,Z5294,Z1053,Z1053⟩,⟨(R u57 Z2089 57),Z6925,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3323,(R Z7798 u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5633,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u110 Z2330 110),(R Z7085 u28 28),(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3531⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4899 u12 12) u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u93 Z1591 93),Z5821,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2625,Z7314,Z2625,Z2625⟩,Z3760⟩,⟨⟨Z787,(R Z5120 u84 84),Z787,Z787⟩,⟨(R Z1817 u107 107),Z6773,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2941 57),Z7554,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4556 u107 107),Z141,Z141⟩,⟨Z1103,Z5449,Z1103,Z1103⟩,⟨(R u110 Z2169 110),Z6953,(R u110 Z2169 110),(R u110 Z2169 110)⟩,Z3375⟩,⟨⟨(R u7 Z342 7),(R (R Z4782 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),(R Z5678 u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2413,(R Z7129 u28 28),Z2413,Z2413⟩,Z3609⟩,⟨⟨Z653,Z4954,Z653,Z653⟩,⟨Z1649,Z6031,Z1649,Z1649⟩,⟨Z2656,Z7408,Z2656,Z2656⟩,Z3822⟩,⟨⟨(R u1 Z827 1),(R (R Z5158 u84 84) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u116 Z1852 116),Z6814,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z3019 57),(R (R Z7592 u28 28) u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4047 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4151 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z5217,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u38 Z1928 38),Z6865,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7694 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4619 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z5490,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2250,Z7009,Z2250,Z2250⟩,Z3445⟩,⟨⟨(R u65 Z421 65),(R (R Z4844 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5764,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2472,(R Z7178 u28 28),Z2472,Z2472⟩,Z3672⟩,⟨⟨(R u7 Z710 7),(R Z5027 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1704 65),Z6727,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7495,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4330,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R Z5277 u107 107),Z969,Z969⟩,⟨(R u7 Z1997 7),Z6894,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3255,(R Z7748 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4734 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1206 u56 56),Z5613,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2294 u76 76),Z7061,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3501⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4875 u12 12) u76 76) u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1560,(R Z5795 u107 107),Z1560,Z1560⟩,⟨(R u121 Z2544 121),(R Z7273 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3725⟩,⟨⟨(R u71 Z748 71),(R Z5068 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1764 u102 102) u114 114),Z6747,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2862,(R Z7528 u28 28),Z2862,Z2862⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4455,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1064 93),Z5306,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u121 Z2117 121),Z6932,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3333,(R Z7808 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5646,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2339,(R Z7090 u104 104),Z2339,Z2339⟩,Z3547⟩,⟨⟨(R Z620 u29 29),(R Z4906 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1597,Z5833,Z1597,Z1597⟩,⟨(R Z2635 u52 52),Z7347,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3776⟩,⟨⟨Z804,(R Z5130 u84 84),Z804,Z804⟩,⟨Z1822,(R Z6796 u28 28),Z1822,Z1822⟩,⟨(R u57 Z2945 57),Z7561,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4014 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨Z164,Z4564,Z164,Z164⟩,⟨(R (R Z1124 u94 94) u118 118),Z5466,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u110 Z2180 110),(R Z6961 u28 28),(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3384⟩,⟨⟨(R u71 Z362 71),(R (R Z4805 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1375,Z5683,Z1375,Z1375⟩,⟨Z2430,Z7137,Z2430,Z2430⟩,Z3613⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4987,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1657 u128 128),(R Z6151 u104 104),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7418 u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3830⟩,⟨⟨(R u65 Z847 65),(R (R Z5164 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1859,(R Z6834 u104 104),Z1859,Z1859⟩,⟨(R u57 Z3029 57),Z7602,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4102,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R Z5173 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1879 38),(R Z6842 u28 28),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z3034 57),Z7614,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4587,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1129,(R Z5473 u107 107),Z1129,Z1129⟩,⟨Z2204,Z6978,Z2204,Z2204⟩,Z3412⟩,⟨⟨(R Z386 u104 104),(R (R Z4812 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1386,Z5691,Z1386,Z1386⟩,⟨Z2443,(R Z7147 u104 104),Z2443,Z2443⟩,Z3619⟩,⟨⟨(R u110 Z682 110),Z4997,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R u1 Z1672 1),Z6419,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2719,(R Z7446 u28 28),Z2719,Z2719⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4182 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z5243,Z926,Z926⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z6880,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7733 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z287,Z4646,Z287,Z287⟩,⟨(R u71 Z1169 71),Z5504,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2263,Z7024,Z2263,Z2263⟩,Z3452⟩,⟨⟨(R u65 Z430 65),(R (R Z4860 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1485 93),Z5773,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u110 Z2481 110),Z7212,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3692⟩,⟨⟨(R u7 Z720 7),Z5038,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u50 (R u38 Z1724 38) 50),Z6734,(R u50 (R u38 Z1724 38) 50),(R u50 (R u38 Z1724 38) 50)⟩,⟨(R Z2848 u56 56),(R Z7512 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4343,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5284 u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2022 71),Z6900,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7759 u28 28) u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1223 120),(R Z5621 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2318 u46 46),(R Z7072 u28 28),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3512⟩,⟨⟨Z506,(R (R Z4882 u12 12) u76 76),Z506,Z506⟩,⟨(R Z1579 u29 29),(R Z5807 u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u50 Z2570 50),Z7294,(R u50 Z2570 50),(R u50 Z2570 50)⟩,Z3738⟩,⟨⟨Z768,(R Z5092 u84 84),Z768,Z768⟩,⟨Z1788,Z6756,Z1788,Z1788⟩,⟨Z2868,Z7539,Z2868,Z2868⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4478 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R Z5434 u107 107),Z1079,Z1079⟩,⟨(R (R Z2157 u46 46) u58 58),Z6939,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3352,(R Z7843 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5665,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u110 Z2390 110) 126),(R Z7097 u28 28),(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3568⟩,⟨⟨(R u93 Z631 93),(R Z4914 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5848,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2645 116),(R Z7359 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3789⟩,⟨⟨(R Z809 u76 76),(R Z5149 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1831,Z6802,Z1831,Z1831⟩,⟨(R u121 Z2956 121),Z7581,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4122 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u50 Z877 50),(R Z5188 u84 84),(R u50 Z877 50),(R u50 Z877 50)⟩,⟨Z1914,Z6849,Z1914,Z1914⟩,⟨(R u121 Z3055 121),Z7636,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4596 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5479 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2212,Z6986,Z2212,Z2212⟩,Z3424⟩,⟨⟨(R u1 Z395 1),(R (R Z4830 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1390,Z5704,Z1390,Z1390⟩,⟨Z2451,(R Z7153 u104 104),Z2451,Z2451⟩,Z3645⟩,⟨⟨Z689,Z5016,Z689,Z689⟩,⟨(R u65 Z1692 65),Z6639,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2744 u54 54),Z7454,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4215,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z942,(R Z5268 u107 107),Z942,Z942⟩,⟨(R u7 Z1986 7),Z6887,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R Z7738 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),Z4659,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1175 71),Z5593,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2282,(R Z7048 u104 104),Z2282,Z2282⟩,Z3469⟩,⟨⟨(R u26 Z446 26),(R (R Z4866 u12 12) u76 76),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5784,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2505 u104 104) u128 128),Z7241,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3708⟩,⟨⟨(R u71 Z733 71),Z5053,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1740,Z6739,Z1740,Z1740⟩,⟨(R u120 Z2852 120),Z7518,(R u120 Z2852 120),(R u120 Z2852 120)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4367,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1047 u29 29),Z5290,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u38 Z2041 38),Z6920,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3319,(R Z7777 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4747 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,Z5628,Z1235,Z1235⟩,⟨(R u110 Z2323 110),Z7078,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3524⟩,⟨⟨Z519,(R (R Z4888 u12 12) u76 76),Z519,Z519⟩,⟨Z1588,(R Z5816 u107 107),Z1588,Z1588⟩,⟨(R (R (R u50 Z2585 50) u54 54) u58 58),Z7301,(R (R (R u50 Z2585 50) u54 54) u58 58),(R (R (R u50 Z2585 50) u54 54) u58 58)⟩,Z3756⟩,⟨⟨(R Z780 u12 12),(R Z5100 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1814,Z6761,Z1814,Z1814⟩,⟨(R u57 Z2938 57),(R Z7547 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z3991 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4500,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5445 u107 107),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2164,Z6946,Z2164,Z2164⟩,Z3359⟩,⟨⟨(R u7 Z339 7),(R (R Z4777 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1361,(R Z5673 u107 107),Z1361,Z1361⟩,⟨Z2402,(R Z7118 u28 28),Z2402,Z2402⟩,Z3575⟩,⟨⟨(R u93 Z644 93),(R Z4920 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1637,Z5871,Z1637,Z1637⟩,⟨(R u116 Z2649 116),(R Z7401 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3806⟩,⟨⟨(R u1 Z817 1),(R Z5155 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1846,Z6811,Z1846,Z1846⟩,⟨(R u121 Z2963 121),(R Z7589 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4138 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5212,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1922 u102 102),Z6859,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3071,(R Z7690 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4616 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z5486,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2245,(R (R Z6996 u28 28) u104 104),Z2245,Z2245⟩,Z3430⟩,⟨⟨(R u1 Z402 1),(R (R Z4839 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1427,(R Z5757 u107 107),Z1427,Z1427⟩,⟨Z2459,(R Z7163 u104 104),Z2459,Z2459⟩,Z3658⟩,⟨⟨(R Z699 u94 94),(R Z5022 u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1700 65),Z6713,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2764,(R Z7479 u104 104),Z2764,Z2764⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4318,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),Z5273,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),(R Z6891 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3233 u64 64),(R Z7744 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4671,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,Z5609,Z1193,Z1193⟩,⟨(R (R Z2291 u76 76) u107 107),Z7055,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3475⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4871 u12 12) u76 76) u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1553,(R Z5791 u107 107),Z1553,Z1553⟩,⟨(R u57 (R u50 Z2515 50) 57),(R Z7254 u28 28),(R u57 (R u50 Z2515 50) 57),(R u57 (R u50 Z2515 50) 57)⟩,Z3715⟩,⟨⟨(R u71 Z742 71),(R (R Z5064 u84 84) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z6743 u104 104),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨(R u120 Z2856 120),(R Z7524 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4439,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1054 93),Z5296,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u57 Z2095 57),Z6926,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3325,Z7799,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),Z5634,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,Z7087,Z2332,Z2332⟩,Z3534⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4900 u12 12) u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u93 Z1592 93),Z5822,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2629,(R Z7322 u28 28),Z2629,Z2629⟩,Z3762⟩,⟨⟨Z794,(R Z5123 u84 84),Z794,Z794⟩,⟨Z1818,(R Z6783 u28 28),Z1818,Z1818⟩,⟨(R u57 Z2942 57),(R Z7557 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4003 u12 12) u76 76)⟩⟩,⟨⟨⟨Z160,Z4558,Z160,Z160⟩,⟨Z1105,Z5453,Z1105,Z1105⟩,⟨(R u110 Z2173 110),Z6955,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3376⟩,⟨⟨(R u7 Z343 7),(R (R Z4800 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1369,(R Z5679 u107 107),Z1369,Z1369⟩,⟨Z2423,(R Z7130 u28 28),Z2423,Z2423⟩,Z3610⟩,⟨⟨Z654,Z4956,Z654,Z654⟩,⟨(R (R Z1654 u94 94) u128 128),Z6051,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2658,Z7410,Z2658,Z2658⟩,Z3823⟩,⟨⟨(R u65 Z840 65),(R (R Z5160 u84 84) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1853,(R Z6829 u28 28),Z1853,Z1853⟩,⟨(R u57 Z3020 57),(R Z7593 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4154 u84 84) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z915 u90 90) u114 114),Z5218,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u38 Z1931 38),Z6866,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7698,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z247,Z4623,Z247,Z247⟩,⟨(R u71 Z1161 71),Z5492,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2253,(R Z7017 u104 104),Z2253,Z2253⟩,Z3446⟩,⟨⟨(R u65 Z422 65),(R (R Z4845 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5766,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7195,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3675⟩,⟨⟨(R u7 Z713 7),(R Z5028 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6728,Z1712,Z1712⟩,⟨(R (R Z2770 u118 118) u125 125),Z7497,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4331,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R Z5278 u107 107),Z971,Z971⟩,⟨(R u71 Z2016 71),Z6895,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3256,(R (R Z7749 u28 28) u104 104),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4736 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1207 u56 56),Z5615,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2295,(R Z7063 u104 104),Z2295,Z2295⟩,Z3503⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4876 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1563,(R Z5797 u107 107),Z1563,Z1563⟩,⟨(R u121 Z2548 121),Z7274,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3729⟩,⟨⟨(R u71 Z749 71),(R Z5069 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,Z6750,Z1765,Z1765⟩,⟨Z2863,(R Z7530 u28 28),Z2863,Z2863⟩,Z3943⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4462,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1067 93),Z5308,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u121 Z2119 121),Z6933,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,(R Z7809 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u26 Z1296 26),Z5648,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7091,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3550⟩,⟨⟨Z621,(R Z4908 u84 84),Z621,Z621⟩,⟨Z1598,Z5834,Z1598,Z1598⟩,⟨(R u116 Z2640 116),(R Z7354 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3778⟩,⟨⟨(R Z805 u76 76),(R Z5131 u84 84),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1823,Z6798,Z1823,Z1823⟩,⟨(R u57 Z2946 57),Z7563,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4015 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4570,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1125 u118 118),Z5468,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2186 u122 122),Z6968,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3385⟩,⟨⟨(R u71 Z363 71),(R (R Z4806 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1376,Z5685,Z1376,Z1376⟩,⟨Z2431,(R Z7140 u104 104),Z2431,Z2431⟩,Z3614⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4992,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1658 u94 94) u128 128),Z6155,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7427,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3833⟩,⟨⟨(R u65 Z849 65),(R Z5165 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 Z1860 116),Z6835,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u57 Z3030 57),Z7605,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4107,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z864,(R Z5176 u84 84),Z864,Z864⟩,⟨Z1897,(R (R Z6843 u28 28) u104 104),Z1897,Z1897⟩,⟨(R u121 Z3045 121),Z7615,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4590 u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z5474 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2207,Z6979,Z2207,Z2207⟩,Z3413⟩,⟨⟨Z387,(R (R Z4826 u12 12) u76 76),Z387,Z387⟩,⟨Z1387,Z5692,Z1387,Z1387⟩,⟨(R Z2448 u107 107),Z7148,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3620⟩,⟨⟨Z683,Z4998,Z683,Z683⟩,⟨(R u1 Z1674 1),Z6435,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2735,(R (R Z7448 u28 28) u104 104),Z2735,Z2735⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4187 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z935,(R Z5249 u107 107),Z935,Z935⟩,⟨Z1977,Z6884,Z1977,Z1977⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7734 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z290,Z4647,Z290,Z290⟩,⟨(R u71 Z1171 71),Z5505,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2264 u12 12),(R Z7027 u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3454⟩,⟨⟨(R u65 Z431 65),(R (R Z4861 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1487 93),Z5779,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u110 Z2484 110),Z7216,(R u110 Z2484 110),(R u110 Z2484 110)⟩,Z3694⟩,⟨⟨(R u7 Z722 7),Z5040,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u50 Z1726 50),Z6735,(R u50 Z1726 50),(R u50 Z1726 50)⟩,⟨(R Z2849 u56 56),Z7515,(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4350,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,Z5285,Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R Z6907 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7760 u28 28) u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4743 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u120 Z1224 120),(R Z5624 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2319 u46 46),Z7074,(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3517⟩,⟨⟨(R Z514 u12 12),(R (R Z4884 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u93 Z1580 93),(R Z5810 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R Z7297 u28 28),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2581 50) u52 52) u54 54) u58 58)⟩,Z3739⟩,⟨⟨Z774,(R (R Z5093 u84 84) u107 107),Z774,Z774⟩,⟨Z1790,Z6757,Z1790,Z1790⟩,⟨Z2877,(R Z7541 u104 104),Z2877,Z2877⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4483,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,Z5436,Z1082,Z1082⟩,⟨(R (R Z2159 u46 46) u58 58),Z6940,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3353⟩,⟨⟨(R u7 Z336 7),(R (R Z4772 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,Z5668,Z1341,Z1341⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7099,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3569⟩,⟨⟨Z632,(R Z4916 u84 84),Z632,Z632⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5849,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2646 116),Z7364,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3801⟩,⟨⟨(R Z810 u76 76),(R Z5150 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1833,Z6803,Z1833,Z1833⟩,⟨(R u121 Z2957 121),Z7582,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4123 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u50 (R u26 Z879 26) 50),(R Z5189 u84 84),(R u50 (R u26 Z879 26) 50),(R u50 (R u26 Z879 26) 50)⟩,⟨(R Z1919 u102 102),Z6852,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z3057 121),Z7639,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4602 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5480 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2242,Z6988,Z2242,Z2242⟩,Z3425⟩,⟨⟨(R u1 Z396 1),(R (R Z4831 u12 12) u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1391,(R Z5753 u107 107),Z1391,Z1391⟩,⟨(R Z2452 u107 107),Z7154,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3647⟩,⟨⟨(R u110 Z691 110),Z5017,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R u65 Z1694 65),Z6659,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2757,Z7461,Z2757,Z2757⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4219 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z943,Z5269,Z943,Z943⟩,⟨(R u7 Z1987 7),Z6888,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3211,(R Z7741 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R Z297 u102 102),Z4666,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1182,Z5594,Z1182,Z1182⟩,⟨Z2285,Z7049,Z2285,Z2285⟩,Z3470⟩,⟨⟨(R u26 Z450 26),(R (R Z4867 u12 12) u76 76),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5785,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2507,(R Z7249 u28 28),Z2507,Z2507⟩,Z3710⟩,⟨⟨(R u71 Z736 71),(R Z5058 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1753,Z6740,Z1753,Z1753⟩,⟨(R u120 Z2853 120),Z7519,(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4422,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1049 u29 29),Z5291,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2055 u56 56),(R Z6922 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3321,Z7779,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4749 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5630,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u110 Z2325 110),Z7082,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3525⟩,⟨⟨(R Z540 u76 76),(R (R Z4896 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1589,Z5818,Z1589,Z1589⟩,⟨(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R Z7302 u104 104),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2586 50) u52 52) u54 54) u58 58)⟩,Z3757⟩,⟨⟨Z782,(R Z5101 u84 84),Z782,Z782⟩,⟨(R Z1815 u107 107),Z6764,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u57 Z2939 57),Z7548,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z3998 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4554 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5446,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2166,Z6947,Z2166,Z2166⟩,Z3372⟩,⟨⟨(R u7 Z340 7),(R (R Z4779 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),(R Z5675 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2404,Z7124,Z2404,Z2404⟩,Z3579⟩,⟨⟨Z647,Z4927,Z647,Z647⟩,⟨Z1638,Z5959,Z1638,Z1638⟩,⟨Z2651,Z7402,Z2651,Z2651⟩,Z3818⟩,⟨⟨(R u1 Z823 1),(R Z5156 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u116 Z1847 116),Z6812,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7590 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4139 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z5213 u107 107),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1923,Z6860,Z1923,Z1923⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7692 u28 28) u104 104),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4617 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z5487,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2247,(R Z6998 u28 28),Z2247,Z2247⟩,Z3441⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4840 u12 12) u76 76) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5759 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2461,(R Z7166 u104 104),Z2461,Z2461⟩,Z3663⟩,⟨⟨Z705,(R Z5024 u107 107),Z705,Z705⟩,⟨(R u65 Z1701 65),Z6715,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7491 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4319,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z967 u84 84),Z5275,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),Z6892,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3234 u64 64),(R Z7745 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4719,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1203,Z5610,Z1203,Z1203⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7058 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3498⟩,⟨⟨Z484,(R (R (R Z4872 u12 12) u76 76) u107 107),Z484,Z484⟩,⟨Z1558,(R Z5792 u107 107),Z1558,Z1558⟩,⟨(R u57 (R u50 Z2516 50) 57),Z7265,(R u57 (R u50 Z2516 50) 57),(R u57 (R u50 Z2516 50) 57)⟩,Z3716⟩,⟨⟨(R u71 Z745 71),(R Z5065 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1762 u114 114),Z6744,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u120 Z2859 120),(R (R Z7526 u28 28) u104 104),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4443,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1056,Z5297,Z1056,Z1056⟩,⟨(R u57 Z2099 57),(R Z6927 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,Z7800,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),Z5636,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,Z7088,Z2334,Z2334⟩,Z3545⟩,⟨⟨(R Z545 u107 107),(R (R Z4903 u12 12) u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1594 93),Z5828,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2632,Z7326,Z2632,Z2632⟩,Z3763⟩,⟨⟨Z798,(R Z5128 u84 84),Z798,Z798⟩,⟨Z1819,Z6786,Z1819,Z1819⟩,⟨(R u57 Z2943 57),(R Z7558 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4559,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1108,(R Z5464 u107 107),Z1108,Z1108⟩,⟨(R u110 Z2175 110),Z6956,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3378⟩,⟨⟨(R u7 Z344 7),(R (R Z4803 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,Z5680,Z1372,Z1372⟩,⟨Z2425,(R (R Z7132 u28 28) u104 104),Z2425,Z2425⟩,Z3611⟩,⟨⟨Z657,Z4959,Z657,Z657⟩,⟨(R (R Z1655 u94 94) u128 128),Z6115,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2659,(R Z7413 u28 28),Z2659,Z2659⟩,Z3824⟩,⟨⟨(R u65 Z843 65),(R (R Z5161 u84 84) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1854 116),Z6832,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z3021 57),(R Z7594 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4162 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z5220,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u38 Z1937 38),(R Z6874 u104 104),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u116 Z3105 116),Z7705,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u38 Z267 38),Z4635,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z1163 71),Z5493,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2254,Z7018,Z2254,Z2254⟩,Z3447⟩,⟨⟨(R u65 Z424 65),(R (R Z4847 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5767,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R Z2477 u46 46) u64 64),Z7202,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3677⟩,⟨⟨(R u7 Z714 7),Z5032,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u38 Z1713 38),Z6731,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R Z2771 u125 125),Z7498,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4334 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,(R Z5280 u107 107),Z973,Z973⟩,⟨(R u71 Z2018 71),(R Z6896 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3257,(R Z7750 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4738 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u120 Z1212 120),Z5616,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2310,Z7064,Z2310,Z2310⟩,Z3505⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4878 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1574 u29 29),(R Z5798 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2550 121),(R Z7283 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3733⟩,⟨⟨(R u71 Z751 71),(R Z5071 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1770,Z6751,Z1770,Z1770⟩,⟨Z2864,(R Z7534 u104 104),Z2864,Z2864⟩,Z3947⟩⟩,⟨⟨⟨Z87,Z4466,Z87,Z87⟩,⟨Z1072,Z5309,Z1072,Z1072⟩,⟨(R Z2131 u107 107),Z6934,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3339,(R Z7823 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5649,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7092,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3563⟩,⟨⟨(R Z623 u29 29),(R Z4909 u84 84),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1604,Z5837,Z1604,Z1604⟩,⟨(R u116 Z2642 116),(R Z7355 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3780⟩,⟨⟨(R Z806 u76 76),(R Z5133 u84 84),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1825,Z6799,Z1825,Z1825⟩,⟨(R u57 Z2947 57),Z7565,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4575,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5469,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2194,Z6973,Z2194,Z2194⟩,Z3386⟩,⟨⟨(R u71 Z365 71),(R (R Z4808 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1379,Z5686,Z1379,Z1379⟩,⟨Z2435,Z7141,Z2435,Z2435⟩,Z3615⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4993 u107 107),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1659,Z6279,Z1659,Z1659⟩,⟨(R u116 Z2700 116),(R Z7434 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3837⟩,⟨⟨(R u65 Z851 65),(R Z5167 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1864 116),(R Z6839 u28 28),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u57 Z3031 57),(R Z7607 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4115,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u50 (R u26 Z873 26) 50),(R Z5177 u84 84),(R u50 (R u26 Z873 26) 50),(R u50 (R u26 Z873 26) 50)⟩,⟨Z1909,(R Z6844 u28 28),Z1909,Z1909⟩,⟨(R u121 Z3046 121),(R Z7623 u104 104),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4594 u107 107),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),(R Z5476 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2209,Z6981,Z2209,Z2209⟩,Z3415⟩,⟨⟨(R u1 Z389 1),(R (R Z4828 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,Z5698,Z1388,Z1388⟩,⟨(R Z2449 u107 107),Z7149,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3642⟩,⟨⟨(R u110 Z685 110),(R Z5012 u107 107),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨(R u1 Z1675 1),(R Z6559 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2740 u54 54),(R Z7449 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4194,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z938,Z5250,Z938,Z938⟩,⟨(R u7 Z1981 7),Z6885,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7736 u28 28) u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z294,Z4654,Z294,Z294⟩,⟨(R u71 Z1172 71),Z5588,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2279,Z7035,Z2279,Z2279⟩,Z3456⟩,⟨⟨Z436,(R (R Z4863 u12 12) u76 76),Z436,Z436⟩,⟨(R u93 Z1490 93),Z5781,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2487,(R Z7217 u28 28),Z2487,Z2487⟩,Z3696⟩,⟨⟨(R u7 Z723 7),Z5047,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u50 (R u38 Z1729 38) 50),Z6737,(R u50 (R u38 Z1729 38) 50),(R u50 (R u38 Z1729 38) 50)⟩,⟨(R Z2850 u56 56),Z7516,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4352,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1044 u29 29),Z5287,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u38 Z2032 38),Z6918,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z3317,(R Z7763 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4744 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1228 120),Z5625,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2320 u46 46),Z7075,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3519⟩,⟨⟨(R Z515 u12 12),(R (R Z4885 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u93 Z1583 93),(R Z5812 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),Z7299,(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58),(R (R (R (R u50 Z2582 50) u52 52) u54 54) u58 58)⟩,Z3741⟩,⟨⟨Z778,(R Z5095 u84 84),Z778,Z778⟩,⟨Z1791,(R Z6759 u104 104),Z1791,Z1791⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7542,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4484,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,Z5442,Z1088,Z1088⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6941 u104 104),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3355⟩,⟨⟨(R u7 Z337 7),(R (R Z4774 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1355,Z5670,Z1355,Z1355⟩,⟨(R u110 (R Z2396 u102 102) 110),(R Z7102 u104 104),(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,Z3570⟩,⟨⟨(R u93 Z635 93),(R Z4917 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5852,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2647 116),(R Z7378 u104 104),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3803⟩,⟨⟨Z811,(R Z5152 u84 84),Z811,Z811⟩,⟨Z1836,(R Z6808 u28 28),Z1836,Z1836⟩,⟨(R u121 Z2961 121),Z7584,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4130 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u50 (R u26 Z882 26) 50),(R Z5192 u84 84),(R u50 (R u26 Z882 26) 50),(R u50 (R u26 Z882 26) 50)⟩,⟨(R Z1920 u102 102),Z6856,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z3059 121),(R Z7668 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4607 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),Z5481,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2243,(R Z6993 u28 28),Z2243,Z2243⟩,Z3427⟩,⟨⟨(R u1 Z398 1),(R (R Z4833 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1392,(R Z5754 u107 107),Z1392,Z1392⟩,⟨(R Z2453 u107 107),Z7155,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3649⟩,⟨⟨(R u110 Z693 110),Z5019,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨(R u65 Z1695 65),Z6691,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2758,(R Z7469 u104 104),Z2758,Z2758⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4237,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z954,Z5270,Z954,Z954⟩,⟨(R u7 Z1990 7),Z6889,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3231,(R Z7742 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R Z298 u102 102),Z4668,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1183,Z5597,Z1183,Z1183⟩,⟨(R Z2289 u107 107),Z7050,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3471⟩,⟨⟨(R u26 Z459 26),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5788,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u57 (R u50 Z2509 50) 57),(R Z7250 u28 28),(R u57 (R u50 Z2509 50) 57),(R u57 (R u50 Z2509 50) 57)⟩,Z3712⟩,⟨⟨(R u71 Z739 71),(R Z5060 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1759 u102 102) u114 114),Z6741,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R u120 Z2854 120),(R Z7522 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4423,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1051 93),Z5293,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u57 Z2086 57),Z6924,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3322,Z7795,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4750 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5631,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u110 Z2326 110),Z7084,(R u110 Z2326 110),(R u110 Z2326 110)⟩,Z3530⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4897 u12 12) u76 76),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u93 Z1590 93),Z5819,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2613,Z7303,Z2613,Z2613⟩,Z3759⟩,⟨⟨(R Z783 u12 12),(R Z5117 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1816 u107 107),(R Z6769 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u57 Z2940 57),Z7549,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4555 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5447,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u110 Z2167 110),Z6952,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3373⟩,⟨⟨(R u7 Z341 7),(R (R Z4780 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),(R Z5676 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2407,(R Z7128 u28 28),Z2407,Z2407⟩,Z3606⟩,⟨⟨Z652,Z4933,Z652,Z652⟩,⟨Z1640,(R Z5991 u28 28),Z1640,Z1640⟩,⟨Z2655,Z7404,Z2655,Z2655⟩,Z3821⟩,⟨⟨(R u1 Z825 1),(R (R Z5157 u84 84) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1848,(R Z6813 u104 104),Z1848,Z1848⟩,⟨Z3018,(R Z7591 u28 28),Z3018,Z3018⟩,(R (R Z4046 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4143 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z913 u84 84) u114 114),Z5215,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R u38 Z1925 38),(R Z6864 u104 104),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7693 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4618 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),Z5489,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2248,Z7003,Z2248,Z2248⟩,Z3443⟩,⟨⟨(R u65 Z418 65),(R (R Z4842 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5761,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2463,Z7167,Z2463,Z2463⟩,Z3670⟩,⟨⟨(R u7 Z707 7),(R Z5025 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1703 65),Z6716,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7494,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3873⟩⟩,⟨⟨⟨Z35,Z4322,Z35,Z35⟩,⟨(R Z968 u84 84),Z5276,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),Z6893,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3254,(R Z7747 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1205 u56 56),Z5612,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7060,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3500⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4874 u12 12) u76 76) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1559,(R Z5794 u107 107),Z1559,Z1559⟩,⟨(R u57 Z2518 57),(R Z7267 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3722⟩,⟨⟨(R u71 Z746 71),(R Z5066 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1763 u102 102) u114 114),Z6745,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨(R u120 Z2860 120),(R Z7527 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,Z3935⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4450,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1058 93),Z5305,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2115 121),Z6928,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3328,Z7802,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5637,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2336,Z7089,Z2336,Z2336⟩,Z3546⟩,⟨⟨Z599,(R Z4904 u84 84),Z599,Z599⟩,⟨(R u93 Z1595 93),Z5831,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2633,Z7337,Z2633,Z2633⟩,Z3775⟩,⟨⟨Z799,(R (R Z5129 u84 84) u107 107),Z799,Z799⟩,⟨Z1820,Z6789,Z1820,Z1820⟩,⟨(R u57 Z2944 57),(R Z7560 u104 104),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4562,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1114,Z5465,Z1114,Z1114⟩,⟨Z2177,Z6958,Z2177,Z2177⟩,Z3382⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4804 u12 12) u76 76) u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1373,Z5682,Z1373,Z1373⟩,⟨Z2427,(R Z7133 u28 28),Z2427,Z2427⟩,Z3612⟩,⟨⟨Z663,Z4962,Z663,Z663⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6131 u28 28),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2665,Z7416,Z2665,Z2665⟩,Z3825⟩,⟨⟨(R u65 Z845 65),(R (R Z5163 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u116 Z1858 116),Z6833,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z3022 57),(R Z7596 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4172 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z917,Z5237,Z917,Z917⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),(R Z6875 u104 104),(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R u116 Z3106 116),(R Z7713 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z268,Z4643,Z268,Z268⟩,⟨(R u71 Z1165 71),Z5499,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2256,Z7019,Z2256,Z2256⟩,Z3449⟩,⟨⟨(R u65 Z427 65),(R (R Z4848 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5770,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7204,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3689⟩,⟨⟨(R u7 Z716 7),Z5034,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u50 (R u38 Z1718 38) 50),Z6732,(R u50 (R u38 Z1718 38) 50),(R u50 (R u38 Z1718 38) 50)⟩,⟨Z2825,Z7506,Z2825,Z2825⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4335 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z976,(R Z5281 u107 107),Z976,Z976⟩,⟨(R u71 Z2019 71),Z6897,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7751 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4739 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1217 120),(R Z5617 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2313,Z7068,Z2313,Z2313⟩,Z3506⟩,⟨⟨(R Z491 u90 90),(R (R Z4879 u12 12) u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1577 u29 29),(R Z5800 u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u121 Z2551 121),Z7287,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3735⟩,⟨⟨Z758,(R Z5072 u84 84),Z758,Z758⟩,⟨Z1773,Z6753,Z1773,Z1773⟩,⟨Z2865,Z7535,Z2865,Z2865⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,Z4467,Z88,Z88⟩,⟨Z1076,Z5312,Z1076,Z1076⟩,⟨Z2136,(R Z6936 u28 28),Z2136,Z2136⟩,⟨Z3341,(R Z7826 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5663 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7094,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3564⟩,⟨⟨(R Z625 u29 29),(R Z4911 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1606,Z5843,Z1606,Z1606⟩,⟨(R u116 Z2643 116),(R Z7356 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3782⟩,⟨⟨(R Z807 u76 76),(R Z5134 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1827,Z6800,Z1827,Z1827⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7568 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R (R Z4019 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4583,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R Z1127 u94 94) u118 118),Z5471,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2196,Z6976,Z2196,Z2196⟩,Z3388⟩,⟨⟨(R u71 Z366 71),(R (R Z4809 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1381,Z5688,Z1381,Z1381⟩,⟨Z2437,Z7145,Z2437,Z2437⟩,Z3616⟩,⟨⟨Z679,Z4994,Z679,Z679⟩,⟨(R u1 Z1663 1),(R Z6363 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7437,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3840⟩,⟨⟨(R u65 Z853 65),(R Z5168 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1866 u104 104),(R Z6840 u28 28),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z3032 57),Z7608,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4091⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29918 ok29918)
