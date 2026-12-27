import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s40665 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490133) (lf 7453367392674450538516) (lf 90117)) (node (lf 30239724216359) (lf 1117019159478976523) (lf 30239724216359) (lf 30239724216359)) (node (lf 1477224663142137864) (lf 8486367065097252634678) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15973564586) (lf 134703731900490) (lf 15973564586) (lf 15973564586))) (node (node (lf 221195) (lf 112159246352395) (lf 8781587010278994346006) (lf 221195)) (node (lf 7449485359) (lf 1116976278525476888) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 954875276826345544) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147447) (lf 999881586956746760) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 94567060275244) (lf 7305703376888051138596) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 1117012562409111592) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711852185) (lf 9150593986731289870426) (lf 16711852185) (lf 16711852185)) (node (lf 3285391) (lf 891820483057057800) (lf 3285391) (lf 3285391))) (node (node (lf 120958896734348) (lf 1116998268757737483) (lf 1071964475802632260) (lf 120958896734348)) (node (lf 175926223028256) (lf 9150593961442522431532) (lf 175926223028256) (lf 175926223028256)) (node (lf 17114587295) (lf 1103512760522489876) (lf 17114587295) (lf 17114587295)) (node (lf 3309867) (lf 7305649320498383061004) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597573) (lf 3490145) (lf 747680004065984534) (lf 1597573)) (node (lf 1035927981531652230) (lf 774702702281457688) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1679437) (lf 9371864823832450269238) (lf 1679437) (lf 1679437)) (node (lf 1958063) (lf 1103496271203270726) (lf 1958063) (lf 1958063))) (node (node (lf 13758472325) (lf 83571943997464) (lf 909828290133966874) (lf 13758472325)) (node (lf 16040583343) (lf 105557411659816) (lf 16040583343) (lf 16040583343)) (node (lf 6107586579) (lf 1144034160575987784) (lf 6107586579) (lf 6107586579)) (node (lf 206716307161204) (lf 107756703186952) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 30238650343447) (lf 1116987274916986924) (lf 828759099599880230) (lf 30238650343447)) (node (lf 136902151184567) (lf 1008900880973856812) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245001371) (lf 9372063008604333998182) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 666609712812425228) (lf 3260685) (lf 3260685))) (node (node (lf 14966579351) (lf 136347495497739) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 918839882200645684) (lf 5033746499) (lf 5033746499)) (node (lf 17248821457) (lf 1103489671180615706) (lf 17248821457) (lf 17248821457)) (node (lf 3522869) (lf 7305703363693911605260) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630585349) (lf 3359091) (lf 6494001593950499291158) (lf 4630585349)) (node (lf 783720904639398026) (lf 819738699897421848) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301381) (lf 981890277923422272) (lf 121510062301381) (lf 121510062301381)) (node (lf 2105521) (lf 792710503452475400) (lf 2105521) (lf 2105521))) (node (node (lf 1302667) (lf 1116976279800709144) (lf 891806189405683744) (lf 1302667)) (node (lf 12953460881) (lf 105557948629032) (lf 12953460881) (lf 12953460881)) (node (lf 102762974726246480931749908) (lf 8265123241897275113548) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826438225983) (lf 882796790993436680) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 13745439023113) (lf 123154631229492) (lf 8191237165519779430438) (lf 13745439023113)) (node (lf 12953559213) (lf 8265006130714777223212) (lf 12953559213) (lf 12953559213)) (node (lf 14832853197) (lf 134703730999304) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 6124994649384040972300) (lf 3293463) (lf 3293463))) (node (node (lf 11208532131) (lf 1117004867103031372) (lf 11208532131) (lf 11208532131)) (node (lf 55530236715075) (lf 981896874993221684) (lf 55530236715075) (lf 55530236715075)) (node (lf 13134604253569890156580) (lf 1103486373316771876) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3506497) (lf 6051207677487115059220) (lf 3506497) (lf 3506497)))) (node (node (node (lf 188423) (lf 3391869) (lf 855785094336987158) (lf 188423)) (node (lf 103915460059301) (lf 1143997876692123672) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 9150539929242110165056) (lf 6375989319) (lf 6375989319)) (node (lf 2023635) (lf 891794094777597960) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 123151745089547) (lf 1071964470836232224) (lf 1812111379)) (node (lf 1499191) (lf 139646433034280) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 981901273710936148) (lf 2023575) (lf 2023575)) (node (lf 2105599) (lf 909823886718533640) (lf 2105599) (lf 2105599))) (node (node (lf 14698143899) (lf 981884783653765174) (lf 7305793455477668479024) (lf 14698143899)) (node (lf 106115691372719) (lf 918828888695078956) (lf 106115691372719) (lf 106115691372719)) (node (lf 12913288357382577569822) (lf 1103492968776024076) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3195173) (lf 7305604284502109274124) (lf 3195173) (lf 3195173))) (node (node (lf 55528894308389) (lf 1035947767908483083) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 1144034160575987764) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 1103478677137915946) (lf 16577781959) (lf 16577781959)) (node (lf 3260747) (lf 7305658332095684329492) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 548871) (lf 3440987) (lf 7453376399873705295892) (lf 548871)) (node (lf 56628003266595) (lf 774702701744554008) (lf 56628003266595) (lf 56628003266595)) (node (lf 99739700883462732043010058) (lf 954863182198407222) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315693613) (lf 134706147819630) (lf 7315693613) (lf 7315693613))) (node (node (lf 1269899) (lf 136348770959367) (lf 891797393312579610) (lf 1269899)) (node (lf 4228243495) (lf 94561490010152) (lf 4228243495) (lf 4228243495)) (node (lf 1513262256791076936) (lf 1117004865827602504) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 13798732086666477748278) (lf 101165404733448) (lf 13798732086666477748278) (lf 13798732086666477748278))) (node (node (lf 46732801122309) (lf 954857688331354156) (lf 891813892295540772) (lf 46732801122309)) (node (lf 105015642841239) (lf 1117015860944044072) (lf 105015642841239) (lf 105015642841239)) (node (lf 52233044189211) (lf 1144034160576069722) (lf 52233044189211) (lf 52233044189211)) (node (lf 3514795) (lf 1071964470836232200) (lf 3514795) (lf 3514795))) (node (node (lf 4228128799) (lf 112159246352456) (lf 1071965575314260038) (lf 4228128799)) (node (lf 106115691389105) (lf 9150620983040286703660) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 1103475377260806166) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440941) (lf 7010510422517748121612) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597575) (lf 3391845) (lf 882787994900365334) (lf 1597575)) (node (lf 26940786663433) (lf 9150359763266782461976) (lf 26940786663433) (lf 26940786663433)) (node (lf 42336231399437) (lf 9371900852629469298742) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718383) (lf 1103503968053215306) (lf 17114718383) (lf 17114718383))) (node (node (lf 253963) (lf 981868287690473479) (lf 8781587012478017601562) (lf 253963)) (node (lf 35737416622121) (lf 119852807651368) (lf 35737416622121) (lf 35737416622121)) (node (lf 14295916691) (lf 1144037459110920264) (lf 14295916691) (lf 14295916691)) (node (lf 2105593) (lf 122052099178504) (lf 2105593) (lf 2105593))) (node (node (lf 10256632915856606773254) (lf 105557411659787) (lf 8781442903887011250214) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 7084369473998944649260) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253801626) (lf 134700240912392) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 6493920523659648335884) (lf 3244303) (lf 3244303))) (node (node (lf 53330676293663) (lf 954875280248963148) (lf 53330676293663) (lf 53330676293663)) (node (lf 13624713411) (lf 105559827677236) (lf 13624713411) (lf 13624713411)) (node (lf 6913024067) (lf 134701583253536) (lf 6913024067) (lf 6913024067)) (node (lf 3522871) (lf 909828289194442764) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 3162487) (lf 7674593214670058078230) (lf 2483200005)) (node (lf 59926672416811) (lf 864774696171208728) (lf 59926672416811) (lf 59926672416811)) (node (lf 990906280989769924) (lf 1144019866924679232) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 974947) (lf 909804095508938760) (lf 974947) (lf 974947))) (node (node (lf 1433735) (lf 94560953106443) (lf 936845484885409824) (lf 1433735)) (node (lf 434227) (lf 1008911876090232872) (lf 434227) (lf 434227)) (node (lf 14832804037) (lf 9371927886321861476428) (lf 14832804037) (lf 14832804037)) (node (lf 1720444884026638398) (lf 999890383049900040) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1261021641035644936) (lf 9328951348) (lf 8781587019075087368230) (lf 1261021641035644936)) (node (lf 4362592311) (lf 9371810775139363586092) (lf 4362592311) (lf 4362592311)) (node (lf 1843421) (lf 134706147213320) (lf 1843421) (lf 1843421)) (node (lf 3490073) (lf 7231799293808627335180) (lf 3490073) (lf 3490073))) (node (node (lf 11476983971) (lf 1008922871206674443) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 1117004865827602484) (lf 55531042054213) (lf 55531042054213)) (node (lf 56631493189671) (lf 1103496268921569316) (lf 56631493189671) (lf 56631493189671)) (node (lf 3195205) (lf 7231799298206673846292) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1368199) (lf 3506557) (lf 999900282413105174) (lf 1368199)) (node (lf 97318390243469) (lf 9150503878454858579992) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448519) (lf 8486484164185122619456) (lf 14027448519) (lf 14027448519)) (node (lf 1728691) (lf 1071938082556772360) (lf 1728691) (lf 1728691))) (node (node (lf 3422740499) (lf 126450682626059) (lf 936859778536783904) (lf 3422740499)) (node (lf 65425170161703) (lf 112156897542184) (lf 65425170161703) (lf 65425170161703)) (node (lf 14966907031) (lf 1008922871475208276) (lf 14966907031) (lf 14966907031)) (node (lf 17249018081) (lf 107764488110088) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403094669) (lf 1035927978913873974) (lf 8781532981377116962864) (lf 10403094669)) (node (lf 140200686117023) (lf 8265096202707324796972) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025195679) (lf 1103464382010146836) (lf 123710025195679) (lf 123710025195679)) (node (lf 3227943) (lf 8781343810401557757964) (lf 3227943) (lf 3227943))) (node (node (lf 55528894275589) (lf 123152013983755) (lf 55528894275589) (lf 55528894275589)) (node (lf 98531217785703672605851654) (lf 1144037459110920244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 1103512761998884906) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457357) (lf 828759098391920660) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 286739) (lf 3211615) (lf 7674755343157132083220) (lf 286739)) (node (lf 88859811084653856798556166) (lf 918817891967893528) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893214411) (lf 1035927976699035702) (lf 13893214411) (lf 13893214411)) (node (lf 69826438291503) (lf 1103512763341062206) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 42334217674757) (lf 774702701744422923) (lf 6494019610548032061466) (lf 42334217674757)) (node (lf 11879702695) (lf 918828887084204072) (lf 11879702695) (lf 11879702695)) (node (lf 14027432081) (lf 116554944118856) (lf 14027432081) (lf 14027432081)) (node (lf 17114783975) (lf 936833390257324040) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268876947) (lf 1008900880973791243) (lf 1071957877390688292) (lf 10268876947)) (node (lf 135802505322647) (lf 1117019159478976552) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287955625000986) (lf 1035951066443448416) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211529) (lf 1071965570347876360) (lf 3211529) (lf 3211529))) (node (node (lf 6375596059) (lf 119855827861576) (lf 7674728344649111994430) (lf 6375596059)) (node (lf 9445602264933595545776) (lf 918834384642424884) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401457250336) (lf 1103489670912180246) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3211569) (lf 7674593209172499939340) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3539301) (lf 1071939182068498454) (lf 1335443)) (node (lf 1333091880732491784) (lf 918817891967991832) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 100344827939109294114947140) (lf 1035927976699265078) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114718415) (lf 1103512765488545886) (lf 17114718415) (lf 17114718415))) (node (node (lf 647199) (lf 1008889885857349643) (lf 882795691481792544) (lf 647199)) (node (lf 1369129474381430828) (lf 139646432870440) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14698569923) (lf 1117019159478976584) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 101166075904008) (lf 2105589) (lf 2105589))) (node (node (lf 10671562903) (lf 112155286732807) (lf 909828290939273254) (lf 10671562903)) (node (lf 136352328261784) (lf 8043600165833586163756) (lf 136352328261784) (lf 136352328261784)) (node (lf 6510321755) (lf 134701180551176) (lf 6510321755) (lf 6510321755)) (node (lf 3178773) (lf 7305577262904345001996) (lf 3178773) (lf 3178773))) (node (node (lf 10625756967207516225560) (lf 981896878281670732) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 14161600707) (lf 116553870278708) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 134703328296992) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 7453340366678639755276) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3424633) (lf 7305676347593705472022) (lf 11074117765)) (node (lf 59926672416805) (lf 9150449835259330035736) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 918839883811356736) (lf 1695823) (lf 1695823)) (node (lf 811059) (lf 675621309442588680) (lf 811059) (lf 811059))) (node (node (lf 1695919) (lf 100059182333963) (lf 111063023042592) (lf 1695919)) (node (lf 417811) (lf 1144019866924613672) (lf 417811) (lf 417811)) (node (lf 1827027) (lf 9371954907919625748556) (lf 1827027) (lf 1827027)) (node (lf 140204310388927) (lf 882798990016725000) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12416393367) (lf 136348770959412) (lf 7674737340853250474026) (lf 12416393367)) (node (lf 69823350956087) (lf 1008900880974020652) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826911) (lf 134699569905676) (lf 1826911) (lf 1826911)) (node (lf 3277083) (lf 8191029985643268849676) (lf 3277083) (lf 3277083))) (node (node (lf 15235113123) (lf 1035944469373550603) (lf 15235113123) (lf 15235113123)) (node (lf 117111747289283) (lf 116554944118836) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208364209366475784230) (lf 1103478676869480486) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3260743) (lf 101165002129428) (lf 3260743) (lf 3260743)))) (node (node (node (lf 40134925950981) (lf 3408255) (lf 7305793441184017317910) (lf 40134925950981)) (node (lf 792728653582860428) (lf 9150539907251877609496) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 9150593972437638709312) (lf 14966972619) (lf 14966972619)) (node (lf 958565) (lf 747680004065902600) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 136348770959400) (lf 7674593222366639472676) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 1008922871206674472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1843413) (lf 1035944469373681748) (lf 1843413) (lf 1843413)) (node (lf 17248821441) (lf 122058139484168) (lf 17248821441) (lf 17248821441))) (node (node (lf 14832328845) (lf 105562176553024) (lf 891817192172601406) (lf 14832328845)) (node (lf 1144019871287656622) (lf 9371900847131911159852) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 140202833862863) (lf 1103475377126588436) (lf 140202833862863) (lf 140202833862863)) (node (lf 3408169) (lf 792710503452639244) (lf 3408169) (lf 3408169))) (node (node (lf 11544076450) (lf 1117015860944044043) (lf 11544076450) (lf 11544076450)) (node (lf 15503843527) (lf 1144040757645852724) (lf 15503843527) (lf 15503843527)) (node (lf 2040039) (lf 1103490772168654896) (lf 2040039) (lf 2040039)) (node (lf 3244369) (lf 855785094202769428) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1106053) (lf 3342687) (lf 7231817313704694988822) (lf 1106053)) (node (lf 127005875298467) (lf 83569594925080) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198019) (lf 8043699250522946633782) (lf 13893198019) (lf 13893198019)) (node (lf 13503584176538181550126) (lf 1103496271069052996) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 11611021453) (lf 83572212269080) (lf 7305703371390492999706) (lf 11611021453)) (node (lf 12819226795) (lf 94564711235624) (lf 12819226795) (lf 12819226795)) (node (lf 6107603027) (lf 1008926169741606984) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 91262015504392) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 94567328940076) (lf 7674737337554715590692) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 94562832252972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 121510733439179) (lf 9371981940512506298464) (lf 121510733439179) (lf 121510733439179)) (node (lf 3326217) (lf 1071971067906097160) (lf 3326217) (lf 3326217))) (node (node (lf 10671579287) (lf 9328951368) (lf 7674755369545411149892) (lf 10671579287)) (node (lf 1153027620096901296) (lf 100062269456436) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 15101321425) (lf 1103503964563554326) (lf 15101321425) (lf 15101321425)) (node (lf 3391797) (lf 7453250294686092181516) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1089541) (lf 3285391) (lf 7231862349700968775702) (lf 1089541)) (node (lf 10994466657705893576714) (lf 83569595023384) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912724082829) (lf 9371981917422762115126) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248936145) (lf 76967961526280) (lf 17248936145) (lf 17248936145))) (node (node (lf 1187975) (lf 1035911486239457304) (lf 101166210138144) (lf 1187975)) (node (lf 12953460911) (lf 981884780365135912) (lf 12953460911) (lf 12953460911)) (node (lf 51132995510293) (lf 8265096220299510841420) (lf 51132995510293) (lf 51132995510293)) (node (lf 2007229) (lf 936838887815544840) (lf 2007229) (lf 2007229))) (node (node (lf 12282224791) (lf 116553870114827) (lf 7305766428382346068006) (lf 12282224791)) (node (lf 172627486720042) (lf 864785691287486508) (lf 172627486720042) (lf 172627486720042)) (node (lf 6510321741) (lf 16443179016) (lf 6510321741) (lf 6510321741)) (node (lf 3162391) (lf 8781316788803793485836) (lf 3162391) (lf 3162391))) (node (node (lf 2886000675) (lf 112159514984524) (lf 2886000675) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 126450682888244) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930162520101) (lf 134706147213344) (lf 59930162520101) (lf 59930162520101)) (node (lf 3350935) (lf 7674755338759085572108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221798021) (lf 3539321) (lf 7453277321781414592534) (lf 13221798021)) (node (lf 11068532859376786243596) (lf 1008889885857742872) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449747535) (lf 8043735284817523802176) (lf 7449747535) (lf 7449747535)) (node (lf 2007267) (lf 792714901499052040) (lf 2007267) (lf 2007267))) (node (node (lf 14027202705) (lf 112159246352424) (lf 891820483057057824) (lf 14027202705)) (node (lf 1387172460461703204) (lf 123151745351720) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 2023647) (lf 9150621000632472748108) (lf 2023647) (lf 2023647)) (node (lf 1153061708849987774) (lf 101166881308680) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 6107160603) (lf 864791188308672523) (lf 909828291610361904) (lf 6107160603)) (node (lf 8523341879) (lf 1144008871808401452) (lf 8523341879) (lf 8523341879)) (node (lf 69825498701855) (lf 1103478675124649996) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244321) (lf 6272586616372495335436) (lf 3244321) (lf 3244321))) (node (node (lf 29140078338083) (lf 1008926169741606919) (lf 29140078338083) (lf 29140078338083)) (node (lf 112163408068740) (lf 1008926169741606964) (lf 112163408068740) (lf 112163408068740)) (node (lf 15504007367) (lf 1103492970520854566) (lf 15504007367) (lf 15504007367)) (node (lf 3490121) (lf 828752501322055700) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9740205152082650513412) (lf 83571943604235) (lf 7674737329858134196246) (lf 9740205152082650513412)) (node (lf 1433647) (lf 9150566928849641881624) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 1144019866924908608) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 882787994900283400) (lf 2007253) (lf 2007253))) (node (node (lf 12013723795) (lf 94567328546860) (lf 7305676355290286866468) (lf 12013723795)) (node (lf 101717107957927) (lf 1144030862041055272) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843353) (lf 9371981933915436531796) (lf 1843353) (lf 1843353)) (node (lf 3219847) (lf 909831583300042760) (lf 3219847) (lf 3219847))) (node (node (lf 120956615032972) (lf 1008911876090232843) (lf 891820490707484740) (lf 120956615032972)) (node (lf 1144019320927797406) (lf 9150566939844758159404) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 14967070879) (lf 1103489670777962516) (lf 14967070879) (lf 14967070879)) (node (lf 3162411) (lf 936825693675978764) (lf 3162411) (lf 3162411))) (node (node (lf 11544076420) (lf 136348502524004) (lf 11544076420) (lf 11544076420)) (node (lf 44535120453641) (lf 7822284278442500816950) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040681643) (lf 1103512762401538096) (lf 16040681643) (lf 16040681643)) (node (lf 3375445) (lf 936849887495585812) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 155653) (lf 3539285) (lf 7674728321559367811092) (lf 155653)) (node (lf 56628003282983) (lf 1117019160754192486) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 9150449851752004452406) (lf 1663051) (lf 1663051)) (node (lf 15168258218) (lf 114361558278224) (lf 15168258218) (lf 15168258218))) (node (node (lf 352267) (lf 116557292929035) (lf 765696601867157530) (lf 352267)) (node (lf 3154468903) (lf 1143997876692353048) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502292552) (lf 981896874993221704) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 8523800679) (lf 1071939182068416520) (lf 8523800679) (lf 8523800679))) (node (node (lf 1220629) (lf 94562832187403) (lf 7674638258362913259556) (lf 1220629)) (node (lf 101717107859607) (lf 1144034160575987752) (lf 101717107859607) (lf 101717107859607)) (node (lf 16711950489) (lf 9371954915616207143002) (lf 16711950489) (lf 16711950489)) (node (lf 3318163) (lf 909834881834975240) (lf 3318163) (lf 3318163))) (node (node (lf 1302559) (lf 1144019867529101376) (lf 909835988728627270) (lf 1302559)) (node (lf 175926222913568) (lf 9371954890327439704108) (lf 175926222913568) (lf 175926222913568)) (node (lf 9371954918371161129118) (lf 134700240994326) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3326251) (lf 7674584201973245181964) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1138823) (lf 3514795) (lf 792716001010778134) (lf 1138823)) (node (lf 8486322024707295297670) (lf 774702703623634968) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921925) (lf 8043735279319965663286) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114718439) (lf 1103503967784779846) (lf 17114718439) (lf 17114718439))) (node (node (lf 112711552835717) (lf 83567715745803) (lf 936849887898239002) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 4832264232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1745107) (lf 123152013983816) (lf 1745107) (lf 1745107)) (node (lf 206716307161204) (lf 108856349032456) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 84022336846697872777953286) (lf 1144008871808172043) (lf 7231916401692590342182) (lf 84022336846697872777953286)) (node (lf 136901614297241) (lf 94564711301164) (lf 136901614297241) (lf 136901614297241)) (node (lf 120410684874907) (lf 134699569741832) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 6051198665889813790732) (lf 3293453) (lf 3293453))) (node (node (lf 14966841503) (lf 136348770959432) (lf 14966841503) (lf 14966841503)) (node (lf 5570617411) (lf 954868679756480564) (lf 5570617411) (lf 5570617411)) (node (lf 1153045214564942032) (lf 1103492969715548186) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3359031) (lf 855785093665898508) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3391859) (lf 828753600967917590) (lf 1409392645)) (node (lf 1417261) (lf 8043600154838469885976) (lf 1417261) (lf 1417261)) (node (lf 114912724033677) (lf 1008911876090298432) (lf 114912724033677) (lf 114912724033677)) (node (lf 1712305) (lf 101164465094664) (lf 1712305) (lf 1712305))) (node (node (lf 1433739) (lf 1143997877296545816) (lf 101166881308704) (lf 1433739)) (node (lf 864788446912544912) (lf 918839882200645672) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12544308438262509764628) (lf 981896875664425036) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1720444884563640414) (lf 891803990382395400) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143619768329) (lf 6711312391) (lf 8781532975879558823974) (lf 18143619768329)) (node (lf 1581245) (lf 864785693166534700) (lf 1581245) (lf 1581245)) (node (lf 1810651) (lf 114357061681160) (lf 1810651) (lf 1810651)) (node (lf 3326231) (lf 6272568601973985820684) (lf 3326231) (lf 3326231))) (node (node (lf 11476967587) (lf 1144026463994478603) (lf 11476967587) (lf 11476967587)) (node (lf 46734412128323) (lf 1008918473160097844) (lf 46734412128323) (lf 46734412128323)) (node (lf 107598678076771388835266596) (lf 1103489671851704356) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522881) (lf 6124994653782087483412) (lf 3522881) (lf 3522881)))) (node (node (node (lf 319495) (lf 3416479) (lf 882806692101259286) (lf 319495)) (node (lf 95119232770189) (lf 7822338305145354944536) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 9371900858127027437632) (lf 7449731143) (lf 7449731143)) (node (lf 2023603) (lf 909808493555515400) (lf 2023603) (lf 2023603))) (node (node (lf 3422724115) (lf 9060515880) (lf 909835981346619424) (lf 3422724115)) (node (lf 34638307680295) (lf 954875276826345512) (lf 34638307680295) (lf 34638307680295)) (node (lf 14967005383) (lf 8486484175180238897236) (lf 14967005383) (lf 14967005383)) (node (lf 17249067233) (lf 936845484885409800) (lf 17249067233) (lf 17249067233))) (node (node (lf 14698111123) (lf 1008906381418037302) (lf 7453367408067613327408) (lf 14698111123)) (node (lf 106115691372703) (lf 9150503889449974857772) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101321435) (lf 1103496267310956556) (lf 15101321435) (lf 15101321435)) (node (lf 3227941) (lf 7453178237092054122508) (lf 3227941) (lf 3227941))) (node (node (lf 29140078338053) (lf 1117012562409111563) (lf 29140078338053) (lf 29140078338053)) (node (lf 56629748359235) (lf 123152013983796) (lf 56629748359235) (lf 56629748359235)) (node (lf 16577781927) (lf 134702523826218) (lf 16577781927) (lf 16577781927)) (node (lf 3293515) (lf 7674593213570546450452) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 155659) (lf 3490139) (lf 7674737328758622568468) (lf 155659)) (node (lf 56628540137507) (lf 83566373699608) (lf 56628540137507) (lf 56628540137507)) (node (lf 12175202411205714526218) (lf 981884780365283382) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 7315497005) (lf 1103489673596534846) (lf 7315497005) (lf 7315497005))) (node (node (lf 1400971) (lf 83571943735320) (lf 828752501724708890) (lf 1400971)) (node (lf 7449468967) (lf 819749693805658152) (lf 7449468967) (lf 7449468967)) (node (lf 14027448525) (lf 1144026463994478664) (lf 14027448525) (lf 14027448525)) (node (lf 17114800375) (lf 882790193923571720) (lf 17114800375) (lf 17114800375))) (node (node (lf 10182836929063844724740) (lf 981879282806915079) (lf 909828290805055524) (lf 10182836929063844724740)) (node (lf 100617327796375) (lf 1144037459110920232) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905947) (lf 9150621008329054142554) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 909835981346619400) (lf 3547567) (lf 3547567))) (node (node (lf 6375612447) (lf 112159514787912) (lf 936859785516154954) (lf 6375612447)) (node (lf 106115557171377) (lf 9371981911925203976236) (lf 106115557171377) (lf 106115557171377)) (node (lf 1585320401457348688) (lf 1103478675795738646) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457325) (lf 7231871351402665394188) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1204363) (lf 3424613) (lf 891795194289324054) (lf 1204363)) (node (lf 26940786647049) (lf 819738698689445912) (lf 26940786647049) (lf 26940786647049)) (node (lf 51132727140421) (lf 8265123229802647207990) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114718439) (lf 1103512764146368586) (lf 17114718439) (lf 17114718439))) (node (node (lf 385035) (lf 981868290710913048) (lf 747687700647411744) (lf 385035)) (node (lf 35737416605737) (lf 123151745187880) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794259) (lf 126450683117640) (lf 1794259) (lf 1794259)) (node (lf 2039993) (lf 130849265942536) (lf 2039993) (lf 2039993))) (node (node (lf 87421443301523) (lf 105562444922932) (lf 855785095410728998) (lf 87421443301523)) (node (lf 1116998273120780440) (lf 819749695013699628) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 990912328639266970) (lf 134700509380616) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260687) (lf 828743704692031500) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293657) (lf 954875276826345483) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161584323) (lf 1035933474257109044) (lf 14161584323) (lf 14161584323)) (node (lf 13060754226330580041762) (lf 134701985955872) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3359035) (lf 936849886958714892) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3252619) (lf 8191102048734865047574) (lf 4630683653)) (node (lf 24741897609229) (lf 8043645190834743672856) (lf 24741897609229) (lf 24741897609229)) (node (lf 990906280989769868) (lf 7822338327135587500096) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 974931) (lf 936825693675814920) (lf 974931) (lf 974931))) (node (node (lf 1695879) (lf 94567328481320) (lf 104465953177632) (lf 1695879)) (node (lf 3557187619) (lf 105559827677224) (lf 3557187619) (lf 3557187619)) (node (lf 14832803989) (lf 1008918473428697164) (lf 14832803989) (lf 14832803989)) (node (lf 141304358887615) (lf 1071947978161569800) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1261025489527668744) (lf 126450682724363) (lf 828759099868315690) (lf 1261025489527668744)) (node (lf 4362592303) (lf 918828887084433452) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 666609718516678668) (lf 14832804045) (lf 14832804045)) (node (lf 3162395) (lf 7305586270103599759372) (lf 3162395) (lf 3162395))) (node (node (lf 12013854883) (lf 1008922874092453972) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 1144026463994478644) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808136231) (lf 1103503965503078436) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162439) (lf 7305586274501646270484) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 3539325) (lf 7305766419586253045782) (lf 1630343)) (node (lf 103915728511117) (lf 9371864807339775852568) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989007) (lf 9150566950839874437184) (lf 14966989007) (lf 14966989007)) (node (lf 1108019663920054450) (lf 693636807732150280) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5570224147) (lf 126453166161960) (lf 828753601907441700) (lf 5570224147)) (node (lf 65424633159703) (lf 1117004865827602472) (lf 65424633159703) (lf 65424633159703)) (node (lf 16577716375) (lf 8486511196778003169364) (lf 16577716375) (lf 16577716375)) (node (lf 17249018049) (lf 108863999754248) (lf 17249018049) (lf 17249018049))) (node (node (lf 12684845205) (lf 1035927976698888203) (lf 7453376415266868084784) (lf 12684845205)) (node (lf 140200551833775) (lf 954857685714108460) (lf 140200551833775) (lf 140200551833775)) (node (lf 15101321423) (lf 134700106776596) (lf 15101321423) (lf 15101321423)) (node (lf 3260711) (lf 738667307118886924) (lf 3260711) (lf 3260711))) (node (node (lf 88255274378863047984037892) (lf 1035951068658057312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736542807803314182) (lf 136347495727156) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407143297191) (lf 101166881873968) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490125) (lf 7231916391796985692180) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 548883) (lf 3244383) (lf 8191291198819703324692) (lf 548883)) (node (lf 88859811120682653817520134) (lf 954846689523728408) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13758980291) (lf 1116992771199664182) (lf 13758980291) (lf 13758980291)) (node (lf 1648386740300070958) (lf 1103490773510832196) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 1206988890263601156) (lf 83566373568519) (lf 7453250302382673575962) (lf 1206988890263601156)) (node (lf 12819243183) (lf 954857684640038952) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 1035944469373550664) (lf 15101206673) (lf 15101206673)) (node (lf 2089207) (lf 999883785980035080) (lf 2089207) (lf 2089207))) (node (node (lf 14295408787) (lf 1008900883859898412) (lf 7305766427282834440228) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 1144050653250650152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955624935450) (lf 1117015860944076896) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227913) (lf 936859778536783880) (lf 3227913) (lf 3227913))) (node (node (lf 4228112407) (lf 123154362794056) (lf 7674737351848366751806) (lf 4228112407)) (node (lf 1153027620231151800) (lf 954863182198259764) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1585320401323032608) (lf 1103490770423824406) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3244337) (lf 8781397853597086302220) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1597587) (lf 3457383) (lf 6125057705276382412822) (lf 1597587)) (node (lf 1400875) (lf 954846689523826712) (lf 1400875) (lf 1400875)) (node (lf 100344827939107644646129676) (lf 1116992771199893558) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2105583) (lf 666609712007053320) (lf 2105583) (lf 2105583))) (node (node (lf 647215) (lf 83569594793991) (lf 891802890870751264) (lf 647215)) (node (lf 1369129474381430824) (lf 864791188308672552) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14698569875) (lf 1144040757645852744) (lf 14698569875) (lf 14698569875)) (node (lf 2105565) (lf 882795691481792520) (lf 2105565) (lf 2105565))) (node (node (lf 12282175639) (lf 112155286732811) (lf 936849888703545382) (lf 12282175639)) (node (lf 4228276251) (lf 819749696892747820) (lf 4228276251) (lf 4228276251)) (node (lf 6241869909) (lf 134701314785288) (lf 6241869909) (lf 6241869909)) (node (lf 3195157) (lf 7453151215494289850380) (lf 3195157) (lf 3195157))) (node (node (lf 1335331) (lf 1008918473160097799) (lf 1335331) (lf 1335331)) (node (lf 15235342531) (lf 119852807815220) (lf 15235342531) (lf 15235342531)) (node (lf 1859779) (lf 134703462531104) (lf 1859779) (lf 1859779)) (node (lf 3506491) (lf 7305793435686459179020) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 828759098526138390) (lf 13221601413)) (node (lf 11068532859376786292772) (lf 918817891968155672) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465227) (lf 8486421113790339317824) (lf 5436465227) (lf 5436465227)) (node (lf 679987) (lf 693635708220506120) (lf 679987) (lf 679987))) (node (node (lf 7600842271574581133446) (lf 105562176487464) (lf 114361557975072) (lf 7600842271574581133446)) (node (lf 12282388643) (lf 112155286896680) (lf 12282388643) (lf 12282388643)) (node (lf 1728711) (lf 1035940071327170636) (lf 1728711) (lf 1728711)) (node (lf 140203773386943) (lf 891806189405683720) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12416393365) (lf 139646432870411) (lf 855785096081817648) (lf 12416393365)) (node (lf 69823350956079) (lf 94564711465004) (lf 69823350956079) (lf 69823350956079)) (node (lf 53332690034767) (lf 1103472078054785036) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 8781325796003048243212) (lf 3293467) (lf 3293467))) (node (node (lf 8338730055520019054755) (lf 1117009263874179083) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747289221) (lf 1035944469373550644) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400238163494748198) (lf 134702523793446) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293511) (lf 882786895388737556) (lf 3293511) (lf 3293511)))) (node (node (node (lf 40134926082057) (lf 3441023) (lf 7674728322658879438870) (lf 40134926082057)) (node (lf 846773498580123788) (lf 8265123213309972791320) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714443) (lf 9371954901322555981888) (lf 16040714443) (lf 16040714443)) (node (lf 958549) (lf 765694402843820040) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 139647037456424) (lf 6494019616045590200356) (lf 12013707411)) (node (lf 11437512780695877238806) (lf 116554944118824) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 2040021) (lf 1117009263874310228) (lf 2040021) (lf 2040021)) (node (lf 3162371) (lf 130854232637448) (lf 3162371) (lf 3162371))) (node (node (lf 12684796045) (lf 918839886160166976) (lf 936853188446388286) (lf 12684796045)) (node (lf 1144019871287656606) (lf 8265123224305089069100) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 140202833862815) (lf 1103478675661520916) (lf 140202833862815) (lf 140202833862815)) (node (lf 3424553) (lf 882782497342226444) (lf 3424553) (lf 3424553))) (node (node (lf 94569074278532) (lf 1144037459715145824) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035941177349128326) (lf 1144050653250650164) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2031846) (lf 1103492971191943216) (lf 2031846) (lf 2031846)) (node (lf 3260753) (lf 882806691967041556) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 7305604289999667413014) (lf 1138821)) (node (lf 819750800901554310) (lf 1035911484024356888) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698537163) (lf 8265060179407863906358) (lf 14698537163) (lf 14698537163)) (node (lf 1958119) (lf 1103503967650562116) (lf 1958119) (lf 1958119))) (node (node (lf 13758505101) (lf 819738704125280280) (lf 8781442897289941483546) (lf 13758505101)) (node (lf 16040452267) (lf 1116987273641295912) (lf 16040452267) (lf 16040452267)) (node (lf 5704933443) (lf 119853479051336) (lf 5704933443) (lf 5704933443)) (node (lf 2023607) (lf 96760244731912) (lf 2023607) (lf 2023607))) (node (node (lf 954846693886673028) (lf 1035922479140667403) (lf 6494019617145101828134) (lf 954846693886673028)) (node (lf 9076653869361651826838) (lf 918828887084269612) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 121510733373595) (lf 9372063005305799114848) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 1071978764487606280) (lf 3178765) (lf 3178765))) (node (node (lf 12819095707) (lf 126452897726536) (lf 8191291225207982391364) (lf 12819095707)) (node (lf 1597507) (lf 1116992771199516724) (lf 1597507) (lf 1597507)) (node (lf 17248821471) (lf 1103512760656707606) (lf 17248821471) (lf 17248821471)) (node (lf 3424565) (lf 8191120057635816423436) (lf 3424565) (lf 3424565)))) (node (node (node (lf 872488965) (lf 3309935) (lf 7305649325995941199894) (lf 872488965)) (node (lf 11745468587) (lf 1035911484024455192) (lf 11745468587) (lf 11745468587)) (node (lf 121509793849541) (lf 9372062982216054931510) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248936113) (lf 738667307118723080) (lf 17248936113) (lf 17248936113))) (node (node (lf 1302673) (lf 1035911484024225803) (lf 882796790993436704) (lf 1302673)) (node (lf 106114751766673) (lf 1008906378532012072) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544308438262509879364) (lf 954875277900152908) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1810621) (lf 792724797103849480) (lf 1810621) (lf 1810621))) (node (node (lf 6715326495144419672198) (lf 116557561364532) (lf 7305793449980110340134) (lf 6715326495144419672198)) (node (lf 172627486720026) (lf 7527136367765052981292) (lf 172627486720026) (lf 172627486720026)) (node (lf 6241820749) (lf 134702925594632) (lf 6241820749) (lf 6241820749)) (node (lf 3211543) (lf 5682272791614206427148) (lf 3211543) (lf 3211543))) (node (node (lf 3422871587) (lf 1035940071326973963) (lf 3422871587) (lf 3422871587)) (node (lf 1613893) (lf 136347495497780) (lf 1613893) (lf 1613893)) (node (lf 59930162274341) (lf 1103473179177041956) (lf 59930162274341) (lf 59930162274341)) (node (lf 3375425) (lf 8191264172823892541452) (lf 3375425) (lf 3375425)))) (node (node (node (lf 882795696851353733) (lf 3187075) (lf 7674638250666331865110) (lf 882795696851353733)) (node (lf 97318390292645) (lf 83569595187224) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 8265096213702441074752) (lf 5302214727) (lf 5302214727)) (node (lf 2007251) (lf 101165002031112) (lf 2007251) (lf 2007251))) (node (node (lf 114361021636748) (lf 116557292929064) (lf 909834881834975264) (lf 114361021636748)) (node (lf 1387172460461703188) (lf 6711476264) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1826967) (lf 9371981929517390020684) (lf 1826967) (lf 1826967)) (node (lf 1153061708313116862) (lf 855780690384781320) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 6107127827) (lf 100064618414134) (lf 936849889374634032) (lf 6107127827)) (node (lf 69823216672815) (lf 7822338316140471222316) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451407) (lf 134702523580428) (lf 69825364451407) (lf 69825364451407)) (node (lf 3277089) (lf 828747003226963980) (lf 3277089) (lf 3277089))) (node (node (lf 55528357404707) (lf 1008926169741606923) (lf 55528357404707) (lf 55528357404707)) (node (lf 116561454579844) (lf 119853479051316) (lf 116561454579844) (lf 116561454579844)) (node (lf 15504007335) (lf 1103496269055787046) (lf 15504007335) (lf 15504007335)) (node (lf 3162443) (lf 7674584206371291693076) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205152083657170950) (lf 9060024331) (lf 8191246163922941165590) (lf 9740205152083657170950)) (node (lf 3288719403) (lf 1008889886126374936) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 9150620994035402981440) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 891795194289242120) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 819749699509993516) (lf 828759099465662500) (lf 14161207443)) (node (lf 101717107957911) (lf 1008926169741606952) (lf 101717107957911) (lf 101717107957911)) (node (lf 2039961) (lf 9372062998708729348180) (lf 2039961) (lf 2039961)) (node (lf 3227907) (lf 936853181466918920) (lf 3227907) (lf 3227907))) (node (node (lf 120958896783508) (lf 105559827677191) (lf 909834889216999492) (lf 120958896783508)) (node (lf 1581121) (lf 9371927868729675431980) (lf 1581121) (lf 1581121)) (node (lf 140202699612367) (lf 1103490770289606676) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195179) (lf 6125057699778824273932) (lf 3195179) (lf 3195179))) (node (node (lf 1368103) (lf 136347495727115) (lf 1368103) (lf 1368103)) (node (lf 44535120437257) (lf 8043645207327418089526) (lf 44535120437257) (lf 44535120437257)) (node (lf 15235375275) (lf 134702926594110) (lf 15235375275) (lf 15235375275)) (node (lf 3391829) (lf 1071957876316946452) (lf 3391829) (lf 3391829)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 8191237155624174780436) (lf 286725)) (node (lf 56628540153895) (lf 1144040757645852683) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033081294923) (lf 9371810780636921724982) (lf 50033081294923) (lf 50033081294923)) (node (lf 130857051963562) (lf 134704134553680) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 614411) (lf 123154362793995) (lf 101165404782618) (lf 614411)) (node (lf 4228243499) (lf 9150620972045170425880) (lf 4228243499) (lf 4228243499)) (node (lf 1513254010252525640) (lf 1008918473160097864) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 8523800631) (lf 84664543035400) (lf 8523800631) (lf 8523800631))) (node (node (lf 46732801122323) (lf 94567328710700) (lf 855785095276511268) (lf 46732801122323)) (node (lf 135802102669479) (lf 123152013983784) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354475966616) (lf 1035947767908565082) (lf 136354475966616) (lf 136354475966616)) (node (lf 3350935) (lf 936856480001851400) (lf 3350935) (lf 3350935))) (node (node (lf 2214846491) (lf 1144019866924613643) (lf 936857586492899398) (lf 2214846491)) (node (lf 106115691421881) (lf 1116987273641754668) (lf 106115691421881) (lf 106115691421881)) (node (lf 1843297) (lf 1103472078725873686) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 6494001588452941152268) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1204359) (lf 3162467) (lf 101165136347158) (lf 1204359)) (node (lf 26940786663461) (lf 8043555118842196099096) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928820162635) (lf 8265096208204882935862) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040911023) (lf 1103512763877933126) (lf 16040911023) (lf 16040911023))) (node (node (lf 13758734477) (lf 918817895927611416) (lf 7453340374375221149722) (lf 13758734477)) (node (lf 1450033) (lf 112155286732840) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 1035951066443415624) (lf 14698586323) (lf 14698586323)) (node (lf 25233924212) (lf 111055640723464) (lf 25233924212) (lf 25233924212))) (node (node (lf 10256524826167014998022) (lf 1144008872681259052) (lf 7305703377987562766374) (lf 10256524826167014998022)) (node (lf 136902151184537) (lf 1116987273641361452) (lf 136902151184537) (lf 136902151184537)) (node (lf 999920078253867210) (lf 81371712356360) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 6124985642184786214924) (lf 3162383) (lf 3162383))) (node (node (lf 999903581552459926) (lf 139647037456456) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 6644359235) (lf 981890277923356724) (lf 6644359235) (lf 6644359235)) (node (lf 1859683) (lf 134701180551200) (lf 1859683) (lf 1859683)) (node (lf 3408183) (lf 882806691430170636) (lf 3408183) (lf 3408183)))) (node (node (node (lf 2483134469) (lf 3424627) (lf 7231871356900223533078) (lf 2483134469)) (node (lf 26941055131685) (lf 819738701776470040) (lf 26941055131685) (lf 26941055131685)) (node (lf 121510062301325) (lf 105559827742784) (lf 121510062301325) (lf 121510062301325)) (node (lf 17248690353) (lf 882782497342062600) (lf 17248690353) (lf 17248690353))) (node (node (lf 1695883) (lf 1143997876691730443) (lf 882802288551657504) (lf 1695883)) (node (lf 1466419) (lf 954868679756480552) (lf 1466419) (lf 1466419)) (node (lf 14295916741) (lf 8486484170782192386124) (lf 14295916741) (lf 14295916741)) (node (lf 1720444884563640382) (lf 909818389160312840) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 18143619751945) (lf 9060515892) (lf 7674737338654227218470) (lf 18143619751945)) (node (lf 1548461) (lf 8486367059599694495788) (lf 1548461) (lf 1548461)) (node (lf 15101305045) (lf 134704133701640) (lf 15101305045) (lf 15101305045)) (node (lf 3408153) (lf 6493929530858903093260) (lf 3408153) (lf 3408153))) (node (node (lf 12013838499) (lf 981901273039798283) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 112156897542196) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604257418382180388) (lf 1103490771363348516) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3547567) (lf 6493929535256949604372) (lf 3547567) (lf 3547567)))) (node (node (node (lf 581639) (lf 3441021) (lf 891813891356016662) (lf 581639)) (node (lf 103915460059277) (lf 8043699234030272217112) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449862223) (lf 8265123235300205346880) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 936830091722391560) (lf 1859795) (lf 1859795))) (node (node (lf 5570207763) (lf 9328951336) (lf 936857579513495584) (lf 5570207763)) (node (lf 30239992635415) (lf 981896874993221672) (lf 30239992635415) (lf 30239992635415)) (node (lf 14161600663) (lf 9150566961834990714964) (lf 14161600663) (lf 14161600663)) (node (lf 17249067201) (lf 1071953475719790600) (lf 17249067201) (lf 17249067201))) (node (node (lf 120407194820755) (lf 100062269456395) (lf 7674728336952530599984) (lf 120407194820755)) (node (lf 140200686117047) (lf 9371864818334892130348) (lf 140200686117047) (lf 140200686117047)) (node (lf 123710025195727) (lf 1103503963892465676) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162407) (lf 7674539165976971395084) (lf 3162407) (lf 3162407))) (node (node (lf 55528894341157) (lf 1117012563684425818) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 1035951066443415604) (lf 56630151028807) (lf 56630151028807)) (node (lf 15503777959) (lf 1103490771766001706) (lf 15503777959) (lf 15503777959)) (node (lf 3342667) (lf 8781397857995132813332) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286731) (lf 3539291) (lf 8191246162823429537812) (lf 286731)) (node (lf 56628540203047) (lf 864774695634141208) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 1008906378532159542) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1957999) (lf 1103490773108179006) (lf 1957999) (lf 1957999))) (node (node (lf 1663115) (lf 83565568262155) (lf 7305649328194964455450) (lf 1663115)) (node (lf 7449600047) (lf 864785690750451752) (lf 7449600047) (lf 7449600047)) (node (lf 15101206735) (lf 981901273039798344) (lf 15101206735) (lf 15101206735)) (node (lf 2040055) (lf 891797393312530440) (lf 2040055) (lf 2040055))) (node (node (lf 10182981044251920580612) (lf 981879286095626284) (lf 936849888569327652) (lf 10182981044251920580612)) (node (lf 105015642742935) (lf 136347495727144) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909840411) (lf 9371981937213971415130) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 936857579513495560) (lf 3383707) (lf 3383707))) (node (node (lf 2080595991) (lf 116553870278663) (lf 999913478834339920) (lf 2080595991)) (node (lf 141300197695665) (lf 9372062976718496792620) (lf 141300197695665) (lf 141300197695665)) (node (lf 1585320401457348640) (lf 134702523662358) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3522861) (lf 7305658327697637818380) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3457381) (lf 936831191234117654) (lf 1335435)) (node (lf 1333091880732508196) (lf 864774695634239512) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 59928820162629) (lf 981884781036519478) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911055) (lf 1103503968455868496) (lf 16040911055) (lf 16040911055))) (node (node (lf 647179) (lf 981868287690473483) (lf 792723697592205344) (lf 647179)) (node (lf 11215908654132681343016) (lf 6711312424) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1728707) (lf 136347495727176) (lf 1728707) (lf 1728707)) (node (lf 893021) (lf 765702099425329160) (lf 893021) (lf 893021))) (node (node (lf 100615582834835) (lf 9060286516) (lf 882806693175001126) (lf 100615582834835)) (node (lf 136351858475160) (lf 7527091331768779194412) (lf 136351858475160) (lf 136351858475160)) (node (lf 999919527894007962) (lf 7851999240) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 7010429357724455305228) (lf 3293455) (lf 3293455))) (node (node (lf 1297071879269629976) (lf 954875280517398604) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 15235326147) (lf 1116998268757737524) (lf 15235326147) (lf 15235326147)) (node (lf 1892579) (lf 16443179040) (lf 1892579) (lf 1892579)) (node (lf 3391803) (lf 1071957875780075532) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 3375481) (lf 6494019608349008805910) (lf 4630814725)) (node (lf 59926403964965) (lf 8265006119719660945432) (lf 59926403964965) (lf 59926403964965)) (node (lf 990904631520952460) (lf 8043699256020504772672) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 974899) (lf 999876089398525960) (lf 974899) (lf 974899))) (node (node (lf 1433759) (lf 9060122664) (lf 107764488110112) (lf 1433759)) (node (lf 450611) (lf 1035933474257109032) (lf 450611) (lf 450611)) (node (lf 14295802005) (lf 8486511192379956658252) (lf 14295802005) (lf 14295802005)) (node (lf 141304358756543) (lf 792726996127137800) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 101715094462613) (lf 136348502523956) (lf 891813892698193962) (lf 101715094462613)) (node (lf 8523358271) (lf 954857684640268332) (lf 8523358271) (lf 8523358271)) (node (lf 1810645) (lf 1103463281961631756) (lf 1810645) (lf 1810645)) (node (lf 3195163) (lf 7453160222693544607756) (lf 3195163) (lf 3195163))) (node (node (lf 15235080355) (lf 116557293060180) (lf 15235080355) (lf 15235080355)) (node (lf 97926090784102505085681668) (lf 981901273039798324) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65427854647335) (lf 1103512761596231716) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211591) (lf 7674521155976508391444) (lf 3211591) (lf 3211591)))) (node (node (node (lf 22541666164741) (lf 3359103) (lf 7674701301061115166742) (lf 22541666164741)) (node (lf 103915460010125) (lf 8043735262827291246616) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 1008911876358930496) (lf 16040730831) (lf 16040730831)) (node (lf 2007157) (lf 82465519747080) (lf 2007157) (lf 2007157))) (node (node (lf 3422773267) (lf 136348502523944) (lf 7231871364596804927524) (lf 3422773267)) (node (lf 11437260579116744491030) (lf 1144026463994478632) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 16577519767) (lf 9150593983432754987092) (lf 16577519767) (lf 16577519767)) (node (lf 2105569) (lf 111063023042568) (lf 2105569) (lf 2105569))) (node (node (lf 14832328853) (lf 1144014369970962486) (lf 7674737344151785357360) (lf 14832328853)) (node (lf 140200551833759) (lf 8486457131592242069548) (lf 140200551833759) (lf 140200551833759)) (node (lf 17114603743) (lf 1103472078591655956) (lf 17114603743) (lf 17114603743)) (node (lf 3309863) (lf 747674506507845644) (lf 3309863) (lf 3309863))) (node (node (lf 88255274414891845003001860) (lf 1035951066443415563) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027736546106405347334) (lf 139646433263668) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 135805189808295) (lf 134702523875376) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178833) (lf 7305703368091958116372) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3277151) (lf 8781587009179482718228) (lf 548899)) (node (lf 88859811120685952419553286) (lf 981868287690604568) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14698520779) (lf 1144014369366540342) (lf 14698520779) (lf 14698520779)) (node (lf 1648378493358686254) (lf 1103492972534120516) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1207006482449645572) (lf 83571943833624) (lf 7674611231267590848538) (lf 1207006482449645572)) (node (lf 16040468655) (lf 981879282806915112) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 1117009263874179144) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114783927) (lf 1071941381091704840) (lf 17114783927) (lf 17114783927))) (node (node (lf 10268876933) (lf 94567060504620) (lf 7305793448880598712356) (lf 10268876933)) (node (lf 9076653869361651925158) (lf 819749693805723692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765561280206010400794) (lf 1144037459110953056) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3260681) (lf 1071967769371164680) (lf 3260681) (lf 3260681))) (node (node (lf 6375596055) (lf 6711476231) (lf 7674737355146901635140) (lf 6375596055)) (node (lf 1153027620231151792) (lf 981884780365135924) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15101321437) (lf 1103492969447112726) (lf 15101321437) (lf 15101321437)) (node (lf 3309873) (lf 828755799320117260) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597603) (lf 3162479) (lf 6493992586751244533782) (lf 1597603)) (node (lf 3154485291) (lf 981868287690702872) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082885) (lf 1144014369366769718) (lf 114912724082885) (lf 114912724082885)) (node (lf 1958097) (lf 675616911396012040) (lf 1958097) (lf 1958097))) (node (node (lf 9961593105864873558022) (lf 83571944226840) (lf 936838887815544864) (lf 9961593105864873558022)) (node (lf 106114751783085) (lf 100060390408232) (lf 106114751783085) (lf 106114751783085)) (node (lf 1744981) (lf 1144050653250650184) (lf 1744981) (lf 1744981)) (node (lf 2105533) (lf 891802890870751240) (lf 2105533) (lf 2105533))) (node (node (lf 100615985488019) (lf 112159514787892) (lf 999900283486847014) (lf 100615985488019)) (node (lf 4228210715) (lf 9150404810258172526636) (lf 4228210715) (lf 4228210715)) (node (lf 6241869901) (lf 134701583253512) (lf 6241869901) (lf 6241869901)) (node (lf 3227925) (lf 7674512144379207122956) (lf 3227925) (lf 3227925))) (node (node (lf 2617548835) (lf 1008918473160097803) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 123151745351732) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 134704133701664) (lf 1859747) (lf 1859747)) (node (lf 3522875) (lf 7453376395475658784780) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3473785) (lf 7231916392896497319958) (lf 11074183301)) (node (lf 11068532859376786292748) (lf 954846689523990552) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 5436465223) (lf 9150503900445091135552) (lf 5436465223) (lf 5436465223)) (node (lf 13651122103079349665842) (lf 81366008102920) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11879456909) (lf 105557411561483) (lf 122058139484192) (lf 11879456909)) (node (lf 12282388627) (lf 116553870278696) (lf 12282388627) (lf 12282388627)) (node (lf 1728663) (lf 1117004865827799116) (lf 1728663) (lf 1728663)) (node (lf 1153061708850118878) (lf 909820588183601160) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 101165338640532) (lf 139647305891892) (lf 882806693846089776) (lf 101165338640532)) (node (lf 69823350956063) (lf 1035922479140896812) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701915) (lf 1103473177566429196) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178785) (lf 693631310576697356) (lf 3178785) (lf 3178785))) (node (node (lf 1351717) (lf 1117009265149542484) (lf 1351717) (lf 1351717)) (node (lf 116561924366530) (lf 1117009263874179124) (lf 116561924366530) (lf 116561924366530)) (node (lf 13208400242012120989734) (lf 1103489671985922086) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3342663) (lf 891794094777696276) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740061028098481635332) (lf 3506559) (lf 8191237156723686408214) (lf 9740061028098481635332)) (node (lf 846771849111306380) (lf 981868288362102808) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14966972615) (lf 1035933474257403968) (lf 14966972615) (lf 14966972615)) (node (lf 958517) (lf 792716001010696200) (lf 958517) (lf 958517))) (node (node (lf 14161191059) (lf 139646432772107) (lf 828755800930730020) (lf 14161191059)) (node (lf 11437512784544503480342) (lf 1035944469373550632) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1745049) (lf 1144030862041186388) (lf 1745049) (lf 1745049)) (node (lf 3187075) (lf 882809985133166600) (lf 3187075) (lf 3187075))) (node (node (lf 14832279693) (lf 918839886428602432) (lf 999903583229689918) (lf 14832279693)) (node (lf 1144019871287591070) (lf 981879283478380588) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 14967070927) (lf 134702523645972) (lf 14967070927) (lf 14967070927)) (node (lf 3457321) (lf 891789696731185164) (lf 3457321) (lf 3457321))) (node (node (lf 11074289796) (lf 1144037459110920203) (lf 11074289796) (lf 11074289796)) (node (lf 44535120453701) (lf 864791188845625398) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040878283) (lf 1103496269726875696) (lf 16040878283) (lf 16040878283)) (node (lf 3293521) (lf 891813891221798932) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204357) (lf 3408225) (lf 7674539171474529533974) (lf 1204357)) (node (lf 1035923583015338118) (lf 1116976278524985368) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698504387) (lf 918834386253217846) (lf 14698504387) (lf 14698504387)) (node (lf 2089199) (lf 1103512763743715396) (lf 2089199) (lf 2089199))) (node (node (lf 112711552868493) (lf 864774700399067160) (lf 855785094605422618) (lf 112711552868493)) (node (lf 12819226791) (lf 1144008871808172072) (lf 12819226791) (lf 12819226791)) (node (lf 5704933395) (lf 1035947767908483144) (lf 5704933395) (lf 5704933395)) (node (lf 2039929) (lf 12348293128) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 1116987274648551468) (lf 828755801064947750) (lf 1237015)) (node (lf 9076653868811560468630) (lf 954857684640104492) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 1117019159478976612) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195149) (lf 5534689831825006821388) (lf 3195149) (lf 3195149))) (node (node (lf 14966579355) (lf 136347495497735) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 1144014369366392884) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490641) (lf 1103473178505953306) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473717) (lf 8781415867995595816972) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 7674584207470803320854) (lf 1409359877)) (node (lf 11611234467) (lf 1116976278525083672) (lf 11611234467) (lf 11611234467)) (node (lf 112713566560397) (lf 918839882200711232) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040730801) (lf 747674506507681800) (lf 16040730801) (lf 16040730801))) (node (node (lf 1433745) (lf 1116976278524854279) (lf 891803990382395424) (lf 1433745)) (node (lf 12953460909) (lf 100062269456424) (lf 12953460909) (lf 12953460909)) (node (lf 12544308438262509879316) (lf 9150539935839179931724) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140753864720572) (lf 101166210138120) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 1253401) (lf 119852807651339) (lf 7453367402570055188518) (lf 1253401)) (node (lf 172627486654490) (lf 7822284272944942678060) (lf 172627486654490) (lf 172627486654490)) (node (lf 15101305051) (lf 134703328296968) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 675616912067182604) (lf 3227927) (lf 3227927))) (node (node (lf 3422904355) (lf 1117004866834595916) (lf 3422904355) (lf 3422904355)) (node (lf 42336097181763) (lf 139646433034292) (lf 42336097181763) (lf 42336097181763)) (node (lf 13134604257418382426180) (lf 1103478676735262756) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3408193) (lf 8781559983183671934988) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1105927) (lf 3219847) (lf 8191147084731138834454) (lf 1105927)) (node (lf 103915728511147) (lf 1035911484024619032) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989323) (lf 954868680830386240) (lf 6375989323) (lf 6375989323)) (node (lf 2007219) (lf 855765297221763080) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 119855827861544) (lf 936856480001851424) (lf 1204243)) (node (lf 11363716796102272647188) (lf 126450682888232) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 2023623) (lf 9372062994310682837068) (lf 2023623) (lf 2023623)) (node (lf 1148553160883421374) (lf 882802288551657480) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10404368998033136959498) (lf 954863182198259723) (lf 999900284157935664) (lf 10404368998033136959498)) (node (lf 69823216672799) (lf 8043699245025388494892) (lf 69823216672799) (lf 69823216672799)) (node (lf 12913153249393756454942) (lf 1103489670241091596) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326241) (lf 7010456379322219577356) (lf 3326241) (lf 3326241))) (node (node (lf 29140078370853) (lf 119853479051275) (lf 29140078370853) (lf 29140078370853)) (node (lf 954875284410613892) (lf 1035947767908483124) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911047) (lf 1103503965637296166) (lf 16040911047) (lf 16040911047)) (node (lf 3195211) (lf 828753600833699860) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1138699) (lf 100064618266635) (lf 7674755344256643710998) (lf 1138699)) (node (lf 3288719399) (lf 8486511163792654336024) (lf 3288719399) (lf 3288719399)) (node (lf 44535523156041) (lf 9371981922920320254016) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523817079) (lf 909809593067159560) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013756563) (lf 864785690750451723) (lf 7010555471708161441828) (lf 12013756563)) (node (lf 105015777091751) (lf 119853479051304) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950549) (lf 1008926170010091610) (lf 16711950549) (lf 16711950549)) (node (lf 3252619) (lf 999903577189629960) (lf 3252619) (lf 3252619))) (node (node (lf 120958896783500) (lf 105559827677195) (lf 936856486981271620) (lf 120958896783500)) (node (lf 35738356162593) (lf 1008900881242652716) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699612319) (lf 936830094205911060) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244331) (lf 6493992581253686394892) (lf 3244331) (lf 3244331))) (node (node (lf 30239321546787) (lf 136348770959460) (lf 30239321546787) (lf 30239321546787)) (node (lf 1477224663142154308) (lf 8265006136212335362102) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15973761226) (lf 134703329247300) (lf 15973761226) (lf 15973761226)) (node (lf 3424597) (lf 7674701299961603538964) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548869) (lf 3391835) (lf 8781532965983954173972) (lf 548869)) (node (lf 30239724199971) (lf 1144050653250650123) (lf 30239724199971) (lf 30239724199971)) (node (lf 50032947060803) (lf 918834384642572342) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315693645) (lf 134705074077790) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155211) (lf 126452897726475) (lf 882790193923620890) (lf 1155211)) (node (lf 7449468971) (lf 9372062965723380514840) (lf 7449468971) (lf 7449468971)) (node (lf 1513262256791076940) (lf 112156897542216) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 7986798647) (lf 747682203089190920) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801155093) (lf 954857688062918700) (lf 882806693040783396) (lf 46732801155093)) (node (lf 105015642841255) (lf 1035951066443415592) (lf 105015642841255) (lf 105015642841255)) (node (lf 1794139) (lf 1117012562409193562) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 999906875724562440) (lf 3449251) (lf 3449251))) (node (node (lf 2214846487) (lf 112155286896647) (lf 999907981276201030) (lf 2214846487)) (node (lf 106115691421873) (lf 1144008871808630828) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690051105) (lf 1103473178237517846) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391789) (lf 828753600296828940) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1335431) (lf 3375461) (lf 855766396733489174) (lf 1335431)) (node (lf 22542605918217) (lf 774702705502683160) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 954863183272247350) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718415) (lf 1103496271471706186) (lf 17114718415) (lf 17114718415))) (node (node (lf 7527046280383705464964) (lf 954846692946640920) (lf 7674737332057157451802) (lf 7527046280383705464964)) (node (lf 35737416622125) (lf 116553870114856) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916739) (lf 1117015860944044104) (lf 14295916739) (lf 14295916739)) (node (lf 2040055) (lf 114354578259976) (lf 2040055) (lf 2040055))) (node (node (lf 10256632915856673923078) (lf 100059182432267) (lf 7674638259462424887334) (lf 10256632915856673923078)) (node (lf 105565532897432) (lf 1144008871808237612) (lf 105565532897432) (lf 105565532897432)) (node (lf 999920078253867162) (lf 134700106678280) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211535) (lf 6272559594774731063308) (lf 3211535) (lf 3211535))) (node (node (lf 35736342749209) (lf 139646433034251) (lf 35736342749209) (lf 35736342749209)) (node (lf 13356277955) (lf 1008911876090232884) (lf 13356277955) (lf 13356277955)) (node (lf 6913040483) (lf 134701314785312) (lf 6913040483) (lf 6913040483)) (node (lf 3424567) (lf 891813890684928012) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3506547) (lf 7305658333195195957270) (lf 4630618117)) (node (lf 26941055131661) (lf 9150404799263056248856) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793800333) (lf 1116998268757803072) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753461969072) (lf 891789696731021320) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1302663) (lf 94567060045864) (lf 891809487940616224) (lf 1302663)) (node (lf 3691421747) (lf 981890277923356712) (lf 3691421747) (lf 3691421747)) (node (lf 14295916693) (lf 9150566957436944203852) (lf 14295916693) (lf 14295916693)) (node (lf 1720444884563509310) (lf 936839987327189000) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1261025489527685140) (lf 6711312395) (lf 8781559997477323096102) (lf 1261025489527685140)) (node (lf 1564735) (lf 9150449846254446313516) (lf 1564735) (lf 1564735)) (node (lf 15101305037) (lf 134705073340424) (lf 15101305037) (lf 15101305037)) (node (lf 3424537) (lf 828744804203675660) (lf 3424537) (lf 3424537))) (node (node (lf 15235063971) (lf 1008922871206674439) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 1035940071326974004) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 1103492970386636836) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 828744804740546580) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1237127) (lf 3473789) (lf 936849887629803542) (lf 1237127)) (node (lf 103915728511141) (lf 918817893578801176) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027448523) (lf 981890278594658368) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 999880487445102600) (lf 1859763) (lf 1859763))) (node (node (lf 1812127763) (lf 126452897726504) (lf 1071965570347876384) (lf 1812127763)) (node (lf 34638307581975) (lf 1008918473160097832) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577716423) (lf 9371927890719907987540) (lf 16577716423) (lf 16577716423)) (node (lf 2105593) (lf 104465953177608) (lf 2105593) (lf 2105593))) (node (node (lf 981871590588432522) (lf 100064887078966) (lf 8191237171017337569328) (lf 981871590588432522)) (node (lf 140200686117039) (lf 8043735273822407524396) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202833862875) (lf 1103512759985618956) (lf 140202833862875) (lf 140202833862875)) (node (lf 3211559) (lf 8191048000041778364428) (lf 3211559) (lf 3211559))) (node (node (lf 55528357404677) (lf 1144034160575987723) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027628456416746422278) (lf 1117015860944044084) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 127008828350631) (lf 1103496269324222506) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391821) (lf 7231889370199221420052) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548875) (lf 3162463) (lf 8781541973183208931348) (lf 548875)) (node (lf 88858040197222780681601030) (lf 83567715876888) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120410416455883) (lf 100062269603894) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438291535) (lf 1103496270666399806) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1155085) (lf 83572212170776) (lf 828753601236353050) (lf 1155085)) (node (lf 11879702699) (lf 94562832187432) (lf 11879702699) (lf 11879702699)) (node (lf 15101206733) (lf 1008922871206674504) (lf 15101206733) (lf 15101206733)) (node (lf 16712130743) (lf 909811792090447880) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981059645284720644) (lf 1008900883591462956) (lf 999900283352629284) (lf 10182981059645284720644)) (node (lf 135802505322663) (lf 139646433263656) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765570287955625001034) (lf 9372063002007264231514) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178761) (lf 999907975236206600) (lf 3178761) (lf 3178761))) (node (node (lf 4228112411) (lf 116557292929096) (lf 7305793463174249873470) (lf 4228112411)) (node (lf 869299194305118384) (lf 100060390408244) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738600452128) (lf 1103486372377247766) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3178801) (lf 7453232280287582666764) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1597579) (lf 3506533) (lf 999881586956828694) (lf 1597579)) (node (lf 1333088032240467976) (lf 83567715975192) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 44535388872717) (lf 9371954895824997842998) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911023) (lf 1103512764549021776) (lf 16040911023) (lf 16040911023))) (node (node (lf 385055) (lf 1008889888475185176) (lf 101166075904032) (lf 385055)) (node (lf 1369121227842879528) (lf 136347495333928) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1728659) (lf 139646433263688) (lf 1728659) (lf 1728659)) (node (lf 208914994790492) (lf 792723697592205320) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 10268893331) (lf 4832264203) (lf 891813892429758502) (lf 10268893331)) (node (lf 1116998273120780440) (lf 7822239236948668891180) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1810525) (lf 16441933832) (lf 1810525) (lf 1810525)) (node (lf 3326223) (lf 7231790286609372577804) (lf 3326223) (lf 3326223))) (node (node (lf 1297089471455674392) (lf 981896874993221643) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 13624729795) (lf 112155286896692) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 134702925594656) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 7305766414088694906892) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3408249) (lf 7231889371298733047830) (lf 10000375941)) (node (lf 26941055082509) (lf 864774698050256920) (lf 26941055082509) (lf 26941055082509)) (node (lf 990906280989720716) (lf 8265060184905422045248) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 811091) (lf 1071933684510195720) (lf 811091) (lf 811091))) (node (node (lf 1695903) (lf 3489988619) (lf 108863999754272) (lf 1695903)) (node (lf 417827) (lf 1116998268757737512) (lf 417827) (lf 417827)) (node (lf 9003002017000365523092) (lf 9150593979034708475980) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310388959) (lf 101166478606344) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10268893333) (lf 136347495333899) (lf 936849888971980842) (lf 10268893333)) (node (lf 35738356211759) (lf 981879282807144492) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810637) (lf 1103464381473275916) (lf 1810637) (lf 1810637)) (node (lf 3244315) (lf 7674521151578461880332) (lf 3244315) (lf 3244315))) (node (node (lf 12013887651) (lf 116554944118795) (lf 12013887651) (lf 12013887651)) (node (lf 97926681115941660810297348) (lf 1008922871206674484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13208400242012121219110) (lf 1103475378334548006) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3227975) (lf 8191029990041315360788) (lf 3227975) (lf 3227975)))) (node (node (node (lf 40133852209157) (lf 3383707) (lf 8191210135125922136086) (lf 40133852209157)) (node (lf 846773498580123812) (lf 954846690597830680) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 13893198023) (lf 8486511185782886891584) (lf 13893198023) (lf 13893198023)) (node (lf 991349) (lf 738672804676943880) (lf 991349) (lf 991349))) (node (node (lf 10134659219) (lf 136347495235595) (lf 7305658340891777351716) (lf 10134659219)) (node (lf 11437512784544503578662) (lf 981901273039798312) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568218308758) (lf 9371954912317672259668) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2105537) (lf 114361557975048) (lf 2105537) (lf 2105537))) (node (node (lf 12684845197) (lf 1144014369366392843) (lf 882809992917844030) (lf 12684845197)) (node (lf 864796144030826654) (lf 9150539918246993887276) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101321375) (lf 1103473178103300116) (lf 15101321375) (lf 15101321375)) (node (lf 3326247) (lf 765688905285763084) (lf 3326247) (lf 3326247))) (node (node (lf 94569074278532) (lf 1117015861950873696) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736546106338197510) (lf 1117019159478976564) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 1103489672657010736) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211601) (lf 7674638249566820237332) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 6493947550754970746902) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 1008889885857480728) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416439491) (lf 7822338321638029361206) (lf 120410416439491) (lf 120410416439491)) (node (lf 1648386740299874350) (lf 936856482484977732) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 9887797121270128132100) (lf 83566373568523) (lf 8191120065332397817882) (lf 9887797121270128132100)) (node (lf 11745452199) (lf 1008900880973791272) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1144030862041055304) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 90162369658888) (lf 2023655) (lf 2023655))) (node (node (lf 14295441557) (lf 94564711235595) (lf 7674728330355460833316) (lf 14295441557)) (node (lf 9076653869361651925142) (lf 864785690750517292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610379350219) (lf 9150621011627589025888) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293449) (lf 999913472794427400) (lf 3293449) (lf 3293449))) (node (node (lf 6375858207) (lf 9060515912) (lf 8781541999571487998020) (lf 6375858207)) (node (lf 1153027620231119024) (lf 1008906378532012084) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 123710025212113) (lf 1103496267982045206) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375413) (lf 7010528436916257636364) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3244399) (lf 828752501456273430) (lf 7158066364012550996100)) (node (lf 3020251171) (lf 1008889885857579032) (lf 3020251171) (lf 3020251171)) (node (lf 121510062301387) (lf 9150620988537844842550) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958065) (lf 693631310173929480) (lf 1958065) (lf 1958065))) (node (node (lf 1187979) (lf 83569594793995) (lf 792724797103849504) (lf 1187979)) (node (lf 11879702701) (lf 954863182198259752) (lf 11879702701) (lf 11879702701)) (node (lf 46734814781461) (lf 8043735291414593568844) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007261) (lf 909817289648668680) (lf 2007261) (lf 2007261))) (node (node (lf 12282159251) (lf 116553870114823) (lf 1071957877524906022) (lf 12282159251)) (node (lf 3422904347) (lf 9371765739143089799212) (lf 3422904347) (lf 3422904347)) (node (lf 6510321749) (lf 134701985955848) (lf 6510321749) (lf 6510321749)) (node (lf 3277077) (lf 8191020978444014092300) (lf 3277077) (lf 3277077))) (node (node (lf 2885984291) (lf 112159246549068) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 6711476276) (lf 15235375299) (lf 15235375299)) (node (lf 59930162520133) (lf 134705073340448) (lf 59930162520133) (lf 59930162520133)) (node (lf 3244351) (lf 7674737324360576057356) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 7305703369191469744150) (lf 13221666949)) (node (lf 11068532857727317475340) (lf 981868287690866712) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6376005711) (lf 9371864829330008408128) (lf 6376005711) (lf 6376005711)) (node (lf 2023669) (lf 747678904554258440) (lf 2023669) (lf 2023669))) (node (node (lf 14026940557) (lf 9060286504) (lf 882809985133166624) (lf 14026940557)) (node (lf 100067571941522) (lf 119852807815208) (lf 100067571941522) (lf 100067571941522)) (node (lf 1827015) (lf 1144026463994675276) (lf 1827015) (lf 1827015)) (node (lf 1153061708850118846) (lf 936842186350477320) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1269787) (lf 864791193073483830) (lf 891813893100847152) (lf 1269787)) (node (lf 4228309039) (lf 1116987273641525292) (lf 4228309039) (lf 4228309039)) (node (lf 69825498701903) (lf 1103475376589717516) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211553) (lf 6125012663782550487052) (lf 3211553) (lf 3211553))) (node (node (lf 29139809902627) (lf 1144030862041055243) (lf 29139809902627) (lf 29139809902627)) (node (lf 954875284410613892) (lf 1144030862041055284) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16040911075) (lf 1103490771497566246) (lf 16040911075) (lf 16040911075)) (node (lf 3457353) (lf 936830091722489876) (lf 3457353) (lf 3457353)))) (node (node (node (lf 9740205143286557491204) (lf 3539327) (lf 8781532967083465801750) (lf 9740205143286557491204)) (node (lf 846773498580074636) (lf 8486484142194890063896) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16040714439) (lf 1116998268758032448) (lf 16040714439) (lf 16040714439)) (node (lf 2040053) (lf 101165136265224) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 94561490010123) (lf 7010528450110397169700) (lf 10403111059)) (node (lf 105015777091763) (lf 1117009263874179112) (lf 105015777091763) (lf 105015777091763)) (node (lf 2040033) (lf 9150621005030519259220) (lf 2040033) (lf 2040033)) (node (lf 3195139) (lf 891817184522125320) (lf 3195139) (lf 3195139))) (node (node (lf 103364428988556) (lf 981890277923356683) (lf 1071961177267748926) (lf 103364428988556)) (node (lf 9371810785588483047582) (lf 8486484153190006341676) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 17114587355) (lf 1103486372243030036) (lf 17114587355) (lf 17114587355)) (node (lf 3522857) (lf 909804095509102604) (lf 3522857) (lf 3522857))) (node (node (lf 94569074278532) (lf 126450683117579) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 7527136373262611120182) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040878251) (lf 1103503966308384816) (lf 16040878251) (lf 16040878251)) (node (lf 3342673) (lf 909828289731313684) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 738672804677025814) (lf 1335429)) (node (lf 1035927981061849222) (lf 1143997876691861528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043708269824413548682) (lf 9150503894947532996662) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958095) (lf 1103492972668338246) (lf 1958095) (lf 1958095))) (node (node (lf 11610988677) (lf 83567715745799) (lf 891813891624452122) (lf 11610988677)) (node (lf 16040452263) (lf 100059182432296) (lf 16040452263) (lf 16040452263)) (node (lf 6107586627) (lf 1117012562409111624) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161204) (lf 104457765650440) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 30238247673875) (lf 1116987273641295883) (lf 7305676356389798494246) (lf 30238247673875)) (node (lf 106115288719513) (lf 981879282806980652) (lf 106115288719513) (lf 106115288719513)) (node (lf 122610245066907) (lf 1144050653250650212) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244301) (lf 5682263784414951669772) (lf 3244301) (lf 3244301))) (node (node (lf 12819095703) (lf 136348502523976) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 105557948629044) (lf 5033730115) (lf 5033730115)) (node (lf 15101305041) (lf 134702523695130) (lf 15101305041) (lf 15101305041)) (node (lf 3506485) (lf 7231916387398939181068) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 8191093041535610290198) (lf 2483101701)) (node (lf 11745452195) (lf 1143997876691959832) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849485) (lf 954868679756546112) (lf 121509793849485) (lf 121509793849485)) (node (lf 2105553) (lf 765688905285599240) (lf 2105553) (lf 2105553))) (node (node (lf 1695889) (lf 1116976279532273688) (lf 936839987327189024) (lf 1695889)) (node (lf 11879686289) (lf 1144014369366392872) (lf 11879686289) (lf 11879686289)) (node (lf 12544308434414017740820) (lf 9371900864724097204300) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2089087) (lf 855775192826560520) (lf 2089087) (lf 2089087))) (node (node (lf 18143619768341) (lf 119856096297012) (lf 7674728331454972461094) (lf 18143619768341)) (node (lf 172626681348122) (lf 8043645201829859950636) (lf 172626681348122) (lf 172626681348122)) (node (lf 14832853205) (lf 134703462531080) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 6051207673089068548108) (lf 3277079) (lf 3277079))) (node (node (lf 87650737709102135901454371) (lf 1117004865827602443) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 46734143692867) (lf 954875276826345524) (lf 46734143692867) (lf 46734143692867)) (node (lf 13134604257418382426148) (lf 134702523777060) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3440961) (lf 675621310113693716) (lf 3440961) (lf 3440961)))) (node (node (node (lf 73735) (lf 3375485) (lf 8781442895090918227990) (lf 73735)) (node (lf 97318390292621) (lf 1116976278525247512) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 8486457142587358347328) (lf 7449731147) (lf 7449731147)) (node (lf 2023651) (lf 882786895388639240) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 123154362794024) (lf 999906875724562464) (lf 1543675923)) (node (lf 1387172460461588500) (lf 136347495497768) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1630359) (lf 8265123246295321624660) (lf 1630359) (lf 1630359)) (node (lf 17249067257) (lf 891809487940616200) (lf 17249067257) (lf 17249067257))) (node (node (lf 10671579283) (lf 954863185889493046) (lf 1071957878195994672) (lf 10671579283)) (node (lf 96114251527134608588390430) (lf 8265060173910305767468) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 12913288357932668928030) (lf 1103490769752735756) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3359011) (lf 7231817308207136849932) (lf 3359011) (lf 3359011))) (node (node (lf 55528357437477) (lf 119856096378970) (lf 55528357437477) (lf 55528357437477)) (node (lf 116561924366468) (lf 1117012562409111604) (lf 116561924366468) (lf 116561924366468)) (node (lf 16040911015) (lf 1103512761730449446) (lf 16040911015) (lf 16040911015)) (node (lf 3244363) (lf 7231871355800711905300) (lf 3244363) (lf 3244363)))) (node (node (node (lf 106507) (lf 9060286475) (lf 8191291199919214952470) (lf 106507)) (node (lf 4228259887) (lf 9150593950447406153752) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412361) (lf 9372062987713613070400) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147495) (lf 936831191234035720) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 94562832187399) (lf 7231916400593078714404) (lf 14161240211)) (node (lf 105015777091735) (lf 1035947767908483112) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101239449) (lf 8486511200076538052698) (lf 15101239449) (lf 15101239449)) (node (lf 3260675) (lf 1071961172301299720) (lf 3260675) (lf 3260675))) (node (node (lf 990895282450497676) (lf 1035933476740448320) (lf 999906881764573252) (lf 990895282450497676)) (node (lf 175926223028272) (lf 8486511174787770613804) (lf 175926223028272) (lf 175926223028272)) (node (lf 17114587343) (lf 1103496267847827476) (lf 17114587343) (lf 17114587343)) (node (lf 3260715) (lf 828752500785184780) (lf 3260715) (lf 3260715))) (node (node (lf 56627600613411) (lf 139646433263627) (lf 56627600613411) (lf 56627600613411)) (node (lf 1477224663142154248) (lf 864791190724673590) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 15973761194) (lf 134703463465030) (lf 15973761194) (lf 15973761194)) (node (lf 3473749) (lf 7305793440084505690132) (lf 3473749) (lf 3473749)))))))
set_option maxRecDepth 524288 in
private def p40665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122294cc0a504e949a602f9299102e1db41078011000a49a294cc05f0e2e1d0494c528da51a0852994c05f0286049a993c24305854c9639e874e8df3005c05a86f90ded1e0640b8780a64707c40fa9321838609ca98fc0ef25911f563dc87d4a50f4a1c05a531d80a24c6e1319319838607ba393c7270169474605a848923a21c9298bc0d505854c5695f81aca6270af4139530182864c02988c05f012601dc987d2bd0e3d4c360738122a4ab01a492a530b85260dd2984c775245719bc91547758eea2152983c2ab0705485e02a805103011dce90b8772a60b0d341bf530390e21eb643187aca603017c0c381ad02464bfe39e87588eff20e43bf52fd80aa070415e81eea5f71aac1984723902e1c8a97cc0d504d20b0a97bc8510f7d4bd61a692b6a5e70a4410d46a18d424bc6357884f10c62182935c1ad24d61d623bac83f0eea08b2977c79d25db20fc3ba52eb82a60e4a351c66f0d451c263848800a4ab0a4492a52e990e2201e4318806a43f1cf43be47aba43e1eaa428c85310a14b9e39680b4a5cb19bc33e86a38d461264299884f097a1fee43187faa5c719d409f82daa5c319d416482daa5bf0b2419d52dd86fe489e91387aaa5b7123c32352d985920b6296bc19b06f14b561668359067521b6437886d246948f633782c924794b4e23680d2a5a311e42c152cf82a605ea966c19b02f54ade33a92b6a59701440be52c980ce067c17f813aa56f0b2495b52c780c61cac3b580b50c1e085a3bdc239016a1be43bd52c590b61de2961c1a301a54b060dc85cb042d1da64258768a57f1d6495ec84b0e254ac6031822925614aee0308124a573050c0d646fd80c21bf295bc2d924260cea95ac86f0f554a4e06783788e3b4a4c38e52b38ef64a4e94982aea56300f403a52af90ba1c72956d25b055d46e632a86af23722102924d2490d8d1c36386886d0d8d4aae041806303724a7411c8767255321743bd528da51a1da2953c06325394a960c280b5012a4a1e392885b0e351c1612782ae8e071f5405a87050e5d1bd63b2876d0dea1c0c38787d3250d4a8e39480b4a50f4a1c03c52a190961f3a94fc795055d4a760dc8210a537172c1d083eea53301d40018122a52f024c15692958e3a4a4e42e8790a523023423380d2a51f4a3c05a528ba51602d239ec84b0e794a3e39e928d90961ca2945c72b23c6048a37ec0b50e521bf439e8128a51302d439682b10f2b1c0c3ca5287800e0fa2942c85b0e7149be030926ea507018401f8143250301d492cc0b524b21c3a93fc8390ea149969328764a4fb0634091527b853a0c6293cc85b0ec91d3642e874c8f97216c3e547e1816a1ca437e87cf07cd1c060ae80b50e9a1be642e8726801305743a687510df21c0439387e1016a002420452778ea220e43f052758dea49ce3aa81aea4e302ec161526f81ce49b605a872924d71bf439e81248e7f1cfc41c876aa4d3048c03a92678e72499642d870ea4c71d5c930c85d0e65497e381876c83f31db405a87030e5907c60f8801f03f1059e0448166a4bb06e4107416781ee059a92dc0b50f1e496642d8724a4af01a414e92558382086a929c4cd02354946034829d03820872927c67d24621b12926c021006a07ba925c6c5249321b4386885f90be1aba8d4c08902cd0dce33e91a886e30dcc0668370a48f033c1ba47a98dc2188c36b470b8e161ea291ec33b247a1eaa909d2130f5549160e581cd0cd547ee1a1854f23f51c263848856a487488c918c86d0e1a48c2920c343247f19e435e523d8e1a2134351523b82660c6291cc09b089d48de33f869ea46b19f43635203a4061eaa919c84f0f33218c3cc470790a21c1c3df837ea463213434f522f854a0dfa916c8210e121f041c0522b8cfa1a8a914c1c5006d489e38687baa44b01440f952238d0a1b1a910c1ab0701487e38687bb070148761c082f124371eec3d1c86f0f4548662c587fb10c620723cdc79b0702485e38387bea42b21b4909c86f0f2d48462a686bca41f0b6c8edc6af23b61e6a906c5410d7921164228654a417124432347fd90a61ff2904c68b0dad1d263848748a40f202c41187b2a40b1fe4402c86f1009480e437884ca4031c1c3d382f0a3ff214c3cd51fd85820ae406951fb813605f28dfc659237d47e61a186bc8f8f0a6412044a1893212841e680170f8e216c37951f78a82105422451f58b1647ce4288853103d47c6342835105dd47be00e803307ad09860e18261048147b627484e30201473e1d791cea3d71b948f4c3410d79479e035869707e547963e891e390721cfa8f0c3f30bb2178433551df818a032c01b51dd8d5e20ac8edc85310c907160e281c70cd5476623c80d2a3af151c22551d588a6121a2c7c5550b1d203e42d880ea3a7151c22751d190b61fb28e7c08d08de107a2cec59d0b2e1af28e4c08d075247228e6c469239701ac1d383f2a39310d4233841ea38f1abc1bf886110c61ef28e2c54f23870d1435e51c18cb646fe1a191bd8a9e1af28ddc50f0d5e20148dcc86f10bd46de0e48240a36b19bc35085bf2367213c414c863105146c612986af0f1620fc43351af8a8e1af28d6c5eb233d46ae2988510a3531a84362884d234f21bc43646a58cde1a928d2c66f23471a0435144a9894e12a401b51a1859a0d2419c519f83920a5c111519d840a08b234fc66f0d3d) (ReplayFast.packedGroup 6 0x85639f8214a7b30b2419c53d7a6d201d29eac77924260ce29e9c42f01294f4601a81f4a79f1cc43aa810b035a4f3616c87990f7a0dfa9e5d2bb23c6005a9e4c46909294f1e0ba817327654f1613686bca6d34da438753c385c20ca29e0c03507b14eee411872f0e1e1f549dd53bf855606b29dec7150eb606ba9ddc079000e0f9a97fd2ff257549ce4119272a64b4aec992815ca773205c30b5311821a4c4439853a9a7520dba9dbc6d306e14ed601381eea76718fc35e53b1841e4ebe170836ea75b07140fb53aba57a01e29d4c2a10da94e9e34986d4a74b067c9d1c0ef02754e860c680e725754e7e0218092a7131b4c1508376a6f747742e153778e7a0492390c0e7030a1c7c390873d0eb6048c0d682e126df0dec1b75369a50a04929b3c0d70886029a9a9c3a707b54d2e38f93478e7a4aea99ad26700e94ace13d81b7256608e2997c6af0f860e02996c3ad075619aa995c19110454c7e03a9267233d4c5637186930ada1b52988d28525751df63d187968ec71d8c3be52f3908e20842c5525d808a093c92e52d98fd6211a963c76725834abc04952ab8ed6478c094529d8286467a94bc69b06394a3634d831486270c4c331831aa507039c094527d832249ba004c0850011497603f9296a47b01fc9bb41f980c607e28f0c063251921be340923c89430a2c963449f893e1282435c06b23c121a622d936e8deb019437a4867830e4a0a432c4572655218e13f932c90c302149b4485d85124d4a42dc0652581214e03f93109097061c9c4484980d64dea092c187024921160c3932e908311549a3483f80fe4d2a41ec283255520ee02a81ee80f3017c03c407580be01d203bc05f00ed01ee02f807a8b8319c42e045c38ce2170a107c063041d025e03f80968473020c11c415d810205721f5c06507d50fa603283e8812701fc049440b810a102a1f3c06507cd0fbe03283ee87db01941f6421380c6084a10bc063042d08460318210842b018c10a412980c204a2093c061024d048e030812288130214204409580fe025216ec67505b90b6e33a82da85bf19d416f44bf8ce612fa261c6730985130633984c0897b19cc25e42d98cea0b62206c085081912ee33984ba8b8b19c42e245bd8ce216f22dfc6710b7d20e642988448f4f214c3d3474790a61d1a415c853105520d643188408fcf218c3f3478790c61e1a37dc84b0df51d8e42587628e6b212c39a468990b61a222d5c85b0b55208e42d93348de7216c37947db90b620d23e2c85b0fb51f0e3e287c28f6b1f143da47a18f8a1e823c6c7c50f191dde3e287769043208c410480b9046202a400c82310011fae41187ea8fb3208c3ec4833907e20ca3f4c83f0fd11f5e41f87d6905b20fc41646ff90de1bfa0dfc86f037d1ee63dc883c90331ee440c47f78f721fda40bc8171075205641c88148eb720e43ad46f790ba1bda3e4c85d0f911d8642e87608d5f21ac357484790d21aba420c8610d5d209643386ae8ebf2194357468990921a2232ac8470ca91bfe42086548b5720942d541bf8ebe06fa00bc6ff002d1bee37d80168def1bdc00b46f38de6005a8dbc05f262946b60319366a33f039c030927c8f8f01a497947798cea4b623b2c08b0f8d09860458260883f023420f40a7810e029a3a5c0692359086e034821a844701a4111421f80d2087a10ec0690439088603482208483022c1204733811646da1f9c06b07e504ee033813a899f19e42674713829a4c7a2d4c069233d0cde11481850372020413e806301c2051401e92b10e1e1c44389885b10ba212c379874b0eca1de43998759002e057494e925d047204340d785a9093e0cdc34382490a6e46e298ad31500e94e7612181eea73716cc01b53998e26212c3c982b28f1720fc3c55397868209ba0bcc6330d7905de0bc86bb02ed4e5613f837d05594c360c7806305ce4c329c9c7ed090d4e462c1938f895614aa3bfc61d0ea31b8436d43978efe1d421c7c3970d6a0e3a3f2c7b90fc94e3642d874aa71701fc1278045012549ae030926aa713037c09f8122a70f02240ce9378a70b0a7c9c1c0690bbe08729c0c1c103e91cae0968100816b02d43958839102a15729bfc46b0c8d4df639580b4a6f7036423480d2a6f3036423580d2a6ef4a1c04b473790721cda9bac37d03594dce06b81808f9f020c37e4729816a1ca442587cf267d4dc606980d503014d063e5870e8e4b02d49a08724a6df017c042870326894db6073818d0df94dae97f81b0a6d30e84206528da51a02d29b3c28324b94d9606c9360a6c71f343eec85d0fb94d86045828f01a54d7e02f80b50e4a216c3878079000a07e29aec2bf01a549d6069808702f91ce693a8738a6b713c41eb535980d20a44069535787f6120a9a9c18f01024d4a9aac2e724d14d4e073935185ce1bf294dc0b50e52212c3e7929aa69f172c396534d884212129a5c03b012d1cb605a872d2693205c41d8618a68b114c02f83a126894d1e02f934587f20fa29a1c09904ed4ce699c80b4a683216c3f68484a67f017c1fc83eca67b1244069533b81ae09da99cc729257a01e2397c72f0169049602f8143024947462c491d0a66f4af43f853358e4a02d2421c243055d07e60fc82108edb218c42186548e471c8c3b6533380be089c01f8074a6634af43c9532f828608a413e9268a65b0df4159532b8b12)) (q (ReplayFast.packedGroup 6 0x21c015801b011250740bb552b894a14aaa94c343010e02240be552786865496043808b04e9548e01d8074aa431b9436c45d78bae19aaa8fc1f504e9547613a951b803600b40fa55198d764c4e043808b2625545e046808b27f14806340951290e748044395515aa220bc2a7bc7a129ed544e178869f2a231c2c42c49678c12259aa87c5550a21543601d80772a174c3c41f550986860e4aa83c087011215240be5505810e02240bb5503907221caa80c341057a0e62a3ac49928ea1d7aa7fd49d097553f635d8398a9f7187432354f98cde1a82a7bc8590d3d53d614b81c9043953ce9338122a9e30a44a7354ef95e62b8c1e38ad4a9db217c95a8338a9d7073c0e8866aa9d3020c13d92e6a9cf070410e54e5868a528aa71c45b07420fbc9b1840ca9c3018c0da86f2a9bf117c1d094dd8b960fbaa6dc5cb07d95366042845d1045535e06a825f014d535634186c4a9a70a3c12d81c3048121b6436884c936f534c4c483c9136d534e1e583c5132d534621384231e5d533e33792f1234950c6a1883e685eb11dc36a42ed85da193417a4fe584fa0a047f254cd8076109c04a54cb8a1a1022a64c0550235531e9578094a98b091c96092b0a987208442354c1a286117c93654bf81160a6406954bd81be039c78f54bb85260dbaa5cc0fd235152de37b8710a5834b04388526d80c249b2a5ac05903e952ce02c8036a9631b8c36a54af873e0e748b554ad84f606dc1228238a957093c38e8096a94f11bca534fcf9f9e135c7e5528f830e4a3c093546b83360a641b752438a6e51ac2c54a0181aa029a4fbd1ff0f7d27b61ac924293c3153c052818093a30a4c1bc494b8b4e16fa48dc82110e923a637586bc9177151435e44338c0e10ca443c8e913c2221c50089d113da246c2988887140251dc27d894b117527464438a0111d2278428184fd1176274429994771297041c4a5491b89e62742474c8e90a8652aa474c08100fe020c1a2891b12960b2419f87b10f1627dc47454ab910e2804a54c6772949529e1d783f287bf029413b42dd85ba19442e143d587aa00841ef54a58dce1af2a51c0d7014d528621e83a907ad27de30489f6a93f0b1c3d082d8a93b20044234a058aaa14c42c649bb909e48aa443c9bb109e221c9158a04a9371fec41485bd2933193c25d54978a7610ce1e58432a92b12942675493869a0cf2a48c133291f1a6c277548d8d360c5aa45c2c706a20bc24ddc7ad1375522620a9428a90f1ebc8ff92e0a90b1bb435e54838d3604cc18b54818aa2149aa3fc16b0d7951f62a084150a4951ee2aa8512a8a3514440f54799002215c34f547781020214a258499101251d63fe84bca8e7194c19f547185320dd2a37c84f0d3d51b637786bca8d7207440f87fb10a212f4325869e910f1b8444354658232133aa2ec47b0b15516e25e81030301515e2558526937702040419456910f26ec4f6856d110d4d7615b935c910f1874443880d0f6a1b6c1a3945a910f26ec4f6856d110e198430e86d492d7123c2d14887937627b42b6945d110e01f4040808528ca2744a2589e10a4e25ac0b084930db5512e299944a92d726ec4f6856d28ba221c03e852702c2124c4b586d4892718a431380d30926168aa34c62901a5519e97b8380a8cb26ec27889ec92d71a2c500894b0d2a25ac040834710dd517604080850a5e14f42a294649377517435689bb28ce1ecc4058081010a15342a19464a8cf1a4c04080830c3a1b5c1a3833ca8cb2784a2589d0a8c70d1c1c049bba8ba1ab43498081010a01fc04189f70c0e18244dd891b0c3a0d1405286d50dae1af46b08551068e105419e89e10f66202c289545d810201fc041945d0a5e14dc4e886790d7a0d144a5891b05920cfc3d8878b11d3095c0ee88e8a8bb517404080831296518642f82c9256a0cfaa2fc5770db1517633a894aa8b70204041833ca8b3187436b545792965156164833ea8a72024a28c8510d3d513e235849301a5513637886bca897126428a52d785324b5aa24c0630fa64a8492f92a3001a0842a23c08508be208a93ac54f23f60d0c93a54458a8214aaa21c05503e9510695787cca87f0fa49a08078a87b010c0308093109650ee942871aa87316b42fe54378852011c91e54358a920602a19c04107ee0fa4a18d34100ed3ed67de85cb1f6950be2ba84ab0a494f8e04993e3035d50b61be8189236d50ae0c982e7024550a6255853d0ac61492a13c047085e025a94fd29f0e814ace12292b2a73716d49cd542584d61af21d8c3b3076219aaa11c7d507cd50869328210a61b0b9c986873f041d507e23483f2a83b046ca0dc54d02f9506641c88090a1d505e24c850ea82b13341ed54138ed2083aa08c1b526664994107540f8dde0e4aa06c4571045502e033819f01a550261c586bca80f1a4c371856d0db1501601d83fb085e500e03b930f0129500632086bc8c7718ec35e53ff8c621b529fec38906dd4fee0cf829307120bfc1b753f98c3a18029d8c2830372020c03192a30ed24ec29fbc0d109294fd637286d6a7e7068c1b753f18a961af29f7c6ab0a09191632286bca3b30a4c0d193788ec7068c8ec41eb836e08e43b181eaa7db16b430153eb873a0f9a9f4c61f01a54f9e1a28274a7cb06bc04a93e3a55e1d5a9f0d32d07b54f7e29d86aea3b30a848ec53dd8e6a1c7a9edd2610219) (q (ReplayFast.packedGroup 6 0x570e29b858ca87f0054002943eab731aac27995b8ab7f10841ee55b9ab72009400c84fb023526b630489acab7356e427d95bf063601ac014801911420fe41fd83db22f156e6adf80672b7257060aa88a0ab7356fc014801909f6229c1ed95b9116956fe0128019027a1aac279811b255556f603595bd07f20fec7ff55bd80d639841fa8e5ea557019c95555bb8a624922adcc3c91dd156de090811f0df156d61fc83fb22f156ce38787cb07cd5106a208094ab63041c26153cd858e4f32a19c39d286556be03580691d86449e877822b224943c60348ec721e208ac89355adaa7a0b62ad5c8cd020e236a18dc067063604f427986ab11a64aae77e92ab1cb6019cad4c13f1ced4aae0338e9d1dfb3bf40a181451f8d3bf67e8814120493aa6955821691a7009400c811a913715049d9481b80ce3a04754813f1ccd1a9e0338e8105ce3bf218dd5a90d4e1aac469806900ce00a400c84fb09e622bc46188a1114e1a0c29b858b1036469c36383470636226c44588b507b608141e4912cab5313ec2f888b8ab4f0d44911837f2b4b1f0c43b49e1868a2782ad1c993114206ac4b855a181be49b2acfc143028a3f32469c6ab11a556762a6854f07ad566e12d82c2ab33150c35e5597aa5a4b82469c4f311a5564e035806720ca3bac0a190ce91a713ec03580690052006401383db03ea234c8c291331dde45f488683f7044e235a469c019004e1a2c0fa85f10dbe19dc31a864324121b54268959306ca234caca958f1d62089476c559580d23af4890822b21d5564e06580b9092a009c012959105ae46fc33555918192031c1b748d391a6222aac7c229044e43eaac6c1f92b1700541f748e78452222a469c02900320f6c035806911be235c46d88e311ce234c1e481ab21c242ec2e590d8ab1301ac77582272211561e0358eeb2b0b08a48ab55838032009c0fa558180d2019c1b28312aaff032c01484370a36107aa8fc6b92a3d55f638a87d107f20f9c0038076aaf7499c093557984fa5122abbc27d03f11bd637a8210a43b06340c7921caaeb150c0c05573836a55c61458210a7574eac3f851dfa3be0fcaab7c47707e555b62f294e6aad71b849ff5569887a559e1d4841eaacb1a5436b556385024a8a28fc51f23515586922821a8fc7102c30a88170fc54a0e0c69282aabf01840ca92e6aabb12b41db866aaab714848e755598506085aaabc193025155562a0840f285d4c960c680e7027e4c92aa9c2390f061ee430a5535aa6a1852aa8c1ab2a9f519c352554d82ae0cea4a2d54d11c607744a2554d83ca077c466554b80d2087401680d2aa93213c41485bcaa8f188c34886d4aa87182c2185539894654ce34d866aa837181ca0d51e98de247a216ec3c905ba12fc32786530b8654f416d42dd8ffe200c41687a105b954c6325864d2a61549e2a485a2aa431a541b29520a84312ac29294a709dd506e1e385bca7db193c25b85c2a347105422647eb8b4e181c2de84310fd620ba885c5310aaa143a845c345014a09ca4f2c60903be0aac12c49d586a20e024e0c08d01164fb249dd1811de60fdc8c449098cea54aa478cebd225a0fdc897488990621ddc1164405a626008a11bc75f02b747fc16c4091a84201e2011c023121224ec47889351382549c4f2892111120234043807d0036022c016808913fa25440fb81e521163dfc88590f502b2056c0488235046e101249ac54b126923c6478808d010e275448947a98d221ea24eac08d011626e631a860091e3008c484893b11e227044ea8921005e006c01689fd07ba07cc1e581df220d26b60ef85c492130d0c49d86eb01860304046808b0c02545c31b8379072123e6a61858c804723e4484802292c7151c4dc4023aa0e258c4af80228cab19544b3c80109752586043802b0036022408d817e921323e4484895f8a9a24d61a195469213008c48449138a9e112a011c2cd0cde031406180c10046021c044834302fa05dc93a852f0a86040c49a82db0f421abc30589ac921319bc043808912ce0d0c484895f0a6e211c400817d02ee150c081896092130d0c0438089283523ee30686c491f323ec47c8913121126c629e89b092271a041a195072a86244a47cc8fb0a9a19bc0438089068605fc08191a311f25466427879925c124eea99951912764c4ca9c55478cf251b2aa2d4f705b554e647d86810686541ca9c89131212550e29b869f109e1fec043808902fa05dc2a181032a522432aa0c0870036022c016951eaa7f021c0458272aa7b20b43ce531386824c4aa9dc2c705b554e604380890a9a05fc08b832caa0f0d0ca83553788be1cb2a9ac81725cd101e8ff8778880b101420386f8927754cc49d951886e719bc1ac8372aa57476c3bc5475909e1e643bc49b9811a021c247844a9363023404485670a5126b630489b892770d0c06280c30182008c0438089065a05dc0be92750206045c2978543126a4b843cf87a1100224ec4d69529136124ee337952a926b19bc49a893b127e182ca3a5533864a0d0ca0e552b8c161abaa94c4990979258625e849912c1549e04680890a7e54aaa8cd5272a5254cca8c8920aa67021c0168089048620ec0bb5527810e0224a9389212a5214bc2a6854f0a8627544e089e50ce654cca9a810302ed54d624c84c1079627f2a99c60b293954c625e952f85b654b63d08802a83b) (ReplayFast.packedGroup 6 0x10e479848dd91da1a9442a88570fae20841fe858b077614dc29888db292a2372800c06900d63f8480586431fda08a40338fcb11da1a9442788570f3220842c8884505ca0b644664fd78d4e0fdc3f187231fae3ff6ac18fda9faf01a47f180671f9a56e41138fd71fde21ec47686a50c6e215c80a882108c60a2c43385909faf01a47f18227007e404c0338fcd2b723f5c1bd88ed0d4a215c41085912b3e061c8db4fd780d23f8c13e81b5044e019c7e680c71fae567c0c3884526664d54170870f1ffa49e49c482110b9640527fbc8ed11b21a9429c91f49fcf577c80147e38052006433c83db1af11c8e06580b9092a18d47fb80691fbe401c2e5828b08c6108439187e320011c8e0348fdf0c863fac1149007051610840648027086e10e49d98f2f068a09047f38247254e1c8c41f4ff7886a11047fb93b29ff73c840c38f1c9fef0d1406480270482180274ac03b2501225635380cb017201ac03488951ff23fd47ee849507ee10847f984350c6a3fdc7fd845b1d292256adc8067112a04f4ac983f70a0a1334920d0630286433244ad5b924822252acac42100d601a4033805d07ee01048979065219e0a2c0c380750e1e1c44a2392af230610e404a8fa6ab0f4614abcc3f722f949063538029003213d444d83f724820f6c8be524187ee01a492086432bbe4d8e896934f84524552921d58f2b29490635395b911da490c46d4973aaf2003c1f7489b819602e40358067230a419486784951136427c073812523c61c5445c8075007601047d3844322f122e60358069225e190cac3489b82d6578406580b9092a01ac6ff889a8d4f01ac01480190d4e25cc77595b5117250547fa48b992e6019c08181550d4e01ac4b98eeb00ce41940a088b89f9f453412391569f6701fc01d80950e3e1c6c95e873d104601d410081229e374a14091497388fe0fec35395b900d6019c4b98f1b0e0241c40a190d89e3725cc23f86a700ce3c3c0a281431f9d3c3e0358067205605047ea497388fe0fec353848100d601a403380290032009c4b988b909ea0f6cade90712276037c86c81250e76478c957871526664ac488a916103e6090c134883f1f653b262a095e091730fec35395b9117e1a944278855109a20a441991a7116a3c3c45c8ec90c1a188c4618f118cfa1b0a787c67f0b4e174c2e0822711153b2603580690d2e3a4e2d685ee9d1b1ab429888ab116a16f42d285a71172186c743c4150bf925ceadc810302a6225645f86a5109e1e64970889492d309ac16148a585ce0a24947447f8d4e01ac787896908fe229409e81531cc23a8c03580671cf6061c06f80691d860324063926d05160a2413e8f111dee3b7c369838906e925a6035808501023c2c74685212bc1229603586a71d461a9c03580671cf6061cadc850500d23b0c23f848108f6229473080df027e5724145827d1e2218dc76f48a580d634fc26684cb12d222940d595cf12e525a603580671cf6061cadc844f00d201ac76180671cf634fc0b981690d7a3a3437786330102039c1958f1105c20a2c37e489d814a113a381c70307dd1c060a984cd0a091a9e240847f07f2490437786330c821acc3708e930e0222743538e86913b141c034806700ba3b247388ecb1d7614841408ec5010a0e8420487e50e5e061c74c46a78956141c03386a70a422274741934f1cf91a9e06480c700d6019c78d84ef0b961a6c34b83770d4e25a244ec0290032227427a83da913b141cadc8505099a22747558ea5269f0e84a6f9363081122769a7889d117e230caeec6a5109a469ca3fc34d24694d3e09f8e691cc63a5614585cb0fc70e843f14e8787ea0fe423f848108f656e47748f072bca148427a8449114a25cc0d58ea08e0311fc1fc83f524821acc37086331d26141c06580c700d2019ca2b93910e023b0473c8f091d160a2ca3f47018a0e019c02e934f099a3a1c74a828b2bba39b47288e6b01c202040c28700abbb51fc7428e53030e037c09f95c8a8ff017404080e7031a1c0274ac0671d063a5473493251d553a1e03480671ce23a1c72b93251d314d3e0148019082a0f5a749c0cb018e01a4033805d0b063b247408f1b0516172caf08e9301020634a9a524187ea0fe423f84812b72032c063802524823ba478395e528fe160caf486bf00ce39e40348ec100ba02040c6885d1dea1b4c784828b269d51fe69e8f0700ce39e40348ec10192031c252853f099e15dca3f8e8b10ba3bd4aee86bca8ff34f4a3f55e587ea019c1fc8e790a0a04f40a98ea12b7a061c06f92bb0e761f74af28507264a3a2c2908f032bd70e8420455e580ce39e40c380691d82032c06380250b065794af4d1a91d15579e2e58618abcb020442e926f1dea0a2c3698f08abc706349375241a482577aaf0c0c7004a46a2aefc02900320f6aaeec38506e9575e06480c7070a0dda43ec05d05ce0a2443e928eab9b0d0c08b832aa4831324ae692412bad576e42795d98f320b62aebd5b909ea0cc2aeac1e10ef15466a8c86a4aba70b9c94555d183ca18242e255cd87ea0fe477484cd2b99573e37791f8ab9b11fc95580691d7a571c0338e771cb6037cae481871d394f7604a93dd0219572e03f80851102390c21e8eecab9349b427a8878ab8f0a2c13e8ef30c6e3b62929c6ab004a006427d88af2556564c1fc83f524a63ba2ae2d5b51dd5)))) (q (q (ReplayFast.packedGroup 6 0x1af40b58e8901ce5724141828904fa3b3c7738ed904ba0e1c16155c987ea3ba4014801907ae1084ae580671cee061c22a926cab6f56dc81d8ee8ab6f4db435e94f78d5643fa9b6c025003253da469c0c9004e234c266834504823b42745c2830106019c0128019023619e426686bd1cf205acae68e8b05c24db2a7bc679023527363a382eb0b92226c77749a9936e26a41e389cca53f1d1c2e4929f05d54d3e2999528a53f01ac775889b82a64a6a3a3c5c905d6226c27883f707f60eec035929f0b321d1c8c3529f80d6009400c8fe72b0d226e2e482eb00d600a400c889b0b324a7c0a984ff07b656d48be529f85d6172494dc4f111a54a0ea7b92e0a2cf434c1fc90cea16343641fc90dca07713344695005899a1d1a7fec4cd1fcf054c08d489b89e2226a729c64322cd226eaef917f0e8f054c46945c985d600a400c94150b920bac44d8e5300d23f9c75e8ee907ea3bbc3218ed911be08943a34fe7ab720bac0a98ffd0a09394e0148019282a0fdc1fc806b00d2237c03988af02a6561c8968643269d226e1758fe71ca656e40358505027a054c77595b51135394e80285c909ea394a806c345121d401617584cb0cf256e40358eeb02a640ea7fec4cb0cf240ea7f3c2eb099a577a7d9c64d05b5349642787992a752176173919285d73494175806b1cc2172472982eb00d6217480584f52bbe56f2692c2eb00d6398442e900b07f656f46928e6789fe577a692c06b1cc2019c7e5900d1faa050c7fa86ab117e13c4453856d0ac6230c455922b0a66213c3fd84c290bb01ac175900d0b321724175806b1cc201a47f086431cba3fb2175c2eb07ee172442e8d250fc61c8a72ec22911bd34961fc8d249ca722bc03988de9a4b3ff40348fe3044e237a42ec2eb07ee0fe442e48a588b63eca42ec4f110ba577c802485d89e216647f344d9a6d24cca175c2eb09ee56e2175c5c91cce0bac27c89ef110a04f40348e5700ce394469280c9018e017487684d91cca115472a8187114a4a3c8738e5d05c239a42ebc6d306f1136609e8fe51ca90bae0348e5700ce39446938e5b09a21364175856d0ac616542cc859b1caa39940c3845521da578435e8e530102039c42e86fd1cba0b84aeb42eb93de42c473284550bae0bac4f5c5c70be50bae44282eb13d5175e0338e51030e3952175d0ed00d2395c0338e511a4a349c02e90e705d639a416285d6a1db01a472b828b04fa39a431b8e5885d74a8c95083ef00260e941d186fd05d62252873c5cb05164a8c95083ef00260e941d186fd05d60b9444ac69f0dfe21322e4c5850d4e2254adc85c91cca42c472a813d1cca3f960338e51030e01a472b806b1cc2017432186351cb239a47f284630b961f441f7800f002649b23e8c7d12542478c951800b257542c606580b9092a01a472b80671ca201ac730805d0a0a152c25184cf1caa10d40c38e63010a116c32186351cb239a47f2929a8b931614adc889500d6172469f8eeb02a61414844c4cb2077573c198483ba1fe1af22e4d08920761a9c44a85c92b72009401390b11a8a3ae4a6484cb107542c6adc80cb0172125446986790a964e22844d03b2b721a9c44a85c90032009c69c8eef1d62141426593b3068a07ba81dc8950b92054c3a3d5831d61172644a86a72b7217242c8881f10a21d1c0a58f7302a63a727b9c6a5117d350e0a983308b93032c05c88950b92125421095b90c6a190c7b9870102a6141433c84cb1a864eca7b9c06900ce3af473b8ef31db206d40c384630b96089443d95769a8705ac0b98343066201a402e8ebd2b8e3bcc7748e891c86118c02690e691bb1a9420085cd8fb2215a2e4c6a71e2e3bbc6a295b90e02054c7828505073a013426585c90b9a3b8c3b3c6410d7a0e2c19845cd80ce39fc0c380691d8e06d46a182250ece03a22e4c07f0102392c0b48e9081d309f402e872725ce55dc37b925f0b9a172407480eb041e1bfcadb884d0d3e22fa3b3c0691d8e09f40338e7f018e017401280ad07ca116c1088f130ece1bdc0738e910a4246a244ac6a72b7201a4033889511ba1c040a98505099640ec84483f71ee643b489f90b120e543b633c95b92711439e04092a49ee756e40a98505099619e4380806900ce437431a93b321c242ec8148463051605ccae6816b1ee60b84843807f26d94226adc81530a0a132c876806b21ca56e40a98505099619e4035806900ce18d432193b321ce40ac85e90c70516089c0b995cd02d63dd41709089049e4a7c94150ed8cf256e48769389a76643fe1a18330a1db01ac0348067228a41e4858c2270286222a81dc8dd2b7222540a98505099619e4353802721620fdc41d95b902a61414265867900d601a4033903b223243bc32193b32202572485950b191ba56e444a81530a0a132c38086a721fe43b485850ff91ba56e444a81530a0a132c33c9388a1db19e4adc806900ce40e488b90ed0c864ecc87f95c9908a0b84ae65389ab72009c41dc83b26ab0cc4809c34128d940062d385bc9faf0a249aa491d8f320b7a46ec6a72b72032c05c806b1fae402c24a8635201e01ac80586431fda40040ea901311ba1aec2228f3104ee093c48e48dd80d6402c3218fed00d23f8411488dca02700fc034806b1fc20a2c21080671f96402c02e86a510ae20842c88143030e4ccc3878711288e4abc8048095200f) (q (ReplayFast.packedGroup 6 0x166c2e4c48f29c9166e35d86b50b461aac2e486430192009c76e8eaf1c820d1441d82410b35172635d86b50b92241c72f81531d16234a483c345107713c448383c912291c8e25f80691d7a226c72b44bf80d601a439184bf225e3f84034806b1bae39a225fc4bf00821c8c175806b1f863f142c2859f0b423f1c0c5883b1bfe1af4033806b20ca006401383451f7e07bcac4483b8b42167c2c2806b00ce20ec7e586431fda08a47df483b8d56054c9b6883a9f8f01ac7ea90cf1b6639a27e2c72305d615447e28fc700d6398c7ea4fc98a9e133a7e3c72300d6433a7e2c0cb1f8602e424a84bf00821c8c175806b1f8a22e4ac986352b2a46227e2c18b019602e424a806b00ce01747e28fcb028657f431a8643201e3fb4232822900ea1c3ca6c8823201201fc8034fc58aa2398e0a98e629f8712fc1fd8723041601ac8c2900b2bda39a27e0c2e710893efe0a195ca8997132c2a485049cd31aac0a980250032422408d49738d2e13ba04bc24f012d12fe391820b05d601ac8bc8fff12e639a486c806b22f2465422b8fff02a6019c8388143097d39a6035919502a6019c83890b10b12050c457497384161c8c035806720e243640a1847b22f23ffc0a983fd0d56230e3eb88bf10fb215435247238e460fdc105806710fa3f240a18fd290fb21f4391813d253521f6391813d07f20fdc10582eb0aa239a403392408e4721f41fc83f705d61184105806b00d2017446181950e46561c89686350c8624ec8aa85cb045225ccaf8472384160fdc1fc8fbf02a613e43914fbf85d6082c1fb83f910fa1544734848f2536400a734c7231cc74db403580670d56141426384cb0fc713bcae7869b06551c8e3f18723200512fe0ca858509ee13c445f88a70d4a213c3fd84bf093a126472cd2bb1c2f157440c87429187019c83190731f92054c35580671b22123c28284cb271121f61fc83f704160bac06580b900d6230c43e815309f21254ac348c388c201a4033805d0fc6400c7e48fdf0e4618fc0ca859f0c86350c7e98feb1e5e050c03f95f090fb0bac2a883f907ee1184105806b00d2019c72c917d20e6385c89f86ab032a4a6c28284c709de1a6c34990dd00ba050c43c88bf10fa439c4614e59819602e494d8494841700a400c820b07ae13d400c802904163f1c35583d7098a0bac2a8806b00ce13bc34d832c84173f1c01280191ffa082a6bec06703160654736420ba1fe3964105848f1cc9082e7e386ab05d6401487f8e591f7e06542a3842108c20e1c0348e691cc63f04221843d1fc635f47f79011010a0e841054fc180d2017479a8f251e5210d47998f21010a050caf84e63870e118421085471f7e0654734848f1cc63fba734d015071a190c79a803b1cd13efe210846100ce3f342218f1d1f7e062c7e086431f893f060338e51007601a47e1805d0032009c114827d07ca48f49ce8fc09cb343fc175900508c23f1c1c383bb00d2019c72c86ab0e463f347f18d7d032a3f6c79a8447087a40441d090151fde0214105c27d04520174af892a3027a01bc95080e907de004410586fca02b032405c838d05861904a124fdb870e0eec39184210076398c7f7854f1cd20e361c694089cd301a47f180c901720174161863704864054145923c9cc700ec0348fe300ba0064013822904fa0f9491e939d1fb5396623080671cca3944ab48435032a398c0348e5700ba18d43218e691cb2537c9509562aad301fc0428e33087a398a87fd00507f20bac210846121fe43b40338e51032a032c02e84870fda203ca6c88230aba398c03f85072ad238ca87fd00507f20bac2c48e54a00b0bac03590ff200a402cafd85891fa957ee03595fd00ce3f2c0ca845700ba00a400c96012bf61cbc3fb83d92c0710842435601805200641ec806b0aa210842a096011e6210f429284a52bbd580603580671f9657f40ca845700ba01fcaffc72f0fee121aafec06900d63f8413e828b1fda18dc80755fb819601ac03f80851e6255a48045005a00a3f1aafcc7090d4943fe7e395f90b3e0e1c2d086bd0052006424783d709fe13f487f55f980d63f1c1758551019602e40338495088210d48028fcb2012065422e95f9098a149427a806b00ce3f2c73085511faa13bc0a18693115622bc2aa88c2abf301ac06580b9092a40142218f310d5601ac730807f00ce3f2c0348fe100ba141409e95f10c863fb2afbc16b27653f463d082de9f8f577cafb82eb00d6019c2668ff51f8e11840ca8fd100d23f740338fc71cb601740a1815510f257c43218fe8abef01acaef84cd1cb63fd41fc8ff8abeb00a400c959cabe719a433184eeabe308a413e95ef904649b4387800300e9439e873924eabdb3884af4c3fb1c2557962e59572ab9b06e40fc55cba77a01d2ae4c60903ca0b7cadbd53d0b894a7e14192a6a077089ca084ecd849e20fc98780749d5b0a9411495ae90db21b49154e3b8a8e0f5a6a1c01929ca1af21f2c27d036a093c91e809707ca1c7c4e6c76904211d1e11295768b93032401382430482172471d82451c7d1726123824f1d59166e1258ecc870f00a400c867907b50bae2e482eb0e8e0e1c2cc859f1de2351cae786ab1a850e1e3a382eb253e0e1c78b8ef107ea054c81d8f06870f0bac2e48747253e032405c806900ce16542cd89cd07ea56dc09e815309fe3af473b8d391d3a) (ReplayFast.packedGroup 6 0x1c841fd8ead04163abc06f8145007a040c064806b10ba0dec76484b50a9a04340c087310e6e4be4942871528564ccc8894ec9841638ec39083fb066e091c7568eaf01be21741bd8187028a01ac08180c9017201740148019058618dc32089e107ae57b48c791970d7a0a2417384590a924a2c35388849d5b01ac03480290032375c756913a9d5f01ac03380290032364c8388eadab3a500242ec145007a01ac0c39301035a0b9c3ac918f0e6a043425a95de8e43091c19b8e3b041601ac0348067230a451483c80df0e420dec1c4885d26011c860358721214e01ac71080c7004a50042a191a88e43019c0359079028a00f4734806700d641e403491450192031c05c933322320b0c13494d304863edc8a88093066a1c848c94e6981be4da2730d3692561397626483d6928b150422548c7a56209f492c42479c76082c0a28247066e1aec35a85a30b0a00f40358067128a231c03a87150eb606bc0c381852035231e1a18345019202e446349458ac65782136c08f02ed091e19b890f048e082c0818177048e1aec35c86b51c76082c13689450d4e237c734838d12d125160a2803d0192031c035806900ce451483c90a72232061c11391b7263e0dec17082e706de464a123ce3b00d601a40b782471f6e3e3435389451cba3e824a2c06900d63e3435d86b9019202e41c688df0586089c1338f80921f0cdc71d820b028a040c0358067230a055435388ae848f082c0b782471c76051401e890f0d4e01a40359145019202e40138345068609048a88945058645b24a2c145007a5312487c187019202e49f18fbf04860d0c463c2c31cca39a2123c06b00ce419483c8f4b0d4e03240358067004e0d14120890f20a2091c12588c6866f38ec10580cb0192031c05c806b00d2019c19b8187030a06240c59065208e406c835907b1cc257841c283750ace05bc24a84211289398619b818700ce01ac0c5907b030a406c6c9859d00ce01ac6c980cb017212546a1cec927650cde71d820b019602e46a18495066e39847568eaf0a9e4eca769c73d01be212c0fe86fa9d8f025498792b09d5f040c35b81809d5b032c05c8495028a01ac033805d087211149d98d931c3e021432186351be2389422f95f09cc3032c05c84951c7601ac10580691bae39847c68ea3888a4eca730c06700d601a482380df019602e424a8421007a233219bc0cb0172350c24a84211c76082c0a2803d0192031c035806900ce017419b8e610c8625148238f8d224a02540d6871f06f60df439e9139275e212a4a2c643128a560c7344e7ba78650f24a2c145007a0324063806b00ce017403a870f0e221c5c94292af0f2a02547a58fa11096218c13e82b305c24dbc7d748cd812a4ddc38f48c78d761ae40358e651cc6440245cc0df02490cde06580b91a86125471d820b028a00f445c87150eb606b41bd803d028a22e438784430872040c064806b00d2006401389691cf621ec4f0816f118e07bc1208ea3066e447c12290ee866f233433a806b128a423419b90f89d4701ac0348067224a415c8b0910101be52bca704e7b8d761ae435a826d1cd125a606480b912d139a6756806b2b5e397e113910091731aec35c86b5019202e403a88b904da397c1c689689cbf3ab40358e689a8738ec1058e5f0eb239ec95e814500d601a40338d43208e3a2e06f93469a8705149998e8b091e15243768d4291a7167c4694e8b80d6006401381f51b8939ee1058103286a398671d820b028a00f43ac92bd00ea1d5c957806b0d721aec7308093048622e47318e651d5a39a6ad793332201399600c93b49cc7032405c838d0585398603580691f1a4ac43218fa09cbf161471d820b028a06ba71dc06b0416019c73d80df1d4604fc0c392bb0e7a1d6471d858500d6019c73d8187027e06ba72ac759035d38ee03580671cf6082c751818701be04fc95d873d0eb21cec71d8f0d035e1a9e2c486a69c77032c05c849508424abc03580671cf6037c0348ec30206032402e802713c2166c723844308723c04785804b073e1d3c1208ed28e9f020c0dc86f68b37010c04a44cb8d7e0dda25fc7350e9d0bae01480190a8a38ea136c019004e4f140f7420b85d6082c25f826d0996166c06580b9092a15443558e631caa3f9409e85051077152c3f1c4a3099d166e26584bf04160bac035806900ce017469c8e5b1dd63af473b8ee908c206541ce86350c8624ec76c85cb07de1f5448393c71c85132e25f820b00d6132c7758ee907ea3bba265c20b097e20ec2cd81530d56132c175855100d6019c1368505098e1f8a72bc06b1d423a9c1fa8ea29ca30fd476349159c960fd472247239dba0fd4771426d897e09b43918e550b3639a2483c07f04fa1cba391c26d097e3a72136c723097e082c175806b031609b469c8e5b1dd63ba423083f5073a3bbc2cf8907122a390c0b988d2922b017403f95c70e5d241e0358eeb08c21f541f785cb0c6a3bca136c4bf00d6166c1368e691cc1234e2d086bc84db1524136489b80ce39e41fa8e7e84db0bac10584bf0b361c8c13686bd0b42226c41dd5bd1cc9166e01280190cf23f9c693426d80ce09b4728815329ed09b6230818b0b3609b435d86b900ba006401386ab1cd238cc87681ef00fe47a49be83310652478c09e82e1024d09b600c802704da07ba2cdc5510d761ad42d184610032))) (q (ReplayFast.packedGroup 6 0xd1473142e5827a091c10583f709b20b944528e5d1172190c86248b980d2397485d8db101be032c05c805d256209f438792851d5a437c2cc84950c6a111421c93b321c2436c0b79447031a421a452c2e509b2091c1fb820b007a04f403488a521763db4ac188ed2156108432190b704563b32452c4d90c860b9426c8247041622944768435084204f445c88cc91db032c05c80290032125427f83d6919b00f406f8f711e16560c85648b9807a037c958870f11723ddcac18085074253847b548b9a562243c38848a585ca091c1fb820b063604f406f90c50d564ac4114827d0e1e4a143ed88ed1d5a50ac43690df21ae23cc36990e108c6579a172c4d9048e0fdc105803d027a037c06580b900ba061c172859f092a10842208445086e3c0439b86431f3e22948b142e589b2091c1fb820b007a04f446687371ca622e432180cb0172125421c8e5d030e082c06f824700ba458c31a808508b60e848b4828b25161c9c41182e705ca1bdc0da93ce9173032c05c849508421cdc01e88b90e76478c9578715012a4ccc32195831ef9394e09e8029003216142cc84ff0e72123c1eb4739830e037c39c8ead1ca539761c38e5c919b136412383f7041604f418d84f9030e00f47348f01019602e424a84350842061c01e80df00d218d43218f4b1e1a23347c24f0d80d23d1c01e8f0f1e193d2e231845b228d3d1e03f80851f1d3c3e034802900320a047c993dd096a0f6a786c03d00d2017439392a3255e4af404a958300ea08ac7bd4f01819602e424a842100d201747c586350c8601fc04a914322461c6c2318281104539a606580b9092a061c06f8069088610e46ea913d0c6a4054042914322460a04a6044d9848e0fe41fb820b007a0c6c09e8ec91e023c3426c8f0f1cd201d480a958321e13c3e1fb83f91d921cdcac18e692666405488144d9ab06037c78783f900d23e4426c8f829e1f1aac1fb83f91d9200f406f8f4727ae3c3c8784f478d560fdc1fc8ec9007a037c7858e692562440c787d4010716398c73dc2431cf53c361fb83f91d9200f406f806b00d242c485f8f0d1ef2560c78590b49e1b3c34ac190b49e1b01a485f803d00ba06d471d843d202a43a48648085074252dc9584f0b836a089c03f93330e1e4a1493c94e125760f8c05782109e03091c1fb813d00d60824afa90b0841357d42a782089dc71fec25d4209848e0fdc1fc8069227e061c105803d01be032c02e80290a86107c8cc808508b60e84092926d0e761d0c37b87d504120fba764c3871c3139569ed873a927709f493648d98dc21af237dc8210f810c6e105810325560c6c37d8eef0416019c73b80df1d3a061c353934700ce39dc0c38e548df70c6c37d88d90e861f541238ee9073a01a475e806b0c6a24ec23194dc91b30c6c10580671cee037c74e818725751bee1058067063639dc0348ebd1a72091c02e8e5d1c86236421084351dda116c1d08e9d040f010c03f80df030e025438f871b0e7a1bec41182070245236606580b90052006446c4e5d819602e400c8443092a539437682eb0d7938ee014801907b1111e0148019088e397218dc24707f201a418d8e3b22664cccac1910c9c77082c01e831b00ea190cac19242863738ec18d820b00ce1c3c942824707f2434c8338e8d830e398606f92ba8637082c081806702aa1c44957824707f20fdc01e80cb01723b2424a88af0842110c7718e610aa20c6c7b9884f10ae20a44108e8d0b153b8e04a8f469d931c543ad80670b0a1664730902520d23abe0c581ae9cc3082c387928501be398486a8ead832a4aea730ce69041538ee12383f700d244b41fc917d0e1e1f6c03586350c8624ec8aa84630b960a0430a490f807a531a46cd35b092921760da827d24ba1cd41bd871f0ed2083c170832a8e6b093c0494721832a048a1dec54d0fc50cde0c98fd6848f38ec105806b00d2091c86790bd066e431c1de87350e4209a48598227017201ac6d980cb202a23642a4849511be1204872472180d636cc390473580d636cc05c8019014e1c862a79014877b01ac033902b01be01a485e81031e1e00f402e802900323dd403f87210e3e024c04a8243084239948599333036a1c4437b9261077a043486c84b507ad1c8603580672056037c0818f0f007a1cd408684b52bbe190c86c83fb21c90cde10582471c7601ac033902b01be040c7878069217a4ac4387871124c24abc01e805d021a12d419b90e50e4243641e283bf012a1d3c7ba90c1263a42cca708085110210e4871472180d600a400c83d70842110c04a8f74866f01ac014801908f60fec1ed90b0848f082c71d803d00d601a40338145066e091c39080af0162061c0c49065208e41e482b83fb0d4e4ac411490710e1e1c4438c86ab24f249843fb885d096a043400880e3041e48044f784ff117d217601480192c060f5a390ce3b04160514035806900ce1c848a2907922da1cde06f8e608e4338ec1058145007a01ac034806707f61a9c0d78759257a1cd439b92b1208e1c8489d473780d6019c8b090570e43577c06f84b50219091e1238e3b041600f40358103019201a403387210d4e1cdc6ff912f20ca243c0c38fbf0a9250d4ac4944d25f11cde39086a71c760fec123820b028a017475781870e6e0e240d787590e7a212c17083270652140c92946a78b0a1a9a39bc2471c76) (q (ReplayFast.packedGroup 6 0x21e412383f701d201a42c285990b42061c2e491410e6e1ce22e4c585041604840a0824707ee081c06f84611d5a13c43a184f7114e206445f855d0d861a922d0c06900ba437c85d819508c2190caf890c4824303a4103820b01be0c6c12381030032048409f881b110216842cf8d2f0c863a6c35e85c91a5e1c8a440c20b01d2048409f8e568e471c8c71c412181d2081c18d820b0242206e9f7810307791d3e2a684ce8243081c09084f7117d048610380e90416037c12384f1114e1a9442787fb02420fd422a87470b0a22ac2b18f07032a3962090c2070d4a21543eb84f1114e10041e488b481d3081c18d820b077603a43558121027e22fc46e831b0d56081c1058121027e061c06f803d0e9e141425a93108e9f1614090820b06361aac103813f030e037c95d873d0eb206c41bd8330824300a400c83db06361aac103820b048e03a409083bb0e9e230c200474f841600f4278820b048e0c6c10380e902421aac13191f31ee51d1e29984990975098e06f88af0a0a164425a8e551d5904861c380df0206032c05c806900ba050474c8ea71cba190c71c8e9b00861c8c24a84210242098a391c0691d3209f403f805d0b0a234c2cc881b032a118448386fd10320b84173855f1d3e1afcaeb46c3909e14cc24c8ee288ff48c436140e9841603a409f86a7030e22e21f2c1b50e8d03a612383f9070e0c6c1f287231c72111c80a8e9b1c76108421e8ea5010a0e84131824707f201a474c831b0d5634b422a82070416037c02481b5044a538407487ed032a11fc243472387ca091c014801926b60fe471c843d1d4a0e8421084550b0a121c38ec93b0fdd0f9610582470636081caef84c900860fe41c380691c76108474c86ab0ece560c74d8e9704fa0894a55438b8e3a025a090c1b504fa089404b83e50e3e0484a094207840e13d4aef43018e0e1a92172d4c30b25098eac18e96840f0b9418d813d0416037c12380cb01720e2c391888104c60c040c3874f092a108421c82071c8a4d2c2cd4207819602e424a84390842061c06f839d0096081c23188db255e025431a8e4e840f032c05c84950872061c03482071c7a390413e95a0840f032c05c84950842061c034805d040e568475d82811199220e32d865709dd1d3e09e88810602037c2c2859909fe1d3c1ce804b1352061c2108439110611849f28e4c910701a402e88831d76081c7204883830e037c03493e51c7a238c726474f830e01a47608edd1e0e09f4441430186021d3a441c46124d90c066978883070a1ad406480c70c6a3aac23188f32bc25644290837506021b52441c0cb0172234c24a843727651d3e06f88830162118c97f874f122a4dd431a8eaa922b18d477248cd8c6a3b2a3a7c6351dfd098e12382e50e4622041c5813d0416037c131874f08b6220e06f806900ba220c74c8e9b1d3e09f40c995d29107037c034805d030e220c76d8ebb05ce0a24945488381be01a44418ebf04fe23b2441c0df12291d3e034805d1d4a3b147708ef9030e09f4173928b08c618d478a4263848e0b943918881027a082c06f80c900d2017401388831d4a3b147818187073a012c46d92af0dee1d3c0da8ed51d6e0904121826301263922441c31b048e0b94391838b027a082c06480c700ba006422d83a111060e14466816f29ca10841b782e112761cec425919f1d0924ee3ee840a922b061c49d48cd8d76220409e80df019602e4034844d092a13fc4668ec11dba09f475088ed830e49b2466c6bb1199220e12382e50e4622041c5813d0416032c05c888311da1254487c54f089923ce0348e991d363a1413e818d2b4123b62cf85a109fe1af469e88cd889a26a2441c45b01be01a444188cd0b32234c6a38d331a6e238e0ca893a919b032c05c8495088a238c0c388cd00d24ecc699827d1a6d238e6978d42919b116c93648838206032c05c8883092a11140bd488380d216644698d471a6634dc695819504fa49ba440c8cd114a02144408445087235049d94881914a032c05c8495110213fc4698883078a34f2466c8a50102021403f8d231c6e3924abf93b2914b01fc04180c9004e229471f8345048122960408085003205bca7284391d1d1c8e12382e507161c8c18d8e57030e04f410580df119a49ac06480c7004a0dec1be8efb114a02140408f131d2246a41b783750a42187418088df8dc21b52452cf0500960e740c388a501be017446d92af24c21d3c37b8ed7036a3ae408683c5012a4c7448a48db8e764aea466c2e51cae061c09e820b0d4e22e60d7818701be4bfa21fc2e128d50e2e172831b048e082c3218e570d5610fc35c86bb071625a47318e7b122910fe12382e504160c6c3218637119a118c45285cb1cae061c09e80df003210fc7828d3d0d4e500445c808300fe22147688e450a8e535a45cc28b0192031c02e928b0e5e0b8417387b91dea132e30c8389099510fe12382e504160c6c3218637119a118c45285cb0d56395c152813d01be0fd41ce8d45280210fc45c8ead23ca0fba45cc24707ea0b9478b85951172237c4718ff70792152c46d443f8032020c03f80851dae392c789843f29ad22e6105824705ca04f402e88b913f20f1c2a789bc919b3c641fa8f0891730a2c2e5846301be0e740258ed3106e1864915885525da08c40da801723c63ab4a15886c914b01a47288ec089b3) (ReplayFast.packedGroup 6 0x11404b4d2d8a82468a4fcc6792a7127ce23194da93df14c4a3d486188b6218242dc28710b5214e01d88528b1f14c42c7472380b21c8a264c19d099122762a7889c937b1bbca80496986a2488a48ac53328ed212e030884a920f172c44348cd8dca233228fc19d0a3d091e2ed824691e71b84aa348e78dbe4822399c2970e651bd62e586f491c70204041945491bb11e414d80d291b7079412b48d38382086a467c1df119d23361b29564918f077c304894a91870a4411048bf83be1824117894b10521dc245ac031003a07d2457c69327e922ae0e0821e914f208c452c00f07cd226e33483189117499c03b4885828a00f4a164881848a4e5237ad43f0de921e623c81a30da6160a42ec1b92ab1206e2bb94568ecf1b8c36c473987960f24569473799ee0f2c66c459f8076167a28fc0ff0a3d1cd60da8289041d1c8e12d93188df3129429346cd88b248f2361c66b265a1a9e2d8803688ff19f423f45c98dde191a2d0c5dd2add167e96080748a4703fc29191a88b2b449c1148e5e899311c42908582888f03dc96444098b66104c2fe43878a920d14a42431b86860bae3728392848f197c32c8665248a0a4410e420b873a1154a13871f04134a841f342078c0e16f2090c67f0b4e552434f40e98b4e2252014c5cb2ae1002603380e9048e081c00480291cda019c06580b907f2048424a902c82430fdc1c3854f27660fe4033902c8053002410380e90636091c1058103041200a4131802905d6111c222812085d70fdc1c393b308420fdc1c3814507f2019c06580c700d201740909049087a405435e907d20b6021422d83a104fa4ac438787c5104610240c4818b0a0e41b483f86cd0b0500a606580b90052006424a83d902410826004820701d2091c1058103019602e4014801904120bac24a812107ae13240c042eb84160824004810304c7153c0c0420981d2019c0348e711a520024103831b048e08240908e7f088e115435386ab280227bc73a827d1c76108435e888500ba1b84aff89f31afa09860c4886c8413019c69480cb01723a8c24a4009840e03a4123820b0196031c05c806900ce017413083bb07ee012c44d8e711cda082424a86430c6a108473a8e8304fa118c2e5826302de10e47358e7d01c20614004850d2a6e141c74086bf0b05098e03380691ce2190c73a827d1cda108410486bb00ba38d422692a505d639ac6be95e10a423a02130c31b040e019c07482470416032c05c82611cda39e41318e7f092a397421084351c6a39f4021845b0742025426cc71b07171f14205426381d2019c0348e710636091c10584552b0639bc02481b5071639d413e84d91c6a0d1413144d98d4e093c806438b8d761ae426c42618d761ae4033810300d200f41fc82612092560c81e8227205a567c999870f0e224abc1c5905b202a398c7a783e38486024a1c5d27900ce01a482481b504fa08441f187351e9e05bc80e808101c25382130c03d00ce032c05c8069092a10841308e5d0b2a408479e86432b06408c80f822b049e09f41c5459580ce397406580b9092a108403486432b0618d42ca859f044e08ac820459f828a00f4034806700ea1c3c3889279255e02547a095e51ea516560a2803d00d2019c79f90331d8e40d2130c067019201a48149045028a190c31a905520ee08a413e92b10b961c3c93c92a72ae6413c1309038840f03a418d82470416081c2ca83f70b3e234c1c3c067070e36422cfc3f7007a166406480c700d2019c2cf80af0b4205140c4818b20de412c3219583070a0dbc82e903f05c208a4a0845a1815e019c06480c700d240a4810902f1cba1aac3219583032e3cf4811901f204e08a41c2836f05c2504409e885c8b3f0fdc01e859900ce01a402e859f205240848178e5d0c86118479e902300fe09f439392af2b061cd480f459f87ee1664034806700ba05142cf85a10b9241d48228f4908c2190c0b79055203209f4958808124b11726033806900ba397421a8f411ea23d343218461010a231c7a245a180ce00a400c94e526b63d222cfc1450d7200f42cf858500ce01a49f281af27c610843ac8243257a01d47318e650b4208a411590328b430fdc033802900324d6c82a4595840e166403380e9048e082c6948e811afa234c2d088a50b2a38d22d0c46100ce006472e94e502de39e421084391cd60e7473e80e10a1a102493b815c8b2b019c0748207048e16647408d7d08c2082c02182eb80ce01a4738805d0c8639d413e8727255e1cd40498e6f04863992131c2090172019c02e801902de029c735843d01c239f473683a1030a1be2104c0c900ce009c041807f1ce638d41328240840f03a410380670412560c737420980ce03a4103831b048e04841c382eb0d56082c27c87671cea01a47388225111613c4ad54207848e03a409082eb00ce0c6c105810307f21aac816959f1cce03a4123806707f204841c3831b040e1d9c82d420781d2019c12383f900d2239c824412180ce226c1fb83f920e503a6123806b01d204841fb85a12162082418d824702420fdc1fc80e90b421aac7648069227e082c0a08207030e1cdc2e49165233616543b342098636091c09083f901d21684355820b028200f410381030a0a3dcc2518857099e208410482628b43081c10580e90636040c06580b90b42125441d93ee8b43081c10581210282))))) (q (q (q (ReplayFast.packedGroup 6 0x1b8436b487d905a21f2937c57f0da949ae3709564a4c70a0495648958d02225292cc3cb079232127f6cfed19dd494e05082629e070b1c7814fdf83ca3f7a81ec1e12079408e0f29022a48714dc2988ce6903f20ac40f4fdf9fbe2c9a91cc5a70ed948ce0f292318556094a763c1070ebe42ec3fe8ec69f3f14dc0838f9ea45f0eec2e152198a6e407a90ac969242748547d9520f8a6e14c467052098a6e14c464652078a6e14c45e6520583be282a8f9c3c90e8d46d691091ab93ee0b6a2e7c2050b9d468e0a6817aa337007c018811a846f079411b51999012438a8cbc1ab28c546560ee8adaa2db079416e516987922eba8b2c1ab144d458e59f81df158d4586027811aa2bb0b1c89d515b820e3f828a8c0cf092922be14d88aea28f12b47a351458cde38f27e5c1ab1f961aba8a1c4ad0cd523e60d588f8a2830f1424092190e8d202640487fd0e8d44fe32990a6a27b014c0bf513b820e54bc9a742e589020b9289cc5432951449e1e28fc6a247153ca54511f8a7214dc5df5113906a21c4364510388f615442c5510182ae05ea87fc107269d43e618f948299bf154436c4cc19982337a878c3c5090212ec21887e90ffd43b634090eca1df154447950eda8f21d1a874c3c50e8d439e8fa869ea1cb041c52f50e3893246aa870c133252d337e66f85390a6232da66fccb90a6a337a86fc64b1f8d1a8635787a105b2193435050dd8932543a86dd2ab0012570286cc2c70d020bba680c5370a66340286bc67f17e14326155837ea18f14dc2998c64914300244504e918a663a42862c53119c9430e33e86810cfe30e2860c47108e63f0a85fc5390a622f0285ec4a31e8d42ee33a920ea16b14e42988a6487730ee401b50b3821a498c0d750b18cfa5512782c4970ca63c12853c1dd05b139660818e58a11b182c71e4f059e0a133a844c1570a29421e0ee8fb2a0ff1a047b94fc38dbe3f0a83ed22b20f746d442786512bb141e632695aca0ef181c42350758cfa181ca7c491d923a1a92839d53d129541c63048120a0df07945bb506d8a7214c4661506b83ca078454b5069a0d214d42988ccea0d3340429c8cc6a0bb1a642d8866aa0ab341c2988d12a0a307940f08a9aa09f2f0c29a8bd8a097214491b414b80e6052a824c54b01420f4c22750478cde38e275fc6ef2a4d340e3378ebe9993340c29885391991340e66885351a054116240858aa07f332c29a8cfca07b079454a5039820654ea81ac1dd16091b0e34b86c2a06713d4540502f9a2a14e466b502d8a7e1294815c05900aa133a814c35110d93e3633a8f8ca04f0aac8e3502599d22da44638af0a04747fc7d95021984614c4612501f96ce14c45b4501d8cea20d2383c7070d3d406e8fa922aa033182441a496792ce20ba80ac1e503c22a32808c54f2471403e299853b19854036299853b1781402e10d85eea013041c25e50078c0e0f2c7e35005879212ea801c82b0f7d3ffe02c83da9ffb12647e34895858e22527fbc3cb29353fbe299853717b13306299853b0a6e33027f6c5330a6e340a7f5c1071c813f9ead6894a9fcb19d411b4fe383ba2bca7f0d52f09853f7e0f08a9c9fb714ec4124fd58c1207947e9c5a70cfe46d27e8c2c70d0e1bfa7e6c347245d0b960d582e49f971f0c9834fc78ce653fa7e2c1e51ea73d4c8d24fc38d161b527dfc47b0c1a191a7dbc1e51f670b1c16c4f9f9fa21aba7c9c75f1056081a7c8c0d905853e36a4f86ae9f170a941374e41aa6239027c1c4ab291d3e0610391b3245526eea4d89ba9efb119c23986469ef307844a547eb89021faa71fc6070241130671f84c09ee719d43504f71a93a130a7b5d1dd0b7d3d4e16395da9ea31a5c3354f4f86fa1b044c24f4b8c961b1a7a4d4510b193d1e349866a9e8b152c1e994649cc7398c3d74f41868223a279fc66f0ce22faa79ec3491ccd3c6636f8e4a9e2f00244cf4971801225c278ac3511ccd2536337867512993c4e14c8f0f83360dd237dc6fb07053c360ab94549e1700cc010811a9e1300c48d44f0782ae05f2782c10305b53c0e08382da9e03041c3514ee39dc61a9277fc3311b7d3be634283510d893b96081815702fd3b8e2a7884f0ff6516a770d35d0c8d3b7637286d49db71a5c2f74ed7a4264f6276ac34d2456480c9ec4ed3a40e512a768c801105d3b36970923324553b2e34885ee9d9348543624e418d3e213c3cc87fb1c813b1e32984bc9d8b576c3524ec1909e1a9275fc8350ebe213c8ff8fb30d3d3aeea4e84c09d6f1aac74e4eaba2b6430c2c4915c923b24744274ea78932442a752c499221619f4a294ea1895e19aa74fc68b2ad53a4624c944b240a12ea747c34710d93a1607b84ee9d0712bc09b948e9d03526c4274e7f826e39f625781009cf700840fa4e758dda168a739c6570d7939c615d827691d319dc4744e6fa8aa484c3bc4e6da5ba4f62064c0c9006d39ae02c844e9a4b34948d24e6990061e84a9d4e67a8ce4692731c8512455397e337867317a9397615e85c89cb3075416f4e5780c24a3a72ac31f0625394e004892c9ca31a343354e4f898654b416f4e4d8012263a725c68b0db139260e181f49c8b4c0c3624e41897a38fe32982da9c7b19f43504e39a5e21a925cec67d0d022e7271ac69729d527b634289ec9afb01641ec4d4380fe558a3f5c3c70fd5025e144930c808b) (q (ReplayFast.packedGroup 6 0x593e004886d1349593620185fca4731eb496f4e5580d2019c72a40eb81d6037c25e508d859a0bba71dc15725a925362a691f88197032c41dc68d1e2d032e34b800913361a6c91c8e53001219ec4ad82c71c76032c41d81032a89032e91c868d0d26253400489a51326195c06580b9092a262429c908d12020d043778e5d0d7a183429f847f202715544c84e3b8cae38ec1dd80090a96265c09086092026240291cc68d1e2e394c34d800912b619ec34f884f00121a344a68697058e5934b279651131e126491c8996aca300244c8564f8686195c2a1946cac9b00244cd564b8d2601ac03384ab0aee13ba782c79905921bfc41a852f1e09592675e85cb1dd5591e166834905dd59160ea823304dd264e0048992aafb1154abe564385020aca746c13f1d195906052890e9c971b7c72555a98a7a56a29eec54327b93cfe33a8f3e81d319c4074528b80c24a2a90ec185243949f6040927c8fa301843e8563f87f6010403b476b8ed61c5403a8005042150c60a1957d07f2478c0928013000650c2b1ec0812bc5406633890189237162c48d86c69ee319cc7b8563b8ce220d215ac2bb056a034ab1ac5492c6a58e6371856d0b4558de29a875e9c971a2c36a82a11c9558d631a9314ac6715cc2d15467a8ce1a7aa34c62728d158c62b8956aac5f0da41b380d2a35746acabf562d8aaa488a738c0991ce158ae2ff87330bdd58a6043808d0899589e044808d0a555896a53941f0891588e09b83189d43539475056218cd25232b0fc2c9069a1e6a85fc09b0895413e85f904ea89b150ca264ffd8a663ff2064c0c3019158763a68710a86b0d0ca1a561b83460dd2a26d44d0a5650bc0ce80d2ac33119c24a5617830205f407894c898ff0b548d44c3b987631fab0ad12b044e3b9a8a1c69b22851cae088872a9d4f2f3c3a38bd8901320247534ec9869a3b243bc55c78c42571c32356138c4217faad4c56328ad40368068bcd0a6a2efa77ecefd1d3a56a472d46c389461b0ab08c2c92bc1583e27c8330a3a7123c8e9560d8e8e2cfaab8c1dd2ae1582e122837eac13186c2ff56078c9a1b1ab02c7792c0709149ec56018c1a154436455ff82320602afec23327b156461199590abf70d34ab855f58d6a0602af8c34d219157b6af68ced0a7232f2af6c5370a76333aaf3c11500b54b66240853725b210c2784cf0904815306a608cef0a763342840c08d2101579629b8af8abc30d3419d55dfa35203c413155db967a14dc5a055d78a6e14e462555d3816e030c1614315862a438419855cb8aa252da9eec16327b954ce2559532a7234e4429455af81a256baae3c28f052a17faae0c28f048156f61028c68a2a302ec8a85271819a49c2ad7c0bf05854f4e02393d2ab57066407b813aab4318dc2ff559f833646a2840c3a9006d40c684085892061567615e8276ab2b1eb49ec5593876a107a3cdc79b05b151ee363922328f5564630685fe8a171eb43b6850b0675397e33a8e5eab1f1e843bc5589853a0872ac3c47507e5560e0af817aa9171a14a454c3b869230eaabfc34d070155c686489f70ef1459e8b38e9c8efb3ecc3be948aaad3058429355598012519446b55158cfa545491555498d3253943354c03869a300a568cabf06922b42172c53905c9551e0ee8e6eaa730d641a68ab2a8cb5194758958f21d554de252944caa5f19f4915884f0f320d3476a8779048a1c1aa96c1dd0ef1490e1a68c609fdb490c7f6550f863203ec3355501817a02ec1ba4ea18d363a82a7fc6030c420902a72c2d329c94d9e0299366a9ef0bec33554b789565132a32d4b728c9539616a8036a9c311ac24a54dd8012235aa6dc29f0439535e03195f0a98f192c25d54c5835614e4a624c0386b2300aa62c4810b25530e1a686c726060cf2a60c5370a7232faa5bc22b044a3af2200c481080152be1a69550a9571a6c25782d50cd5527e2a8847ea4771a6c91d549d814a244aa41d4910a0939161a68e450679518633a9460a8f71a0c61b5479869a493aa3bc34d06715196890958f1db1518e02b811aa8b70d645fc54538a86058429554518272523a07acc6b0aaa31c2079c0f301ea19aaa26c5430a493b5e3bc834d1dad50fea3a922aa427484c77c5425a24652a42a1841ea82708148f8541182720692a04c2c91d895006a3a869ea7eb1524a4253ef813205f29eec4b30a4d435e34f922b21ad4f6e1a493cca7af0d4492753cf8a9247a29e3d5b705b14f160048900a76b29e429a8a68a75f0cc4189539d817a02ec1bb5395971207945f750c3a1861a7a9c4c29306ed4dde1a8837ea68f0f2c9a353758a9252a29b4cbbf078e2ec29add35b0a6614d465e535b99ca14ec663534b8aa239d29a3c3c919114c661e489aca6230f1c4d6530f8ae21b6a249c6e30a92124c36a530d8aa21c3297fc6ef07294bc62998c2aa5d31bbc8fe8398a5bb1164143937c846f19c411b5079a0f216fa353c6970cd616be2d786a69c7b19c471e522f8c1248ba3aec7f70eb91a8633886a090fb21f42df4e3d8c1238f2964c53715dd41f633e860903ca41f2917c67103ca1d7c41591ff05be0b640818651245e133a960c4030a1d4aae09e832ea54f0b1c3428838a54b0a94129529b8f0e1ef286ec5370aaa43749749222a52f155453c4e398a6e19c471c528f8dc21b62350c1e50d411f163e2871aa4ef) (ReplayFast.packedGroup 6 0xaf433b8e1106625af40a28dac9c23384435c86b72b05384609788b5025a0adc012802b26ba5c7409e8033003a38446e484510cae19e432d83db1b860fecb1f87190fee12142118dc708e211bc2774e118cba196c08082bd01ba04b415b802500564d7409e8033003a00c433c8e2d04270f6c22886770c6e17ccb7182130e1e5a1c999963f07f237542f28e12842719dc2f985c708a24a143ed82131c220fc42e386590cae402c1708123015e06540c9861910da5c7c1fc95e8ae3f19dc6568adf03c22eea708c5c71c3a377ca1985e51c49084e93c9285044e50ac1099573253e0b84708946b1bd15b8e2e38d9b1b225b8cb1f85e50e1e361c93c82272ae538b609682b7004a00ac9ae971d027a00cc00e8d972e3e1c3c228805f0cee19e41ed8e190c6e17cc71785c72866388423784750bca389c7168ddb032a0a2ca6c571f825a00cc00e86770cf25a1c9998ddb07b617cc2f28e1907ee3882b8ec0250056195c32d884926f204bc27756bd8cee0cc46ba47f383c22c22096c12d0c863512096c2bd003a5c5cb8d812d1a520b8445a8d31027a037401986770cf234bc3f983db0be618dc0c381231a7a171c6a4874107ea497c69f85e51a660a2c0da82168fe70af4b5e87f2ae3719dc1948d38ad7b0444b8b47f3857a0afc00e8033004a00ac33c82b70fe618dc6a484592e361fbc242842107ba34f42118d4108e25af2b8dcd270cb2090c957939f1a46097c2ff47f39a5e5c5c09e8d4710ca16243f98eaf8eb63abab8cd4f529e209d2b8bc677066234e2a8fc0350042547ab5fc0532d7d5c561d483daae270a1c30b5711a4da1f44b87c01307cd5c36461966f2c11111606b844529c1583630483c92c1945b6083860922d95c2e2c180c501a55c26614834918c55c1e550901515955c164638aa2ae074b845da57018c0e2d2a37dc1ab0df61632b3fc43b0a2e59fa0fbc3db006a07daa95c01f006a0f6a7a8c4a31ea1480e8d2920323414f9e337952aa723021c04593e6818b0314060808d01124e42b7fc28525155bf6865814320c15bee0a08ff0a3570b248d54fcf9f9e3e9ab7cd27f02b95bde06180c100460dbab7ac5551de15bce01a803305ad5bc635696a8addf15dc9d356ed8bca17cab75c67f14755b96b728bd4add30fe46e256e7882217f2b72c3cb17915b8e6c994331b215b86016808b0036021ca8f8022abb320a4aec86510b815b7e3039078adbb365c3218d8a837706d40dd82d8adb737243218dbc842706d41138212adb32aac5f181df16414f4602c93d107b541ae1148da6a06b41ac81a8b7cadaf194416c56d58cf233a457881e1179d5b4e1988dacab1f563c41856d18cfe5002b67d6b1141d5b3624783d4a6834d04ac056cb8c125aaab64c28b04fa37e2b63c0150421584e32c9612a6d319e49b48bd0ad8b15fcab556c38cb25b06045808d0c055afe33c9352ad7b034c0ce8c7cad7728f40f28a80ad7319dcb5bca85020e2fba9b8c6b70d724dc2b5ac69906395ace2d685fead630784a1f45cf8d0e173ab57c5ad0c5617fa7c5c34923420dfc1198f8aad5b19e41a29210a7ab0b249ea56ab83ca41e2a4dd49b28dd0c1e33585ef248a0c1a9e0c01f27810c1e14e830704355aa60f09078ad4f18ac4664ea19d4200dab52c6930b021b62b51c3590d024234a88922a93770f1429d860713755a8623c847128715a7e2559592a11b0814846569d8d561c0292ec37d04fe4972b4dc4d52ac10ab6b3c822b05595a6633c853f0d7947667e191d911cd3c462aa8f10ad2f010c049860b0b3542ce06f818721655a5635d8272ad270d641668338ac1316b4b0456918872013ca51568f8c3650e263ec6b90d6e05ea600cc7d06b2300237ac4630de95a360c4872ead172c3455781e515355a260ee81df17d52c5658a8b9903ba2cca58ac1e103be2c52b3cc03f2cf15a1e01f80768c5f08a43b5423f8c5e08fc2ff5685868605f2b41d4eb04815a0623885212acd59fe2389566875b0eb41ec567da9d61d92156d331055959ee2ed866aacf308ac03a56778512208ab3ac03b00ed59c600e967086770b3419d5673810602047ac525b8502496cb21567180660f629b5c1872ce24dac0915671827e3caa9bac34526e959be0e482970435594eb29822101f6033409d566d801e00540fc566b88ca11642c5566980c2018c1795667882a5112b32c53d0ace149ab31c29f044141ee29f881aa0f341ec3249078a0f741ec34f48958cea2252b30c453090907de02c81f6acbf19c4a7c86491ed5540ea8186c6acbb11c420f48118aba05743a688108c3f3df430f85fca5871244961565b86c60e3ab2cc41d0a494bfe1a082bd25fd595e02c9080acab15dca5b477d8d0a1df2439c68510e6488a00bc39f009a005a99cc05f2671594e922821eaca317948e5564f832a3982ad2c08b052e034aac0c45b07420f9a070c0e1030a05720e8c24103a217f2aa6c195025150ee2cd943b109548e618f9580a02748e43de4cdf8c3a17fa37cc53f0df1260e1a38cde92af212c01e888a907714dc720467b92d25694abf40cb9076032c4b889571326002433d9013130519ee2a1867b1ca61a7c42787ad12ae1544330852702ae55341a492deaa9b002434d895a93071a4c4d2496d859a55324abc0cb0d361a4c4b6895713da260a4b6c69b0d26593c1a4834d12d9))) (q (ReplayFast.packedGroup 6 0x97c0b48d351a56020c073919f25161cf414387591a9206bc3b185891a8d216e35b86b10cee19e432d85a3290504b600b8d33043204b223ec1511a71086615e80172e2e04ccb8d412d825a005c33b82bd048608641988d291a4650f40a98d26825b04b410cc0170cae197415e83192e3504b6096825f0c6e353c32180170cee0af4198813d1a5234d46a2808308b2395a0a6c5ef0be504b631b8d49002f19dc15e812d029a097c23e8331065204f4170801705fa0bfc10c86430c6e216c81d8d4f85060a2c6f4485b80be373c6c3885b1bb6377c041818723c64b7242dcd8710964a746b781691b39086623e82bd0cee0ca400b82fd05c20cc409e814d04be04b46d48da7050640ea00bc47d0cee0af41988151002e360c0a98d6b01be36bc0c9885b06520b8409e86430c6e36d46dc8459107d005e42d808308fa19dc15e833102a204f40a6812d007e017c15280171b1e062414286372dba366c22c92a3257a01dcb1f83f91b225afc6c94017825a216c0db82bd0cee11f419881530486061c00b8d77050a020c02f86430c6e35fc6c084590ef5005e0c3812d10b606dc041865d0cae0af433b847d06520cc40a8831d00d20b8409e814d010e00fc02f801701be212c39d91e30dee1c541cd80770be6190c31b82190bca00dc0298d4f1c1e38bc7108463107d353eb1f83f91c25216e32e8657057a19dc23e83290662054418e815305c204f40a6825f025a00fc6c48d711b52212c8f1871500ee17cc32185e51bce0fe46f2483f81065bfa23ec14d08fa16146a7813d1b5a190c42d8e051b1a061c05281af257e20fa42dc06708fa1adc6a7813d029a097c09686b11bc606dc3218e050b46068404b847908ea38246ff885b07f21c3cb434d4f8cf2005c0a69161057a36b4b5e812d18fa11f42c286b70d62190c2d1819d09b636340c38d4f001215ac04b4d4f828a4ef4b43447d8cee19e4282812d029a097c6f181b7027a190c31b8e051c12216c38796872c7e0fe423e8dfc90b70a1c12192c5047120fe33c963f07aa37f223ed6bf1bfd0536096803f057a11f441f80770e1e4a146ab8d5b1aa619dc194814d05c235340a88d511096353a0a6c67706520b846a9814d1a9e216c6a84d5788fa20fc6cf485b830e049a41fc83f08fa1ae4096803f0cee0af4121813d0662354c049871f25424af403c82271ba618dcb8c85e51c12171c6ff845907d920fe33b82bd107e04f419886431c0920fe23e8243107d214e2328822907f214c6ab447d8d7204b40ea8275002e1adc33b86790486190c31b85f30b8e11f46b18e2f107e376c03485e5039259bc71082e107ee38641ea84210896420402b8d7f1c0a0c0c6cb943b1b6920fe01f8227258e55ca23ec6770be618dc35c812d03aa09d400b8679057a090c1fd83f91ace11f441f813d0662216c6ff94632d7a137c0a08d8c907f19dc2f98679266620fc2f2966f1c2637fc17083d506620c0c0a984211b2635eca1d8db2907f19dc6e983310652054c0a882e11ade361ca1e8da688fb0fe41fd867904861c3c388880f255e20fc210848108fa109c1ea8e151c2611bc8e7806b09ae025c2838e1b030615726b3c5c71aa6359c6af813d0bca3554113933324ca55ca42dc67710b5367e12188529aaf190c6b14d538cee0cc46ad485b866237f238ec6771dfd084e1cf82128d9b014c33c94a08427108c38e9582825b19dc3218213025a18dc2f986cd04d2370c6e496bf2dd11b3602f86790486216c6e18dc91b9a0f541fc84211b8a135c2f293531b9636ec1458d5300721b340c58da490b7196412d85fe825b084c32180170cf20adc15e8243025a372470c8db525f2096c02c8d9f1ac6547cadf950c825b084c00b82bd0486509c805812d1b6238b46ae412d84b6547c33b8679057a090c02c83dd0842216c6a8812d2a19216e02c81f50382009c12d8017057a367c33c951f07ba108435b86b90cee0af4121817d10a6355c6aa951d0fe21da46ad863726a60ca46b38d5f05c2216aa8ec865090a3594228819d012d402e6a9900b10a5509e10982691b8619e405283d48427084c12f86592b41402e33b900a8427090c15e82b70c86084c02083bb002e1adc35c844f284e358c6a983fb04b6367ca8f80770e321fdc4328d652a3a11e4ac18d61083e14840be558388465982a8ec6590bfd509e00b8677057a090ca1383fb0be6372412d9608a84f010433b8e2d1b92509c38f92bd00ee402e09e8efe9c5b214c6cfc679027a0514a6496bc8427010433b8da51b6a4be41fd8d51284e1c7c95e8077025b04f4b6940978d720afc9ae9361010e547200bc677057a084c00b81110661005e012802b002e4d74228821301de36340788d9f031a020409688b51b7e037401886b70d720adc15e8dad0286025c0be825f1bc60dd41b7862705c23824143928a802f04b410980ef1b1a005c708c1431b59005e067821301de36340788d9f031a22d46df812d00be0374019801d00621adc32d82b7012e068c70385271b3e020435b86b90cf205f412f80a51bc60f7420f81b71bfa380400b850d2df1025e6c686570cba0c5c6fd821b1ba6089c0da80968427009401586b70d720afc15b82132b06034a109c65d0cb6402c0808e2d025a0af433b8e11066222d46df86431c0a0374019801d006219e415b8212a01703dc63e4e2d825a) (q (ReplayFast.packedGroup 6 0x872b6ecf1d1e4238cc28c81432dba3ce4b9481c103923c8c793803f00ea1c3c38b92850f2a5c6cb938f2cae37060cb8f56dd9c66050ca8f96dd007e5c6c79156dd82861464b6e81832e5e01d400594f2ae5f5b1c02f851903065b7498f92811e3e0a340cd8f2cae5b3cb4b92c3351e4d146628c8e332e5a3c7406696c71e723cacb92830311a55cb671985192e57050c790571fa576066ca5e533388c63ce228cc0cd1c661464a7382211e464ccc78e8f2b05fa5c7a28cce3300be060c2e385df0bca3ce479884630a323c740cf819903423cb478f8f37051a1b04040872c8a33177c79c85e51e62118c28c80cd043607047918f2b2e5617c4194572b9c663cac1158f2907125c7eb8f8f208a333cc479c85c703060b8409387430faa0fbc007801325160a3414385191e595ca60669382ae4f2204adf57259e4608acadf56c79e4203346a681431e3a3cacb638f250606088410d85e309aa4912b63d51f02863c7426f8f310306017c0cf8f2d051a066478f808125461da4950972513e60fbc03996c6ae4b172cb91c4df1e615c869de8f28adbb0b84b378f27050e020c066821b03823c8c1108e3310ce118cb6e571f9c663cb40c180cd00be5c7c17088d32cde08847918f270bca177c1158f311e723ca4231937f257a5a1c1fc93bcae3f38cc79680cd1a9a5c6c791822b1e5218dc79c828d2e3e3cc42f2821d29ea3c9c27380831e6e119472b571f83060a3423187d11cae020cb8ec00f1e4e0fbc2e394f4ae3738cc06681c12ada539c79885c70bbe3ce42319433296a3cba94ed29d1e3d5c4eb3c8f22adff59bc0418f26adf318f479456e385c2086ab6ec5e51e614ede1438f3904f63ca42ef93b68a33146479356d384fe0a347948f3901b211b49ac56bf8b8e4cfab5ed66f1e4d5a3614894f104424ccc791566188a60e7c20555e984fa56faae6c6351e69085610a8126ab7f18dc79446199e7211642e3827909be3c7403081932b423c9414b8f2729d2205c30c86c12a1956860c9806105ce3aa495186fd0ed2004410b4ea9801600347545577853a38b47925569810606e47179576aaa73ce4a8fc46308ca5476798950d89ae3cda138c271048a08ac54754b386fa208c3aa830325723c72a46c18703123c741868f2ca90709ec12282ae9bcb036479a845508ae379479853b79c663c8406c8f35017a4edc792948d29060872a50d2672651523671980d91e6a3c849db8f25017a5284798948d043952867908e3301b250c479a548d9c66036479a8f21276e3c940e6c1cb039a353461d54839a9a115422b8f3109ce3cda9dbc0830286061c14182272076219c7eb82e108ae11647958f2d1e6e3ce41c493b6a87b04f40a1813b1e394dbe13d824526de0ab2a1dc18b1e41474622b91d0a84f004410854258c863ca29dec6431e694eae0c4827f10454dfe041828525454d9613e82831e524d947935333844e3cac1818f24a65b4cb4a5952f980d23534b3c80751e4600e40e08041006e4cb479752dd9e560c0c78e52c78c6e3ce2962cf2904560a04a7a82af257f0914793483787123caa3c8ce2d1e4a070441b92a1102e118c03283550b8e53d4a738f27053a53a479681931e3a087c3c1c3031e550d561fc846307d90ac613d8083295a09143c192a90f721e44393971306aa0ac2932c8d31e45467e143955287d317e479c8f3708ca0a3c161825b04ba0fa47918f25036a467c14583b50c2a20dc3b4821705c23caca128328a33f3c9479c828b0cca1984067845108de11c479885ef1e6e55ac2e583750c2a3cb441b86c10ed23004170821687d353d43218f350bca0fa228cd66f08770bf479543e9851e53d430d8f3908b2171c161825d076a353479886410d7a14648cf80cf083e108421d8f2f073a0fd41f492a10fe212128cfd4f50cc23cc4032861b1e7211642e38069233e148c7968f1f051a020430a87b92d1a3c828cfd36128e25a84ab550fd8106573287bc2e121e73c9c805d46b1e3d3bfe26d8f1c9c5f08a47194e2d9c66379e14582290deb0fe437a483d844a091441e41b384fa018c0fc92ad036606e412187651e4d37962748f368123000400680909bc736a47954dcb84563c8a6d7c1511e5536a679081851e3e369e0a895aa9b4b3c7c0c28f209b3f172c1ce846307dd3676a4392de9b1f0d1404c81809b1343244fb90a69af71b84069946926fe55aa6bbc6090c0e2d9261cc34d18ed30066008349187135c661a834918f1359e1a6835917fd355e1a68c0098771374269866a965330ec5948359169130ee1a68349166d139e27184e72489300e6018c3a9aa7469461a4d5186b22ff26a7c5791a5534ee276866a9a6b5394a464d2b8a8655a242dc6e12d490ade2a7844884334904774412d825a43cc13f90f6825b09ec14290fc812f4eacac14017802e34bc00b82bd012e0b84b8d4097802e0af4121812d00d2190c10c97172e363514694813d030e0adc0aa8d2705fa50f406f8d3b1a46097c69a883f066a114422b8d2b012e06746a342b7857a005cb8b813d043234a43218d452e3604b403486570cba1ae415f82b702a60c5c42d85e52e3208746a7803508a20fca42dc6570cba086415e80172e365c5c0a98317027a34a43218d45025a01a415f8d3f08aa353c09682bd002e5c6c35c97190c8601a442d81a32d42025a6a7c187010e) (ReplayFast.packedGroup 6 0x17747928f3904521164b9040c78162179c2e380f91e3a0c4406e92bb23c61dac06345ed9e5a52fc79345e780660fcc07c8f1d06220374228847508de3cdc7998195010a49b4b958e32874b03e478e831101ba0e94228847508de3cdc7998195010a1bf21d2ce33074a3ca401984af07e603e478e80dd09ae3cdc0ca812923c65cac2e380f91e3a0c446a6862f1e4a179c2f580fd1e723c7c232963c874b17b479a8025005601ec1d280d910a6554a2f6d50d00660fcc2e384af01f23c7418880dd1a9a065422b86fd01023aa478f8f2501fa179a276c1871e4113ae39f885c874b03e478e831101ba00cc6a68e331e42050c0c3928b01023c7c07e80ff10d50b8e18880dd00621bf40c7c2e1043d04be16a8e7c81f303dc78f812f01f203ee79c82a105365cb207cc0f71e3e04bc07c8f2905263cb4147972481f3063c7928f2b01f203ec01883032706087a0c7ce2f05c63cdc232818f00c603dc78f808106224a8c95092e724be0e9479885cb0053562c01443a5825e034407d80f90066353443542e3a3da018c0c7812f01ee3c7c040831125ce1e5492f82e31e5a0ba64318f2085c70a6479381b900520b8a0c7c0f71b4904beb91812f1e72063c2f68f2501ee3c7c04083110b96118c790818528925632097c07b025e3cb4174813706f10ba60978f2d0bda3c9403180f71e3e020407d80f90622353435f86d10da619ac79b81910bea3ccc22e850d26fa20542b0418f825e3cb42f68f251c5e3cac9fd8f28825f04bc0c780f71e3e03e407d8d4d09d619ac2fb9724831f04bc07b8f1f01020c440c785ed1e4a018c07c80fb05d21cbc3f28d4d1e6e0e94799850d066a3c9c2fb866b081a0e842768f30874b3c7c2fc972485d335341748f3708c211747988f330bea34ea174cd4d09d23cc4174845b1e650ba62fa84eb0cd50b8e2748f30825f3ce407b8f1f031e17b4792806301020c446a5936523da4b9c951925f254204bc26f8f310b9627cc1f78015074a0e8c0fc821705d20b8c79586ff1c662134039869f0d562a129b2c69701f603e46a685ad0cd547b607c80f708ca118c79b91ed1e6117b63c193648bcf179c2f6866aa707353434b967aa6cb00c410d4311862209e4018821b06224d9479c828d2e3d4dae1fc8e32a6cb0c4413c803127050c46792827d1e5201ec015827906220a24796802501a60a0c793828b1e7200c46a687650bee0aeca55836e8623009479293651e6a0a0c793827d1e520a24796828b1e7209e406e807b1a9a11e479b96c706f20dd417082d51e420dec1c485f70b12543c188936b1e395b1e14586311e714d961458f3900f611b49b24da98da217dc3354849832e36a417f8f2c8f6f1164231845f1e6a3cc4799808d10910d7e35f8f21030e0b8405b8f29053e01ec0a180db1e560bf479696d306fa0d7c3db85df257a539cb8956bf8286061c00191b6ad1b064c95e806126fe3c9c387800b10460a2479285df29e952860c981432b7e5284af4cd4d00ee0fe47988247187556fe0c980610002001c001803f02463c8c3a1873d29e21f542e388411e6217ac79c943388b20a34951542b9e5a0624790535f845201e277fc4552866050c77f52d3890610848e7855d8a0e1572445c7d51b3d214e14a92d28e5350ec1fc846300ca0a1c041937d10461cbc8f1870f0faa214c39485cb1e4a53c44618f2305c200fc03c968d1e3a5c3caa6472981060a1c23180650e51214e032872f0faa5afa3e8c287047117a63e883e6818f1794792407b9c6601ec4298f352e5e3cc40638f25019e0fec79791cb09ae171c2ee84df1e6e3ce478e94bd2d8e0a2cad0963d1e5a066c78f407b90a63cd403d84571e6e5cbc106c4d71e6101ee03d8e3284070a24ad0407b9e42031c792807b010200040058f1f0332066c78e8f2d0286222ca15407b818e3c941018f392bd2080c79c807b018e3c940c1935f045256fa101d72f1e62031c792806303065b1c14592a3257a01dc001926d253904d69638f2880f738cc2e3972f1e62214c79a80c71e4a018c0c180cf00f60fcca5383a71e660214a68872480f7031c7928289041a080c79685e900f604d2b97c0c71e4a5cbc78e819f1e5a0a240c181991e3e02044298f351e42068479b80631c660fe48e8573187ea4faab97c8531e6a3c8422a9727a86238ca429c8531c6552f6230972f1e61214e4298f2d033e066c7908f1d297a5c9cb94d1e302495c9e4298f2d03463cdc0cd97271e625cbc78f8081018e3c9403181832e524df2b97c46508ba3ce4b4d8f32ae53031c792827d28495c9e4298f2d03363c7c04081a31e6e067c78e85e9018e3c940c1846129ae5092429c85328495a6e1d785a090a75a6c78e8f2103323c7c04081a11e6e031c7928229018e3c941448063030618d44318f3910a61e3ab4dd69b2d8e5b7631a8f38ad37031c792969b04525092b4dc0c71e4a060c7eb407ba4ce01ea94ec4df1e3917a60cf85199e42050c78e4135833e066c790929d1e39031e71996dd019a353406396c71e723cac18182210bd25a6a063c0c72dba3c8402f81a11e6e067c79685190306033403a8717257a1e5409a821b2cde07047938f2311024dfc794846508ae3ce431e8f34826b1e0cb6e40c7adba033406380c11a9a00fc0208f231e5e070410e821b0d320c2c09a932cae3f10ec796571b8bca)))) (q (q (ReplayFast.packedGroup 6 0x1ec3db8e3300be1b2ca5384751e663cdc04288371e5a1b040cb872f0f72185a37ed34100f11b2e03580d3005e0fca2f3d3bd0b8e53d4793807b0c6e3ce4148954b0bb63cc471982470e523cdc23886028bb70a440e645d7827a04ea2d0d2450439158626d8f3689d7171c30a43059e623c9413e806508a238b479c847308f23ccc79b808507424dac18244e79e7211cc79984791e6e4dac1d0808500ca11440e48f2704f60c16a1d87e0839b0734b8d402d9e560c1479482850106132c170830306be3c7479a8e5701b20a4403d84510f6e4d640168f38860b0a14119808309965234034805f00520a94182822b1e563c8c18194b303823c7422884e70b4201dc2758f2f00b215822d0c45100d200a401c80411e5e158684096511e66116c79844e786fa139a275c3f7297a5472273c7150eb64ae2182c4cb291a0b84794802908763cb41be84e71e560c0c18282f91e3a4be4b5f94f289cf3cb47938089066a3c7a265c14325b90e964618f2101b23cd41c2cf2b06bf0b8418182fd05f23c74a508f2c8623529ca0f83b30bf90b8e0a8813b09aa1384a7b42ad853e177caa5418f874e1682097c2910e7d03e60c594d8818f3c8471980f9018e5be207cc02d00f604bc14a9378805b00a4016801b005e0234799845b1e6217748ef40c7818e01ec03480f91e4904be7908e331e52031c228807b01a604bc792818f1e5a0ab41af944f1e4238cc063845100f635342c182e31e3e0cd479385f72a660c3e17c8f2a855b3cb41be8e33018e050c05988d31e46177c15685a9257d0b8e6a682e2831f3c84719812f031e3c92171c4c91e66116c79885eb09ce08720c7c07b0da6031c21d8378825f031c03d80f9908a3f0417085d71e59031e14f82a11e4a3f0479640299a9a031c79880291e3e03f407f80f908c6118422d84551e723cdc7998f350bea19ac3678599099103e607c8f1d062203740978f39031e3c84719814311d904be0978f37061e00a478f80c71e6203e478e802505c63ca49c38f352e4e3c82171c0c71e620b8c79285cb01f23c741888e2f09da03ea187c2e31e4a031c79880f91e3a0c4418783851e72172cad08f2d05260a647948f271c5e55dc94f8f350ede1f54a6f8d9f1e664724797438585c63c9407c8f1d06220374150829b1e5a3c9c0c982e70f9d0c3e1718f25025e3cdc0148f1f01f23c7418880dd0a423ccc042830f1e720a84796819326a10c3e0148f1f025e3cdc2908f330a0e0b8c79280c71e62172ca7142e385c600a478f80ff01fa4e0a171c30f01f23c7414e8f2d03260a5c793808305c50c3e0148f1f01fe00cc00e8025005600c46a6821b043a176caa4412f806204bc7928385053a5b8c0978f25070a0a7407c8f1d032a031c79880291e3e03fc07e831101ba00c46a6954d0e861f5437e8083010a003c7938f3307de171c11185fb061e19aa1c2cf2d018e3cc406e80f91e3a0e14aa687430faa1cf40978f25032a018418886fd26fe5c721c2c12f1e4a0b8407c80c70aa200a478f80ff006225cc10f412f81f23c741c282e7025e3cb21c2c0c71e620e1479c85cb01f23c740ca831101ba3aa437e412f825e3ca40638f31070a3ce42e583a50aa200a478f80f91e3a0c4406e807b05c23cac1c4946b06ee3c9c7e18083032a4aac93643a581f23c7406e828f05263c9c79682e709d655321c2c18f1e4203e478e81950622037493681431c6504be0978e328367172c71780fa825f03e478e8195018e3cc4188822901f6172c79c812f031f020c0428f270bf23cca097c0f91e3a0c440ca80dd2e5649b207dd4492cda0fba014c0fb00523ce407c8f1d0102031c7988311004a00ac03d8295025e034c06c8e331e423cd40a184552bc504be0148f3901f23c740c68081018e3cc4030831108a211cc236872f1e663cd43ea812e81f700a479c80f91e3a063404080c71e62018418881b30e5e1f5407d847308da3ccc79a812f87424dac1f340fb81f23c740c68311010201840d9872f103204bc792818f1e560b9c79682e101f600a479c807b0bae3cdc1bc80f91e3a00a479c818d006601ec6a686bf0d9615842af85070a1a3ccc20f836f070a3c8435e8589086e3cd20d9c0f91e3a04bc792818f05ce3cb417080fb00523ce40638f3100f611842eb8f36831f3ca40978f2501f23c7471988451e4103ee07d8029825e3c9407c8f1d031a031c79883110b96118c01481b31c660b9c3b58f2c8053031c7988463025e3c942e580f91e3a0634040806106224b9c397925f0faa063c7948e2f0051063e07c8f1d025e3c940d98f2b05ce3cb40638f3108c60634188808100c24b9c40b818f0b9601ec26541b3818e179c798418f818e3cc423180f91e3a0634040831101ba0b8437e412f82ae06cc0978031031e0e92097c0c71e6203e401884631e720a7c0978222836700c40d9829d0e7f10ec10d41b39e5a177c0d980c71e623ce42f3c463074b03e478e8081031a037418886fc83670b84b379724818f03e478e84ed01f23c741d2873f1e4a3cac1738f2d1c66031c2f385c705c20c4403d876b03664ff479441b38622031c2f385c71c6608a487e8f2701f23c741d282e71e5a0b840d9879301020dec805479383660acc00689cd0f251dae14982991e523c9c11490fc8e7f17942f340c79c6603e478e873f2e56031a39fc5e70bca) (q (ReplayFast.packedGroup 6 0x91e0038f31294e171c016807b000e3cc40359291012e0a9479c824705463cb41d7808d08d20734792827d005235348f395a11e3a139427494eb0dba00dc01c82471e5a001c79881cd012e00b4792827d2b423c742748f370d82065c27283af08d238cc114805f1a9a21ac13388f52501099e014807b027a04ec17d8f2a848f001c7988469039a01ac04b802d1e4a01eca5f8f27294e171cab4821389be083626b8f1d032a3cda0e6c0071e6201ac03d951f1e72073479b845708ba3cd479992910c4a529a0e6c20d000f001c0e68f1d09b650ec79b41cd89da001a0d9c5cb2db9001e04b802d1e4a09f40038f3908c606ca003d5cd07c2025c0168f2504fa38cc114807b1bce0c141fc84551e72001c793808b0536034c0338f1d09da21ec0e64007805a3c9471980971bce3ce41f08305000e3cb4150821309da3c74a0580891e3e06442b04213805a3c9404184551c660fe404b827d0452073602f93ba800f00b479281b90106115471983f9012e09f4114805f2776115471983f9012e00b4792827d04520734107876f24f21c3c9af8007284507360c9835e805b025c71981cd04f20a7c14b8f391e4e091c79a845904263cc41fc82671e461e442758e33012e073414b8f27053a3cb41238f3504263cc41fc82671e4600b44554213848e3cd40e6829f1e72034471996510bca3cbca5382131e6509c63c782e884cf00fc11580790e2e1e54a414247839a0a5c14f82471e621794a0f94a707661812123c1cd052e3c9c14f8f39048e118c14e8f2d012e38cc02f826705623c8a133c1c12969091e7198f2f07ee091c0e682971e4e025c1528267115609c479142679c66073414b8f27053a3cb4016c02d1e41091e0e682972c110736034807b039a3cd49488f3304ce091c7984267839a3cd4034807b08d2034c01785e5283d091e0e68f3500d201ec20182471e6e11acad289b8848f073479a80970c6a3ce4a1d82810742116c0428e3300be4a8c95083ef050238cc02f94470e1e00a403d85c729ce3c8cb3c8f21099650f20e6c0971c6607347988455048e171c2ef8f390502099c13a822b1e461e4430a42759c661b2c01c8007007e210479187d303821e5442181f284cf38cc38787cb06a9091e0e68f31012e0a94719807b29ce3c8c01f822b0d961c5c3ca92c5043a139caa540979e52091c04b85db1e49025ea128f351e52091c035807b04ea025c22c84531e723ccc14a808d01a5025e79492c71e52179c04b8f27050638cc02f8267012e3c9c0dc8f2b1e52179c058942b05260e2431b82c31e72090c8cf4275812e3c9c1418e331e563ca412385e700be114423a84771e6e3ce41338849032a3c72133c0832a69025e71980971e56089c79194251e6a3ca4123806b00be01ec9b0828f0e4611d4237847707123cbc79b8f331e723c8479683fb010a0a2c0c491d0812f3ca4123806b0bce01ec795826726c2025c228847508de11dc7918f371e663ce40da80852ae60a2c92f82ad03f1099e79594251e6a3ca4123806b0bce38cc02f807b1e4e020c141929f0ed2497c13a826701a6114423a92e71e6e0ab6424955f1e39099e046826711d509d679380831c66017c14a82931e723cb4a15943284cf17642ee8604812f509479a8f29048e01ac719807b26c21c8c2378f2f1e6601041fd8096848f190c13a8f310bce38cc03d8f3507f211541338f33268a4a843f882471e4e022c9ac8f250c6e121479c94d105161bd439182271e45091e79885e71c663cd41338f33268a1f4c92f8247055a3c94141885d061e21a41afc2e11bc63c72156cf310bce38cc79a82671e664d143e687dd04ea01ec15693591e72022414388611e3e056443442478466099c7998f311e6a09d403d835f1e4a091c156860486bf179c71993450f9a4aa40dc828310d218dc79c942b0fa20a4c993430f88aa38cc02f8f2b07123cb4a1582e726fe1da442e426784ea01ec04693591e4a3cd47988e330c6e3ce414586f5044e3c8c13382bd1cca47f2133ce330c6e3ce479a828b0dea089c79186411a9a0c3c35e826703e10c3e719828b0dea089c791828f1e4e1ca479b85e72cfe3cbc77f8f20851f0a3cacd42759e62179c7198d4d08a20e3435d835f0ed618dc3218f391e6a1e4c79282472e3209d42f187cf1e6611c479b87291e4e0fa4187866a8f9f38cc1fc934525421fc4ac184851e5e10842a683d48f27090c2288e3305161bd41138f2304b63c9c0dc919e8deb1bd4719476b857a0d7a13ad66f24aa09d239fc3851e410d7e2f386371e7238cc3218f3507f256bc228805f005201ec39f8f2503e23c8c79583891e423cb41af81892cde50f47939687257a4dfa39fce3307f211441458f2b07123c84796818910d23ccc2388f3710ca1b049a487f4871b353439f838d2b5d1cfe12185e708a2353431b8f390c821af412e82671e4e3c8c0db919e871b0e3479546cb87f201e22f3d3bd0d9618dc79c85e71e4a172c79885c7294e3ccc22f808500d60a2c719805f005201ec39f828f26c20b0c23a825b1e6e3c8c11381b5007e50ec95192810ed2083c1708743a87a3c8239fc6cb0c6e3ce42f38f250b963cc42e394a71e66117c042828b1c663c9c0dc82131e5e0e9c8e595872b5e3cdc12187d10f02557c94e421388be0fec10946cb8bce3c942e3863705723ce414585cb1e62) (ReplayFast.packedGroup 6 0x2c400680b91e62001c2d4874b0b8e3ce4b21886306f63cb49ce86bf0c2500b60638f29001a38cc0168dca818f003400380bd00f61edc96340b1801a02e479882e101623c9406380151e3a001c7198f3501b23c844228f2881630b8405880151e3a001c719802d1e46048c79a80d91e423ca40a1957b2cf1048e05c8f31018f115ca8640b9802a3c7422a846308c23cd403ccf39018e3cda016c1c1000e02f410e956d0bbe4ccc798400d801a00b47928079012310ec00a8f1d000e02f4719822124ae3c8c1158f2901b2179479a8f2128623cc203cc0151e3a38ccb9580151e3a13b4006802d1e4a01e400a8f1d1c66017c9408003007e4a2c79182e1039901e6003802900f6020c04280811e4e3ccc78f81c90eca46a428d8d8e805b005478e8e332e5600b403c8f2901220dec9cc802d1c6601d4091800101710246016800d002a3c7404884ed0171048e00a8ffa817301e479480151e3a535c7194091802a3c747198083010202a47938f1f087e49a203cc02d001a005478e8e331e42061c9348f2b05c20e2403c8083010243ca03cc0151e3a3c840c38e3300be57ba016c00d002a3c740038e3300be08a41138f291e463cac06c83891e6a3c840a1818700f2208c387802d000649b203cc0151e3a3c840c38e330286020c04090f700f100b600380bf017202dc71980291a9a58fc03b8f2f07f2016479893530d56472c1d384f5065e5394361400d802a3c7400380bf1c66017c7968193001a3ca406c8f351e42050c0168f2505ce40ec0488f22805b0034794802d1e5a03ee71992551e4600fc00380151e3a3c840a180d91e6a064c02f87c72cde072c793937f257a57a2006c02d1c660034115822902463c8c0e08f24801b38cc02f80151e3a3cb40c9800d25461da439e80fb1e4a0b9c0d980112aad03ee0168e3301f600fc79181cd8382001c05e821a81f700b400a8f1d1e5a064c719805f001a00a403d87432501025e719804101f500360168f2d002a3c7400380bd010600040068f27012e3c8c0e1812301f61c3c93c81b311a63c920d9c2e7041d048e00380bd1c6608a410d8f2481f738cc014807b0e8601d204bc02d002a3c747968e330456025c79282e711a1025eb7f802d802a3c747968193000e02e4719802905c200b479280fb010602140058f271e6607240d98f2f2cae3c8c04b8f3501b23c8479481430246499cb3c41b381f6002c00082e1002a3c740c980071c6606cc79480d91e6a3c841fd814329e601da0d9c0fb00160b8400a8f1d1c663c841be930081f7005478e81931c66017c4118755012e005478e8193000e38cc79a80d91e423ca41be92b8812f001c23d80db0e7e38ca016c2e1002a3c747968193000e02fc719805f005a3f5c81d82291e463ca406c8f35012301e441192a325161c3c3b48003002258fc03b82171e5e0fe42e391cb1e6101e600380d91e6a005478e8e330106002c79381230e46478c79787152c7d00b67198519002b001c719805f005201ec00a80d91e6a3c8403c87cb01f600b4a1e84cb1e563c9417f84df1e5a3cc40c4828907f2229a016c0911e4a025c07d80791e4238cc02f8f2b05fe3cb40c482891046020c0168f2681f7001c6f28014805b02447928e3301f6089c7918007002a036479a87231e5e58fc38c87f7005903ee07d837b01223c9403c9279012e0b848d68f27101e001c00a8f2101b23cd471994d31e4640ec39a8de5015e0a2c7968f392a021b4c35f8f370b12157a07dc0911e4a01e493c809705c246b479381330d36001c00a80bd1a9a283415d84d52d05025e00a80071c6603ec79283a50d2e025a07dd72300f21f2c003801501b23cd471983f913e64b1a04bc0790f96001c00a80d91e6a02f47198d4d074a171cab084e51e62379499f40798fda00b600380151e42036479a8e3309be136c7988f3707f2219200ad7231e520244792827d1c6608a403c870f0f9649e401680970366084400a83ea812f036c003402d80f21c3c79480911e4a09f471983f91e6a06cc26d802d1e6d01e679480911e4a158413e8e3304521184a1d8e3300be03ec0d98f3507f201e2048c02900f636bc3c1813a80f34eec00086ca805b11843e58e3300be0fbc007943b1045001e01680071e6208340039722805b07e479a81cd000e3cc404b802d1e4a09f4719822900f23cbc02083fb2672024404285c7294e3cca03cc0071e620e9c03c8f27011607e479a80071e6201ac04b807b04260fcca5f80d31e5a0a6c30c42139c66017c04b802d1e4a09f40038f3108de3ccc11484751e6e53643c782b306f601e4793807b04263cb412386bf28e1091e04b802d1e4a09f4719805f039a001c798846f1e66021439787b908ee185c79c4213812e00b4792827d1c66017c0038f3108de3ccc11484751e6e5364138407983f23cd40e680071e62025c0168f2504fa38cc114805f00f6020c87e94e92546171c40b92bd00f23cbc1d3956f07e63ce4068925b0c2e0dec1a693b11e5901e602083fb00f107e631a80071e62084c1238f33010a001c7988469039a01ac04b802d1e4a09f4719822900f6099c87e81f90bd9099e04b802d1e4a09f41238f33010a38cc02f81cd000e3cc411485c7239a3cbc02084df0a324a020fcc1cd012e00b4792827d1c6608a402f802900f607e48f0800505c20b9c94085d71e39))) (q (ReplayFast.packedGroup 6 0x476a074c67f01d122be33a92a6914f182446d489b86ce22ba440c537228121ee29b90f090f30d04ace48738b0a4862435c2d320b91fae29c87ea90d3385c73041c383e207d40e1969490cb0154914486380c2064c973486180a60ea421e83d890bb066ca5f4853a39e56a49e4472d8cc2226a0cbc1970d821cb2424d5c52309211614e8220908714e41e5949a908319bc3af94f910561924a0d4837a64609da40ad0df29f11fd633787e58a72181c41a47e18b16143c23d8403056d1f6e74086a48fab1a1c84647d3868e4bfa2bdc57b2ad51f4615e93232b391f3e1a186ef2d311ee61a294a886ab0d0c1aa47b788f6246a1efc34507bd1e4e0d595c28f231264a9485110f1f040c88047838a763fda3bdc53b224d1dbe35589bc8edb19c42d3860723ba506a3b5c5a728351da61a6954e8e87055cad441f98cf207e239fc6ed0a8e25aa39cd02d275907de02c81f68e6b0f541ed805323ad1ca609083bb246e213c782884c8e475bf4773471780fe017c74a42618316098237dd44d0836353c06946f58c5650e22cec59d0d7a111413b46c38ce219cc64846198cee1a34b4f866a875b13341d6461781061dea1d8c05728290bceb7983b0825f2a3c58c812f16560b1c47f89030c2e1e743cb92ed10661e8c2f88b5316aa07842d382050d0e08b42e785d305e60bbc13f860d08c6064c1a3928911ce504c5ac4617963204bc81c8b2a85bf015c26691ef023504be0978b390be22d4c5aa8a8f06861862097c12f16b2185c58c85f1151e2d4c5aa81e10d063b5cac88ec8825f185c08184fb14461b7c3478b1912022a3c2f88b550d862d44b188b5303c2169c09782df07761e74416894b0c0e2d2ca2c8cdf091e0db480894be8d872a3c36f868f16a6078436143178d1e0c84a9088cd06ca17c426d831706260b4ca6d46c385be1e643de830f28b2465c59c462f88b21c9230bc6670cca1a3c33b86170646053c2f886128c2f1aac30b46199632040c0f082df0f3a20b44a5860722462d2a30bca8f1632288c33386650d1e19dc2f88b530c26078408e80ef09b63ac4887806d0c2e13cc5a98b4d075a448c88383cb1695185e0f08b550b4a040c47f890512021aec09782df07761e743cf882d0e92252c0a38607031616cc2da8b4b006e589402791091efe113c22684610c8617ec91e90fb04f643d2309c31706320a742d04605a172410c0a18ebc8bdb0a7411145e78b4e072a2f1c5510df5176e90d82ee8baf1dc4117456983c213aa2b0c2cd0ed9146e2bb8519895651f2275c675104a1abc41687a109d513b630481e510521e64275d6d70b7d13a62d2864911f617fa03dc07b0cca599a273c34d228a48ac43688590b0e1f0cabf44e590e621c443b87990f5a1f0c970957f264a5782265c6751f3d121629b8f7288a314dc21fc6751d8d0fae8fe86ef00510fa69cd860287a711e415086d307d2068c1f5843f08a20f4c04491fd0c6a036a23bc3cb076511a629c90448773046426683b888a30a840d186d307d210fc1a1818106f2573c034865d26da0c7c91d443f85421b4cb0d443b88aa50c21f5d68506e90fa62a1854910f10f4e36981a305421d8c04483752d0a541c2a192d087670b249e3438dac5e216ca344385870a0e3457443ad80ae3c2c1ed43a5976e2ebc1cbc3cb17610e36a778385078a2b6a1c2c73929dd0d7e02993e086ab0c7c1c9430f8c3a2332182d3a90db10ba61a4835918910b9e115942c8587119c20f42bb88ba532a158c17d009e05ea156c05f045209f494042a386825a6214ac61d051f1a4c93b42758c16181c5ba42718ad234aa133c03504820a6c204412f83c204bc16f425b8d221a2c2f94247882a4fe210dc21b048e3a6c11390b6848f08ac1128e98843742b474b8229215507ce018801d03e5085e0d187a884270784a00420d8dda46ba0fcc6ed117507be33a91c6839b18849f441cb8796081a0d9c3d31f9104d61a2817a825f54f42e041238bca529a07dc19d2351031e378950881730eb42fe40b3ab2e130a058d69325aa08e41cb815c812f4b541ac8157290221b2048c351219101ee20a860280f30f443a7402d9a024314676402986860e5200ac6b32be900360299080800f1044a1c4003801a0b840168f25002a3c7400180070052495479193b72d7900a60018029000d00360018007001a00a679480db05025b72006c02d1e4a000c00a8f1d000e0244796800d1e4e4edc79181c1025d00360488f2d005a3c9400680151e3a38cc7908143000e00a403d81c900f23c7c98f8039007e3c8c12d81ee8123001c06c8f35005a3c9400680151e3a38cc7908143000602cc057828d2b7e3ce403a870f2d1a3c6a03cc7652352150c6c7402d805a000a006c003001a3c94016c27d051604d2006cf21000602cc00380b71c6601ec0068f2d04fe5b4c7948f35070a03ea006c00301660242001c003018e3ca47198229005a3c92001c00d018e001c06d80791e663c8405c8f31002a3c7471981231e4a000c387928524f2529c2e39427024901e600a8f1d08be117403c40039e42048c79280151e3a38cc0a180c7000e036c79480b1001a02e47988075012e000c79791cd0b8e5ca431741238162001c05e9265002a3c747198143018e3ca40588007017a01ecb3c87170f2a048c793888126de3cb2091c7170f2a1c3c3ed80c71e52) (q (ReplayFast.packedGroup 6 0x14d4303861d1f860d5c119868b0b2e0d1ca7682c9176119364c486c30c9a0f2c345861d060e165c7e1834706ae08cc4ad88270f264ad49ec8bb292b70f2c30390010b8a2b740f08bb88f2720bc40087468c9b14ec6228c9b0d1618742cb8fc3068e15441ab823312b6193419c87b309f64c544108a5b0f26328a4adc61d1f8615443458597068e12644c7895b067216943d985fd10164b024c7c2c9176d0d5e9fc835719bd26262f98307801223cc3d481a30c461a4437085ad2d1e5824b5091cf1142107ca5f8ecb2c560c1c01082bf27021ae499d864692b720e4a0c87af08060ce411993f8925b197c2cb49018f063b02450c6612b2614749ff487f8e6a47da3c8c6e11a751a8664a9347195912c600484b12cb200da2e7c53d0ace199432f85250bea0d7225ec6a116a11276335838380124e6a1aec56729610d6e1e58c3e86af16ccb2e4325a38251f218dc3650635009e91685928013002427b8325004e0022192c00909e60c92065c39d0799019e303963680bb0754a1f400980125372012c6f100330d0c1cc40099e2e01740048067027a009400c832d023624b2004c00900ce256c8d2884f0f32032c9e290871ca5032e1c1806b8dde5ab2033c05d00ce0e0c729806b0dca19e44a6838280d700244d296b1132d019e004813d1c9a14140339407134a394c33e8069820e4a0a033c00907060d1c1b289a50cfa21b42a88f8313223c04729405d914213e445090f1070601ac0348067001201744ad831f1caa48e43969491068e367c4d2405d9326393429b800900d6019c8d2884f0f321fec02e8e530196421c480835709de054c24b89e1131e12ea1abc383132614dc1a191a5109e201c3fd86810012154487383572c96264424c87470f22143c2a7842313110d5e2a889ed134901768d2884d0f462154419884f0ff61a047268537001221fc035806700ba43cc9a784bd1322125c3278653093a126cb2589a506ae1544873886d08fe11641ad835d286649b495083e720c90d5e340800900d601a403384ef0d2e266c10285cf06ae44d2879c103125943c627a88a0a1bf089469950db9d3a3bc42c48eee9f0701ac0338f8291af14dc2aa879086af1b041774201859a08041ab82ee864b0e0c1928321001201ac03395b9019615442778e4d12b6394c45084ab22ba26421c1c38311ae4bea29fc53f292943160ab8dca9f2711541f34e938a0e107a4d4d2e305e116460d58590933f0d24b0591a091af002446b8e53133e07844cb499f8706267c191806b00d226a434c861b1d2526a672980091e2e5b444cd499f801226a44cf86ab0705385e32785c09087181c42149a99c2e0e0a4b8c6070b4e3e4a1c1c92d0206009c78b80250032394c1c18e4d218a046a1c1c9711ca6009c78b800909e213d4ad189a90706256a4d4c06900ce0c4c1a3954e8707469442c87c31ea60e0c0ea82a513514316720853709f2264a856c4cd28c524b603390da804f002449680690012235c0358019004e17c44cd81f5132e26a40f08637216d26de8569108935301a4aac498f936e26a44c750b7a21243ac856c5cb222142ae743866528f9423602b913ca0e717f4301829b85365a0a75dc6ab21f522ee45d82db0ca63aea727c6ad1c9d216e1b6885a871b0e34b17828ea0bb0d248469511246d40d681a96d8a08b0d14137503b9a0e1554689503988de5a7a816c34504ed17a61b78edd06f1003eb88800f0bd13d8e03f80851ec5147628e84712b2512a625484ce9d43450c75044b1896612c2809c549026912c62588036907f064c41f500b80a207d2802c60728c108e60dc828304713fee070961d1e5d3fde2da823d0bfd3f5eb7d8ee691bb022c46e4fc981024caa7e0c5a703c217027cfd1f7220651f27bfc67927e13dce8a28be69ea307944844f399fbe3cde5588f3583be07845934f33833e503c9384f2d9e5a05da798c1770302150cacf4f2f807a051403a4f2daaea059a795c08304f64a8a794d2ef04613c9e7938cd50c162e12793c6090c0e2d8a792c1e120e65752791c1d50ef13c8620a94389e3f055c74c4f1d8aaa220278dc6830aaa1b1a2edc5db07013c16119833c9dff100cb4747ab86921eac6e54ec9820e3792763c693074e0bd41f94705808a4a5438249f9a9ca00dc2da89f89083181c4204983903a1ef40d5898324413aa6afc89cc9d371554aee49839306163274cd01307013a5e1a482cd234a399c900884f10b204fc0c580df1d1a1eb43e1873d23420cec1bf8759010609ec99288ed0aa606ba74ad2851d193a06239841e9cfb08a41c24e7185420dd2732c38125ee48aa731c2332d6538ce30385689c5f08ec3004e2d8466582270bc69d0651379eb10829d0e5934d606194e50d3649ec69a4de5ab2e4d3a6f1c34d2c0e57826e5c349067536be33386129b4b398cb0844e586920b3427289689b3f15444364d718bf619aa6b3c289050a44726a6c1d525e9352e6b38d709a771874b7742f58afe0bd2680c185035d1e0e303878293e7061c99449cd8a6e40124dcc6791ea125ce1a18e7092d7116caf5491b88465982151c6ef054516c622a97308b2f1b84a2c44458b2e111211fc5b1047d241615e939692071a4cb6248fb80fe59ca0b3c19902cd23ae33992d88cab19cc32a420b87ea082a46dc4ab2899234e91a947a91a3116493148bb8ce6) (ReplayFast.packedGroup 6 0x18243038b5721fa322283dcca70db241fc5dd907b12111ca62d3867f0cde1ca236cc6e12d59178e87985e30dc2009c52d8a2f0db2288c87d860714a643f61a28f7ea1f75aa450746d9945e5b2c52d46618d26517a2f1d0ed0bc6009c36c86e12d5a1984653907b8a6214e464f82471911198637096ad0cc21ab4b5586e12d5a43ec12390f68cc31a4c59c8b1916a206ac2988661169d1b6601390ed0bc61b846228ca3176e06ac2988c9b239a303c34a86618aee41ec87e86d88bc743b437080272d5a178c33091cd0c122ce45ab91c916a147366228cad194647260d58f3c8cc3178c01386e12d5a3cfc33086af106a1e8442791a516ae3edc5dd4661a99e32b22f1c0270dc25ab48e486e10bc6182459c8b2b16ae2d4430e9565068e55422f1c6e1188a32b46078ca3176e2d4c34a81ab13061e643bc866104a2178a8e4c0271e7e472437096ad0a9a1a4c25191d1239a48bc8238bbaa3a32ce49178b9ea39b449c5a851c98dc231146078ca30d2a449a3c9c79306ad46be0f08ade836704040d980368dbb1a4431586dca33b15fc06951978a9a06028aec1dd03be2eda7d5cfab22ba109c2118fa4a2bb45ec2178fa89f573eac8c5842922f940de8299037045639da8a3c3652dee3b2a881d1031545450683f92b6a27b040c4f05127906a260a887c3bb2b91440e0f28a8ea203105437a50fd82ae0d1c74c50fb976a14c45d950f7976a14e45d750f389ea009a83fd07f177543c61a29298a1df067c27750ed89e2009a844cfd3177141fe0f28b568ae71b942b9839505821b9483f508185820e36481838ca0ff304472a930e895320c43bb919c8013002425448dd80122372750c0091d4127e600489f890cb00244324d35801234d237dc0090df52176004885c87d300241f443b980120ee22d7c0090b5d1a9e00486a687d700241f541cd801207321c6c009071940060049290801b00240064fd180124cb27c1c0092cad35ee0048d7a9ea30024aa44f1780125c2a780c00926e13b8600491d8856b002415a4ecb801258ba72ac00928d1236e00488da9ca700248404e4d8012539271cc00925d1367e00494be9a7700249ae4ca5801249d23b1c0090ec531f60049386982300248fe40d38012034a01bc009006d26c61a3828e934b16cc8a3499b8796294a4ccd58f0b7d259e56d82c91b122d4a123c61d082a091c74381d10cbe225614c85968af700241a185430dc21874a8b86bd0cae19642bd85971dba17f4b178521058231f49f796852d22191a3b3c6092e01198630e86e10efe1b541a386951cce303a249c0090d2a1d9c1b684928acf00244d8856709561a4c1388492804f1e4401345cf8c3a159c1ae85cf0efe198434a8cdf28d65992421c3430a8623a2361c37f04660a9484545b7880650a2103c53b0796210c324864b12ce081a074c78328dd009e01380e90c9a03a401385b7192217c464986770dc247145d88b4d108e2b522dbc0e90cee009c37086c3238a13dc4cc8895169e32645d986090b6d2256299899b112a0b2489d84fb144520e62d382c906921a1c7e888390f2e1eec3d795d51f660dfc959833893372c642f8860917721d7c415970493331a2c6228b53176e2b6c4cbd57111370d1c2cb4847abaa132ea9e88c681d3009c0748997099632445a68999191e48243048f511761132e01380e9132e1b844cc88471932326c64f8b4f176618240f28fc50996302c4d28a56908f009c07489970d86211c6568b57177622560f286090a662422423c4991136211c3048b19061e2cac44a85b91ea5211e29984991332211c3af8ffd1016208442883bb246e367c83f899b0fc2154447995211821266e65296a7181926664b1899a91370024370854f06861af432b91bf1332187466f85970daa17f444d836908e2034c78491fa934b0d941aa499b80121b841a1854f0d7a195c24796311d7e15cc8fe83eb0da617224cbc02701d200249898903071a12444cd492d80124c4c15e861d132e17248f58491091610dcb17892d0bf9266e72e86230be503a60748c91192a266c5a696cb176103a64cd963501d2326c64f8bb3169e326430481e524124f9a074c027133658d436180e8897b18247a840e99a7614cc24c86e10a9e12f43048b57163218741648e4102061a4c14a89a50daa1ae471c80e921da2d5459596090b5a58ac1b584e32d0538e62dd8ec4897b14cc25e8bbb1ea22d5a25ec53309323ff442f875f108e0eec4028851104248dc6cf8e390979367e5da8bb921de1f8269dcc4516a62edc14a83472ae22b6a4d2c61d0dc21af432b86590b2e1b5466f81a305323c240bd499b9326009a4cbc0092a2e187437086570cb2005c2cb86d519be187c32381a305324cf24c9c009068a1b848e280172a7e422c32c86570c3a165c30f823b0c8e4b0c36a4991868a0294b20817f080642224c7d68f0be5262e2a8952692b716b4b1548a18aa2168a326c3430a9e23a22dbc1e5241224222cec4fb14b515862b085b70e8d009e4c480270d1619dc370861d0b2e3f0c1ab87931e820d0415e8ff71cba16742229443116a3cc2013c9890c9a32040048c3d190614cc4c5868b0cee1b8430e85971f860d1c0d1835705321e4c4508c85120613ec9ae8a530c8e06ac23d8026914300243709631289e3b823c9c29903a22284b3e464d93121b0c3268c8d1922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2802904c7a1210d052608e8148834b11ac23685e882bf2a0c5228351149d04ae0af812b034947f62c093a69aaf1f0c7c54c318d0219fc6184c019aae3002807d00f197614d467051ef98da14dc62e45738da615ca621c53922891eae3d58c431995447e88f8bcf0a762f0a8f6c34918ad30968f68c1b0a7630928f6c5390a6e305a631cc730a6e318a8ecc0bd017602fc1bc83ea832f11940cb51c98a6a326a8d7cbaf0a6a2eca8a0c34503f1439e3cb87a323e143768d288590f864f5c2328f1526ee062c95650b38d020b1c0839544a0ff54eca45813f1e29407ea978b3298ff2e9c29c8ba0863b31fc18e487390e6407c2998b729e7b53d479e5013813a112a7e2c36b0c5249aa7c6c5490de247e279ec21d052209ba57acb070a6e2bd2738c1a30b0536960cd8e709a9f124424580d2995314c429b8ce28a7b14f435e4ca3ac421682624c4a309dd310e29d8ce898830d0c2a1816105630ac40539684982b12ac6a74c1383a21802606c3431c71302e1a1957495cf14dc29d8ae6981340f455447d186821f425fac679094a19aa5c7d06702863bba139c26f201609ca1afc44906be112a595c01724e1290600e809f1e61274633e85310aaa439a39cc4a50e7126860d180d2933b548423c88cc86370c7c18d48398ef227dc98245658aca106c29247398cf21ce23d5c5390a6e32ea351cbb10a662eca2dbc13f21650cae19586ef012e304c1a185b7194e1a8c33c92108d4732b45dd8c950a6e1a8c5ab907f0e87182448446a3857a009c65a83590d46422c1ef823303aa4f52351ccad0c5f322430391af121116de1958097004e32b4012862f0b6e13fc196462f996a2eec60983590c5e1d0c8a0462fa5fe0e1c32d827106f20a64b0945b7812e32545dd8c9f1bca025c0138cb5195a0cac5dd85490686304c1ac810302f6055c8a092ff2b3e4b5c45a89048657025c1958ca7004e32d46238c13195a2eec2db8c950c5e327c3d581ab09ea297a317c3592c5a155443895a7242a1eb40f092b3234116de33883590a6e16dc303860919122d5c2a78345014a18bc64f84152d1e32c441c849723da51f2317cf0721b916de1ac868523ba217c9248c9f256a15442b0c543218a515a195c097004e32d46568c1306b20dc419584f10ac10cae303860919122d5c1958dfb070d158604b8c951776009c65a8c4706e2304c1668359195a26744d085610a763224247832b1bf645cc1c38b5720fe45049e692130f360614153862e8657123c5dd86ed188e304c19595270aa2054c90a89e120fd15865dd82cd0ce2217c7c690bb256a41fc0818dcb02ae404a1d2c4990ac1047e23292ac818f487c9d040258686152401280c7137a27440d1819b1d7e1cfcb4282b12945025e351895f023e0e945fa922b109a469c1ac85b7241258b45208543245621348d38359241258b4520884f0f5a12ac04b4a4195ae5ac45d945b793da15441ac922b109a469c42787ad194658b464d854328ae055c96f8bb6874b047c3518027182a303c6048c0d245614dc42783a5068e406497f8b2a874b009c60a922b109e1eb4606886d0aa21554605854328ae055c96f8b8e823f13c43518a4117ea13e46208359059a161433789ed2456493ca8a8551109e214423281951d7e1cfc3d6847b074a29546408bb1023e181c96f963710210e96915884f0ff61f9c3d683590d020e94034943f1f8a4f640ea8a23046624121d2c3a5175e1d1c303853b176616dc2184c41992213e43408a5b00d22eda5fac681004e32bc5708213177929060138c152392303a4b6c41d0bf91a8e01382e914821a8c4b68bf51892310c91589ed109a15548ec8c4098930b348d2876923fa4804427813f295e1e64b814bf589e21a8a386c70d0f2d25b60138caf189213c4654854d234a3cf442781ab0f5a298419d811702ae04d45ac8fc517791a8e5208681004e0ba45fa8da50d46310c4f6869f0aa215544278c410f5a150c4b694568d471a8c8f78c8ea4132ed4b588ad88d470b3434091a513da4f5c3b4920123fa213c232818b027e52bc08f87ad0d462044af051efa95e47f26d2c02706e20ba45208bf50d0236948f78c3f173e01a427c8a48a3df47bc9048bb1065637ec1c38fc51699482609e91fd859a46944f693d72402213c42c84650f5a1f0cb4995e1260a09ec93e51ef8b0a0b348d289ed27ae1da4900884f08ca062c3d687fb2bc23a5c073934f102136966228bb70d0246946d28f532506213c42c815702061eb43e19013133e2d4a8f6c55109c92fd63408027195e325c5fa8ca9234a14dc42794f90f5a4064303833b16b2322c0ab91df868a301e052854f02f92fd65de868100d213e45304a41804e30546078bf5180e477c60694af09ea29028efcc1509e2301e5fa8c07171e19f427c91dea3c3154439f51df981201a45204c07981a577474d84e70aa2302c30394b7082a301a8ecc359234e4ad4911855123b20cea8eec5552b751eae33d87ab0aa247660ab86f8a3a31bc401451cd8de20e628e4cb8f2d622ad287ec53b228926462a7899085d343f41748bf4a1fb0d241a68c149fcf09cc0e2900a8bc70b247f34027804e13cc2f147938dc218743c98596a1f718dc7e1435785320d5a879c2c1241543b60ef8fd2a0f71b844a645e38bc61b84013894d8cf225322f1c5e3195a1b8401390ed20f6) (ReplayFast.packedGroup 6 0x1e0c5524a8995222a24549853b20394cce5748af30a764cca8b4d16925b31bc44a65169a2d24dbc9b892d9135a4c441e596cb17954dc659b8b6516e21a04074536f97da30d499d8b86a6235b2c5eb52d9905a215434f96cb17390e5e41484ed072e17128b4c4f122d1464675883f7221145a6915884f1052464496c907d135a0e5e1cb9169177d0e5e9888396a5b348ac4278799183a182c8a28c1d0a764b648438bd0a32348ac427879926de46449b85379879617129b8d6a9228a2c7429d8b1aa6df2ccc5b58b610a7607f48a2536d953a2c3cb658ab0a6d72c145748539266530765e2908718394d968c89144a68f2a745878fb715611eae3d596f1223d4646304919f0c0e4642620c2c10dde31049b08c11039a19649a35191a4ae2c6a8c7d18f23214cc634e85f299a7334c9984529811202342945361868656629afc09f2bcd4d76306964ca48f14742fe4ec38d2a165a75ac0d1248d16562ca8ec31d694d661a1831f07310c760b3831c9b5f19946d753518a9a57fa158c54906860ac29a4c4d10b45473618f91cca68f106c2fe42eb86ca0baa559cab3153e3b5455f53458c1645129a1d20315414d0660a89730a860d1483086fb056a08ec137533faa16548a35dc6bb04ed07ae14181eaa67b0674069533b83ba3d4a29ec6ed0a794ce6a7a94648e834ee43a0519f8c0e18245964cd38c0e182454841fd86b248ac42687a3109e1eb4927886d08ca19f4b5182cd2d260bbc11981fd2c12467c3058cd2a66719f491594f9109e4cc480c860715214cc654c860b15d14cb6b0a910490d30654434532b9df64ca68e7968ea64f2a5c29b8a929dbf05442774ec38b2a3b0c1128edea537094c94d90c88dbb5abcb3e86dca3d714e429b8b5a84d3014413443578c3a1b843498295060a0d5c36a46f58d020b34a8945178d2218ac37a851723d54c960ef8f6aa63f08cc9014971879625c298ac61d27f217f432f88948a2f145c76e530f81a646741b69410912b225418246a1a54e1a8297cc67126f517b661c8d1e860b1b8430e92f90b2d0a7e26d83048447088c2f6829ea603567c8d4819d0db534ae2ff86010b66107a523c349148d15f62be8d2aa5f7106431885fca5f34fcc36a4e79827e39e2365c03f0d954bde367965d0bf94bc60e685fea58b35dc96242678706099c01b52ef806e10741f4496da512022c1c1896d006d0a8615082990bfd4ba66e592c723414b8e119807a8f271b8430e86930f221e4a96ec6e10c3a1e4e3c986d4a5b3309c29d8c1c99ff0b341a49200995332a467f853319d511feb35855708fd354630386ae98e731cc1a68d50a5a3181c3048b5ea17f153c20a90bf0df54b1e119815700f54b1666b860b170d4b0e13a8cc2a583181c3048b3aa57f1544954c60d2155401e29d900684e309c4069529da94e4a748ebc03525512956b8a91d6933729544cd8a5aa573352c1e492aaa53f0d641a68bf69f8f3a7494f90cc9ee320947b88fc7105a4fb28c9c5b304cf099c8c94c7398e60d2461752a98b664a6265dccbb0c0e18245ad47678ece321c3058b52a54f4a9c9548cf299772dac3058cbaa5575c241a6945aa5530f141e48cd4a54f0f1c1e48cbca53f0fdc8674f6b8ce23daa94ec3f32ade529c0688c12a53353fc2fe526f8d2618c493752958cc619a40d190eea327104c3015061883650ba20bcc15082e236a7ebcfd720c1464667483c51995463e1e383c9197144660d183789def0fdc88c45af8d2e16bc2f74a57ac12529a2b7ca5714c2155452c456b8ade15ac6084c3b8bb230ea77acef51dee0fdc1fd91929deb464477a83f9231d4a4e2d689b8a52300cc1ed4f31802a3cc41ca528b8a9a153c1ea4efb8c36256a77bcef707ea3bea20bc41701a549469458ebca3d305048324391a4a253c41c845458a8a47a2947d6090be54a2e89783f922654a262ff8601011a0e0a941c05707b54a0621b96189d7344241fc910c856743ac7c3824b223901d6159933100e93ace75a8eb907ea3aca93dc03d0076000a424c84924f655e4777527d80e60e1293dd5b507ea3ba293bc0d125251dc63b882308adb19cc412882d079216f43278fc6892715b4249484b86fa212c8205275946214d451a5269804e2ef2381c695251d0e8e03283a30e05499e1158810a4cb313c1e58c5a9c2f0eec0ea8e16853f0a7c36b43a58ff60e924c8d34f0e8e040c4c8435b878e0d6a3bfc3470efd486e9c88d3b2686034a907d21b241e14cc67e52638a762d7a92fcb1d0a6e2c82130c26107c9131e1a280a5098d496e1199692a4af07847d952558d4a213c3cc952c9187230cb31864693630a9431b89b106fd48f61149152a477075491cc3451f1510060398400a02b4054b8381df162d46762c0919ca46b182c919c53b078a205282ec027192d3d8e1a093ee9dc719fc82e42f58d260bd2657c027195d129e0408f6280f3129c03c47e18a621f82263c5371dc50ee626383b89023017c940419183222042475c3c511d51bee25586fa85cf00fc173522d83165032836c6092465025e34e8096a07f41b481f4a6387920f1c53152299a9618245944d1599ea14dc68a521f96fa14dc5b55021a04214dc978521ba41e33a24c8c3bb1321486608b854d0269484629b8b04988302ec6204ae795ce2bc429c8ae2a4172f9429b8bd294031ad4137426984d2)) (q (ReplayFast.packedGroup 6 0xf4e1a186e50732153c8fd8ca52346467417a8882872f00941ca82c11206451a095c3690256026c7a891468257153c1a1812b04c50e5601286e50402153c1a183951ce618dc36b42a18e262192012c201004a02942a79685057a4bfc96b908a84e31bbc8df4255822a494a0e9c09b18164a0c696412bad0a03c4a318d2d23510096100869d0dde46fc01282712d8247642a7834307260f4c196819d259d009610086ef237e00940f8854f068651b4150812b0732381c6d68dbf07d640d42c48e04825704ac10086ef237e5b048ec8a6306f2066c1a1854f0d3a0e5a095c2010dde46fc150869d00525c3415280a1011e5b048ec81f10a9e0d0ca36865d23820e4c19683d30256099c0e982330d3a0cb42a792cf04aa055c352884f0f5a515212ac6a5109e51f43fd8787012e2e74304825487d718f421c85fc87a71bbc8df96c1039a5b9c1f542a184021bbc8df96c123b2153c1508a6306f2066cb4242a18dde08041a1869d04c60e4c975832c84e3068c1508378804b541c100854f0686123c39f8271004a245c2b8857308d109c605292ff07a63972012c2010de247048df873f091e153c34e95c72a0e0d0c8ec802504e20cb4967819d1e124bc2389c0351cf51236970878f25bd0fa6389844702f5080634e848d0dde1a7410081fd1fd622d415e82a30052567c4de9219065908067f582bd0dde07f4014834707d2404c306924f0402266a809c8b506860af47fb81f5013e015479843e9916a0d0caa082bd0dde15241c392170cb619640fa87d10c3e00d47fb823d013218841f48271083d3fae0f881fc9ea33954b734e2f8c124c92135c6ef06823f7a132d24f257e21b212ec6710c1207948d8409d882a150406284ab2aaa4e3ca3e819d04ba112c04e8f17039a38ba12ec6391c5e353a0b2c48f0dda186cb048647002e0974106407b92c6123c3768547082a3f7c8fb844b00a6027413582650c8e01ec1f4816503992e7658e91f3163d2cde33e86811ea22e72544c6092d962a221d2c69f109e19c4a7c901916e22cdc1d28b7a9fbf150420a920d0cb6196429294451d0e067431081cd1a9e404a7dfc92d091e397431092ff22321cfa7a8d6cb166d3cde30e87d707193cd6788935d22153b762528ea59d0e51f4306949e9cf30d1c3814cd78dc253ea621d31f2c1131063039145108249a260ec027191530462d68f5096c308cca3b43578f220d5a55fc6650a4d2a268a28f372cbd298e066829925e12906665860b16f926b61e383b293372fa45eb8207179526265338a6f078a296a4a4ca631335246630486071635245e3719632882f00bc20b45b38b664bea3ebc6ef21e5189e33285fe836701e40d943b982260ee20cbc28d032d159631383ea8a530d1452044b18a5212c22a2c6931db907f60fe869d091b15ec4c4447f8cf242f223bc791060d11a660885c88403530423482010ad22bb2100c20115f2081c58544698c0e2bb40f094088403181cb5441fd83fa080437782bd120a08cc3528029109e0d1caca4271aa0e15242b28270880314ec303901c83fb07f41008bed179610045f4820700d62f5a200c1fd17da2f2c48084f117ad0e8e5eb83cb0a761f6a10dc6790a8907f6100821b26260af4377922b109a469c0fe8bc326822f0417fcf111f7e27420fec20103fa1bbcb56821b2456215c41088550fae213c3f388290cfa0bfc10383a317610bfe0748bce8437241415e834108d247441a3829906c621b490d8551091a3afa0fec20103fa01ac5e2922b109e1fec5e8821b17c60bfc5ed894926810bfe75289d108461d1a17ec3c50801086e915884f0ff62f145e8853b155a0d0415e92ff137a47341ea8bb705fe0bf451c83c500e6086c73c84c283fb2f1423b8be3155a2e640fe8c4288ef2f142788aad173207f487e8bd088d315241a0869d120a4bfc4de92d7072f4b3c196420184020e5c23492c52d965aa454e446984020e5c9628ab117963cd42348be90a72597a234c397040213c423484772d962d9223bd2c508d23f7cb65847716e111a65588bd7164e2f2c1e589ad105e200429d83cb298e03a21cbc95f072d0ff680c884e8747181c3b583a2872f48ac4278201072e41f4b588cd315110e5e1fe93712456213c30481df072d0ff633e8b1b01d22c72100c201258a2fb45878b8703ba0ff481793e687fb08049628cd7170e2fb458781dd25b22fb467a853b27cd0806100922b109e1e64998891707fa11a4a96936a88d313c423443fda456213c3cc891708d20ff496c847e87fb0ff46694917922e257c5b5491796462d8429d89190d323fac3778a2726b23104995447f978a310c5f14469a456213c3cc933308d24514a968bc50a762f42234d22b109e1e641fec60b2a5a2f12100c95f04010e8e29c846909020f1c2aa843129c60ff2100cabf0402334c9b6922b2666213c54484ed154a2aac1038aa684032afc100936f07464c4423f8c2126762f2a23fc3cb040e26b45f48c2f241220c21d1cb8316ca081c5b84201957e1eac998922b109e1e649b2922b109e1e643d58201268a3072100d22b10ae208442687a310aa1f5c42787fb0cfa1eac2e38b7d16d62ccc5b0847f16a6245c41083c508d212041fe84bb0ab208041d14abfa2d213c49b88af9153a2c3c5768abf15620f2c9a3953d2ba14dc6669922b109e4ccc544907d154e) (q (ReplayFast.packedGroup 6 0x125c1dd8d1d1f3e1cda0a4d11725c21e7c3a491d11a16152488b8a850d36158c5888cb1284201cc0a451d1a22e257c6f28cf6a22f5adc4af8cf69c9f1f3c67b47d389e233da3c4d1171211101e2a48bef1a3a101c052968502ae2c440f087d3256d101e1a186f11a3a4e548c98f7f19ee152435e8cb125060f240f88dc284b32fbc8e882a50a920d0c0c089e1011e2e2468e8609272a0964203878885bb041c72782dca5f7300c07e8d4a8f8b33745e48ed718a90e7e290965c85770e7c21482bb0f8a0252975c0cf070e12524d0c46b134104063328667020129563388a54898b13141ed459188f616421f6d3eb07da46042e5912ca5b35a2c96b968920a22c9294bd297150d4b5e586968917094b46b018706a36b0b1c1a891b4a59314dc95fc107130643f63cc87fb21f94a6e0ea81fc8fab0d643ea50fd85b6194c804411f869a084c3b48ed52d96493c436870703160a1c08f50f78ce219d45db4fe38d3e48ac7f15015996a0d346234fe38cfe32ca17dc6630cd2212417d84ee9ea30d345cf4eeda53e2f2a71ac6ef26c11c8606f872098830d6459a4b13959e0d345894b6b80ca021422d92a292b740d40d5886ba02a5c1c5d481dd1685104e3758028853f1a2c36f84db053e3c621dacb6b1fc62f4216bd0fd2205002616b86990b5a5b0430d968f0a9a19e4209886b006a00841da841d075e0ea4aae8f510bde002416296ad070e0be4081863f0d4a2124427879905b62ebc87b8c4090d7104c34c85ad2d825a3c2a686790d3a128c435866b18220b5408c84cf1f0607f44ad86cf868a1b3a4adc6990cf2186cb04873312b659f427a84df275d104e2d696c12d1e104c25186791e8a304216bd6090cf2128c16b8e350232044c30d96092cde16b4b60968f006e0ebc76d42d781fa19e42d684a30a9a133cb3893c10d2e0b5c3354e899dda3bc42868e88a533469c78d4a41a5a229025b0c65116c213a27edc6731fb54a4605e80bb06dd0a7e0cf829e9e6b213c4268807234e3cd2211c45308464d5a21bc4370d792b46a9c8ad0a51f0aac94d5263803a4a4220fd55d083d494e05e93f6908b2114b3188e6a453017c0328eeaa433119423191869dc318f47705191a322441a8b2cb4322ca2df2904d6bb1451481635994fc9fdf44bc2309134850706e414186169a6b04dc7f78d3504393fbe34d8feea3ef325429d8c88a3d719dc36f91c49cff0b5473f47e187761f828ecc059006d474e5d481ab1471468e20d8c12a2d319d455651199a9e113a52ac6730cea2f4212ac34509fe0294247825514aa474a88bc1e116211f9633887e4a22b0eec696489d913a52741dd8403101143f60f081df163143ce315895aa1cb4394578853315f5439629892c89ee30d1489c42eb86820baa564cac50a6e2b220ffc6711ee106fe0ff81bea18f40d429b90e503be431a872d32703c2497a604cc09207a077c58f50bd8ce242f2863c1e5154d42f61e48f7099471a3c33b8ca30625412650883cb14252ace5598a0903c22882809d0e517753fbe16a96229ea316b483991cf12b5346e68d853719f50d8e1a1836307253c2668b853919b13a5e1e48bbe9cf719c429d89709cd72f9c29b8bd4994b318429b8c70973b18245ce4c0b8686095204ec345013a3f7a5cec1e51ed52e0e8f5926316d12cde88a911707f23aca559c1e524092a5e2088c129513579458549ed970614dc5b84469a18e11a24cdcbe90a6e2f5a44ac645089521fe11e82628f570db46a746cf813e4d422d7c7ab15cd15c6b5986030c5a564a1d2cbaf0a762ec21cbc3c9078e312a1cac65d27e900be00d802f07b658a212dc6e10c3a53ec2cb86d50346353a100c53b18b503f607e8201014a0d142a786350c8618fc7fb83df2d5a22d40fa8181022a15c2100c0fd025602941a283df0d9e4c8a095c0170c82471207ec0fd02561a74012832f091e096c352884d234e213c321928f046659bc0f8946526da2acc10084ed268504ae27a80fd0c6a009434e85f30b5a3a1c247825b0d4a213c0959229072d096e12d8895251d04ae01280fd012e123c352884f0ff61e6459b8395074a0e5c80c886d173a04ac97091f32c1a3a5c59840fd8d3a03f44b186ed0be616b4b04861b2b8e59bc1209527003e00c426b85ae81fb21fc2a79331138216b4b04898f0cf2412425192930d2e073cb4182672b8e044c07e86b502f5263e34e850490ff1a7443f8917882a263a43fc02510fe2cdc0f8869d0652025c1b886a5109a469c42787fb09ea0e941ca8397151248a45ce820103c244121d2cfed074921fe37094fb24e252ec14a478f87b64a0c92946dd8f321eb424646cf8a9e0284735457f882a21fa2b9c413006d15c61a294c9030112c631586dd09ae256a234cc590a62316a1f5c679094a10547a2966728fa058c1c18e870d9e41ca1e9c15313c10e5eb1d839590e65b2c17acfef240e2f3a131c54327ba12c2100ca9715160d64132962d152904ae5b48b2f13da0d642aa826516cd044683d80230a9e0d0c37286bd07260e648df91c105260da4095820105ea00c4088929908223c02100c6e5237e47ec7a88ca4804b009449a8200804b0804012892d04c50bd6acf8e870da651f2131c0250dca08042a783430d7a1a741cb8399065a0e54b7b836906ce0f4c17a91470136054c13142f58afe555417a81671105) (ReplayFast.packedGroup 6 0x57ea0e9c20103a609c435680c50bc607342078243048e483a0e9c1d32416073488082f483a7073420786ad03a607941928ca9022219dc36f87790c430ecc3ce83bb0f1616be9068d2d011e05bc97188a6864b103c0f287790f3a1e2c0e6802d22025abc23490e5046641b20e9c1cd241e44040e94201840243941928af50aee23ca192c67f0d3e213c3d68799081e08048728271005a2b243bc92d1068e15dc3814271839a146c17a4201839a103c1218201048e0bd2100d255081d0736439840f15ce07340ee911e839b447c207802d04022b9c15581cd184a1a3c41c9571113653020e6c40f005a080457382ab27b500b601685af0c4103162078243218e40d429b83b4805b00b42078243039a03120e9cd110a6e33c20e6c6e5232610540e98325237e47042fe860328a62372062c02d081e090c29780c50dde09c48e09193082a074c7439453039922265cb8537172521fe44488c68d87484457946218a5e0d0c01688e92bda1bbc13891c12c4e3a1c3108635217d00b6660887f0c9a00b2207c6c3081e00b443fca97241d103e207887f117614bc49680c504d509560528d2d096610547438ff70c02199433386590cbe08ecb3382551fa209da52acbe30a6e2f4245dc6c311764c9c92f96f1243d21fe2078b830a5e1ee4af6887f109e1e6488f929b0ef1103e361840f10e521fe35295ec82ff05fc1198f0c90e716bcaf6440f8d86103c55b8872881f2954361887310fe02941a2852f2a822a140ea83df002e103c54bc6ad152d2a163569079150a481a207c895081e305469d4a858d4a46cc5424a558d8621cc52a8ab7805a2adc28d8d1a956f32941a2852f06aa39aa52ac6c310e621fc05286ad14aa11a420a8d2d2d1e0eec0908c6e952f0bd4b5490e494ab21cc4c98a54950b1ab488a85c494ab27b45018be893db0d14915834d109e21643d687c3180e29541bf487f93da21fc5018be294ab0a940ab8f052115280e89e951890ff14dc4c9887e93db33cc29b8d12867f4b843cb92b505920d148788233067e055c603487393da21cc1238b8293db1b0c45d88731706576c4f6834d14061544954924e94071b0c45d95dd2bb522ee5b78537170112ce0b184b32ccd21fe1a2852f23de34541aa8bd08fa72fe429b8bfc8f132adc29b8aba8e9330a429b8c2e8403575c1008c4e8e6f0d1413b826f013e21fa361c6770dce1b0c39b852f0f711cdeacc88728d871ab41a2925f0be24c9c3618f25243d1b0e5bf853716d916fe34283590d8a21c43d69693258e4b52274cba30a6e2e9a203c3692d490dae726928c84ab153ca4e8c7d0a4909360528878829319d40f786af054a1e844f08e5907bd04460888c7b029234845f7824d04aa30dc1a4836306ad0d863598d8e856319d435787b5121207540f793d9054a08cc82242558292348434a824d17de044463d8a0305620d1c1b5836d068a0d8412a89931e1224240f781d5054a486c05f8d7a86c7278408192e10f2e1e6495a87bd0d864f621b0c24d029234844c98360856305247618d20849b2c440a48d2117de34749ca87790f3a1e2c4168b890c12044463d906d0466337c2d285be82932fbc0888c7b069a09343bc8ed70f3a1e5c3cc8233105a469c3de814909d216fc68e424d880e044463d834d049a4f643da87ad0f7a0ac412a8d16849b075412682a5046609148228b88849b044463d834d06fe1f0c33a811118f60d341bf88390f7a07543d693d904660d8c357824d171243c41b04363846607541b190f1080f4e5468e436399b23c2429d87d28563044463d8675069a4c149108a8509ea33dc29b86af02923b5c1288b89068a0ac41b0c36119b105260888c7b260a0a94119824917120d14158826f1e4633640888c7b069a2fbc33a87970f421e648ff92b50f7a4f6496f930502ae052478486af06c3181c68e414997de19d41b0963702910d86124825517110d561a680a505621ef43cc87ad25c23b9496f42b1a60a0a9460383df02ae353212ac255068e044463d834d280e348212cc673117509568a08cf70ce60d142a4838717de347412c825519b214ec303885f0d5e4ad43d0848c84b3005c67b96b925c21e5c95a93d90466411484581d519b21cdc3038354829356a4685411197de0ac468b82591a16044437796ad19ee126468e8149186e2c4492b879f1002273465842b182221bbcb568d1d02923efc5f78b1119b21cdc0f08607076509660888259054633da12ccbef02223474501826b19b2181c29d878882232fbc08885490de20d0c5c48a03056234741b0879d0f16101ca1a91bf011e026c453825904664b3497843619a3a05247db8c3685632e240a48c371a3a408c66c8b890c160ac467b853b0cea1d7a1aac53b0f3a1e7c41688012932170a158c4f102232e245f78675022233643058f09029230dc8ed90871621044668b82b106862e240a48c3714061bbc7bf8a551a3a18240888d210d0a0d648ee92491a16154428c41118686153c3778e7304e204442cb8cdf05320e2412d42b19a2e14c429b8e4f1a150526377814917de0b2418d8d21063e0d0c501835506c60e641a38361057a38e41608b891622077485392b70f2e055c40281cd129a2a5c8d18c1319ee0ac4af68d0b0806345c2aa941682932fbc88b92e10f3e2084400895f19ee2a140a48d170a6e43fc80495b11a16)))) (q (q (ReplayFast.packedGroup 6 0x3fbc89a818b028a3f74302813d02d23e1c89780ef0076037489890ad04fe44b4ac084292881037603f819901de017c00090ad04fe44b49f587cd2542035695792a327a609e48009132818b03cc89a818b028a3f7430280ef00be04f40008dd30cd2198c0628f8700fe00ec06e830905a644ac856912d04fe137c8978fef05ea0354847808902ce0664a5b841720020b3443291330566082a06ad1350316035217ac27925464a849f540d582ae0352166c07f048217e4121913701260a34943427f81de42b426f88f081bb03147c380f3226a062c0a28fdd0c0a03bc09e93a52b56137c8978fef01ba035606a811ba11e44ac01d807f226a017c15d93eb059a44c2062c0f3226a062c0a28fdd0c0a03bc02f80c5033e066484784df1fde44bc040912b009e021c6e9817502e6046c0e7803707360bd41f392a1254609fc14691210c7644da17ac0011ba64944478936708864baa08dc3352239031602780870cce03cc30280ef027a031418482d306d6137c895816902360e6c8978fef211e13341dc808111e20f9c166d2a126fe4a8c88e828d0399082626b912e83a7135c0e9912e81b3120c3f892a10b6102f684796812261000606c9133000202f48978ebd2172074e26d843b208502f626b8001800203648999135015f162485c4001a26a000489780af1f0e42e475e818b01b244cc22b80bd017e074c3f8881309061084213842f226244b42ae956683a702f406c913325424af4b3a813d0c0a05147ee80ef0b620356856912c815f00048979135015e44c475e80d9226644d40e980d52259074e21187ef0fba246a06ad131074242e40c580d52242019406c913308ae02f40e9911d04123caa0e9c0532262035406c913303a64c6c75e94650d9643aa0e9c3a101b244cc22b80bd2b6507362fc9136815f03648998457017a122485c806501b244cc22b80bd0fe21fb495081d3114a48b2000d1350002073489880af1f0e074e06a81d2815f44d400080af1d79074e890828104f644dc2fc911c815f073489880af01b244cc22b80bd03a61c3c38c880f0fee4b4a0e9c0bd0599073606c913308ae02f40e687f10fde4af43ee81d3224203547c38ebd059b0bd4b3a41d3850244dc06c9133031e246c896400181b244cc89a8457039a3af485c80d9226602f417a805f0fe21fb495e922d000201da0e6c0bd01b2122489940bd83a6036405f80bd0bba073205ec1d301b244cc05f8dd3226e1164166913507c644b48e583a70b8e30ec2f084df208601840ca838f224203547c390b90c0a01fc2c488b91fba015c05e912b051a49ca05ec0bb017a02dc72685e8871f018489a9137017602f405b82a507da3e1c0298e4d217217a41c7912b0ea23d3c0cb43ed81b244cc89b8281226a116403f955f102e18521f1c0d922660ec61fd8ebc859b135c0e9d25101b3036431a913681bb42b447840d99d7a035c7c3803b03a6037489a82cd11e2036403b80f389b6181206cc2cd225e118c06e913501b244841408ebd00be035c7c3807f21721c3c0798823030a423a166c0dd04e3135c89a40dd83a6036489082810c1a3af402f80d71f0e00ec03f90b908ca062c6a1872710464a8495e92af0eaa09c447882f5102203747ee93bf273d037685c818b01ae3e1c03f8ebd08ca0364890828103a644b402f8d43257a1834950827111e20bd416680b71ba6015426f904309a6137447681c501ba00dc1d79131286e090c92642f589be1812138cebd2cea181426f83ed225d03ce38892af0e1e074c89680d922420a0475e805f01ae3e1c01d807f217203cc41181872086025421491310a42059a079c0d901ae3e1c1388711255e02fc05b8dd308c6117c8979131075e556c210859b294e479c7ee84e30bb203cc432427184e21c42166c07f1d7a017c3938271a55e44849c590ea83a742e40e9818b030e44d426d904283a7074c897846301b244841408ebd00be035c7c3803b00fe42e405d8d430e4e4af4957827110223cbc09e8605018a3f7409b90ac84e33af406b8f8700760364a32805904e20f8c926427187b20ec4210859b1fb9074e06c912105023af406b8f87007601fc85c80bf016e374c1d391e709ae137c269913520861814232818b102223b4a3280dd038a47620e6cebd226649441fd91cb2259031685c8ebd0c0a05149d18fdc81231b7c3458fc327e61b5a016c1cd005a146c048402d818a00b420784690692074c17a4091839a031404882710b7e34520e9d57121c9024601680c5081e074c2348fed06921a1416680912d26372c0418235243a0bd40f2879b242a1df4909858708ca142403080b4812300b423480c5081e1eb43de809121c9074e06281cd005a103c20a968f0b7e318c0e992e90f5e20ac4638a888b7f10541ac85bf0c1a42ac30085510466488c9819692818b03140e6840f0486408412380c5081e1d24310834d0f1255c44444621818a00b43e941d39a3214dc67c40c583a6031438144e983ca2662062c0c5122e0732132c34d04c9031633b86e70be2031427486c315ea2a2434181cd005a2b241a686ad129612ac413930d28f913a60e6802d081e1ab443984e923de1884a9648738d5a21cc68a899b1e4a0ecc67c83c9196521ce20782ab107257c4905832514a91c0e0e9827184e23fb2192d003118d09c60168469081e439417a820183ba) (q (ReplayFast.packedGroup 6 0x32c8998589015e3e1c02b912d000204942108053014e15440079131009e3f741d380d5096a1534a9b813502ce410c2db803d1d79049606580bd22661624007913108ba062c04384870eba06ba08dc0cb225e4944007913107424a840658f932265015e06580bd226616240079131010e015c75e40e7821a12fc07040cb817a062c0278fdd010e032c8218e8d0e7a478c3ac8715023606b475e80e71e5d046e05e80cb2086013c7ee80df001e44c422e818b010a021c93640cb8236423c065850702cd032e26f912f0236423c065800f22620e8475e805f017a11740c580850e4e1f7420640cb83320224000827901a611b489b82810195046e75e804f1fba017c0079131017a11740c58085010e14347fd80e124fe4e349be8755035a039e15480ca81b33a5438740cb8c86448205ed13509ae02f492880bd226a135c478913508d6166400084950842003c89884d7225e0e8422d804f1fba110c7c384d90b3502f689a84d7225e003c898804f1fba136cac082cd2085003e00780d904e1003e0078f872172013c7ee80af017a44b402580870196108475e88f12805036685c818b001e3e1c0278fdd015e119c043800109be039c821873b11724abc2c281250929003e0e98439226642e400791350b12115c210811b2725003e10490b9001e423c0c2808101b209fc0e984392266108405e912d011a0004159827901a6068c895828d039a359a159c3f508aa0194392400f81b209fc0e98439226602f489683f508aa42e4046808700020674069827909b6410c0c3800e81b3074c21c9133017a44b41fa84552172108489a858901b109fe0e98439226642e4043847104fd074e0e99133217202f4896804f1fba0acc26b84db225e410c22a83f527d60b368f28e8c857702040c29272856742e40e99133010e09fe89a818b0b1206bc08d875483a742e40008dd30196214c8e793c902de14f208dc0bd225a1f2c94285b1023644ba05ec861017a3e1a08dc4d701ce44d2057d133009e3f7402180871d7a501489680af2806109c05e9130815f44cc0438ebd280a44b492880af09ae44c489a94cd0e3e1cf4073c04f1fba021c26f80e6817b013c7ee8087017a02bc26b84df226a410c0ca8e6123c61c54b3a8ebc817b02f48998435019642e205ecebd023644bc22a804f1fba010c1d4808700ee1c3c38c87cb0fee0f9c00981d32086136c89a90b90b1202f20e9c0872afa478c22a93a11d5a423c89a934d073d046e23d9250815f135c89a846f0002046c8e78507015e44cc24a84f107a902be0278fdd010e115c26f9043015e21a208dc421086a10f47c381d30236410a0e9c04f1fba021c0ca8e610e764abc2cd40cb9d7a032c38a875b08ce000424a80870b0a16640d7818b2269032e0278fdd007a021c797807711e20ea46be80ca824b013c7ee84210872166c7c340e7ac9e410a06ac421084e0f5c0298f8680af58fc99b8422809f374c02b80d51f0e000402780e701aa3e1c02b81731ba60832073c387014d035602b80d5225a039c84780f109f242b205ec0872cea02f438a8eaf2269039e85c8ebd00760354896808f00ae15242c2808702ae34040be87590eae1ad495e873d255e59d404a8421024a015c043859905be44d40a7904301ce3ab2092d52709ae494208dc4df24a1035602b811b2086011c2c280871d7a501489990b9030e4f8c32180d52241046e02b8585010e053c26d91351d7a42e40c581af0eb24af413f96748197190ca3240bd810e00ecb3a87110e2a4abc3ad8095299a340421080bc80af3af40658057225a021c08d9133024a50147c3411b8196046c092c17302ea52a208dc057225a3af402080cb010e00047c3811b012a1c7c95e967511e217c49e494a7121d046e00084210852454492990012261032e02b912d0196021c282814f21723af48218041023601dc387928513e60b84195411b819614140a7904300ae44b404380011ba60ec4478913309ae18d432193c9226a44dc8908465050258f4847854f2bed037616390e72a75015e06583d501ba015c89780cb1d7a046c89981d308863e1c21a913108b60e8409282a193d60fba105c38b0e1d074e27d9462824b3af401d84212881046e02b912f010e0fe485c81d3087644d48218589029e296206ec0cb24c5015e065805726a5032e06e9133019613cc27a811a819713d406e9133099a44b41d884b5010e296475e80412c7e1c3c38892850f92032c1e6912f0026009c26b8a6109be44d42ac92bb2085046e266912d0206021c215842d1d7a0fec5178d0314bd0376043800101ba133408d93c9092a538489a953711e213d4481856e82370374000961881e7093c99f40dd8a96108425a84cd225a3af40438dd32172037447893b30c6a190c89b91210502135c89a846502d6137c847963d20850376020808700ee1c3c38892850f92032c1e6912f0026137c0929042810f021c85c40d58486093c0f890ea818b546c15040c181de42b2043cebd0c0a137c06280f3028a3f74302813d01ba021c0cf80c1226a062c07790ad11e244b47f7912f01de374c26a84e102363e1c027849c810f037407980c5028a3f7430280ef027a374c26a80d51f0e021c02786a722c213cc2f940d5a11e3fbc8979135031600ec077808100be0004856827f225a4fac15d87cd2542035489840dd81e6) (ReplayFast.packedGroup 6 0x47147538bc30ffe20b4a0d44178dce5ab4116440d86da34ea12dc5971f9a096a129ceb91d6108b62068be717c6109c5f28b211556231c418877703e240d45da822d085e13ec15280ed00e610f4117422d845a10345f38be3084e2f945908aab118e20c43c6860903e240d45d382ab04a608cc2158600845b10345f38be3084e2f945908aab118e20c43bb81f1206a2ed4a538429174e10b420b82ab0bea2e5c1168231136e01cc1918a368853109c2068be715562ed45f18be51642115421488be88ab10bc1528427081a2f9c0f88aab17ca10f60fd8205172e0c84a32442f881a2f9c5f1842717ca2c8455588c710621ddc81a8bb5046210a60398428885b10345f38be3084e2f945908aab118e20c43c6860903e240d45d382ab04a608cc2ff842b8c6e3aea214c4fb146d109e20684238be22f9a20bcb2115560aac5908aab206a12a4463440d9642105c2068be508462f8a20bc60917c510365f1840d172e1a045908609082e53e2206cbe316422aac81a840d0c125a9c3d48ba7068e38b4947440da06a2aac5908be30c121a745f4922b109e1e1cb04840f046648c45d3424d861e1a745f2840d1282435c42787fb049a182459086ef068209ac7bf8bd900ae47cc5da424d9fa6075434e840d049a40d2206cbc30dde103c5f2840d0796253402b4423a06a3f4a207cbe72d4e2fa45f1840f228a105e004802c881f2504304860716422f0c377830f068209ac5f48bb51efe2f6491580570e1247ca206cbe7128219fc20686090c0e1a7c5908bc3109e1bbc1a0826b0ff63dfc753440d82422f9a1f7cd8f1ec6040c1f6c1571b390f9eb7989a487c7077479490a687af078415584ed0ee10f361e3860703c256dc92b43b98f32495a1d8c539245d0ace0f08b00835b2a040bfc1e1143904d63f2884e81db04d451c81ad01da13dc51e4135856628c40bf813514750e96768876a856713cc15941ad945e153c0768a3d0dce19dc35e8345144218241c5856d03590e2e279802c856728f40768a3882ff28e407685f1147904d651c8a2f146614ec3b640ed8d3a03b409a8a3f02fe0c3c012417f8d3a03b409a8a3f144218240bf82b3007a597a076c38b01da1e4451f438b81da28fc0bf8a3124ea181c18396eb29f103b61d28a2d069a21b41c58551146a155451b873f01da181c518438b874a1a74516834d112e224c1c5922b10da3994306884f10b21544232818b0f8642ac9828a3105021f9493943a5804a029c51f83b1074a28d21d8c025014e28fc915884f0ff64bfc1a3886d0aaa28bc51b91f3043628ca1d2c3410dde22641518fdf146628c41cfc53b20e90e3e69684a50a7e05a4b3342b3946214e493a85cf146d04d651e838f145a48ac427882914420acc09a8a3a85672884012922b109e40642d68699056628c493a853b14661ce40fe42b3856619e476e8a350a623e3451b42b3946600b429986f1056628d21c7c37b147a48ac42c87c3109a469c33e8a210c1228b4a7c947f2afe03b42c38a36871728f4a3c8a2c87073b3c8a5822b21e90dae8af911104563bca1aec60b0ebd0cd6ad7861e832348f477340eda28a0d3433e858528f221b434f87690aa2119442c818b0f861cfc9828281066a1bb4297834d10da154439f867d0d3e21348d3884f0f5a20a4a3c858501da14ec5b085bd28360eec9b483a5235e1af437c816b0a7d03b633e869f10b21f0c98282810ed2062c232893312624b9c3c0867d0d3e21643e19305109a469c42787ad08ca0d345b0887d295a51dc19e80ed0a12064219acbc51286251c29a80b486132e341a68b4685eb089c4db42df962a2a7c54581e515790b3679c8b0f170e07745f640c1829e030201ecab300790ace8e08ea48553126479a4209894a12cc76e8f45070505fe44c817f041209fe34a8fc504b509c67e2885b1a9d084e7e286e10c8e1eacab24209841228ac44c85f1147605fc5058845040a0004193861d0b92239c3eb848b1d9505fe31b817f1456084c2f888e71476282c422820500020e24193421382fe082651e80fd14710736102800082ff18dc15286e102fe2334ab28a3d145a0d1c180417f839a28dc1528695113218dc46688e702fe28e4516834706da0dfc3de90191442074e4818d3a839b151c2479638835b13cc519417f8b0a00b436c8531146a1614016817f11320faa0bfca3124ea14e41ae8a36826b231c50541258932264208dd43f2456075442780d58f5a032e2a78345014a05fc87840bd9de608a48af40afac923bca02bcce9015e323c2f88ceb0dce015c5b48677005a1db48e28cb8815f2bc46748ced010e03f465c86072d522f3a043cced010e316c057860d28f2187467740af99da021c62d80af19de2f3c67480bd04665abc675867f04262bc205ecced010e316c0578cef179e33a434a89cb017a181c65c8fc524d6096c1a382a51cd902f66768bcf19d25aa457840af99d21da41a6886d0316493c91588590f860dfc4e3805708ca272414092ad109e1e64aea8bce810f33b402b8b69014e33bc9158087109d029e1b292fe810f2f3c3cc86ef00ae2da43bc81d52daa47140fe40578486015c5788bcf0592429c3ce882d0be24094675405799da2f3cb658ce8809f17c4422403d944e28e40ee8a18801f3f647f4822b1cb5000685c8087017a062c06591330b1206bc3ac811b017a))) (q (ReplayFast.packedGroup 6 0x3eca2891a88df31b2c16981f48d9713cc94985f28d8b2474827904685eb0bd405746c3acaa567a353c85b1a76335a331c5a71c5d18b66ba86bc8c430704805460b9caa239a302c3db00a609da2f4c0ed03c2299a2f0c0632ced176615e81f08b9f19c48b445bf9bd6471a079c22b01e516c61159108812318dc473829301211596355946485bb0f2416e44eb8d5e4be4260c7a12dad09660838258888b1794455442f855601cc0d582310ee64c1a192c18b08ca558a14ac5a717390a0e89e84c0845f44fc3bd41b98556077c43f418592061a2c36f861d052a1b548fe8d3b0c8e1114b4a8299060901de19290c8800b06340c28077144618240028a4901da079421784ea830b01dc51180ed004e298483e8a5e80ef03b40138a6100ee5b3c52f4077800a29241a080ed11d214bc2ae81e11212181c8918a52800b0dec0138a6101da06e42b2802714c2090c07688a3113e0b241a688390ef23b5c97a879b0f3a1e5c119827b030a4bb48d3960914ba1a0ca6a86c70c1e3f24956861705061c3c0028077045d15962b280ec8b5f19d40f789090d5e0a940ea87b50b3b57f4137456f8a621554889456583c2157606a84d90aca287c262856f0aba28422b7c4d909ee159450f84c509b203544478a170a6228548f583ea8acb1364279854a8abb14e427e8a168a97136406a802d0dd2284c29d8a110cee14cc50a91c5007a28240768a1905921ab416c879d0f2e20b43c591a7256a19342d78a0d077613761a68b610b85136626e84d9142513760768a1901aa1ab450e84dd0e52286a262c0d5142600b429984c489bb13645098a1d0012286226cc0d5096a14ec299802d1422522450a40d589b213cc06a8a1114320fb4303856d1425136650e80d501da28645088607228a287c9f3803d0dc25ab45099049102903560768a1901aa2874b658a03141105261a6836281ab136433b8a190a9e03543048a09068a529206aca1f01aa2834076834d1212052401e44d981da28648f58a09007a1d0a06ac0ed1432193450e80d52d96282206ac64d143a03b44968a1f245650fc766884f03aa040c06a44d38532096a262c567142912fe0a089568967545c79b43ab87561312135d31304d5115e32f845689530b5439540c38186298a0d2c0cf034912262999416890f066ca5c40078c5a001a241cedf0a0911be3388970807f00fc933446d8cbe4bda234c3431e61115e32c8dae88ab0d1490d41a581a206921f6c45507da283a22ac4fb04910fb612484f708aa2b041f68ad908ae0d34570445788aa2b04124868d15461b7c964845688ab2a8c12486770dd60d0c27d8a0f09e62b54164913b08a910b6b52856487db09241f684fb141d0fb61248457154610b456c81070a6e11a456b854307da15dc2a88ae125c254c438644699d922a8a1f6caa307da515a22bc4f315a91156acc8ad6885b13dc124442b820e46aa124c42d031a440c1248ad315be10b40ea818d0c0e009c570842b158219bc915884d10b221448d387c328fe4c14b1b8551054a1cdc56b443d869a2d82216caa315be092456996df031910ae1248adf03fa075455187790f422164a1f8f530d3e2b8455a867f2d4e2b72214c1650be509265518adf031a5b2c5018a8e8403186c2f941b9944629241008a0e831b2edc33a842908aa063460781b9188a0d0c19084570ef247fc4de91230ece1d7a0dcc45515b61b9c1648caf069a55c45a983452272326cb568c91227616720c6ccaf06b2063462282490f2e1de40ea81b90f4a1eb49ec8233120a10f20dcc1b9195d092617087a308d906e62348454831b32bc1ac868508aa10a41648675132a10ac362896909f6119452d846f0d5e10b43cb87990f464ad43de82f105de4684af09305031a06e413e82490c2d10b622a84fb14b63c0c216446f86b21a1416487c30f421c2c4d4957e885732bc43888770f321eb43e1877923424c140ea899f085511b622a8caf181e11a656d87d50be232aa22bc1d506422b6c2f881dd16a60af499c890488ab32bc656943f03aa11546228457087b10f45a94457857a0f7c0fe4455995e32b433e869f10b21f0c42787ad287e07541a68ed5260a4b44215c233054a1152214ccaf085231141a6842b195a19f4a1f8ed50e0e075411982a5048a11568228b52885732bc2148c45069a259c6578429188a0d341b18345190e44e48e444298a5e10a41a094a9085210ac6564429995e2d4c2178428887b457456d442f8dde14bc33b91f8885b13cc648442b995e2edc33e869f287e3b3442781d502061eb406581fc885332b48ca943e884f0754a00440f8426108c5f38427049b108c5f38213081e09345f1440f8846103c1094427804a2f8a211c2130ede08b2175c32105d5105e3fd88070249084e20b8be5045a250421384230852186cb04823b11e6084c15f919c8853105c5f284270be22f9c1168ba713da2fa2211c427082e2f945f180fd0845109e5f1822d082e2f94213847717d22f0cb0482330ce2181c2148b972d261ed4357904f068a44e40048be688532f0c303841717ca11dc5f48429209e17c47b94429882e2f9434c822d084e11dc5f49609046616b45d38bf5058a51dc3d7885124563dc45f344279786105c5f2802d00ae2f8c30383cb0be220545f344178b8e17cc5f185a7176a1b9c1168677082e015c1e483452272) (q (ReplayFast.packedGroup 6 0x3d5479d91cf1ec24a0471b843b1ec90f667b8868d047219dc040807f010615141ec84712cba160c019955d07ce03ec7ac8f5b0bf20bdc47343d98d1a19dc25391a92972147c018866b08ea160c36c86df07b227a44be8947139e13ec96488b688eb01fc04280d108f211d42d6850b110d15168f5858308e211ac489451380fe020c1918f948a173ed410e8f8e84733dc411c86df014a142cb5683d9805a0204041851307b226bc802893c87b3020404283d92895144e04080831356401449c43d98ce2202c1ec90771265142e11c86df010202144ee894711c61eccb56880b2896273a11cc34522721b9cb568081010a08e41dec9e713ae512c40687b511c6254a11cc34522721b9cb56802d014a0d6c11c83bd135e2714339885f0c0e27721dec081010a27bc40687b5077a0fbe4718928877b020404289ef101a1ed4041949286b70204042808312f2276c02b8ed3292508e60408083256a08e44bb949313cd08e695a88050102021404194730a29031e0b391cf0cee1a34af984ef083e033c29140c3818e13dc1ad80c7279e19644a78239068e15241a186f100fa0af430f838f07de040c06192cd01a50d6e477891f13f6077c04080831cde253a11cc94f11c61ebc8ff92ff123e54b447740c7810a0204063835b0472278c1de89d3289620343da843391c6253a1dec0c706b608e41de80c706b608e44a789e3010202141ec89ee877b41ec5034239877a10cc11c8531010a02041ec85130a2a194c325864f092e27bc2a886750dd619dc279868d13ae1514a908f1912ba0d1c28587a505e20474277926f0c560f9c1f94433886618fc32689328c7f02140408e91078a24ba219c0850102512c1ecc80d0f6a238a1dec4fb127a22b427989c5020e0e3ea4388e286b7031c4f889db09e613ec21180571162041c48a40c79086031a135c4fb01d908e62798938818f27ec4a7808500fe020c47187b10f161fa4453891f04d60a8c4df89d3005a10ca04bc2610112031c303820904c2025c5a883c7024200245bf4097818e025c29c8840818f082401280fd06b62cb45af86810d3e213c42687ad0f461a0459d92032c8e372c1a48cff04725544063435b8112098607e8025005a0d6c1ec805724b20e3c60d89b5234a213c426885910521fec3d187c306ae12ec668864f0ca60ef481493d71e2a4ddc2e091f10b8e119413043d98d9e081c04b86cf07923aa432786a5109e20a42e081d506b621643e187ad093203f4012820907b20d147c58c1906ae18fc61043d996ba1e441ec46cf81fa0e3c60b91a5109e305c5df83b915c50e3e04b802d10810d6e01680fd004a0824367838f18962fe461f860706b61a0424081210d3e317c42787e71dfe10c21c7c0fd004a081c59d897517ee30f41a286811d520e5c34f864f0932213c626838f10521eb42a18c1520c2315c2e08d3b03aa496c13746cf804a00b407e8c4f24ca015c30387da8c7f48ac42c87c3253e493c436930507d718342a882a51fee098e1a285430e6e485c13143d996ca2cb49158351109e21b43d685510aaa2d742a18e3b28ad0ef607e8c1b06a226cc4da8ccd10da493c23286111cca062c93990b3081d0e3e01280fd06ad08261ec83bd2d9608241f58609081e00245f890710776411c298838f17c10f6610483bd0c7e1b3c3838cdb0a720f62383c00907d51b3e31f83eb04120ef40048d188c7f3f5410483bd179641c41e392688413082431f81fd048607c231fc209126a0faa104c3eb0c7e41f43678e3d042624ac298820917491b3e83e863f0cfa182463f94f88c7f182483e84e7081d0fae01683d8877b5b2c0bd86090d4a213c42c88290f5a1f0c1ec802d0a720ef400483eb178e252c4cf84f5172203b434a889b2aa10fae07e86951f8a545c12d43bd82f614c401683bd048624ac63f83eb17490ff62a782b7089e02842b943d987fa1a921dec6a5109e406483d802c82f75b2c20741698cf21412037d4c5103e1daa036c06f00da0fb205cd2e1081d0226044854d068a05ec36c808d017201ac1b840b980d613341a2854d09ea040c27986d9011a19e419786bd065602e46018d4b25f6002460090c30b4e213c414941b2a323bb205cd16f1dce0fec31f91728113022432096ac811302e40b4834504ee046408980890df20ef205cc54d09461d3c1a286790d7a27841ec8021075218cc05c43d989461d3c36783d88e073f9c13746f9a64209da11ec0350b6a08f20e3c1f5038e08f611e86f88d9740ac0fa46c5813e09da2ddcb371d660fec77b441d868a1534a5443d1937a0bdc97f4219801217ca0bcc1f52a490236365821902f21c1c16982d5011a0ef638980368433128c38386cb05aa0ef416981791ca6023401b83af09ea13cc2a6841d0e061064278866707a219e438685ff04764d541198103058a0d1438c82770132034c24a930f0272596c94a8849000a063436282190e4616ec80a9047199242c48274719868a097c0be470d868a17e431d826e82f31b2c33385fd0a9a0d1433c81788d8b0634386891d0d8a181c5d7470da0d21f145dd8c47202a1c2630382b087a315cc301808b006e0f44b204573811a15ca383c119077b1b3c1de42fbacba0b0c17d46f98bfe3a0430143bd8d960b541698667068a128c37c9525006e0ef472983a70c0608ec2a696ad06c2236c0bd870385aa) (ReplayFast.packedGroup 6 0xac407640ad8a7229fc1a2853c815319cc9ef40839e360442040c417113a2074a2e407fabe2311a001c07f01521eb400180810106524c6e5833d12a6249c1a38ec281531eb4471408590a21a9203fc84f0151000e04280ad00fe000c0408083018e0094915830f0185031e0428081010639bc4a34085800602b4063807f015a000c91580f1019e02144a940f1800601fc91580ad13fe0216b538084819f07840f2800300fe48ac05688f5014e2322063c02500fe2594340869f0005030e7378952810b48dc443407f815a213c06387ad010a0a8c06787ad0f0e01fc04180c3114e18244678256810b1eb4067808511c624e2042c003004a1eb418786ef0fce4d8432d8659010a238c00189531d4a24ca042c08500fe181ca4b40c7909e257c06340cf91c6251a063c8070f5a238c04080851272512c49e40c391c623da056c0a9109e1eb41f740ab84aa105431c891281531a9400140a1a44e4c1203ec6711aa1000e001807d0f0a4ad4219407d800601f448f80c3130201fc4fd89e511dd01f600183450142030c4c0807d010a01fc21987b3101602ac4f18567140e0d3405489bf014a105412a8fb11b4a129a054c00308664ad404489d30ce614ec054885e8157000c0408085289602244e940a18006253c050891f13e20204041838f020627844df853928c202a630389fa8143000c0408083129e39bc0ee88ee8007030c27b80028017041c02b4003815202ac00180a10016020404180ad0646031ca49834d0f5a1ef41bf957f019e0aac48881ab1121033e4709221111902b6040808500fe3ea408090a08157028400180ab06e219dc040808500fe02b44b78349214a3ec40b78171294902b6050800301560dc4040808500fe0d3485281011f6102ae0408085130a25e44ac835925aa1ecc3da880b10ee27bc91195cb12ed000e00180a9801623f4040808301e1000e06780030aa2020404180ad2985000e0418003015602a403f81011f3503c64948e6f03ba2352055c0ab015203c4080c17102de52a2078c0a90006033c34185c7014201fc04180f11f2e0dc40cd85130a463e5422394a7291d03c600586c101e20d3447e40f181e20d3446a40f18102020c72295471251033e050800b018f248c040808312a6551c47a40038152031c06780f10bf60284789800b0bf219dc03f85f1110e190c18880030a460404929868d2d05040633b8e8729723942001c1f10e664544891816b000604042e58faf1f423dd42ca88851c8d04067bd8f851eda3e241be886a81e317ec054800b0bf21b9cae38647048200c40e7833524e246a48558618819f17ec00585f9019d031e2fd800b0bf2033c2fc807f0d563eb2054c0a90bf202a4005808100fe17ec0638f67019f03c406740c7818e03c4040807f0d563d6a078c4670872035c24a40c7815217ec005808100fe031c7b280cf8dce191cae39316818f02a42fd800b01421b9c067808100fe162432395c7262e3d52054c081010623ec84b80c701e24254050800b0152033a078c43908ce34ac2ff8543157d02a604080830151033e040807f010625e44fa891113d2524c3d8878b114e08b2063c0810106425c30680a10102020c84180c70b1218d484a40c78102020c4bc89f51c8a02b634180ab8be2221a054c58921050286050861d1f85028607f80a9001602ac36980ad11f6430436f867700fa15dc2ff8d2b0b6a153c35e80a104ce05cc26d8100815b43043458677010201fc39985fb0bf2239c0d1967d1b3e147404d8f571ed2138c76d89071ec102ae054868b001619dc05585f91f86239c28f967c815702a406786bf0cee02b4055807f0106031c290819d0a3e059c07d94b91e8e3d0c07885f500063e747b787411d19031e345867700fe020c78c8fc31c96066c1b785231f2a0bdc2fa866a81531b7c00586770152031c07f800b0102021404190930532187460940ff8d16165a067c6df0cee031e0b781710d7902a63458677010a01fc0418f99094e02a478c88e70a3e17dc83940a980fe02140418f99094e1d9401886c2801719dc042807f010608e47b8817d018e3e64253800b1e323f0cacf848701fe36a2005c0cf0472031c253807f010a020c7cc800b1f62540442e400b810a031c03f823902da3ef47b884a702ce3d340be8fbb001602b405480ab0d8226141a48741025105b617480cf1ee208e406384a702ce05f4042807f1f7636947d8868d09e605b427784af235245447bb8fb90b120d6c4fa416d810a01fc25381671e9a3eec1a281a1295205b41f980031eee00cc09f91a922a213ec7dc858911610686056808500fe171c2f582031f1d033e7b88239018e129c0be80cf23523a7c0d0964109e6498a0d0c07f010a020c7cc80d1094e033c8d480ff297219dc7878fb1034217dc72841a1810a01fc7dd8fbd28721b044ff888709f627d44c289c3134e01bc46240c782fa3dc40d080d1019e43042398375077a104406341a1834208e40be88fb1ee20d1489180c683431a340be8f710bf23f0c33b81a128e20ef4a5c85231ae10ef60be8fc31ee208e4040808500fe3d9c7b48f5d0d8213cc1de41a18bf20684174c345224506860be8f710cee564c8e79567083e031c0be8fc30472020403f8f5f010201fc279929528a23d7495c82e882fb3dc411c8345010201fc1ec80bb033a068425391df02fa))))) (q (q (q (ReplayFast.packedGroup 6 0xda44738637082502de0a58317016e240c0b340b78d5602fc05b8c0c82cf451c202860a829747ac0a5415b8d56459a0a5c76f0d56052a0acc49529c23a7a0a5c6bf02021a2c33b85f10296190c31a8fc309ae1664235849509f613cc1a284db09a2035c1ea804f04ee115c309871305f617f20a5c6bf0296216c27984fb09ee013a0a5d51703a6335a027c0e30d1600b436f804f179a015c5368c2318b2260c3cc810fa4ae2bba027c101005a038c027893f0ada182458f8345030a52a2027c101009e0f2401695b105ba200c0f087a11e062ae2027c0e3148617c4355804f14ee0734262410b98120b72080c02701c503e626587788047008c1c640f799fa05ec5b940f1908a0732071cca11606038c68786a5109e1e6468495d517c1038e2f880e281cb08141dc81e10bad038e6848b0317c207845f080e316f634245818d0d0ef21e744168fc10792107467340e39a122c0c68688c710621e84a968be081c306ac08380d90e8a052a06cc10721f9033e1d783b70bdd010e0a2855c80270514021818b0b3e3cbc3888715255e49843ad859b2d2e06bc29c8013019e1174475815b0496038a067c00301ee04040c58f2f0e2a1d6c0d785890e224abc2cd85392d2e49842cf8043236e0dec38782430e2e09e4153815901c203642f080e5019e190c8af40e582fe06647c890a902ce4522071cf2f0e224abcb4b818b0e2a1d6c0d7859b0a72010c009926108ba154c4758ffb28c2043a009c0030202062c79787150eb606bc38892af0b3614e4b4b876124c21c3c93c859f008646dc95e80f10216043c009801101be0394071867301523f6c803870b106607b40b68159054e2044230855701f20bc41768687042103e693c820f01f105b60c591b724f2017ca1691b126fe11842ab8349235a03e607c85d50c92174207cc5ab208e1a248dc40f183163cbc38a875b035e162407880f702021c44957859b0a725a5c93087c90e1e167c02191b706f6017c33a88250fd205f40ac80e101b203e40b6824b121105b633a825d236207640b840f98b1214e4121954301f209e4144817f02da06667c8903082ff426c82f8167225105c60b88013020a0f3a0b8c00302e204320bec0030cea20943f4835d23fe010c12782a702b60b6407c8105059610c40b8c3c30de503de0c58f2f0e2a1d6c0d78711255e166c29c969724c21c3c2cf8043236e017c07b824f054e03e40ad88eb07d9056e086810f01c619d40ad835c81ef062c79787150eb606bc2c480f70c6a033a07bc043031646dc797871124c24abc2cd96970e2a1d6c0d7853902b218dc07b40d981b23cba0b6c1510ab903de070818b1e5e1c3c9428043236e4af40b6817108c2117474680f702fa405a07bc17f01ee17d426f916a82ff416452b905682e3000c942805f0e2e17849bf834f22364244390816720990386001818b1e5e1c543ad81af0e1e4e3402191b701c20d2c2a9881082db000c2fb8f2f03161c3c02f816d0512178419b80f908c205c407b817d89be426207bc0f703320b8c26f8df082e317e482c416d83163cbc38792850b3e090c02191b702e21184746816d02fa0b843a584df208105c60c58f2f0e2a1d6c0d785890e1e4a1402191b702061c5c1a7872104da17dc0b881670c6a416a0bec17d09be405a0bec5f70e6605c64258dd1033203dc171416da24a415c84c81678606369a080c00303163cbc38a875b035e1c44957859b0a725a5c9308043236e4af402f8465064a1c5c146815881e3033c0c58f2f0e2a1d6c0d78711255e166c29c96970b3e010c8db837b048603c413c82a702020a347c885be82b30dfc3e181ef0152043a080cf2f0e224abcb4b859b0a720a9c02181011bd6457c8e3834f050a12fc8a590530bf2137c8ac86fd22ad040613c837b04863e42078c003019e062c021859f02062044232846101e2055400240f18486023c27084df09aa37fc8c4863d05363f3a067c18b1e5e1c543ad81af1c063cbc38892af2d2e167c0c58043236e090c2c3855101e20a9c75580cf238d03c60018f2f0e1e4a14021818b102211848c28e8d09be419a067c289050a00048a781c92b81024e38d87310126166cb4b86af0f42033c07280e30ef6429c08740cf821a08bc08540cb88d64cf2063cd1f0ace344a056ca810196031c53f80ad14d214e40768607121102b607681ad015a28a426c80ed0ef21e743d0882d019e1054b478111118e2a02067ca2914f2031c53f853101da19d43578609150102b60638a7f015a294437780ed11820d0415e8fdf125a3dfc53c929714e21de43cb880521c6055c84583df0a9e4b2c72440c7815a29440768a81018e123c06584d90ef21e74416878b019e10a451440cf8c12231c08896090c3608cc95285c881972a040bf80ec818f2a04534860701da13640f089ad000902b605680c7276a29a407680cb1501031e07680c7150e18740678993145255c450e40cf868e49ac52340c780060d3454080ed059202b453c88bd06c628a4904860925ea1de476b879b121214240ac8797046608d429891a72c1249cc364860f022102b654080ad150e159c53f80ed018e29a429c80cb8c0e05fc48440c7815a146c54340c38206032a056ca1d01da0d341648d89145202b41b18a68815b02b43038a80815b03b41a682c91b1228a4061853b015a19e453840c3869a) (q (ReplayFast.packedGroup 6 0x9c0e68b59034a2ef20f5c52f0f7201ea0e6c07b0dce07ac0e6852f0cee470c58c41eb831a0b241f686ad1ef20784ad641cd834a0fb40c681cd06f63d4403b41cd80f61b9c297867723f22e7a0d2c18d108e0fb20c4c53b04b101fe279807b865601fc0d2802700f607342a781eb005e07e4124834504360624130841504aa18e4a4e4189805a01fc352884f100e1fec092818920b9098601686a5109e1fec3cc8bb3191a326441d84c7096e0a0a0c4c02d084201fc3528857104221348d3884f100e1fec0928087131a15547888a0513a221b4146966b03120812124c07f0d4a215c410884f100e1fec0138b59169a2d4459c8249169e12642aa87e10e8d0926132807e8437153c1a280a52386005c1ef86f902d2060408a81f483f3153c03f86a50dde46fc8e0834303f2029415e887926b2585a0fccb59169a2d4475282a9169d07ae4af808d031a009c03f88ff16322d6459c867d023d073603f807b034a1a94427818d039a02345a587e516a1073603f807b0d4a21440c6866f005a1d7c3038c1d00fe2ebcb58824883870d34246407b831a01ec27c8004834b1a94427818d004e090c104860909da01ec5de80ed228a13fc5d886a30a762ebc24781cc834713c407b407f86562eec03f8c9f031a069465385310c5e068c5ab8027196a06941a28bbb0a9e0d5462386ef057a4d640cd41a5804e2eec0d18b57034a311c80a81c306c632220e1c027202a311c0c68bbb03462d5c03f8c9f0a6a1c220d2cbbb03462d5c03f8c9f06820af48e6821b192a404c6f241a3977601fc64f818d0c12079448485330a6232542788ca680ff2eec0d18b57031a07943048027196a1de43cc87bd1212069401687cf00fd06960d18b57031a079430489090ef21e643de8027196a069403fc07f049106963768543068648fca4491f683472eec0d28c89068a070c0c68607034624220e1cc8923ee14e40fc8ca6834b009c4d1809da91202720d1c1e1049103c607880f70d5633ca078c0f719e6068c2f88c2715e603dc67980f119e1068e07b8cf309f603dc67981a3062e0a8a0d1ca6f00ae06ac57980f719e6009c0bdc0731d6d03deb1a81a504c200b401086930dc218742cb86d50346154418292912976034414c8cd72c124fe423d8c3108061a7c4278857100e20843c8817b0b16015c24480f6834b069434986e10c3a1b542a8859706da3f1435288571042213c3cc9635005a070c23d846b0b1611540ea82f683871874a8b890305d90696b1a802d208e0084b1a86930dc2187436a95171f8a1a9442c87c310ae20844278807105200b40d282a304b632ea0d2c61d1826100c2a884890f2200842a886bf01ee04042c5847b19ae26c45638b3f2632319a0bcd647133e07ac90140bf8a92470a053c2a503aa1cda011c0df04390086372840700423fac2bd8021017e029c01140bf868647ec04d95de80430d0c2bd86e5017e0c6c1b381790cae197c73986d1238a17f4aa082c32002119c15a80210132070c4b9417986360d9c05f80a7068615ec0d2892d047a05e415a80d303fa0cdca21809908d10d2e8fa86a4817f02fc97f431b8af61b949898029125a0ad431885b30dae11b436d40bfa6260c6c05f8e551cb90cde45a81fc82f3006c0bc431b856a3b2c04c80da814f029c83d831b119a0d941a186e51fd6153c4b0842c864b40d417b43239ffe181217dc195041d0bde3bc840e85e310dc32342ed8dc25594206864685c73be44b4846506a20b1c3e187a10e160dfc1c08fb323e2062c11742d78a0200b425e42cba10e27dc98342a3958a317416582a318be2b1416b8b3d118e20c43d0952d17450b5e1518c5f0b4e2e8c16b8c4b0c0e266216bc2d705d2318216bc6a5109e1e643bc8ba2859707845d142ad98ba2cf430482a318be43b456242a3974631742f88c610d4a213c3cc877903c22b1214dc675224d0a262c090ef2d4902ce01680570426041c05942859f8a1a540698d7b133a56ba136cbd70a66038a001c0032795047e001811e807f000c01f42678006437212fc00324e5065e001819684bb000c431425780060ab2125c003275508e60019562846b000c40840b5800602d2118c00311a108be00183e4843b000c47642178006535a108c0031cad083e001926c840b000c39241ef80061bda0f6c0030e5d0766001937c83a7000c39341cf8006208a0e4c003254506be00192e6835b000c25041a18006127a0cec00310cd01ee03d869d07da0b5c0f081df03422ec44808429175d01ee0ce807b001206b20cec07b034200240ce407b804e06bc5de8bb112022ebc24781c925ca2ecc03d81cd882a475c2bf41c9804e2ef4915884f10522ec408189e1163218242e284b9208d06bea1f8027192e041c48e41ad804e51d47f141a1811a2c620ced6cb0c1242220cdc08d0a090326064821c8333097c9024185a7aa103a0bdcd9f0bfe34ac32c91c482db0f1c74b414ba0de2f7205bc14b03e230240b686bf016e052cae98ee1020205ec0bfc6ab04a505ee0b684d721f505c6118807304d505b605b814b02e22e9458f81f1181205b45544171829630240b8817b02fb18242f1417b829605ec27d8a2482f71aac35f814b016e2cfc60481f102020b745b384fd215e06ac5b941718be22f7405b814b18d22ddc0f281f115fe05b61558eba82cf085c47940b7816e) (ReplayFast.packedGroup 6 0x1432b86770cf219b432d811d005a120c28284df279204f40a98d9101ae35e46ae927b1d1a004c9428092823b161408e813108ca117470e969b1c2904c66d88585023a04c431a8e1c8263137c6c881430b0a062c00b8def00be19dc140812f839e1d540d8837b2c1d04766d8818b002e37bc02f8e130c6a118470e823905021cf40f68819023a36440e3814302a639846bc411d9b62062c35b86b902a2157c36083e91c1501d6002812703d6063432b86770cf2196c03a8d9909be120c1028e2280eb047400b8df70cee01d411485f31bba179444140759b6e050c0c380171bee18d47188281000a19dc0978e1b00820fdc11a80751c46117c1bd8e29294e048c2e38ddd27860852097c0171bee0a0433c83d5086a110c71481931ac9049e6d68e07024e07ac0c68679000a04bc24783d51bfa0fdc26f8dfe825f00140c5805f0d6e1ae435886770cf205a40a784df02625b0c3168dff07ee37f41ea8435084204bc6a78e010b3609e4a6c871a824f06340f58e07002e36346f681950c6a38241408465034a017c00b8ded039e1c3c0ec91e30d6e1ae435896791cc2085c6df862d024e0002102c3f7091e0f5470d41eb83d6351c0c6847b0cee19e444183e1000a081424783d51a7a1a8435285cd07fd081669486770cf2141469c813d032a018400b8d3702a6349c730873d0c6a3524101c465047107ae6a3818d0cee19e423e84df0a0a34fc2308065002e34dc33b8679091e0f546978d3d03160e7431a8d490472063e95082a0831b063469c818d03d634a40a8818e831b06340c7c6b70d6219dc33c85a30a09063600b86b10c8e07ac0c784df02a206320c7cd97110600140c783fb1b2107e67098e1907f234f20f5c11d002e1ac43238677110617742f941b1831606c20e0c1c103d634c41148dba83d708ac86f41c1802e34dc6de82271ba1068600b86b9038206820e6d6e91b9106360c68004838f19dc33c85050b32220a0dfc0171be238346d9925d1abd068613981f080b3016400b86b90cf207c438981f507ba110c37c412f9bfa110c6ad412780aa4e0200bc07f0cb2049c00b84df0c6e3b6a00bc127002e068403f86570cba0c641c496b4824f01fc2f28127025e04f444181a10d6e1ae433b867912c215ac28241a5837e3632097c01703420c0c09785d91b7d04be00b81a100fe177c46681d5057a04ba093c01703f606841528677024e04cc0d281c6824f068400b81fb054a19dc09381c7063e055497e8dbe838f02b42ae87750d49049e09380170342071c6d64127802e06840938d8d038f0c7c0d2c2bd0079049e03f85e51106154400b81a10bbe2334170837b0cba19dc33c8187024e1cf43ac81b10b0a0af428292d9059a3a3c87c4017834201fc2e382a50cb219dc00b82b9058207c4b70838d0c6e190c0e38389065a13e40e68edb07e2034c0d281f925b20094166867725b248ac4278c150f321fec40381ea83f35b6c6c28dc11b9a36ec22c820283d71adc35c867905be40d41da88d715fa2f6c8438b74839b06841c4800503e201fc33c87c70bca007c01a83db0b763bd416f83590599071e002864303420b04b70838d002e07c433b8dbf1c0a4b64166922b109e1e640e38dff07f234e20e3c1a1002e07c433b8dbf25b207f426b8e071b5a1cfc2c483248343068400b8b2b0cee0ca433c81f11b7e4b6443582df01ee4e2416683511bf5068659586570cba19dc0d0829305220c520d0c0171f2206840e395d32b5e054c78041c7800a1ae433c8e051a720fec1fc8dfd1bfe0f541d3878e834307c435b867706625c5c38e8dad10d6068401e41bf9c2234e20d2c6b90cee04c409c832d1e6506860a181ab1b1a40d426d8e748327117c38b418d9c0a0fe46ff412f86060c3426d8dbf1c1237ec70386c1059901fe33b85f280f70d34997400580f613dc03f8004810315540404027869a15548dd856f08061834a1c4005825e009c00284fb00f5009e013818d193a324c7648bb8831b0634016802700f6064c2f88bb8832701ec01386770dce17c4acc84bd068a2d520a3c6730aaa0732097c5f100f500e62a78354804f0fb401c8027177a0634097807b0cee3c9430386e7238a322a01cc1a5031a169c0a381d51ed601ec09781eb031a1b9c33b86070072064c8e28c828327210c03d40398a0e01ec0c68607025e1b9c33b8039238a2eba01cc18d0c0e051c0f58713025e0af41a083ed03aa169c33886830326261c11e81c705921de413980390f3a1e5c119882d0dfe3f040df81a083d706340a381eb03aa06940c98c3d0c0e24245cf419380f61b9c0fc812e828f0fb403d86e7025e19dc8e28147025e171c1028193173d08160c68147025e06942e381931c6630f20c9c07b057a2414a7a8564828f01ec373812f0cee0fb405f821b00f61b9c0978677238a01ec0c681a50ad2181c4c38c8509e613ec64080050356036408387450f7a20740a392212b86164c0c983530aae081210dc07b031a1b9c097821b175e5ab473d8bb084370ba403d41f98cee47120f5c1eb068a04ba0f5c07b03aa06342d390f70dce1a0c09781a50cee3dac30396ad238a4dd489c8c81175e321464184990aaa0d341649502839b1264a81412f87da06340978b19034a198a097c07b07da13cc03d81a5031a07c40f08295169a04bc3558fd9020e13ec00241a583d6))) (q (ReplayFast.packedGroup 6 0x2f3448091bd178104761a18feb01f7153ca3640d397b6005c011802101c60d0ca36854f00bb01740fe4041a456213c3d6837300825a4a011cbdf1a0e0acc011407d8c0e4be4260807c80472f7c0118cc71a0e181c069890881e70f1c00240d38046034c044935a81a700145ef8d0716f207940118cc70197181c4d64023802e153cae7802318d60d340658b7906c62f7a065cbdf004631ac1a695711601008e06980e317be1b640658d0716f241ec35681e518d61de43ce8799105a1ef44a580230221036e89e833e81a7005c0718bdf0202339406d80ad01a61b8c8e28b7922da341a06dc4f901a700b4065c0e317be264c5bc82c91a0e182411b4093a17a0012047c3c9000901fe42c87c3109e1eb498292b328ed01d603983d680b3154473c4053ad622a52022cb1f04122f6a020c60d1cc500fe0f082dc807748ac42c87c326124ddcade402fa58609d43048b5c80475abc34889c109a61ea200bc02f1a7200bc01f86790cee00ec69f8005008234f41fa8d450b32136c69486351a92118c00b8d370502141409e81531a5e008c6934041805e00fc02084db1a51010603f867907aa00bc01d8d3f00a601049e88d230842019400b8d37007e154435c86b10cee19e469882770382011496c871b01ee177c1668d4925b621b433e8463005a40d41258f4880a7171c33c83d5002e34dc358844300a61b343238d4507b635042ef84530e2634cc698822f030e34ba020c67907aa108401793d11a46005c69b8d310e0a0a0430d8d488077135c01f402f807e135c002803f0aa219dc33c802f00760fec1fb92a71c421664016834b231d00ee002867907aa00fc00b867703f237bc70985990c6a36c42828e1d09b604f414084631b2208746fe80df02a635e2017c005007e005c33b8679084200ec01783fb07ee38846f885990c6a141471284db0502364c0208dc504561c146af84391c3e117c0ce8db280830fdc0f883d31bfd00be00286790d6e00bc01f80170cee07e46f78e130b32124431a85051c3a136c09e828108c63644b1e8da10196010411582291b86375414b81a08083364400b8def0c6a387414080411b8606746d840418c6a04f401f80411aba02940f8404188421adc358808f267e113412184c90a4207cc980403b884200fc00b86770cf200ec6f880410b32110c2828d5f027a016499f8243049e07dc6e24059802e37c411580591b89010600b8df10cf21adc017803f0d6219dc3238e210082141426d813d1b2601d42258e1f00a6114c1ed8035270a375c10b81871b6501d633c80170d62191c6f8800500ea00fa020c0170d62191c6f886790d6e00bc002803f0082387c03ac3a90d9a3ffc06d81cd0ec608ac0df40418b0a388433c84210806114c8ea87350fde0e6c49d403b8cf21adc0178005007e005c35883f90076123c96d8db500821cd4713839b08b61c4c6e480750286136c6cb4075802e37d4210820b2cf101066da80171bea00fc33c83a90d9a4a0c7ff80db1afe37243b1814505ce383a01dc679000a0fe4210803f002e19dc28284db027a00ec6fa8d970082389c1d486cd1ffe358c0798dc8808300141fc80171bea1ac4323813d0cf21adc017840308b6112c03f85df0082376c0c18216808300fc23c86250136034a01dc491007e19dc33c86b7005e196432b863500760a3c8ce829d029900ee31a8443086a00fc23586770cf2141409e84db000a0fe493185510076160c73880fb019a060c02080750cf200b400b86b90cee016413b81d1025a4b6481a901b059901d61d0845b0cee063c5b54041802e37cc7158d951b460a04231963c8077110c21a86770cf2141409e8421002e141c0208df31ac200ec04a871f257a59e402c8dc6808319dc22d83a112d6063c3ef403f824e063435b86b90cee19e401f83d50886123c3808180807f0634093807503d6024c01f848f0082001400b8dab07ee36cc33b86790be60e142f2906a808300141fb86770cf2123c95381310c6a49f40c580050b0a0fdc02f80411c4a0a04232825e808319e4020811d08ca117471581231cfa377a08ec18b04ae04bc140827b1bbe04746f4412f8316161402f8677025d04c60c5858500be005c33b8df10c6a137c6fc8d8b08ca050c09881d90eb606c42f983010b8e065a098c0171bf25b241438dd11bc204762f294f4807f07ac0c6812700ea1adc32b86b90cee19e432d84830a0a137c09e8153023a00fc9b993c8823b017c00b8dab1b0635ac31a81951cc236e439e8202807f049c33b86790a0a054c09e865b0cae120c26f81eb031a01d400b818b023a35a46b986351b020a04232803f0422085c6b682e1088a35ba08ec075031619dc33c8505027a049c32d86570906137c0f5818d00be005c08e8f2f0e1e4af49428e611b1618d41018d9a823b049c32d86570cee19e424184df03d6005c08e8d8b045217cc2f28d86823b108433b86790a0a04f4093865b0cae120c0f580170d6e037c746873b0e7a4abc2cd811d1ab2113411481231aa9047603a818d002e19dc21c811d1be618d42f9845d0bca0becb648dd0823b01d40c581eb00be19dc114811d2dda070208ed31d0c42373c6ec845d1e55024e00b86570cee19e432d8def1b62024c210848f0906141426f813d02a636446bc8e8d0e76478c95787150b3659e49588d5d1b8618846ea40939b62) (q (ReplayFast.packedGroup 6 0x940108bed2456213c3fd802e8073005c1a186ef057a0bfcacc8010805f005c1a186ef28da2534acc854f17a200448748bc48047157456887228023004427d80390046319c0118039158e008c01c8a4b000a01cc0178bfb00222e9407285f118d100e601f800500760044279802d007200bc02e8ce1185a2f6c1e282c722b5017600884f3007e10841ea8005078e01740f88c090d56441a02ec76f002100e600884fb007200442798a6c807300fc29d806b00ba00e406a406b802200bc27d8a4280bb00e401f800501da0f3453a40459092001201fc05d007e1934008403f996e00446618bc1000a13ec532803f15c900be0358011008a0014326802f17b62f04554876b105e1f6402e8bcd09ee09ac17e8422805f0044022864d000a0b240178cc300ba338480783c522b613ec53a402f802201143268321000a00bc5728607078e0ecc0ea903d120a21e40cc8f40805f0044022806b0c9a1bac00281e10ef21e74416876b12963f0401783c92d5a32da035c011008a0d0c8918011000a17c46828bdd15fe33140f080ca808b008c5d28005158e00e4525805d054600fc6334023804601145ed4065805a12ea022c0170046004437385f117ba011458f91c3238a5ab42978bc108de2f32022c01100462aa405b80e3069a01da020c4f50059008e011803989f60042011c04100ca161401c802300ba0114616406580ca00e400884fd19f9019601d8039004601040228c2a807300442f8803900ca079402e958f00d60b74002406b99c6231c5774065808200e401d80650112011403e806b00ae001401f8afa80fb008c616406b80ca02240358039035601040f0961e80d700e40d5804108562bba032cb7500720044279800502162d9a020c0170022038c36f868b016e00e40208b75017e5ab407892c919f9010600880e3016e008c02e84f7008101762798010807300440328039144a0d34ab8855c8073090c1a2806b00ba00e4532405d944a0224210801126ea29cc85a806b14da0114521805d004501ae008806581c602dc53a404f868a013a02ec3cb00fa07842a5404f869a16ba022c02d058e0d44022804f14da01743d287bd10e2522c8f8837f070225a413e8557043a03ac06f8e6880bb0d4433a87990f5a20d47d9953b00ba0754082806506fe094491c8a2480cb06a416387bf0f761f043d391a71042522c8f88ef92cd60a2c107405daa7604147d9804911520d4434282c70cf6176c1c0855903761efc3d3948b0006126c45785b914e9013e1a891b52442041c3de8799021e3382022c35113b2015c5398f03020e1e5c3cc80dd234e1ef477c896907020a2c0c58465016901061bd8011009e33f4071804100220dec0278a750022038c36f868b259206ac1658aee8083004436f868b005a308c52192bf1855008e011803b89ee0042011c02319fa00140088afd16ea022427d802d19c2038453a402395fa077415580231072038a011c01115fa1a3c4cb4011804619bc00880e301ee1b6402086a510a200ec017875f09e240fa01dc023007600440718041185a1a9442c87c30d2a3f1402e8c6713be096a020c0110046038c07b86d900ba010459f96cb17490106008802301c603dc36c804109e20112020c04100220404011867f0d3e213c414876b10b21f0c01d80e301ee1b64b65890d16622d74029cfc50d2a096a020c01101c6008c07b86d9008200245bb96cb17b9010600880e3004603dc36c805d17b6319c5ba8d050d4a1ea44278859068e1e643d687c32c0a0dfa01dc03b00820044071802301ee1b64004814b1ea62f72020c0170022038c01180f700ba0b8430e86d90b8e4a7401d80fd012e4b7427f865f065e337c11985a903e200044db80410f5e468400880e3004603dc36c805d22c50106825802280770044071802301ee017434086d9096a2f6c6338b7505923d4c1a486f52a8a078c4379467027e037c07340118046004401d8041185a2bf47718c431a09010601d805d18cd00ee00b80230022025c1c3803b00a62c7a01dc02300ba00440328b95174a01ac15581df008200ea035caa900cb5b2c011401180461a9442c87c3109a469c42a8833109e1eb4170867d00ba01ac0698b3f12161da4982947928fe062c140846500ca074c30b874d002206f40ae95e081a7008c352806b01a603ec42691a7109e0174104907d174a4064a3f91e1201903ee07d806b00ba008c08f8b3f20fa2e9208fc02301f601ac33e81231216047c58f4123804603ec00486a510b21f0c42691a710aa20cc42787ad05c219f4304907d17ba57c43b4930528f251fc3078fd32566062c153806481f701ac01186a501a7213c3cc805d16ea319c5ed952d0ef20b2403f406b8112008c35288590f8621348d388551066213c3d6879905c219f40698769260a51e4a3f818b054a0a042328065046641140ea877900d5034e00b834500461a94427882900ba319c151838718ca081c626854f014a04ac26393b3089e385c1ef4065869a51dc19e865105a20b3c0ae875324fe205c0d681d90c2a01942e9406b80461a9442691a7109e1eb4414805d17b62e945e6834d13da2d840e58bc080bb005c377802301a603ec08e86a5109e20a48e2806b00ba2f342f38bc0823b005c08e40fb802e0d0c09180fb00bb008c010805d01c5048e00b802301a60d0c5ee80090dde) (ReplayFast.packedGroup 6 0x542020cc330d0a0d346898f3f17d601042aa91dd2c5a569c90a887110ee075412887ad170a0d146ab404197d60d341bd801109ca150c25585510a4e055c0c6804101424adc0538f26831b2fac0ab8041030731dc0508363256e09445c240419a2631dc5f58f3f02ae584474c87b503561abc0208a8082d319d442f40d999e605a463b81831a3e31dc0d585372afe1ef406c8bea830733cc34986e125922faa0b4c34300ba33cc29b8f27087e2faa0afc5850a9a128c0448f2702be05a40d58c7702f30d0c01f41698b1a20743cc92d90ef1057e2a8947d2076347c34980b082bb2a04164913b19e61a4c0ae85510161057633a8a8111f241ec63b415186c62faa092c34502150286050961081b7036c0ea87790f2e1e7c40288010249053e27896cc81871de497081d50185005e00b82f0829b005c381414b802e0bca09fc017238504c600b85a0825f005c44a40c5802e0312096c017182104ae00b853c824f005c28b4123802e2362090c01706bd047e00b92dc821f005c3c9410b802e5662084c0171f19041600b83868203005c83940fd802e3a8207dc017041903ae00b8ea281d3005ca4240e7802e18ea072c0172cf9038e00b968281c3005cb2940dd802e471206ac0172955034e00b91428197005ca9940bf802e491205bc01729d502d600b8644812f005c9d9406b802e0712034c0170d79012600b866a805f15040084025805e025c00280250d3a012403580fd07aa02fc915884f0ff601a41e489bb23e602d40084069802e00bc024809700d20e1c05b40698d3a0014017806b017e48ac42687a3109e1e6402480fd07aa009419780f700d2025c2c28351019605b41b8916e81970d4433e8fb32a7607a4a4585b728cd02fe024802f00d603f407b80690d4a213c42c87ad0f8602fc6148bd7197e5b2cb6f923b16e102fe3cc8783184229ac7818bca80d701240348005005e0094035807d802e0e1c04b406b80fa02dc07e919f246601ac76040b781ee2e4c614907d165d01f609e80f70d021a7c07e884f109a216441487ad0f461f0c03e80b7078e38fca0d85c50ca203a4955837f05de20f48d040b78d021a7c42c87c3109a469c42787ad105203dc05b83c90242171405f899f163502fe27682e316c902de5df84ed16b501f6340869f109a1e8c42c80f71aee01f448c406b972213b45964069805e025c2788005005e009415183c9012e01a42b3806b0d3a03f41ea80e918ae13e405ac567065e0dc494f916e80d719f43408c0480d3001401780250022012407b82a323e6200442b922b234a3012024c02f09e2025a017c02500d200bc5ff8ba9011221ac7a9402f80d200bc0248b990db20b2416f8ec48093009403480b500920d2404484f522ca399a024c06909ea1a0434f884f10b21eb43e1804901da267c7a940498d02009434e80b50d3e215c410884f0f5a1e641218069005e01ac024869309b602c630e88de80930cbc024406b802e090c3c94049aa2e005c2518f450d26012423f849d0b6a044c86281b28093005c25180490d26199c0358c49294e41ca035c4a30a361a4c2a8858109ae005c333854d20e652e403587e310c205da035c0050206133405c85911091012600b8693094612c2017c06b016202dc5f68b870d0200bc7a98d25109e213442c804903ba1eb43d187c302f102de058802500d20d4405a80b7058e00bc78a8d252402213442c813f0f4601f205bc2131e2a13d48e940b589e201a2058c06b186a2ccca978b9880d70224034c025000a01a409e80f700d60a8c4bd8bff175231e4163802f1a4a213c426810502121e643d687fb0f46352c86c886d249e545414581bb0aa2065430680b10e8e0efc00140b1802202c4855923518a101ae09e80f700d6250c5cc8bed06a24694733886d249e213c42c8551031611943d687c326ee0a0412f85550ac2004203ecd25058e1a04b3487c31e2a4f5c1a8886d2a2a4ddc232828103163a2c0e4406b80d603dc6a5802f109e213442c87990f5a1e8c3e1877925c2012403e901f186901f61bf868121b208940bc406b81ee0d146a5802f109e21643cc87ad0f861de41bf81d5054a1672034c0f7004a01a45f6802500d203b4012806917320094002806901ee00bc42691a700d601f478a8969035615441098bd1164648d439f8bc480fb00940348ba880d700940348ba9002e0094002806901ee00bc42c87c3109a469c42787fb26ee3be478a8969054a18340d585511fee098c0088bd10a661d1c20b8387231d01a607b802f109a1e8c427879900d619f403e8243016a01a4613907f054502d601788590f8621343d191a7109e1e6452288b302be293c4b48fb321b24ddc13e822504cd01f607b806b0cfa00bc427879910b21f0c42691a700fa2914459815f14de289c52789691f660dfc9278e67031609441538465090a097a03ec67d01ee00bc42c87c3109a1e8c427879900d20a8c613948b13aa04fca9d406b81ee30d454190b319e901762a7803f802e51b201cc0171c6900be9158d52804b005c012854f2b9d00967f5802f004a008401c8c350d4a213c3cc803f13c2040c970403f8d02109c0fe4039807600e4044898e807313d400b8005007648ac42691a7109e1fec01f80250dde00e49b08ccb00ae43a4008403f814a00fc60587d0807f1a7419689bc8077005c9e7402f800a)))) (q (q (ReplayFast.packedGroup 6 0x19c0ea86a5109e20a404380c701ee1e6405387791795029e03386a5109e07543cc800905ee1a9442c87c31d365774982947907d60042043c69d0d4a213c03381d500ba021c3f286a5109e1e6408f4067823a1a9442787fb01ee017434e8005014e00448f982a300ce021c0878e9b197d043e35287f5109d019e08e86a5109e1fec00280a7002247cc15180f7001201741a287ad0f322144337854900ce2efc0e18cbe814f00241a2869d0256066c002805d0d4a213c3cc80a702da57541c240a7801201741a281270216150c1ea811d0d4a213c121810f014e04cc83190cd0c8218cc04b8061030e45548c0917d046208ac77440a780120d1407b854307aa4e449678153182a12ac053816326be363c09192ee824f00241a2812b005a001408586a5109e1fec1e484c302060d84004834502164e44320826f0247002411d86fa823f1de45df411d800a00241a086a5109e1fec3cc882900ba07f40ea803f0a5e04742e09499021d04763bc816c821f20a4aec85c50c0e2efa02ec00914060172074c7ad0f32030a02ec009020a00241a2805d0d4a213c109810f0d7e550408b811d01d20274008411d93da0a8a08bc69d0431043e02e821300121a94427869d021e0044074811704322f5a08bc9930011043e4c98415014a251406e834512aa18e412a405d80120d0402e40e98a62105a004c11d0011036e1a1854f00d102de20180858a4a004203bc54d0246129429f857d02e64462004c0db00ee082405b80850d4a3b040048209164e2464273822c81b7043c05bc077041202dc06d95171249036e05b807704121a7406d8b49043203da06dc02500ee02dc35288590f863b04029820901d102de03b8209016e084c58b8e9b04ca004205bc6a51d821e6408b4077804a1a94760879900ee258c2478493016e047c06d811785921de4b58807f10d5036e08b80db162d047e03b802512c6124c05b8ec101d31e6459395d5153902de2788ec100ee00944b1849309da4064304848f232600143fd857f002209b48f980db055901de01286a51d82047c03b84ed01d200263cc866f05921de4aea807f258a02dc39480091715047e2b38695023d02de96280b7106903a67608b3b034601dc96096cb08020ab40048729168902161048b410d4a04d459d4077822e021427a800901da049c03b8b17174203a45d5412797962c9c5f880e981e641c203bc077000a0f1c3528f81109e21343d691a7087901de58d8931178e0d3491b8fd320e201dc3b4886d249e079c0ed81a708ca1844002807f03a60f0416881ee810b045c0428ba117960d340748aa4810b0e8c042839f0545021609380850f7d049e09391450a762c7206dc34d01b5049e3529145109e213429d8829234e24dca3f930528f21da423282a7031606bc00288170ed6185208bc6070c122c6c30486a5109a469c2a486ed091e2c5c59388a128fd03a691588590f86432458d40dba28a21b4297934a81b30b8494f91ec818f181c9bc40b796ca14ec5b840a7868a1a6c16980bf016e4384985814c8143004435288510cde58dc823900f201a14ccb788ae281070f140024041830a1fcc2074039807201040c6403981062fac1648039014e02b2041c039015a344c0208c7712be036203dd303067500e601c807b0022010463b831f02662fac27a8cf31bca040c0aa40398106347c61983590d0a344c5f582c9008231dc01c84f5002233cc0a3962d0932169443887ad100e4f6488582330806180a020cbeb0106031c1bd85ed1a3e010405040c78a92031c1a280e8818f020c1bd85ed0143064c5c2408381061afc050408397d60b2403d8011010602b46899055227633cc0af80831a262fac03d801120aa0572053c07b002244ec053408389ea01ec008869319e613e4689808319aa02c42a888810009020e27c807b20aa00445f58083018e036c67940c7814a0d1408b919681072e145f582c9010631dc3498597068e063a041c0830d261e44259811e810724b42f98127060d01ee2a1803918ee3cfc5f58183032e335403d8d1f0bda020c0b480890a7633ca03dc19719aa060c60a803918ee2fac79f854313fa1afc2b385771036031c0ab8539059201ec0cc90bb068e040c330875106c239520cbc183007231dc5f58f3f0a86065c35f85670aee206c06381570efe06660b48e99005a06ac819419797d600e463b8d1f0bda0d8c5c2803918ee2fac1a681938592063e6c48b0c830712ac5f5803903263c9c28d818f2cce17b40ab8182832700e463b834502161b8468f81050081063e063807b048e347a0b4c2c9238e24240b486af256a1e8419c848d048a0d145c241258dde04920c6c10918ed029e0448cf2814358d468f408398ee01ec6898b8519aa3c9c61c808309e233cc72f80a9238e1ed45f596031211020e6898cd50a7613c4679407b9e4e335429c8beb25ae2422020c041069a344c4fe808919e6028466a807b03562a045f583450d36020c1bf82a5014e150c2558c15021641840a881d500d6485c97a8ed702ae08cc25492ee82a3280411d8454814f004478e800481071ef43dd87ad0dba469c9ec854304660044b04808280f7028466a8089005a397c679834d1a2655fc03d87bd0f82201c41080a7002240ec24c850f084a163a053c7ad068a27f42a18c1520c234ec5f582c90f3659149ec40a1869a) (q (ReplayFast.packedGroup 6 0x1aac85b409b80320c5c0b2886b02ce026c0be8a8c8137006418b81652c6a026c19284cb1681026e0b3963502ba00647e2831702ca03fc30e8c1308060db4a8b8285253a0d1c43581f1000a1fac07c8b3b256e153c04d827102ae113c0bb969d04a5059eb1a80191f8a0c5c0b2861d1826100ca8b886b000a103c5508b170fd6231c5d0883104fe1ddc152817082cb0064345815d10d62eac4bf8c75168a18241d98597077603cc1b68c53050a09c480841638cca491a048c6ab219d00ee20790351211006600c815f0d160574370890302d20a7c0a5803b09a21b5404880050d5618d40b288488123057c34580190dc205a40ae8903029600ec26886d5095a00140b38345064e024431a83231091052e0a583f28077057c00c803b23d60d5a01dc15f0d1600640b4803b0dc205740b180052c6a1aac04881f11f8e51948c8895b0ab900ee0af816700321a2c0ae86e107aa3b1c1448597262a024421a803a82d313ec0af416789e6057a048c0190122057a0b2c1f1000a0eb477e803d04a500660b2815f0dc21aac00c4165880a42020b1c0bf0445057e2f9815d88ee1b8406e87a902ba0a4c34888f32c12038c27190f282bb1ea40b386230dc2191c24584911b3e58220a9c481000904967f2809e80cf078403340418c0e00e201dc37106de1b843148646805300ec37780dd02a6494c8a882bd00824d6401481250be60c1c1bc4153857a1bbc1008646808302242824007800e010201cc007007102b600380ac829f001c1844135800e3102088c007022104ce00392d8825b001c5894127800e4142091c0072dc9047e0038f26823b001c601411b800e490a07ac00701e9045e0038950822b001c638410f800e32f207ec007183d03ee0038b6281ef001c5e440e5800e315206dc007199d03560038bac81a7001c5cd40cf800e2f52065c0071611031e0038b6e818b001c5c040c3800e2d1a05cc007171902ae0038920814f001c66e40a3800e33ea04fc00717e502660038b34812f001c575407f800e2c9203ec007153501a60038aae80cf001c567405d800e2bda02dc1ab1e3d01569ee801080a7029406e8345015500ce0ea83450216150c8308c15004b34ec0a84007800e4cc2010c34501f5005e2aa8086800f0094003803305aa0b4c34c8017004207c477d96090c361bb499483952b8225b432395a9029e05ac0b7805a804304140034017800e00cc169800982ca582430d86ed2b824b6a003c053000e16b4b60861b0042002413882ec80131a9442787990f5a00cc029861b1e4200440108055058a21348d38009002e0af489e82db17da2ea42aa947e80ab030c207401780a600cc16a82d32d1e15cc01080a30c3619a434c8055068a005a02ac6b30d6a09dc06281808043014c30d8f21002200cc16a82d32d1e15ccb0482c50cd21a9442691a7109e1e6434c8021064a039439995c1048249ac066831d00ba0bfc35986b500a901760048b87214e2fb202ac2d505a6025c84683fc80a700cc16986690d4a21643e1884f0f5a1e6434c85ad004219bc02980551fd6582430d8efb01ca0904994926b24a6150cae388350d6a019c962405580660d14b47861b13820b4c334869900aa1acc034805d05f2033c32086c50259017602a864100b901a690b81f480bb0d14b4789c100660b5416982770132027c0068e4d075e106424a804480ab00cc1a2968f0d3201a402a82f900ba0afc2a191cf000a4a04945884880bb00cc34c86a5109e1e6416283d10012015418582f9068a5a3c30d82d505a619a43238f7d0bca125406b800504ee07540628f8300fa0b640aa91d31f8d01561a280690c3616b42f785432651014e01982d3058a19a4352884f0f5a14bc016805d00aa002401696090db208cc817805328ee31b202ac03305a614bc334802d00ba1a944278799064a11dc0294033806601541a285ad019600444dc80f70d32012424b86a5109e1fec3cc800900fe153c0528181020602e49a78f3519e901fe019816500ab00cc2d689b901961a64024849700aa01fc050c5470dda123c9a4407f8d4a213c3cc832480ab16b400880f70d4a213c3cc80091e6a0b343bc8bec806716b406589b90d32012424b803300aa03dc00886a50b5a02845208f35258901562d680cb1372034c34c8049138208f407e85ad0ae2035404f807f03fa534c02a846880ff027c004900f0022125c352884f100e5a3c201903905860f5428a815700fe04540bb407f800a1a741988848806704142d680cb0d3201242d68feb2d1e1bb419a9592803b00c400e80331a69019e0048067038657c4591406780122d0ca968ba880a700243568539205e139c628402180ce161400480a7004203dc0168af3161e390408180530a9e046c54c952f018d014e004802101ee2c3c053943f03aa48ac16481fd00fe2b2a010c0a70012019c06d8b0f00422ba429c8053203a3b02029c6d919a5008600480db161e008456588e5004a1a9442c87c300a5036e2a6800900ce1a7427a84d9295e031e0bc8aca814f002455640878a32004203ec7790499019e012800900ce2ab403e8acb00122394352884f0f321de4164807f09262c3a03ec0670de200ec06d8fea80cf0024582405d8d9607f2004c117001201f402e810500110176352884f1052019c0ea811d0f32017404380c7014e1de45d040a780ba) (ReplayFast.packedGroup 6 0x100c0478808800f008400c80390d5a015c16480070146023c89e8fe0800f015c164800900721ab403d803b02225824b4782330806027400383390aaa1ecc3da880b10ee3d2c287407b804200a4004811b069a01f408a403b8d06015c0108029001200ec36380e910e100ee0a4803a8043002400c80390c121ab406380b9018a023c010968f0222169c3418081005e02ac32a8497010e034c2a8815700f61a6c080866702f204840a787b680f704d404c807b11a5020634186ad093215543a3865523321fe419992988043100c404809c801300842f986972c12002411f80a101c501f62a7808101ba02941a2809d00fa04bc226863908120c8a055c2c900ad025e07c91e91fe902360ae8e8901f2461c84f850d230500160028ee901f245e2002c00501ea3baa044c1611fe501f6017844a809302240f8804880f345bc07f9170809313cc024808909ea00644af832f023a0dc4099910480b745f477780ff230901262a684f30072012408181130232016c046919313f258a4055910f022d016e0bc84f5011a128c19884f1015a00e409981f102be01a403e80970762032a024c05b09e6128c26783bb09e2012401c8609024e103a024c4f3003200e402d86090946133c1dd84f5015a1a6c05b8f4500f2257c0ad950503ca393402485a52b1e170a0adc3bb00721a6c08b809f1c9a03540d5957f0f7a012441485a50b7902de00c80390c123cfc0ad809f01ee14e40a9882525e61fa42a88555016e10c20adc0390c12049e0f283b280b713cc25184cf077613c401c808d018a01fc02d811f01f614e4093405b89e6023403f807909463d14279808d003213c406280ab09ea02b44fc81791cfe030c0a7805a824f049c0ad4123813e14ec21081230a9200e402b8825105a217c95a91a702f2035421e85bc82d300e402b8825105a492432485bc828f1a0c2d38146810314c4040416780a6004403780751e2d05760ae918a82cb023c01c4163929226220b0ce5b01fe3fd20afc0731d6105768c6850d2145056e33884ea82b300e40f08017026504ae2338e92824703dc07980388217014c042400587ea001207fc3f7000903e61fc800481eb0fec002407180e20012039c073000903c61df800481af141c8d440118a4e0042069c52b002102c62968010813b1054008409b8836004203bc161002101d62ba801080df15e400840658ac6004202cc5430021014e2558010804f051401340338dda4b6a001c0610005009e02f82ba802f014c306802901aa3cfc04f8117020a103c0138011002e14e41a2825501ed005e04f8f3f00520354082840f004e0044032834d0072015c08b883510be492443892b5002e10f4044812300664be2013c34d00ae14c48ee864b004d014e0298105081d014e02980110052035479f809f00ae0d342b74053822e0414207805900a603da02cc53900ca00a406a8f3f013e015c02c4065813e015c08b864b0d0a1a0c06981112d1e0d1404e808d000a100c09580f7019e21ec2074059869a492a013c0270d06044202bc06501aa045c00c809f00721824303807f01ee04141a28053081e004400b80570a9e029435684991e0e0162032c02900fe182401c40598a22203440587b510ea378a00bc551002d015e04480ce8077154428c80f48033015c0af81f1000a01940ae9635253a00640bf903502b606ac07f401980ae00ec30e80191f8a057c0ae868b0162545c0f8864304e2334c0b181310ac9015e0af84fb068a015c48195410d4e006202bc6d902be1ee437080dd068a58d431a864302b2035c47386bb106e22d4a648528807700640af800500ca0574b1a86e10076016420780572d5a140481a832505921e74416806f16fa29ec58282ab00e60f8a037c94b16fe2c1c03a8a7c80b300ec0af806502ba58d4370805901ba1ee436c852f01e213ec002868b00ee15a40768bbf00de2f4a03bc55d05362a9a02cc15f007658d402c84f301e101660af963500b201dc1c5856880ef0164032803b02be001403b8b1d0a0203b40d5817a80ef19c4032815f000a1a2cb1a82ab03be10bc07685970a020d1c01691c680b319c4032803b02be001403b8aa70a0203b40d582e5154a091c008853111f2016499740778ce2057c032803b1f8a0014345815d0dc2026c54988cb0a0215740d582e505362a442988271002201dc763815a813701940af868b2c6a0b5c276855d0f7a226c910403b82be00143709635007603741a291390022126425a802d0ce61d7c2b68ffd0ef647fc3fe8385178a1de487f84fb0bd100ee0329635096a00b40af868b0dc200ec04d80f9259203fe27d803c81f3057c002963500ca12d4016803b0ada19cc5568b231f9609aa04dc15f000a58d403284b5005a15b40f8867312122ab459182ab204e3aec1a3863711cd0196032809b02ba044437080f901ba1b6401c80e51cf60a8a07cc065013603540ae8111018600e42d3860909d1026e187801880cb026c03282eb0031019604d86d90dc2037400280f9072e0d140858011054612643dc852f02ba58d407f8bab17420e9403240ff81fe2734ad884fb149903fe3ff8803105a1e843bc81e1159a179c56140f981361b6415186e1068a042c0088ba909f63b24527409b8d1605740f880191f8a0c5c435816501fe0d1c30e929d01362ea43bc8797256a4f6411986270262))) (q (ReplayFast.packedGroup 6 0x64012400b800a01a432180090082038401f804909b6137c00c80ef116a498ca328089009e1574023814500165bd402a40058012137c00480152b56136c26a800501820054002928b02ee0044430808c804f023c03c4025811e011c8bb91751dce42747f890cb0aaa156c14580268047023405840098082002200fc0290ab9002601f801f003200242e78047004600bc6698031009200b41c28835220e21c481a82df00ee25a4010c025004100c600c83d500a613342ae8067011e3f5a017c05b04865ab404083d5070a3ba401781752482167c7d2402fa0c63ba47f9814102aa1572011c009007e007c011800100b607c438988b504865ab40408d7d070a01647749063005e09a47d2859f027a0504a648ff2805f00648aa827d055e1e54017925322a2507c095806500f245e48bd845b04b900be02d8032801300fc00f80230002016c00481f10e2622d4b568d7d005e00c4019c0452ade191a018c019007e494c8a8941f0c6a019404e402f9afa09a43218015008a529c26b956f0052532477e80328013007c004804907a9002601f801f00465194321801500d20064022814b24ee002499640238442087c0689253006a4f0401740098012022a00fc54f0842006402d805d010207c4033801f002a230c0118075010e00c404780a08063006431b809e803f006403381f1014607ec10f801f006200d4034804b283e0eac03c803b011e01f403d807f037201da051c01903e2190c011c00100ce51940479153220a09f43828fa302e60554011409f80ce027a050d17101f23b9a03cc0791dcd027e000932d05ea01f204ec001032201f400080bd015e172cac2409b8b62455a043d4a723961122004c1530012021c610400980120362011c00900450266004895a81270024059409180123ad2047c00915a1001e651800681170024639408780124a7a041c0092c3502063dc800680ff00246a5407d8012300203dc009165101de004886a80eb0024ad7406f8d1e001a034c68d000d019e004837080cb00241bb40638d56001a02dc6a9000d014e2808006809702fc064402b868a3cf200ac00709f6012c024805300b60054032802b03ee00f4886405b8096001c02480530d52016c886806300cb03741ea4063805600f202dc3d513c254ac912404ba1a6014c7fc802b22fa012c02d84df09ae419c8c680df1d1a1cec3ee9261021a020c0788041294e462c22e840a80a7014c01583ad22fa012402094a7056e058a02bc3f300923c2a029c3ad008900ae8698eef028a2e3c7fc80c10055013e00386ab01223adc07f90cc808f013c0038053008e2c2c29b8b0f011e015c0ff87b905990176a54800680a7153c02c8aed0932401c5874047961e0174558804715f213d4029855c808f001c02385030ab9011e587805d15da011c558405d95622c3c02e84f90ab901762a7805700ba2c2c024845115f1017600386e901ba3ce40248af9011e0eca02bc0070c121ee454e405395da011c027c04915f1011e07986070311002600386ab001101062f88006807f13dc003403ba212441c07f8eb08073035c2578e848067018c7d5803301ea43348bd9063230245fc22f81870516162412f40339d3a3ba47218e7721b6011c0c393e4805f0fcc022402b89be0112004c0070c9a00ac004804907aa26f40f89107005e3ac2004c007005604f402483d500320d0c37589bd059a0e4c1cc941d05260b0400480390066155481a8549016a3afa01cc4d713420112019c3d522fe3bc4017c073070900ae02483d5068600a40b1855d0056441c4de803c8057001c2f886eb03e20e4477482bd26c500a627d8006804b15540294021800e1a342a8855509de0164a5380848017002c207401b9dce44141159152800f01240034017805e059a004c34300b200fa003c01b005a001c00480170071001e0038009801200a40994007803600b40038908803704240044017819e001c04940098056006c0048019002e01fc04f8e5f000e00b441a87bd00ad002600d8021005a001c0044021800e00ac00d802d00320b241a2804f024a16bc0ac812c803700ac00d80cf0042009406340218032006c05180cf0056046c010401b8056006c72f8033007603dc24780410a66019439f4057abe201a2020c019013e0d34376898b02d100ee00c8122806700ac00d800700761e743cb87a10f3220b48d392b50f7a00e4054810500820d3498282a500ae03ec39f96010065015e0f284dc808300e400c95d1017100ee970810709f202b2015c0d50036001c0158039020a049c061402b81aa397c003802d0d5e1e8401c80670ef1006e00d81650545006e00c81650146033c164834d004a006c06340258032028c1a680070562041401640218592006e6c4805c801304cc4844007800e047c0148009000e006c010804101c9006e1a2808b003600aca9f928900b2039a010c00900420164012813e804300841a28009000e010402981d50032029c07e869b00d6015c76b883904660a94139402580a600ec03a806f004900ee02c80850022026c03b802480430d241a280070032002402b80392a82181c0538059027e014c2728551010a004404d815700ee4adc69d81d502a1002601480070032002402080a6801300240038041021d002600380090082041406d400980ae0b2401c860701ca0d340a381112d1e) (q (ReplayFast.packedGroup 5 0x6401f8041000600a4005800909be135c0068eb1000e0014170805707e60e6c7748e771de2396c0268061032a037c094873b03de06d40db800129ea3b3a006c713000e0fca004c00b000a000c037800d03e248a47758ee9008a0d1431a86431de63b640048e9d08c60a0426d84d51de205340c594f503da222c000400d8016000c014800d001e00f4758400f805201241a28ee9008a01740b1864301d61aea006c00b000601240068ee9008a3ac41c2864328ca3a74a7a9045013100360058003008a3ac43218e9d01320d14075902c8017001400e80030052012485683d527a23ac4005800d01323a72006c04913c20f52005c9e10079000e0148049001a01cc038800b002a03e407a8003008a4f44a959109044e00f40158000800700a407684df09ae001c8e5805707e6418c8bf8ff307361c4c0ca80df220e075c001400b800a003400e8029009201bc31a8643001e135400894c90e26546c035800b006d004626a84df000a01bca32809b29ea04c407f9253002610d4300400f8c8618d401480490022002404d800f01fe0eb4009c01700750026002806f001207c4277806b068a09cca7a823b01060c4a007c073000a0b841b59465206e003ca7a80df07060a1c04d8463107e084400d804f2a565622008c635062100360148049001a137c008941f1e163bf42ae4011801a005407a801109ae45fc26f80290092157402380210125004600684df0052008c2ae400d80520034036855c801b00a40248005001a03fc07c8015003e00440a181450026418c0448137299245848838643205a0262009c04907aa110c21a84410026008e01483ad1df9004e002806f09b604e4060810b007205da008c02900920014037804f07aa10d422083ad21a23bf426d813921aa042c28680392109003600282e1001a136c83290cf13e6050c99a400d800a3a0c8c38029009200448c49219001a433c0129179070a004c011916100860222009c05b031600a4024801302c2466c02f842101ba025438d81cf04f20a1c120914c804b433c0148049075a0f542218ff500263e9a006c0051d06461c0148049001900460028e83230e00a40248635001b011400883ad2a5600347fa8fa70026433a008c0051d06461c0148049002a01141d683d5004a135409c8010804b00147fa82e120ca025c99a872080473e9407f8fa6802f3ba411591548023008c06b854f0109001e00280d10122001a005c05103e20d147964009800a379ca73872c800b00a4004804109be0064ad5800500d200fc07086350c860004005813b019a02ec0cf9151002e009400883ad004d009602080190139004600495ab09b6) (ReplayFast.packedGroup 0 0xc6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40665 : (runProg 6 (evenMask 217) (s40665,get4 s40665 0) p40665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h8 h28 h29 h30 h64 h68 h78 h80 h84 h90 h93 h100 h107 h108 h114 h116 h117 h118 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s40665 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3713,Z7146,(R u1 Z4 1)⟩,⟨Z922,Z4703,Z922,Z922⟩,⟨(R (R Z1844 u44 44) u52 52),Z5438,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6546 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3931,Z7286,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R Z4892 u114 114),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,(R Z5653 u100 100),Z2041,Z2041⟩,⟨(R u57 Z3022 57),(R Z6761 u68 68),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z436,(R Z4206 u100 100),Z7515,Z436⟩,⟨Z1374,(R Z5170 u84 84),Z1374,Z1374⟩,⟨(R u108 Z2284 108),Z5821,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3324,(R Z6856 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4463,(R Z7747 u28 28),(R (R u78 Z704 78) u80 80)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5296,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2446 107),Z6166,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3524,Z6952,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3762,(R Z7189 u80 80),(R u65 Z23 65)⟩,⟨(R Z968 u84 84),(R Z4768 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1924,Z5463,Z1924,Z1924⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6634,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4002 u100 100),(R Z7356 u28 28),(R u78 Z291 78)⟩,⟨(R u71 Z1175 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2102 57),(R Z5686 u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z6785 u68 68) u80 80),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z499,Z4248,(R Z7578 u28 28),Z499⟩,⟨Z1427,(R Z5201 u90 90),Z1427,Z1427⟩,⟨Z2336,Z5868,Z2336,Z2336⟩,⟨Z3376,(R Z6886 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z749 71),(R Z4507 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),(R Z5341 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u108 Z2497 108),Z6262,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3570,Z6985,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,Z7216,(R u1 Z39 1)⟩,⟨(R Z1070 u93 93),(R Z4801 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1961,(R Z5590 u100 100),Z1961,Z1961⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6720 u68 68),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 Z324 71),Z4044,(R Z7427 u80 80),(R u71 Z324 71)⟩,⟨(R u120 Z1228 120),(R (R Z5115 u84 84) u100 100),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2161,Z5725,Z2161,Z2161⟩,⟨Z3231,(R Z6810 u68 68),Z3231,Z3231⟩⟩,⟨⟨Z548,(R Z4288 u90 90),Z7609,Z548⟩,⟨(R u126 Z1541 126),Z5240,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2382 126),(R Z6006 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,Z6904,Z3428,Z3428⟩⟩,⟨⟨(R u65 Z840 65),Z4548,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1715,(R Z5365 u90 90),Z1715,Z1715⟩,⟨(R Z2584 u52 52),Z6366,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3618,Z7039,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3874,(R Z7248 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1107,(R Z4848 u100 100),Z1107,Z1107⟩,⟨(R u7 Z1995 7),Z5615,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2956 121),(R Z6741 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4163 u84 84),(R Z7467 u80 80),(R u1 Z392 1)⟩,⟨Z1341,(R (R Z5137 u84 84) u100 100),Z1341,Z1341⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z5762 u114 114),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6833 u68 68),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u78 Z629 78),Z4340,Z7705,(R u78 Z629 78)⟩,⟨Z1584,(R Z5262 u114 114),Z1584,Z1584⟩,⟨(R Z2427 u43 43),Z6078,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3489,Z6925,Z3489,Z3489⟩⟩,⟨⟨Z879,Z4631,Z879,Z879⟩,⟨Z1765,(R Z5396 u90 90),Z1765,Z1765⟩,⟨(R u116 Z2647 116),Z6450,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3666,Z7100,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3737,Z7152,(R u1 Z11 1)⟩,⟨Z930,(R Z4751 u84 84),Z930,Z930⟩,⟨Z1893,(R Z5444 u100 100),Z1893,Z1893⟩,⟨(R u62 Z2790 62),(R Z6566 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3966,(R Z7300 u80 80),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5057 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2055 u8 8) u56 56),(R Z5661 u100 100),(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R Z3043 u43 43),(R (R Z6769 u28 28) u68 68),(R Z3043 u43 43),(R Z3043 u43 43)⟩⟩,⟨⟨Z460,Z4216,(R Z7524 u28 28),Z460⟩,⟨Z1379,(R Z5176 u84 84),Z1379,Z1379⟩,⟨Z2299,(R Z5827 u114 114),Z2299,Z2299⟩,⟨Z3337,(R Z6862 u68 68),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z713 7),(R Z4470 u100 100),(R Z7753 u28 28),(R u7 Z713 7)⟩,⟨Z1637,Z5305,Z1637,Z1637⟩,⟨Z2463,Z6186,Z2463,Z2463⟩,⟨Z3530,Z6962,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3776,(R Z7194 u80 80),(R u65 Z27 65)⟩,⟨Z976,Z4782,Z976,Z976⟩,⟨Z1931,Z5472,Z1931,Z1931⟩,⟨(R u120 Z2860 120),Z6662,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z308 7),Z4017,Z7391,(R u7 Z308 7)⟩,⟨Z1187,(R (R Z5080 u84 84) u90 90),Z1187,Z1187⟩,⟨(R u121 Z2119 121),(R Z5692 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R (R Z6790 u68 68) u80 80),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4263 u90 90),Z7587,(R Z519 u43 43)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5209,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2345 u125 125),(R Z5962 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3385,Z6890,Z3385,Z3385⟩⟩,⟨⟨Z768,Z4514,Z768,Z768⟩,⟨(R u65 Z1692 65),(R (R Z5346 u90 90) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2521 57),(R Z6302 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3579,(R Z6995 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3850,Z7222,(R u1 Z43 1)⟩,⟨Z1080,(R Z4826 u100 100),Z1080,Z1080⟩,⟨(R Z1971 u118 118),(R Z5597 u100 100),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2939 57),(R Z6725 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4123 u84 84),(R Z7439 u80 80),(R u71 Z328 71)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5120 u84 84),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R u108 Z2173 108),Z5731,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6815 u68 68),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4292 u90 90) u114 114),Z7626,(R (R Z570 u28 28) u44 44)⟩,⟨(R u29 Z1554 29),Z5246,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z6026 u68 68),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3437,Z6909,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z849 65),Z4563,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,(R Z5371 u90 90),Z1726,Z1726⟩,⟨Z2629,Z6382,Z2629,Z2629⟩,⟨Z3633,Z7045,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3878,(R Z7254 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,Z4857,Z1114,Z1114⟩,⟨(R u71 Z2010 71),Z5627,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2963 121),(R Z6747 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4171 u84 84),(R Z7474 u80 80),(R u1 Z401 1)⟩,⟨Z1359,(R (R Z5142 u84 84) u114 114),Z1359,Z1359⟩,⟨(R u107 Z2233 107),(R Z5768 u114 114),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3302 126),(R (R Z6840 u28 28) u68 68),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z683 78),Z4350,Z7711,(R u78 Z683 78)⟩,⟨Z1589,Z5270,Z1589,Z1589⟩,⟨Z2431,Z6102,Z2431,Z2431⟩,⟨Z3501,Z6931,Z3501,Z3501⟩⟩,⟨⟨Z884,(R Z4651 u114 114),Z884,Z884⟩,⟨Z1788,(R Z5402 u90 90),Z1788,Z1788⟩,⟨Z2657,Z6490,Z2657,Z2657⟩,⟨Z3675,(R Z7118 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3752,Z7158,(R u1 Z15 1)⟩,⟨Z940,(R Z4757 u84 84),Z940,Z940⟩,⟨(R u117 Z1900 117),(R Z5449 u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2843,Z6598,Z2843,Z2843⟩⟩,⟨⟨Z266,Z3983,Z7332,Z266⟩,⟨(R u71 Z1161 71),(R Z5062 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u120 Z2072 120),(R (R Z5666 u100 100) u114 114),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z3055 121),(R Z6774 u68 68),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4227,(R Z7530 u28 28),(R u78 Z467 78)⟩,⟨Z1386,(R Z5185 u84 84),Z1386,Z1386⟩,⟨(R Z2318 u61 61),(R Z5838 u114 114),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3352,(R Z6868 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z720 7),(R Z4482 u100 100),Z7771,(R u7 Z720 7)⟩,⟨Z1654,(R Z5316 u90 90),Z1654,Z1654⟩,⟨(R (R Z2479 u44 44) u64 64),Z6202,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3546,Z6966,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3783,(R Z7201 u80 80),(R u65 Z31 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4788 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1945,(R Z5494 u114 114),Z1945,Z1945⟩,⟨(R u117 Z2865 117),Z6706,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z315 7),Z4023,(R Z7403 u80 80),(R u7 Z315 7)⟩,⟨(R (R Z1206 u8 8) u56 56),(R (R Z5087 u84 84) u90 90),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,⟨(R u121 Z2126 121),(R Z5700 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),(R (R Z6796 u28 28) u68 68),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4269 u90 90),(R Z7591 u28 28),(R u107 Z526 107)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5214,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 Z2351 62),(R Z5974 u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3412,Z6894,Z3412,Z3412⟩⟩,⟨⟨(R Z783 u8 8),Z4524,(R Z783 u8 8),(R Z783 u8 8)⟩,⟨(R u65 Z1700 65),(R (R Z5353 u90 90) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),(R Z6318 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,Z7003,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,Z7231,(R u65 Z67 65)⟩,⟨Z1089,Z4836,Z1089,Z1089⟩,⟨Z1977,(R Z5602 u114 114),Z1977,Z1977⟩,⟨(R u57 Z2946 57),(R Z6731 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4131 u84 84),(R (R Z7447 u28 28) u80 80),(R u71 Z332 71)⟩,⟨(R u57 (R u29 Z1254 29) 57),(R Z5126 u84 84),(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z5737,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3255,(R Z6821 u68 68),Z3255,Z3255⟩⟩,⟨⟨(R u108 Z582 108),(R Z4308 u90 90),Z7668,(R u108 Z582 108)⟩,⟨Z1560,(R Z5251 u100 100),Z1560,Z1560⟩,⟨Z2401,(R Z6042 u80 80),Z2401,Z2401⟩,⟨Z3446,Z6914,Z3446,Z3446⟩⟩,⟨⟨(R u65 Z856 65),Z4571,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1743,(R (R Z5376 u90 90) u114 114),Z1743,Z1743⟩,⟨(R Z2636 u52 52),Z6406,(R Z2636 u52 52),(R Z2636 u52 52)⟩,⟨Z3647,(R (R Z7072 u28 28) u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z157,Z3882,Z7265,Z157⟩,⟨(R Z1125 u118 118),Z4866,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),Z5636,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6751 u68 68),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4184 u84 84),Z7496,(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R Z5150 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z5774 u114 114),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u126 Z3306 126),(R (R Z6845 u28 28) u68 68),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4422 u100 100),(R Z7734 u28 28),(R u78 Z687 78)⟩,⟨(R Z1601 u93 93),Z5276,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2435,Z6122,Z2435,Z2435⟩,⟨Z3509,(R Z6935 u80 80),Z3509,Z3509⟩⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),Z4667,(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u107 Z1808 107),(R Z5411 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6506,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3691,(R Z7128 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3757,Z7180,(R u65 Z19 65)⟩,⟨Z958,(R (R Z4762 u84 84) u114 114),Z958,Z958⟩,⟨(R u117 Z1909 117),Z5456,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2850 u56 56),Z6610,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u78 Z287 78),(R Z3988 u90 90),Z7346,(R u78 Z287 78)⟩,⟨(R u71 Z1169 71),(R (R Z5067 u84 84) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2089 57),(R Z5680 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),(R (R Z6780 u68 68) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4232 u114 114),Z7547,(R u78 Z484 78)⟩,⟨Z1391,(R (R Z5196 u90 90) u100 100),Z1391,Z1391⟩,⟨Z2326,Z5846,Z2326,Z2326⟩,⟨Z3359,(R Z6877 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4492 u100 100) u114 114),Z7803,(R u71 Z742 71)⟩,⟨(R Z1658 u80 80),(R (R Z5321 u90 90) u114 114),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u108 Z2485 108),Z6222,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3564,Z6976,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z35,Z3823,Z7207,Z35⟩,⟨(R Z1046 u53 53),(R (R Z4793 u90 90) u114 114),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1954,Z5502,Z1954,Z1954⟩,⟨(R u120 Z2912 120),(R (R Z6716 u68 68) u80 80),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R u71 Z319 71),Z4030,(R (R Z7413 u28 28) u80 80),(R u71 Z319 71)⟩,⟨(R u120 Z1217 120),(R Z5094 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2154,Z5710,Z2154,Z2154⟩,⟨(R u126 Z3206 126),(R Z6801 u68 68),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4275 u90 90),Z7598,(R u107 Z538 107)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z5235 u100 100),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u62 Z2362 62),(R (R Z5990 u28 28) u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3422,Z6900,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z823 1),(R Z4532 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1706,(R (R Z5358 u90 90) u100 100),Z1706,Z1706⟩,⟨Z2567,(R Z6346 u80 80),Z2567,Z2567⟩,⟨Z3613,Z7022,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,Z7242,(R u65 Z71 65)⟩,⟨(R Z1102 u30 30),(R Z4842 u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1987 7),Z5609,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2951 121),(R Z6737 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4146 u84 84),(R Z7461 u80 80),(R u71 Z370 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5131 u84 84) u100 100),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z5745,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R Z3260 u125 125),(R (R Z6829 u28 28) u68 68),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u29 Z615 29),Z4319,(R Z7691 u28 28),(R u29 Z615 29)⟩,⟨(R u29 Z1566 29),(R Z5257 u100 100),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2411,Z6058,Z2411,Z2411⟩,⟨Z3471,Z6920,Z3471,Z3471⟩⟩,⟨⟨Z869,Z4621,Z869,Z869⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5390 u90 90),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R u116 Z2642 116),Z6426,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3658,(R Z7085 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3895,Z7273,(R Z164 u8 8)⟩,⟨Z1129,Z4881,Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z5642 u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6756 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4192 u90 90),Z7505,(R u65 Z427 65)⟩,⟨Z1369,(R Z5156 u84 84),Z1369,Z1369⟩,⟨(R u108 (R u107 Z2275 107) 108),Z5782,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨Z3320,(R Z6850 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4443,(R Z7741 u28 28),(R (R u78 Z700 78) u80 80)⟩,⟨(R Z1605 u93 93),Z5290,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u107 Z2440 107),Z6138,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3517,(R Z6941 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R Z4686 u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z1825,Z5433,Z1825,Z1825⟩,⟨(R u117 Z2761 117),Z6530,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3707,(R Z7132 u28 28),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3715,Z7147,(R u1 Z5 1)⟩,⟨Z924,Z4704,Z924,Z924⟩,⟨Z1871,Z5441,Z1871,Z1871⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6549 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3935,(R Z7295 u80 80),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z4893 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u8 8),(R Z5655 u100 100),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u57 Z3029 57),(R Z6763 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z440,(R Z4207 u100 100),Z7517,Z440⟩,⟨Z1375,(R Z5171 u84 84),Z1375,Z1375⟩,⟨(R u108 Z2287 108),Z5822,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3326,(R Z6857 u68 68),Z3326,Z3326⟩⟩,⟨⟨Z705,Z4466,(R Z7748 u28 28),Z705⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5297,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2451,(R Z6174 u80 80),Z2451,Z2451⟩,⟨Z3525,Z6954,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3763,(R Z7191 u80 80),(R u65 Z24 65)⟩,⟨Z969,(R Z4772 u100 100),Z969,Z969⟩,⟨Z1925,Z5465,Z1925,Z1925⟩,⟨(R u120 Z2856 120),Z6642,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z292,(R Z4003 u100 100),(R Z7357 u28 28),Z292⟩,⟨Z1177,(R (R (R Z5076 u84 84) u90 90) u100 100),Z1177,Z1177⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z5687 u100 100) u114 114),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z6786 u68 68) u80 80),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z514,Z4251,Z7580,Z514⟩,⟨Z1430,(R (R Z5202 u90 90) u114 114),Z1430,Z1430⟩,⟨Z2339,(R Z5954 u68 68),Z2339,Z2339⟩,⟨Z3378,Z6887,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z751 71),(R Z4508 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1674 1),(R Z5342 u90 90),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2504 u80 80),Z6270,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3572,(R Z6992 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R Z7217 u28 28),(R u1 Z40 1)⟩,⟨Z1076,Z4805,Z1076,Z1076⟩,⟨Z1963,(R Z5591 u100 100),Z1963,Z1963⟩,⟨(R u120 (R u116 Z2923 116) 120),(R (R Z6721 u28 28) u68 68),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z325 71),Z4046,(R (R Z7434 u28 28) u80 80),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R Z5116 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2162 u44 44),(R Z5726 u114 114),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6811 u68 68),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z551,(R (R Z4289 u90 90) u114 114),Z7611,Z551⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5241 u114 114),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6009 u68 68),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3430,Z6905,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z843 65),Z4551,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1717,(R Z5366 u90 90),Z1717,Z1717⟩,⟨Z2585,Z6370,Z2585,Z2585⟩,⟨Z3619,Z7040,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3875,(R Z7249 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1108,Z4849,Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z5616,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2957 121),(R Z6742 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4166 u84 84) u114 114),(R Z7468 u80 80),(R u1 Z395 1)⟩,⟨Z1352,(R Z5138 u84 84),Z1352,Z1352⟩,⟨(R u107 Z2226 107),Z5763,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3293 126),(R Z6834 u68 68),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u78 Z632 78),Z4344,Z7706,(R u78 Z632 78)⟩,⟨Z1585,Z5266,Z1585,Z1585⟩,⟨(R u107 Z2428 107),Z6082,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3491,Z6926,Z3491,Z3491⟩⟩,⟨⟨Z881,Z4643,Z881,Z881⟩,⟨Z1768,(R (R Z5397 u90 90) u114 114),Z1768,Z1768⟩,⟨(R u116 Z2648 116),(R Z6454 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3668,Z7102,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,Z7153,(R u1 Z12 1)⟩,⟨Z932,(R (R Z4752 u84 84) u90 90),Z932,Z932⟩,⟨(R Z1894 u53 53),(R Z5446 u100 100),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u62 Z2792 62),Z6570,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z3978 u84 84),(R Z7310 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5058 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2059 120),(R Z5662 u100 100),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z3045 121),(R Z6771 u68 68),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4221,(R Z7525 u28 28),(R Z461 u14 14)⟩,⟨Z1381,(R Z5177 u84 84),Z1381,Z1381⟩,⟨Z2308,Z5830,Z2308,Z2308⟩,⟨Z3339,(R Z6863 u68 68),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z714 7),(R Z4472 u100 100),(R Z7754 u28 28),(R u7 Z714 7)⟩,⟨Z1643,Z5306,Z1643,Z1643⟩,⟨(R (R Z2475 u44 44) u64 64),Z6190,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3531,Z6963,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3778,(R Z7195 u80 80),(R u65 Z28 65)⟩,⟨Z982,(R Z4784 u90 90),Z982,Z982⟩,⟨Z1935,Z5481,Z1935,Z1935⟩,⟨(R u117 Z2862 117),Z6670,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z309 7),Z4018,(R Z7398 u80 80),(R u7 Z309 7)⟩,⟨Z1193,(R (R Z5081 u84 84) u90 90),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5693 u100 100) u114 114),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R (R Z6792 u68 68) u80 80),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨Z520,(R Z4264 u90 90),(R Z7588 u28 28),Z520⟩,⟨(R Z1443 u90 90),(R Z5210 u100 100),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R Z2346 u125 125),(R Z5966 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3386,(R Z6891 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z777,Z4515,Z777,Z777⟩,⟨(R u65 Z1694 65),(R Z5347 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2530 u53 53),(R Z6306 u80 80),(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3589,(R Z6996 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3854,Z7224,(R u1 Z44 1)⟩,⟨Z1082,Z4830,Z1082,Z1082⟩,⟨(R Z1974 u118 118),Z5598,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z2940 57),(R Z6726 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4124 u84 84),(R (R Z7444 u28 28) u80 80),(R u71 Z329 71)⟩,⟨(R u57 Z1244 57),(R (R Z5121 u84 84) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2175 108),(R Z5732 u114 114),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3246,(R Z6817 u68 68),Z3246,Z3246⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4295 u90 90),(R Z7633 u28 28),(R (R Z572 u28 28) u44 44)⟩,⟨(R u29 Z1555 29),(R Z5247 u100 100),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u126 Z2391 126),Z6029,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3441,Z6910,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z851 65),Z4564,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,(R Z5372 u90 90),Z1729,Z1729⟩,⟨Z2632,Z6390,Z2632,Z2632⟩,⟨Z3642,Z7046,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3879,Z7258,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1116,Z4858,Z1116,Z1116⟩,⟨(R u71 Z2012 71),Z5630,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6748 u68 68),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4172 u84 84),(R Z7491 u28 28),(R u1 Z402 1)⟩,⟨Z1361,(R Z5146 u84 84),Z1361,Z1361⟩,⟨(R u107 Z2234 107),Z5769,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3303 126),(R (R Z6841 u28 28) u68 68),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z684 78),Z4351,Z7712,(R u78 Z684 78)⟩,⟨Z1597,(R Z5271 u114 114),Z1597,Z1597⟩,⟨(R u107 Z2432 107),(R Z6110 u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3503,(R Z6932 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z887,Z4654,Z887,Z887⟩,⟨(R Z1789 u43 43),(R (R Z5406 u90 90) u114 114),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2658,(R Z6493 u28 28),Z2658,Z2658⟩,⟨Z3677,Z7120,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3753,Z7164,(R u1 Z16 1)⟩,⟨Z941,(R Z4758 u84 84),Z941,Z941⟩,⟨(R u117 Z1903 117),(R Z5452 u100 100),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2847 u53 53) u56 56),Z6602,(R (R Z2847 u53 53) u56 56),(R (R Z2847 u53 53) u56 56)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R Z3985 u90 90),Z7337,(R (R Z268 u8 8) u14 14)⟩,⟨(R u71 Z1163 71),(R Z5063 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2076 120),(R Z5667 u100 100),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6776 u68 68),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u78 Z473 78),Z4228,Z7532,(R u78 Z473 78)⟩,⟨Z1388,(R Z5192 u84 84),Z1388,Z1388⟩,⟨(R Z2319 u61 61),(R Z5841 u114 114),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3353,(R Z6869 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z722 7),(R Z4486 u100 100),Z7777,(R u7 Z722 7)⟩,⟨(R Z1655 u80 80),(R Z5317 u90 90),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6206,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3547,Z6970,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,Z7202,(R u65 Z32 65)⟩,⟨Z1023,(R Z4789 u90 90),Z1023,Z1023⟩,⟨Z1949,(R Z5497 u114 114),Z1949,Z1949⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6713 u68 68),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4025 u114 114),(R Z7404 u80 80),(R u7 Z316 7)⟩,⟨(R (R Z1207 u8 8) u56 56),(R Z5089 u84 84),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨(R u121 Z2128 121),(R Z5701 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3202 126),(R Z6798 u68 68),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4271 u90 90),(R Z7592 u28 28),(R u107 Z529 107)⟩,⟨(R u29 Z1459 29),(R Z5216 u114 114),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R u62 Z2354 62),(R Z5978 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3413,Z6895,Z3413,Z3413⟩⟩,⟨⟨Z811,Z4525,Z811,Z811⟩,⟨(R u65 Z1701 65),(R (R Z5355 u90 90) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6322 u80 80),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3595,Z7009,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R Z7238 u28 28),(R u65 Z68 65)⟩,⟨(R Z1098 u30 30),(R Z4838 u100 100),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1981 7),Z5603,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2947 57),(R Z6732 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4138 u84 84),(R (R Z7448 u28 28) u80 80),(R u71 Z333 71)⟩,⟨(R u121 Z1276 121),(R (R Z5127 u84 84) u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z5738 u114 114),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3257,(R Z6822 u68 68),Z3257,Z3257⟩⟩,⟨⟨(R u108 Z588 108),(R Z4311 u90 90),(R Z7688 u28 28),(R u108 Z588 108)⟩,⟨Z1562,(R (R Z5252 u100 100) u114 114),Z1562,Z1562⟩,⟨Z2403,Z6046,Z2403,Z2403⟩,⟨Z3447,Z6916,Z3447,Z3447⟩⟩,⟨⟨Z859,Z4583,Z859,Z859⟩,⟨Z1756,(R Z5377 u90 90),Z1756,Z1756⟩,⟨(R Z2637 u52 52),(R Z6410 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3649,(R Z7074 u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z161,Z3883,Z7267,Z161⟩,⟨(R Z1126 u118 118),Z4876,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2019 71),Z5637,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6752 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4186 u84 84),Z7501,(R u65 Z421 65)⟩,⟨(R Z1365 u28 28),(R (R Z5151 u84 84) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u107 Z2271 107) 108),(R Z5777 u114 114),(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨Z3317,(R (R Z6847 u28 28) u68 68),Z3317,Z3317⟩⟩,⟨⟨(R u78 Z695 78),Z4426,(R Z7736 u28 28),(R u78 Z695 78)⟩,⟨(R Z1602 u93 93),Z5285,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2437,Z6126,Z2437,Z2437⟩,⟨Z3510,(R Z6938 u80 80),Z3510,Z3510⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z4670,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1814 u100 100),(R Z5417 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),Z6510,(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116),(R u116 (R (R (R Z2716 u84 84) u100 100) u114 114) 116)⟩,⟨Z3692,(R Z7129 u28 28),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,Z7181,(R u65 Z20 65)⟩,⟨(R Z964 u84 84),(R Z4763 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u117 Z1911 117),Z5457,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6618,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u78 Z288 78),Z3990,Z7352,(R u78 Z288 78)⟩,⟨(R u71 Z1171 71),(R Z5071 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2091 57),(R (R Z5681 u100 100) u114 114),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R (R Z6782 u68 68) u80 80),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R Z490 u90 90),Z4235,Z7567,(R Z490 u90 90)⟩,⟨Z1392,(R Z5197 u90 90),Z1392,Z1392⟩,⟨Z2330,Z5852,Z2330,Z2330⟩,⟨Z3372,(R Z6882 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z745 71),(R Z4494 u100 100),Z7809,(R u71 Z745 71)⟩,⟨Z1659,(R Z5325 u90 90),Z1659,Z1659⟩,⟨(R u108 Z2486 108),Z6230,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3566,Z6979,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,Z7208,(R u1 Z36 1)⟩,⟨(R u117 Z1053 117),(R Z4794 u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1955,Z5508,Z1955,Z1955⟩,⟨(R u120 Z2913 120),(R Z6717 u68 68),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u71 Z320 71),Z4031,(R Z7415 u80 80),(R u71 Z320 71)⟩,⟨Z1222,(R Z5095 u84 84),Z1222,Z1222⟩,⟨(R Z2157 u44 44),(R Z5711 u114 114),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u126 Z3209 126),(R Z6807 u68 68),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z540,(R Z4276 u90 90),Z7605,Z540⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5236,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u62 Z2365 62),(R Z5994 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3424,Z6901,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z825 1),Z4535,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1712,(R (R Z5361 u90 90) u100 100),Z1712,Z1712⟩,⟨Z2579,Z6350,Z2579,Z2579⟩,⟨Z3614,Z7024,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3866,Z7243,(R Z87 u68 68)⟩,⟨Z1103,(R (R Z4843 u100 100) u114 114),Z1103,Z1103⟩,⟨(R u7 Z1990 7),Z5610,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2952 121),(R (R Z6738 u28 28) u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z4150 u84 84),(R Z7462 u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5132 u84 84) u100 100) u114 114),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z5746,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨(R Z3261 u125 125),(R Z6830 u68 68),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u29 Z618 29),(R Z4322 u100 100),(R Z7692 u28 28),(R u29 Z618 29)⟩,⟨Z1571,Z5258,Z1571,Z1571⟩,⟨Z2415,(R Z6062 u28 28),Z2415,Z2415⟩,⟨Z3472,(R Z6922 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z871,Z4623,Z871,Z871⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R Z5391 u90 90) u114 114),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u116 Z2643 116),Z6430,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3661,Z7090,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z3903 u84 84),Z7275,(R Z166 u8 8)⟩,⟨(R u7 Z1132 7),(R Z4883 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,Z5645,Z2030,Z2030⟩,⟨Z3018,(R Z6757 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),Z4196,(R Z7512 u28 28),(R u65 Z428 65)⟩,⟨Z1370,(R Z5165 u84 84),Z1370,Z1370⟩,⟨(R u108 (R u107 Z2278 107) 108),Z5788,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨Z3321,(R Z6851 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4445 u114 114),(R Z7742 u28 28),(R (R u78 Z701 78) u80 80)⟩,⟨Z1606,Z5291,Z1606,Z1606⟩,⟨Z2441,Z6142,Z2441,Z2441⟩,⟨Z3519,Z6946,Z3519,Z3519⟩⟩,⟨⟨Z917,(R Z4687 u114 114),Z917,Z917⟩,⟨Z1831,Z5435,Z1831,Z1831⟩,⟨(R u117 Z2764 117),(R Z6534 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3708,(R Z7136 u28 28),Z3708,Z3708⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,Z7149,(R u1 Z6 1)⟩,⟨Z926,Z4707,Z926,Z926⟩,⟨Z1873,Z5442,Z1873,Z1873⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6550 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3947,(R (R Z7297 u28 28) u80 80),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),Z4896,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z5656 u100 100),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u57 Z3031 57),(R (R Z6764 u68 68) u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z450,(R Z4208 u100 100),(R Z7522 u28 28),Z450⟩,⟨Z1376,(R (R Z5172 u84 84) u114 114),Z1376,Z1376⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z5823 u114 114),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3328,(R Z6858 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z707 7),Z4467,(R Z7749 u28 28),(R u7 Z707 7)⟩,⟨Z1633,(R Z5301 u114 114),Z1633,Z1633⟩,⟨Z2454,Z6178,Z2454,Z2454⟩,⟨Z3527,Z6960,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3765,(R (R Z7192 u28 28) u80 80),(R u65 Z25 65)⟩,⟨Z971,Z4776,Z971,Z971⟩,⟨Z1927,Z5466,Z1927,Z1927⟩,⟨(R u120 Z2858 120),Z6650,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u78 Z293 78),Z4006,Z7364,(R u78 Z293 78)⟩,⟨Z1182,(R (R Z5077 u84 84) u90 90),Z1182,Z1182⟩,⟨(R u121 Z2115 121),(R Z5688 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R Z6787 u68 68) u80 80),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),Z4252,Z7581,(R Z515 u43 43)⟩,⟨Z1439,(R Z5206 u90 90),Z1439,Z1439⟩,⟨(R Z2342 u125 125),(R Z5957 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,Z6888,Z3382,Z3382⟩⟩,⟨⟨(R Z754 u80 80),(R Z4510 u100 100),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u1 Z1675 1),(R Z5344 u90 90),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2507,(R Z6294 u80 80),Z2507,Z2507⟩,⟨Z3574,(R Z6993 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3837,Z7219,(R u1 Z41 1)⟩,⟨Z1077,(R Z4807 u114 114),Z1077,Z1077⟩,⟨Z1965,(R (R Z5592 u100 100) u114 114),Z1965,Z1965⟩,⟨(R u120 Z2924 120),(R Z6723 u68 68),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 Z326 71),Z4047,(R Z7436 u80 80),(R u71 Z326 71)⟩,⟨Z1235,(R Z5117 u84 84),Z1235,Z1235⟩,⟨(R u108 Z2164 108),Z5727,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6812 u68 68),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z557,(R (R Z4290 u90 90) u114 114),Z7613,Z557⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5242,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u126 Z2386 126),(R Z6010 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3433,Z6906,Z3433,Z3433⟩⟩,⟨⟨(R u65 Z845 65),Z4559,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,(R (R Z5367 u90 90) u114 114),Z1723,Z1723⟩,⟨(R Z2586 u52 52),Z6374,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3620,Z7042,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3876,(R Z7250 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1110,Z4851,Z1110,Z1110⟩,⟨(R u7 Z1997 7),Z5625,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z6743 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4168 u84 84) u114 114),(R Z7469 u80 80),(R u1 Z396 1)⟩,⟨Z1355,(R Z5140 u84 84),Z1355,Z1355⟩,⟨(R u107 Z2230 107),Z5766,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3294 126),(R Z6838 u68 68),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z638,(R Z4347 u114 114),Z7707,Z638⟩,⟨Z1586,Z5267,Z1586,Z1586⟩,⟨Z2429,Z6090,Z2429,Z2429⟩,⟨Z3498,Z6927,Z3498,Z3498⟩⟩,⟨⟨Z882,Z4644,Z882,Z882⟩,⟨Z1771,(R Z5398 u90 90),Z1771,Z1771⟩,⟨(R u116 Z2649 116),Z6466,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3670,Z7106,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,Z7155,(R u1 Z13 1)⟩,⟨Z935,(R Z4755 u84 84),Z935,Z935⟩,⟨(R Z1897 u53 53),(R Z5447 u100 100),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2825,Z6574,Z2825,Z2825⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3979 u84 84),Z7313,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5060 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2064 120),(R Z5664 u100 100),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6772 u68 68),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4224,(R Z7526 u28 28),(R Z462 u14 14)⟩,⟨Z1384,(R (R Z5181 u84 84) u114 114),Z1384,Z1384⟩,⟨Z2310,Z5831,Z2310,Z2310⟩,⟨Z3341,(R Z6864 u68 68),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z716 7),(R Z4473 u100 100),(R Z7760 u28 28),(R u7 Z716 7)⟩,⟨Z1650,Z5312,Z1650,Z1650⟩,⟨(R (R Z2477 u44 44) u64 64),(R Z6194 u28 28),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3534,Z6964,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3780,(R Z7197 u80 80),(R u65 Z29 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4786 u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1936,(R Z5482 u114 114),Z1936,Z1936⟩,⟨(R u117 Z2863 117),Z6678,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z310 7),Z4019,(R Z7400 u80 80),(R u7 Z310 7)⟩,⟨(R Z1203 u8 8),(R (R (R Z5082 u84 84) u90 90) u114 114),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z5696 u100 100) u114 114),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3191 62),(R Z6794 u68 68),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z522,(R (R Z4266 u90 90) u100 100),(R Z7589 u28 28),Z522⟩,⟨(R (R Z1444 u84 84) u90 90),Z5211,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),(R (R Z5969 u68 68) u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,Z6892,Z3388,Z3388⟩⟩,⟨⟨(R (R Z779 u8 8) u14 14),Z4516,(R (R Z779 u8 8) u14 14),(R (R Z779 u8 8) u14 14)⟩,⟨(R u65 Z1695 65),(R Z5350 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6310 u28 28) u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3591,(R Z7000 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3858,Z7227,(R u1 Z45 1)⟩,⟨Z1083,Z4831,Z1083,Z1083⟩,⟨(R Z1975 u118 118),Z5600,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2941 57),(R Z6728 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4126 u84 84) u90 90),(R (R Z7445 u28 28) u80 80),(R u71 Z330 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R Z5122 u84 84),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u108 Z2177 108),Z5733,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3247,(R Z6818 u68 68),Z3247,Z3247⟩⟩,⟨⟨Z575,(R Z4306 u90 90),(R Z7645 u28 28),Z575⟩,⟨(R u29 Z1557 29),(R Z5248 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6030,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3443,Z6911,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z853 65),(R Z4566 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1734,(R Z5374 u90 90),Z1734,Z1734⟩,⟨Z2633,Z6398,Z2633,Z2633⟩,⟨Z3644,Z7048,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z155,Z3880,Z7260,Z155⟩,⟨Z1119,Z4860,Z1119,Z1119⟩,⟨(R u71 Z2013 71),(R Z5632 u114 114),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2965,(R (R Z6749 u68 68) u80 80),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z404 1),(R Z4182 u84 84),Z7493,(R u1 Z404 1)⟩,⟨(R Z1362 u28 28),(R Z5147 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u107 Z2235 107),Z5772,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z6842 u28 28) u68 68),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u78 Z685 78),Z4366,Z7713,(R u78 Z685 78)⟩,⟨Z1598,Z5272,Z1598,Z1598⟩,⟨(R u107 Z2433 107),Z6114,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3505,(R Z6933 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z888,Z4655,Z888,Z888⟩,⟨(R Z1790 u43 43),(R (R Z5407 u90 90) u114 114),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2659,(R Z6494 u28 28),Z2659,Z2659⟩,⟨Z3689,Z7121,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3754,Z7166,(R u1 Z17 1)⟩,⟨Z942,(R Z4760 u84 84),Z942,Z942⟩,⟨(R u117 Z1905 117),(R Z5453 u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6606,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z3986 u90 90),Z7338,(R (R Z269 u8 8) u14 14)⟩,⟨(R u71 Z1165 71),(R Z5065 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u100 100),(R Z5670 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3057 121),(R Z6778 u68 68),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u78 Z477 78),(R Z4230 u114 114),Z7539,(R u78 Z477 78)⟩,⟨Z1389,(R Z5193 u90 90),Z1389,Z1389⟩,⟨(R Z2320 u61 61),(R Z5842 u114 114),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3355,(R Z6873 u68 68),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4489 u100 100) u114 114),Z7798,(R u7 Z723 7)⟩,⟨(R Z1656 u80 80),(R Z5319 u90 90),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u108 Z2481 108),Z6210,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3550,(R Z6972 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3818,Z7204,(R u65 Z33 65)⟩,⟨(R u29 Z1025 29),(R Z4791 u90 90),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨Z1951,(R Z5498 u114 114),Z1951,Z1951⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6714 u68 68),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z4026 u114 114),(R Z7406 u80 80),(R (R u7 Z317 7) u8 8)⟩,⟨Z1210,(R (R Z5090 u84 84) u100 100),Z1210,Z1210⟩,⟨Z2136,(R Z5707 u100 100),Z2136,Z2136⟩,⟨(R u126 Z3203 126),(R Z6799 u68 68),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z531,(R Z4272 u90 90),(R Z7594 u28 28),Z531⟩,⟨(R u29 Z1461 29),Z5220,(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u62 Z2356 62),(R Z5982 u68 68),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3415,Z6896,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z814 1),Z4527,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R (R Z5356 u90 90) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6330 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3596,Z7016,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,Z7240,(R u65 Z69 65)⟩,⟨(R Z1100 u30 30),(R Z4839 u100 100),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u7 Z1984 7),Z5606,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u57 Z2948 57) u61 61),(R (R Z6733 u68 68) u80 80),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4139 u84 84),(R (R Z7450 u28 28) u80 80),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),(R (R Z5128 u84 84) u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u107 Z2219 107) 108),(R Z5741 u114 114),(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R Z3258 u125 125),(R Z6823 u68 68),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R (R Z593 u68 68) u80 80),(R Z4312 u90 90),(R Z7689 u28 28),(R (R Z593 u68 68) u80 80)⟩,⟨Z1563,(R Z5253 u100 100),Z1563,Z1563⟩,⟨Z2404,Z6050,Z2404,Z2404⟩,⟨Z3469,(R Z6917 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z864,Z4584,Z864,Z864⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5380 u90 90),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R Z2638 u52 52),Z6418,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3651,(R Z7075 u80 80),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3885,Z7269,(R Z162 u8 8)⟩,⟨(R Z1127 u118 118),(R Z4877 u114 114),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2021 71),(R Z5638 u114 114),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6753 u68 68),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4187 u84 84),(R Z7502 u28 28),(R u65 Z422 65)⟩,⟨(R Z1366 u28 28),(R Z5152 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z5778 u114 114),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨Z3318,(R Z6848 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u78 Z696 78),Z4428,(R Z7738 u28 28),(R u78 Z696 78)⟩,⟨(R Z1603 u93 93),(R Z5286 u114 114),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R u107 Z2438 107),(R Z6130 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3512,(R Z6939 u80 80),Z3512,Z3512⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4671,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1819,(R Z5431 u100 100),Z1819,Z1819⟩,⟨(R u117 Z2757 117),Z6514,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3694,(R Z7130 u28 28),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3759,Z7183,(R u65 Z21 65)⟩,⟨(R Z966 u84 84),(R Z4766 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1914 117),(R Z5458 u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6626,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨Z289,Z3998,(R Z7353 u28 28),Z289⟩,⟨(R u71 Z1172 71),(R Z5072 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2093 57),(R Z5682 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3071,(R (R (R Z6783 u28 28) u68 68) u80 80),Z3071,Z3071⟩⟩,⟨⟨Z493,Z4246,(R Z7568 u28 28),Z493⟩,⟨Z1393,(R Z5198 u90 90),Z1393,Z1393⟩,⟨Z2332,(R Z5855 u114 114),Z2332,Z2332⟩,⟨Z3373,Z6884,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z746 71),(R Z4505 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),(R Z5326 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2488,Z6242,Z2488,Z2488⟩,⟨Z3568,Z6981,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,Z7210,(R u1 Z37 1)⟩,⟨(R u117 Z1056 117),(R Z4797 u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1957,(R Z5587 u100 100),Z1957,Z1957⟩,⟨(R u120 Z2914 120),(R Z6718 u68 68),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z321 71),Z4041,(R Z7416 u80 80),(R u71 Z321 71)⟩,⟨(R u120 Z1223 120),(R (R Z5096 u84 84) u114 114),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2159 u44 44),Z5715,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z6808 u28 28) u68 68),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z546,(R Z4283 u90 90),Z7606,Z546⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),Z5237,(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u126 Z2377 126),(R Z5998 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,(R Z6902 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u1 Z828 1),Z4546,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1713,(R (R Z5362 u90 90) u100 100),Z1713,Z1713⟩,⟨(R Z2581 u52 52),Z6358,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3615,Z7026,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z7245,Z88⟩,⟨Z1104,(R Z4844 u100 100),Z1104,Z1104⟩,⟨(R u7 Z1992 7),(R Z5611 u114 114),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2953 121),(R Z6739 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,(R Z4158 u84 84),(R Z7463 u80 80),Z387⟩,⟨(R Z1312 u28 28),(R (R Z5133 u84 84) u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z5752,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R Z3263 u125 125),(R Z6831 u68 68),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z621 u14 14),Z4331,(R Z7694 u28 28),(R Z621 u14 14)⟩,⟨Z1572,Z5260,Z1572,Z1572⟩,⟨(R Z2423 u43 43),Z6070,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3475,Z6923,Z3475,Z3475⟩⟩,⟨⟨Z875,(R Z4627 u114 114),Z875,Z875⟩,⟨(R Z1763 u114 114),(R Z5392 u90 90),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u116 Z2645 116),Z6438,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3663,(R Z7097 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z194,Z3915,Z7278,Z194⟩,⟨(R u7 Z1135 7),Z4884,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2031,Z5646,Z2031,Z2031⟩,⟨(R u57 Z3019 57),(R Z6758 u68 68),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4203,Z7513,(R u65 Z430 65)⟩,⟨Z1372,(R (R Z5166 u84 84) u114 114),Z1372,Z1372⟩,⟨(R u108 Z2280 108),(R Z5817 u114 114),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3322,(R Z6853 u68 68),Z3322,Z3322⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4447 u114 114),(R Z7743 u28 28),(R (R u78 Z702 78) u80 80)⟩,⟨Z1614,(R Z5292 u114 114),Z1614,Z1614⟩,⟨Z2443,Z6149,Z2443,Z2443⟩,⟨Z3521,Z6948,Z3521,Z3521⟩⟩,⟨⟨Z919,(R Z4688 u114 114),Z919,Z919⟩,⟨(R (R Z1839 u44 44) u52 52),Z5436,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z6538 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3710,Z7140,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3735,Z7151,(R u1 Z7 1)⟩,⟨Z928,Z4731,Z928,Z928⟩,⟨Z1876,(R Z5443 u100 100),Z1876,Z1876⟩,⟨(R u62 Z2789 62),(R Z6558 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3955,(R Z7299 u80 80),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),Z4903,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2054 u8 8) u56 56),(R (R Z5657 u100 100) u114 114),(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u57 Z3033 57),(R Z6766 u68 68),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z456,Z4214,(R Z7523 u28 28),Z456⟩,⟨Z1378,(R Z5173 u84 84),Z1378,Z1378⟩,⟨Z2295,(R Z5826 u114 114),Z2295,Z2295⟩,⟨Z3333,(R Z6860 u68 68),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z710 7),(R Z4469 u100 100),(R Z7751 u28 28),(R u7 Z710 7)⟩,⟨Z1634,(R Z5302 u114 114),Z1634,Z1634⟩,⟨Z2458,Z6182,Z2458,Z2458⟩,⟨Z3528,(R Z6961 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3775,(R Z7193 u80 80),(R u65 Z26 65)⟩,⟨Z973,(R Z4778 u114 114),Z973,Z973⟩,⟨Z1928,(R Z5467 u114 114),Z1928,Z1928⟩,⟨(R u120 Z2859 120),Z6654,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z296,Z4010,Z7378,Z296⟩,⟨Z1184,(R (R Z5078 u84 84) u90 90),Z1184,Z1184⟩,⟨(R u121 Z2117 121),(R Z5691 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u116 (R u108 Z3105 108) 116),(R (R Z6788 u68 68) u80 80),(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4255 u90 90),Z7583,(R Z518 u43 43)⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z5207 u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R Z2344 u125 125),(R Z5958 u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3384,Z6889,Z3384,Z3384⟩⟩,⟨⟨Z764,(R Z4511 u100 100),Z764,Z764⟩,⟨(R u65 Z1689 65),(R Z5345 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2509 57),(R Z6298 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3575,(R Z6994 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3840,Z7220,(R u1 Z42 1)⟩,⟨Z1079,Z4811,Z1079,Z1079⟩,⟨Z1968,(R Z5596 u100 100),Z1968,Z1968⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6724 u68 68),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4122 u84 84),(R Z7437 u80 80),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),(R Z5119 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2166 108),Z5730,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6813 u68 68),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4291 u90 90) u114 114),Z7622,(R (R Z569 u28 28) u44 44)⟩,⟨Z1553,Z5245,Z1553,Z1553⟩,⟨(R u126 Z2388 126),(R Z6018 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3434,(R Z6907 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z847 65),Z4561,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,(R Z5368 u90 90),Z1724,Z1724⟩,⟨Z2613,Z6378,Z2613,Z2613⟩,⟨Z3632,(R Z7043 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3877,(R Z7252 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1113,(R Z4853 u114 114),Z1113,Z1113⟩,⟨(R u71 Z2007 71),(R Z5626 u114 114),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),(R Z6745 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4170 u84 84),(R Z7473 u80 80),(R u1 Z398 1)⟩,⟨Z1358,(R Z5141 u84 84),Z1358,Z1358⟩,⟨(R u107 Z2232 107),Z5767,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R (R Z6839 u28 28) u68 68),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R Z651 u93 93),(R Z4348 u114 114),Z7709,(R Z651 u93 93)⟩,⟨Z1588,Z5269,Z1588,Z1588⟩,⟨Z2430,Z6098,Z2430,Z2430⟩,⟨Z3500,Z6929,Z3500,Z3500⟩⟩,⟨⟨Z883,Z4647,Z883,Z883⟩,⟨(R Z1787 u43 43),(R Z5401 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2655,Z6474,Z2655,Z2655⟩,⟨Z3672,Z7110,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,Z7157,(R u1 Z14 1)⟩,⟨Z938,(R (R Z4756 u84 84) u100 100),Z938,Z938⟩,⟨Z1899,(R (R Z5448 u100 100) u114 114),Z1899,Z1899⟩,⟨Z2842,Z6582,Z2842,Z2842⟩⟩,⟨⟨Z247,(R Z3980 u84 84),(R Z7322 u28 28),Z247⟩,⟨(R u71 Z1158 71),(R (R Z5061 u84 84) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2070 120),(R Z5665 u100 100),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z3048 121),(R Z6773 u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4226,(R Z7528 u28 28),(R Z466 u14 14)⟩,⟨Z1385,(R (R Z5182 u84 84) u114 114),Z1385,Z1385⟩,⟨(R Z2316 u61 61),Z5837,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3351,(R Z6866 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z719 7),(R Z4474 u100 100),Z7769,(R u7 Z719 7)⟩,⟨(R Z1653 u80 80),(R (R Z5315 u90 90) u100 100),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2478 u64 64),Z6198,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3545,Z6965,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3782,(R Z7199 u80 80),(R u65 Z30 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4787 u90 90) u100 100),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1937,Z5493,Z1937,Z1937⟩,⟨(R u117 Z2864 117),Z6686,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z314 7),Z4022,(R (R Z7401 u28 28) u80 80),(R u7 Z314 7)⟩,⟨(R (R Z1205 u8 8) u56 56),(R (R Z5086 u84 84) u90 90),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5697 u100 100) u114 114),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6795 u68 68),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u107 Z523 107),(R (R Z4267 u90 90) u100 100),(R Z7590 u28 28),(R u107 Z523 107)⟩,⟨(R Z1445 u84 84),Z5212,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2348,(R (R Z5970 u68 68) u80 80),Z2348,Z2348⟩,⟨Z3390,Z6893,Z3390,Z3390⟩⟩,⟨⟨(R (R Z780 u8 8) u14 14),Z4523,(R (R Z780 u8 8) u14 14),(R (R Z780 u8 8) u14 14)⟩,⟨(R u65 Z1698 65),(R (R Z5352 u90 90) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z6314 u80 80),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,Z7002,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,Z7230,(R u65 Z66 65)⟩,⟨Z1088,(R Z4832 u114 114),Z1088,Z1088⟩,⟨(R Z1976 u118 118),Z5601,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z2945 57),(R Z6730 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4127 u84 84) u90 90),(R (R Z7446 u28 28) u80 80),(R u71 Z331 71)⟩,⟨(R u57 (R u29 Z1253 29) 57),(R Z5125 u84 84),(R u57 (R u29 Z1253 29) 57),(R u57 (R u29 Z1253 29) 57)⟩,⟨Z2187,Z5736,Z2187,Z2187⟩,⟨Z3254,(R (R Z6819 u28 28) u68 68),Z3254,Z3254⟩⟩,⟨⟨(R u108 Z576 108),(R Z4307 u90 90),(R Z7647 u28 28),(R u108 Z576 108)⟩,⟨Z1558,(R Z5250 u100 100),Z1558,Z1558⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6034,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3445,Z6912,Z3445,Z3445⟩⟩,⟨⟨(R u65 Z854 65),(R Z4567 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1736,(R Z5375 u90 90),Z1736,Z1736⟩,⟨(R Z2635 u52 52),Z6402,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3645,Z7050,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z156,Z3881,Z7262,Z156⟩,⟨(R Z1124 u118 118),(R Z4862 u114 114),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2016 71),Z5633,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6750 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4183 u84 84),Z7494,(R u65 Z415 65)⟩,⟨(R Z1363 u28 28),(R Z5149 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u107 Z2241 107),Z5773,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z6843 u28 28) u68 68),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u78 Z686 78),Z4367,(R Z7733 u28 28),(R u78 Z686 78)⟩,⟨(R Z1600 u93 93),Z5275,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u107 Z2434 107),Z6118,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3506,(R Z6934 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4666,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1791 u43 43),(R Z5410 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2665,Z6502,Z2665,Z2665⟩,⟨Z3690,Z7123,Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3756,Z7177,(R u1 Z18 1)⟩,⟨Z943,(R Z4761 u84 84),Z943,Z943⟩,⟨Z1908,Z5454,Z1908,Z1908⟩,⟨(R (R Z2849 u53 53) u56 56),Z6609,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R Z270 u8 8),(R Z3987 u90 90),Z7340,(R Z270 u8 8)⟩,⟨(R u71 Z1167 71),(R Z5066 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z5671 u100 100),Z2083,Z2083⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z6779 u68 68) u80 80),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4231 u114 114),Z7541,(R u78 Z479 78)⟩,⟨Z1390,(R Z5195 u90 90),Z1390,Z1390⟩,⟨Z2323,Z5845,Z2323,Z2323⟩,⟨Z3357,(R Z6875 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4490 u100 100) u114 114),Z7802,(R u7 Z725 7)⟩,⟨(R Z1657 u80 80),(R Z5320 u90 90),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2482,Z6214,Z2482,Z2482⟩,⟨Z3563,Z6973,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3821,(R Z7205 u28 28),(R u65 Z34 65)⟩,⟨(R u29 Z1028 29),(R Z4792 u90 90),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨Z1952,Z5501,Z1952,Z1952⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6715 u68 68),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4027 u114 114),(R Z7412 u80 80),(R u71 Z318 71)⟩,⟨(R u120 Z1212 120),(R Z5092 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2145,Z5709,Z2145,Z2145⟩,⟨(R u126 Z3205 126),(R Z6800 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4273 u90 90),(R Z7596 u28 28),(R u107 Z535 107)⟩,⟨(R u29 Z1464 29),Z5221,(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u62 Z2360 62),(R Z5986 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3417,Z6898,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z817 1),(R Z4530 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R (R (R Z5357 u90 90) u100 100) u114 114),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2566,(R Z6338 u80 80),Z2566,Z2566⟩,⟨Z3609,Z7017,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,Z7241,(R u65 Z70 65)⟩,⟨(R Z1101 u30 30),(R Z4841 u100 100),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1986 7),Z5607,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2949 121),(R Z6735 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4142 u84 84) u100 100),(R Z7453 u80 80),(R u71 Z364 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5130 u84 84) u100 100),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z5742 u114 114),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R Z3259 u125 125),(R Z6824 u68 68),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z599,Z4318,(R Z7690 u28 28),Z599⟩,⟨(R u29 Z1564 29),(R Z5256 u100 100),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2409,Z6054,Z2409,Z2409⟩,⟨Z3470,Z6919,Z3470,Z3470⟩⟩,⟨⟨Z866,Z4587,Z866,Z866⟩,⟨(R Z1760 u100 100),(R Z5381 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2640 116),Z6422,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3656,(R Z7077 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3886,Z7271,(R Z163 u8 8)⟩,⟨(R Z1128 u118 118),Z4878,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2022 71),(R Z5641 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6754 u28 28) u68 68),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4191 u90 90),Z7503,(R u65 Z424 65)⟩,⟨Z1368,(R Z5155 u84 84),Z1368,Z1368⟩,⟨(R u108 (R u107 Z2274 107) 108),Z5781,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨Z3319,(R Z6849 u68 68),Z3319,Z3319⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4439,(R Z7740 u28 28),(R (R u78 Z699 78) u80 80)⟩,⟨Z1604,Z5287,Z1604,Z1604⟩,⟨(R u107 Z2439 107),Z6134,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3515,(R Z6940 u80 80),Z3515,Z3515⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z4675 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1822,Z5432,Z1822,Z1822⟩,⟨(R u117 Z2758 117),Z6522,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3696,(R Z7131 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R Z7188 u80 80),(R u65 Z22 65)⟩,⟨(R Z967 u84 84),(R Z4767 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1919,Z5462,Z1919,Z1919⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6630,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4001 u100 100),(R Z7355 u28 28),(R u78 Z290 78)⟩,⟨(R u71 Z1174 71),(R (R Z5073 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2100 57),(R Z5685 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R Z6784 u68 68) u80 80),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z496,Z4247,Z7571,Z496⟩,⟨Z1426,(R Z5200 u90 90),Z1426,Z1426⟩,⟨Z2334,(R Z5862 u114 114),Z2334,Z2334⟩,⟨Z3375,Z6885,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z748 71),(R Z4506 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R (R Z5340 u90 90) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u108 Z2491 108),(R Z6254 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,⟨Z3569,Z6984,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,Z7212,(R u1 Z38 1)⟩,⟨(R u117 Z1062 117),(R Z4798 u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1959,(R Z5588 u100 100),Z1959,Z1959⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6719 u68 68),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u71 Z322 71),Z4042,(R Z7418 u80 80),(R u71 Z322 71)⟩,⟨(R u120 Z1224 120),(R Z5101 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2160 u44 44),Z5716,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3211,(R Z6809 u68 68),Z3211,Z3211⟩⟩,⟨⟨Z547,(R Z4284 u90 90),Z7607,Z547⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5239,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u126 Z2380 126),(R Z6002 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,Z6903,Z3427,Z3427⟩⟩,⟨⟨Z833,Z4547,Z833,Z833⟩,⟨Z1714,(R Z5363 u90 90),Z1714,Z1714⟩,⟨(R Z2582 u52 52),(R Z6362 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3616,(R Z7038 u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3873,Z7247,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R Z4847 u100 100),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5612,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2955 121),(R Z6740 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4162 u84 84),(R Z7465 u80 80),(R u1 Z389 1)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5136 u84 84) u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z5761,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R u126 Z3291 126),(R Z6832 u68 68),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u78 Z626 78),Z4332,(R Z7696 u28 28),(R u78 Z626 78)⟩,⟨Z1578,Z5261,Z1578,Z1578⟩,⟨(R Z2426 u43 43),Z6074,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3477,Z6924,Z3477,Z3477⟩⟩,⟨⟨Z877,(R Z4628 u114 114),Z877,Z877⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5395 u90 90),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u116 Z2646 116),Z6446,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3665,Z7099,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3927 u100 100),Z7284,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z4887,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2035,Z5652,Z2035,Z2035⟩,⟨(R u57 Z3020 57),(R Z6759 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4205 u100 100),Z7514,(R u65 Z431 65)⟩,⟨Z1373,(R Z5167 u84 84),Z1373,Z1373⟩,⟨(R u108 Z2281 108),Z5818,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3323,(R Z6855 u68 68),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z703 78),Z4452,(R Z7745 u28 28),(R u78 Z703 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5293,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2444 107),Z6150,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3522,(R Z6949 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z921,(R Z4691 u114 114),Z921,Z921⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5437 u114 114),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z6542 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3712,Z7145,Z3712,Z3712⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40665 ok40665)
