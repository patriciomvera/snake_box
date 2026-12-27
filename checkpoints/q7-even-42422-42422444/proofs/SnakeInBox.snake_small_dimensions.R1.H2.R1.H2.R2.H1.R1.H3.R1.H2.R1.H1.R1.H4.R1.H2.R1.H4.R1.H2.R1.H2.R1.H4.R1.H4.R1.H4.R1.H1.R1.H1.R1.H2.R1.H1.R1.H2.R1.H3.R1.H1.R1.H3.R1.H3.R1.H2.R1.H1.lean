import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s24705 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035937872303685656) (lf 90117) (lf 90117)) (node (lf 58827831894059) (lf 981902372551442496) (lf 58827831894059) (lf 58827831894059)) (node (lf 990910679573217428) (lf 675621314945531924) (lf 990910679573217428) (lf 990910679573217428)) (lf 761917)) (node (node (lf 1155211) (lf 7822320292945868685340) (lf 1155211) (lf 1155211)) (node (lf 11946721428) (lf 1130496974353940492) (lf 11946721428) (lf 11946721428)) (node (lf 9224362949183415074970) (lf 972868784883286054) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3211569)) (node (node (lf 10403111059) (lf 116561923440716) (lf 10403111059) (lf 10403111059)) (node (lf 13758963845) (lf 1130517867491098672) (lf 13758963845) (lf 13758963845)) (lf 15369789605) (lf 3375485)) (node (node (lf 86321998758028) (lf 900819985864540214) (lf 86321998758028) (lf 86321998758028)) (node (lf 114912724082829) (lf 747672309632122888) (lf 114912724082829) (lf 114912724082829)) (lf 16040960177) (lf 981896874993221639))) (node (node (node (lf 1335431) (lf 1117018059967332376) (lf 1335431) (lf 1335431)) (node (lf 26941055082509) (lf 8634031099575349706824) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108004270019068054) (lf 81370840350740) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3195139)) (node (node (lf 7526974222789667537028) (lf 100067101294636) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105015642841255) (lf 1130494776001740822) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832803997) (lf 972874282441424944) (lf 14832803997) (lf 14832803997)) (lf 3211591)) (node (node (lf 14295408773) (lf 126459138850916) (lf 14295408773) (lf 14295408773)) (node (lf 98531217785703672605851654) (lf 16845881448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 66527500755045) (lf 1105944)) (node (node (lf 14966579351) (lf 8486457137089800208438) (lf 14966579351) (lf 14966579351)) (node (lf 6375989319) (lf 972881982244192264) (lf 6375989319) (lf 6375989319)) (lf 811091) (lf 85766202163224))) (node (node (node (lf 9463472261) (lf 6715389547731715719196) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 8634103159368411021388) (lf 3288719399) (lf 3288719399)) (node (lf 66526426865737) (lf 104463671541782) (lf 66526426865737) (lf 66526426865737)) (lf 3195149)) (node (node (lf 1302663) (lf 117659958689846) (lf 1302663) (lf 1302663)) (node (lf 4362575931) (lf 138001461231642) (lf 4362575931) (lf 4362575931)) (node (lf 1004422578034032798) (lf 114361960628294) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3473749)) (node (node (lf 13745439023113) (lf 900814488306450476) (lf 13745439023113) (lf 13745439023113)) (node (lf 14564335817) (lf 5682227753418909384712) (lf 14564335817) (lf 14564335817)) (lf 9224444023324234301610) (lf 136348770959384)) (node (node (lf 15235063971) (lf 963880277192015930) (lf 15235063971) (lf 15235063971)) (node (lf 14027432137) (lf 972852293282758664) (lf 14027432137) (lf 14027432137)) (lf 958549) (lf 14362001432))) (node (node (node (lf 1237127) (lf 918820090991296540) (lf 1237127) (lf 1237127)) (node (lf 1369121227842879504) (lf 1130494775062216712) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 136354006204616) (lf 84669375234074) (lf 136354006204616) (lf 136354006204616)) (lf 3162395)) (node (node (lf 663569) (lf 13422362688) (lf 663569) (lf 663569)) (node (lf 6644359235) (lf 1130514568285077542) (lf 6644359235) (lf 6644359235)) (node (lf 15504023779) (lf 972891875701358672) (lf 15504023779) (lf 15504023779)) (lf 3457387)) (node (node (lf 85232590831888008332066826) (lf 8633995055385167888428) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 129207314800843) (lf 8191020976244990836744) (lf 129207314800843) (lf 129207314800843)) (lf 15906676941) (lf 16644104312)) (node (node (lf 30239724199971) (lf 954873077803057216) (lf 30239724199971) (lf 30239724199971)) (node (lf 14430134419) (lf 7969786150348663422988) (lf 14430134419) (lf 14430134419)) (lf 1117028512710705334) (lf 954863182198259736)))) (node (node (node (node (lf 286731) (lf 1053954470104891416) (lf 286731) (lf 286731)) (node (lf 129204361732267) (lf 1035947767908483136) (lf 129204361732267) (lf 129204361732267)) (node (lf 48934106488855) (lf 747678908983590932) (lf 48934106488855) (lf 48934106488855)) (lf 2056413)) (node (node (lf 1155085) (lf 8486403079600620503068) (lf 1155085) (lf 1155085)) (node (lf 65424633159703) (lf 1130525561656688652) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241869909) (lf 792726999885283370) (lf 6241869909) (lf 6241869909)) (lf 3424567)) (node (node (lf 14161240211) (lf 136353133035596) (lf 14161240211) (lf 14161240211)) (node (lf 15369674957) (lf 16845881528) (lf 15369674957) (lf 15369674957)) (lf 61029942616135) (lf 3473789)) (node (node (lf 120956816359564) (lf 954863182198341686) (lf 120956816359564) (lf 120956816359564)) (node (lf 15906513101) (lf 6494019600652427411464) (lf 15906513101) (lf 15906513101)) (lf 15906513073) (lf 963886877550231636))) (node (node (node (lf 1597579) (lf 100066027552796) (lf 1597579) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 8486484168583169130568) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5973401685) (lf 936830093333495828) (lf 5973401685) (lf 5973401685)) (lf 3293443)) (node (node (lf 385035) (lf 116559775957036) (lf 385035) (lf 385035)) (node (lf 9076653869361651925158) (lf 138001461198870) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087639) (lf 118760007991384) (lf 6376087639) (lf 6376087639)) (lf 3342663)) (node (node (lf 84022336846697872777953286) (lf 136354877866086) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 48933703852103) (lf 138003608223814) (lf 48933703852103) (lf 48933703852103)) (lf 1925227) (lf 9060220952)) (node (node (lf 4362313753) (lf 9150620988537844842550) (lf 4362313753) (lf 4362313753)) (node (lf 14966989007) (lf 936823494653034504) (lf 14966989007) (lf 14966989007)) (lf 2023651) (lf 981870486713761816))) (node (node (node (lf 10000375941) (lf 7527046286976412385308) (lf 10000375941) (lf 10000375941)) (node (lf 7449468967) (lf 8634103163766457532500) (lf 7449468967) (lf 7449468967)) (node (lf 5973286937) (lf 1071961174986047510) (lf 5973286937) (lf 5973286937)) (lf 3211535)) (node (node (lf 1695903) (lf 128655075131446) (lf 1695903) (lf 1695903)) (node (lf 4362575901) (lf 1130525562596212762) (lf 4362575901) (lf 4362575901)) (node (lf 1004422578034032798) (lf 114361960824912) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3391835)) (node (node (lf 48929945346057) (lf 1053936877918748716) (lf 48929945346057) (lf 48929945346057)) (node (lf 118761216090248) (lf 630578719320277000) (lf 118761216090248) (lf 118761216090248)) (lf 7315742797) (lf 11543085063)) (node (node (lf 12013887651) (lf 954875276826345530) (lf 12013887651) (lf 12013887651)) (node (lf 1728595) (lf 666609717644263436) (lf 1728595) (lf 1728595)) (lf 8121147479) (lf 15704342552))) (node (node (node (lf 9740205138888510980100) (lf 1053928081825677340) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3959873587) (lf 138001461084168) (lf 3959873587) (lf 3959873587)) (node (lf 12765570287955624935450) (lf 792723701350400036) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3162407)) (node (node (lf 11879456905) (lf 14630469696) (lf 11879456905) (lf 11879456905)) (node (lf 1728707) (lf 1130500274902138922) (lf 1728707) (lf 1728707)) (lf 15772475619) (lf 3359091)) (node (node (lf 120407194820755) (lf 9150539918246993887276) (lf 120407194820755) (lf 120407194820755)) (node (lf 8634058124478226456714) (lf 855766401699463176) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7449960551) (lf 1053936880133685292)) (node (node (lf 10847144912192639614982) (lf 1053952271081603136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1744981) (lf 104463000731660) (lf 1744981) (lf 1744981)) (lf 1693419988264583256) (lf 116553870163992)))) (node (node (node (node (lf 548899) (lf 1035944469373550616) (lf 548899) (lf 548899)) (node (lf 8633859947400709554314) (lf 1117018059967332416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311441748119) (lf 104465953882132) (lf 119311441748119) (lf 119311441748119)) (lf 140754267504860)) (node (node (lf 81000834017446539126980612) (lf 8486421093999130017820) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107957927) (lf 1130494775867523092) (lf 101717107957927) (lf 101717107957927)) (node (lf 761933) (lf 104465954111536) (lf 761933) (lf 761933)) (lf 3473723)) (node (node (lf 83418980732527781374738436) (lf 126458065109076) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1026937276964864194) (lf 16845832296) (lf 1026937276964864194) (lf 1026937276964864194)) (lf 131407143526567) (lf 3383707)) (node (node (lf 778271) (lf 8486403093894271664182) (lf 778271) (lf 778271)) (node (lf 1695823) (lf 101164197134344) (lf 1695823) (lf 1695823)) (lf 130857723101360) (lf 1117010364392734806))) (node (node (node (lf 7158066364012550996100) (lf 112160655638556) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 9150639012831959007304) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973401673) (lf 855768601662275606) (lf 5973401673) (lf 5973401673)) (lf 3547567)) (node (node (lf 1187979) (lf 126455380754476) (lf 1187979) (lf 1187979)) (node (lf 9076653868811560468630) (lf 1130525562327777302) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 118759604551750) (lf 778327) (lf 778327)) (lf 3391821)) (node (node (lf 100615985488019) (lf 8412535047308448284716) (lf 100615985488019) (lf 100615985488019)) (node (lf 48933166964745) (lf 1130534361910591562) (lf 48933166964745) (lf 48933166964745)) (lf 13355938164705535475786) (lf 116557292929048)) (node (node (lf 532497) (lf 116553870213178) (lf 532497) (lf 532497)) (node (lf 16040845519) (lf 1071931485487415304) (lf 16040845519) (lf 16040845519)) (lf 2056403) (lf 1116978477548142616))) (node (node (node (lf 1220741) (lf 8633850931400998748188) (lf 1220741) (lf 1220741)) (node (lf 16040468655) (lf 8634112174264247173210) (lf 16040468655) (lf 16040468655)) (node (lf 136903762043093) (lf 7969930271034297679894) (lf 136903762043093) (lf 136903762043093)) (lf 3195157)) (node (node (lf 1140957193) (lf 13690830906) (lf 1140957193) (lf 1140957193)) (node (lf 12819284126) (lf 1130500274499485732) (lf 12819284126) (lf 12819284126)) (node (lf 778321) (lf 122058542219358) (lf 778321) (lf 778321)) (lf 3408225)) (node (node (lf 5972893705) (lf 7896107278036934131756) (lf 5972893705) (lf 5972893705)) (node (lf 99739700883462732043010058) (lf 5682263782215928414216) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7315497005) (lf 1105984)) (node (node (lf 11611185315) (lf 963886874261880890) (lf 11611185315) (lf 11611185315)) (node (lf 5704933395) (lf 693631313126834188) (lf 5704933395) (lf 5704933395)) (lf 974903) (lf 900814488306286616))) (node (node (node (lf 900799099506311300) (lf 954848888547180572) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12282388643) (lf 1130522262853320712) (lf 12282388643) (lf 12282388643)) (node (lf 121510733439131) (lf 855780697364103206) (lf 121510733439131) (lf 121510733439131)) (lf 3309863)) (node (node (lf 1204243) (lf 16643981376) (lf 1204243) (lf 1204243)) (node (lf 13758963907) (lf 1130514568553513002) (lf 13758963907) (lf 13758963907)) (lf 15772442787) (lf 3408249)) (node (node (lf 981870491076804746) (lf 9150566939844758159404) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 44535388921869) (lf 8191029983444245594120) (lf 44535388921869) (lf 44535388921869)) (lf 13503516619794991923246) (lf 126450682822667)) (node (node (lf 127005875364007) (lf 981896874993221696) (lf 127005875364007) (lf 127005875364007)) (node (lf 12544308438262711230484) (lf 1071933684510670860) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 140754200477912) (lf 116553870213144)))) (node (node (node (node (lf 1204357) (lf 1026938369496236056) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 8633995070778330677320) (lf 1417261) (lf 1417261)) (node (lf 135804653068439) (lf 999903580813770772) (lf 135804653068439) (lf 135804653068439)) (lf 25636552798)) (node (node (lf 95118293049477) (lf 8043744272225569259548) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802505339063) (lf 1130517865612050452) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832853205) (lf 972881984928546864) (lf 14832853205) (lf 14832853205)) (lf 3408193)) (node (node (lf 14295408787) (lf 126458199326806) (lf 14295408787) (lf 14295408787)) (node (lf 1026937276964814980) (lf 138002669486160) (lf 1026937276964814980) (lf 1026937276964814980)) (lf 130857387704486) (lf 3539327)) (node (node (lf 10671579287) (lf 8043699250522946633782) (lf 10671579287) (lf 10671579287)) (node (lf 7449747535) (lf 101164197412872) (lf 7449747535) (lf 7449747535)) (lf 958547) (lf 1117019160485757030))) (node (node (node (lf 2483101701) (lf 125354795368476) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 8634031101774372962380) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526426882073) (lf 855780696290361366) (lf 66526426882073) (lf 66526426882073)) (lf 3227913)) (node (node (lf 1695889) (lf 12214337590) (lf 1695889) (lf 1695889)) (node (lf 32439015923739) (lf 1130494776270176282) (lf 32439015923739) (lf 32439015923739)) (node (lf 6376087583) (lf 972891881070067792) (lf 6376087583) (lf 6376087583)) (lf 3342673)) (node (node (lf 963857191810515078) (lf 900814488306401324) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 57729796874249) (lf 138003608305758) (lf 57729796874249) (lf 57729796874249)) (lf 131407411765419) (lf 125353654517784)) (node (node (lf 2886000675) (lf 126450682822714) (lf 2886000675) (lf 2886000675)) (node (lf 5436448841) (lf 7969930263337716285448) (lf 5436448841) (lf 5436448841)) (lf 1728691) (lf 524312))) (node (node (node (lf 188423) (lf 8043600157037493141532) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 1130484879457419272) (lf 12819226791) (lf 12819226791)) (node (lf 119311374647496) (lf 1071939182069088278) (lf 119311374647496) (lf 119311374647496)) (lf 3227927)) (node (node (lf 139273) (lf 15301640250) (lf 139273) (lf 139273)) (node (lf 175926223011888) (lf 1130496976098770982) (lf 175926223011888) (lf 175926223011888)) (node (lf 6913040483) (lf 999917870841004102) (lf 6913040483) (lf 6913040483)) (lf 3375461)) (node (node (lf 50031738724379) (lf 8633977040986658373676) (lf 50031738724379) (lf 50031738724379)) (node (lf 120410416455883) (lf 666607516339306504) (lf 120410416455883) (lf 120410416455883)) (lf 15906726061) (lf 14362402902)) (node (node (lf 15369347237) (lf 1053962166686400570) (lf 15369347237) (lf 15369347237)) (node (lf 14295916739) (lf 747674508655378444) (lf 14295916739) (lf 14295916739)) (lf 16712130743) (lf 1053936877918584856))) (node (node (node (lf 106507) (lf 1035913683047809052) (lf 106507) (lf 106507)) (node (lf 12416491669) (lf 1130484879725854732) (lf 12416491669) (lf 12416491669)) (node (lf 120410684874907) (lf 104464745283622) (lf 120410684874907) (lf 120410684874907)) (lf 3309867)) (node (node (lf 10134659219) (lf 125357748158536) (lf 10134659219) (lf 10134659219)) (node (lf 15369609411) (lf 138001058758704) (lf 15369609411) (lf 15369609411)) (lf 107598678076773038304280612) (lf 3506553)) (node (node (lf 1946378253) (lf 8634112148975479734316) (lf 1946378253) (lf 1946378253)) (node (lf 12249124504285601153036) (lf 6493992579054663139336) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16040911055) (lf 981894678989979720)) (node (node (lf 1035927981531652230) (lf 963886874261880896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14832836821) (lf 828744804740546580) (lf 14832836821) (lf 14832836821)) (lf 140754200232120) (lf 136347495432216))))) (node (node (node (node (node (lf 155653) (lf 1117002666804314136) (lf 155653) (lf 155653)) (node (lf 58827831861283) (lf 1035945568885194816) (lf 58827831861283) (lf 58827831861283)) (node (lf 1761367) (lf 693635711173345300) (lf 1761367) (lf 1761367)) (lf 1711431637323710524)) (node (node (lf 1269899) (lf 7896107269240841109532) (lf 1269899) (lf 1269899)) (node (lf 12349374612) (lf 1130500272888872972) (lf 12349374612) (lf 12349374612)) (node (lf 9224371956382669815962) (lf 936839988938145830) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3309873)) (node (node (lf 12013723795) (lf 117661435084876) (lf 12013723795) (lf 12013723795)) (node (lf 15369674953) (lf 1130525564072607792) (lf 15369674953) (lf 15369674953)) (lf 15906676901) (lf 3391869)) (node (node (lf 120956816408724) (lf 918834384642457654) (lf 120956816408724) (lf 120956816408724)) (node (lf 14832738507) (lf 7674593206973476683784) (lf 14832738507) (lf 14832738507)) (lf 17248936145) (lf 981896874993221643))) (node (node (node (lf 1597575) (lf 1117019159478976536) (lf 1597575) (lf 1597575)) (node (lf 33538124849165) (lf 9150539933640156676168) (lf 33538124849165) (lf 33538124849165)) (node (lf 1108007568621101206) (lf 1071938082557181972) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 3219847)) (node (node (lf 7527046280383705464964) (lf 11543199788) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 100617327796375) (lf 1130496975025029142) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832738461) (lf 972874283515314224) (lf 14832738461) (lf 14832738461)) (lf 3227975)) (node (node (lf 954848892909928580) (lf 128658162139236) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 98531217821735768226848774) (lf 138004682752110) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 57731273498697) (lf 1138712)) (node (node (lf 14966841503) (lf 9150539923744552026166) (lf 14966841503) (lf 14966841503)) (node (lf 7449731143) (lf 999903580008464392) (lf 7449731143) (lf 7449731143)) (lf 679987) (lf 918820090991050776))) (node (node (node (lf 10000343173) (lf 774704901707366428) (lf 10000343173) (lf 10000343173)) (node (lf 7449485359) (lf 9150639015030982262860) (lf 7449485359) (lf 7449485359)) (node (lf 48933972287513) (lf 972881983183716374) (lf 48933972287513) (lf 48933972287513)) (lf 3244301)) (node (node (lf 1433735) (lf 119858981978166) (lf 1433735) (lf 1433735)) (node (lf 4094124077) (lf 137999044624410) (lf 4094124077) (lf 4094124077)) (node (lf 122610177982622) (lf 12751536198) (lf 122610177982622) (lf 122610177982622)) (lf 3490133)) (node (node (lf 48929945346069) (lf 918828887084367916) (lf 48929945346069) (lf 48929945346069)) (node (lf 14027399305) (lf 6051162634893771505672) (lf 14027399305) (lf 14027399305)) (lf 9224435015574619766954) (lf 981870489734168604)) (node (node (lf 11476983971) (lf 981894675969933370) (lf 11476983971) (lf 11476983971)) (node (lf 14027432081) (lf 999873891047030792) (lf 14027432081) (lf 14027432081)) (lf 2023543) (lf 14630469656))) (node (node (node (lf 1368199) (lf 954848888547131420) (lf 1368199) (lf 1368199)) (node (lf 11879702701) (lf 1130496974085505032) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 7969759141945038684196) (lf 1794139) (lf 1794139)) (lf 3195163)) (node (node (lf 9731940489) (lf 13690830912) (lf 9731940489) (lf 9731940489)) (node (lf 5570650179) (lf 1130522264866586662) (lf 5570650179) (lf 5570650179)) (node (lf 15772459235) (lf 999917871512141912) (lf 15772459235) (lf 15772459235)) (lf 3285391)) (node (node (lf 87421711769747) (lf 9150503889449974857772) (lf 87421711769747) (lf 87421711769747)) (node (lf 129207314768067) (lf 666607518621007880) (lf 129207314768067) (lf 129207314768067)) (lf 15906676909) (lf 16644137080)) (node (node (lf 56628540137507) (lf 963880277192015936) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698569923) (lf 792710507210866700) (lf 14698569923) (lf 14698569923)) (lf 2039929) (lf 1053942375476805656)))) (node (node (node (node (lf 548875) (lf 1117004865827602456) (lf 548875) (lf 548875)) (node (lf 129204227498147) (lf 1053962166686400576) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232641372183) (lf 765693307493105684) (lf 52232641372183) (lf 52232641372183)) (lf 2105581)) (node (node (lf 42334217805837) (lf 7822338307344378200092) (lf 42334217805837) (lf 42334217805837)) (node (lf 1396180759362289702) (lf 1130534357749841932) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6241869901) (lf 104465954062378) (lf 6241869901) (lf 6241869901)) (lf 3522871)) (node (node (lf 7748434236364146507923) (lf 117661971955796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 14295867525) (lf 16845832262) (lf 14295867525) (lf 14295867525)) (lf 61029942616103) (lf 3506557)) (node (node (lf 1302559) (lf 963870381587300406) (lf 1302559) (lf 1302559)) (node (lf 14027432077) (lf 828759097586614280) (lf 14027432077) (lf 14027432077)) (lf 17248690353) (lf 1035944471588290644))) (node (node (node (lf 1335443) (lf 10469457948) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 9150566955237920948296) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106603593) (lf 972858890352525332) (lf 48934106603593) (lf 48934106603593)) (lf 3318163)) (node (node (lf 385055) (lf 117659287601196) (lf 385055) (lf 385055)) (node (lf 9076653869361651925142) (lf 137998776188950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087631) (lf 122058542874718) (lf 6376087631) (lf 6376087631)) (lf 3457353)) (node (node (lf 84023517438318590189256710) (lf 136355146301546) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 57729796874311) (lf 138004682096710) (lf 57729796874311) (lf 57729796874311)) (lf 61030211084363) (lf 109960223064088)) (node (node (lf 237593) (lf 9150639002936354357302) (lf 237593) (lf 237593)) (node (lf 16040730831) (lf 972852292208869384) (lf 16040730831) (lf 16040730831)) (lf 2023635) (lf 1026906483658555416))) (node (node (node (lf 11074117765) (lf 8043555121041219354652) (lf 11074117765) (lf 11074117765)) (node (lf 11879702699) (lf 8412697199984778100822) (lf 11879702699) (lf 11879702699)) (node (lf 8120901657) (lf 936831191234428950) (lf 8120901657) (lf 8120901657)) (lf 3244303)) (node (node (lf 1695919) (lf 136351656640566) (lf 1695919) (lf 1695919)) (node (lf 4094009373) (lf 1130534358689366042) (lf 4094009373) (lf 4094009373)) (node (lf 6376104025) (lf 999917877283504216) (lf 6376104025) (lf 6376104025)) (lf 3440987)) (node (node (lf 1677893641) (lf 1116987273641459756) (lf 1677893641) (lf 1677893641)) (node (lf 1663051) (lf 7969624018563054534664) (lf 1663051) (lf 1663051)) (lf 7315742765) (lf 11543830572)) (node (node (lf 15235113123) (lf 963882476215304250) (lf 15235113123) (lf 15235113123)) (node (lf 5839167571) (lf 6493929530858903093260) (lf 5839167571) (lf 5839167571)) (lf 8121147447) (lf 16643981336))) (node (node (node (lf 9740205143287027277830) (lf 1116978477548388380) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1499315) (lf 137997836664840) (lf 1499315) (lf 1499315)) (node (lf 122610379350219) (lf 104464611344420) (lf 122610379350219) (lf 122610379350219)) (lf 3211559)) (node (node (lf 14026940553) (lf 15301640256) (lf 14026940553) (lf 14026940553)) (node (lf 1859779) (lf 138001058709546) (lf 1859779) (lf 1859779)) (lf 15504007363) (lf 3391859)) (node (node (lf 711654513434574986) (lf 9150548925446248644652) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8634058123378647646346) (lf 675614715594063880) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 61030076833871) (lf 1116987274916986924)) (node (node (lf 88859811120685952352403462) (lf 1117002666804314176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12544308438262711230546) (lf 909804095509413900) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1693419988130267224) (lf 136347495383064)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053958868151468056) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053937981860438154) (lf 1117019159478976576) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 135804653084887) (lf 101165002440724) (lf 135804653084887) (lf 135804653084887)) (lf 7986864223)) (node (node (lf 95118293082253) (lf 7896161312436369653788) (lf 95118293082253) (lf 95118293082253)) (node (lf 101717107957911) (lf 1130496974890811412) (lf 101717107957911) (lf 101717107957911)) (node (lf 761885) (lf 972878686393663536) (lf 761885) (lf 761885)) (lf 3522875)) (node (node (lf 10182981044251920580612) (lf 128657088397396) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 954875284611940484) (lf 138004682702958) (lf 954875284611940484) (lf 954875284611940484)) (lf 135805726941351) (lf 3408255)) (node (node (lf 2080595991) (lf 9150485880549023481910) (lf 2080595991) (lf 2080595991)) (node (lf 5436465227) (lf 909828288926007304) (lf 5436465227) (lf 5436465227)) (lf 1153052362329948336) (lf 1035947770123173978))) (node (node (node (lf 1089541) (lf 116558702215196) (lf 1089541) (lf 1089541)) (node (lf 792728653582860428) (lf 7896161338824648720460) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8120901719) (lf 855775198732140566) (lf 8120901719) (lf 8120901719)) (lf 3383707)) (node (node (lf 1187975) (lf 128654404042796) (lf 1187975) (lf 1187975)) (node (lf 16711622839) (lf 137998776467478) (lf 16711622839) (lf 16711622839)) (node (lf 778319) (lf 122058139484230) (lf 778319) (lf 778319)) (lf 3457357)) (node (node (lf 118209782145171) (lf 8633895976193365557292) (lf 118209782145171) (lf 118209782145171)) (node (lf 57729259986953) (lf 1130525566220091472) (lf 57729259986953) (lf 57729259986953)) (lf 13355938164705535475754) (lf 117656804573208)) (node (node (lf 1335331) (lf 117653516058682) (lf 1335331) (lf 1335331)) (node (lf 1071978771065200842) (lf 7674755336560062316552) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 2056371) (lf 11543085080))) (node (node (node (lf 1351813) (lf 819740897981153308) (lf 1351813) (lf 1351813)) (node (lf 11745452199) (lf 137998776573974) (lf 11745452199) (lf 11745452199)) (node (lf 136903762043081) (lf 936831192845123606) (lf 136903762043081) (lf 136903762043081)) (lf 3227925)) (node (node (lf 139277) (lf 14227767354) (lf 139277) (lf 139277)) (node (lf 12819218590) (lf 138001461313572) (lf 12819218590) (lf 12819218590)) (node (lf 729169) (lf 972888576092618822) (lf 729169) (lf 729169)) (lf 3440993)) (node (node (lf 1269787) (lf 8043681230626878980140) (lf 1269787) (lf 1269787)) (node (lf 99740291179273090748661770) (lf 6124985639985762959368) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1941739) (lf 1138752)) (node (node (lf 125905692565667) (lf 981902372551442490) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107619411) (lf 7969687071156861091852) (lf 6107619411) (lf 6107619411)) (lf 7986798679) (lf 918828887084204056))) (node (node (node (lf 109960357789828) (lf 963856087936139292) (lf 109960357789828) (lf 109960357789828)) (node (lf 12282388627) (lf 1130525561388253192) (lf 12282388627) (lf 12282388627)) (node (lf 121510733373595) (lf 104465954029606) (lf 121510733373595) (lf 121510733373595)) (lf 3195179)) (node (node (lf 1543675923) (lf 112163608428616) (lf 1543675923) (lf 1543675923)) (node (lf 14295834819) (lf 1130517867088445482) (lf 14295834819) (lf 14295834819)) (lf 8634112179769926238370) (lf 3424633)) (node (node (lf 981871590588432522) (lf 8486529189186280128556) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 51132458688525) (lf 675614717875765256) (lf 51132458688525) (lf 51132458688525)) (lf 16040943847) (lf 136348502523968)) (node (node (lf 819750800901554310) (lf 1035940071326974016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14564368595) (lf 936825695286984716) (lf 14564368595) (lf 14564368595)) (lf 140754200477880) (lf 117653516058648)))) (node (node (node (node (lf 1335429) (lf 1035945568885194776) (lf 1335429) (lf 1335429)) (node (lf 26941055131685) (lf 7896161336625625464904) (lf 26941055131685) (lf 26941055131685)) (node (lf 1108007568621101266) (lf 104463537602580) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 25636487262)) (node (node (lf 112710479093893) (lf 8486484144393913319452) (lf 112710479093893) (lf 112710479093893)) (node (lf 101717107859607) (lf 1130534358286712852) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 104465416650800) (lf 14832853197) (lf 14832853197)) (lf 3522881)) (node (node (lf 10537312389) (lf 128657222615126) (lf 10537312389) (lf 10537312389)) (node (lf 1026937276964864132) (lf 118760007442520) (lf 1026937276964864132) (lf 1026937276964864132)) (lf 135255434215590) (lf 9059893259)) (node (node (lf 12819095707) (lf 8486421108292781178934) (lf 12819095707) (lf 12819095707)) (node (lf 5302214727) (lf 1071957875511640072) (lf 5302214727) (lf 5302214727)) (lf 974947) (lf 10469212184))) (node (node (node (lf 1409392645) (lf 126454307012636) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693858444) (lf 9150539935839179931724) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5973385289) (lf 104465953898518) (lf 5973385289) (lf 5973385289)) (lf 3260681)) (node (node (lf 1302667) (lf 109963377180726) (lf 1302667) (lf 1302667)) (node (lf 1414163272303001642) (lf 1130496975293464602) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 122610245099727) (lf 114361558171728) (lf 122610245099727) (lf 122610245099727)) (lf 3375445)) (node (node (lf 963870385950048390) (lf 918828887084318764) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 57730333745161) (lf 1130534363252768862) (lf 57730333745161) (lf 57730333745161)) (lf 129207851638955) (lf 126452897726488)) (node (node (lf 11208532131) (lf 128649974513722) (lf 11208532131) (lf 11208532131)) (node (lf 12396576851988690042896) (lf 8191291192222633558024) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 1126035161941164210) (lf 13422362648))) (node (node (node (lf 319495) (lf 8486322014807327686684) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 1130485978969063432) (lf 16040452263) (lf 16040452263)) (node (lf 136354006221012) (lf 104465953931290) (lf 136354006221012) (lf 136354006221012)) (lf 3277079)) (node (node (lf 3288473609) (lf 15435874362) (lf 3288473609) (lf 3288473609)) (node (lf 1597507) (lf 1130500274633703462) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 118754235842630) (lf 7181475939) (lf 7181475939)) (lf 3391845)) (node (node (lf 50031738740763) (lf 9150485875051465343020) (lf 50031738740763) (lf 50031738740763)) (node (lf 120410282221763) (lf 7453151213295266594824) (lf 120410282221763) (lf 120410282221763)) (lf 1941733) (lf 15301927012)) (node (node (lf 15369281669) (lf 1117012562409111610) (lf 15369281669) (lf 15369281669)) (node (lf 14295916691) (lf 7969759128750899150860) (lf 14295916691) (lf 14295916691)) (lf 16577781975) (lf 1116987273641295896))) (node (node (node (lf 221195) (lf 1053928081825726492) (lf 221195) (lf 221195)) (node (lf 12349489316) (lf 1130485979237498892) (lf 12349489316) (lf 12349489316)) (node (lf 9224371956933029675210) (lf 972881984257458214) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3391789)) (node (node (lf 10403094675) (lf 126457259802696) (lf 10403094675) (lf 10403094675)) (node (lf 15369674947) (lf 138001461411888) (lf 15369674947) (lf 15369674947)) (lf 13134604255219359170596) (lf 3539321)) (node (node (lf 6241361947) (lf 9150620983040286703660) (lf 6241361947) (lf 6241361947)) (node (lf 12249124504285802504204) (lf 7969732104954111623176) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 16040911023) (lf 1035937874518523976)) (node (node (lf 8486322024707295297670) (lf 1026937269984591936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510599237781) (lf 855766402504769556) (lf 121510599237781) (lf 121510599237781)) (lf 2056427) (lf 954873077803057176))))) (node (node (node (node (node (lf 286725) (lf 954875276826345496) (lf 286725) (lf 286725)) (node (lf 90068884478223274941366282) (lf 1117010363385823296) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232775721031) (lf 7969687075554907602964) (lf 52232775721031) (lf 52232775721031)) (lf 2105595)) (node (node (lf 1400971) (lf 8043681221830785957916) (lf 1400971) (lf 1400971)) (node (lf 1499191) (lf 138001461116940) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 972868785957175334) (lf 1810525) (lf 1810525)) (lf 3359031)) (node (node (lf 14161207443) (lf 125358016593996) (lf 14161207443) (lf 14161207443)) (node (lf 14295834757) (lf 138000521297968) (lf 14295834757) (lf 14295834757)) (lf 129757741858980) (lf 3416479)) (node (node (lf 120956816408716) (lf 900819985864589366) (lf 120956816408716) (lf 120956816408716)) (node (lf 13758980237) (lf 7969741112153366380552) (lf 13758980237) (lf 13758980237)) (lf 17248936113) (lf 1026932874555457612))) (node (node (node (lf 1204363) (lf 1117021358502264856) (lf 1204363) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 8043744296414825070664) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1108007568553951382) (lf 909808495569223700) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3227907)) (node (node (lf 7527046286980775231620) (lf 11543248940) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105015642742935) (lf 1130500273559961622) (lf 105015642742935) (lf 105015642742935)) (node (lf 995415378645057692) (lf 12752191558) (lf 995415378645057692) (lf 995415378645057692)) (lf 3260743)) (node (node (lf 1237015) (lf 136354743648356) (lf 1237015) (lf 1237015)) (node (lf 98531217821735768159698950) (lf 138002265882694) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 66527500755017) (lf 100064618266648)) (node (node (lf 999903581552459926) (lf 8486529194683838267446) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 7449862223) (lf 104462732296200) (lf 7449862223) (lf 7449862223)) (lf 13651122103079349665842) (lf 954848888546885656))) (node (node (node (lf 11074084997) (lf 774704902110019612) (lf 11074084997) (lf 11074084997)) (node (lf 3154468903) (lf 8043744303011894837332) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865689) (lf 999903580947988502) (lf 66526426865689) (lf 66526426865689)) (lf 3326221)) (node (node (lf 1695879) (lf 125356540198966) (lf 1695879) (lf 1695879)) (node (lf 4094124061) (lf 1130514567479771162) (lf 4094124061) (lf 4094124061)) (node (lf 122610177917086) (lf 972891881472720976) (lf 122610177917086) (lf 122610177917086)) (lf 3539285)) (node (node (lf 1677910025) (lf 954857684640202796) (lf 1677910025) (lf 1677910025)) (node (lf 14564270217) (lf 6272523563778688778248) (lf 14564270217) (lf 14564270217)) (lf 1941613) (lf 1035913685262712860)) (node (node (lf 12013854883) (lf 1035937872303685690) (lf 12013854883) (lf 12013854883)) (node (lf 14027399313) (lf 666609715362562060) (lf 14027399313) (lf 14027399313)) (lf 991351) (lf 15301640216))) (node (node (node (lf 9739988966106397196292) (lf 963856087936090140) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11879686289) (lf 1130500272620437512) (lf 11879686289) (lf 11879686289)) (node (lf 52232909840411) (lf 765702103586127908) (lf 52232909840411) (lf 52232909840411)) (lf 3244315)) (node (node (lf 11879456909) (lf 14227767360) (lf 11879456909) (lf 11879456909)) (node (lf 6644392003) (lf 1130525563401519142) (lf 6644392003) (lf 6644392003)) (node (lf 15369789635) (lf 1071975465952804952) (lf 15369789635) (lf 15369789635)) (lf 3309935)) (node (node (lf 120407194837147) (lf 8412670155297269645356) (lf 120407194837147) (lf 120407194837147)) (node (lf 8043708269824413548682) (lf 6124994647185017716744) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 15906480301) (lf 900814492534374444)) (node (node (lf 10846928735012479320070) (lf 981894675969933376) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698569875) (lf 104465953816588) (lf 14698569875) (lf 14698569875)) (lf 13872496543863466164312) (lf 4295442456)))) (node (node (node (node (lf 286739) (lf 963886874261880856) (lf 286739) (lf 286739)) (node (lf 129204361715875) (lf 1117012562409111616) (lf 129204361715875) (lf 129204361715875)) (node (lf 103367511432038939215151126) (lf 855780696156143636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105565)) (node (node (lf 80999653353768227677749252) (lf 8043699236229295472668) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1396180759362289686) (lf 1130485979774369812) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 6241869853) (lf 972878685991010346) (lf 6241869853) (lf 6241869853)) (lf 3359035)) (node (node (lf 1220629) (lf 119860995244116) (lf 1220629) (lf 1220629)) (node (lf 15369609349) (lf 138002669437008) (lf 15369609349) (lf 15369609349)) (lf 57731273252903) (lf 3539325)) (node (node (lf 253979) (lf 981884780365217846) (lf 253979) (lf 253979)) (node (lf 14832738445) (lf 7969786148149640167432) (lf 14832738445) (lf 14832738445)) (lf 140753462198480) (lf 1117009264881107028))) (node (node (node (lf 1597587) (lf 10469507100) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 8634112164368642523208) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426882133) (lf 999880488116797460) (lf 66526426882133) (lf 66526426882133)) (lf 3449251)) (node (node (lf 647199) (lf 119858310889516) (lf 647199) (lf 647199)) (node (lf 9076626847213796245654) (lf 1130514567211335702) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778331) (lf 12752191592) (lf 778331) (lf 778331)) (lf 3195211)) (node (node (lf 84023517546408279848181766) (lf 819749694074175532) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 44535120453641) (lf 1130517869235929162) (lf 44535120453641) (lf 44535120453641)) (lf 61030076801099) (lf 109960491499544)) (node (node (lf 532509) (lf 109955995140154) (lf 532509) (lf 532509)) (node (lf 14966972619) (lf 999873890375745544) (lf 14966972619) (lf 14966972619)) (lf 2023603) (lf 1035913683047514136))) (node (node (node (lf 1155205) (lf 8412490002516081475612) (lf 1155205) (lf 1155205)) (node (lf 11879702695) (lf 8634058128869695373398) (lf 11879702695) (lf 11879702695)) (node (lf 66526426767385) (lf 972859988790263830) (lf 66526426767385) (lf 66526426767385)) (lf 3260687)) (node (node (lf 7600842271574581133446) (lf 524346) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 105015575691422) (lf 1130494776941264932) (lf 105015575691422) (lf 105015575691422)) (node (lf 778333) (lf 118760007336024) (lf 778333) (lf 778333)) (lf 3318163)) (node (node (lf 5972893717) (lf 7527172396562072010796) (lf 5972893717) (lf 5972893717)) (node (lf 58829979623499) (lf 630578721601978376) (lf 58829979623499) (lf 58829979623499)) (lf 7315693645) (lf 11543085067)) (node (node (lf 1351717) (lf 981896874993221690) (lf 1351717) (lf 1351717)) (node (lf 6107603027) (lf 675616914617319436) (lf 6107603027) (lf 6107603027)) (lf 974951) (lf 819749693805658136))) (node (node (node (lf 79174032212100) (lf 900805692213428252) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466531) (lf 1130514566271811592) (lf 1466531) (lf 1466531)) (node (lf 122610379350171) (lf 972867685371658276) (lf 122610379350171) (lf 122610379350171)) (lf 3227943)) (node (node (lf 14027202705) (lf 15435874368) (lf 14027202705) (lf 14027202705)) (node (lf 14161633475) (lf 138001461362730) (lf 14161633475) (lf 14161633475)) (lf 15504007331) (lf 3252619)) (node (node (lf 8043492070650799079562) (lf 8412697176895033917484) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8634058124478159274122) (lf 7674521149379438624776) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7449960527) (lf 112159514787904)) (node (node (lf 100617059360931) (lf 954875276826345536) (lf 100617059360931) (lf 100617059360931)) (node (lf 102762974726248130400632852) (lf 972854491232124940) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905775325369) (lf 109955995140120)))) (node (node (node (node (lf 1106053) (lf 1117009263874179096) (lf 1106053) (lf 1106053)) (node (lf 1053936882281627786) (lf 1117021358502264896) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 122610110881943) (lf 101165002719252) (lf 122610110881943) (lf 122610110881943)) (lf 210014640652382)) (node (node (lf 112710479126669) (lf 8043735265026314502172) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015777091751) (lf 138001058529300) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241820749) (lf 104465416372272) (lf 6241820749) (lf 6241820749)) (lf 3350935)) (node (node (lf 10537312403) (lf 136353669906516) (lf 10537312403) (lf 10537312403)) (node (lf 1026932878649868420) (lf 16845881414) (lf 1026932878649868420) (lf 1026932878649868420)) (lf 135255904018658) (lf 3441023)) (node (node (lf 6375596059) (lf 7822338321638029361206) (lf 6375596059) (lf 6375596059)) (node (lf 5436465223) (lf 936849886690279432) (lf 5436465223) (lf 5436465223)) (lf 140753461969072) (lf 1035947770391609434))) (node (node (node (lf 872488965) (lf 117658213859356) (lf 872488965) (lf 872488965)) (node (lf 1062946280693907620) (lf 8043735291414593568844) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5973401625) (lf 747680006213517334) (lf 5973401625) (lf 5973401625)) (lf 3178761)) (node (node (lf 1302673) (lf 136350985551916) (lf 1302673) (lf 1302673)) (node (lf 16644513974) (lf 1130534358420930582) (lf 16644513974) (lf 16644513974)) (node (lf 778271) (lf 12348883014) (lf 778271) (lf 778271)) (lf 3490125)) (node (node (lf 118209782210711) (lf 9150404810258172526636) (lf 118209782210711) (lf 118209782210711)) (node (lf 57730333810761) (lf 138002668781648) (lf 57730333810761) (lf 57730333810761)) (lf 131407411962059) (lf 119855827861528)) (node (node (lf 2617548835) (lf 119852807749690) (lf 2617548835) (lf 2617548835)) (node (lf 1712209) (lf 7969903241739952013320) (lf 1712209) (lf 1712209)) (lf 1859795) (lf 12214255640))) (node (node (node (lf 1105927) (lf 819740898383806492) (lf 1105927) (lf 1105927)) (node (lf 12819226795) (lf 16845881461) (lf 12819226795) (lf 12819226795)) (node (lf 136903762026697) (lf 8191327228716233981974) (lf 136903762026697) (lf 136903762026697)) (lf 3162391)) (node (node (lf 3288473613) (lf 14362001466) (lf 3288473613) (lf 3288473613)) (node (lf 105015575691422) (lf 1130525563267301412) (lf 105015575691422) (lf 105015575691422)) (node (lf 1585318752055656528) (lf 972891874627551302) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3490145)) (node (node (lf 32437539397651) (lf 8412616112101741101100) (lf 32437539397651) (lf 32437539397651)) (node (lf 99740291233317385855918090) (lf 828743704423596040) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 15906726117) (lf 13422878792)) (node (node (lf 15369281699) (lf 1117010363385823290) (lf 15369281699) (lf 15369281699)) (node (lf 14430150867) (lf 7969732107153134878732) (lf 14430150867) (lf 14430150867)) (lf 16712130791) (lf 954857684640038936))) (node (node (node (lf 109960827576452) (lf 981870486714056732) (lf 109960827576452) (lf 109960827576452)) (node (lf 12416606373) (lf 137997836943368) (lf 12416606373) (lf 12416606373)) (node (lf 122610245066955) (lf 101166210400294) (lf 122610245066955) (lf 122610245066955)) (lf 3244331)) (node (node (lf 1812111379) (lf 116561655005256) (lf 1812111379) (lf 1812111379)) (node (lf 15369576643) (lf 1130525563669954602) (lf 15369576643) (lf 15369576643)) (lf 1876069) (lf 3449251)) (node (node (lf 1286173) (lf 8634103141776224976940) (lf 1286173) (lf 1286173)) (node (lf 59928551710733) (lf 693629116385280008) (lf 59928551710733) (lf 59928551710733)) (lf 16040943823) (lf 954873081225707592)) (node (node (lf 1035923583015338118) (lf 1053954470104891456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311307530389) (lf 972854492306014220) (lf 119311307530389) (lf 119311307530389)) (lf 1153058410315055288) (lf 125351036977176)))) (node (node (node (node (lf 1597573) (lf 1117010363385823256) (lf 1597573) (lf 1597573)) (node (lf 26941055131661) (lf 8043735289215570313288) (lf 26941055131661) (lf 26941055131661)) (node (lf 999917878962176150) (lf 936830091722801172) (lf 999917878962176150) (lf 999917878962176150)) (lf 2105593)) (node (node (lf 112711552966797) (lf 8634103132980131954716) (lf 112711552966797) (lf 112711552966797)) (node (lf 135802102669479) (lf 1130488178931875862) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832853149) (lf 1071961176730878000) (lf 14832853149) (lf 14832853149)) (lf 3547567)) (node (node (lf 117108525670533) (lf 126458467762266) (lf 117108525670533) (lf 117108525670533)) (node (lf 56630687899719) (lf 138003206357080) (lf 56630687899719) (lf 56630687899719)) (lf 135255904018598) (lf 1105931)) (node (node (lf 14966579355) (lf 8043735279319965663286) (lf 14966579355) (lf 14966579355)) (node (lf 6375989323) (lf 104462732017672) (lf 6375989323) (lf 6375989323)) (lf 974931) (lf 774704900767711256))) (node (node (node (lf 2483134469) (lf 128653330300956) (lf 2483134469) (lf 2483134469)) (node (lf 1433647) (lf 8634040108973627719756) (lf 1433647) (lf 1433647)) (node (lf 8120901717) (lf 101165136658454) (lf 8120901717) (lf 8120901717)) (lf 3293449)) (node (node (lf 1433739) (lf 112162400469046) (lf 1433739) (lf 1433739)) (node (lf 1414163272303001626) (lf 1130500273828397082) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 122610245099679) (lf 999917876880851032) (lf 122610245099679) (lf 122610245099679)) (lf 3391829)) (node (node (lf 963870386419851398) (lf 954857684640153644) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12101532535098593321030) (lf 138004682096744) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 9224444023324234498250) (lf 126450682494987)) (node (node (lf 11476967587) (lf 136347495432250) (lf 11476967587) (lf 11476967587)) (node (lf 14027448525) (lf 936823496263729160) (lf 14027448525) (lf 14027448525)) (lf 991349) (lf 13690830872))) (node (node (node (lf 581639) (lf 85766202408988) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 1130488177992351752) (lf 16040583343) (lf 16040583343)) (node (lf 1117012018962530504) (lf 999903581216423962) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3293463)) (node (node (lf 5435957257) (lf 15704342586) (lf 5435957257) (lf 5435957257)) (node (lf 5033746499) (lf 138001461329958) (lf 5033746499) (lf 5033746499)) (node (lf 6778806339) (lf 122052770775110) (lf 6778806339) (lf 6778806339)) (lf 3424613)) (node (node (lf 50031738707987) (lf 7822338316140471222316) (lf 50031738707987) (lf 50031738707987)) (node (lf 129206375243971) (lf 7674512142180183867400) (lf 129206375243971) (lf 129206375243971)) (lf 1941709) (lf 15436144742)) (node (node (lf 1026915284114751620) (lf 1053968763756265530) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698602707) (lf 765688909446594572) (lf 14698602707) (lf 14698602707)) (lf 16577781943) (lf 100059853537304))) (node (node (node (lf 352267) (lf 1116978477548437532) (lf 352267) (lf 352267)) (node (lf 12349489300) (lf 1130488178260787212) (lf 12349489300) (lf 12349489300)) (node (lf 9224371956933029675162) (lf 104464745562150) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3457325)) (node (node (lf 12013707411) (lf 128656283091016) (lf 12013707411) (lf 12013707411)) (node (lf 14295867593) (lf 138000521019440) (lf 14295867593) (lf 14295867593)) (lf 13134604257418382426148) (lf 3187075)) (node (node (lf 1946329101) (lf 9150638997438796218412) (lf 1946329101) (lf 1946329101)) (node (lf 14027432139) (lf 738665112659066888) (lf 14027432139) (lf 14027432139)) (lf 1076488969238724782) (lf 1053952273028038728)) (node (node (lf 1400875) (lf 1035944469373550656) (lf 1400875) (lf 1400875)) (node (lf 14564368533) (lf 675621312663830548) (lf 14564368533) (lf 14564368533)) (lf 2056411) (lf 963880277192015896))))) (node (node (node (node (node (lf 548869) (lf 963882476215304216) (lf 548869) (lf 548869)) (node (lf 96218878664867) (lf 1026940568519524416) (lf 96218878664867) (lf 96218878664867)) (node (lf 52232775720983) (lf 747678906701889556) (lf 52232775720983) (lf 52232775720983)) (lf 2056429)) (node (node (lf 1663115) (lf 8412616103305648078876) (lf 1663115) (lf 1663115)) (node (lf 30239992635415) (lf 137998105100300) (lf 30239992635415) (lf 30239992635415)) (node (lf 761947) (lf 7969786166841337839658) (lf 761947) (lf 761947)) (lf 3408183)) (node (node (lf 12013756563) (lf 126457528238156) (lf 12013756563) (lf 12013756563)) (node (lf 15369576581) (lf 1130534360165761072) (lf 15369576581) (lf 15369576581)) (lf 1892455) (lf 3441021)) (node (node (lf 990878240020267148) (lf 918834384642506806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14832771277) (lf 8781397851398063046664) (lf 14832771277) (lf 14832771277)) (lf 16040730801) (lf 1053954472319729740))) (node (node (node (lf 1335435) (lf 94568469331996) (lf 1335435) (lf 1335435)) (node (lf 90673421238057828838834188) (lf 9150548940839411433544) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1777753) (lf 7969930269934786052116) (lf 1777753) (lf 1777753)) (lf 3252619)) (node (node (lf 253969) (lf 109962706092076) (lf 253969) (lf 253969)) (node (lf 7010591510958326464662) (lf 138001058545686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 114361961480272) (lf 1826911) (lf 1826911)) (lf 3293511)) (node (node (lf 47832447000599) (lf 128658296356966) (lf 47832447000599) (lf 47832447000599)) (node (lf 1646665) (lf 138002668585030) (lf 1646665) (lf 1646665)) (lf 66527500738633) (lf 9060171800)) (node (node (lf 532511) (lf 8634103147273783115830) (lf 532511) (lf 532511)) (node (lf 14027448523) (lf 1071961174046523400) (lf 14027448523) (lf 14027448523)) (lf 2056439) (lf 963856087935844376))) (node (node (node (lf 1122437) (lf 7379472334386467536924) (lf 1122437) (lf 1122437)) (node (lf 7449468971) (lf 9150548947436481200212) (lf 7449468971) (lf 7449468971)) (node (lf 8120901705) (lf 104463671820310) (lf 8120901705) (lf 8120901705)) (lf 3162383)) (node (node (lf 1433759) (lf 126456051843126) (lf 1433759) (lf 1433759)) (node (lf 4362575917) (lf 1130517866014703642) (lf 4362575917) (lf 4362575917)) (node (lf 122609909481630) (lf 999913479236993104) (lf 122609909481630) (lf 122609909481630)) (lf 3490135)) (node (node (lf 5972893719) (lf 1026915279751872556) (lf 5972893719) (lf 5972893719)) (node (lf 119311039013001) (lf 6493884492663606050824) (lf 119311039013001) (lf 119311039013001)) (lf 7315742821) (lf 1116978478555529244)) (node (node (lf 15235080355) (lf 1117002666804314170) (lf 15235080355) (lf 15235080355)) (node (lf 941365585509941392) (lf 7969660049559096819724) (lf 941365585509941392) (lf 941365585509941392)) (lf 8121147495) (lf 15435874328))) (node (node (node (lf 79791760533807327459983364) (lf 981870486714007580) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318457409680) (lf 138001058430984) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765570287955625000986) (lf 7969786163542802956324) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3195173)) (node (node (lf 14026940557) (lf 14362001472) (lf 14026940557) (lf 14026940557)) (node (lf 1663171) (lf 1130534359494672422) (lf 1663171) (lf 1663171)) (lf 15369789603) (lf 3482023)) (node (node (lf 120407060603027) (lf 8634031084182186917932) (lf 120407060603027) (lf 120407060603027)) (node (lf 8634004080183119200394) (lf 828744803935240200) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1957999) (lf 1026915282369413164)) (node (node (lf 10847144907794593103878) (lf 1035937872303685696) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8043744303020015894674) (lf 972878683977744396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1693419988264583272) (lf 109955995090968)))) (node (node (node (node (lf 548883) (lf 1026937269984591896) (lf 548883) (lf 548883)) (node (lf 783720904639398026) (lf 1053967664244621376) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 122610110882003) (lf 792714905257377812) (lf 122610110882003) (lf 122610110882003)) (lf 1941725)) (node (node (lf 81000833945388945089052676) (lf 8412634117704157593628) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11437512780695877238806) (lf 1130488178797658132) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 761941) (lf 972870984980430890) (lf 761941) (lf 761941)) (lf 3391803)) (node (node (lf 10182728842672787832836) (lf 125358553464916) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 15369674885) (lf 138003608961118) (lf 15369674885) (lf 15369674885)) (lf 61029808136231) (lf 3359103)) (node (node (lf 253975) (lf 1116992771199598646) (lf 253975) (lf 253975)) (node (lf 8707854109071898132620) (lf 104465953783816) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 140753462198448) (lf 981902375571374166))) (node (node (node (lf 1597603) (lf 109961632350236) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 9150620998433449492552) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106603545) (lf 1071938082557460500) (lf 48934106603545) (lf 48934106603545)) (lf 3514795)) (node (node (lf 81605370723245044590002182) (lf 125355869110316) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076653869361651826838) (lf 1130517865746268182) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6376054863) (lf 114361557975110) (lf 6376054863) (lf 6376054863)) (lf 3293515)) (node (node (lf 84023517546408279781031942) (lf 819749694476828716) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 57730333745223) (lf 1130525565817438282) (lf 57730333745223) (lf 57730333745223)) (lf 61030076604459) (lf 112159246352408)) (node (node (lf 532505) (lf 112155286831162) (lf 532505) (lf 532505)) (node (lf 16040714443) (lf 74773770584072) (lf 16040714443) (lf 16040714443)) (lf 2056419) (lf 1053928081825431576))) (node (node (node (lf 11074183301) (lf 8486276978811053899804) (lf 11074183301) (lf 11074183301)) (node (lf 12819243183) (lf 9150566962934502342742) (lf 12819243183) (lf 12819243183)) (node (lf 119311441764553) (lf 82470351978518) (lf 119311441764553) (lf 119311441764553)) (lf 3293455)) (node (node (lf 1187857) (lf 13422362682) (lf 1187857) (lf 1187857)) (node (lf 12819284142) (lf 1130496975964553252) (lf 12819284142) (lf 12819284142)) (node (lf 778329) (lf 1071975471321563224) (lf 778329) (lf 778329)) (lf 3375457)) (node (node (lf 48929945329673) (lf 7822320301741961707564) (lf 48929945329673) (lf 48929945329673)) (node (lf 58829979639883) (lf 5534689829625983565832) (lf 58829979639883) (lf 58829979639883)) (lf 7315693613) (lf 11543863340)) (node (node (lf 1315075282931302404) (lf 1035940071326974010) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 5704933443) (lf 675616916899020812) (lf 5704933443) (lf 5704933443)) (lf 974935) (lf 94562295316504))) (node (node (node (lf 900799099506311300) (lf 918820090991345692) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1466515) (lf 1130517864806744072) (lf 1466515) (lf 1466515)) (node (lf 121510733439179) (lf 90166933372964) (lf 121510733439179) (lf 121510733439179)) (lf 3260711)) (node (node (lf 936845489248239752) (lf 15704342592) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 15235375299) (lf 138000118366250) (lf 15235375299) (lf 15235375299)) (lf 15772442819) (lf 3375481)) (node (node (lf 981871590655615114) (lf 8486484153190006341676) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1679437) (lf 7969669054559328321544) (lf 1679437) (lf 1679437)) (lf 7449960495) (lf 117656804573248)) (node (node (lf 127005875298467) (lf 963882476215304256) (lf 127005875298467) (lf 127005875298467)) (node (lf 12544308438262509879316) (lf 76972793839628) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 141303956054201) (lf 112155286831128)))) (node (node (node (node (lf 1138821) (lf 981902372551442456) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 7822338331533634011208) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 135804250415255) (lf 972881983049498644) (lf 135804250415255) (lf 135804250415255)) (lf 25636552814)) (node (node (lf 112711552868493) (lf 9150539909450900865052) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015777091735) (lf 138001461182484) (lf 105015777091735) (lf 105015777091735)) (node (lf 6241755165) (lf 936853187909517360) (lf 6241755165) (lf 6241755165)) (lf 3375425)) (node (node (lf 117108525670547) (lf 119861129461846) (lf 117108525670547) (lf 117108525670547)) (node (lf 1026937276696379524) (lf 138002266832970) (lf 1026937276696379524) (lf 1026937276696379524)) (lf 1108016365720846502) (lf 3506559)) (node (node (lf 6375596055) (lf 7896125297933001785398) (lf 6375596055) (lf 6375596055)) (node (lf 6376005711) (lf 972878683709308936) (lf 6376005711) (lf 6376005711)) (lf 140753327751344) (lf 1035953267681312868))) (node (node (node (lf 1409359877) (lf 119857237147676) (lf 1409359877) (lf 1409359877)) (node (lf 1062946280693907596) (lf 8486457149184428113996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48934106505241) (lf 747680008495218710) (lf 48934106505241) (lf 48934106505241)) (lf 3211529)) (node (node (lf 1433745) (lf 12214288438) (lf 1433745) (lf 1433745)) (node (lf 33539064422427) (lf 1130493676758532122) (lf 33539064422427) (lf 33539064422427)) (node (lf 6376087639) (lf 972888582535184458) (lf 6376087639) (lf 6376087639)) (lf 3178833)) (node (node (lf 819742003734659206) (lf 94562295431212) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 48933703852041) (lf 1130534362850115672) (lf 48933703852041) (lf 48933703852041)) (lf 131407411962027) (lf 125353386082328)) (node (node (lf 2885984291) (lf 125351036977210) (lf 2885984291) (lf 2885984291)) (node (lf 5436465225) (lf 909801898499457032) (lf 5436465225) (lf 5436465225)) (lf 1859763) (lf 475160))) (node (node (node (lf 73735) (lf 7896026204447548293148) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 1130480481410842632) (lf 16040452267) (lf 16040452267)) (node (lf 1117012018962530504) (lf 972859989864153110) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3211543)) (node (node (lf 5435957261) (lf 14630469690) (lf 5435957261) (lf 5435957261)) (node (lf 105015575691422) (lf 1130534359360454692) (lf 105015575691422) (lf 105015575691422)) (node (lf 1859683) (lf 114356189265990) (lf 1859683) (lf 1859683)) (lf 3514795)) (node (node (lf 50029725442067) (lf 8486403088396713525292) (lf 50029725442067) (lf 50029725442067)) (node (lf 99740291233317385788735498) (lf 855765302187819016) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 15906726093) (lf 14228185172)) (node (node (lf 11611185285) (lf 1035947767908483130) (lf 11611185285) (lf 11611185285)) (node (lf 14698586323) (lf 738667311682322444) (lf 14698586323) (lf 14698586323)) (lf 16712130775) (lf 1026915279751708696))) (node (node (node (lf 1138699) (lf 1026906483658850332) (lf 1138699) (lf 1138699)) (node (lf 12416606357) (lf 1130534357481406472) (lf 12416606357) (lf 12416606357)) (node (lf 122610245001371) (lf 972878685722574886) (lf 122610245001371) (lf 122610245001371)) (lf 3260715)) (node (node (lf 1812127763) (lf 117661166649416) (lf 1812127763) (lf 1812127763)) (node (lf 14295867587) (lf 1130534359763107882) (lf 14295867587) (lf 14295867587)) (lf 13134604257418583777378) (lf 3473785)) (node (node (lf 1946378261) (lf 9150611975841031946284) (lf 1946378261) (lf 1946378261)) (node (lf 12249124504285802504266) (lf 6272631650169745866760) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 16040943791) (lf 963880280480464968)) (node (node (lf 1035927981061849222) (lf 1117004865827602496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14295916693) (lf 6124994653782087483412) (lf 14295916693) (lf 14295916693)) (lf 136905708208312) (lf 128649974513688)))) (node (node (node (node (lf 1204359) (lf 1117012562409111576) (lf 1204359) (lf 1204359)) (node (lf 24741897609229) (lf 8486457146985404858440) (lf 24741897609229) (lf 24741897609229)) (node (lf 9076798002144061571222) (lf 972858889278636052) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3187075)) (node (node (lf 6346382602072256233604) (lf 8634112140179386712092) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135802102669463) (lf 1130493676490096662) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832804045) (lf 936845484885590064) (lf 14832804045) (lf 14832804045)) (lf 3162439)) (node (node (lf 14295474325) (lf 128657491050586) (lf 14295474325) (lf 14295474325)) (node (lf 98530627489893313900199942) (lf 138003609010270) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1108016365720846502) (lf 85770966892568)) (node (node (lf 12819095703) (lf 8412670160794827784246) (lf 12819095703) (lf 12819095703)) (node (lf 7449731147) (lf 936853185225162760) (lf 7449731147) (lf 7449731147)) (lf 974899) (lf 85765799510040))) (node (node (node (lf 2483200005) (lf 136349911810076) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 9150566957436944203852) (lf 3288719403) (lf 3288719403)) (node (lf 5973385241) (lf 972878684648833046) (lf 5973385241) (lf 5973385241)) (lf 3178765)) (node (node (lf 1695883) (lf 116560447045686) (lf 1695883) (lf 1695883)) (node (lf 1414163272302936090) (lf 138001058578458) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 122610177982670) (lf 118759604682840) (lf 122610177982670) (lf 122610177982670)) (lf 3424597)) (node (node (lf 1677910037) (lf 1116987273641410604) (lf 1677910037) (lf 1677910037)) (node (lf 12101532535098593320968) (lf 5534653800828964536328) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 9224444023324234498218) (lf 136348502523928)) (node (node (lf 12013838499) (lf 954873077803057210) (lf 12013838499) (lf 12013838499)) (node (lf 14027448521) (lf 8191327221019652587528) (lf 14027448521) (lf 14027448521)) (lf 958565) (lf 14227767320))) (node (node (node (lf 1122439) (lf 900805692213379100) (lf 1122439) (lf 1122439)) (node (lf 1450033) (lf 1130493675550572552) (lf 1450033) (lf 1450033)) (node (lf 136354006221000) (lf 936833390257684506) (lf 136354006221000) (lf 136354006221000)) (lf 3326231)) (node (node (lf 401425) (lf 16643981370) (lf 401425) (lf 401425)) (node (lf 5570617411) (lf 137999849930790) (lf 5570617411) (lf 5570617411)) (node (lf 7181492323) (lf 972888577166475338) (lf 7181492323) (lf 7181492323)) (lf 3391851)) (node (node (lf 85231410240267290920763402) (lf 8412634126500250615852) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 129207314784459) (lf 7969660047360073564168) (lf 129207314784459) (lf 129207314784459)) (lf 1941677) (lf 15435874315)) (node (node (lf 1368103) (lf 918844280247222336) (lf 1368103) (lf 1368103)) (node (lf 14430134467) (lf 792710504929165324) (lf 14430134467) (lf 14430134467)) (lf 16577650871) (lf 900819985864507416))) (node (node (node (lf 614411) (lf 7527172387765978988572) (lf 614411) (lf 614411)) (node (lf 101167016476820) (lf 1130494775330652172) (lf 101167016476820) (lf 101167016476820)) (node (lf 9224371956933029609626) (lf 936839987327451174) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178801)) (node (node (lf 14161191059) (lf 136352864600136) (lf 14161191059) (lf 14161191059)) (node (lf 15369609417) (lf 1130514568956166192) (lf 15369609417) (lf 15369609417)) (lf 13134604257418583777316) (lf 3219847)) (node (node (lf 86322065875085) (lf 100059853570102) (lf 86322065875085) (lf 86322065875085)) (node (lf 121510062301387) (lf 828753600028393480) (lf 121510062301387) (lf 121510062301387)) (lf 16040960209) (lf 1117002667811340360)) (node (node (lf 58827831877675) (lf 1117009263874179136) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832803989) (lf 7969669061156398088212) (lf 14832803989) (lf 14832803989)) (lf 892989) (lf 981894675969933336))))))
set_option maxRecDepth 524288 in
private def p24705 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9542fd86230102085c0108b3d072235a406681a3167525b6120805b015e192c31382cf0cda0a140f242d18c46080c117823115ee2c1c03e823f05a2062c0d1819f16762ad46b4805901be02bc32586270cda25b45738d8b9aea360614282ce95370964169496d80c609640dd896d03e52a2e12c82ac85a30b4c06182d1151629da168c2d304b22b9c1678623040608c4583822f15ee06e411f82851b020b42545c62300962cf403646238c4602ec6ce46239516080c6cc80d3049e01e43038d9b15ee08e46c98d9d0182068c0cf819b16762ad456581790c46051409f8a9a8c4703dc02c8d691af2362c057824515ce07cc14281290cae188c33184ad02c136761018d911b312a6e54d8a77009e34c26c9c2031b32093c1698a8b040600ac6c48acb02f2366c57b8607047206ec573824500b600bc0698d7900f217f42fd80c90346067c1b68b3b156a2cc46b480f708ca364a6cdca8b040636640698d79049e01e410c85fd0bf608ac10b8ad7005600bc01e8d89159605e4046863f0c3e198416980c90346067c1b68b3b156a2cc407b846502c1366630385fb046e08ec04282551b2d2cf605a8b3c9b2f06f410b4d958dfa1a7a6c9c161015e198c37f86489b23093c169420384062c4a6c5c0f700b2362a6c7c5fd02df020c0b74d678b66169c0308063055a359a6c6c0f7015e362e324864b0c46189c331865902c212a40954d89833635126c1c0f9026d360602d81e50cd2187c31a80db1af236040a2800300c9360602d8145025207946bfc65b0dc619ba6b6c12900ca348632a86fd0c69080e10180c31a41080e101874b15ee182416980b50176066c1338b070436087456b8a8b04f2012c0c1809e9a430b3c14b8ab504061d2c57b85fb016e093c583821b043a2b5c545827900962a6c0368a7702821edc0ff87c88e9b1bfc328474b8bf61d260428d808c670e041b44531810e3482150c62b0ce1080e2fe85b10b4e22b46bf820303462cec25b84251155080e2fd88b311461d3c6c18af70402080c31982a10a8e136c3a4874b0e9a17f44568d6d059e0b4c14280b704b2093c5738b0703ca19b4313864b0a6202bc06a80db151629dc36fc04100d914c66b4834f0c3614c438987050dbd361e14b81369b0b19c4057862b0c9d35ce2fe8d729b0717ec6c0c255042535fe5898d7d852e0b3a6bdc3451ac135b60c58d6d05a535e60c585fd031a063c5658ab51aef020c6b94d75837207926b6c18b0bfa02f40658d751ad90b461688ab49aeb17f40cb8195156a2b2c6b9c10102e535c6057867f1adf1bf43234d6d898a2cea6b5c049013d35a61d08b2a9acf030406182d68c6718cc1674d65816a02dc16b4d63837607ca6b0c05f00e518ce31986050b4e357e15985f29abb018c12c81bb03e92cf605b82d2966f171430b8cf10bc918ce59b84270c0e18142fe85fb0b5e141445a8b3d0b1a0ed41a084c312a6256459885c5069a185c4a6870f061218cc4a786cf091212b426a4b3d8c0e18142c680531aba2cf41998b2a9abb343453b4d5b808e343259bc2d1166d35162fe8cf5810605ca59bcb370b62169c55a84211156102459549778b8a33d24b6c29516250b4614b8b12854317f44b684ad1676068c15080cb09890b3e16880c7059d1a2e2fd825d0afa032416942a183460a8416b46318c621a2a3ebc1c5038e16ea317c62f0df10a8615089770bd2112c3eb45e98b7a35142f44d4f8b8e14942f24d45894e350e37786330e1e25ce2e286188beb350c34642a1854217d24aac26b04f917d60d18d4f05a50a8615085d90c3a0acc2fa42a1894e0a844b9826b1a8a255435d86330e1e173430c495588a2259424785c1084e0fc2150c5d912aa16dc150851a92ab103c2ec81a3094e25542dd85fd098a34f606582d292ab11444b2848f08a625543eb84271ab6186c38786330d9e13540d583b9109a257c30e855d1a79356e2ec85670c3a17cc14a851c9ab318742f84d45821a35122f4c5c50bd1355e1ea84511aa135562e886189aa70f542508d51823e1002342c7110d09353e06584c69a9b135435e87050da1352e2de85e89a93126c3084d478aba18426a2c2b304f91afe37a86be9a871c44377462d8c5a1a241464d418b7600ac01684f29a7f072c12b82109a7b16bc6814d3b84aa083a69cc4d50de61bd43694d378ba20a2a69ac5c108560f2c1f54d33803200b41894d3180be03a40364d2f9a5e2ee41958baa9a5f0cd45de832f175134b613086690dfa19fa695c0b50172131219ac33506522eba694c6a51a4f1b8c32d4d25817e03140184d238c061b7437a8706838306fc0e085ba9a430eb41b64d1f8bae12fa68ec58d0b2e094468dc3b10199346607f83e6883f16a42da841e9a2f17542fb4d1580be01b2689c34500dd344602f80e900e1108e21185ab0839342e536846514e5130e04382e71a1512fe26180c9097d343e1d484c49a1b017c075834300dd342e1be83a706c9342630182d90e061c1434c4d0783b607540184d058b96112c2f44d0389461842680c7110e0133fe12b821299fb070c1074cfb8de21b6e38286da844b089433ec6030cfa1b9c3844cf98b72046c13e4cf7890e119a67ac5e719e7185c678c6ef19df1c443874ced8b6a16ac28d851504b607ca675c5bd0b9617a2674c3d907b600c2673c26905820aea2f2c5bd0bc9) (q (ReplayFast.packedGroup 6 0x38ae12281b900fa17ec326866f015e07ac283856b0afa35a459d4d979b661992568c5fb15a22ba40428d969c5309442be4e23837a388a354c0610342105409c46958d2a1aa2116c0810bf608b4109465184a21632087c03700ae03640bb80670ca2043a713c0851c1d389607282669c4717ec042822b042936860dd8da09c43189c3214e1f81ee04a2701c0631c0538760cd8d909c0316f47004e1b8af238662d785a70a29385e16082d89c2b092c10b4e0f8bf6383a709c7130d1f1c143474df7895a186235cc05f1bed191635c86950c893846072823104cd373604080e504623732707c1c304a6085a314c6cd0c51383612681f29c17179c704c6030de21c143814d6f815e35bc0334e07803201040c481709c0b02d40608d9a8c5f18bc3614e03849a358a700c5c50bcd37fe38986c98e0a1b22379c6f50de537f65608dfb96262aa2363c6c70dae1c5a6fcc5fb1bf206bc3e446bd8e0a1af26fcc5fb11dd37de0748d9a9beb0db458b4df3842e2bb26f8c5cf096218626f7c0830bf60854109802b018e3512589c199162505fe04185fd02fd37b604185fd006a00dc5428a9702ff03ec0bf81709bd709a415e4de98716028a6bcc02b0032077414046518ca21bfc31b407384be16bc2d3807304062a5428b8d789bc32aec2978ac49a17342c52e44b982b612e4564407384ba01cc1694dc992e212dc4b5407380e617f42d385b1033e068c2128b0f1b8f22b425b88aa9b1708fc1208ad89b0f0ec42624d2d808622ca53cc25d069f066c169407384be0d3c039825d0f6634b453c819b1b120b5c5898019052a22cc550814514c129e62fe88ad114618240c1882702b229e46c380e31b8d34b61a7825f00e61ecc2fe88ad114609743048d6b1a5a010c0248d87030a05644134d2d8bfa22b4451834f04be01cc12e87b31ad622cc6c381591a5a209a6c3cab914ba0a540a282d7033e2a726b5c0fb1b1134b612f834f00e604343d985fd115a159c2d3811f1152170424483cd1a5a0fb436186d70e2e12b430d4d2d884e11146ac88b4951f02d405d8d6a94f32a3c53c817714f92a3e0be8179151d0d3e1a7825f12db011c459c05f0c0a181c03680eb0b2d0d3e6f08d8b0e96037c1a780191b1236ac56788b2869f0d3c4b68acf80c2067c6c3496d8e960d3c6c48dab1b16037c6f088b39166298c55181450f6522ce12e824100b617ec0dc896d072215f42838d2d1b6d0d3e6c5825d01be378412081df00b61d2c2fe85b30bf616c4012802d1bd202d4064819f034615f41b685071bd6066c04f8dab021609e456785fd0bf622b44598d71069e37226f5c5b30b62058c08a810a9bd3362c6f3c25d05a537866c5825d03160b4a6efc18f1559376e0c7818d1539368e0c5818d031e2aec5898aa29b17097c6ee4ae380b6090c6c54a91810a09542fd8217036625b21c0c5fd0bf60da41c0836f0c7300d404746278dda18e203bc05b1bb501ce6be8a9500ee189c550818f00e501de2fd807700f601f455c8ad90336368a313c0cf01b6298402f8de080e72a54550805904062b7c12180af0c96189c32c8ddf028a04fc0a38a6115222b8c02f8043068a01ca6efcddf00b217f40958403097e12c45724de581c601b256fc3a315bd378e02c80af1b6a04ba6f0c0db01aa298436f8a7e9bbf03c407b8dde8d1b1c443464ddf9b122ae21c0c5fd0bf6021c1b48a8707022c9a340c6730d0209826eec6070c0a163a6edc03700c93766570850f1649375e37f86409ae335c41304d75850a35d26eacab91ba7143c5614d018b4a180c68086e89ba31c3c30c4dcf8b7a25cc387c6031a021c3a6e6c04b013d372e02d8db69b932b845368db701b634b26e3c0810082027a037c06100de371630480410086061a319c3a70c6518ae1cf83a31649187e33486710c3e18ac31a86a71b59370e32580ae9b8302bc323864b0c3e189c31a86a31b5b36b40344dbf8dda1a8a6dec6710d9a1a9a6ddc05b00ba2b7a6dccd7d161d36de0dc81e68c6702042fe85fb0c6536c616e840b0649368e6a282551b3f00ac10b4d9d84aa085a6b9c52f05ba11941ab4b13810635ca54acb131b321d2c3118aeb0406188c12c806300fa367416782d3050a0a9405a818b0346066c5538da31b6204fc03680431529000e032800302511a0637f86809b3b188c57c4d9b808601b2567c609030a17f45408acf15762bc457a822102f211944254b1384b2018c6ce81bb1b3e367412c82031b362a6c0c581a3033e066c1678285162536ce3768658962702045898af91b66012c031806c9b47090c5538abf00b203dc06f81291b4636d632c86ed0c9536ce6d58aa71b63299c02c824301b62afc6d1814501ee193469381289b5f064c0ca8ab09b5b001c1904dab80f601f455d4da98dfa19526c6c0591b19369e0328da5815e35be6b786349b472a9c5878059074a02ba6d0c25900c6367e14a81f29b3b16cc167829504f5366e05a82d29b2707fc2b488da9af317ec459856911612c4e2fd81c3042d080e1018b130c470a5416742039af2080a168c25505a5080e57382d1160e093c6c982d30406188c1168af7048a01f402d81a3167635a46c5c0af0c96189c3368d8a9b27188c59e80d914ee010468a42d185a22b5c57381b50c46020410186070bf6097c11a8255042e00ac6c48acb00f6364c06f896c9b27) (ReplayFast.packedGroup 6 0x190614d8d628c7338b457646139ae22bb410d8ad28703000c3118003033e389c1678285070208fc57543818152000c7138dab0316015c05786470c961bf437686350d4619646b681451c3e2afa1aacb210c462c420bfcdab157606e456840038192031c2fd80030afa16bc2d3851a8007000c0cf817f056f2c8c1248adc82ff000c0cf8b230006067c3268b1f01b2000c15b817f06aa0e940c5805700f602bc32386fd0cfe067c06380bb0bf62bb457d8213043209821aac003033e02a4560417f8006067c054817f15810ade1d280d90152032405d85fd0bf60adc6fc8ab906aa29fc6f043558152062c06380bb00ae17ec10b822d036629f403c8dd315a10ade1d280d90316015c03d80af02fe191c37e863f0006067c03d80c7017617ec5768213045a08643208a8482ff0e9406c818b00ae01ec05786490dfe1ab433986630006067c06480bb0bfa17ec53f807b074a062c2fe85fb15ba2a0c52a8b1708ca14bc4ec820506aa0d5c15b82b90c262ada001c64d000602a40c580c700ae2a745508ab100f6057c0bf864f1546197455a82490c722b4406d80d107022a9232ec00301522a743268ab1019217ec0638aa102fe057c03d818b00ae15f42838ad715a2090432e8aa495a336140f3464f80061934558817f1542057c0548a9d00f6062c06480c700ae17ec1228ad1156a15f428381e70ce21b3432780af15af036c06e8aa50b0e2aba568c003154209143268ab102fe057c0548a9d00f6294c0c580570bfa17ec5558aad08ca14bc4ec8613056e0ae406c80af0c921bfc33186730d5a08141aa8357156f154400782e305ca34040bd81609557032405d85fd0bf629fe173836c8c9b000c0d081a3155118e62878aaa82bf031c05d85fb036606e410b8aa2825b03dc03d864d02bd000e0a280d90152062c05a80bb00ae000c14282cf025a2b0403d8a7f0c722adc58c8acd006600d401c8a8515a602846e6838515f62c5c12083931b4a01aa566c0a9158203dc09281a5028a03640c580570bfa2b3255bc63901522b0407b8125034a051406c818b00ae17f455b8acd80ce18d437e86550ad52ade05a80bb006600d45668a849507031c05d85fb036606e46f94639864e2a0c58c80a9158203dc03d8125034a051406c818b019202d402b8ab70256195437e863f15a20f1c1b7838b0c722a12568c0b5017605dc0bc8a97150a0124566c38b01412ade2fe822e95070cb458a4a7f8c1202a40c28285059e2b0407b8125034a05140c580c9016a015c2fe84bf080604ac32a86fd0c6a29fc1938b15065a2c64540c38b078d29fe0a2867781b2199602b806a8c9b17f433286ed0cb215ae095822f880612fa096c003050a0b3c56e4003828a0364054818b00ae04b40018ab900f6387c32a865b0dfa1b8c31a864d0ad602bc1178acd00720192117c0d9016a02ec02b8065006600d453f8dcd013e2b6c1178d8a8c8300d4540456b8192031c2d785a70bf62b7c573800d8a3615f2001c14501b202a40c5866f0ad62af40018ab71c462aec122800c8007051406c80a90316032406380570bf606d4006800304921b34565867115a115ae0c5866f0c82051406c80571c3e195437e86350ad62a0c01a80648cdf051406c8241001915ae02b81450316387c32d86e30cde195437e863501b2032406385fb0ad600340328249000a00e433b8ad183d2141c2be4a8182f2023233bcaf71c462b5a2b5c057028a062c70f865b0dc619dc337864d00f6036406480b5018e17ec0dc8245015e07ac28382670afa08641028e2b0ad6068c591412d825a182405481850c83015c0a2818b0c82387c32a86fd0c6a196c371866f028a03640c580c9018e015c2fd800d00ca09041228249000a00e456881e9045a141c2be8af68c83051406c80a90316031c0068241048a2af41168aba825b1824054818502ea05140c580c90176015c2fe85fb157201ec07b8e1f0cb21bb43328161025a2b841c28368825b119457281a315b902a60cd80a915ba066c7138def0c8204b41d08b148c8301f403c807f15022bc43198640825b389c0cd812d15d919062688af2825b19040a280d9033637ec7168def0316015c09680ae9c5b08fc57d4dfb9bde066c0c5805701b204b405782471646161c34fc4d1163104b634f86410316015c32586ed0cb204b26f7c19d03362c7a34fc19d03361a7c58f4dad87362ca234fc0a903362b7406480bb0bfa17ec34f839d072e0e845928b2706fa0da234fc64100ae36b434f86fd0c6a37bc01c80d9028a01926f7c2850336358c5694dad9b5a0a140cd80c9018e030405d85fd0bf607cc0178df49b5b389c6fc819b1b5a14bc5764d63818e03046b14dad8c82066c06480c70bf62c8c2be80570a0e36c458a4d6d8192031c02b85fb0afa141c5558ab3066636b232ec58709a22aba006c05700061b3433881e5001a00146b6400380ae18f432e80029ad30e946b4412d896204b2054c0a90c83066c6fd4381845a29ea0bfc3a1155502a60cd80c70176015c2fe85fb1bda03640a280650c6a18dc37e86ff0c8e1954320817f015209041228afb15da37bc116821704322a14015808d02ea05c20bfc19b028a067458f818b00ae05fc54b80f30256102c58a417f833603640ce8b1f0316032405d80570bfa05fc07d8a8502e201e40ba80af073a0e5c1d08381162d))) (q (ReplayFast.packedGroup 6 0x143c28f87930f2a29444eb80cd04962bb413181ff12dd0dc616d8b1915ba01ec02b83a707562c5c58a82b70ad60b7428780af0c961bb4351832106662c8216dc2db0cc62b7416d80030bfa131401c807b07620eb458a856b162e143c16e862b06e22ace3508aab8dfe1ab21b4c08706d10b6e16d8b14954f0e5c5944a9f84ca03321b8c64f06a22bb41b8822d15090b6e03d8057072a0cb454f800d056e2c7c0ca80af0c961bb435184b1063e0c8c16d82dd151237645984a9f865a0e5403d8057163e2b740ca8a9f0ad60adc28780af0c961bb435184b106452a7e1ca803900f6015c1d78b1705ba2a7c3158aa58a1a2c8254fc6a10d461bfc37686ad0c960d440578371048a2a36542822d15d929fe0578db5025500e601c85fd000629fc2624007815e191c32586fd0dda18d43518067000e0c7a544c5fd0bf62a1e043836c94ff00e41d883a913a71814303858c8dc7018c12680cc801b16bc2d385fb0019198e2fe80030722131231ec7130c290036128800c8973000c117c5fd098900e611784ad09722ca43318039163e03746dc8dae81bb2cec31e8247074601ec02b81b90a1e2b4201cc0d101ba00e2331c4ad15ea198c58f44b981b212e2116c24b045912e611784ad16762cbc1cf8b1f0cc62bd429784b90c7b18f457244b9845e12b459d866315ea01ec0a985fb0ce62c0c57184b911b919ce0018d908cc7000c168465d843a1b8c048415d810e17f42fd83a701da05741b64091806a02421c0c6270ce908be2568381045d18ae1c9805705ba0cb4190422f895a08ba309c6050c0e165a1c0c25d163d08be00182d3163d057601180cc82af086c0394155875616bc2d385fb010a383c12b800c825b12c44e940a995fa161c5934039951218cc599400381b2000a019cab108ca2ab2001c003034600cc58a40038072000c05481a50c4600cc58540398066067c58a40338cba0e040018e270bfa17ec0aa803313b200e40d18aed16462aac2978b16807317f40aa85fb006627645438381015216bc2d381a5040615a428a89d680670554543818b00ae00cc01c81a3025a2aa201cca870c560e0405480031c4e36ac0c58057151a29fc0574033950e0e040ab8033034629fc01c415582aa2a1c31583810152000c7138dab0316015c0ae822f015e2a7c2fe85a70bf616c421281a50ce6080a117ca870152000c7138dab0316192437f866302c203dc3098aa882bb2a1c31583810152000c7138dab0316015c0ae822f015e29fc54fc1a3151f2bb41238b2294ff000c71380a9019202ec2fe85fb034a080c1238af508ca29fc578422f831617f432586ed0cb22a3425381a300d608bc34f4a8d8c961bb432c8a870152062c02b81a5151a05146c08e1e951b2a1c06480bb0bfa17ec558846514fe2ab2543c62b070202a40018e271b56062c02b8125033e01ac5768b23048e02bc32486ff0d5a2aac6b98b1682ab05640aa803303460e040198203033e000c71385fd0b4e17ec2d88425007219ce1238aa315ea102c2b78a4c807300cc0cf80030c4618ac0548e271b56062c02b80af0c961bb432c8aa70d3e102c587403382ea18ac1c080330152000c7138dab0316015c5768b23048e05dc0bc80af152e2a143248dcd151e1bfc56982190c4219cc01c4a7d87fa116232ec381019202ec2fe85fb14fe197252ac3fd08c11b8e1b783688d4b0504095469f80ae05140954683816a031c133465d8006389c054865b9bf23784565464f8a5e0d5a326c28503e518ae1c083a30ad7080c591412d828a04b21c0c0330b0e0e041d083951666068c58c4381800602a41c08ac10c462afa1c0c033019217ec06385870afa141c0c5856b16422cd40cf81a3065a2acc1c08b388ad70ccc06485fb018e15f4283818b00ae17f431584a7034601ac0a280f70c9a0c8435286e30cb615aa326c007159918ae001862b163e18f63118b0e8c570ccc01980c90bf6031c2c3857d0a0e062c34f819f0c560e0607b83808c57000c05481a50c27188c553438180ae05141c04033800602a40c580c9018e015c2fd8033157a2bec0cf81a3152a2a94581857d028a03dc2838b0515fa0ccc1d08381881604ac6948322836f0ccc02b8dc08073000c7138aed015236ac06480bb00ae17f42fd8039036e004c10282db0a5e37d21aac62b16560e6c598406b963e06845544033870202a40018e271b56062c02b86050c0e165c30982190c7a08fc10d821d00d60d540d18b39151200cc3198635165e1bf46d686418c8e02ba035c00300d6068456a8641161d0d56309863d043a086430286070006165c326803306a91936309863d043a08fc30286070006165c0548e271b56062c02b86350dfa191c0578b1507362a143198b1680d705140a58a9f151a09e45534033816a02ec02b806b00ca0ccc0198de9150d18f600183811c4e2bd40d18aec8c27181430380030b2e0e040548e271b56062c02b863d046e18cc3098af515de2bc40d1839b0c7235c2309c6050c0e000c2cb8e270c7a08dc3198381047e19340d186128c9b000c0548e271b56062c02b8b29165e0e6c6b8463d80060e0471380730c72184e02b8b1f16422c540d08333155209840a2868300d61b3431e43818bfa18143038381073a0e842cb84c316490e0630286070b1e129c05480031c4e36ac0c580570702069431c86131612) (q (ReplayFast.packedGroup 6 0x2c7c554840b08ca245a037caed014e196c03785a70b5e147c0ae80e900c217ec58b8add162a15ac315850f0a5e02ae4ee8159113e3714036406f962e169c05385af1b562bb40ae81730a3e36ec1d48391017202ac2fd8add162a03742b582dd0a1e02bc297864b0152277437681590d46227c190832700dd05ce58b8b1f08ca02a4297856a82bb000c53440a7814e003206ec0e1163102b600180e114dd01d6023807481572bb41228adc814f0ec42c3803992de2c62001c0dd047a037400185fd0bf60b6c043803902e600b469e836c8073037401c8003014e0b4455d40a7840200e455c82db158605fc05680a7015603746fc80570b5e169c0ae82030a3e37546c988b11b6e366430f8633065a2b1a16dc0dd000617f42fd82db010605cc0158d9d05b62c4c06e815d040605fc6fc8da30a5e377a0aec15d01b90b6e06e800305a203740018de70add091e1d8800c82ff037406c817f047b000c54d417f847a021c00185fd0bf605fc0b9802d06da032c25c417f847a080406e803900ae16bc2d38ab915862af412086630406147c1d1850f02fe1d7c548423d81ba000c54d80d901ba000c123823d05a5091e12380dd1bf20b6c2b6820285b7091c1c885fd05b6020c0018173003e363c06e8d6b04020974327424781ba12e412a824700fa01fc57842479bf2080406e82db0972095412e865d0406015c05786470dfa18d4123852f15c62b8225cc00305a6037216dc20100722af45628ab905b60e441ce84b915910b6e01c8ac500fe03740018057015e2a44325856f15761bb412e866d1aea0b5a100c67301bb00e400180570bfa17ec5608dfd01062c4c0b980d9005600b407880fb04022c5c1b6836b162a032c1c883af074e0eb41b780dd042e2a3c58f807d032e0b6c0574201807237f456085fd0106000c0b980fb152e0504078801f0056080406c8df900fe195456e8e2715da18e4297856b04b619640c780570c9a02ba32cc39b1629193602b864b0dda196432681288cab00e46fe818f04022bec01c8dfd158217f4041800302e603ec54b814101b201dc31a86fd0caa191c120807f01e2015c057812b07220e7420184c9163d0b6e02b86470c961bf437686b70cb21a9455782db16651a9619683ba8cc70ebc1738a888427084c55a465d95fe2ba42978b068c9f181430380cd0b2e18240738188848f17f4041800302e603ec5898a9315462b640a08076840300e46fc800300ae17f42fd8201158237f42b5808302e637b401680fb152e0504327807d048e14bc58b836d162a0e441d383ad01b22c6458f832d032e35ba327c0dd04962bb22b7c0390cb5084e2978aa2840300e400186090bfa09442c380d915822c640418d8f02e6007c07d8213007237f456085fd0106000c0b980fb152e05046f6805707220ebc1d88b17163e2c5416e82008427084c06642db88161a9454c421381ca0622100c32d0816019c18f81b79b2a18d206ec039000617f42fd8ac115da020c6cf81728073036401c40a995ba15ac2fe85af0b4e17ec28f8b150a1e294201cc03901520374100815d01bb2c5406e8391000617f41d08ab681bb02a401c80dd036e08061018a950bfa16bc2d385fb123e15a410941b781ba05760018de681bb2c5416d81b701ba063403d805702ba02a41008e270c7202bc32486ff0d5a191c37e863f007217f42fd8b190ad6193c58b80870c660e9c32e8a8485b708047138aec836f03740c6807b0152080471386390bf6096c58c83ab0afa141c58a81b7164108061008b14854b0dbc1e34201831a01ec02b8201056e02bc32586ed0cda0a9456e856b0a1e36da152c201056e06340ae807b00ae17ec56e8aed0ad602142878ad10366085410c8d708403063458a8201015238b403d8057015e2b7432586ed0cda015c5528db6840308040aa8aec8403037458c415d815200e40ae820115fa2a5456d8b070bfa16bc2d3850f0427147c48e420182ba03740548b01000609741d585fb0afa0b5c2d785a70a360a5457c415d81522bea096c21315d903761da86130153000c12f82db01ba1e5409680a91ad2198c594412d8f2a0e4412683a1025a05742c38354825b17f42628b3281bb063416d824d00060b4c58a897705b60934713803900062a9c16b8623050a0a94096879304062ab4100822f01b904b655382db0006093416b82a5050a25dc713803900f6015c0968203155a080406e83a9075a2bcc59682470add08062d385b1094e10941004aad954e0b6c001824d05ae0a944bb8e27007201ec02b8aaf154605741238aad0adf02bc3278aab0c91080603d85fd0bf603dc2058a4d0ade378a096c07b0bfa169c2fd85b107620eac55f842515e62abc09680f7081629341008de2954f25dc16d824d1c4e00e403d800300ae2a9c2c38b18957f0ec41d58b32954f2a3c05786490dfe1ab45768b190ad605743278b1692ef2a9c4bb80030bfa134455bc4c5163d193e16e864e81bb037457a412d8bfa04b24bbc977154f0b6c001824d05a525de4bb83b513a5275e0ca8b1e92ef0ec44b7c4d1163d0b6e0018d9105b51e561c88395045e2a9a3c9c58716190dc62de897685b700e400182db163203b41b883910f250dc616d8b1901da00e40018371163e0ea43c9437185b62c640768039000606541b887938b0e2c54315c56b15ba17f42d785a70bf6) (ReplayFast.packedGroup 6 0x1a7235ac25104cd16262c585890c211ace076826701960f1a358c49f0c211ab62af82388d3f068c34f46ab89d211fa352c57501991a8e33683168d3f097468d469d89c611fa34dcdbd0645194e32986428d331d3408846278aa611fa215c6270ca636cc21580668d27127c200468984ea16ea340c02f062919fe0e081dc82c304ac6cb81608cf70a146f14381843a00d41c046798ab208d233ac3c10b2d19ce2ab86108ce306e4102c23f0d020812337c0e70716028a1c0c20507020192215c111085604aa336c2eb05d216ea334c0431a290abe09c85df05510a9e15385ad055d06560ca8d8c8ccf016c568461f80ba187a087c39d1b6103d607a810e8403063c1004663831e1a7a19ac18f0cdd024603c80908007000c6854069866e0cd202bc05700d1019602b806480cf015c03344fb8b7e13ea27ec5bf09f9079602d81e4840b01f4102416180f60582190c05d0641023603c808c86a701fc1a9431f80ba0c7a192c05d06490c8e02e832283d3016c0f441e780b6079a097c059025d04ae02c812a82530164094435180fe0d42047c079011d0fc62e083f087df17041f743ed8b820fb21abc07f06ad179e2de85e68bd716f42f543eb8b820faa27fc5bf09fd13de2df84f689f316fc27c466180c2366a32ec6f50d11196e37a86dc8b4b1c142d246598e0a1ac232ac7050cf5004e37680128ca71bb432946418dfa1902327c69d0d35193634e86928c971b5c36a46498dae1b0a323c6d70d6918e637386e08c671b9c359462b8dce1aaa2a1c7110a8518a636686e48c4b1bfc33346038e1a180a310c70b0c05169638186028adf1c04301456d8e12180a2b5c7070c05150e37485a480271894009454180c6383229fc4a11aad14f60428d3e8973021469d4365810e0d92052c0810149028e04080a283e7018c0f94367810e0d9a1b5c08706d5120e2fd853e83f7018c0fd41f780c607da0fac06303e907e603181f8842f021410b420f810a083a108c085042112060428cfc842b021410a447d8bfa11f223fc5fb0a8511ee2fe847e872717f424043918bfa11ea09bc061026d04f6030813c81430204050409f8102027a09dc061027504e6030813886eb17ec2a043738bf614f2038c05f00e105b6041816c82d7020c0b54171810605c21b6c5fd090500ce1a5803282ff02140bf43558baa3562172c0451a210b8e0018a7285b7000c53842b9800629b215bc00314d509860018a64848f000c531423d80062982117c00314bd08b60018a5a8427000c52c42038006295a0f5c00314b9057e0018a7482ab01846c140e189de00c203bc0db00ed02be22985d70be102b626284c707ba1202036c559046d00ce01c8e1d00720b3c03680390066359c07485b31b3609f2036c17300670a146fc80330072093c16981a3016a030405d8d7d1bb601fc0568e23045a1d2c0bf8219003601b40018a5d1a16297c52b80f7007a05e4069808d02c218fc37e8660815b00e412782d3016a35f46ed80bb015a099c06086df0c0e01bc11c40ad8006298453182450a5e02b453b40338072093c16981a3019202d46be8ddb015e097c03f85fd0bf62a8454e8a5302be2ac4019839d04ce08640aa8aa301c20914505820513b20b0433a867905720b6437686cd0d3219b4357870503d60d5c37585cd05c60b942d24155800600e46be8a5b049e0b4c0d18a9d0066294c05d825f0c1217f4116817f030a29ec00d817902aa21d4433888d05820dd41b98d0881c301fc2fd8aa3042609142c3857d155e141c0708d8503d5055630486071a1a0e3a096c0130c5219c201cc039000629a4101815500be18240368de5016a04b2101c0fb1c0a3512100c0f3027e04a20c5c02d063105fe2fd8e1482e7000c533415b81f600c20aac043010618242fe8e06825b06246c740af80b2016c55040ad80fe016c00185fb04a2161c53780ad072602bc32586ed0cda04b40f581b30372085c531412d800629d42868a6a807300e4001896d14d103760dd81dc807300e403180030b5e169c12680dd14d204b428a81f500363432096c9d301bb00e403180030b0e29a458c80e909a62c740238d12807300e4560406b810a33fa01cc06b162e377457d80df15ba090402d800314d217ec01c83b10c2603ac06e80a915a606d411780bb018e15f428381e70cd21bf433f82610432086c09640a980be02a206ec3b10bfa169c2d88347098a12fc0d08420815301140384039831a01ec58f839d0072055457d80df00b60904057864b0dda19b45768b211b6e143458a40a78082017c6f2406b80d62b02037c0451a6101ae03d806f031603246dd800d06aa0adc58b8add0ad62c5454182dd00d62aa407b80a70a5e2bb45468e2315a600f400986210dfe192406980ae814f169c56e80c9001a15ac58a850f000629a42d7851f0c1217ec05489dd02b2227c702818280d72b74064800d0ad62c5428785a70b5e147c30485fd024a01ac23280a90a5e2bb4546822d02f2061444d406f800629a403780850bf6092c0538216815703b41d480cc814f03a4010801b00d901be2d785a70bf601bc053865b162e2b74576856b0a5e147c58a80a90a1e056c4ee40a79582091c4eb406f95da01bc32d85a7000616bc2fd851f14d22c5c56e8b150ad6017c074850f0a5e02ac054406f958201bc2d385fd0b62091c2128b17162a)))) (q (q (ReplayFast.packedGroup 6 0x31406084c50bfa2c741dc8d490e5d1ca62e9861d1671174e2e98b210e56030406182d50eaa031422984c71955174e3aa85ed0bde109c3b787290e56114c22a87330e620f2c24783eb0d7633bc0d6871f076a174c25180c500c6157433a858d001a18422e9c3b50046005418c8b0b0e76156c2e98a510b192f0e06280c1098d2c761dc8b1c965f018402f8b2e975b121c6e84b3580be2cd466e833917592ce63b7805f0be62ce46598b35865a0cac5e14755966a1dbc1da805f0ea92cd65fc876f166a017c5df832d19b1316e030832d028a313262ac3cb07d51d561a48754961b17641598b0c97f3134c3b74b3b885210ec3bb4b1197f22fdc5dd8b3a8edf1dbc59c8b1116652fe65fb872b177610ec3984b33818a030403084c7166613125fbcbf7086a11243bb4bf78e5610c43994bbb80c22dc61ea8420967710fc22487749673031406085d7098d1dbe5888b3b00c231543b78b39028a1c8259dcb110ede2ce40a887209673018402f8bbf16e210245d6476f80c22c44211876f035e1cca59ac0c50182018426384c50bae2cce1ee842096632e5c0a38b66965f2cac5aa806100be2cb609f8b66965705140a58bf8965317f406280b3078e2c946a44b2787f61842592c0c5016615741e34b1196222c8e0d78750963f175453b4b11963e2c843928427018a030c06082d519563554263871708a2192c58887309643030c060806300c20b4c1534b1f884e17bc58f82b30e492c7e06180c100be0a1416a8d5502ba1c5c32584d5090a12443088b1d8aba1cba58ccd5505b2193c38c4b1780c601840a2814b17ee2ff42868c00962b0e1c3084b1396161cda115c22b04cd2c4624784d4961f12743084b0d80c6018413582ac9617018c584c4e10a3514ee29c853b0a292c1e12080088c3f090433341e78c3e079a582c49d0311038e0da824903cd010602080e29607011c6bd46af817202dc2be4629870a182e17383648b2b1f5c0f9457186a615c431486ae8b231644305859486b3126c1ac86fe82c3064c07b8177027e0582071c0e300e12c061d7853505de0d9a57fc15305792bf603181f5004e033257dc6f10db613da57cc5c70bc92bde1ea8af58bbe16ea578c54d15e1010e0218d6095e7136c27b4af18a4e13da27ec5a109f915b6165856c94c714140298a6295df138c10484828adb1544045856d0c660dea576c5df08352bae137811905012ba62b2809d046d2b9e17a83070061062e00c818a814b013405246ab810e02143554ae58b7a111c24982a095c7123c2e0878695c314142db827a8f0f09a43c34adf89460e3a3c2c5510f091da62d2864d8de217aa301c6030c9a37aa3b3c087010a15342a487670d3a1da256ec081010a2b2e2b18aca95b7183c11b4ad98102020c250811f030d2b5e2ed842085430a842b54ad5817e02ec0438083158e131c23d4ad38ad62b46379888c8f0b021c042854b0a9e1e12348c087010612643484acd879610bc1f6469187ae0e4a31cc6390d211c161cd87049597076411c4ab98e1e185a3c3c2c315711e163c3869d0f092b0e5618c5a8c63172c318462d8c5a1c52318c28d1a9618c437d4ac98c921be46754ac7810e020c562c3dd0725297e52f83ea8e2316f43884ac382f22f92560c253038607d255fc24d156d2af602680a29577152c2b485a50e262ac255cc54b03fe15bc34682ba839307240e585ba956f06ec0fa435787360b741928ab306ad0e7e1cf82dd0a1e0c9255ac4cf09a62eea558c5cd0c2d2abe125822b155b06f41074aa98a4a3394642850f19b52a9e0308422954b0f546a84aa389b613f218fc0530d45019e033831e954337fc2334a9f849e0b5254ece2101192a6e042825501992a662ab8482820f041c67a4a7f80b229fa54bc05300612a562758a938bba16ea548c48f09aa1b4435e83f0951f03940514a8d99d633c430c4a538946294a542c601150a12c435d8cef0c29218e43182c913612a161e5842907d92a0e325871694f71afc38a4a778c3a17ca53ac3dd08f929ce07d816a94e30b0415f4a6f8aa61842536c55f0c2129ae52f83f08637156c2cb43118622007418d4a698c3a1842533c0e701452996026838514c70b9c1894a618be216a42824a5f8c92188252ec49907ae100252dc6bd0db613dc2d083ea94b3156c3084a5783b20a02529c09d031129462b386149417076428249dd8bbe10924ecc5df0555275e2da850500a60ba418949d387aa10024bbc4e306e525be24d835f072125b635e84b1123b1b4426a477189ce00c239ec73d035e1dc2234c4ad08d1227e32486f91a9522362e28d4a90eb139c27280308f2b0f5c1c8479384c62a7a3afc11f05011c4670485e48d4f11546ac42a18de6352a004c05b0d4e36fc1508dc30012079a386c07f073e1902385c49b07251c2602680a08e0f375c350470585ba0ccc0dbc321036e015a097c0590816043c694812e8e0736a431f470189d20dca033c1b700cd1bfe25d83dd07211bf60cc81368703036c12281b907011bd60ee826d04f91bb60b5816f02120e422c0c5810c210d1e1a380748dd7068c26340e189e20382374c463097d1b9e27985ba8dcb02040c346e18942184234dc66d062507a634d81e88dbf09ac13d46dd80c2067c06646d7849e099a36ace21011d1b360d081368d8715742c286108d6f155c23f469d8aa6) (q (ReplayFast.packedGroup 6 0x150a16fc32700c6017c0b982df07fe2d0420286110c3a160c65a87610a321d1a202c3ff064e101416f832f09f2017c011801506260df45c98b9900be01845b3819700c62dfc1d0817300aa143408785891716037c58344f9864e008c00a84050626017c0b980db182a150c30e8460880b017c06d83fd19fa2d521ffc05f080a13e41ff8b9489f310141968754880b017c5c88caf067232d216fc05f02e60c9c06d860d07f213e420282df182513e602f817307f2183416f8b54880b0c9c011801501b60fe41898387065a0ffe1998cba866f17246a540db866e036c19380c501660e1c1e3433781b60cbc2538aa709f210143c6851d064e018459d833718960ffc2038788880b129c55383270eb22cec20283ff0f111d662538aa700c21e5c196875918a1036e19780db0eb60ca402f87988eb7129c55380610ee6147419b8ab3189514762688cd481b70cbc28e8a91156a129c5538a5100c2036c199875918ad036e2538aa714a20c9c06280b3078e018c0308055183e32846268c8101b6065c120837d0716334c5f6807f073a35c4110875a956b2a4419784a7154e018455a8cb1187e1d662058758956b0cbc2538aa700c20cc461e8ab3880e1d62548c51d065e129c553832717ee0c9c06280b3078e018c030805f00aa2e345d58b6f170a0e840cb8bc10a1a0df41c58bb51696043c06a8b06801f003c59b4a51864e2fda27cc4f914a2307c19b8c1c94a30cc41968c2689f3017c27c8b588a3b017c28e832905121e666978bae8653017c3b98d2f0f160ca45de451d8a3a16223b9c3310ee51e5e02f84d117711e36253805f156a2eaa3c5c05f1a5e2f023b9c32d066633820dcc1b90ccd1d761228dca8eb709e463647579a86380216fc023002a0b7a3a3c5250eb9162e02f851d04c1150e1fe852b0ee5055e0ab82468a570ff4170451d818a018c02f8023151200ce01982b885c3008c00a83170ac20c4a16fc317062615843b9428985120cdc19c8cda8513335419d8cd6850f33745ac400f8a1e09246e18dbf064a003c17082df1bc60a2414385e50a861bba27ccb5f06522d721fdc62f0bc90cbe02f8b350a56174c27c832f16ba2d845af8327018a02cc1e3836f00be1184184837d16b6017c0318b5316b22d8c559850d0f2e1e62197c4f914a2174c2958b35064e018c02f832f17522eac592846107f6162c680851c8b17017c1938bab08c2017c08f87470a4a2eba27cc5d3176d0cbe2e98bb7065e14ac2c583270ba6295427c458b8a56017c2c58b9889f3017c13c8b7a89b7136c2a384f88b170c9c02f852b166a2e5c0318b7f0ba6008c00a850d07fa115c18b8cb315221e2a296c73f1a96353c2f585c30e76149c589432f8a562cd41938a510ba6017c2968b250b16160c1978761088e2f045938756865f0734193832f0f1a2c543b085270eb62be627085048f1b018c02f8a551709162e193852d164a031405983c70f1a162c57c4b158a1a1d7257cca5115f11e5e29285270f2d2be6308849f0ee52aa62da85a908411e3619385d30f1a2be43b080630a32111c554875c95f3018c2e980c30182018422f82b50bbe09ac3c8c2d305611e36031806100be2dfc5b38b9b171606d40c783a30a1e037c38e861e8ee7007c00a8d0302451d1e3a381ad0ee514b659a805f180e34bc5de452b8a562cd42e9852d162a301c6118af9088e10ec21887910f1a176c5dd4c23864e0314059833119c2338c1e3836f06fa2acc66f4c07864e174c52a4b15864e174c19d833314aa2be606280c119b2131c2ed8b328ae3160c58a452d8a5614b42b883270ba6295419d85d300c231340a2873f0a4a1cea2b8c5d3176e018462785d3028a1cec39f8d4315f114b619885d3064e14ac52a8333018a02cc59a8ce1078e0e1c5928063190a01842968a51028a1cec2878d0119c914b652a8c568a572cd419385d3018a02cc0318c0706660cc46148c09185a0f1c592837d070e0dbc612839b05ba2acc6118c2f0492143c2b887990a5614b454885eb0f161bc418486db09ee1e5a611ca511a012c5e02a8b17031e369a559c2dd073603140608507098e1314201846315660c92603cb35064e294406280b3183a0f1c5928387180e308c680c5830c21301e6108063180e159c285851d8eba146628e85a90a3133fe24f89d299fb304c60ac33318291d5e548875698b7100c22b465382fa194a5e8c17d02ee2f4259cc5eb09b6151c57d4b3596720cdc19385d30e422cd452a8c5a966b1c8459c8339166a018467e8141189d33f659a8b3919bb0ce46104cb38bb62c2a655c5c50c292fe61af83729787047c38f4b398ba62ce45dbc44708921cfa5bac47709892ce619385d3166a017c5d5846100c22dac1dc8baf14aa2d6409f873f0e5e149c1848736966b0edc1dc832b065a017c2e9832706522f0452a8b63166a2f0c2018729018a0304262813f16712d0601180150aba156c18a4b3986560cb402f85d3064e0ca45e08a5516c61ca459a818f08c603cc0b0812b16ea195c23b8aab16722eda559cab306a12ce616e83509643030400f8d0302d92c7624c861094a30314060805f0bfa1314171476f82fa05dc5a04653811e194c08845d39646174a3aac05f17220cac5cc41b780be2d8c1958b58800b004400281b68e53018402f8b7306562daa2e9c7550e5217bc3b785d3166a) (ReplayFast.packedGroup 6 0x14dc29e448184a61202296c2e706cd001628780048a5710a41f54067837607ca003c24d03f1000600380010016019a148ccff0629034614881f680af03440478e2100ad12be2db851a88cb138c2aa850483cf16e41564005800a079a215c3b10817068c26243a190c60b04162887086a70b04162887286a31774270851485130a24697406985122ef40348bc085131dcc14442df806a0b7a19fc1bd03b90cc61eb847c865f067453943298b7619b4170c4ed00610b7e0688a9d00c907861d68b748253155c277835d06e5027e2af826680ff09340fa4079809a027a03bc54d09ed00de2e384d915f6179a007c061001e01dc03f810d064e00dc196833300f20784089812918a6018402f822d00c62c943088583179e30dc62c851902fa143c3a24129870e04a20f0c32706a60ccc196812980c2314a03cc32706660cb403080c501660f1c6294037801e0c9c06280b300c2017c03c83c7006d01e603f800f00c2017c03c8b3f02fa01dc086832702260b7c5b68b25070e017c030806316ca08b4308858316e6146428687448227128c0c4407980be003c030832f006f1ca45b6401584d60a02009c489079a0faa007c2df0026109c03f80f3064e04fc0c7801508be118439f852d08060fa437b812b0c56195c3a6800f06121cdc293833f006e044a007c07f027e004c21380150a5a1be432586f70c561cfc2de832708be100c0c782df00ee03140598063078e1cbc24884d5094e0e843a380db0e76149419f800f1905005603f813f064e004c03c807700c2008c00a85ed0bde174c253800308161ccc228842506260b841ee8b210c220e1c1a8812903c10b7630a8cf11a950a1e0da861e82ef063c06f8a7e825301dc199832d002601fc079832707f20d4409482870cc6174c62d412980460054189836f006e195c6eb821117e5044635e83ea80ab05f40bb8bd280270c9c06280b306520f1c1b7807702520cc403f8141066604340318055190a04441a98cdf17ea0e6c16e801286530ca403b42a580c2108c06280c114ba1312094c07f025201dc0a1840900c21ccc21184a70ba6111c39f41e1821a017c3b781810e3d04a603f8077021a0c9c02f8129072a0e6c5dc8111176904a6094805f00fe04340318b8500ee0c9c06280b300aa1e2c0888353176a2d2c16e82a5002504a609f807e80f31c8403f810d165d004e01d807901e6063c10880d30c8618fc6d980130c82078409443ff818a02cc1e34353818a02cc5404351804600541c683fe850f065c205812a8223008c00a837d09862974189410f818602cc1334077850e0d441a9810f00fe052c193806300c20b7c63f8c4b193e03cc03b82410c6a36a4331843119aa1c74088435385be0d4c1a88287021e01fc0868061189603cc0a580d9006e0c9c06180b3004600541338a5300ca0c4c31b83e90d310d4e1a8810f00fe052c38f4111831e03cc0a580d9006e015431a86371b5219043a686630222100c1f484af0ba6115a1a8c28700fe030400f817502ee0d440b58c5e86a301fc0ba810f06720d4c1a844058046005424d83ff87f20c4a1cfc49b071d0d4e00f80c102d50d460bb8c60850f0a1c0c7810f00fe01840a580d9006e0c9c06280b3078e0dbc032838b0c6e2f346eb8210850f043c03f8327018a02cc1e38b25050e0cbc1c3836f0296036401b805f056e015430885890b06019431a86371bae08445ef8bf104820df43868bea865f0314059832715010a1e06280b3064e0f1c087807f00c631d4143838b17b10a1e0308063186a03cc06280b3078e0dbc592814b01b200dc02f82b702fa0844329864307d236cc21586631902100c22b85d30bde12a43088b2909461d0a087c05f00c22dac03f810f031e03cc09f812b0cae0c9c1438ba905bf134459a428780be031405983c705be00ec14342df86de375c02f8287042305f4108428787162d22108c0d3011d06de2ef82b0821f01fc201805f064e2fdc5d5845f0ba6043c2688ba8821f100c02f8bf71756117c2e984a708b201845b580c501660f1c24f813f09521cd41eb837d0721036e03185db0a35000e25380c50182018402f8023003e16c42d385fd045a2a246a284250816000c3c74091835a2f0a007c05501b2051438d800f0e7d01fe06d8327018a02cc0118015050e01fc18983fd01220cb419983c71851024602f83270046005418983fd018a02cc0db83c716b901fe16f80db065e129c1938023002a01fc1fe852b062e09e428283fd0b5e1d1c2a185ef08b901fe02f8287065e018403f840b169e0ccc600407f87fe0cbc143810f0666043c1b783a100c601846148c0918020df41c58197184a2f2403f82dd006a03440488325073e30bc2c38c0f04822c5a048c0d100fe018c60480c300aa00843508dbf1556375c6e183530122091429482190422302a087c05f06de0e84060806300c2015400f8b5d169e2d4c1c3837d07162d6c16e8b630a1a043c3508aab06a2118c2328b51031205b21ffc28700be0cb41958b62850f017c20283ff050e30721ffc05f056e0b7c06d8327004600541fe83ff062518be31785ea8e8f018428ec5b50b521092202c32700be0adc16f80db065e129c06280b3078e0e1c1be83ff080a0fcc1c8806117fa017c5ac814509f312b439a440580be0adc06280b3078e0e1c5a086110bde11821ffca550bde))) (q (q (ReplayFast.packedGroup 6 0x117c08f84a10ab610042da850498172e4c6a983fd13ed134e2698ca69727013404e855b06262d862728504949f12c45274b5996c22e4c5ac4c09807238740c1458b8b162752603caeb050209b4018434d8a920d32600c11f05051c160e5821681ab2f9c6498cb718ee32c45cb80d50a1a00d43824b5d8bbe0f8413985ba918712b44614adf894233a4018811708012036319880c8cf7129c33d41b78856131425f81a1036d27de141828104d60ad24edc09d15bd0b7e5cb82df17cd162e160858b057d10ee4ed89eb087627fa4edc43d16b926a62e689a8901b276c4fb463f988605045d0405d8c7e2032000c05d00012ff6028831304d619b24edc4ad141927564ea89da81fb03f407f85ba97ef040c2dd4bf199ea06024eac3d313a92fb624e839093ef27dc50689ff0d9627aa5f5c103084127e61f2847c8cf719ec65547f18ca627e44f084370fe12886510842d144211143f94a2193f210e43f8444d889a110422287d0889b253c22687d4902710f4510844d10252f7e1638dd097b333bc39b4bd388421b3420d4bcf86921dcc68a4765801e1d925e6c5dd0a2d2f262e7840d0c292a8615a827a87a7173c25b83d3154218525e1c4a1080115b62de856c8b3312b42e88d550e263744364859919ed0b8627582e09777014c18a86c7805e0772206c6c708192ee62ed832888cf168c23346998b8a1a62486c48f12192b466f88ad10e29274e22789d28d7f014c33f44a989521afa4b3c54f0a8e259a53bc2b314ed026e04d8112976f11444e94bb58bae114c6ac4baf8c3a17646af4bab89462dd25d4c4530bed205e25684b1102d28062568a0096eb15745344a1d891e121c50e4871823e062235fc6bf16e919f633e88709437096c2ca480d901a286c21a87fa9737129c3ab4b998172131a5caccf31a952e4e2248a22972303241e343df87be341a4bac6d10e2625d25c6c3df0b752036218844910192e2e08d81db050125b621d896d1a692e162f985f90bae1162365c3b90876353400946bf8d961afc00949758b9e12c44ba4b7f8376146a5bdc3ad06cd0fee2e483fb1a692d9e2ad8af88d8306bc4024633891e2d9a1a6c3cd069a10ec1dc83eb06ee18cc3604a399a72352a4aec95d0aa215244b3495d9472152c4ae4b75879a33da5b5c01b005e0c4a5b3c491090e28d2549c4e11525285e2488a1696cb244429288f496c310fc5ac49a18b96171c4d04b5d888e27825adc10d02252d66401843b10291cae1d684c68e3b003c39546418c821c745ac46a1891e1a825acca470862288a5a9c5bd05411ff62258433088e1ff25a8c4cf09a6331a5a5ccc509a2332a372c0830dc92d266a585cb0b92262a5a0c3090a592cfe69280bb0989290e52185490a96258a521c97d0aa2290a500c4b114012cee2d583f30be125e601b897888d30ee42344b3585ce0daa44ec1370849214644e854f10a11d662568758947f121c2488a3e9653177427685ba964f0ee426a4b258a4e2382590c2e7162f014418a4ad38b7a2b4a58ac5db0b752c4e2a3854b10992a462a38a9096230ebc2c8488f8922124c4474b078bba0ca24afc55b12bd2676243899c912b121c249889495f734e42f54aef8e86106a572c54f0b4925d630a897509a92ad62a689dc956710ec1f54aab80a60c5a551c5690b9a185254ec3cd13b92a462a58946951b0ebc2c64a858b2214642768540950312c430a4a7f84ce164252fc54b15c91dc6282830d0ee125862b389608ca319442cb4a519c52165a525c4b11ba129162ee82ac9483175c6ac49dd8b82297a4bbc5db083525d61da85670b191dfe2e3877e8c8f191c1b3496184be16424afc61d0b19248657c85190b220d44701467d8a8e19f2323c0cb0172191a445c0ed04cd21c6438854f0a9a2582438c9750aa2290233ec54b0a92257a323c2670f15089e33e822686f3022c310864706f1218e24784930922222a3d7c04b01411e6612f82348f2f039c050478d94b619323c5c3a7075e164a27ec4fd07d51e261d383668eff14842f3477d8a9a00da3bac5db0a291dce02383488edf09742c947678a4a24823b0c5db0a3d198e33188768eb706b43d7415b810e1004173815a8eb312c45254755801e1dfa3a6c00f0ef915b62e4856c8e8b00ac67a47438b6a145239dc3df00611cde2e886168bcb166c2f241cb839606f4282467b8cf61c5239ac5b50b52106a0b6c199020205b2397c4e10e53175428a4721895a12c4522463f887e18fa38ec433088e286a144c3e10b7501a614480688e370f8409989dc8e1b12b43ab46fd8a4e1d5a350c43d07e11a666a18d4a8cf71bcc70046758b4a1bc4700466383561fd232bc00f0ee9194e21d842913c5190e0e18253042d190621d843d0852289a31fc43b08521ff231bc4331019162e70986168adb10cc1504469892e15b21cdc5d1151900de2908036832f173c542412f832e04ba16bc427162108462438468838b157433a40f5829603d2068c1c501a107860ce81e0807700ec108423d8ab22bba100c547154507ae08086fc80430164100401f8bfa05c401685fb02de0324543819b0071000e01085fb0186085c00f80c11a8a36ac030805f045a07ac07b82b7004617f40628a8705720e6c2c58063047a090400182e30992100c0c9803901be19ec16b46358b7a341230fc55512ed150e2a887668a7b) (ReplayFast.packedGroup 6 0xc4c3368bb919ea144c22b818104f20352011ca2f03b6089425184a1093a182430680950ab628c42708d330626275c0568029004602dc05a80db19ea2ee40c0845704f232fa518c55b0c1a128c11284d113d328bc25184a113d128be11284a30c1a156c57c846509a128762678756941b118415a8ca892e302d45c844d1815a1abc2c743d3833204e2112c4a30942127424286090c1a25c450e822508c2076c359855b141a34cc18989d70052008c1e984bf09a1283650286b30ab62832511c26f17e128763418971093a1284251809504f206046998cf4941b1ad42c649718942128c502860d012a156c57c86b512e128164f48464904b2cf436b46b58d5e1ad23a5c55b0a09091e05c826680e71d2c039821d048d207e0de8214844b30d45ac843d044a254a1a6c825103e2054401834d1015089616185bd039a097c4f4881312ba07fc11244d1997a134465c49e98ab6138c53186cc93ab0b9c0184953887a254a4b8c4a3093a156c282858d0b1e139469980ed078e0c4c064805117e11d263a48b5f028a2ffa3a4c13f02962dba365c96312e225a461786ca82af17ec3a48156937f2a2401c49ab85da0d924d4c33507bf18a41ef46cb8d96256a4a8c6191aaa26a24a7c25903e91cae3958392926b04544a8478b8e2616942a5892a8ed3039435785908e9b16f43b446cd89c6156c30f847f037a314a361c2c11bd50cd61358af4855f31ec64c8ba1066a310a153c2af054d1956272802f06ba316435b459988c22bb22c5c49d07ca059c0df82a196f60e4a0dfc49d17da11f41b381671a4905960b2847c818b183424e878b06d102b62cb8c270b1d0256056855b15f201340408095043206fc15080c481b716b413585950a3503165328095043219bc05684e10ab62be402680810b160c4c25181d518b21a7406d86410b3203040628b0b0cae1d340078777098e16ac2a58c5f07962fb450e89dc8b3306fc0208081009a02b404a82190cde29942c583130946036c32082db09c2156c57c8d071896045413e85990b5604141f2851b1b4218fe25f8ccb102e18fc60b4599822a09f454982b481b713842ad8af901b6176c6838c4b022a0f842dd86051812165a2c5ca65037e025410c866f015a156c57c804d0102008c01682f905d2248455e8579016a039459e8597007218341e98641098e2fb467a818304f232a21e9c5db08422ee420d826b0d9906fe04a82190cde02b4270855b15f20134040842708c2128418482fb07fa0fcc55e80b3016a02e407285910b2e159c2b986051682060c0a981bf0062312c0b385bb1526170c2ed8b95147e162c50283d31419162e4ea82c30c2e162c38981ff0d1e26aa04ac0ad0ab62be402680810b322e4c04a82a186120bec55e80b303aa2b7a114cd07189608a204aca650b322e4c05684e10ab62be40ea8c590d3a19bc026804101021d9415083131a0e045404a84a318121b0c49040958b322e4c3b2855b015a2be404080410cde299427081d518b21a741508d07022a013418980950b22165c2bd85790c1a03340b1818285430be40348941129e25644a6895b1272170421e848f0a92171416082a08b3302b4270855b15f20134040842708c2128418482fb07fa0fcc5c9866f157a02cc05a80b901ca16442cb85670ae618145a0818302a606fc0188c4b02ce16ec54985db0caa252c49f8a4312e228fc49a82c10b3119566e382dc837f00ac0df8cf5177230b44df44a98bba30942dd42d78ab6076457c4229822a09f2056c0ad04320204026866f14fe14040ea84a914ca316434e8461039a01040448a2304be03941338abf0146030c01982f9189600c408a806904fa08a432082d7056908a662f8229111a28ba114cc5f0de21bec32a864f0452152c16c89e8944702b410c8081009a19bc53f850103aa12a45328c590d3a118402085910ace1abc60a80a305f201a462d864105ae31844c98a2314622b8c4e34c618b8a185c38a86f31c022d9621e8b6485af09ac31485df05ae341a62dcc5b18bf0b0c16389ac895319bc026808109420c2417d811f157a060c05980b901ca00c42c881670d5e0d9425449ab9bd626aa4c7c98f13fd29fe2ad850518a2138c05980c3018a15f453f4c5b981e28be5188a23145e123c2e08aba931f263c4de8ae3142931662ad821518a6187a4dfc3d717d9254e22389be8fa304142dd40ad809a01045c9866f015a0394051830908c201a44a081af0fa118a62ef8288815b2e4c33780810ab616442cb860d015a29941738385075e2af458086290166141408f8d0712a3059c0c144a98ab6138c23f81cb18a502b62ad8b930cde165c30686050b22013402080810eca31440ea850118a61abc051830905f2341c6258115015a09f415a81150e36117c61a818300d2054c0b38951129e12a44a94c5388fe15dc1074c518a0a16dc27284e70502313608a8030815b02b41d8819d02ce1312625c26d04de00c2603c2fb180d30961388c248cdf01343374c3d852616ea61bc3dd17d930d62268b58985f12b44b84c2d897e0f5c6054c2787560f1a612c2730061308e1d483c6972707645c94c1f8afa164260ec25b03e930563458038982710f422587fa981f17145ca4a2b895a28aa605c4bf093a0e4c0b284c707620ea42c840ad876202b4063857c85bb171416e4c07823e301a5c9cb931816)) (q (ReplayFast.packedGroup 6 0x5e46024b1182f2300a585cb3102a2051461f4aff80520c5257ac035007a2df207bc0f7025502ae2718555044a02aa579c1c9041d2bb61d6860a945f0e9c2964873803221ca442c19d02d521ce0168314868f03ac1a347ad8f5a06bc43c4667895a22121e9c1a11a1d0c865a88b4a8387070c12981f2820303e470281368023019c02280b71a29002e08083d280130024190800b0022199a3f9c7f3035e06b43d347f38fe606ac439428f874a0e6426a405b8aaa28ba02cc05900b60a3a572c35f0e152b8e07c813a95a3096c0fc4ac78bae2ea254ec43315a12a0e6778df094ff250c3e9c1af0fa529c6275851a94a316d423e839305de2dea527c5fd093a29a23eac44b087a1f52521c969087e1f6a51dc4e90a2d0d8e1b1839094630f84210496d8bfa3522298c53108351c0e02989d48c5b10b44b6888c807717443168d54804300ec3818020945f138c241433189320cc2515c5cf0c5a37c250bc26915fd27fe24885a493d3159c16e478f896212b43c7499389621cca3bbc4b10eed01de6918076931f018c03085b70b520ab24bec453154d25ee134828a87eb16ec1fa828092db1bc435e8c5482cf12740b341138aa6044a44ac48f1129091e2a38af283a7127412341958ac6074a03dc07b032925ae2df8ae492c708745f2495b89aa2a0c30c495182a6047c0c1493f80a20c4a48ec1cd09fd204e528858c901b350c2f5478b895a35523b5c083010e0e4a3b2c13315511d5609984208e9f04cc156472d99c633641998bbe8c533094314470f853216ea372c5790ee91b2e2d585ad021512262448a9c8d67111c225872c869b12741a645138a2616ea32bc1a305a50ca62478a16812b177428d4023812a008c0ec83288cab0c3c603456d892215b2321c2d1033606120e9c4e703a6141230fc6430a2e15cc2bd821688af12b4527434d958e162c01843298ab608e428281cb09c6061a186c4e70e950b7e2ef8b8c84531abc2c94187847208ec13182168167076c11440238046156c0598427030e2be402982df03aa047c20086e50b562c2c67442df81662d642ad818715f2025401180b303aa014c213864105be0c3417c82e58312061408a82e4861b176c2ad8af903aa014c270831313ae106c3ba851b084215e42bd81a1098a07cc2fe828984d62a520c3c18701662d640598023012a10ec5b28e010de21a3c1448e010de21a3c2ad84e312a60dc42b381850906054c22b42df887a195a144c18502a630d4409895303fe29c2130c29f0b75080e5958b2d16a901ce1308073040502ce05981878046047c04a8188822715cc24140b381661d5401180950ab6061c16f8af903b6075440f830d05f2187c1c783b51ab6044c0ed84e10ed625a44ad8c4b1a0e123c4b6846112d60b6c2ed8288861b076c270875514861d3c69989d714c60c4c014830d069a17f45f684a708c20ca41358275083b0b3c654432995260ca4167898f0b862c6c5ef430d8e9e24fc4b4894b12b6258c36585c105820ee45f685a5094e2472172c08300610b7e0c380b30eaa008c04a855b083a0b94186865503aa207c30f838f1ab6044e23082db0b120b7c13c81128c3f156c3b280c50c3d19566288085143a25ea172c0950166061c20e87550046156c521874f0caa275c4be8501069a17f45f68393094e0674230870f058e0b946058335059e2c6c3c5895085cb129c12f80c50d660b9458c84c700d20cd44c9470f942a27fc50989bd15461704161870e869b1d3c40681af069925f65b089e892f711844fc46559a66021c1738d0713d1107649f8969129625f44bd85c1091e0b042e685690c2e1c4c35e85a507e22d6c521418781661d540c384e30ab615cc24184810a31061e27180230ab6281432a81870d3a072c62c4187861a156c2fd84e3012a021c1af837d189611842828d07045204540c381e102120404056841d0b7601a42f082991456332a3a7c48f092228ea3a2c745041d0b7e6468c93043a2f9a059c09508c202cc53f874f103e05d45178279008632346498be7043a0b7c0d788a4945f025401181888ecb156c3b28a310c3d1d9653184e515c51d3e2ad85050b6e13942738b8b08c20a0451781150eca1d3c0184ae386d60d9c0b38d2493ab021c4ea4a7f89c602cc2ad85050d9a298c1be8a658b2228fe2b38c0e945f28bc2824a31877a2c42117c5fd045d28be273821513f327e46438be1043e319a4fcc9f9043608845ed49f997aa0874631445783fa29c2117cc2501b5055e130803902ae08ba087c3a9098d02ce01180950ab602cc41280c5021e115c01c85890d06061450e838f13ae043c44685c50dde33bc4fc802d19ea2fb4253861893f327e44f44a1d816202f413349f99a0e04540c449e98a0a16dc5c5831288af156c22b861f85f2021c54381671a0e1dc20b3c11502ce061a22bc36709ca298a123c16713f1036e1ee8af4818b032c12340b3804602542ad84e3018a089413380b101660f0c1c7835d030a062406d8504844b092c128848281b703ec68340d5955e120a062c4e30bf6156c308858514c6187a056c0471ac1008e11284a30942182430680230c8202b45ac8b65143902b62ad84e10bb6275c05685bb016e036a011c0230ab6089425189e9018a28bc0ed84a1093a1824306809513ae02b42cb858f09a202c405980b7016a03ac27080db1a66) (ReplayFast.packedGroup 6 0x640ee4a43808a3582177c2ef06d528ee24f8b748a77154c380853b022528be2fd8a6e8d4b15dc3524a2998960a024f3c1d713b7046c14049c584d609ec4ec81d7026600c24c0c4eb0a29252e1738a8690230b241608866887f112c21f421d887a204210dc21d17c62f5c10d8bdc887f10d421f8a46912718dc40a8429103918de21e86369107201421e880a86f33074241424580c61aa20dcc2450371089e165855106f1022e16585510116125c11348478ace016a203c28d080e3552400c1ff04d20b0c15d47ff885a1e3a3fdc5ad023e1f8648e82808faf12841a084008fa30bfc011478f879612541f547858a4e13fa3bcc06f0b2d1c661af86b68dab075c0908280843f15944ed421d843a322410f8c68843b088410e8c648d9f18340c446c583360602354c1bb0c291a7613a86148ccb092c11544178fae07d2208c139026e104420b8c3c8a6b14d4289ca8706ce126c23e42618a22144a082c273020a0982329cd210cc9191630785968c7b011c68a410382061f4230ac66d152d06e603e81b889ab0df4517446b96b2111c609446384f6255421bc04f024510be4a2843d12950eee3ea8a4286af30944ec4165893a0592196c645077503462ea80358ae628ea003c0070386044a010c5530c3a129c01083b5006a17c421380d106ae163c2b3832c87ff0674236816e86af17ec2a980210c3a1844076838718450ce6194822481a30084068861d0bf6154c30880350be2109c24283b5094e29dc26a86cf19de0ce46aa8988867335540d787e0865b123c26a86cf19de186a195c48f092620ca194c1af035620b2112c7b9035a1e6a111c4c515aa03320cbc1971126110c4414197886e10bc44040d18042154c30e80d1075217c42288b47097e25c40ce8b2c82fb154c11285770b1d00d62eb85ab0752347c2638971033a2b92010c5530c3a00d42f8802101a32c7468f40218c3a17ec2a98611006a17c42eb85d90b8616a42d680210b1a159c2cb825f094e347c527849b08d611fc55780d107420a0408680d9032e278a06cc2c90582217a068c63d0d7a0ca4068861501b21e1438c40d193c2194c06840d993022c644d640d193c631544f04065858e0b2442340358aa618742c68597084e00842b9856704be129c01a84bf08a2019406c861501a206bc4f040d98b9a287c51480130d8a279c3c289c481a31c4c35e8013035e2792032c8010ff61ffc2e6861514f6004a01ac5530bf629a455f85530c3a0ffc2fd83f90936116418885d709c62d6c2f940218c3a154c2cb869d044601940d1803500420ccc1958b9e80cb18742a9858d0ae6088c01a802106560ccc2cb8339157e15d432883ff0a522d1c06680d101ca2e0c28680650806175c2f98aed098a014c231846506ae0c441af8bb280cb18742a9858d0aea131a01ac065044600d4199832b16d900d60328223006a0cb45b940658c3a154c2cb858d067215d40d08415098d00861ff85530c3a16342ba859704460ce455f8035065a2e9434f81a301ca35945a38b4d050a17642f98aed00a601442328b6306220dbc010403587fe154c30e858d0b2e0ce455f8bbd006a1a7c66440358c3a154c2cb858d067232ec2f683ff0aea2afc06c80b501ca2d1c5f98aed006a014c028846518520c440a5817d06de1b5403243398d3a01a2111c33907fe154c30e858d0aea19442cb877900d22afc3c78793196a2d1c55f80cd01ca2fbc12f84a70bda2bb400c805300a21aa42328c6f1842313c188813f06de1ecc3dc802104462c625a3c451098d2bb62fd8aed09c62d6c6c34aed86220c5c173839f09892afe00b802917262d1c18b478f8672068c66147798aa6187434e85968673154c30e859706721a7607480748673154c30e858d0b2e17ec03483390d3a29a23bbca6306211a761fc84050d3a10ac5ce43398aa618742c685970bf60ce430883f90eee10ac6604777880a1a7624d831108ca2abc34e4405870611ac57641fb83aa1192068c5fb157e119406881fb003600bc18b40d18bb217cc0fa80d100361a8a1ffc05f0aa618742e987790bae2efc3bb878f07fe01a42fd84050c211de62e984a700c2003c3bb84ad084a0f743bc4bbf8ba6129c2d585d712de1e3a5d8c3d516291e163278e1682f333ac2fa8ce680ab01540bc46ad8102021435645438f0a150c53f406d810202140364ba98aca340a5c4c5ad0b6e14525bcc14518752d1e05f80bb0d2211442604b438a1a2ec2588cbd116211d4e3a98b791686086c5a34b79843a087c5bc44af8b5a12ba313c087010a189a5bbc0bd01760b4a5a2c3fd062d1d4e5a28b7704422e22391c753035e1c8a3b8c5610ee12e562a484970b49221601683e30e1622141c84b93810a021c34e4b91847203940504b8d8596124c2d24b7d99f613ea5b7c4a712dd2d861c587089023112c4084b5f8bba0ac25adc50504ea014c0ea8b558b7619b41f2803095a32b44003858e8f330b0467382d903fa1e62049c09304752d465f58bd29697014c02889f6865f1c2c19783908d03006c3404b41805e07ca598c5630a0918a63148030965b0f5c5724b1d8bfa2c72206c5cf081a1862533c04b14cd19ae4df82e70071189613482ba822713a408941cf8cd618940e747018ae61c02595cca50a1a31ca004c2410a1a0022002c3a300092c6e12b821696232c445e24179978e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4e00089a88ef7000456f47718002312a32ac0010ca91d460008c248e8f00043b8473f80022c1a0adc00102b51cce0008ae68e6300043c9469f80021a7a393c0011a391c960008d06819b00040664031800200c238fc00119d11c760008cec80cb019443682cb12811b8e16082c510d91a86376847a8c9b27742ce8b528be711141f645d392a6271a27cc34b0e0112ce2b2809d0471102629088fa87db2a0432643e985860b044a0436380020bb41b1803085ab16ec070c00101c10b365e98a26854b155c4b641e7886628e20d3c5530b25040e000811b1899030e0f78bcc818303b43714091820604e203ec1d90ac62b82031c11f0ebe16e4200406184f21d2202fc4a50c210006591871d00c21cfc02f80010e3a018415a873f0bbe018c25389251665018e000871d00c20ad4135873f154e1d1c21380db09f21a62030c5d3094e25f44c9400f813a159411d4003887a2b2435040019646000439885f30ea2000c22780910549000e59180010e62003c39f87510e662d8c37880030d1e1c9403084a1023e060c0a986c30e4d01865918751035a1c7a000cb23001e1cfc591800100070184031898f03ce000c19a805f953a1cca000c2cd087a1d4459181b1034e1c9467586f10dde1af4677868500021c9c160807d0d3100065918725091e17cc19380c30182017c1f685a305aa355439b84b31a6e2e3c124800119490b361f4800f01860304201845b059a10222f9c00f0ef617cc4c7806100c6079c001805f0e3a2c2c1fe833508b91dee06180c100c2017c38e82d5044110260308ca51876102465445f3965e1c72007cb0d0ea2003c56385d3035e264a007c0c301820b54031800f0c3a32b42f985d516561dea494ca6f0b6a25ba492c4270d3123fe47f89250a4624a2459c5b70b5a16cc2dc851b14362e2237ac0530de9224e1b9847f04ae2bca354c3bd0786088a328c58d0b1e222c05b80cb078e19422b0c4e70376141223ac3170626158457c40118022290a1d1c475075a26aa191c3a3064518a62ef8421155216c42dc82df85be18a221fc43f1125130606f80d317950f8e2fe8b5485db0f941f1803085130bb414440458b6a2ac2008c0451a2a02dc55b806f1ab62f9c1a2806f0022011468a80b7016a02e402f872304d62adc2ee88b30d522fac5ae85bb07ca356c13e8da109820c825f5c011008a345405b8ab70bba01bc3918d5b00be1aa407e8be78a2216425f2c0f91c0a04e2588c3f71a31194e18e8b10831f1564278820b090505260a48653025506360c7818d18612f8e2de8e0a97c30f94085441f883e1d825efcceb19e21cda5ebc83f0a4220ea0b4c169097a29d2582c04706311c3e612870e83330604582819897a7100c3fe84351005289e3fe881d0892289a5b0c5ad0b6e145a03cc079071d2bfe2a7854d14fd29c61d7860a8c5f159c53745cd8b9a37da15fc1fd057d05b60b8816d0212109215ec68f0d920af42d18cf68ad706740b744ab8a4e15342b54017802e2bfa233c5270c5e29c20bbc4ad0d310586256846680fb09a467586310de21bec09f80f30d1e193c6738deb05b201f411f8161095605da32ec3af06c903de347865d01ee0a2a5abcb5702922fea5a7c147169d1dbe169824f0edd08ce0fa8ac1049a08ca594c20906e92c96099810a95e32c944754a8b832a2b9a233c159091a119a1abc0bd184a177c54583569563042c170459f8ade3744346859f0fed1d766778ab085770d0455440f79bd60aec07b8d7f0eb9187e2db85ad0b6616e40e4861e9567127c6a34a9b89322f4a540c54d17ad18de225863694e3123c55948858b9e2a021adc35b1109162e015858a944b15944b649818bb62602039cd9900e524862ed8a708f2b12643ca47018aa61c020ccc1991aed039e0738b6087bf09ac1ef43b18abe061a0dbc3b1036d162e00c858a8fef0b0415e40db8bfa036a138c27116511d9e2ad89208eb7149c3b341938962289207bc19301ed1c4602682e7070a0c52379c19b1535079e2d581e68da70efc2ad85791241196e08e811705c1166e2cd81ab035e21ea2cdc75b0fed15ae2de856b0e22196c2cd8af08bcb111c59386d10da61b6c37985e515e1256e258895a97bb175c22885f08dc3157c3704bdb824e2f6a397c4ad12b5019e2ea872f16122be412d806697b709a45154aef8bb62bba5ebc49514b52f562ed83d5083519d62de867497a713543ca40778b7e148c26c854d00ed2de62fe83d70d7d08865bc8b8e839f06d4110803d039d0a9e15381369293151c2a7894882cb12f40b24bd189d213b410b4b8d8aa22e325a2c0511689134e2698ca8978f138458a4bc5884203e45e9425985560ab412c8416977f0acc36f49a984d626a25d9c7190b6a2b925cfcad31707133434c4b6d889622325b1c433066d2d6e0d084c68f1f10a43c74b59894206225a6c26b0b752c9e2488b2695f709e415645818b0a160242ec27304e22b9a1dbc447076e12cc57d446792e61c4c34786c908ce0af2421c85d108a0b04421485d858e0b0c42e494b875a252a535c5c114d52d1e00d802b02452cb6015802f16d61dc418b4b19823604541704aed80a21a8a55fc1af13591cee1d383648c7303fc39d45338a6618e415d479780921e5a54bc04901411a2634485f2950f0f941f18d0694ef312c4df85ba94df155c5fc4a478056) (q (ReplayFast.packedGroup 6 0x34541f18b3d01d219ac138866d1a3227da231c01b0181093e2f1809f049e026c22d81a504d602542bd85b509d60d243b980a7160a34542ae80e90b2e18341c7853500160d3c5af424f8bba00d413581a5013e17142f1843f0e46145c2c885b509da13ac12f83e716be093c1a788250a260db40608045021a254c44a85bd1a961bc437d86bd0c9e0fc448983a105b216942a389fa87cf13b413583e70d0604c406082e087cf04e439880f905a7291c4fb42a38a220d243b98d310b2106962ee853b04d6026c1e085e3013e116c21f85dd0e460a8c16981ef0846161c0c581a507ce0ba4333803087cf16ec13e8d2d05b5069604d809f07820f1416982a30e4607c40668423031615fc2c1826b0bba0a5414d83e70bfa16ec0d285fd08e218421f3c369007216ec17483e68847177428a42d3812a0a8e135809b07821c8c27684eb0546062c13e810308c50a8e391809b07820f14275878909da16d413582a303e2144414a829b019a062c17080c104ce18c41c8872304ce18c40d285e305a605c42358d7885a713ac276810302c606244fb804b05c10a8e04f82918bc610fc51f85188183075c14080490761027e04d85dd0e46027c06580c9077e1b942bc85d305a6164427684eb0ca20304062415b851a0a0204fc15b03e2026c2ee8291054614440f7809f084e28fa151c5dd05221c6c3918e190eea194414d82450dbd0a462dc82a3084909c63098260813f1c8c4bb84230b6204d416f809f0199056e38d85e30e4602545a582e081830a6c4be409f878a1dca04dc09b0522178c22f87fd02b6129c4f485dd0e4614640f881ef018202e406483a90b22145404f85990c1a1c9a0adc2910ffa178c22f809b0eb2159c16e87430bfa0f5c1988795093209c4346815a8eb30a442f1845f0136177439185150eb20ce2060c1ef0bba1c8c06085150b3316d427583e90801026e04d856705221664607409b8a320ce40f785e30bba1c8c28a84eb12a627dc1888a53013603721f4c12107d11d6625085b50cb61002060c7230c1e183424f86310b1a25c406047438326149c3ac45998c7223dc21688f4852316642b38291181d1c5629388d88b33166425382910d3118a616488428b3316644c0851903de1c8c38d80310672128408e89c48b330a442cc84a713d214640f785dd0e8626042f1872308c22b5c14d8339020625522ccc5e30e4609ac38a862903de14442cc85b105be178c2cc846108460a6c67c83388c53178c31485988137040c04d47158bc61c5419c81ef13021c8c081846112aa0a6c21147158bc61d842da84610fcd199e67c84628ca316d421242918e46109c333829107aa09ac3288715036e126452e80db0d1a0464170465187aa1f9a148c667084e2604391826b0ca20a4408c82e1018600c23f3c5dd083519461ea81210daa1a3467f860f0c1a194238ac51115ae04d415180db1b0d1a3602884008ccf304c31cc5270882243a318c60f0c1a163a314c5b50129186625e81b68ba715e428c446b81f605c21f4c11900610e962748a50851b09ac391811b12a60a341cdc1ef01290af6258843305b90a3631c8b14847f03ec09141b9891e124c440416191120b2c4ab40f7858a1e2c2568159057a1c4a06cc03b051901ee1628160807701ec06c81b90d1a0e6c11f803b08961fb201dc3a504d2172c0d78a9d099e1d5c30c803b0a421c4c07b8714874b06b4443439b81b2223434c823f0de21bbc347841f1bd6199c0ac81ad13c906e623581b8847f26b40d6885e83730b3c506407b8d1a01ec11f81b9074a1fb42258b6d07361bbc256841f13c90e961f483a4832712b40c943e9884e128455282cc874b09a42508ceb0de21a3c4a887f6837308fc346807b05820fa408f8a9d0372278c213839b094e12b44f28629186d08fe55f87e680f71a342e585d3047e01ec21d839b1a962a7425384ad0de2278c4f2868f093a285c53a407b82ea11ac03d423f858210ec1cd8a9d094e12b44f1898513c901ee0d7826919d60e6c5ef86310de21bec1d2868f0c9e18943fb8e17047e01ea2e9c5d30d322a7425384ad1382270c4c2c49d14ea11840f584228fbf027425181848d1b26140d787de883f33bc346841f1aa9200e0938a2a883f129c20f8dea891b12b45d6441f82a60cc2146c9eb035e200a03dc0df00f50a2e0ac848d0c05070e0e185188373271c04e8b58832309a42e28bdf19d61bc437786fb0736064434786850c9e0e94312828b1c2e037c0dc41258ba216946e886870e26129c145828d0c2e077c0928567083d286e62181451741277605b83c693ab014c38f496d87aa25b243fc71f08011b8e249849110fd036606c86e31359271e250840107b20c544e2c04d031124e60e8871e8c531284388818887d30fa44d682c71271000600086288d53000435443e380020f8a176c00105d90116000804485bf000416f470f80021c3a1abc00106ad26ae0008a8a8cb7000432d46f380021bca42ec00110b926a60008a2893270004543498f80022cb24bec001138918e6000863885c30004170496d80022ee24a9c001163125060008a768d4b000435246158002185234ec0010d391c0e0008702895300042544875800221d2111c001044502ae00080aa869b00041a648fb80023142436c00113a90f7e00083de845f000411742e580020b92059c0010165) (ReplayFast.packedGroup 6 0xeca07ec0fd02450b76025804f0311059e17d816685770bb41c841db8a962d4a0ccc4e50a2d059e270830f02b504c6516854b12ad04262d28b950a9629fa03fc073007100ce01984bd0606178c01984bd05fe156c391865100fe17ec27184650f26076c0ea82f50e66116c19c8103016604c4215818102ce0424387819906a104c60ec8a6702ce1cec366409195820de203fc033097a178c32882ff0e460aec0ed81d903aa0c34016807f08b60ce408180b305ba002c14f818302621824280809085bb156c186802d0b160b7421583510d9e1b143b7442b814e0d221a8c6cf0ef218fa16ec30d005a162c39183c514ce345416d8501030211c431f4163902e332a03fc0330ab612f415d81d5061a00b416e82ff0e4621742ef83e10266144413c810b0672162c0b1807f077e131438d430d8e461cca15dc7230066156c25e830711f60bd417f830d05ba0aec4d483b10f2e10aa15dc033097a0aec2e287230ab60c1c47d82ff0ca21b741388b5312ba18b43f942bb806612f416e87230ab60c1c47d850505fe199c1868133057610ac2ad8505057616a4391885d00fe031c064870504720d422bac5750c151b762478491120101fe03f80cb03ea1e4203fc7230dba1644398807e8dbb30746f382b08ccf1c8c18687328ca310f422587be80ff209403f82b088e30424387426584ca1642215c7690e110d460638683183d0b762f18033097a0bfc391885d060617745b384e10da60c1c17a86510e4a07541f186330856116c21f82db15260f241a8856705b910ae23883510e3610ac335465180222c22318c43d12b918a64468ad30de204444ae42dd911a0b7437881110e4118662ef87548c2706b43d64599909e1544448457f8bc612ba2b0c0e70b2114ee2ef83d5051914d631688348a5b1eec29287c68a2f139c1f44511855a144415543bd87860ef406645118ac2253a25ec5e3006612be011833888e31384391879288d70e1c52c446382720aaa211c2c70592213220ac43d101d103e179877a881315344ff403380660f9e1a783698f8a06bc475434f8a420b4e3e381af11d909c64218629058a0b2c49b421d8bc614845eb81ad11d9079e290854d120d06961ea842482cb0f740b2419f843a148422587c481831d6c204875b11f1028638a88ce813f15e428a409b816a2e6202fc5530ae61632019c26b00be026c2ee8723013e0284090811905c2093c25f803307aa113c1e98ad6806709ac391812102320b842ee824f006612fc5d886e50cd5028604f826b00be026c2ee80a1049e12fc1ea844f0519028602f809b0b6a16bc04f826b0e460c1439f80a1097e113c3b240a180be027c253892514b9027e02f809b013e1c8c090811905c20bcc1cd83e8813f026c06081e7078a0f0402f85e304d617743918341060a09c4182834109da0694170809f033e16640508adb05a5030604d805f03ce0304019c5dd04d61c8c090811905c2093c17982fd07ee0fa429d8b350b7607bc3038605167a165c68a803284ab1b5449c40c1818209540f3427184e20a362dd8609080109561358095052a09f2060c09b00be09ac0f382550bba13a417e80c103ce09ac02f809b060a1c8c59e819f0b2215ec36e834f0089067e6c88e1d033e011212ac5dd06621e54127819b09d20bf469e852c83cf017c04d82fd0bba017c135828d049e09540f3853b01820da401c83b387e616ea1d2c1ad05df06ac3f742a385922192146c72300be13b427583e90b5e026c12a844f084e079c2f1828d03e214442c889f71c220c140ee83f90abe18443678338851b13a4391826b0bba178c2e982b107ce299212ac5dd0a76177402f826b03ce026c5ea8255049e1c8c17e80c106d200e42dd830504e30e6c38f425584d6017c04d85dd0bc61c8c27484ed054616642e982b10c1e18341f38596849f17f41eb85ba83cf017c04d83bf0782079c2b98a9b06d200e4391857b01b6093c1cd805f0bba09ac04d83bf0782079c2b98a9b06d200e4391857b01b6093c2dd83050e3d093e13585dd0b6a14441588131060a1cfa0f3c09b06821c8c04d85dd00be14640f783b517aa171428a81a50b3212143f984b103cd01ce0198072834b16d432d87d682b71c7c25440db877e0f1406640c18af203041778514818315e41d9409f84aa2f4202fc09b0bba027c253805f077e15e42e98515124a0a8a02fc09f094e17742f1805f087e03042db89e90a2903062f1805f08b606940f7809f0136177439180c1054612fc3b983e28183178c02f843f034a07bc0f8809f094e026c2ee872307820f1406684bf033a062c4f4851501b613a417080c104cd036e31883a50a29017e135809b034a07bc04f85dd0e46017c0ad85150ae6036c21584c5049e1a0c231866b05bd093e2ee851503de1c8c309827105be103c3b9415b8136017c0d2809f0546109c2f4405f813606940f781f1013e177439183c1078a033409a84bd033a068c29d83690072093c16f85150b0615fc02f828d02b6012c0c0424f81360f0404f83b5094e2aa421386330b8a28e20d2c09f034a1bac13585dd16b60ac20d2c09b0e46146404a84af0af6186406683c5034a195c5af41a58e4604cc20a877305c1027e04d85dd0bc6027c22d81a5077e15e42e982a30a2906962f1809f08b6026c2ee8723034a09ac12781ef0546108c1a487730022))) (q (ReplayFast.packedGroup 6 0x1b74032841d033e105421782c102c2079c48285491245027e01d80330bc6027c1df857903b62e24550409f87ce019421581d703a200cc2f18723013e1504137892102630ad4050409f80ca027c01d82d70abe165c2c886050ace04c4607409f80ca0f9c01d83c5085607440eb82d70e4607cc066857b013e0c6431b409f878a1c8c066857b0a32027c050898103bd0c664c0831883bf077c01985c51a961bbc3428a9d118225ec46a41f380ca10ac0e88033059e122401980c703e6109c31b852d0bb6068438e841a891300cc03281d1018e07cc0eb83e70bc61c8c04f80a11952248422d442b8066178c4598aa08263109c01986370bb604c220ec0330bc601f21f3c3e704df00cc2f182b50c6e116c13743e780ca00cc2f1807d07ce019401985e30bb622cc15a827d04f62d1c0eb871d02462f1407c84270bd21092137c033083905860198b530b3a172c2e389a108562ad44d2406580ca0ce42ad80330076178c391826d1716058447d426d84da09bc399406580ca0f9a21bc11f13a510be46c852111b5108e211848910ed1056475852111d9101e2258414813f178c01982b480cb00cc04f806500760eee2f1834d8e460d2615a811f05eb09f4148c30505e61dc204fc2f5013e121403280330e4618dc2ed88b3052218cc2fe83dd0b7613ac2768953069a0b74140429180760bd431b8427013e121401985e307820d2414882cf0af219ac2c083bb014e0ad421b8c9086f305941ee81d311390bd65c1809e85232a143ba428b8b722d4208dc27b0506046c3b8410982060a02050c1030ee209f204fc0a1013e18c42f1828b02122334161842e813f0284032803b0066178c391809f16ce058617a8378813f19f404f85cb02c22d4a0edc58b0b2106e60dc82c7058224b20dcc97f058624ba050c0a102c30424466812585862292084c2c70582228a050c03300760bfc1e0828b024a076c21e8406813f058429282c301410196032803b02120bf404f410980ca218c03281b90075027e24884931061019613880650066027c01d83030ade01941488033013e00ec36982ff05ea0d9c5b383030ab618b4263860d0dda11ec31b8108852300cc04f803b16ce075418180c703e60a422b7c5670c6e303a084c5bd15a618a4446895d079a0f2c3788a4d02122262203c56f080e2b4a2b7cceb0df6193c5ef896105b110de30f89631915101e20389310a8e24ca203c54b0a9e269a032c0330bc60ad4032428b8d8a2b4c6e78567084e18dc2538aee824b25245488a0e80cb019431a85f50b9616f4138882b16a6169413484270d0e1c4c09284071069019621b82710c3e00cc167803b0c7e322c032866704d217142de85a50ade373c569828b0d0e1c4c20f84a7084e101c5ea89168ccf0bf433e406580ca149221bc43704e2199a362c5bd0b8a2ae230fc81f0c3e09ea333c03b0c7e028413486670cfa076c1e08591087a28fa333c5c50b7a2d4c21381250c6d18fe0d688cc80cb01940ff8160886f1a0c019843704da09bc2a0813716c214b451f443784f610dc13e46398af61462050c06502c202842a585168c6b2c4c42845f5806620a221bca47086d15865bf871c8a5b109c31b85db1552146a292c033116d145e21e8ad2885700cc45e41db92ce25942a58a4883730bf4195416180662282098c773116619b418c40a1806622fa032c033119100ee01d85e30856145c050803b0a4a16f4417806511e6229c5c686f10c6a14b2050c0330076149428b80a1061204c42e381b9114e20bc47e8b650596076a098c1b9132204c40b08a1f0b9610f45a945178076149428b85e30855149601985e3018201f615a807c8a2f149401d85170a6b22c4165883a8a2f145c2e5803b0a69145e292803b0a2d14d629289271162297c41d45178066231a215c0230181028601d80c080cb00cc45d403b8066178c050806505ae00ea0c8c4a1023e0bec031840107b61c92032c0a1032200cc2f1842b00462d9c184856103aa019428b88bb0bc6008c2de86e30a6a15bc2b38bd88ac315844a6854912b115862a58551143112f62b78cef099e3552215c0a109790f8e2b286b081430f8c16b80a0876708c42b040a18a0e149c2158af10142111c1d9446999620ccc5cb43e3888e0f8c2f1819106122d9c01180330b7a075423485170a6a159c5ef45358a321d9c4ee81f28a2f032c2bc81f30a3111a6450882908d222f2244c2cb128d0f8e2238527085633ac2fa851686f30ad4059419186f20b5c1bc85e30066064404f864083230de41f185e30046141c41986390066239445f819111a50f8e1bc80330bc6027c320803306f2027c2f1802307c6180431c8534813f2d9c0ea872309c2176c459809f059e19ac2dd83e10c290f8e24783e30b8a227c3268c551156152c48d43e386f22d9c0ea80530e46138401985db116612241f188c30d3118e616582c9114918b62c7858b9c061462244c72306f2176c5b380530bc6008c270803303aa22cc1f188950912237441e80f7123d12262e584890b162d4c2a5882701ee22b22c5c2c50586209a244c8a31056235c2a582cb0911145e4578923100202821bcc50706f22bc2288c5e30a4e00ea25ec03308e3178c01d442b806623121bcc0330bc600ec31c80a106f20ece160819086f300cc45d852711890d4627087230a3607bc0b3430d8a02) (q (ReplayFast.packedGroup 6 0x179c37886db09fd0a8e1a581fd08fd05ee3b08353091610ac245817b153a0a8a0bdc5cf02f6122c2f98033085d012602481868be709ac140812115d617ec57b879504e1173e245817b0066131c2f983a0885f131c217844b1671122e2e7848b0749173e245886f0adb06bc3d1448b892205ec2a680330ce9081627484a882f705ec3ba817b105a0b14466417b8c5208140bd8521120e1d1c54e890282f7081424588bd0b96179c378868f106219d40bd8deb11a1122e10288bd0b96238c2f387610a8a1eb437d864f0de21a3c3cc88d0840b153410285210c521d842458497835a20ec3a3856d1069122e314841f882a1d1c2b688e6840b08144318497091620a441b85cb1056107c2f342058a9a19d20f1c1e3040912ae22384aa87df04341f742a189320a822e3c1d90b8d167e160859e8aeb173c525436385822e7a041c08306c5119e21e846688f7173c4ad4115805a04544d440838106021c23d44418b22113435743fb88820fea15dc86d057509662ef81331461085e09982588093012410b455589c6155423f857500b516c61ea8619061e0bec2d8411d894204740c441a183420cc20edc1db0e2a10b440347db81d208ea3ecc8a90aa224023b0c76115ba1f3419c42178ce62a5c05b82168f9b1d2c084c5b709ca139c084476186721d841358b8b050204543a5872310e91d8619c85e3154218a415a85b30ec11ec657588748c6b18d43e647ad95fe22bc2a88904833f2f8c0cf8ad285ab17ec16a40a38306062402580a28f5722942a588ee8f5319b437343b181020ec23d3c60d14a11e7e3e78797835621123cac55901c20214339479184c23072373c1c10dcd1dee24e893482c3012c0b040938abe024a3bcc8eb11c60fb4472477585820b2441546b78d221adc52e40458b6e01123b9c6d504f607442dc476f83aa1cca3b3c0ed078d176e090896c86f3176c1bc474d83121d340c143f58ece21f416289bc85c30b841fa476b8b8227ea3b4c9d310e51d9e16482c110d51d9617d83e88ec3138c2aa8b93016609ec17382e90b5a224a3adc2f707d1107622d841c8eb31a9424147538ea6189a3aac119024219b4018473b8d221cea3a9c5b50ed51d3602680a28e8f15cc27487748e8707f40a98bb28e5706bc395473b81c2093a395c7f9035621f2393c4a70ace24a238ec151028e2da235bc2f307d11a1e1fe85f48c631c743d8419382c604ec3a440f5832603d213fc61504fd17d634386c681eb306462e80f51745142e1878630883f107c3774163859e058a051c189014602d467a45098a16142463c45e98bfa2c3a29cc5f50bd1085629c82148ce72e4411a42578aae1adc12b83728a271214339886286ff11f41b6860f06fe2a342894721828e30ea38ec1ad0ff119ce2fd867282c712fc0b14715888a076a37fc72b08f90d861b086fe8237290c02182808143046c0e881d701411c3e17d8724828330ac0a08bc08a5f337c2978c8e8deb295c0ec85b716611bae49f82808b2b09342ca46ad80a61ab2268c60d09a111362a98596867717ec2748bb08437086c19d8752888711344b484430fb51b9601683168893112422387ca8dc71b8c18880170d02047c03189d508011b8e25084a30621070e2b981c30225198e5598314859b198c16645b98ee216e2331c7fd0cc51b163628b810a122e1a25bc8b5057a22aa02ac0550e5a1e9c25b87a884af095c10746d389060dd404380e0828b2f040a28c5681fb014407e46c780a20c5a362c50b16850dfe1bf87888d5b1b1c18b452f8a5e3392343c02d003a048a333c70305ce075418b428380a2014c14145618b6a16ac2b04663889210c440e46558b6e13ac27685b987d209f22d8c8750ea22bda150c3d705420b9c1c9452d839a13ea292c5b90a4913de2d8852c87df1b6c35e84f70b420fba2b7c085010208e2049c6ad0e62024c06642f985f21c942b742a187ae0a84198463f835e1f8a316c6330c5918de0fe86248c6b06a4420463395b20bec059463185f61dc2316cc01023e1bd2314c5e3056a00ec1678cac8c3f06bc3ec45f585820b1c49d45e992860b0c4d7428b8b5a0a2a2e3cadd0ac614142db85c68bcb30ac0a58bc08b8f2e2c47d45b985920b0442945b185920b1c42043df8b620f7a1f6c43d07d9030606088fe8b17149c2f2432f804e0cba2b7c2f90e8d064656c8190818713b406140638942018a2a4c2e916210d6e24d835a82ff181c11d817f0471089e24b822687bf16d41ef432f8036263a124c49b065d0016124800481572e4c05540b38166046a26ec4dd09ed12262cd854706a70d4c0d6866286a721dc0d787aa85470d4c15184888a8315044a282c31361150616382c11279131e26382c905821e7a296c855059624ba292c97f058a2152263c7a1058a1f92244c353136510e656c8654886f10dc43782cb128510de16382c9109110ae21589af058a21ba217c42f13760b1443d442f85920b04434442b85920b04430441d887e32fa1f3cad905221d7a0a0c14118ad0efe01c894b08490d26247899e86330c2c3b8426f891e26720f9c03b0ce9079e01d874c83bf128421b41db900a10e4519416184622a3a032c44f17a900ee032803b0066178c3918349067104c61f489f6813f16e42d6859516c1019604f803b07ce019418082f10066178c391877115420744098409f813e) (ReplayFast.packedGroup 6 0x15cc31385fb006a030c08e815a809701ac19f804b009e1b3c0cb406b80d6064c04281bd103e1ccc366877b098501ae0de8aaf00d616420c9c1970c1a064c01182dd067d065e0de820f155e207c2bb85530b1d064e0cb81930c3a06f4332820f103e15dc0d34197832618740de820f103e032c2fd85531a060f1a0c9c0b7155905c624789a282d710a4258848f079622145e487130d7a04fc5664163859e00e209dc13b027a006405a8d14829f1d240a68151169d050e38e8a1a8237082411c404d856a01342ea811b0b5e0b3c01c87290a360ebc12d8b411511046e15a804d0baa046c2f7814302c616d427084eb029e014c18a83e30cfd058e2ea85610d11050e0a1804d11660a020a7c4590235050e391827904ee0ad402685d502361164575812105c1046e15a8355009b01342d9811b00bb0b3c0ae404d8e460ad40b5861d009a01745d581430dc22eea0a1c2b500ba2eac0b5831080bb013413a816b056a01742f680530cda1a8c51d831481eb311409f8c1880bb013413c8a43056a05ac02e8a3b14ba21cc09d817101ea01a4073814303250176555831104ae0d6c09d805d032e058a07ac2cf01e9013615a861d02d6053c19c8bab023e1b842508aeb0d021d34250811f03122af4026809b0575064e43981928287050c1a7435d80d20d2a0a1c2cf0285053e15a816b029e2eac188414f829e0ad422c835c829f05ac2fa414396ae053c0a18b6881eb12fc07a435d8c3a0a042d685f0861b010c053807506ba0a0405a849d1445095e00c86e482fb18342f8416b856a02b42ad861d02d6293c5d58a69097e128422c8d3300ba298409d8061102e1cb43dd416b856a05ac2f68a7d08b21bd430e855b07f2142c17d830f06120fcc18685bb08ca21d41d2864712e204f408786ed021505ae15a861d0ab617c453085a903aa076413c8a6902d605f41b68a050706095a1b6c1d906122974556855482d7156c534861d14c207642f885ad0b560e9426a8387081234cc252897102d6043c1b644098e1e29744b8813d02de042a1d2c95f0d6a0c6a1aec0a703110d2e1a587ba832f1d243f881a9032d0d3e3dd87c10f8e194c3cd434b835e238218ec2731a810aa60198370802334540088b3d055108564aa804f03aa08543c9431985a2364411b42df8ea200c416f801f03a508562da85af09ca085210bc4ad092d08562ef8751042e00c2108c5df0421074e13981d280d701ac29b821518b106ee2fe85b0812306ec04843018232176a164c72b0f950a962df84088227123c48a40358bba044c240803482b317640ac84510bed05662ec81588513121c48640ef812e03ba125c02b003200b45ae815b08b10846139874e835720540d588968343002c0d0821084931a4c18a421f8c320a92108c499042108760e4867284230f5c37f42058bf608120fbc20b0105074e1f08b24830b02140408236823b026408e415984d6009405d8b7708c504a62fd82890e01032606380c90af9028603c8159094618a42fd85e3030a2ea42c4858300da04a4050418580f2056431485e3043e0d7404380a082b313d42f18185078211c42938158830b074c314807909460d3c27481130ae616445378683049638943a2818483a7178c0acc2cf056a32b2050c2b50141020e24e81d3010501860308b0a81ef178c2258882813f2cdc393880c80f301e431481c3043901e62f183a50c52155c2fd84f500f207dc07b86ab0ae613a438081130252063c1a581fd0412027c23883a51c021bc436d81590bfe18042238a5b07420c641f487e0813f0f042c8809f0591056670086ef19de1bc434781590422339c18e4211888e06b40bb885882b338043778cef0de21b2431483a502b2107c3c589b482b3263442a897f02b2084207bc2490b8a179c3778cef00f203dc292878b102109262e285e70df6193c377868519de1bc434781f7043201e407b830105b21714314852901be092418ec1ad0f16219a180c5c50bce1bbc677848b0bce1bbc67781ad0b9a216207bc301063a03da245c1ad091503de4dc887901ee282218ec5cd11d10c0642a81ab0fb90b265578aa08493339c338897a83ef18a40e180790b8a179c3778cef049207dc16385350592173442541f78c6a17142f382490dde33bc31483a50e6e159c0fb8613059e0bb6661850f18f907de0fb8ac1038e2a62124c79f04e219ea03cc629074a126c3a9824907820c0417683a50c52155c24d835f00f202d431483a506be126c24942498c520e941af870109ee289430c85c50bce1bbc6778629074a17cc1d284f508e217142f386ef19de1bc436d86290492173c35082cf063a330a124c98b110a092431744f789ee18a41d285c50bce1bbc67785f28cf7153c215882c89ef13dc31ac8b90c6a153c33d46a1835a216a33dc42b10510bb617687570b6a2dba30cc35f09362b542ab83dd06b22b144b7819d0c320e3c04b82230d4a2ca230cc5570b062ca41de45f38e6e1c9c6aa45cf835a215a249cb9b0d4110be25389288857124c33a42ed8e3210ac10582ec84930d7c2da84d70b6e09242968280885729bc4b785670cf5107e70086f10d1e0dc4312856703fa2a621d2c4f5083e0e94418441f8a9a10ac290803b083e070c217442b8a9a05ec0e6842a892f12c444c448b90b61e2c44d442f882a0b2441d441f8c52125c20f442b8b8a)))) (q (q (ReplayFast.packedGroup 6 0x1345db860d17b905360198e008293109c62a408b81160a8c11340d18566176413580ad02e60a0c35140078c3a154c2b980d1000e163a09dc4511481043e22a810f0c621154227810f103a12c418188210b7e0bf4405854d09220ff41fc818302a61fac2cf87f8821f043c0198303027601e43e2413b821e00cc09d410f8606043c2278819084e04fe08985ea827711541a6410f85fa043a089ca830ddd043e21385eb0dde33bc2278113021e1bc436d854d025724741f341138dde33bc37884c7054a043e6f88806820f152c33a410185f20c5a072c0e5045103d63318aaa81e3137c2b4854b03fe09a4299406f8ec22ed403787ca81d702f405f8b930af9035e5958cac80bf02ec0ce805f0061023e06b832d011d02de07880eb050a02dc314811281e31b742ae832b149e0a22074c5fb17561f4205bc6dd01d60a24074835f0aae180405b856712520dd425381fd1aaa384c31240eb81d60cac36e826f0bfa12145ba87d102e202841a440eb975e044c26680da81d3123c46940df9c021bc437d868f0c9e1f7c16c825f02a60afc57440db80661d5a06ac559047619e404c81f6819f16cc2d382b3177e00440b940b78ba2180430b87130d1e18943a18dea814f16bc0534073807201cc6d08172816b1f442aa40ab942606bc41140a783b21d2a052c4870e5d0246181802280eb1744246405f8b6a16dc085405d87e60c5a025c04b0e95016e1cf8d2a803b007402e807101723594335404783b21d82004c2b30099001600282e700120dac1b28465019602e41d7855504561642004c55b05ce00140238591075e2c041b385050ae602442ad8005008e1644580850500a60b9c1d783670ae60c6c30e808700b6017c00483d7066207544a0872507d2178420c86ca8013017c02d82e7000a011c2c88b01075e0d9c2bb8573010e156c282805306260c9c18d861d0c1a264c4a0826d0e4a11f42f081690832088c5f080cf04f206346398c91194a329c0048cac80bf016c2ad8005008e1644580850500a60b9c18d861d0c1a021c117805f0626116c4c98bcf016a1bfa02fc55b000a011c18d859116020b9c30e805b00ea14140298087045e0cc418181a10136117c054805e80eb021c2ad8005008e1644580850500a60b9c117831b0c3a0b34181843e80b70b9c00280470b220ebc1b38b0103c2016a02fc285055d016e2ad850500a6075403a404785ce017c55785fd008e11cc2c0805b06ce0764062405f810e1d2c02f830f0f61017e2ad874b05ce11941b384e70b6e011c23c81e10dd6119405c8307037e1c240c380c4808f156c02f8505008e017e17385b509c62dec3d3837e808f076400280470b0a156c17383af06ce017c58e8a630bfa160423785e90a2609442b3816100a6097c04382670d0603a4053894104da02ac3658279158609c411087a10f4a170405240ab81f209f414f82b5176a04f2053c0870e49029616c8d090d2e1d742cc40478ab60b9c5578005010e1634023805b0c1a032c05c83ad054211f453183e51356099a023c36709c60352002c4d5074e182c002804708ca014c03ac0830671011e0fd84d4800b119402983a7010e0b9c2718047021e0e8c0028413128100161d3860b0ab6138c002877714ba156c27180050eee17ec2028075010e138c2ad848303961d92002c04701560e9c305847708ca138c2fd83a3010e156c193834306820f1406d810f0d4a1d64129820d047a1c0c02580a5000a10645fb400581e2100c0c68143000a333c64e8ba71892037c0a44005800a04ac32f8d270d2a18ec33b8b9d174a1b14191400596d2310461984c10009011e20285fb008e01d62c18a58808f031c23284e30ab6120c0ec8aac808702dc0218b03008e01d409d4047816e010c075804700eb00cc037c1af11e1011e5818047016e0a1403780a718d62fa403a81b5039e09040f2407580ea31f2075c27900dd011e05b828500de2c0c02380ad1ab6345419380b1017203a433580eb1932325c64d8c9505260a7c14d814d072a19b46388c0d0a1a03e45f28031080606cc0f440eb9932051c61c40b780de010c15a4009872a0022037cb03195205340a38c111876198407584d2808701bc58180b7195205346088043158e2f9205bc721195101be581835500dd01d66668101028e0a6c623406f814e0ca405b85ef068e0acc03a813f08a601bc07a86690d72110207ac1810502062424e8107033a03d40d78a0080df02dc19483470bde029c03782790c8a062209fca43061902de1598329014e02dc09f81eb030104ee666814d183501d609d845300ea358405a8019026d02de33486b9016e02e4075861d089a307a09fc193027e051c60b419397f605346214101999a05440a68147174a306c0808c4682b706b44a3406b806a00ec01981c2806b00d431485dd00d504a62508a5d17860f6c3a6406b823e01ac25084f50bc627dc09480a3948e2de405141298bc6047c01a862913ee07341358ad903a21b5438f8bc3084e2c0c0af85bb09ae056a035c06b0b6a16bc2db830b15b2196c529812882b72df42f5412989ea19fc3af406b80d604a40ad82f715b20c2c25480a082b70f0418583c300e2057a094c30b0aba04a40358b4d014104a6302815f1a62165a061c5790a3d02060408087071d01ae185806b15b21c7a035c39b014100d60e1812909d2) (q (ReplayFast.packedGroup 6 0x13e0e0804f04f21c8c2dc4049801a177c00c83d50382029c029804904d6098457b8a95062a159402d83fd0602108420d869107a6020202dc01900a607c4135827d0536147402f86a904ca088a024c5df00320f540e080a700a609ac54a80bf1a4a0c0438d876914a6016a006c01900de0f540388019148605cc00682950cd5003600c806f04d6029c024802d148600bc2fe85af0c0e177c28f800d163608dc38881b702220692024c3d5009201c62fe85af0bbe02e4054817301860a5414d83be809317f42ef89bf1512102c38d81a51486044200cc07103be01c400c844f05fa09ac03783d5012e1a3417986df00922bdc06680fb09da0ec2024c5df0c0e17f40248673166a081c01c8657052e1092066c06f05fa029c13585df07aa2bdc2af80cc812f01c400c82fd00de177c1ea860f0c12025a00cc44f05fa029c135806f0bbe0f544e982f30a762f0c3078609060a00642b7896d019901c613582810abe01c42ef83d507fa108207dc3d515ee1cfc32d80fa80e315bc053826b00de177c1ea813307fa014403881450cda0c5401881c9096608e4073835c828b17f408882e70a61025e04b8048822305cc5678038814f09ac52b826b014e2bdc2b181d90ade0662077c0ef04d62edc22883d50d1a177c06782b3177e05640cb40ef88a2177c0be40cd89e61b9c04bc01b04390216241865d08fd01c602087db00e101be2ac85fb0bbe0f5413586d5066a0cec27884ef012e0214037813303a6017c0f080cd056229e41688374819b17ec560879106e9025e2fd83d5066a13bc278826b06761b542ac811907d2349405880bb017a15bc5bb8afd04f20a9c4ec40858e3617ec1ea833509c613c413586d50bbe0b5456c826b0bf60f5419a86d50ab2177c04b87350e360b54042806d0da60fe42c040978bf60f5419a84ef04d61b542ef809700de074c0b6846d043e1da2037c06f05a9025e277811907d201be39d8b3e80b703ec0e9819d097603ec0b781d2803303ec0e983e10266177c212819d00de0964227818b00320d640b740198032016c03780fb03a6177c1f0801f04e619fc140405b805a04cc01280fb03a6177c1f08425033a016c066825900de113c0c584530682044400f8273005615942b583ff08ee0e3c4fb823101de0ecc2bd86e680b70964037844f03160d042ef813301f6074c1f08425028a159404b81e100b5051603780fb03a6007c1f085df003219fc12c845313ed03be2ab819d003e03bc066814504120ac411b8791070a0dd20a2c6f30d3e15ac23b837482230d14518406f80de03ec0168019004a00ac28082de81f704cc2ef8a310222113c00c8025005a0f8401581330bbe09cc2128341028a051c15880fb00de062c0a481f5040a114c213810d016e0d4c244815107ea0e84019878c82a302dc0f38a6b0355052601680c7019607c44df84c515ca0c720a3c1a30cae364412e8590828b04441a283410bbe0f84099842504e600b400c827906ae08444ec8173156e09840d18d910b210446016811102321b1a078c145028e03c2088c0191ac20f840998273005a177c0888357042205cc5e38416822304cc2ef8a3105662952078c15116e5037e00e89be8013114422a800880ef01dc3ce81ad0f9d01de0d78796804316fc3b540138a9a1b6c24a83ef0fc1001e03b87b9000e1f2c00987c5014205343778cef0de200cc19c80210f6e037c4b987b3099a25aa03bc0070f96008400987c50b7e1ef42a68491054a1bc40a687b5097a33aa003c0070672008400987c50b7e169c2eb8bab0f821ef42a684910ae9001e03b87bd0922001a03bc61d0672008400987c50b7e128c2ae8a2f0bd21f243e1854700ea2ebc3da40078f720ce401080130f8a16fc3de80770a9a0a943e38713175e001c3da85d11a12355439b8df1091a097c25385670f821f0c2c889810f1230da03bc0130f8a1ef42a680210b7e01dc310834b0c922ed43538d590f8205243df40218f720b043db4013802613843e384e30f9215a42db8021037a044421380b70f7e03c41f886bb175e33bc39b87b481e306f40868baf14ae1ed43db80f10f65004e0de811102c21f042eb861d0ab6109c01080b70f7e14140d983eb00260f243e185fd0d1106ce11286bd0da206f42ad811102c21f0430e80af0696109c01081b30f7a275c5318b27094e12b45f687c28367192401081bd0c3a1efc2e080b70b8e128c3db87b3058618842a58a2f0f91044601080b70f7e06f42ad8a410c3a1f041e58429022225d2010c1bd004204ec3e04021837e06f4181834b0962072c2ea87c702c206cc3e480ad0041072e0de81611ab106fe0de8303069610c43e08427148106f60de81bf08920c0c1a541bf8f96223437881bd0f9616f402380910f361ecc5c683090f7906f63e581bd0ca202dc3e587bd037e011c3d941bf8f96154456982c30f6d06f617f84ae83672a8c38987170d7a192c0d9830306120d2c3de8431164d06ce3df80b7079614aa0d3c55b00cd05860d3845502c20ce20d3c55b084e187405b89750d7a315447281af0f7d068610a84e10f25065e1ea81c10ea90176174805c8237156408d4115804a04520c9c4ed07350636135828a830f17741a8416d8ad605b20c0c327088505c6029866681e30b0c078402180421cb20b4c61d0a7e1b84026862c82c310e431982b304f2) (ReplayFast.packedGroup 6 0x117c349401780a6009c0438b77002e077401c849f0aca016a016c09304d6140404a8515052a00b4127830914e200e40c3402d8e46024c2808095052a14540ea826b005a18540b88038805b024c2808095052a00b404b8039075e26fa04bcd330a02024c28182b3015a1e4c22e857100d1024e056826b02e6024c2ee8a45055607bc5bb827b048a026404b82570a02092c68b409983de1774056817304d6091404b82570342190422e8469197d025e13581670021024e056826b012e0aac4ec85d90125025e13580970bb20ab46ae8bbe812f09ac13d826b1aba0ab42ef80ad0127001c585820307fa1172015c7230261006e015801b02022daa046c2b308c102260a780068103086c0c0407b832a156c3828b1b04c6163a03cc6d50e3d00260048b1e80b30df449f403f918e246409388030962168c206403d88ae12fc396403781e2001a012c54d09fd00660d78006802300940168773148d000e00880190006171403c84f508e212442a684a10a4e0ee42f386f10cb20dec0448870802301bc0508a7f000613d42f180d900f218a4050801915b2004425084f50bc6017c001803708be1a3201bc0790bc6000c00c80a109ea017c3148ad9088e1a04439855910da03841b9847f0ace07f415e89ef139605e44cb401187b60f5c1ec8011023a00c200cc003003200dc1f68527069500de00184f508e2006423385a10a4e10f42f586f10db613ec01b86fb0c9e02dc3c685ff03621bbc34283cd0b460284314807900de29fc01f803d0a4e0284314807906e20edc37e84b505b234dc2b384a704be0a1c0c780a70f0500fe04c8998807b119c293843d0bd61bc437d864f0dde1a142ce86290a52028405488d080330284480803d0a4e006201ec00309ea11c200cc54d006e02dc03c817500de111c2c583b9095617ac3be80190de21bdc20186db0cb218ac26e878506ee0dec19e839d01a600f40468707064900de05b8003014218a403785e3087600fc4f6898913c215342e583b9006e352c4fe86f10cb213e41bb403f814218a403c803f12861db44c389df0ab2172c29384670102352c2d083cd0f1a27bc37889f10bfe1b6c347849d02ca0d8427d8731135e073431b8234807f13d428883ec8007000c01f8059144201ec0898b4880f7000c01f88e680b30eec03c403f80f20eec00180a1007e076c48183370de21af405080b718aa240201fc0b70b7a153402c803f16c61bc42d282c111a50166485854d016e23541608516807f17243ff842d113d006605082c10b8a179c3778cef00320fb46f889d080330b046f889ca800718a400c877d0e8e01ec00c80b7118e1cf42e289110a9a10f4001888d17be1bc437786db0d7a1a1427e83eb007e168c1e883cf1a6e016407181b5025901ee0ef80788033028403c806f09ea024c4a18987003227b421e888d0dde33bc6aa878b094e27c41bc807b13e5024e03c81df00de02dc04b809281531a3c160897b19ce06c40f182d8812701e40508a7f012628dc4ca85210efe1bc43ab868f094e12b451a849d14ea27240a986c2812702843148079087a22343778cef0126266c29080990b9a266204cc88d0df6193c4c183710d32385c2b384a704be063c0534093887a22343778cef00f202843148bdf1aaa1e2c2b384a7031e02a416089cd093a05941b080830132075c08d8092815318a421e8bdf0ace063c44686ef19de355425a84a70df2192c147878b0df6193c050807903620b6412f8243014e1e0c3c08d70814f127406a82dd0105025e3a386288103149c1fd4071886604fa037c0710a9e178c03780810066053437886db023e24744fb408180de01c410c85e3056a18b2037c0790a9e1714019821904e22f8c037882d00f205343778cef00de153c4158363099625ca038c07101020b0c042c2c711990206019808080e318a40e18070810302dc2a7867480e3028403885c5016e153c27a819e80e313d4163807100f714843bc407189ea27f44f9841507d901be0ba80790a9e0b2c019842a80cb019403c80330a9a1714248827117c501962f1806502b62132032c55106de223c21185bd0b4a1bc441c806500de145c487406f82f62de42e185e700660122032c1ad140e01ec4db405f808200340244041823e0104027c4a10305010608f800d003212845db82b503d606240208203000d0126164807906a500661828303089e00341ea81df0032009405880bb1a2a04dc02780bb004a04dc15a8b0b0e8201e439c4019803200340e882f307d20bd402482b4809f175c2104019803201262eb86a68033003415a844f031a09ea008c02f0ab213c41058084801b0f542ef806f04d6006400682fd089e0bcc02485af0bfa0a341b58039009e177c6ae8afb00a6177c008404f80a6177c56b80118266051414b801080930064037826b014e00342ef83d50382113c3d48ad702661854348805305e634940328135098900360068019014e03bc135806f0bbe0f543d480458182290c0af400d8032075c024805f001a084413c8018801b09ac0068af70bbe0064027805f009204cc1588071004a01140cd8de70aca0ecc18c4071822e294a02fc00d009e159424f826b12da016e04085890309013e1ea826b001a2a54053831480930f542ef8019001a09ac54a8af70092127c24c804f0c1a183c130827d053614746958c230b19))) (q (q (ReplayFast.packedGroup 6 0x16c17e84f5006600ac04f805d82ee00ea02dc00100050166378814d00050156017800300de05344a182a50de1014e17e803c805f014c0a686f1006600bc30085ff0a82001c2228a5a80a7014c0dc402f8bfe13d401e82fd000600cc0a686f10db600bc1f3811f0ff612840514053850a000a028c42f007501360268a10809f047c0318bc302521b8c1488254809b06bc410404b860600f6000803c808b126c01d403d8afe000c1b4403b803223a201cc001009900de3c78a7b1be100c6294803b0586041a017c065086d00b606d8217102e06a450040238002008c478402b880e01bc3ea401d82c6007470d8a88804f02dc2d240238ec6156c055807d116a008c1638303016e24542e08abb1256138c23282ff039a1dbc484808b107e1dec02580b48047008c164401f975e009c00f8683153e031430e855b0cd6069c017802b14c200b4018402b805e009c00f8683153e0314335861d005600c6235876680571874013801f143a00bc01886831ab602bc1a0802a8063075413c87650bf20d045c2402f834e009c00f80c50d06257c54f866b0d6a1194366861d000a0e0c52c402d8c3a156c23283411025009e2ad861d0b2e163c0138a6106aa29042f885f90bb209e40268d5b038a00b400f82cf000a1b32016c0c9005704f404440278ab618742cb8baf004e0d0402684590c660ce2013c55b0c3a009c2c78baf0b2e0eac22982cf01be2962013c55b0c3a163c5d78597004e114c22885d7170a019c304855b01d60e1c2688d3316d61a7423240278c3a156c2cb8341175e182422c81690671007e2b18a0b0c3a158c27184e100f6009c56e81d90f9a007c56540278c3a138c03d85af14da0e34565401f81ce0394384401b903606bc50140158a120bb2008c4cf19a1002e181800186960004056800b0bba004400a829b1611005627085dd04d605cc549895504d619b41fb80fd0e4602ca008c00b0bba02b41358193002a05cc391827b003e09fc008831e802b002c01781930bba0004135829b012a16bc00d8027002a00b418f40278016000414d809505d6006c5a285af0b6a1774018401b8016000414d85190ace025417585af003600bc0c985dd015a09ac03485870b06009c00a87230a7a19bc015831101020ef44fc8135096d00c61358028805f1774056826b0566034468b817302b20fcc32a85ba8017002c02880ad000209ac5d7802f0182057c19c811f0d46177c14f841c805f03e4028802314aa048c03483f7061225c409c85df08360ea461184c5016206ea005c00104d62ebc0058023005e09f40ea8501175e008c056826b053e0a5c164803302be041430a80bb0d661044666402f8ec20b22005cbaf015a000413580c102be255414f866d00162aac140400b8002255414f80ad175e03040af826b001600341ea80298d7e0a02005c00b009e002c06080ad08be01a452e80e7059a0f4c2f28054804f014c07a401f8cda0fa4576401780ee01bc1a940158cda0b5c4fb8aed162e0fa42b2856e800300040c9801701260acc056826b0e46005416b89f700a2007c34385f500d204641fb80e702fe1cfa00fc2b313ee014416b81930bba09ac3af811512a61a8c436801e802b1c8c00085dd002e024c159826b002a1d7c4ed89f708ea254c173866d003f02543118038802b1c8c00a80510002064c00b80ad04d62d9c00d86870bea01a43ad811907ee222c59081570e7d006e0f886388003005c135800100360ff4140401b800202340494001802e024c15980ad04d601a400d8b7705320a5400f832f0002190416d80270ec211943a5800709aa16d4084814f00a22ff411f870b0079009e05682db0182001c5768140800300040288088803f007c5b88026803f2ddc1408051023221d400f40278ebe039c056824f098601fc2dd85490501006e00b8093056609ac00d82b10b521d2c00fc0ad018200da00dc015015a01a4049826b053a007c0fa8027005e071c00d83f7049e16ec2618038803f2b040498015053a01440568069002e0acc13580bd018e032c12681ed0cd60004336810307d200c40738a730d8e1a6c320805901fe08cc385876113f213246e4872c802b005400bc0930566005c2ef8279015a117c044401784d600a400b85010a060764022801f0b76181434588250b1d007e00b804516ee02b404980290566007c1ef845d0c8201840034045815a024c01482b3002e007c280827904d60ac455b80bd019619ac3c9845d0111007e0ea850100a609ac17d801f05622adc05e80cb0e3e250200fc1d504f20acc1358b770e1e1c7c08585bb0122007a00bc093056600a402980ad04d60114336831f062a005c1be806907e619fc016c00d08bd005e135802901260acc022831f00a619b418a80c104f202b400b80dd067e19fc02e83d500d20e2c1c486b10b06127c2c482cd19460504647852f178232141c08bf4802f09ac022831f00a619b418a849f002e00340e8845f10fd00a6029809304f202b413582850a0e00b402d8257062e0c4435686a302e200a42b28605056e08b4109803900e60ae459e80f304620e2c2c9869f025e0b8a02dc02d0126014c13c82b304d6005c043800d03a201e402d82e708be0922043c0530326077202dc093005a005c13c80ad04d6074402d88730c2a182401c80731b122cf40c187ae80b709ac03c82b3001a) (ReplayFast.packedGroup 5 0xbf41a08031005d008e01180c0801f187459d800f0672013e08f87d6801f013c00782d2809f007c1b4404d803222e2025c005006a1002013c005004d011e199834a80770e4c01d403d893a00ea01ac499007500ce1ee803a80630644027402d803200b2001c0030099008e0018022805f000c164402d80062852015c00311bd00960018908802f000c47840138006232a007c523069500161eb803a8007000c02580050007000c1b44005801e02dc0238013000a234c451843d002e19342a5855111ba03a44684017800a011c04288a2800b003c0098047000a0b0409240058ec2011c01e80b7002e00142a187d90ede10f43bd805c800b17143b081d5008e16f42d281f30e26001200bc2ff0079004e023803d016e20cc1388827087a19342a882ff1061003e0018175001e09c4162804711b1003e05b8003001e2364469803d008e10f456988a30aa20bfc468400f8006003c0d688ea801f003c0d6843d111a1bbc67785c5016e193401e8761008e075417f87ab000b1b3400284b9108e185a007c0b7000616f4487855b007a1d8402381cd11520bfc01889011226138c04540038006004c00b854d0066053437886db007a04ac007891d02f5005e0158013001e005c0168041004a01c44f7402d801e00bc015c025001e004c27a85e3002e017c70086fb0c9e00ac01a8e1706e2097c2b3818f000606bc01e810f00da00f402786b7005900d60078013004a380437886db035a218401a89cf09b200f429683e68057009470086ef19de1bc436d800f002613d42f1801700be091c6f88a3c804b00cc0014013800600ac0098033029a1bc436d81cd001e009402881ad0ad9014600780130066053437886db039a00ac012802f85de21ba015c033029a1bc436d8013039a009426d800f005627d40d788088057004c0e6801703ae0744019814d0de21b6c012800f01ee1bbc67781770076020c253897280270534378803304d60a04086802b002602dc0a686f10d7a003c07b83f08057003c0a686f111ca00bc160802a805f06bc3f4402b854a1b02007c03d05e20284019814d0de21b6c123803d002e02840158033029a1bbc677859b04d6279c017800f1a6212cc04e84a30c8605d4193836f0782014c0288399072e186a029cbf3177a2bd402b405197d22bd4047402f813a128c0e882e4805702840a686ef19de00cc15489730e1a159c0284027872200ea00bc02709ea005a013c0530056016401785bd00aa2524013405580de014c0158059005e16f405b85a50a8e187a029c05300d600ac001803300b21b6c27a867d00de091c4bc402b8056015402c802f00de0a943e9402b8006)) (q (ReplayFast.packedGroup 4 0x163430883b506a6029401e4015801a00542b480290c7e00aa00ac2cf0036141c2a98ad1002900ae014800d117100a600c856911de0a1401482850aa6006c2838567005500a600d855f005100ae568858f0b1a03b436b80148053141c56882cf002900165ba8004804f02bc002402586aa0012011c5d50009007e22a8004803718740024017976a0012009c00d059d00260008008801f00140008455001300e4004400d975e0012004c005175e00140078bb5001a0024003801b086a00fa007c2cf194a0b3c0568b8f008e32b2004c0090a0e07e416780d680130b3c0638009000d003658f80048013010c004400b803e001600c8016800304ec0058041000a0004024400b8276001400082b50c5a0122004cb8f0442052c0aa8c10800b001409d84ae800b04ec0074001801600040ef83d5001a177c0028121001200ba007c1df005d0026067867f177d00162ef800d07aa09ac00089d30c1200a2001c003001e17540048d588007003c0018341060a00bc391840f07ce013c0c985608007008c0078723004e000c012854d0922005c2df80010026070c26a802b058201d43018005006a054c01d40278006127c17b837d06161c0401687710002004c01881cd04021b646778d550f16129c01340318ebe00ba011c303095d003e00787230046) (ReplayFast.packedGroup 3 0x190002001c00b800311ce002c006800502d500060008013015a15740ae80090671000600580008013006c681400180020c42001c8e500030034004801f0002000c374804b15c6026c1678007003e18f40a140038012007c1678321000600446664005800a00541694005803200742b3804d004a003c47280b70036174400285450aba157c01088e7004e0c42010c5bf096200dc29c8dd0800b009400780b7059e109c011801b0b1e16341da8d5b08f602940ae88e70066009c2ca85d30ece0114002401d804a003c05b8567084e070c00d804d0ba200643fa89b70042283c5ed878711ce251c013855f003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24705 : (runProg 6 (evenMask 217) (s24705,get4 s24705 0) p24705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h31 h48 h63 h64 h76 h84 h90 h93 h94 h96 h98 h99 h112 h116 h120 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u34 := (R u98 Z1712 98)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s24705 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4844 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1038,(R Z5617 u96 96),Z1038,Z1038⟩,⟨(R Z2185 u122 122),(R Z7051 u116 116),(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4992,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z6056,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨Z2346,(R Z7614 u99 99),Z2346,Z2346⟩,Z3546⟩,⟨⟨(R u65 Z424 65),(R (R Z5138 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u98 Z1751 98),Z6516,(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u98 Z2596 98),Z3873⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5419 u93 93),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1954,(R Z6811 u99 99),Z1954,Z1954⟩,(R u120 Z2908 120),Z4521⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4892 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1088,Z5668,Z1088,Z1088⟩,⟨(R Z2239 u99 99),(R (R Z7156 u99 99) u116 116),(R Z2239 u99 99),(R Z2239 u99 99)⟩,Z3319⟩,⟨⟨Z295,(R (R Z5058 u20 20) u84 84),Z295,Z295⟩,⟨Z1378,Z6184,Z1378,Z1378⟩,⟨(R u126 Z2393 126),(R Z7714 u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3644⟩,⟨⟨(R u90 Z486 90),(R (R Z5178 u20 20) u84 84),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1788,(R (R Z6596 u31 31) u116 116),Z1788,Z1788⟩,Z2668,(R (R (R Z3978 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z749 71),Z5468,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1995 7),(R Z6852 u31 31),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2945 57),(R (R Z4738 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4922,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),Z5739,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2256,(R (R Z7258 u31 31) u99 99),Z2256,Z2256⟩,Z3373⟩,⟨⟨(R u71 Z327 71),(R (R Z5093 u20 20) u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 Z1504 62),(R Z6260 u31 31),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R Z2449 u112 112),(R (R Z7777 u31 31) u99 99),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3712⟩,⟨⟨Z548,(R Z5235 u96 96),Z548,Z548⟩,⟨(R u98 Z1855 98),Z6715,(R u98 Z1855 98),(R u98 Z1855 98)⟩,Z2769,(R Z4044 u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z5523 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u120 Z2068 120),(R Z6879 u116 116),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4759 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4968 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5980,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R Z2294 u76 76) u112 112),(R (R Z7381 u99 99) u116 116),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3441⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R (R (R Z5115 u20 20) u84 84) u96 96),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u1 Z1675 1),Z6428,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2535 121),(R Z7844 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3806⟩,⟨⟨Z621,Z5264,Z621,Z621⟩,⟨Z1911,Z6745,Z1911,Z1911⟩,(R u126 Z2815 126),(R (R Z4182 u20 20) u84 84)⟩,⟨⟨Z928,(R Z5588 u96 96),Z928,Z928⟩,⟨(R u121 Z2125 121),Z6988,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3069 u127 127),(R Z4803 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4855 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1053,(R Z5627 u96 96),Z1053,Z1053⟩,⟨Z2198,(R Z7105 u116 116),Z2198,Z2198⟩,(R u126 Z3198 126)⟩,⟨⟨Z247,Z4997,Z247,Z247⟩,⟨Z1361,Z6092,Z1361,Z1361⟩,⟨(R u62 Z2354 62),(R Z7641 u116 116),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3575⟩,⟨⟨(R u65 Z431 65),(R (R Z5146 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u98 Z1755 98),(R (R Z6536 u28 28) u31 31),(R u98 Z1755 98),(R u98 Z1755 98)⟩,Z2619,Z3877⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5433 u96 96),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u98 Z1962 98),Z6818,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u120 Z2920 120),Z4554⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4906 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,Z5682,Z1102,Z1102⟩,⟨(R u48 Z2243 48),(R Z7165 u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3325⟩,⟨⟨(R u7 Z309 7),(R (R Z5063 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1389,(R Z6200 u31 31),Z1389,Z1389⟩,⟨(R u48 Z2402 48),(R (R Z7737 u28 28) u31 31),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3651⟩,⟨⟨Z514,(R (R Z5185 u20 20) u84 84),Z514,Z514⟩,⟨Z1823,(R Z6644 u99 99),Z1823,Z1823⟩,Z2719,(R (R Z3998 u76 76) u96 96)⟩,⟨⟨(R u16 Z770 16),Z5501,(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u71 Z2012 71),(R Z6864 u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2955 121),(R Z4743 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4926,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1148 7),Z5775,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u48 Z2260 48),(R Z7264 u31 31),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3384⟩,⟨⟨(R u71 Z331 71),(R (R Z5098 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1516 62),Z6284,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2453 u127 127),(R (R Z7789 u31 31) u116 116),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3735⟩,⟨⟨Z555,(R Z5243 u96 96),Z555,Z555⟩,⟨(R (R Z1869 u99 99) u116 116),(R Z6724 u99 99),(R (R Z1869 u99 99) u116 116),(R (R Z1869 u99 99) u116 116)⟩,(R u62 Z2780 62),(R (R Z4121 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),(R Z5532 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2083,(R Z6899 u116 116),Z2083,Z2083⟩,(R u57 Z3021 57),(R (R (R Z4764 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4975 u93 93),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1248 57),(R Z5996 u31 31),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2319 u61 61),(R Z7520 u116 116),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3498⟩,⟨⟨(R u71 Z366 71),(R (R (R Z5119 u20 20) u84 84) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6452,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,(R u121 Z2544 121),Z3833⟩,⟨⟨Z638,Z5275,Z638,Z638⟩,⟨Z1921,(R Z6755 u31 31),Z1921,Z1921⟩,(R u63 Z2836 63),Z4240⟩,⟨⟨(R Z941 u20 20),(R Z5594 u96 96),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2136,(R (R Z7007 u31 31) u116 116),Z2136,Z2136⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4816 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4863 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1072,(R Z5641 u96 96),Z1072,Z1072⟩,⟨Z2219,(R (R Z7128 u28 28) u31 31),Z2219,Z2219⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨Z270,Z5007,Z270,Z270⟩,⟨Z1369,Z6120,Z1369,Z1369⟩,⟨(R u62 (R u48 Z2362 48) 62),(R (R Z7688 u28 28) u31 31),(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3594⟩,⟨⟨Z462,(R (R Z5152 u20 20) u84 84),Z462,Z462⟩,⟨(R u98 Z1759 98),(R (R Z6564 u28 28) u116 116),(R u98 Z1759 98),(R u98 Z1759 98)⟩,Z2652,Z3881⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z5449,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1977,(R (R Z6841 u28 28) u99 99),Z1977,Z1977⟩,(R u120 (R Z2927 u116 116) 120),Z4614⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4910 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5703,Z1114,Z1114⟩,⟨(R u48 Z2247 48),(R Z7179 u31 31),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3339⟩,⟨⟨(R u71 Z318 71),(R (R Z5068 u20 20) u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1393,Z6224,Z1393,Z1393⟩,⟨(R u63 (R u48 Z2407 48) 63),(R (R Z7750 u28 28) u99 99),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3672⟩,⟨⟨Z531,Z5216,Z531,Z531⟩,⟨Z1827,Z6672,Z1827,Z1827⟩,(R Z2740 u61 61),(R Z4010 u76 76)⟩,⟨⟨(R u48 (R u16 Z778 16) 48),(R (R Z5511 u93 93) u96 96),(R u48 (R u16 Z778 16) 48),(R u48 (R u16 Z778 16) 48)⟩,⟨(R u71 Z2023 71),(R Z6868 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2959 121),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4933,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u71 Z1165 71),Z5828,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2271,Z7283,Z2271,Z2271⟩,Z3413⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5104 u20 20) u84 84) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z6360,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R u48 (R u16 Z2463 16) 48),(R (R Z7794 u31 31) u116 116),(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,Z3759⟩,⟨⟨(R u16 Z564 16),Z5249,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1893,Z6732,Z1893,Z1893⟩,(R u62 Z2792 62),(R (R (R Z4138 u20 20) u84 84) u96 96)⟩,⟨⟨(R u90 Z895 90),(R Z5542 u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u57 Z2093 57),(R Z6925 u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4981 u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u121 Z1276 121),Z6016,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2328,(R Z7579 u31 31),Z2328,Z2328⟩,Z3505⟩,⟨⟨Z387,(R (R (R Z5125 u20 20) u84 84) u96 96),Z387,Z387⟩,⟨(R u98 Z1739 98),Z6472,(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R u121 Z2551 121),Z3859⟩,⟨⟨(R Z650 u93 93),Z5290,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1928,Z6761,Z1928,Z1928⟩,(R Z2848 u56 56),(R Z4451 u96 96)⟩,⟨⟨Z961,(R Z5600 u96 96),Z961,Z961⟩,⟨(R Z2162 u34 34),(R Z7021 u99 99),(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R (R Z3118 u116 116) u122 122),(R (R Z4828 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4870 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1076,Z5659,Z1076,Z1076⟩,⟨Z2234,(R Z7142 u31 31),Z2234,Z2234⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z290,Z5021,Z290,Z290⟩,⟨Z1374,Z6152,Z1374,Z1374⟩,⟨(R u126 Z2380 126),(R Z7701 u31 31),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3615⟩,⟨⟨(R u90 Z476 90),(R (R Z5160 u20 20) u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u98 Z1763 98),(R Z6584 u31 31),(R u98 Z1763 98),(R u98 Z1763 98)⟩,(R (R Z2662 u99 99) u116 116),Z3886⟩,⟨⟨(R u71 Z742 71),Z5456,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u7 Z1987 7),(R (R Z6846 u28 28) u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2936 57),Z4702⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4915 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1127 u94 94),Z5713,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2252,(R Z7239 u31 31),Z2252,Z2252⟩,Z3353⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5089 u20 20) u84 84) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1464,Z6244,Z1464,Z1464⟩,⟨(R u63 Z2417 63),(R Z7759 u28 28),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3696⟩,⟨⟨(R Z541 u76 76),(R Z5223 u93 93),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1837,(R Z6704 u116 116),Z1837,Z1837⟩,Z2761,(R Z4028 u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R Z5516 u93 93) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u48 Z2041 48),Z6874,(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R u121 Z2963 121),(R (R (R (R Z4755 u20 20) u76 76) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4958,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),Z5960,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z7292 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3425⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R (R Z5109 u20 20) u84 84) u93 93),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z6404,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R u57 Z2509 57),(R Z7827 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3775⟩,⟨⟨Z609,Z5254,Z609,Z609⟩,⟨Z1899,(R Z6741 u99 99),Z1899,Z1899⟩,(R u126 Z2807 126),(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R u90 Z908 90),(R Z5562 u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u121 Z2117 121),(R Z6964 u99 99),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3048 121),(R Z4780 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4986 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u90 Z1328 90),Z6032,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2339,(R (R Z7598 u31 31) u99 99),Z2339,Z2339⟩,Z3524⟩,⟨⟨(R u65 Z415 65),(R (R Z5132 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u98 Z1744 98),(R Z6496 u28 28),(R u98 Z1744 98),(R u98 Z1744 98)⟩,Z2582,Z3863⟩,⟨⟨(R u16 Z654 16),Z5303,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R Z1949 u34 34),Z6795,(R Z1949 u34 34),(R Z1949 u34 34)⟩,(R u120 Z2857 120),Z4482⟩,⟨⟨(R Z968 u84 84),(R Z5608 u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u98 Z2173 98),(R Z7043 u28 28),(R u98 Z2173 98),(R u98 Z2173 98)⟩,(R (R Z3123 u116 116) u122 122),(R (R Z4836 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4847 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1041,(R Z5620 u96 96),Z1041,Z1041⟩,⟨Z2189,(R Z7061 u99 99),Z2189,Z2189⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4993,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z6060,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2347,(R Z7625 u116 116),Z2347,Z2347⟩,Z3550⟩,⟨⟨(R u65 Z427 65),(R (R Z5139 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u98 Z1752 98),Z6524,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u98 Z2605 98),Z3874⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5420 u93 93),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u98 Z1955 98),Z6813,(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u120 Z2912 120),Z4523⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4896 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1093,Z5670,Z1093,Z1093⟩,⟨(R Z2240 u99 99),(R Z7157 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3320⟩,⟨⟨Z296,(R (R (R Z5059 u20 20) u84 84) u93 93),Z296,Z296⟩,⟨Z1381,Z6188,Z1381,Z1381⟩,⟨(R u126 Z2394 126),(R Z7728 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3645⟩,⟨⟨(R Z488 u76 76),(R (R Z5179 u20 20) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1790,(R Z6600 u31 31),Z1790,Z1790⟩,Z2669,(R (R (R Z3980 u20 20) u76 76) u84 84)⟩,⟨⟨(R u71 Z751 71),Z5471,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1996 7),(R Z6853 u31 31),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2947 57),(R Z4740 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4923 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1139 7),Z5748,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2257,(R Z7261 u31 31),Z2257,Z2257⟩,Z3375⟩,⟨⟨(R u71 Z328 71),(R (R Z5094 u20 20) u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u62 Z1509 62),(R Z6268 u99 99),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2450 u112 112) u127 127),(R (R (R Z7780 u31 31) u99 99) u116 116),(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3713⟩,⟨⟨Z550,(R Z5236 u96 96),Z550,Z550⟩,⟨(R u98 Z1857 98),Z6717,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2770,Z4090⟩,⟨⟨(R u65 Z849 65),(R Z5524 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u120 Z2072 120),(R Z6881 u116 116),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3018,(R (R (R Z4760 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4969 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u120 Z1212 120),Z5984,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2295,Z7508,Z2295,Z2295⟩,Z3443⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5116 u20 20) u84 84) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1677 1),Z6436,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2538 121),(R Z7849 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3823⟩,⟨⟨Z626,Z5266,Z626,Z626⟩,⟨Z1914,(R Z6746 u116 116),Z1914,Z1914⟩,(R u126 Z2816 126),(R (R Z4184 u20 20) u84 84)⟩,⟨⟨Z932,(R Z5589 u96 96),Z932,Z932⟩,⟨(R u121 Z2126 121),(R Z6990 u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3071,(R Z4809 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4857 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1056,(R Z5628 u96 96),Z1056,Z1056⟩,⟨Z2207,(R Z7116 u116 116),Z2207,Z2207⟩,(R u126 Z3201 126)⟩,⟨⟨Z267,Z5002,Z267,Z267⟩,⟨(R (R Z1363 u28 28) u31 31),Z6100,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u62 Z2356 62),(R (R Z7643 u28 28) u31 31),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3579⟩,⟨⟨Z436,(R (R Z5148 u20 20) u84 84),Z436,Z436⟩,⟨(R u98 Z1756 98),(R (R Z6544 u28 28) u99 99),(R u98 Z1756 98),(R u98 Z1756 98)⟩,Z2620,Z3878⟩,⟨⟨Z705,(R Z5434 u96 96),Z705,Z705⟩,⟨(R u98 Z1963 98),(R Z6829 u28 28),(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u120 Z2924 120),Z4570⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4907 u20 20) u84 84) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,Z5685,Z1103,Z1103⟩,⟨Z2244,(R Z7168 u116 116),Z2244,Z2244⟩,Z3326⟩,⟨⟨(R u7 Z314 7),(R (R Z5064 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1390,(R Z6208 u99 99),Z1390,Z1390⟩,⟨(R u48 Z2403 48),(R (R Z7738 u28 28) u31 31),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3656⟩,⟨⟨Z515,(R (R Z5188 u20 20) u84 84),Z515,Z515⟩,⟨Z1824,(R Z6652 u99 99),Z1824,Z1824⟩,Z2722,(R Z4002 u76 76)⟩,⟨⟨(R u48 (R u16 Z771 16) 48),Z5504,(R u48 (R u16 Z771 16) 48),(R u48 (R u16 Z771 16) 48)⟩,⟨(R u71 Z2013 71),(R Z6865 u99 99),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2956 121),(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4929,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1158 71),Z5790,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u48 Z2261 48),(R Z7273 u99 99),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3385⟩,⟨⟨(R u71 Z332 71),(R (R Z5100 u20 20) u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1520 62),Z6292,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u48 Z2455 48),(R Z7791 u31 31),(R u48 Z2455 48),(R u48 Z2455 48)⟩,Z3737⟩,⟨⟨(R u16 Z557 16),(R Z5245 u96 96),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨Z1871,Z6727,Z1871,Z1871⟩,(R u62 Z2781 62),(R (R Z4122 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),(R Z5533 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u57 Z2086 57),Z6906,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3022 57),(R (R (R Z4766 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4977 u93 93),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z6004 u99 99),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2323,(R (R Z7537 u31 31) u116 116),Z2323,Z2323⟩,Z3500⟩,⟨⟨(R u71 Z367 71),(R (R (R Z5121 u20 20) u84 84) u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6456 u28 28),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,(R u121 Z2547 121),Z3835⟩,⟨⟨(R Z646 u93 93),Z5283,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1922,(R Z6757 u99 99),Z1922,Z1922⟩,Z2837,Z4248⟩,⟨⟨Z943,(R Z5596 u96 96),Z943,Z943⟩,⟨(R Z2157 u34 34),(R Z7016 u99 99),(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4824 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4864 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1073 u93 93),(R Z5645 u96 96),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2221,(R (R Z7130 u28 28) u99 99),Z2221,Z2221⟩,(R u63 Z3228 63)⟩,⟨⟨Z287,Z5012,Z287,Z287⟩,⟨Z1370,Z6124,Z1370,Z1370⟩,⟨(R u62 (R u48 Z2364 48) 62),(R Z7693 u28 28),(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3596⟩,⟨⟨(R Z464 u26 26),(R (R Z5153 u20 20) u84 84),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u98 Z1760 98),(R Z6568 u28 28),(R u98 Z1760 98),(R u98 Z1760 98)⟩,Z2657,Z3882⟩,⟨⟨(R u7 Z716 7),Z5452,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1981 7),(R Z6842 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u120 Z2928 120),Z4630⟩⟩,⟨⟨⟨Z35,(R (R Z4911 u20 20) u84 84),Z35,Z35⟩,⟨(R Z1123 u94 94),Z5708,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u48 Z2248 48),(R Z7218 u31 31),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3341⟩,⟨⟨(R u71 Z319 71),(R (R Z5069 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u90 Z1424 90),(R Z6228 u116 116),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u48 Z2409 48) 63),(R (R Z7751 u28 28) u99 99),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3675⟩,⟨⟨Z535,Z5218,Z535,Z535⟩,⟨Z1828,Z6680,Z1828,Z1828⟩,(R Z2741 u61 61),(R Z4014 u76 76)⟩,⟨⟨Z811,(R (R Z5512 u93 93) u96 96),Z811,Z811⟩,⟨(R Z2024 u99 99),Z6869,(R Z2024 u99 99),(R Z2024 u99 99)⟩,(R u121 Z2960 121),(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4952 u93 93),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u71 Z1167 71),Z5886,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2276,(R Z7285 u116 116),Z2276,Z2276⟩,Z3415⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R (R Z5105 u20 20) u84 84) u93 93),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z6368 u31 31),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨(R u48 (R u16 Z2472 16) 48),(R Z7819 u99 99),(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,Z3760⟩,⟨⟨Z599,Z5250,Z599,Z599⟩,⟨Z1894,Z6735,Z1894,Z1894⟩,(R u126 (R u120 Z2800 120) 126),(R (R (R Z4140 u20 20) u84 84) u96 96)⟩,⟨⟨Z897,(R Z5551 u93 93),Z897,Z897⟩,⟨(R u57 Z2095 57),Z6928,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3032 57),(R Z4773 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4982 u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u121 Z1277 121),Z6020,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2330,(R (R Z7588 u28 28) u31 31),Z2330,Z2330⟩,Z3519⟩,⟨⟨(R u1 Z389 1),(R (R Z5127 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u98 Z1740 98),Z6476,(R u98 Z1740 98),(R u98 Z1740 98)⟩,Z2556,Z3860⟩,⟨⟨(R Z651 u93 93),Z5298,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1933,(R Z6762 u116 116),Z1933,Z1933⟩,(R u120 Z2852 120),(R Z4462 u96 96)⟩,⟨⟨(R Z964 u84 84),(R Z5603 u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u98 Z2164 98),(R Z7029 u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R (R Z3119 u116 116) u122 122),(R (R Z4829 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4871 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1077,Z5663,Z1077,Z1077⟩,⟨(R Z2236 u99 99),(R (R Z7143 u31 31) u116 116),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z291,Z5031,Z291,Z291⟩,⟨Z1375,Z6168,Z1375,Z1375⟩,⟨(R u126 Z2382 126),(R (R Z7703 u31 31) u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3619⟩,⟨⟨(R u90 Z483 90),(R (R Z5161 u20 20) u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u98 Z1764 98),(R Z6585 u31 31),(R u98 Z1764 98),(R u98 Z1764 98)⟩,(R (R Z2663 u99 99) u116 116),(R Z3895 u76 76)⟩,⟨⟨(R u71 Z745 71),Z5459,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u7 Z1990 7),(R Z6847 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2939 57),(R (R (R Z4733 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4916 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1128 u94 94),Z5715,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u48 Z2253 48),(R (R Z7248 u28 28) u31 31),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3355⟩,⟨⟨(R u71 Z324 71),(R (R Z5090 u20 20) u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1469 u31 31) u61 61),Z6248,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨Z2438,(R (R Z7761 u28 28) u116 116),Z2438,Z2438⟩,Z3707⟩,⟨⟨(R Z543 u76 76),(R Z5224 u93 93),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1838,Z6708,Z1838,Z1838⟩,Z2764,(R Z4030 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z5517 u93 93) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2053 u56 56),Z6875,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R (R u121 Z2964 121) u122 122),(R (R (R Z4756 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4961,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),Z5964,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2291 u76 76) u112 112),(R (R Z7353 u28 28) u31 31),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3427⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5110 u20 20) u84 84) u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1659,Z6408,Z1659,Z1659⟩,⟨(R u57 Z2512 57),(R (R Z7828 u99 99) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3776⟩,⟨⟨Z615,Z5256,Z615,Z615⟩,⟨Z1902,Z6742,Z1902,Z1902⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z4166 u20 20) u84 84)⟩,⟨⟨(R u90 Z910 90),(R Z5564 u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u121 Z2119 121),Z6978,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3058 121),(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4987 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z6036,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2342,(R Z7601 u31 31),Z2342,Z2342⟩,Z3528⟩,⟨⟨(R u65 Z418 65),(R (R Z5133 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u98 Z1746 98),(R Z6500 u31 31),(R u98 Z1746 98),(R u98 Z1746 98)⟩,(R Z2584 u34 34),Z3864⟩,⟨⟨(R u16 Z656 16),Z5305,(R u16 Z656 16),(R u16 Z656 16)⟩,⟨(R Z1950 u34 34),Z6802,(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u120 Z2858 120),Z4494⟩,⟨⟨Z969,(R Z5611 u96 96),Z969,Z969⟩,⟨Z2175,(R Z7044 u31 31),Z2175,Z2175⟩,(R u126 (R u121 Z3155 121) 126),(R Z4839 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4849 u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1046,(R Z5623 u96 96),Z1046,Z1046⟩,⟨Z2194,Z7064,Z2194,Z2194⟩,(R u126 Z3195 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4994,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1341,(R Z6068 u31 31),Z1341,Z1341⟩,⟨Z2348,(R Z7628 u116 116),Z2348,Z2348⟩,Z3572⟩,⟨⟨(R u65 Z428 65),(R (R Z5142 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u98 Z1753 98),(R Z6528 u116 116),(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R (R Z2608 u116 116) u122 122),Z3875⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5431 u96 96),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u98 Z1957 98),Z6814,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u120 Z2913 120),Z4532⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4899 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1098,Z5672,Z1098,Z1098⟩,⟨(R Z2241 u99 99),(R Z7161 u116 116),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3321⟩,⟨⟨Z298,(R (R (R Z5060 u20 20) u84 84) u96 96),Z298,Z298⟩,⟨Z1384,Z6192,Z1384,Z1384⟩,⟨(R Z2396 u112 112),(R (R (R Z7734 u28 28) u31 31) u99 99),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3647⟩,⟨⟨Z493,(R (R Z5181 u20 20) u84 84),Z493,Z493⟩,⟨Z1791,(R Z6632 u99 99),Z1791,Z1791⟩,Z2674,(R Z3990 u76 76)⟩,⟨⟨(R Z754 u80 80),Z5494,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u7 Z1997 7),(R (R Z6854 u31 31) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R u57 Z2948 57) u61 61),(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4924 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1141 7),Z5753,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2258,(R Z7262 u31 31),Z2258,Z2258⟩,Z3380⟩,⟨⟨(R u71 Z329 71),(R (R Z5096 u20 20) u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 Z1510 62),Z6272,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7787 u31 31),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3715⟩,⟨⟨(R u16 Z551 16),(R Z5237 u96 96),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u98 Z1859 98),Z6719,(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2772,Z4102⟩,⟨⟨(R u65 Z851 65),(R Z5527 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u120 Z2075 120),(R Z6894 u99 99),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u63 (R u57 Z3019 57) 63),(R (R (R Z4762 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4970 u93 93),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u120 Z1224 120),Z5988,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2310,(R Z7510 u116 116),Z2310,Z2310⟩,Z3445⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5117 u20 20) u84 84) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u1 Z1678 1),Z6440,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 Z2541 121),(R Z7851 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3824⟩,⟨⟨Z629,Z5271,Z629,Z629⟩,⟨Z1919,Z6751,Z1919,Z1919⟩,(R u126 Z2818 126),Z4206⟩,⟨⟨(R Z938 u20 20),(R Z5590 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u121 Z2128 121),(R (R Z6992 u28 28) u31 31),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3092 u64 64),(R (R (R Z4813 u76 76) u93 93) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4859 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1062,(R Z5630 u96 96),Z1062,Z1062⟩,⟨Z2212,(R Z7119 u31 31),Z2212,Z2212⟩,(R u126 Z3202 126)⟩,⟨⟨Z268,Z5004,Z268,Z268⟩,⟨(R (R Z1364 u28 28) u31 31),Z6104,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u62 Z2358 62),(R Z7648 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3589⟩,⟨⟨Z440,(R (R Z5149 u20 20) u84 84),Z440,Z440⟩,⟨(R u98 Z1757 98),(R Z6552 u28 28),(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z2623,Z3879⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5435 u96 96),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u98 Z1968 98),Z6835,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u120 (R Z2925 u116 116) 120),Z4582⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4908 u20 20) u84 84) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z5698,Z1105,Z1105⟩,⟨Z2245,(R Z7170 u116 116),Z2245,Z2245⟩,Z3333⟩,⟨⟨(R u7 Z315 7),(R (R Z5065 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1391,Z6212,Z1391,Z1391⟩,⟨(R u63 (R u48 Z2404 48) 63),(R (R (R Z7739 u28 28) u31 31) u116 116),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3663⟩,⟨⟨Z518,(R Z5208 u93 93),Z518,Z518⟩,⟨Z1825,Z6656,Z1825,Z1825⟩,Z2731,(R Z4004 u76 76)⟩,⟨⟨(R u48 (R u16 Z774 16) 48),(R (R Z5509 u93 93) u96 96),(R u48 (R u16 Z774 16) 48),(R u48 (R u16 Z774 16) 48)⟩,⟨(R u71 Z2018 71),(R Z6866 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2957 121),(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4931,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u71 Z1161 71),Z5792,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2262,(R Z7274 u99 99),Z2262,Z2262⟩,Z3386⟩,⟨⟨(R u71 Z333 71),(R (R (R (R Z5102 u20 20) u84 84) u93 93) u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1600 u93 93) u96 96),Z6352,(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u48 (R u16 Z2458 16) 48),(R (R Z7792 u31 31) u116 116),(R u48 (R u16 Z2458 16) 48),(R u48 (R u16 Z2458 16) 48)⟩,Z3756⟩,⟨⟨(R u16 Z559 16),Z5247,(R u16 Z559 16),(R u16 Z559 16)⟩,⟨Z1879,(R Z6729 u116 116),Z1879,Z1879⟩,(R u62 Z2789 62),(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z864,(R Z5534 u93 93),Z864,Z864⟩,⟨(R u57 Z2089 57),(R Z6910 u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u63 (R u57 Z3029 57) 63),(R Z4769 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4979 u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6008,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2325,(R Z7548 u99 99),Z2325,Z2325⟩,Z3501⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5122 u20 20) u84 84) u96 96),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1703 65),(R Z6460 u31 31),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2548 121),Z3854⟩,⟨⟨Z647,Z5286,Z647,Z647⟩,⟨Z1923,Z6759,Z1923,Z1923⟩,(R u63 Z2839 63),(R Z4428 u96 96)⟩,⟨⟨Z954,(R Z5598 u96 96),Z954,Z954⟩,⟨Z2159,(R Z7018 u99 99),Z2159,Z2159⟩,Z3107,(R (R Z4826 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4866 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1074 u93 93),(R Z5648 u96 96),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2222,(R (R Z7135 u28 28) u116 116),Z2222,Z2222⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z288,Z5013,Z288,Z288⟩,⟨Z1372,(R Z6132 u28 28),Z1372,Z1372⟩,⟨(R u62 Z2365 62),(R (R Z7698 u31 31) u99 99),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3613⟩,⟨⟨(R u90 Z472 90),(R (R Z5155 u20 20) u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u98 Z1761 98),(R (R Z6576 u31 31) u99 99),(R u98 Z1761 98),(R u98 Z1761 98)⟩,(R (R Z2660 u99 99) u116 116),Z3883⟩,⟨⟨(R u7 Z720 7),Z5454,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1984 7),(R Z6843 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u120 (R Z2929 u116 116) 120),Z4632⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4912 u20 20) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1124 u94 94),Z5709,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u48 Z2249 48),(R Z7220 u99 99),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3351⟩,⟨⟨(R u71 Z320 71),(R (R Z5071 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6232,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R (R (R Z7752 u28 28) u99 99) u116 116),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3677⟩,⟨⟨Z538,Z5220,Z538,Z538⟩,⟨Z1835,(R Z6684 u116 116),Z1835,Z1835⟩,Z2757,(R Z4018 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z5513 u93 93) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2030,Z6870,Z2030,Z2030⟩,(R u121 Z2961 121),(R (R (R Z4753 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4953 u96 96),Z88,Z88⟩,⟨(R u71 Z1169 71),(R Z5918 u31 31),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2282,Z7287,Z2282,Z2282⟩,Z3422⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5106 u20 20) u84 84) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6392,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R (R u48 Z2475 48) u64 64),(R Z7823 u99 99),(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3762⟩,⟨⟨Z605,Z5252,Z605,Z605⟩,⟨Z1895,(R Z6738 u28 28),Z1895,Z1895⟩,(R u126 Z2803 126),(R (R Z4142 u20 20) u84 84)⟩,⟨⟨(R u90 Z899 90),(R Z5557 u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u121 Z2112 121),Z6955,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z3046 121),(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4983 u96 96),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u90 Z1316 90),(R Z6024 u116 116),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2332,(R (R Z7590 u28 28) u99 99),Z2332,Z2332⟩,Z3521⟩,⟨⟨(R u1 Z392 1),(R (R Z5128 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u98 Z1741 98),Z6484,(R u98 Z1741 98),(R u98 Z1741 98)⟩,Z2560,Z3861⟩,⟨⟨Z652,Z5299,Z652,Z652⟩,⟨Z1934,(R Z6777 u116 116),Z1934,Z1934⟩,(R u120 Z2854 120),Z4474⟩,⟨⟨(R Z966 u84 84),(R Z5604 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2166,(R Z7032 u116 116),Z2166,Z2166⟩,(R Z3120 u122 122),(R (R Z4832 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4874 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1079,Z5664,Z1079,Z1079⟩,⟨(R Z2237 u99 99),(R Z7153 u99 99),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨Z293,Z5043,Z293,Z293⟩,⟨Z1376,Z6172,Z1376,Z1376⟩,⟨(R u126 Z2384 126),(R Z7704 u31 31),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3620⟩,⟨⟨Z484,(R (R Z5167 u20 20) u84 84),Z484,Z484⟩,⟨Z1773,(R Z6588 u31 31),Z1773,Z1773⟩,(R (R Z2664 u99 99) u116 116),(R (R Z3903 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),Z5465,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u7 Z1992 7),(R (R Z6849 u31 31) u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2940 57),(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4917 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1129,Z5721,Z1129,Z1129⟩,⟨(R u48 Z2254 48),(R (R Z7250 u28 28) u99 99),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3357⟩,⟨⟨(R u71 Z325 71),(R (R Z5091 u20 20) u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1470 u31 31) u61 61),Z6252,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨Z2440,(R Z7763 u28 28),Z2440,Z2440⟩,Z3708⟩,⟨⟨(R Z544 u76 76),(R Z5225 u93 93),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R Z1839 u34 34),(R Z6712 u116 116),(R Z1839 u34 34),(R Z1839 u34 34)⟩,Z2766,(R Z4031 u76 76)⟩,⟨⟨(R u65 Z843 65),(R (R Z5519 u93 93) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u120 Z2059 120),(R Z6876 u116 116),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4757 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4966 u93 93) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),Z5968,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2292 u76 76),(R Z7367 u31 31),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3428⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5111 u20 20) u84 84) u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1672 1),(R Z6416 u31 31),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2515 57),(R (R Z7830 u99 99) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3778⟩,⟨⟨Z618,Z5258,Z618,Z618⟩,⟨Z1903,Z6743,Z1903,Z1903⟩,(R u126 (R u120 Z2812 120) 126),(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5577 u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2121 121),(R Z6980 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3059 121),(R (R Z4800 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4989 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z6040,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2344,(R (R Z7603 u31 31) u116 116),Z2344,Z2344⟩,Z3531⟩,⟨⟨(R u65 Z421 65),(R (R Z5134 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u98 Z1749 98),(R Z6508 u99 99),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R Z2585 u34 34),Z3866⟩,⟨⟨(R u16 Z663 16),Z5308,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u98 Z1951 98),(R Z6804 u116 116),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R Z2877 u127 127),Z4498⟩,⟨⟨Z1023,(R Z5612 u96 96),Z1023,Z1023⟩,⟨(R u98 Z2177 98),(R Z7046 u99 99),(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R u126 (R u121 Z3156 121) 126),(R Z4840 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4850 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1050,(R Z5626 u96 96),Z1050,Z1050⟩,⟨Z2196,(R Z7100 u99 99),Z2196,Z2196⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4996,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1355,(R Z6076 u99 99),Z1355,Z1355⟩,⟨(R u62 (R u48 Z2351 48) 62),Z7639,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3574⟩,⟨⟨(R u65 Z430 65),(R (R Z5143 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u98 Z1754 98),Z6532,(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2613,Z3876⟩,⟨⟨(R Z703 u94 94),(R Z5432 u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u98 Z1961 98),Z6817,(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R u120 Z2914 120),Z4540⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4904 u20 20) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1101,Z5678,Z1101,Z1101⟩,⟨Z2242,Z7163,Z2242,Z2242⟩,Z3322⟩,⟨⟨(R u7 Z304 7),(R (R Z5061 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1388,(R Z6196 u28 28),Z1388,Z1388⟩,⟨Z2401,(R (R Z7736 u28 28) u31 31),Z2401,Z2401⟩,Z3649⟩,⟨⟨Z503,(R (R Z5183 u20 20) u84 84),Z503,Z503⟩,⟨Z1818,(R Z6636 u99 99),Z1818,Z1818⟩,Z2680,(R (R Z3994 u76 76) u93 93)⟩,⟨⟨(R u48 (R u16 Z768 16) 48),Z5495,(R u48 (R u16 Z768 16) 48),(R u48 (R u16 Z768 16) 48)⟩,⟨(R u71 Z2007 71),(R Z6855 u31 31),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2954 121),(R Z4742 u76 76)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4925,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u7 Z1145 7),Z5759,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2259 48),(R (R Z7263 u31 31) u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3382⟩,⟨⟨(R u71 Z330 71),(R (R Z5097 u20 20) u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1515 62),Z6276,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R Z2452 u112 112) u127 127),(R Z7788 u31 31),(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3722⟩,⟨⟨(R u16 Z553 16),(R Z5241 u96 96),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1862,Z6720,Z1862,Z1862⟩,(R u62 Z2777 62),Z4114⟩,⟨⟨(R u65 Z853 65),(R Z5530 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z2078 u112 112),Z6897,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z3020 57),(R (R (R Z4763 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z163,(R Z4971 u93 93),Z163,Z163⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5992 u28 28),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2318 u61 61),Z7518,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3489⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5118 u20 20) u84 84) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z6448,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,(R u121 Z2542 121),Z3830⟩,⟨⟨Z632,Z5273,Z632,Z632⟩,⟨Z1920,(R Z6754 u28 28),Z1920,Z1920⟩,Z2825,Z4232⟩,⟨⟨(R Z940 u20 20),(R Z5593 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2131,(R Z6997 u28 28),Z2131,Z2131⟩,(R (R Z3093 u28 28) u64 64),(R (R Z4814 u76 76) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4862 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1070 u93 93),(R Z5639 u96 96),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2216,(R Z7126 u116 116),Z2216,Z2216⟩,(R u126 Z3207 126)⟩,⟨⟨Z269,Z5006,Z269,Z269⟩,⟨(R Z1365 u28 28),Z6108,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z7683 u116 116),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3591⟩,⟨⟨(R Z461 u26 26),(R (R Z5151 u20 20) u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u98 Z1758 98),(R Z6560 u28 28),(R u98 Z1758 98),(R u98 Z1758 98)⟩,Z2632,Z3880⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5441 u96 96),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1974,(R (R Z6839 u28 28) u31 31),Z1974,Z1974⟩,(R u120 (R Z2926 u116 116) 120),Z4590⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4909 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,Z5700,Z1108,Z1108⟩,⟨Z2246,(R Z7172 u116 116),Z2246,Z2246⟩,Z3337⟩,⟨⟨(R u7 Z317 7),(R (R Z5067 u20 20) u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1392,Z6216,Z1392,Z1392⟩,⟨(R u48 Z2406 48),(R (R Z7749 u28 28) u99 99),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3668⟩,⟨⟨Z519,(R Z5209 u96 96),Z519,Z519⟩,⟨Z1826,Z6664,Z1826,Z1826⟩,Z2735,(R Z4006 u76 76)⟩,⟨⟨(R u48 (R u16 Z777 16) 48),(R (R Z5510 u93 93) u96 96),(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨(R u71 Z2019 71),(R (R Z6867 u99 99) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2958 121),(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4932,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1163 71),Z5794,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2270,(R (R Z7276 u99 99) u116 116),Z2270,Z2270⟩,Z3388⟩,⟨⟨Z334,(R (R (R Z5103 u20 20) u84 84) u93 93),Z334,Z334⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z6356,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R u48 (R u16 Z2461 16) 48),(R Z7793 u31 31),(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,Z3758⟩,⟨⟨Z561,Z5248,Z561,Z561⟩,⟨Z1885,Z6731,Z1885,Z1885⟩,(R u62 Z2790 62),(R (R Z4124 u20 20) u84 84)⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5537 u93 93),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u57 Z2091 57),(R Z6915 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u63 (R u57 Z3030 57) 63),(R (R Z4771 u76 76) u96 96)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4980 u96 96),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6012,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2326,(R (R Z7550 u99 99) u116 116),Z2326,Z2326⟩,Z3503⟩,⟨⟨(R Z386 u80 80),(R (R (R Z5123 u20 20) u84 84) u96 96),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u65 Z1704 65),(R Z6468 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2550 121),Z3858⟩,⟨⟨(R Z649 u93 93),Z5287,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1924,Z6760,Z1924,Z1924⟩,(R u63 Z2840 63),(R Z4434 u96 96)⟩,⟨⟨Z958,(R Z5599 u96 96),Z958,Z958⟩,⟨(R Z2161 u34 34),(R (R Z7020 u99 99) u116 116),(R Z2161 u34 34),(R Z2161 u34 34)⟩,Z3116,(R (R Z4827 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4868 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1075 u93 93),Z5653,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2225,(R Z7141 u31 31),Z2225,Z2225⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩,⟨⟨Z289,Z5019,Z289,Z289⟩,⟨Z1373,(R Z6136 u31 31),Z1373,Z1373⟩,⟨(R u62 Z2368 62),(R Z7700 u31 31),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3614⟩,⟨⟨Z473,(R (R Z5157 u20 20) u84 84),Z473,Z473⟩,⟨(R u98 Z1762 98),(R Z6580 u31 31),(R u98 Z1762 98),(R u98 Z1762 98)⟩,(R Z2661 u116 116),Z3885⟩,⟨⟨(R u7 Z723 7),Z5455,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1986 7),(R Z6844 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u120 (R Z2930 u116 116) 120),Z4674⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4913 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1126 u94 94),Z5712,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2251,(R Z7225 u116 116),Z2251,Z2251⟩,Z3352⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1455,Z6240,Z1455,Z1455⟩,⟨(R u63 Z2413 63),(R Z7755 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3689⟩,⟨⟨(R Z540 u76 76),(R (R Z5222 u93 93) u96 96),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1836,Z6700,Z1836,Z1836⟩,Z2758,(R Z4026 u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R Z5515 u93 93) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u48 Z2035 48),(R Z6872 u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u121 Z2962 121),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4957,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),Z5956,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2289 u112 112),(R Z7288 u116 116),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3424⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5107 u20 20) u84 84) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1605 u93 93) u127 127),Z6400,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2507,(R (R Z7825 u99 99) u116 116),Z2507,Z2507⟩,Z3763⟩,⟨⟨Z606,Z5253,Z606,Z606⟩,⟨Z1897,(R Z6739 u31 31),Z1897,Z1897⟩,(R u126 Z2806 126),(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R u90 Z907 90),(R Z5561 u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u121 Z2115 121),(R Z6957 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3047 121),(R Z4778 u76 76)⟩⟩,⟨⟨⟨Z194,(R Z4985 u96 96),Z194,Z194⟩,⟨(R u90 Z1317 90),Z6028,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2336,(R Z7593 u28 28),Z2336,Z2336⟩,Z3522⟩,⟨⟨(R u1 Z398 1),(R (R Z5129 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u98 Z1743 98),Z6492,(R u98 Z1743 98),(R u98 Z1743 98)⟩,(R Z2581 u34 34),Z3862⟩,⟨⟨(R u16 Z653 16),Z5301,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R Z1945 u34 34),Z6794,(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R u120 Z2855 120),Z4478⟩,⟨⟨(R Z967 u84 84),(R Z5606 u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u98 Z2171 98),Z7040,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R (R Z3121 u116 116) u122 122),(R (R Z4834 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4881 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1082,Z5667,Z1082,Z1082⟩,⟨Z2238,(R Z7154 u99 99),Z2238,Z2238⟩,Z3318⟩,⟨⟨Z294,Z5047,Z294,Z294⟩,⟨Z1377,Z6180,Z1377,Z1377⟩,⟨(R u126 Z2391 126),(R Z7713 u99 99),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3642⟩,⟨⟨(R u90 Z485 90),(R (R Z5168 u20 20) u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1787,(R Z6592 u31 31),Z1787,Z1787⟩,(R Z2665 u99 99),(R Z3974 u76 76)⟩,⟨⟨(R u71 Z748 71),Z5467,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1993 7),(R Z6851 u31 31),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2941 57),(R (R Z4737 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4919 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),Z5730,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 Z2255 48),(R Z7253 u28 28),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3372⟩,⟨⟨(R u71 Z326 71),(R (R Z5092 u20 20) u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z6256 u28 28),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨(R (R Z2448 u112 112) u127 127),(R (R Z7764 u28 28) u116 116),(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3710⟩,⟨⟨(R u16 Z547 16),(R Z5233 u93 93),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R Z1844 u34 34),Z6714,(R Z1844 u34 34),(R Z1844 u34 34)⟩,Z2767,(R Z4042 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z5522 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u120 Z2062 120),Z6878,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4758 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4967 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1182,Z5976,Z1182,Z1182⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7378 u99 99),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3430⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R (R (R Z5113 u20 20) u84 84) u93 93),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u1 Z1674 1),(R Z6424 u99 99),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2518 57),(R Z7838 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3803⟩,⟨⟨Z620,Z5262,Z620,Z620⟩,⟨Z1905,Z6744,Z1905,Z1905⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z917,(R Z5587 u96 96),Z917,Z917⟩,⟨(R u121 Z2123 121),(R Z6985 u99 99),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3060 121),(R Z4801 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4991,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u90 Z1338 90) u122 122),Z6052,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨Z2345,(R Z7613 u99 99),Z2345,Z2345⟩,Z3545⟩,⟨⟨(R u65 Z422 65),(R (R Z5136 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u98 Z1750 98),Z6512,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R Z2586 u34 34),Z3868⟩,⟨⟨Z683,(R (R Z5418 u93 93) u96 96),Z683,Z683⟩,⟨Z1952,(R Z6808 u28 28),Z1952,Z1952⟩,(R u120 Z2907 120),Z4506⟩,⟨⟨Z1032,(R Z5615 u96 96),Z1032,Z1032⟩,⟨(R u98 Z2180 98),Z7049,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u62 Z3192 62),(R Z4841 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24705 ok24705)
