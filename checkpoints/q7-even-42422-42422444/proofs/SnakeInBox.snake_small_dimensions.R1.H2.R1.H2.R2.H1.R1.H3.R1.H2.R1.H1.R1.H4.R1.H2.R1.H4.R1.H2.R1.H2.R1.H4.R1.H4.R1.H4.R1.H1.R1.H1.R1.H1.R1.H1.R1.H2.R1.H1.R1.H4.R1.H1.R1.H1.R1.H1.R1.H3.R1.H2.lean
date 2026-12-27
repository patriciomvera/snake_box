import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s26310 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 15033630846) (lf 90117) (lf 90117)) (node (lf 10847144904496058220550) (lf 1103472078994309146) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1712209) (lf 936857579513495584) (lf 1712209) (lf 1712209)) (lf 3260711)) (node (node (lf 900803498022609030) (lf 136354475638828) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 864788446912544912) (lf 1130517867088445482) (lf 864788446912544912) (lf 864788446912544912)) (lf 140752589652176) (lf 3375461)) (node (node (lf 1812111379) (lf 119860190232666) (lf 1812111379) (lf 1812111379)) (node (lf 12953575599) (lf 5534653800828964536328) (lf 12953575599) (lf 12953575599)) (lf 1630370142498668586) (lf 16643325963)) (node (node (lf 18143888236557) (lf 1130525561388253192) (lf 18143888236557) (lf 18143888236557)) (node (lf 1044949476249747652) (lf 7674737324360576057356) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 2105589) (lf 136354743484427))) (node (node (node (lf 1204359) (lf 837755299711893532) (lf 1204359) (lf 1204359)) (node (lf 90067113590792198824411146) (lf 16845766688) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14698569923) (lf 1044931881714122790) (lf 14698569923) (lf 14698569923)) (lf 3473717)) (node (node (lf 112710479126669) (lf 123159932780596) (lf 112710479126669) (lf 112710479126669)) (node (lf 1387137825643986964) (lf 138003608895582) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 125909316706469) (lf 3441009)) (node (node (lf 86321931657363) (lf 1035951074228093018) (lf 86321931657363) (lf 86321931657363)) (node (lf 4765294659) (lf 1071947979906400264) (lf 4765294659) (lf 4765294659)) (lf 974947) (lf 16643424267)) (node (node (lf 2080595991) (lf 138000521592844) (lf 2080595991) (lf 2080595991)) (node (lf 8043708269824413548682) (lf 8560181044298291658772) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3162371) (lf 10200973352))) (node (node (node (lf 2483134469) (lf 119852807651368) (lf 2483134469) (lf 2483134469)) (node (lf 1351104630041640972) (lf 1103490771363348516) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 122610245066907) (lf 7674755355251759988778) (lf 122610245066907) (lf 122610245066907)) (lf 3195205)) (node (node (lf 647215) (lf 136352865140794) (lf 647215) (lf 647215)) (node (lf 1107989974287270038) (lf 16443621560) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 131407277777063) (lf 3359103)) (node (node (lf 101715094446217) (lf 15033417834) (lf 101715094446217) (lf 101715094446217)) (node (lf 112713432342723) (lf 792714907673067532) (lf 112713432342723) (lf 112713432342723)) (lf 2056403) (lf 1035933476472012864)) (node (node (lf 1297071879269629968) (lf 137998641659924) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 114912724082829) (lf 7305676347593705472022) (lf 114912724082829) (lf 114912724082829)) (lf 3293449) (lf 13423018036))) (node (node (node (lf 581639) (lf 16644833320) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 1130511269750145062) (lf 1433647) (lf 1433647)) (lf 8523604047) (lf 3178833)) (node (node (lf 7600842271574581133446) (lf 136351925125178) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 102816351084699) (lf 1103509465343000646) (lf 102816351084699) (lf 102816351084699)) (lf 7047274597) (lf 136349911056391)) (node (node (lf 85232590957989897410068490) (lf 1103473177297993736) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 127007486189767) (lf 7453178237092054122508) (lf 127007486189767) (lf 127007486189767)) (lf 1153058410315284712) (lf 136354072313867)) (node (node (lf 1351717) (lf 1130493676490096662) (lf 1351717) (lf 1351717)) (node (lf 5436465223) (lf 7674755344256643710998) (lf 5436465223) (lf 5436465223)) (lf 3277079) (lf 119860190445658)))) (node (node (node (node (lf 155659) (lf 136354878128230) (lf 155659) (lf 155659)) (node (lf 15503515811) (lf 138000521707546) (lf 15503515811) (lf 15503515811)) (node (lf 123709085573325) (lf 1071947981785448484) (lf 123709085573325) (lf 123709085573325)) (lf 3195179)) (node (node (lf 352267) (lf 94566456573996) (lf 352267) (lf 352267)) (node (lf 105564995944592) (lf 16443179184) (lf 105564995944592) (lf 105564995944592)) (lf 7181492323) (lf 3506533)) (node (node (lf 10403094675) (lf 16644833480) (lf 10403094675) (lf 10403094675)) (node (lf 864796144299262110) (lf 7453160220494521352200) (lf 864796144299262110) (lf 864796144299262110)) (lf 15906480301) (lf 918828887084204043)) (node (node (lf 86322065875085) (lf 666609718919331852) (lf 86322065875085) (lf 86322065875085)) (node (lf 1044949476249747592) (lf 828747003763834900) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2007261) (lf 126453166358630))) (node (node (node (lf 1335435) (lf 136352864895004) (lf 1335435) (lf 1335435)) (node (lf 102816082665643) (lf 138002265882656) (lf 102816082665643) (lf 102816082665643)) (node (lf 22817570836) (lf 891813892429758502) (lf 22817570836) (lf 22817570836)) (lf 3391803)) (node (node (lf 112711552835717) (lf 125359358771252) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819308711) (lf 16846274736) (lf 12819308711) (lf 12819308711)) (lf 9003074085041039229092) (lf 3506547)) (node (node (lf 85772108734610) (lf 1117018066544001114) (lf 85772108734610) (lf 85772108734610)) (node (lf 13624713411) (lf 1044931879700856840) (lf 13624713411) (lf 13624713411)) (lf 811059) (lf 981886982408585274)) (node (node (lf 6375596055) (lf 1130512367516958732) (lf 6375596055) (lf 6375596055)) (node (lf 981897982089117834) (lf 693636808134836246) (lf 981897982089117834) (lf 981897982089117834)) (lf 3252619) (lf 112160387203112))) (node (node (node (lf 10000343173) (lf 123157785034792) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577771) (lf 1103496268921569316) (lf 130304007577771) (lf 130304007577771)) (node (lf 9224371956933029675162) (lf 936857585956028486) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3260743)) (node (node (lf 1302673) (lf 8486484160886587736122) (lf 1302673) (lf 1302673)) (node (lf 12953526425) (lf 1130517868430622782) (lf 12953526425) (lf 12953526425)) (lf 131407143526567) (lf 3506559)) (node (node (lf 828746454143238280) (lf 136354743533668) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125907571875973) (lf 7305577262904345001996) (lf 125907571875973) (lf 125907571875973)) (lf 1728691) (lf 105562176995392)) (node (node (lf 2885984291) (lf 1103475377126588436) (lf 2885984291) (lf 2885984291)) (node (lf 114912724033677) (lf 909823891819020310) (lf 114912724033677) (lf 114912724033677)) (lf 3244301) (lf 16644243508))) (node (node (node (lf 1630343) (lf 16643866664) (lf 1630343) (lf 1630343)) (node (lf 11879702699) (lf 1130517866820010022) (lf 11879702699) (lf 11879702699)) (lf 1008928926708908190) (lf 3342673)) (node (node (lf 5435957261) (lf 1117012567240949824) (lf 5435957261) (lf 5435957261)) (node (lf 1126002723126591642) (lf 1130525565817438282) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1621353597059760168) (lf 94560953106443)) (node (node (lf 120407060603027) (lf 134701986676744) (lf 120407060603027) (lf 120407060603027)) (node (lf 1035941177416278150) (lf 882782497342226444) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1153058410180968632) (lf 126458870718566)) (node (node (lf 55528894341157) (lf 138000521674774) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989319) (lf 891797393312579610) (lf 6375989319) (lf 6375989319)) (lf 3195163) (lf 13423018090)))) (node (node (node (node (lf 548883) (lf 918820090991149084) (lf 548883) (lf 548883)) (node (lf 57727112241189) (lf 1130514567479771162) (lf 57727112241189) (lf 57727112241189)) (node (lf 123709085556881) (lf 891809494249029668) (lf 123709085556881) (lf 123709085556881)) (lf 3375405)) (node (node (lf 1400971) (lf 123158187737140) (lf 1400971) (lf 1400971)) (node (lf 3557187603) (lf 134703329181764) (lf 3557187603) (lf 3557187603)) (lf 15504007363) (lf 3359083)) (node (node (lf 12013723795) (lf 16644636798) (lf 12013723795) (lf 12013723795)) (node (lf 21475368992) (lf 6272631650169745866760) (lf 21475368992) (lf 21475368992)) (lf 131407076245678) (lf 94565113888779)) (node (node (lf 120956816408716) (lf 134699569905676) (lf 120956816408716) (lf 120956816408716)) (node (lf 58829174317131) (lf 891794094777696276) (lf 58829174317131) (lf 58829174317131)) (lf 1720444884832141406) (lf 16644030475))) (node (node (node (lf 1597603) (lf 1117012564825030684) (lf 1597603) (lf 1597603)) (node (lf 837765199746654346) (lf 1130494776941264932) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6375923735) (lf 1044936279760633894) (lf 6375923735) (lf 6375923735)) (lf 3277119)) (node (node (lf 7527046280383705464964) (lf 15033417780) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16577405079) (lf 138001998348358) (lf 16577405079) (lf 16577405079)) (lf 1892455) (lf 3219847)) (node (node (lf 1237015) (lf 119855224012890) (lf 1237015) (lf 1237015)) (node (lf 14161600707) (lf 1071978766232436744) (lf 14161600707) (lf 14161600707)) (lf 2007267) (lf 102263910383674)) (node (node (lf 14966579355) (lf 1103503963892465676) (lf 14966579355) (lf 14966579355)) (node (lf 42336231399437) (lf 7305604289999667413014) (lf 42336231399437) (lf 42336231399437)) (lf 3318163) (lf 10201415720))) (node (node (node (lf 11074117765) (lf 136352327270440) (lf 11074117765) (lf 11074117765)) (node (lf 130304007577765) (lf 134706147655716) (lf 130304007577765) (lf 130304007577765)) (node (lf 15101305051) (lf 1044943977549987910) (lf 15101305051) (lf 15101305051)) (lf 3195211)) (node (node (lf 1433739) (lf 1026943872825851962) (lf 1433739) (lf 1433739)) (node (lf 1531963) (lf 1130512371275055172) (lf 1531963) (lf 1531963)) (lf 131407143297191) (lf 10201686068)) (node (node (lf 50029725442067) (lf 136354877915238) (lf 50029725442067) (lf 50029725442067)) (node (lf 8412634141899923931268) (lf 8559955859918876213260) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8523800679) (lf 1026932871938015243)) (node (node (lf 12013838499) (lf 138000521658388) (lf 12013838499) (lf 12013838499)) (node (lf 8707854109071898132676) (lf 130853696094230) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3211535) (lf 1026922979823222842))) (node (node (node (lf 9740061023700435124228) (lf 1116994973712465964) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745452199) (lf 134701986955306) (lf 11745452199) (lf 11745452199)) (lf 122610177917086) (lf 3490133)) (node (node (lf 9731940489) (lf 123158188245056) (lf 9731940489) (lf 9731940489)) (node (lf 69823350956079) (lf 1103509466014089296) (lf 69823350956079) (lf 69823350956079)) (lf 136904835899593) (lf 105562176487464)) (node (node (lf 120409073868947) (lf 1103486371437723656) (lf 120409073868947) (lf 120409073868947)) (node (lf 110514274869385) (lf 828753600296828940) (lf 110514274869385) (lf 110514274869385)) (lf 1007707) (lf 16644833415)) (node (node (lf 125355869642914) (lf 1130512368188047382) (lf 125355869642914) (lf 125355869642914)) (node (lf 16040730831) (lf 1044936278955327514) (lf 16040730831) (lf 16040730831)) (lf 3522845) (lf 123159933288538)))) (node (node (node (node (lf 1204357) (lf 136349911253020) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 134701180551200) (lf 1400875) (lf 1400875)) (node (lf 941365585509941392) (lf 1044936279626416164) (lf 941365585509941392) (lf 941365585509941392)) (lf 3522861)) (node (node (lf 80999653353768227677749252) (lf 16644636724) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12550824099) (lf 138002266718282) (lf 12550824099) (lf 12550824099)) (lf 1603338648727339076) (lf 3539307)) (node (node (lf 7748434236364146507923) (lf 1117018065604477004) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140750441922744) (lf 1071946880394756104) (lf 140750441922744) (lf 140750441922744)) (lf 24696914000) (lf 15033524276)) (node (node (lf 2214846491) (lf 1130494775330652172) (lf 2214846491) (lf 2214846491)) (node (lf 99739700883462732043010058) (lf 909823891684802580) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17249018081) (lf 123155772538908))) (node (node (node (lf 1409359877) (lf 136349911695388) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 138000521789476) (lf 24741897609229) (lf 24741897609229)) (node (lf 1558312547588464666) (lf 1044931881982558250) (lf 1558312547588464666) (lf 1558312547588464666)) (lf 3440961)) (node (node (lf 385035) (lf 8456585268) (lf 385035) (lf 385035)) (node (lf 16577454231) (lf 134705074077790) (lf 16577454231) (lf 16577454231)) (lf 131407277777123) (lf 3441021)) (node (node (lf 711652314142883974) (lf 125359358984292) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8338874188302428700867) (lf 666609712812425228) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2023651) (lf 102263910547514)) (node (node (lf 999903581552459926) (lf 1130485979774369812) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1495237412451287052) (lf 855766396733489174) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3178761) (lf 109962706747436))) (node (node (node (lf 13221798021) (lf 136353132675112) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907620) (lf 138000521805862) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 15101304989) (lf 8560181067388035842110) (lf 15101304989) (lf 15101304989)) (lf 3440973)) (node (node (lf 1695879) (lf 1117018064396517434) (lf 1695879) (lf 1695879)) (node (lf 11585104751532957843482) (lf 1130514570432561222) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 9076843046387410583718) (lf 15033630855)) (node (node (lf 50031738707987) (lf 134699301470216) (lf 50031738707987) (lf 50031738707987)) (node (lf 1630279) (lf 7674521151578461880332) (lf 1630279) (lf 1630279)) (lf 2040055) (lf 123159933149274)) (node (node (lf 15235080355) (lf 138004682407956) (lf 15235080355) (lf 15235080355)) (node (lf 8707854107422429315212) (lf 7305766419586253045782) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3326223) (lf 109964048924736))) (node (node (node (lf 684626317392527492) (lf 981879283881033772) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 16040452263) (lf 1130511270018580522) (lf 16040452263) (lf 16040452263)) (lf 123709958095056) (lf 3490139)) (node (node (lf 14026940553) (lf 136352327778368) (lf 14026940553) (lf 14026940553)) (node (lf 11732696719070832476190) (lf 138004683014238) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 136355080077512) (lf 126453166161960)) (node (node (lf 8043618171440365453450) (lf 1130514566271811592) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128107132035269) (lf 936845488912203788) (lf 128107132035269) (lf 128107132035269)) (lf 3113082) (lf 15033417739)) (node (node (lf 125355869642884) (lf 1130525562327777302) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966972615) (lf 130853292556320) (lf 14966972615) (lf 14966972615)) (lf 3277089) (lf 119856969007194))))) (node (node (node (node (node (lf 155653) (lf 1035953268822163556) (lf 155653) (lf 155653)) (node (lf 10847144907794660253702) (lf 1130493676758532122) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5436465229) (lf 1044943972181000224) (lf 5436465229) (lf 5436465229)) (lf 3309863)) (node (node (lf 1138699) (lf 123156846067756) (lf 1138699) (lf 1138699)) (node (lf 105564995961004) (lf 1103503965905731626) (lf 105564995961004) (lf 105564995961004)) (lf 1859683) (lf 3391845)) (node (node (lf 1812127763) (lf 125359359590500) (lf 1812127763) (lf 1812127763)) (node (lf 12953575583) (lf 7231754255613330292744) (lf 12953575583) (lf 12953575583)) (lf 13355992207350703931434) (lf 16644137000)) (node (node (lf 15944730714125) (lf 1103509461182251016) (lf 15944730714125) (lf 15944730714125)) (node (lf 936859236700815496) (lf 8560181039900245147660) (lf 936859236700815496) (lf 936859236700815496)) (lf 2105581) (lf 136354743804004))) (node (node (node (lf 1335431) (lf 1116994972638724124) (lf 1335431) (lf 1335431)) (node (lf 90068884478223274941366282) (lf 16845832224) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569875) (lf 130853696225318) (lf 14698569875) (lf 14698569875)) (lf 3506485)) (node (node (lf 112711552868493) (lf 1026940568519524404) (lf 112711552868493) (lf 112711552868493)) (node (lf 169328347742228) (lf 134705745100904) (lf 169328347742228) (lf 169328347742228)) (lf 128108474179749) (lf 3457393)) (node (node (lf 86321931657349) (lf 123159932911706) (lf 86321931657349) (lf 86321931657349)) (node (lf 5033730115) (lf 1071950178929688584) (lf 5033730115) (lf 5033730115)) (lf 974899) (lf 16644137012)) (node (node (lf 4228112411) (lf 134702523580428) (lf 4228112411) (lf 4228112411)) (node (lf 927853687049044106) (lf 1071967771921301524) (lf 927853687049044106) (lf 927853687049044106)) (lf 3187075) (lf 102264782405672))) (node (node (node (lf 4630618117) (lf 15032811560) (lf 4630618117) (lf 4630618117)) (node (lf 164929764360204) (lf 1130512369127571492) (lf 164929764360204) (lf 164929764360204)) (node (lf 122610245001371) (lf 127555698294888) (lf 122610245001371) (lf 122610245001371)) (lf 3162439)) (node (node (lf 81605370723245044590002182) (lf 918836585679126586) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1107986675349635222) (lf 16846274744) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 135805324288199) (lf 3383707)) (node (node (lf 828746454143238280) (lf 16644833406) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 125907571876035) (lf 828743704692031500) (lf 125907571876035) (lf 125907571876035)) (lf 2056371) (lf 1035933476740448320)) (node (node (lf 1297071879269613584) (lf 1103472078591655956) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 112713566560397) (lf 7674611229068567592982) (lf 112713566560397) (lf 112713566560397)) (lf 3326217) (lf 15033630772))) (node (node (node (lf 1122439) (lf 15033417768) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 1130512369261789222) (lf 3154468903) (lf 3154468903)) (lf 123710025195727) (lf 3211601)) (node (node (lf 1187857) (lf 136352865189952) (lf 1187857) (lf 1187857)) (node (lf 1126004372998078634) (lf 1130531063107223622) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 57731273498665) (lf 136349911056395)) (node (node (lf 102815008792731) (lf 1130494775062216712) (lf 102815008792731) (lf 102815008792731)) (node (lf 927851487757353094) (lf 7674539165976971395084) (lf 927851487757353094) (lf 927851487757353094)) (lf 9445854497302812360888) (lf 136354072715354)) (node (node (lf 29140078370853) (lf 1130494776001740822) (lf 29140078370853) (lf 29140078370853)) (node (lf 6376005711) (lf 8191264178321450680342) (lf 6376005711) (lf 6376005711)) (lf 3293463) (lf 15034024088)))) (node (node (node (node (lf 286731) (lf 16644243562) (lf 286731) (lf 286731)) (node (lf 15503581351) (lf 138001058578458) (lf 15503581351) (lf 15503581351)) (node (lf 123709085573321) (lf 792727003911766052) (lf 123709085573321) (lf 123709085573321)) (lf 3244331)) (node (node (lf 614411) (lf 136350985601068) (lf 614411) (lf 614411)) (node (lf 1466419) (lf 16845832368) (lf 1466419) (lf 1466419)) (lf 15504023779) (lf 3539301)) (node (node (lf 12013707411) (lf 15034024062) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 7674521149379438624776) (lf 1581121) (lf 1581121)) (lf 130307430383788) (lf 123156845395979)) (node (node (lf 121506572181645) (lf 1130484879725854732) (lf 121506572181645) (lf 121506572181645)) (node (lf 1044949476249731208) (lf 7305604288900155785236) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 1941725) (lf 16644104298))) (node (node (node (lf 1597579) (lf 1008918477186629660) (lf 1597579) (lf 1597579)) (node (lf 102815948431523) (lf 138002668584992) (lf 102815948431523) (lf 102815948431523)) (node (lf 778311) (lf 909828290939273254) (lf 778311) (lf 778311)) (lf 3440955)) (node (node (lf 112711552966797) (lf 126458870415412) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819308695) (lf 138001461477438) (lf 12819308695) (lf 12819308695)) (lf 9003056068993060733092) (lf 3252619)) (node (node (lf 83572884127876) (lf 1026940570264436826) (lf 83572884127876) (lf 83572884127876)) (node (lf 14161584323) (lf 130853695979528) (lf 14161584323) (lf 14161584323)) (lf 1666398940256026674) (lf 981886982677020730)) (node (node (lf 6375858207) (lf 1130514566540247052) (lf 6375858207) (lf 6375858207)) (node (lf 1679437) (lf 792718206879088662) (lf 1679437) (lf 1679437)) (lf 3260675) (lf 119856968712232))) (node (node (node (lf 11074084997) (lf 102261695397928) (lf 11074084997) (lf 11074084997)) (node (lf 95119232770189) (lf 1103503965503078436) (lf 95119232770189) (lf 95119232770189)) (node (lf 9224371956933029609626) (lf 1044943977013116998) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3293511)) (node (node (lf 1433745) (lf 981886980462428218) (lf 1433745) (lf 1433745)) (node (lf 16711688377) (lf 1130525565012131902) (lf 16711688377) (lf 16711688377)) (lf 127008828350631) (lf 3539327)) (node (node (lf 101165338640520) (lf 136354743697508) (lf 101165338640520) (lf 101165338640520)) (node (lf 125907840311429) (lf 7453151215494289850380) (lf 125907840311429) (lf 125907840311429)) (lf 9224480056518695862450) (lf 16644636807)) (node (node (lf 2886000675) (lf 1130496974890811412) (lf 2886000675) (lf 2886000675)) (node (lf 121510062301325) (lf 936845489583292438) (lf 121510062301325) (lf 121510062301325)) (lf 3260685) (lf 10201579572))) (node (node (node (lf 1122313) (lf 8456585256) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 1103503965637296166) (lf 11879702695) (lf 11879702695)) (lf 123160269373598) (lf 3375445)) (node (node (lf 2214731785) (lf 1026943873228505152) (lf 2214731785) (lf 2214731785)) (node (lf 9224227823600260169882) (lf 1103509465611436106) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 136904835916005) (lf 94567328481320)) (node (node (lf 120409073885339) (lf 138000521560072) (lf 120409073885339) (lf 120409073885339)) (node (lf 1035941177349128326) (lf 891789696731185164) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2056315) (lf 15033491562)) (node (node (lf 125905692565667) (lf 1130507970141470742) (lf 125905692565667) (lf 125905692565667)) (node (lf 14027448523) (lf 792723704705744922) (lf 14027448523) (lf 14027448523)) (lf 3244315) (lf 16644636824)))) (node (node (node (node (lf 548899) (lf 136349911154716) (lf 548899) (lf 548899)) (node (lf 57727112241161) (lf 1130517866014703642) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085524113) (lf 909823892758544420) (lf 123709085524113) (lf 123709085524113)) (lf 3391789)) (node (node (lf 1663115) (lf 136352327270452) (lf 1663115) (lf 1663115)) (node (lf 1532083) (lf 134703463399494) (lf 1532083) (lf 1532083)) (lf 15504007331) (lf 3391851)) (node (node (lf 14161207443) (lf 1117012568046256204) (lf 14161207443) (lf 14161207443)) (node (lf 106115691389105) (lf 792723703497785352) (lf 106115691389105) (lf 106115691389105)) (lf 16040706222) (lf 136350984929291)) (node (node (lf 990878240020267148) (lf 137998104789004) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 58829979623499) (lf 828752501322055700) (lf 58829979623499) (lf 58829979623499)) (lf 1720444884832141374) (lf 16644137086))) (node (node (node (lf 7158066364012550996100) (lf 136354475507740) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 1130496975964553252) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1794139) (lf 130854233096230) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 7527046286980976582794) (lf 136354743484468) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819259543) (lf 138002266783818) (lf 12819259543) (lf 12819259543)) (lf 57731273252903) (lf 3375485)) (node (node (lf 1252017190627065862) (lf 136354072608858) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 15235342531) (lf 1071984263790657544) (lf 15235342531) (lf 15235342531)) (lf 2007251) (lf 136351924568071)) (node (node (lf 12819095703) (lf 1130525561656688652) (lf 12819095703) (lf 12819095703)) (node (lf 44535388872717) (lf 7674539171474529533974) (lf 44535388872717) (lf 44535388872717)) (lf 3350935) (lf 16644243496))) (node (node (node (lf 13221601413) (lf 15034023976) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577741) (lf 138004682539044) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832853197) (lf 1044946176573243466) (lf 14832853197) (lf 14832853197)) (lf 3244363)) (node (node (lf 1695883) (lf 1035951072080609338) (lf 1695883) (lf 1695883)) (node (lf 34638576050203) (lf 1130517868833275972) (lf 34638576050203) (lf 34638576050203)) (lf 9076870068535266394310) (lf 102264783069242)) (node (node (lf 50031738724379) (lf 16644030570) (lf 50031738724379) (lf 50031738724379)) (node (lf 1026930679425286276) (lf 1071938084570038284) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1040503) (lf 112157300195339)) (node (node (lf 15235063971) (lf 1130507970007253012) (lf 15235063971) (lf 15235063971)) (node (lf 8117504253868195217548) (lf 909828289865531414) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3244303) (lf 1035930179077980218))) (node (node (node (lf 1188972292932182022) (lf 1116998272247398444) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 12819226795) (lf 138000521838634) (lf 12819226795) (lf 12819226795)) (lf 123710025212113) (lf 3359067)) (node (node (lf 11879456909) (lf 1117018064799170624) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956063) (lf 1130531063778312272) (lf 69823350956063) (lf 69823350956063)) (lf 136355080093924) (lf 105562444922920)) (node (node (lf 6862900449933387776138) (lf 1130507969201946632) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 128107132035271) (lf 7453250294686092181516) (lf 128107132035271) (lf 128107132035271)) (lf 1007675) (lf 16644833291)) (node (node (lf 1026915284114751620) (lf 1130514567211335702) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 8560181047596826542106) (lf 13893198023) (lf 13893198023)) (lf 3178785) (lf 1026940572009267290)))) (node (node (node (node (lf 1335429) (lf 900822190524940316) (lf 1335429) (lf 1335429)) (node (lf 58827831877675) (lf 137999849668640) (lf 58827831877675) (lf 58827831877675)) (node (lf 1008921229322190992) (lf 1071984265669705764) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3375413)) (node (node (lf 81000833945388945089052676) (lf 13422805044) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12550824083) (lf 134704134488144) (lf 12550824083) (lf 12550824083)) (lf 1603338648727339044) (lf 3285391)) (node (node (lf 1220629) (lf 1117019165116121164) (lf 1220629) (lf 1220629)) (node (lf 140750441922736) (lf 792724803009429512) (lf 140750441922736) (lf 140750441922736)) (lf 3014760) (lf 125351036878859)) (node (node (lf 2214846487) (lf 1103475376589717516) (lf 2214846487) (lf 2214846487)) (node (lf 120410416455883) (lf 1044931880506163220) (lf 120410416455883) (lf 120410416455883)) (lf 17249018049) (lf 85772108382236))) (node (node (node (lf 2483101701) (lf 85770363551772) (lf 2483101701) (lf 2483101701)) (node (lf 1351104630041640972) (lf 134702523777060) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12765696389844702937114) (lf 1044936280029069354) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3473729)) (node (node (lf 385031) (lf 16644030516) (lf 385031) (lf 385031)) (node (lf 16577257623) (lf 138003608961118) (lf 16577257623) (lf 16577257623)) (lf 128108608643239) (lf 3473789)) (node (node (lf 84122774184073) (lf 136354878718054) (lf 84122774184073) (lf 84122774184073)) (node (lf 1613893) (lf 6051198665889813790732) (lf 1613893) (lf 1613893)) (lf 2023635) (lf 109964048785472)) (node (node (lf 35736342732817) (lf 693635714730115092) (lf 35736342732817) (lf 35736342732817)) (node (lf 1495239061920055308) (lf 936831191234117654) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3211529) (lf 123156846280748))) (node (node (node (lf 73735) (lf 119853881704488) (lf 73735) (lf 73735)) (node (lf 1062946280693907596) (lf 134702523793446) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14832738461) (lf 7674755366246876266558) (lf 14832738461) (lf 14832738461)) (lf 3457357)) (node (node (lf 1433759) (lf 1117019163908161594) (lf 1433759) (lf 1433759)) (node (lf 11585104749883086422042) (lf 1130517868967493702) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 9076870068535266164902) (lf 16644243591)) (node (node (lf 85231410240267290920763402) (lf 137997836353544) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12027736546106338197510) (lf 6272586616372495335436) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 2023655) (lf 123159932780555)) (node (node (lf 12013887651) (lf 1130488178931875862) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898083468) (lf 7674701301061115166742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3162391) (lf 123158188458048))) (node (node (node (lf 7379382255801213173892) (lf 1117012565898772524) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583343) (lf 1130512369530224682) (lf 16040583343) (lf 16040583343)) (lf 140752589668572) (lf 3539291)) (node (node (lf 14027202705) (lf 136353133690956) (lf 14027202705) (lf 14027202705)) (node (lf 12953575611) (lf 134706148212840) (lf 12953575611) (lf 12953575611)) (lf 58830516477995) (lf 7113867275)) (node (node (lf 8043618172539877081226) (lf 1103496267042521096) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 114912455598217) (lf 1044931879969292300) (lf 114912455598217) (lf 114912455598217)) (lf 2105595) (lf 125351439925259)) (node (node (lf 1368103) (lf 1103509462121775126) (lf 1368103) (lf 1368103)) (node (lf 16040714439) (lf 108863462883360) (lf 16040714439) (lf 16040714439)) (lf 3326241) (lf 125359359197284))))) (node (node (node (node (node (lf 286725) (lf 136354743910500) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 1130494776270176282) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436448785) (lf 792724804888477732) (lf 5436448785) (lf 5436448785)) (lf 3375401)) (node (node (lf 106507) (lf 1117018063456993324) (lf 106507) (lf 106507)) (node (lf 97318457409680) (lf 1130525563669954602) (lf 97318457409680) (lf 97318457409680)) (lf 6913040483) (lf 3424613)) (node (node (lf 3422773267) (lf 126458871218278) (lf 3422773267) (lf 3422773267)) (node (lf 12819325103) (lf 5682272789415183171592) (lf 12819325103) (lf 12819325103)) (lf 15906676941) (lf 9329164328)) (node (node (lf 18143888187405) (lf 138004682309640) (lf 18143888187405) (lf 18143888187405)) (node (lf 8560226109437932765320) (lf 792716007721582612) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2105565) (lf 125353654730852))) (node (node (node (lf 1597575) (lf 864776897476165660) (lf 1597575) (lf 1597575)) (node (lf 90068884532267570048622602) (lf 138001460477984) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119860928987282) (lf 855785095410728998) (lf 119860928987282) (lf 119860928987282)) (lf 3522869)) (node (node (lf 95118293049477) (lf 136354072313908) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416606375) (lf 138004279984232) (lf 12416606375) (lf 12416606375)) (lf 130307497435301) (lf 3482023)) (node (node (lf 702645114753925252) (lf 136354476015706) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 5033746499) (lf 101166882029576) (lf 5033746499) (lf 5033746499)) (lf 1007715) (lf 8456142859)) (node (node (lf 6375596059) (lf 138001058463756) (lf 6375596059) (lf 6375596059)) (node (lf 981897982156300426) (lf 1071971070456234004) (lf 981897982156300426) (lf 981897982156300426)) (lf 3195139) (lf 105563317338152))) (node (node (node (lf 4630814725) (lf 7113965608) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292645) (lf 1103492970386636836) (lf 97318390292645) (lf 97318390292645)) (node (lf 120410684874907) (lf 15973417136) (lf 120410684874907) (lf 120410684874907)) (lf 3211591)) (node (node (lf 1187979) (lf 1117004870256787514) (lf 1187979) (lf 1187979)) (node (lf 1107989974287171734) (lf 1130512370872401982) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 128108608413863) (lf 3408255)) (node (node (lf 84122707067016) (lf 1117019166726733924) (lf 84122707067016) (lf 84122707067016)) (node (lf 125907840311491) (lf 7010429357724455305228) (lf 125907840311491) (lf 125907840311491)) (lf 1859795) (lf 136352327852096)) (node (node (lf 1335331) (lf 1130493676355878932) (lf 1335331) (lf 1335331)) (node (lf 121510062301381) (lf 101166882144278) (lf 121510062301381) (lf 121510062301381)) (lf 3178765) (lf 125354526933044))) (node (node (node (lf 1237127) (lf 136354743484456) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 1130514568285077542) (lf 4228243499) (lf 4228243499)) (lf 123710025195679) (lf 3244369)) (node (node (lf 1140957193) (lf 1117004870659440704) (lf 1140957193) (lf 1140957193)) (node (lf 1126004372998078618) (lf 138004682817606) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 7047274537) (lf 136349911965724)) (node (node (lf 120407194837147) (lf 1103475376321282056) (lf 120407194837147) (lf 120407194837147)) (node (lf 8486430125394151096454) (lf 1071941383104970764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1153058410315284664) (lf 119855223881739)) (node (node (lf 55528357437477) (lf 1130496975025029142) (lf 55528357437477) (lf 55528357437477)) (node (lf 5302214727) (lf 101165404782618) (lf 5302214727) (lf 5302214727)) (lf 3326231) (lf 125357748584548)))) (node (node (node (node (lf 548875) (lf 10201579626) (lf 548875) (lf 548875)) (node (lf 1035923583015338118) (lf 1130507970409906202) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123709085556937) (lf 101166882258980) (lf 123709085556937) (lf 123709085556937)) (lf 3260715)) (node (node (lf 1155211) (lf 123157785034804) (lf 1155211) (lf 1155211)) (node (lf 3959857203) (lf 134702926528574) (lf 3959857203) (lf 3959857203)) (lf 15369789635) (lf 3408231)) (node (node (lf 14161191059) (lf 136354744303716) (lf 14161191059) (lf 14161191059)) (node (lf 21475369022) (lf 8191029983444245594120) (lf 21475369022) (lf 21475369022)) (lf 16040902862) (lf 1026915279751708683)) (node (node (lf 86321998758028) (lf 1130485979237498892) (lf 86321998758028) (lf 86321998758028)) (node (lf 1663051) (lf 1071941383641841684) (lf 1663051) (lf 1663051)) (lf 1153058959936815324) (lf 16643866635))) (node (node (node (lf 1335443) (lf 1117004868243521564) (lf 1335443) (lf 1335443)) (node (lf 102816082649251) (lf 138003608223776) (lf 102816082649251) (lf 102816082649251)) (node (lf 778263) (lf 936849888703545382) (lf 778263) (lf 778263)) (lf 3473723)) (node (node (lf 6346382602072256233604) (lf 15033253940) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416508055) (lf 134703329247300) (lf 12416508055) (lf 12416508055)) (lf 9003074083391570215076) (lf 3449251)) (node (node (lf 85771907383428) (lf 1117019166055645274) (lf 85771907383428) (lf 85771907383428)) (node (lf 15235326147) (lf 1044936277747367944) (lf 15235326147) (lf 15235326147)) (lf 2023669) (lf 1026922978950807610)) (node (node (lf 10671579287) (lf 1103496267310956556) (lf 10671579287) (lf 10671579287)) (node (lf 44535388921925) (lf 828747003898052630) (lf 44535388921925) (lf 44535388921925)) (lf 3285391) (lf 15033630760))) (node (node (node (lf 13221568645) (lf 136351924568104) (lf 13221568645) (lf 13221568645)) (node (lf 130303739125901) (lf 1130525563267301412) (lf 130303739125901) (lf 130303739125901)) (node (lf 9224362949183415074970) (lf 130855172702278) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3342663)) (node (node (lf 1695889) (lf 1117012566838296634) (lf 1695889) (lf 1695889)) (node (lf 16711622809) (lf 138004682752062) (lf 16711622809) (lf 16711622809)) (lf 135805726941383) (lf 85772108652572)) (node (node (lf 101165338624136) (lf 136354877751398) (lf 101165338624136) (lf 101165338624136)) (node (lf 1026932878649893058) (lf 7674512144379207122956) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 2040053) (lf 16644636811)) (node (node (lf 11208532131) (lf 134701986775060) (lf 11208532131) (lf 11208532131)) (node (lf 130306155323533) (lf 999895884366594070) (lf 130306155323533) (lf 130306155323533)) (lf 3326221) (lf 109963646271546))) (node (node (node (lf 9740061023700435124228) (lf 16644030504) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819243183) (lf 1130525563401519142) (lf 12819243183) (lf 12819243183)) (lf 1008928926708908190) (lf 3424597)) (node (node (lf 5435957257) (lf 123158188081216) (lf 5435957257) (lf 5435957257)) (node (lf 1564735) (lf 138004682850378) (lf 1564735) (lf 1564735)) (lf 128108608659657) (lf 3489988619)) (node (node (lf 102815008776339) (lf 134702523547656) (lf 102815008776339) (lf 102815008776339)) (node (lf 114912455614661) (lf 792723703766220812) (lf 114912455614661) (lf 114912455614661)) (lf 1040507) (lf 15033253899)) (node (node (lf 125905692565637) (lf 1103489670912180246) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448519) (lf 828753601236353050) (lf 14027448519) (lf 14027448519)) (lf 3277083) (lf 13423018110)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987276057215004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 1130525562596212762) (lf 57727112224777) (lf 57727112224777)) (node (lf 1008921229322191048) (lf 1044931881579905060) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3440941)) (node (node (lf 1155085) (lf 119860189937716) (lf 1155085) (lf 1155085)) (node (lf 1466531) (lf 138001998282822) (lf 1466531) (lf 1466531)) (lf 1876069) (lf 3441003)) (node (node (lf 12013756563) (lf 136354475901004) (lf 12013756563) (lf 12013756563)) (node (lf 141300197695665) (lf 828752500516749320) (lf 141300197695665) (lf 141300197695665)) (lf 131407076245678) (lf 136350985707564)) (node (node (lf 120956816359564) (lf 1103472078054785036) (lf 120956816359564) (lf 120956816359564)) (node (lf 58829979639883) (lf 8560027921910960783380) (lf 58829979639883) (lf 58829979639883)) (lf 14093884496544902398014) (lf 85772107841564))) (node (node (node (lf 1089541) (lf 1117018062383251484) (lf 1089541) (lf 1089541)) (node (lf 837765199679471754) (lf 134701986906148) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 52232909840411) (lf 1071984265803923494) (lf 52232909840411) (lf 52232909840411)) (lf 3375425)) (node (node (lf 7527046286980775231620) (lf 136354877718580) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12013854871) (lf 134704134553680) (lf 12013854871) (lf 12013854871)) (lf 56631493189671) (lf 3391869)) (node (node (lf 10268893331) (lf 125359358820452) (lf 10268893331) (lf 10268893331)) (node (lf 14161633475) (lf 5534689831825006821388) (lf 14161633475) (lf 14161633475)) (lf 2007219) (lf 136351924568075)) (node (node (lf 14966579351) (lf 1103509461450686476) (lf 14966579351) (lf 14966579351)) (node (lf 1495239061920104516) (lf 96767089836054) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3482023) (lf 10201579560))) (node (node (node (lf 11074183301) (lf 125357748158504) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 1130496976098770982) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832853149) (lf 1044949475108126800) (lf 14832853149) (lf 14832853149)) (lf 3342667)) (node (node (lf 1302663) (lf 123157785428026) (lf 1302663) (lf 1302663)) (node (lf 11585104751532957909034) (lf 1103509465208782916) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 9076870068535266394278) (lf 13423018119)) (node (node (lf 50029859659795) (lf 1130480481410842632) (lf 50029859659795) (lf 50029859659795)) (node (lf 1026932878448541828) (lf 792716007184711692) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 974951) (lf 136353132675079)) (node (node (lf 11476983971) (lf 1130514567077117972) (lf 11476983971) (lf 11476983971)) (node (lf 8707800064226900869260) (lf 999900282413105174) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3260687) (lf 102264782798906))) (node (node (node (lf 110511187370117) (lf 136352865026092) (lf 110511187370117) (lf 110511187370117)) (node (lf 16040452267) (lf 138001058709546) (lf 16040452267) (lf 16040452267)) (lf 141302345490641) (lf 3391835)) (node (node (lf 14026940557) (lf 1117019164310814784) (lf 14026940557) (lf 14026940557)) (node (lf 69823216705583) (lf 138004682899536) (lf 69823216705583) (lf 69823216705583)) (lf 128108541542600) (lf 112155286634507)) (node (node (lf 8043492070650799079562) (lf 1103489669972656136) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 114912455614601) (lf 1071950179198124044) (lf 114912455614601) (lf 114912455614601)) (lf 2056411) (lf 16644833419)) (node (node (lf 125355399856260) (lf 1130517865746268182) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972619) (lf 7674755346455666966554) (lf 14966972619) (lf 14966972619)) (lf 3211553) (lf 119856968843354)))) (node (node (node (node (lf 1597573) (lf 7527109337371195686940) (lf 1597573) (lf 1597573)) (node (lf 32438747488291) (lf 138000118136864) (lf 32438747488291) (lf 32438747488291)) (node (lf 1008921229322158224) (lf 828755801064947750) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3391797)) (node (node (lf 81000834017446539126980612) (lf 123158993141812) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 169328347856932) (lf 138002669371472) (lf 169328347856932) (lf 169328347856932)) (lf 1603336999258325028) (lf 3375473)) (node (node (lf 29139004465171) (lf 136353133084748) (lf 29139004465171) (lf 29139004465171)) (node (lf 140750441873584) (lf 828753600028393480) (lf 140750441873584) (lf 140750441873584)) (lf 3014736) (lf 7113965579)) (node (node (lf 4228128799) (lf 1130496974353940492) (lf 4228128799) (lf 4228128799)) (node (lf 120410282221763) (lf 1044936278552674324) (lf 120410282221763) (lf 120410282221763)) (lf 17248821441) (lf 136349912072220))) (node (node (node (lf 4630585349) (lf 136349911859228) (lf 4630585349) (lf 4630585349)) (node (lf 164929764409380) (lf 138001058660388) (lf 164929764409380) (lf 164929764409380)) (node (lf 1558312547386998810) (lf 1071961176327831594) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3522881)) (node (node (lf 385055) (lf 1116998273186922554) (lf 385055) (lf 385055)) (node (lf 855785096216887446) (lf 134705745166440) (lf 855785096216887446) (lf 855785096216887446)) (lf 135805726957799) (lf 3506557)) (node (node (lf 101715094462613) (lf 126458870612070) (lf 101715094462613) (lf 101715094462613)) (node (lf 6778626117) (lf 6124985642184786214924) (lf 6778626117) (lf 6778626117)) (lf 2023603) (lf 123158187737099)) (node (node (lf 10625612834976808796176) (lf 1130488178797658132) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 114912724082885) (lf 792723704437309462) (lf 114912724082885) (lf 114912724082885)) (lf 3227913) (lf 1026915283241828396))) (node (node (node (lf 188423) (lf 136354072313896) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 138001058676774) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1826911) (lf 8560199086184591867974) (lf 1826911) (lf 1826911)) (lf 3490125)) (node (node (lf 1695903) (lf 136351924961338) (lf 1695903) (lf 1695903)) (node (lf 105015911276699) (lf 1103503967784779846) (lf 105015911276699) (lf 105015911276699)) (lf 9076870067985174806694) (lf 837755301926486044)) (node (node (lf 85232590831888008332066826) (lf 1103472077786349576) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 113812943986883) (lf 828747003226963980) (lf 113812943986883) (lf 113812943986883)) (lf 141303956300009) (lf 123159933182042)) (node (node (lf 15235113123) (lf 137998775877654) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 7674737329858134196246) (lf 1695823) (lf 1695823)) (lf 3211543) (lf 105563317682240))) (node (node (node (lf 900799099506311300) (lf 1035951071141085228) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751783085) (lf 1130514568553513002) (lf 106114751783085) (lf 106114751783085)) (lf 1153045214564942032) (lf 3318163)) (node (node (lf 1204243) (lf 123159933681754) (lf 1204243) (lf 1204243)) (node (lf 106115691405487) (lf 138004683096168) (lf 106115691405487) (lf 106115691405487)) (lf 1630370142498865226) (lf 9329000488)) (node (node (lf 1286173) (lf 1130517864806744072) (lf 1286173) (lf 1286173)) (node (lf 128106595131529) (lf 1044936278015803404) (lf 128106595131529) (lf 128106595131529)) (lf 2056429) (lf 125353654567012)) (node (node (lf 10846892702916925472774) (lf 138004682424342) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 16040845519) (lf 127555160834080) (lf 16040845519) (lf 16040845519)) (lf 3162407) (lf 15033630826))))) (node (node (node (node (node (lf 548869) (lf 125354527146084) (lf 548869) (lf 548869)) (node (lf 11745419427) (lf 1130496975293464602) (lf 11745419427) (lf 11745419427)) (node (lf 1513254010252525584) (lf 828753601907441700) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3162411)) (node (node (lf 221195) (lf 136350985437228) (lf 221195) (lf 221195)) (node (lf 105564995960976) (lf 138004682588202) (lf 105564995960976) (lf 105564995960976)) (lf 7181475939) (lf 3457381)) (node (node (lf 10134659219) (lf 15034024042) (lf 10134659219) (lf 10134659219)) (node (lf 12819325087) (lf 7231799291609604079624) (lf 12819325087) (lf 12819325087)) (lf 15906676909) (lf 94561490010123)) (node (node (lf 1279038238836817932) (lf 1103463281961631756) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1044945627757707400) (lf 7674521155976508391444) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2007277) (lf 136354878021734))) (node (node (node (lf 1204363) (lf 1116998271173656604) (lf 1204363) (lf 1204363)) (node (lf 90068884532267569981440010) (lf 138001997414432) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 565269) (lf 882806693175001126) (lf 565269) (lf 565269)) (lf 3359035)) (node (node (lf 112710479093893) (lf 119855223881780) (lf 112710479093893) (lf 112710479093893)) (node (lf 12416606359) (lf 16443621552) (lf 12416606359) (lf 12416606359)) (lf 9003074085041039229124) (lf 3359091)) (node (node (lf 702645114753925252) (lf 123159933075546) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 13356277955) (lf 855780695350951944) (lf 13356277955) (lf 13356277955)) (lf 1007667) (lf 9329164340)) (node (node (lf 4228112407) (lf 1130507969470382092) (lf 4228112407) (lf 4228112407)) (node (lf 981896882577490058) (lf 1071978767037743124) (lf 981896882577490058) (lf 981896882577490058)) (lf 3227907) (lf 13423018024))) (node (node (node (lf 9463472261) (lf 16643424296) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292621) (lf 1130514568150859812) (lf 97318390292621) (lf 97318390292621)) (node (lf 9224371956933029675210) (lf 936853187909517374) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227975)) (node (node (lf 1187975) (lf 1008926175781404730) (lf 1187975) (lf 1187975)) (node (lf 1107989973884518550) (lf 1130514569895690302) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 131407143526599) (lf 3473791)) (node (node (lf 101165338640532) (lf 1035953267077333092) (lf 101165338640532) (lf 101165338640532)) (node (lf 125907840344261) (lf 7231790286609372577804) (lf 125907840344261) (lf 125907840344261)) (lf 1859763) (lf 136352327884864)) (node (node (lf 2617548835) (lf 1103473178103300116) (lf 2617548835) (lf 2617548835)) (node (lf 130306155323589) (lf 882802294054748182) (lf 130306155323589) (lf 130306155323589)) (lf 3195149) (lf 10201415732))) (node (node (node (lf 1368199) (lf 136354877718568) (lf 1368199) (lf 1368199)) (node (lf 4228243495) (lf 1103496269055787046) (lf 4228243495) (lf 4228243495)) (lf 123160269373646) (lf 3260753)) (node (node (lf 2214731789) (lf 1008926176184057920) (lf 2214731789) (lf 2214731789)) (node (lf 1126004372998013082) (lf 1130517869235929162) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 7047258153) (lf 85770362912779)) (node (node (lf 102814874558611) (lf 1130496974085505032) (lf 102814874558611) (lf 102814874558611)) (node (lf 1035937878814244998) (lf 101164465258508) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1121531563521933496) (lf 126458870685798)) (node (node (lf 55528894308389) (lf 134701986791446) (lf 55528894308389) (lf 55528894308389)) (node (lf 6375989323) (lf 855768595756744730) (lf 6375989323) (lf 6375989323)) (lf 3162395) (lf 126457260212326)))) (node (node (node (node (lf 286739) (lf 16644243582) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 1130512368456482842) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724066449) (lf 855780697230000164) (lf 114912724066449) (lf 114912724066449)) (lf 3309867)) (node (node (lf 1269899) (lf 136351924568116) (lf 1269899) (lf 1269899)) (node (lf 3557187619) (lf 138001461411902) (lf 3557187619) (lf 3557187619)) (lf 15369789603) (lf 3309929)) (node (node (lf 10403111059) (lf 16644636778) (lf 10403111059) (lf 10403111059)) (node (lf 175926223028256) (lf 6051225685288554807304) (lf 175926223028256) (lf 175926223028256)) (lf 16040902830) (lf 1026915282369413164)) (node (node (lf 120956816408724) (lf 1130488178260787212) (lf 120956816408724) (lf 120956816408724)) (node (lf 50033081294923) (lf 101165002129428) (lf 50033081294923) (lf 50033081294923)) (lf 69826975096895) (lf 16644137066))) (node (node (node (lf 1597587) (lf 981870487788011548) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 16846274592) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 581655) (lf 999900283486847014) (lf 581655) (lf 581655)) (lf 3522875)) (node (node (lf 7526974222789667537028) (lf 16644833332) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16577405095) (lf 134703463465030) (lf 16577405095) (lf 16577405095)) (lf 9003074085041038983332) (lf 3187075)) (node (node (lf 85772108734596) (lf 136354072445018) (lf 85772108734596) (lf 85772108734596)) (node (lf 13624729795) (lf 1071965572092706824) (lf 13624729795) (lf 13624729795)) (lf 2056437) (lf 1035930178205564986)) (node (node (lf 12819095707) (lf 1130517865075179532) (lf 12819095707) (lf 12819095707)) (node (lf 44535388921869) (lf 7010456384819777716246) (lf 44535388921869) (lf 44535388921869)) (lf 3293443) (lf 125354526933032))) (node (node (node (lf 10000375941) (lf 105560230330408) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 1103509463061299236) (lf 97318390243469) (lf 97318390243469)) (node (lf 9224371956382669815962) (lf 130857454403688) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162443)) (node (node (lf 1302667) (lf 981886981804605498) (lf 1302667) (lf 1302667)) (node (lf 136352328261784) (lf 1103490773510832196) (lf 136352328261784) (lf 136352328261784)) (lf 135805726941351) (lf 10201686056)) (node (node (lf 1269787) (lf 126452293779558) (lf 1269787) (lf 1269787)) (node (lf 918844288368394372) (lf 8191020978444014092300) (lf 918844288368394372) (lf 918844288368394372)) (lf 2007269) (lf 123158993141771)) (node (node (lf 11476967587) (lf 96766956363796) (lf 11476967587) (lf 11476967587)) (node (lf 130305886822541) (lf 1044931880640380950) (lf 130305886822541) (lf 130305886822541)) (lf 3162383) (lf 123157785804858))) (node (node (node (lf 1188959098322862084) (lf 136350984994860) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040468655) (lf 138004682555430) (lf 16040468655) (lf 16040468655)) (lf 123160269275294) (lf 3473749)) (node (node (lf 5436088337) (lf 136354475802688) (lf 5436088337) (lf 5436088337)) (node (lf 69823350956091) (lf 1130525566220091472) (lf 69823350956091) (lf 69823350956091)) (lf 136904835915977) (lf 102263909990440)) (node (node (lf 120409073901723) (lf 138001058430984) (lf 120409073901723) (lf 120409073901723)) (node (lf 128106595147973) (lf 7231862344203410636812) (lf 128106595147973) (lf 128106595147973)) (lf 1007723) (lf 15033524330)) (node (node (lf 94569074278532) (lf 1103490770423824406) (lf 94569074278532) (lf 94569074278532)) (node (lf 14966989007) (lf 1071950180137648154) (lf 14966989007) (lf 14966989007)) (lf 3326235) (lf 136353133297740)))) (node (node (node (node (lf 1138821) (lf 85769020932124) (lf 1138821) (lf 1138821)) (node (lf 10920940888539839889416) (lf 138004682457114) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 8265082710607389065360) (lf 130853696208932) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3457325)) (node (node (lf 42334217805837) (lf 15034023988) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466515) (lf 134703731834954) (lf 1466515) (lf 1466515)) (lf 57731139018789) (lf 3457387)) (node (node (lf 14161240211) (lf 123158993551436) (lf 14161240211) (lf 14161240211)) (node (lf 106115624272048) (lf 7010501413119470108680) (lf 106115624272048) (lf 106115624272048)) (lf 131407076245678) (lf 105562444922932)) (node (node (lf 1302559) (lf 1103473177566429196) (lf 1302559) (lf 1302559)) (node (lf 58829979607107) (lf 828753600833699860) (lf 58829979607107) (lf 58829979607107)) (lf 1720444884831944766) (lf 864776900563173404))) (node (node (node (lf 872488965) (lf 1117019161894895644) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 96768030105636) (lf 1417261) (lf 1417261)) (node (lf 1558312547588464714) (lf 855780697632653354) (lf 1558312547588464714) (lf 1558312547588464714)) (lf 3408193)) (node (node (lf 647185) (lf 16643866676) (lf 647185) (lf 647185)) (node (lf 12819161239) (lf 138002669437008) (lf 12819161239) (lf 12819161239)) (lf 13208400238713586335814) (lf 3416479)) (node (node (lf 10671562903) (lf 136354744500324) (lf 10671562903) (lf 10671562903)) (node (lf 15235375299) (lf 5682263784414951669772) (lf 15235375299) (lf 15235375299)) (lf 2056439) (lf 136351925231674)) (node (node (lf 14966841503) (lf 138004682342412) (lf 14966841503) (lf 14966841503)) (node (lf 1495239061920104460) (lf 101165136347158) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3383707) (lf 94568200962092))) (node (node (node (lf 13221666949) (lf 16644636712) (lf 13221666949) (lf 13221666949)) (node (lf 792728653582860428) (lf 134701986922534) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15101305037) (lf 130857454469224) (lf 15101305037) (lf 15101305037)) (lf 3375437)) (node (node (lf 1433735) (lf 136354475753530) (lf 1433735) (lf 1433735)) (node (lf 11585104751532957909018) (lf 138004682801220) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 8781695141208057757862) (lf 13423018123)) (node (node (lf 50031738740763) (lf 1130488177992351752) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026932878649892996) (lf 828744804203675660) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 16712130791) (lf 136353133191244)) (node (node (lf 12013854883) (lf 1130517865612050452) (lf 12013854883) (lf 12013854883)) (node (lf 8707854109071898132620) (lf 1044936278686892054) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3293455) (lf 136351925338170))) (node (node (node (lf 110511187435657) (lf 1117004869317263404) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226791) (lf 1130507971483648042) (lf 12819226791) (lf 12819226791)) (lf 1153045214564942032) (lf 3473755)) (node (node (lf 11879456905) (lf 136352327614528) (lf 11879456905) (lf 11879456905)) (node (lf 11732417495893935505438) (lf 1103509466953613406) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 136355080093896) (lf 126452897726504)) (node (node (lf 8043618172539944263818) (lf 1130512367248523272) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 128106595147913) (lf 855780695619387404) (lf 128106595147913) (lf 128106595147913)) (lf 2056379) (lf 15033491582)) (node (node (lf 1026915284114751620) (lf 1103503964563554326) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 101166210138144) (lf 16040714443) (lf 16040714443)) (lf 3244321) (lf 136354072821850)))) (node (node (node (node (lf 1138823) (lf 8043618171436002656284) (lf 1138823) (lf 1138823)) (node (lf 58827831894059) (lf 16443113504) (lf 58827831894059) (lf 58827831894059)) (node (lf 1008921229187940496) (lf 101166882275366) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3424565)) (node (node (lf 95118293082253) (lf 136353132675124) (lf 95118293082253) (lf 95118293082253)) (node (lf 169328347856916) (lf 134705074012254) (lf 169328347856916) (lf 169328347856916)) (lf 128108474425509) (lf 3408241)) (node (node (lf 3557007381) (lf 1026943874973335642) (lf 3557007381) (lf 3557007381)) (node (lf 1597507) (lf 7010510420318724866056) (lf 1597507) (lf 1597507)) (lf 24696914000) (lf 16644104244)) (node (node (lf 6375612447) (lf 134701986709516) (lf 6375612447) (lf 6375612447)) (node (lf 120410416439491) (lf 7674737328758622568468) (lf 120410416439491) (lf 120410416439491)) (lf 141303889002688) (lf 94568200896552))) (node (node (node (lf 1409392645) (lf 136350984929320) (lf 1409392645) (lf 1409392645)) (node (lf 164929764409356) (lf 1130507971080994852) (lf 164929764409356) (lf 164929764409356)) (node (lf 122610245066955) (lf 8560181056392919564330) (lf 122610245066955) (lf 122610245066955)) (lf 3547567)) (node (node (lf 647199) (lf 123158725607482) (lf 647199) (lf 647199)) (node (lf 1107989974287270054) (lf 138004280049768) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 131407277777095) (lf 3539325)) (node (node (lf 101715094462601) (lf 16644833386) (lf 101715094462601) (lf 101715094462601)) (node (lf 11953940561512599404548) (lf 6272559594774731063308) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 2056419) (lf 1026926277485690944)) (node (node (lf 1297054836638056464) (lf 81372115107860) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 121510062301387) (lf 828753600967917590) (lf 121510062301387) (lf 121510062301387)) (lf 3260681) (lf 136350985814060))) (node (node (node (lf 319495) (lf 119855223881768) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 1130507971215212582) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8523604059) (lf 8560226107782356140102) (lf 8523604059) (lf 8523604059)) (lf 3539277)) (node (node (lf 1695919) (lf 102263037968442) (lf 1695919) (lf 1695919)) (node (lf 105015911211163) (lf 1130525565549002822) (lf 105015911211163) (lf 105015911211163)) (lf 1908841) (lf 981870490002604060)) (node (node (lf 85232590957989897477251082) (lf 1130493675550572552) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 127007083520195) (lf 7305604284502109274124) (lf 127007083520195) (lf 127007083520195)) (lf 141303956185273) (lf 119853881704459)) (node (node (lf 8338730055520019054755) (lf 1103472078725873686) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436465227) (lf 1071965573032230934) (lf 5436465227) (lf 5436465227)) (lf 3227927) (lf 136352327991360))) (node (node (node (lf 900803497552822404) (lf 123156845903916) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 106114751766673) (lf 1103496269324222506) (lf 106114751766673) (lf 106114751766673)) (lf 140752589668560) (lf 3514795)) (node (node (lf 1543675923) (lf 136354073215066) (lf 1543675923) (lf 1543675923)) (node (lf 106115691405471) (lf 5460866824533992112136) (lf 106115691405471) (lf 106115691405471)) (lf 1630370142498865194) (lf 16644104232)) (node (node (lf 18143888236565) (lf 1103503963624030216) (lf 18143888236565) (lf 18143888236565)) (node (lf 128107132035209) (lf 7674701295563557027852) (lf 128107132035209) (lf 128107132035209)) (lf 2056413) (lf 136354743771236)) (node (node (lf 88859811084653856798556166) (lf 137999044313114) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8781650092566125297862) (lf 127555697704992) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3227943) (lf 16644833432))))))
set_option maxRecDepth 524288 in
private def p26310 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35d2427c51313f919d636286b70ce91fd62ba880d08be1fd22ebc5d70185212e50681f913d521162bb884b10d615ec42282ed05de213c18c82cb10d1216e0fc8a0a908b15dc425857510b621ac2b5855308be165436286b70c5221126bfc28d053d35f62a18537058d32e61898a0a8c4f0b5c1868cb90c4d35ee146829c9af3023c2bb8233046200b406d8cc283f306b40fc49d3811e15d42bb80370072269c4e98109031205e2422c2d7051a21126bbc27b1aeb0fc428949819302255a6b9c3fd0a2535c61f880e09adf0c9400a4d6d81e235026b5c27b0a2535a60848cf69acf07340f74cd78192033c66b49c19382359c4c5817f131d359e0c28181137927064e089ff0306264a6b2c06300f203342894d6381ba144a65ac28d1969353e6a789db033227726b0c133020603fc4de46078d5e181a6afc0f100f135762ba8a7d194e29ea6adc6ab0bfd356609f80789aaf17dc2dec6ab0b79355602e81329aa715d4218847114d932d614e8cb505ad354636186269a9f066c0d089fe9a9b1ac42e34c778a5615e463b86a69a9716dc2ca4d4980a202b26a3c6b10c11347668e85fe9a63017c6984d2f87f234ba6a2c1990302030c04d8d438b9e1abc2e24d41811a011c0564d3f80ca15fc69e807b0276063a69ec57f008e01240c94ced87d633b22d9c64d018616cc2ec45a98b5234ee2e980c29a73030c1ad85d31a6f1aac3234d3580be01845314d3385562aea698c1cb03fd33b6046857519d934be2ba84709a5b00b411a4d2b9532329c54a41f9811e07e2694cca715bd349e0368003026532460258c909a4b012403c4d1f9a3e030a691c5ad0185348635585de9a3f177c68ec6ab0ba516b62d685d49a3706840d289f89a33021c0448a069a171abc2ed4cf180ba00ec0758ceb80da338e0618cdb99b616e22f6c69b0bd92a2e1548a8a999f15ec2bb80c9199d33862bb81d5046932fe65f8ac2990f072404483c907822b5c576804506460052561ccf114a633846858a6f190e083c108898515862bf4031804700f201f41bb813f15ca10bc4fe4c8799c633c45298a6f038e017c670808d1a1633ac2bb8aa904da091c543808904c6321c68c8309062607f42ff86ab19fa174c07083dd018534666758ce1048e2a1c131808900be06dc57c8cd51a2f030c2e985a90bfe337a643ca6f19d633845548247150e098c678853f0a86077c5178a53038e023468580eb01de261457a8047190e06cc0d789fd142e040c02f81fd0c0216b62d685e10265321e031826d0aee150c2a0853f0a6e0c24070831307d60fb4643807905860ce409a8c9e99e33384675824f155117f667885fc9a2b06840994d1189da07d267dc6af0bf933be031807899c326dc51780e719de06cc0d789fd142e0604081805d19c204cc67d85da99df33ac688826d0aee33bc1844d138d6217a2688c57d0aee096c12f809104e63432687c25f1a1b073c11a4d0b99d615dc06480cb061209fc5544d09875615d465383c115ca2bd42d18af91a0f0fd423846438d5e190a2d1c3e100c2069406185cf0b46341633084069a0717a435885d099d733ac5614d018aee0c24070830b07ba06f40618cdb0be533fe2bb857502ef023c0bb4cd999b2060404689b699fb150c29b806500ce0b0a675c57719d62aa4189830901920a0267dc5a319f317cc0df4cf7835e330a67ac13300da33ce2ed8cf18d5e16e2677c313158533b61e083a48b6316c43014ceb84da2aa2674c04700f1339e36286938d6e1a4a672c0f30509337630180c30b62175a0fcc5770aea33720f8c1f1003607e2671ca2f19c3065c2bb85750332066c50b89fd011e337266fc1cb03f93376087817a99b71abc2e74cd982fa05fc0c089d9136e335e02780ac99ab15d41f483e719a72b946538aec80ff018c03f4cd18d8e1a8e28d85b58b6a1a8a667c31d061133362be853f0a5e012c02684ac999701a419383669993007401881ee998f01346434cc58aa21b062c985b78d8216dc359c6b30af1330e2bb85751983023c0bd4cbf85522b0a65accb50c4d07660eb81d90a95028605083da8c3b1adc30e4cbd8ab215342cd82cb0ac932ee0e88032997316dc31a4cb78ada165265ac6c30c35187e14f81d38af2074c30f466d8d5a19b2335c66b0ce71b0c3394cb38aee0b941738299045d32c6356861e995f116c656c0a10321107e138822e882b1054066841e99570b941748091039e09cc1174ca980c603dc03c4c83865e320a653c09307e60cbc1d44ca589c2246a2b4c5990ad10ba62bb82e8994701a41b14ca18d36178264fc0d301b200ca64ec5790d0a074e35686b883a307440e9854a993701a41f9836299330ff40704c978aae159a64ac02f0259324e22b83da9923018c1bf807c991f15342b44c8d80c603dc03e4c8b80c60df403e4c8984de1452641c09307e60e8223ac57b0afe1202239c47508e616324c0c979086a2602235c0930652320a233c46b01ba119a643c06301f20dec03e4c8580c603e41bd807a99070ef41f583a099030fb41ba836298ff15e418686b50d6e18da63ec45b0b1931ee2b88393086e31e62bc867318ef1b0c3594c758ae20e4c28046838d6e1a0a639c57118e308f4637c5790c2e1a9435d4c6d8a8214cc635c50918d3115c2c64c678ae20e4c21e4c658816104c0704c638d861b02630c11702e9) (q (ReplayFast.packedGroup 6 0x36fa2edc9d30bb628245058313102d176e0cb80eb00b6040c6c387f50bb617840be81810d5e1a6c40b85b90c02347c51983131479347e02d820f007601b251ec9a5196a28f253cc1311af9298616982f6947f037406d85129463040c043815b133317a435885f5037d1e6e18580eb13a6065c06480db00b61e6c40b8a05010e361c2ed85e10d5e1a6c2e285d514c2030c53c8a310076296452e82811b4e08dc51f899894f3274c5028087061603ac06480db14b232d41408999046e00dc51f4a619b42296240bc9d30192036c40b82871411205e0cb881701d6016c6c385db0bc21abc34d85b90c0233844d08a33006e083c0364a3f8302026251cca870466294a40bc1970192036c02d88171b0e176c2f086af0d3616e43008d1f041e0a1c519c0dd01b628e40e58263040a12c428b8aa88f370c2c4e9857f0322298440b80870afe274c0c8805b032e205c6c385db0d5e16e42f0869b0c02347c10785df0d5617ac081817d01b629e40ae815b086a1e6c51c8aa1043206dc6cb479b81b6368c3cd8a4d146606dc6d78a3e9a3f03ac0cb80dd01b6016c301806d04c6001401d8a390402368c2588517150d205e07589d3032e036c40b860304c628246d18a06902f274c06d820f102d29e60be80eb032e29e434d85f9037d2b4e5078431142929e607585bf14f236d240bc817141129e62ea857f13a60644075819701ba036c067805b0aea15dc01e8d1f194e0e9467683c301562b44569823107c229e413180c29a3f00ec06d8d1e9b6b016c0374d1f948e1e6c54c4a618afe274c0c8817d01d604c40cb80dd019e016c2ba8a05010e040c6c385db0bbe1abc35585b90bd6057468f8a65074a0f0c6dd8a609a3f150c29b843514da06dc16349d38a8614dc0fc81af058e36d406e80db1b2a371c66d8db913a5336e044808b086235724e9c9d31b2a037406d8513150d274e3ea8db5035e065c02d8cdb0006274c09982651a3d372e2188ac49b9309945474cdb835e065c06e80db00b61f5466d80c304ca144c5664cdb80b6336a3eac0dd01b603ac3ea4dc78362037406d8dc58a262be26e1c0dd01b60f9456f8af91b83134428b4dbf8a2629ba6dec05b1b7700f40374db98a263352571c4d11a4e290c10a8ae29b6f12c41064db583f2213e06e80db109d36ce18582869a4f037406d84c10a2d33d60758a208c07016c693867d0c0607f4007800519e9349e02d85c10bc6349a68ecd1d040536c61858237050136be08181a101120b4c0ad8d0d9b0e34842f5460f8cfa183a51cc577147229cc0488d0c9b57041c6d54233839e08ca6d6c2690a2536ae03281b5027136a60e7825a8c9b18cc3264da784c203cc6d18a5504ca297c6d2c313050d368e0468577048e08c26d0c3dd14de367e13785129a87350c0614d9d80a2092c6cdc1cf03dd36662e880c29a070b4c0618d0302b5365e53982d3151d3656048883a846715dc04882450465364e154831a9b2301546b34d8f85a6056a6c6c05b01ca36324e2c037007227144c58cb513a1363604c806f1b1716f42e44d87820604ca6c0c2d3044135862bb81af04da0c226a4c5131551338606d88209407022411049bd84da096246accc302120652406c2ef0619189e13482348b2b088c03585950c4e050c16688b68c4f20342ca822300d6050c16682c90ad615dc47b862711b920ee2bb8d8e901b088c035859502860b344a9414383f2150c29b81431ad20b023eac513145d16562ca8d8b0fa918a635b86288d6b1adc35a85788feb016c075819b037a04cc3eecd210bed1f562ca857b063a150c29b822303f20b0467e826d058633dc016820d0a5e15ec405856309de1fa22cac8d50fba0c342bb87d5101a15ac31b863d0d6e18fc31486cb05ae148c3fa85949043032414342239412088c4de85430a6e2084031804901ee01f403c81410276276c160883b060610b450a88458afe15d42bd846708e2102c240482192ae208465c88210a8614dc42282c10592362a422c821044626f403281071b02211406d8138908b208411189bd1b02041c422857f19c228141078a0300aa04940c88d3d81e6361a670c2ad141523562bb8d3c904320ec410436380d20fb41938362907715dc1368309036606dc4ed842d1429208611189bd108a150c29b8a0d1042183415f8a051afa083c083813d1406209602a812a904315fc2bd857701f6120446a894105de23b240bca030f3703cc12782808c1b09ac1434223941627fc111819d1a9e0aac5064223941215fc08d818f14161e6c1648817138232d450180f3011a18345068821055a09ac4ed8ce1050201746b08a071a3208dc2f0826503921a6c11148218f36282c4228a051afa083c09f89568c1b28242bf811b031e282c3cd82c9102e270465a8a0301e60aa4155826d140a276c140805f038e358411b82470bc2281c68c869b04c6088e3068222902f15ac2bb8817104a20ec4108627851a0bbc3134cb5811a03cc1278d488f371f1c3cd8d8d0ad615dc40687d50fba0bbc65a479b9b1a21142bb87c714161e6c4ab820f140a0aa45068d3d901a1f5417787dc8f37046c3cd80630afe064c69e8d5e9b1f075413882349b1b282c6c5c2cb101536263e3879b823e1e6a6c3c24f050936160618cdb99b601ba6c1c019008e06540bc4d25819203546924d818af604f418c486b84de) (ReplayFast.packedGroup 6 0xe54573810301da0f8c06185cf0ba2174c35786b10d5619842f486090c8e056c2898ae707c603b406980d9019a0fec56c85c7015a08820acc435034a021c2ba8159043a024c1fb80250751274e6ba806502ae08741328c870a26021c21a8ae701da069402d83e30186174c35586470ba21ac430485e90b9e1abc33085b900ca034c06683fb15b2171c11080ad02b62046001806e8b8f016c0e2801303960d6c6db8a64815b05f42bf857d046e171c05680b300a60f422e3cae707c626ac04b8406843b10d40d2808702b22b8c4e98d5c82b32b9c1f189b882af055c0a98159043a20444f0827b0b8e2b2a4f0c9f905ee15dc2e38acb06120c2c3fa8a2c902320444f0826f04f62a3a523c02501c127866438811086a08740ac815305ee15dc1ca8ac704f60c2418587f51451204621a85750aee0b4c4f08023003e009406b80d9046a36fa10ec15902ae08742e38d331595176e577808707be176c54282631a2d176e577838d029e15fc2be8aa11b4626cc1eb8191075e20422e3c0870aee0b4c5428091107609d4571823514da2ba40e281cf04ce2934107803b0b8e35d457745c780b603b41ef884f018612c42e885170d620fec2d28d6f15bd087603289e1043a335c13d8cce843b01944f0843502b2054c0ab808700b615d41f48a4719e210041f88d770bb62b1c072803701260e941d483ab063e026c2e485c70d561ac42d385d1002a08740614cf1886a01944f0857f0aea15f4521809307ee0e941d483ab06520f6c04a8ccf04c209ec2d185da999f10d45218c8787ee144a523ca4707e228c46b58a76948f019417b857f0aea15f4521809307ee0e9457183a914ee0ca413d82ab07b603840798cce94872b1c1558ab293c310d40ab80870aee0b4c52189e1012220ec13a8235038a073c5718ad9148e0fb42894ae38aee024413a8235006215d41fb83a8948f016c56c8ae714ca291c1fd80ed07c6099c10785170962213a521c2d302ae274e1f48435010e016c2ba89d308020fc45188a7d143a0e3c04983a501d600dc1d58d4504c2144a518c3f113e709d428949d387d210d404382f70afe15d42be85771372024c1fb83a507520eac018832907b602544e985a3071e09d411a45a3810e03b42d149d38aee0984070823501e629ca4dcc05b0aee28a453e80eb012220ec13a823514ca073c1338a471333030c107803b0ba616f403847d595f210c44fe4601936e33b457a45db95962b244d384351b410e3e542899d150210d46768a7c85ef1f542ed89d301ba036c17b838f141e37046e7438f947e18040da81b7071e274c2ed8d951a32065c02d899913fa2b3408182d31a1a05824ccca3f0bb6230e6ca8a868c03176c4618a3f01b6037417b8cbf0c01230e51f85db05ee36e41c789d31b2a34640cb805b018632fc2e886b10c1217a468c81971186057c54382d31599230e0cb80c9150e182e5178acd19b20b4c11b8161001e08821cac9f9086a27ca1c7c2f70bb6065c06e80db1bb606dc0da838f0c160e546e08acd05a627f45188a2e872b06d40db82f713a6176c6ca8d19032e289c4cc83948c17365453d8dc1150d18063008265158a370456646019b2a29dc53d8dc11b990e564f88a7b158a040c6c7438f8c0228fc51785db1b2a0bdc5438d4913a63464064805b030203040a881530aee334c66c89b707be0e541c78237049e2bd4461822514a6321c30586ab0b4d18066ed81b5036e176c6ca8a430c0226366e68acc8c03376c0db81b51486274c2ed8d951a32065c02d80c30ba2174c35886ab0c12177c517815302fa06d46a489d30bb6365468c819700b605fc0c08d871372263465a8600948705f417b8d4913a6176c6ca8d19032e037406d85171b82289c4f88a7b158a060413289a9196a2b8c6788a429b73037406d85750a26335456f8dc31b71376e17b8a3f1bb32be421a8cd38aea334a66bc575158a2b2c6538435158d27866ae843515090bde51f8cbf05ee28fc56649cb943a05fc4e5460193ca26344f08cd7039218026e3c10702590bde2ed8d95147e2a1c51f8dcf05a6274c2ed8d951a32371c0cb805b1b9a030c2ea869b0c62352406480db1b2a37346d982f69baf032406d82849bab016c06185d50d3618c42e986ab0c8e1744358860906420d6c258820d038a36c61108db105ed374e00d820c9ba310c44f94dcf93a6285a6e6c265150d371e51f83590bb636544e9819707d20f846d78a17150e32fc57c8af519da2b340da89b705a628bc4fe8181146136fe1d48a7c9b7716f43324d4981ba036c6a4481b8302206a1cbc26505a600440098161072e089a6dccca715d136be57283e515d9369e2e780c29b4333b45634d29855a2aaa2edc0dd01b6144c2ed4aa5954a12fc54a481785a6231a2edc5db0366205c53cca6f04ce2b3240bca330bb606cc40b89d3032e036c067805b0aee29bc50b8a2f159a2be466a80870186174c35585ff14f22a1c11a81c5039e294c10781fc94f3274c50b8087032e016c66a80c30ba21ac430485e901ba0324067857505a6072c110823719b2056c0af8003086a2bb465383a515ca0eac6a289b719da168c57a4a3d9a522ba2519c0eb145d213e66e81fe8bb7176c42748178a8614dc0db81b5058d176e53c85db0192036c5118da514411e6e0e582d30c0308dc11045db8f3629e42ed80dd01b6))) (q (q (ReplayFast.packedGroup 6 0x174435886510c1217a403885750aee2bd44f08cd301f60b4c0e5839707321cac0af82210756025c0be8237016626da25ac53f0a6e137457285d10d6217a40d18071010e15d42b5857715f2278416988cf02c223242c78105096a31da3cdc06f0f3629e45344ad195ca0fb457a4a698346021c02d80c30ba21ac42f480710aea15ac2bb8af915ea27841f58aed05a6232c467816109f6163c531c10518ed1e6e06f81a300de021c02d83f707e20fec5738a6915b60c9413385a280df1e6c03782f70aea34242384a3d8d6219423cdc79b07ba0f841ef8d9f19a51e6e03782f70aea1e6c23849a9812209a407043a581260e923cdc06f07fa29e41fe80870346016c06185d10d6217a42e786af0b7201c43cd82d3102320440b0479b810e068c02d89e1018501be037879b138a26a44e5cd9f0b4127162ba83e307be28f24d4c79b1b3e29e404381a300b61f54061479b80de1e6c56283fb0b411e6e1ee806f00e2021c02d81a30f3629e406189a90ba21ac432885e903460f7406680d300e2021c66989e107320b4c1d583ad075e057c56b89b702fa014c05749a98ba21ac42f481a300e2021c6a4479b83460f7406f80d3010e15dc1fb83fb15b2298c13380c30b9e174435786b10b8a17a430486510f360e64003839714f6055c11889a9046e02723cdc267019a034c04383ab075a0ebc56889a902ae014c53d879b016101be0378d9f0b4201bc6cf8a7907c2021c02d81a30186367c3eac4010af615fc23e80710aea15dc40b89e080df01bc5658a5f034a168406f83e100e2021c02d83f7158e0c943ea89a782b205523eac6450c8e1ac435586510ba60e6406183af04c6269c0ab8a7680df0f84043805b034634cc53c80c30b9e174435786b10b7217a43ea80d900e2053c17b805b0afe150c29b89cb02720afc09e806f031e00ec4e24d498022058416989e09a67068c1f0808700b634cc0618267085629b2699c3f701be0f842e885d30d621aac2f48647137205640a849cb8346037c06980870aee00b407e8107046a05840ae82d3139526e60d18071010e0044192816105a626e2112cd6b0b4101c6038857505ee08942384d1d829e06646a782b71449345e2ba83a981260ea2112c22500e234261fe85a0844b08940758a211a12345a68dc06704d6038268bcd9f145d34364d781571501342611280ed148601c240dc0930aea0fd417b846d074a0b4c6cf8a9d19da10342bf814f032215dc4d0881b144108962ba807105ee341c1124cf1812615d41d48329004a0e942be826b05f203840798c92844b01c417b8575044a0f742384cd784f23702566cd5703810896112807105ee15d45668470999f09ac2894aa580b612c4427821315492b361fc83fd15c9294e066873181be0a12112c0710e6208945768a3987fa20ee13c8512844b01c417b857514720892398c73114a62a62398c071159a09ac1128d7315d90896033883b04ca021c0d1805b0186174c35586470ba21ac430485cf0d5e1984169807105ee15d42bb8a4d02aa101c25883ab07260ebc6e98731044a11c411b80cd07fa02c44db4acd80e2294c5768a6587fa367a529c83b04ca021c0d1805b0186174435886090b9e1abc33082d300e2293417b8575080e0e4c113847103960ff45374a4d85ee15d42388a4387de0ff457a483b80e2290c41d4a47950e321c1378a72948715d417b8d069473037c238483b80e2180417b883b1a5e36ba41dca87012220ec1768a790346021c02d80c3155227862e986ab0bfe2a1c048883b14de0bb453c805b1472083c0e381fc93a7266456c8a7b07be28c456d499987ca0f8453e8a3115cd230e1338a588c0315d417b838e8bb715d41c7c3fd08e1055e1348da280e301c457c807102ae168217cc0930aea176a0abc07102ae0e3c0d2808705a60be407280ed0c010be61328cd500b6030c2ea869b0c62117c17c45db87d603ec2e3ca4707510e3e038838f0b4332fc566438f871e16841348071155116860388a86871f055c038838f118616821c7c09305ee15dc07180e501da0e3c11a802301c20fac54e8da3135d168603882ed14f2055c66a81a5010e016c06185cf0d5e17142d045a9806e02722d0c093010e0bdc2ba8577150e08c411a82370062073c1d38a530756342401d809d136d087668e80c282af01c421a8aec815b03341434071815a01c40ab8c8680e302b40ab8d75015a01c40abc26f154101c6038851282ab0f7c02d832506b5054602d835a80e302b45748aef01a60fec56f832502ae2b2c0388a8502a234cc68d4151815a2ba419283df00b6087457483df01da021c02d86470c921aac34d85d30bc2030c1318a6d056e361c1ca40718aee2bbc076808700b620ec11a8a6d038a073c526820f007601c42dc86af0b4200540aa81510bb5055e05683fb15be0c9406983df01da021c02d81a302ae2a1413285a38186174c3558647043b0d6c0acc4b10a1d055e02d8577107608d453681cf04ce266452640ad82ae02b4137826101be034421a81a5010e15d40ac8ca719da0ea418f85a30a1a12c454a805b07d216a410e45a381ca268210ec05b0c8e0d6a0acc26f1531055e056826f04c2037c06884350aea2a6465383a507562a742d18a94815b144c056843507f60fdc56c8a4308620e52056cd75190e056413289d3086a06940ab808700b6) (ReplayFast.packedGroup 6 0x3724539447788ee2a72038c2f907e22a7454c83dd05f2230c00783fd044a0fc430080df00e117860078a0885f30be42d082f905ee232c2f0826b0f361f522f0c2f914f2232c17b85750faa1e6c2388269001e08942ba8577011e0bdc0bd80fd03f2016c5438af91036022466a85e10d36175451980c28f3715fc2ba85770f35232e17c87d503f215d42bb80d305ee05ec07e8cff02fa033406f8287061627f43fa8a2e909727943fa8a1c9037016c09989fc88ef03b41ee80df01a6016c037847713aa022401c8d84902307e46be47d5801e285a394c26714a90be6137800f05ee15fc2ba857705f228340478cff02f600840848729001e212c1fe83fb1b962b2a3cdc08f19fe05ec01081090e531e6c07042f984de21ac30082f90a25180607580ed14550be600783fd044a0fec1fb83dd01a60be4132808910d609bc02d80c30ba61aac2ef87d50c021ca23eac00f05ee016c2ba8577141e07e40bd89f101fa04ca300c00f00e2284457481f91ba10be6435826f001e0bdc2bf85750aee18046ca8a07011e33fc0bd810905f2346c3cdc0f303290be60078a0703f2279404783fd07f62a1421882f88e57190c2dc46019b3e1e6c137800f01a60fdc1fe83fb0c020be423b822504ce1caa3cdc0e501da3432395c3dd04de003c0388729942613ec0fc872a85f3003c17b85750aee283c17c8a7a8c03003c17b85750aee281417c8a5488ef003c17b85750aee284453e82f99a5a05ea112c1a7035627e40fc8a1480e30564037c05b011616cc0aa400f801e03ac510806f001e03ac3cd406f80de28cc007406f80de0fc46cf8cf5001d01be00780ed01ca038c03882f70aea15dc54e8ac9135e343413782d3011a1ca407083fd00e215fc2bd8477134d003e0078aa9044a01ba17aca9907ce2a82037c00f1552003c54786010faa0bdc0378a9505f20f9c17a406f8faa01bc00783e507d22a6440d8aa08c03003c55487d51022232c6ae83e70c022a12465ca47133120461ee89f28fab003c55487d5044b0bb4037800f153a0fc411247d5801e2aa40078a8f034601bc54e8a310faa29ca037c06f07c20f7c4e2860119a50be62ba8d2a85eb34bc550406f801e2aa403782f5001e2a541fd8d6a85eb01bc0078087151e2a540d183fb13e6335c5398a591186072c552850c80df003c55482f91ad60be441d82f70aea0bd403787d5810e016c0078dc90186174435885e90b9e1abc2dc821900e2365c408406f801e2a3c5398ae304ea01ba2c7caa1086227a21cbc1a30b410be60078aa907fa003c2158aa0820b098c52c406f801e021c02d88c3072e030a007c2f700de09ac00783dd020a144c66a82f715f234bc5724105820a0f74135835907ca0fa42c782f91b3e36ba2c7c57515de2b9c678846c820b0f742ba83e107be2714669846d19ae33c456c400f80de1f54082800f00de09ac6ca806700e20bdc3ee85130b422a1c2ba85770b1d1f7656883f107f62b6a082c1051396041403782b7001e32fc1f884fb0e5710c44fa410580de09ac08285130b42021c02d806f1b2a09ac00781050a262634061806700e20bdc2ba857713c2163e169872b01c203ec57a4105820a003c27d8a4315f113ee1fe83f115dd0416007806f1b2a01c402d87dd131a1684043805b0186174435885e9019a003c037826b00ce01c42ba856b0aee278416988cb119e37540b0858f15ae041457a846b15da13ec63b47dd810e15d42b5857707ee0fc45738ac914462a02007c06f001e1f560d18d1c85eb11c44dc400f85ea01bc13582ed001e269217ac00f0faa0bd417b857508e22be23eac06f1b2a021c02d87dd131a030c2d0845d0fa91f7600782f5999e01ba007c06f001e0aa417a8cbf07f62ac2323c7dd03810bd60078cbf001e01bc15483fd1576003c03782b707fa10042bd857f08fa0bb468e8d9500e2021c02d857505ea191c06189a7043e248a4d3c5750aee231a323c3f7001e01bc15b8dd10ba61aac323806f04d6269a17ac43113c9003e037800f0346068469489ea801f0bd42d0806f1b2a0bd44c6808700b6030c2ea869b0c62174435886090bd20334135807113c20b4c0b0800f1b610bd60378d9500e2021c02d85750ad615dc1fe83f707f626e417a8ac514f62b7c56c8a2385a6099446588cf018613ec2c785d10d6217a453181609373068c0d28aca85eb0fdc1fe840100de3654038808700b615fc2bd847d1372030c2ba8577118e249c491821f05ea29da4dcc06f04d60e5e0ac85d30d56191c2e886b10bd205540a889b9158d01be037839707ba272a1cbc39700de272e13682ed134b144c2d0479b85ee09b42bb83090626288a1cbc397197e01ba1cbc2f700de09b42bb830906260fc455b806f07fa19441fd857704da0bdc1848313072e2ac2328c1a5033228b21cbc06f0aee09b417b830906260e5c52e44b584c6337a1cbc06f07ee15dc13682f706120c4c043839704c60564559832502aa15dc13682f706120c4c03880870c8a1ac43288399075e29d40ab89a4872f016c06185d30d56191c2ff839702a2004c102439784da0562037c397139601bc1cb8ac907e216821cbc2f70aea0e5c1ee8471096a335457c44b587ba367a1cbc39700de29321cbc79b1b3e29bc0d1808700b601bc3cd8d9f14f2030c25a8359072d29a607d89a8872f068c043805b0186)) (q (ReplayFast.packedGroup 6 0x8d40e7825f0046003c27a83fd01c203c44b544f58af60c6c17bc00f0afe15d42bd857712d62a84078843501c20fc423e88e7118e0bbc4934221947e010454c822107e215d423882f687ff175406142f7808205641ca804700c6150c29b82f7058e0e5e09f8d5e872b15fc0c88a7305a615d42bb8a2113422a840c08435103d0886110804114b10bde2a18537057d08860208159118615d417b838f01e2017c0d1808714e60b4c0e583ff0ba21ac42f48609044208dc6a0839702fa057c0ad810307290ffe54e83df018603bc510439781e2018c2bf8d41031e041c09d813885ef01042bf85750afa0f5c0c8838f0afe15d42bd857708fa29cc16982f7086a231a0acc00f12d501060208159147e285a0acc5430a6e0b1c020839702b213ec06e80c901aa04dc29f853700f2020400e837709aa0daa1cbca3f00810bde2bb89b3145a2bbc0c083af103908ce2bd857f08fa003c2ba85771302231a0acc04101ba367c2d0804102b203746cf8aec82b314dc2a182c7008203746cf80db01aa033c2a185370aee06d427d83ff150e056411a422786ee01f2112c0fb07da0382020c5430a6e0104163415981ee0562082c0fb00e30fbc0704041808215dc038809104d208d427d80f7044901062bb8071012209a411a800f0a8614dc6d680cd0082255c11282c6808301c46d683fb07fa03342bb809104d208d4007804112e62b2c5628225086227aa020c087020a21ac038809104d215dc1188237046a055c11982191a6a367c4e980cd008208946be4041801e01044bc42258a8614dc0acc2bf0046006c6ac4041801e258c4be895f12aa099c02083af01d2350c04e407180e204141cb8a16820b04145068a650449041653289b880e3150c29b82c702b201c450b810509ea13ec2d08a1705a634bc1ac80f70aea15dc5178dd9044e0dd469f82f7103e06044db42278afe15ec11344f589f6168457680650aea11c41ffc5370a7e137407b857f0af62b9457c84350b2a13d4113c47d0b9d04160388aed00e23464032815909f60ffc69783ef020a168469a83dd019a0b4c57a8227145e03bc06185d10d6217a4304860b02bd089e1698d3507ba03340328a6f145e072c07780c30ba21ac42f486090442089c11b839319b2056c00181011a8a27644db804f0276357a1ffc3ff07da2bb42bd857f08fa2be421a85a10b9f15d42bb881687ff033429f853709ba0ffc20084f515da2be429b853f09ba10d43ee85a10b2b15d42bb82d3119229bc2598afc89eb0dfc27a8ccd00f913ee007898480e321ac08284fb142627fc07780711b3d13ee6cf886b02b204141fe80710b2a174c2e78a2d01de13ea2e9cae701de28a22e7c2d30af615fc23e8435134d165656480ef144911de007895b01de25f20acc159150d0be609d807885ef011c07b806500f905664358a8104de003c4b380f7140e29f403281050afe15d42bd8a1d01de01c42ed80e108fa2a1421a875c820b0414132826314bd04163948a7680e30fec69a83fd07ba346406185d30baa1aac34d85ff0c6201c4082815885eb10d455d4159819a050e1378286820b0c2c1fd8d35028629840828a0482870fec69a8a5f020b09bc0e58159040901c653d842b1509003e08280711516050c038810505ee15dc13b830906161e6c00783fd197d050e03885cf020b0be417a8aa900e20bdc2ba857704f60c24185838f001f15d42bb808f05ee05ec07e8cff02fa07e400781050fea06a4516410593ba067c4fc400f80e2003c3008cf510d632fa007c071020a09dc15b82a91b2a11dc54585750aee178404782f702f603f467f817d00e20c24185800f0b2a01ac2bf857b0f36050c425821f197e21ac1fe847d0f9d178600787d50a26276c1fe83fb15a511de038810505ee15dc13b82a9061215ec2f0831d0aea15dc04782f702f603f467f817d00e209dc15b830906163654033805b0f36212c06683dd01123404061847713b9178603881050b9f0aa40078a0a820b01c42a18537020a173c0fc8cf50bbf358418982c28b9f03ac00789fe820b01c417b85750a8614dc2bb85cf04c20c2418585df011e07e467f817b058605f401680fd062608d4082884a8bbf15dc03882f704c20c240078cb91411173e0388cbf0b9e0f746b580708b9f0bd403882f90b9e09ec55445cf8aea15dc04782f702f603f40168cff02fa07e4038805b061208d4185884b0112030c2e785d30d5e1aac2f985df037a04cc4ee42f98bc20bd6038800f05ee150c29b857704da0c24189885b058501c617c8a8f05f201c417a8aa90b5b0fdc41d447780b616b2038c07105f22aa217ac2f910221782038c071107601c4465807105ee15d423882f914b20be403884770bc2023c17b8cf50aea15dc0bd80210a2609d401788c305f22a6454a808b06d629cc17a81cb154911de038883b00e211dc46582f919ea144c13a881b1531232e00782f70aea11c4112481b864a0f9404588c305ee07e402d80c30ba21ac42d28a731036354c4f1481b8aea15dc04782f702f6042407e805b0396005401c89d088ef0be42f0407185f2003c17b805b0aea15dc06980df07ba0fc41fe83fb0c0208942f081f902f600b407e8235103601c456c89f10116348a038c2f90aee037c069857505ee17840bd802d046a206c084800f07fa08941f880d900e2083425884769037) (ReplayFast.packedGroup 6 0x3d41e480b0879f0c9c1a9432d865a0cac2a5425580a209541e780b08d6301b46798654858b16dc2c842bd857a14f416246af803a3252356c05f109d087602f821c8d5715b46a5406f87ca01ba352c0891b011a6e07684068d2f02146c646918aee32aa099c19b0265089e0348226844b01a4112415187c205422d4c0850b511a1602a81ee80db016c036407380b601ca280c56f0a01140e2b7850289ff15bc27f44fd8ade13f221dc571087510de2b8843682b7021c0ad41fd80be07f204ec08501390576043815c82c3021c0b0435b80c20d6a04cc0850131057e043815e8403017c100420580be08120ffc05f03fd080e02f82028733022c1cc409b810a026a2c8c56d0b210b562b982d4887b15c421e44398ae210e216dc57305b50b662b982d885af15cc16b45938ada164a2cbc56d0b2d0be603282f88cff1ab434246138d6e184a2d3c6ab0b4d193e3578da68c7f1abc327463d8c7e18f2317c63f0c5d189631f86248c3318fc30c45f18c7e17c233cc67f0cf119c633f86708cbb19fc32e468f8d4a1a5a32dc6a50cb51a1e35286868b5f1b0c2d746698d861a42319c6330cd119f633e868e8bf31a6c2fc45a58d621692320c6b10c8115e635f85788d731af42bc46a98d7615e2353c6b90af114ae354852a8b5f1a9c29540158b5e00522d5c5ab0029169e2d380148b4b169400a44b580be12d232ac1030ca3017468a463181e2011c677441f8122107a2b4c54d0ad1185e2a68c968bff01a464043a181260e8205ac08d016902c604680b08953153c25443a381260e8a1d3c093074d0836033820c846b024411a422f812208ba172c57705c915862a68560889315d4224444b8aea112a226c5750899111e2ba844686cb01a41b2407b80c601ea040c063010102be04680ae81670234059413980ca04e2253c54f094d12be2a784ae8957153c25544ad8a9e12b203ec06300f9158e2a685628acf15342b345658a9a1592175c57705d50b9e2bb82e685c715dc17145df811e31820bac08f02e905ce047817282f3023c0bc444f8aea113a1b3c06906cd0da6034836881870e3406145d9865e326a2e9c04b1919163e07c8c90801f003c4bc43978a0a16321b5c62106bb1a9430b43418a12096217ac04700ca0e5a111c59d18d508860d1805f1b0d087e027812482af01a41b540c38082150c29b80c303f2177a061c0410afe14bc2a185370af6088467e82c30366163c07b80c30122055c2ff819100360be403e89c10aca211410f82f51415087e2ba88308187163c02085370a86088416183410186087c111857f032203dc67e857505f2270417a882e868303dc29b8543058633f42bf83411a820be40c74341808206cc13680f7011a0384023857f0a8614fc2a0824f05f2357c03e81df031e04d401980af06ba0d0419c40c38082030c10fca65197d030e2bf81910b1e03dc29b854304420b0c67e857b0afa030c50b898f10d60f5c509847d075e174c41540c38082163c13685370a8608841618cfd018615fc0c880f70aea087c21a86df0ba70be44e0421f81a63712061c0410ca2163c07b85370a86088416181b319fa09b404580e107ba087c50d8a2d143a264c02f8263086a2b0c43583fb0ba628ac51380c3075e0c942ec83990b4718cc32a421f808219442c785370a86088416181b319fa168c02085370a86088416181b304da33f42c780f701c215fc0c8808b0aea15dc53a8ac310d60fec2e98d3505f2270440f821f1a01179e0258ca885f3012417c45a384da03dc328808b086a29b454289b300be098c0c080e71a01163e2f48221808215dc136831310420c220bdc6af0bcd0106020817b0a8614dc0fc82c082f705ec2d1804102b20884318858f036210b4550458f82f60564020857f19fe0654078808f02f607e4554806704f217440708a9507fa163a318c17b008207e44f44221821205046928cc2826703fc099417b8b4601040bd8aab001e25cc110807980ce03dc03c826b0c1105ee02081f90a8614dc0bd82c08c4f0974305c0f3050d05ee2d1826b00ce01040bd80f7044201e4304c2c9050d1806017835482f7168c020800f12f205ec4c24477811e06c4082417b801e256c0ce808b04d63654033808f0aea15dc2e8886b08ee12c428b820d01ba00b40bd45ff8aee189a2f4c00f12dd168e408804084430124047857f0aea15dc6c14041844228241108a110082365450b85d1141e0c941f28279141a281c1328d1910d6284c4ff8061033a03bc2d145e184d60a122edc03106a908ce13584c10a1d08861108a8f04422a641108233155117560e681f4872b07340f942f7819203342384233808209e4110857b06363654033883b01a603741fe82f707290886110804109f603dc135823284430884020826b1ae5174e2e98a2b01d2264a2e9c0ef01ce26ba23bc00f12ce11dc4be897704ca0f7c03083251a71088602082210b422b2c2e8842b15890886020826b0442174c27d4221808209ac6ca886b0442174e07b823384660a1a2e8c3fb19ad08ce2bd8319046603dc1358d9500ce15f4142825d059233a2119c04b059232a2110c00f12ce0b4c11940418442010450442218082088454745cf809a32122cac063009601f227ac3f909b908c6048857d0aee343c118422180822aa40208a990082088413a8d630afa024413a85770462)))) (q (q (ReplayFast.packedGroup 6 0x214044823f13e2184238dc5070e361c744ea84e70d261a7c28d4d83805a00640fa472b8e5608026c0c5490585359e0258d66999b072c6664d7d80aa04b26bbc33d093931ee22f8c7a9adf156c24584d29ac703dc1434d6185d209143484d5f8d42146a427c06301e2213a6aec1c704ce07f24d0c0f11341356602481070276049a6a9c2450946073c0f94d4f892600ca66cc323075a0e62287c4bf19b1107e0ea841e8a1b143406f850e9a9714e4298853f0a8a07646a4c26b0419351622d81949a87110c0ba4d4183de12b269fc3bd083134e61de834e9a6b069c26d4d33830a34ca2d2c08903961692699c0e7013534c624584a69a5f340418ac3150b1934b631282a29a57072c356472984c634c2061c20f0e510096031815901b2019c03180251a2e003e061800e9a5305ac6794d25891612a25f4c4f909ee122c2564b6b890a126226dc2670c05135e26d853909ad2d7e5af8be903062daa5afc18502fe2d7a68fcd0b1aa9347628480ab07b51cae00980050e55166e2ac82cb0b353466283858c8db31b640328063059a052a4d2c321134934565098d0f95da0a72686c51309b53426186863d0d95340e22a816b031d340606b80c7050d33fe28384ae99fb01a40338cf98916136267ac23519e70a4c1724cf188aa0652674c35b018207fa66fcc9f06c933661fd836499af0ca41d04cd5886a05820d4c05d0352175a669c3370a95333e2218c82999b098c1024cc580ae0d5265cc0f100f932ae354868f09f932a634786769937019c106802901c132662bb858c992f16742c64c95890e1262648c45908f9323665f827b0a1d322e34f851e990b162c0c8818f009e02c261ec48b18790d5e243835709f9320624484fc98ef1424055825a98d70d0c1a480328c03006430046a18cfe1a82630c78709ca1c0a2cdc59b0ac526064c0806c987b13b42534b8f8e46047c3724b898126023c22a844a96ef098c3274b63881a120257ec11b085114ae338852a95f3116c1eb4af5971e2e240c08b4295df0234048825b04ae141c5614aed8d0e1882574ccb11af5061e0c3857895cf08e45bb41d383a635ea56fc48709352b6e26f84a895b30e4c27e4ad789ce126a368c393086d1b36366811f0da12b4e2738702897312e42a54ad1935e0972565c68f0c592b2635186a8958f1aa43438498958b1a3c27f49b787ca26da561c017005207d255dc9db09fd2ade35485b50a392ace2b986b485ab15cc16a4ab1883a0f5a555c28d0c3d16a601b8db51b1616a2554c08d011e11640c84aa5830a05fc5b14aa181a203141424a9d84e207541064a999b7a33cc6aa4a9584d62a02547c05301612a2e2b68cc485ab086c3598d5105a9076e0ed81dd0a952a1e2a581dd05d12a060e6820c92f30c9c4bc4a7b81160f9c3274a7984ce06ac69d4a77809e03cc12380b094eb06bc16f817294e715442c94a6f84d20a1224ec487093929b652f80e1011e0ba2532c3af075a2d1a33ac6750871298e01b83af0135298621a839894bf024413980e094b311ac5a54a5581fe040c59b4a4d822a3302523c059006507260e482391405290e2488a338ab6152a518c4ad0a0a141c05a4a2f81be0334106801b00f928b627f8a2985da086417146c98cf21b2433b868f09fa289e290859085bb0c2416e895e851303cc05842838512032c1414639996218e2512c21b1879288e17d8a2185260b8a50ec45b0156065250dc84709ce22ca50ac31d118e1202509c485093504be2cd858c825304bc00c8128941f13c42ac8560830f17c40c34357893219fc34a434d869a00741ab4a0d8d5216d428f4a0b8d32186411e4a0986520d3a502c6710d7127fe32d83b893fb117c21d42d985de0b624fcc6b313e319a428049eb8d521a3c281432b8a8a12a4253805906560d3a315c62b196235fa4f4c45502d611224f1c48f00652786247848d0065277608f818693b71a3c35449d9851a0b6a4eac08b0112274e243850293a3017c3258d370b6234ec00581fe939700640f749c588a611324e0c053015d26e602a81f4936f0c94395c35b0e5601b22e2c03f00ba039c4d981331a1617124d9c185013126be2a781f4934f11640ca49a5807a0d6c3958db49343011c057499984de0fc428845df835a043c0b9447f8a120f62220c4410bbd11e623f858508f1264e07b804d191502760748043076602724c7c04f0255263607d828488d310cc23444cd87de11ba263c02f021604340ab8333898e13342a5433186660cc42a549858112099468149818bfa07fa36fc26d062625f2129c2530dbd1ca60e387291a3d25f607d828692f30dbc1b2497787c6193a4b9c065036603824b7c4a309f11a1602a86bb0d0925ae6da89679b16026a4b1c0f70fab01243ea495f92aa0c224adc26f0501255e137828482b70b4c0d1815a92ab0a4c17448cb862609b414348c985fe0382463c26d036e0412461c1b7109d216e1fc8156909f09ec64c484b80e6355c0df4845864e20be1fc8ca2905716f46da48218766026a40fc3ed1945207631b830c903712fc0ab481789461afa20bc3ed082d0f2e6908654831703d40c583cb015d20466a886b28feb0c9c65147dd8c9e33e23eac14119dd1e6e19381568ebb0fec19383648e5316e467d81fc8dbf0f3405846c387f6038235fc32706de0d4a35ecc9d09391aee016812c8d6f) (q (ReplayFast.packedGroup 6 0x38843b385590ace0b343dd476788b628b473f848b0ece3932741c45b02d637b472f814f011e248c43f876b1c9a1ad42bc86b90d3e186433c8e81887a0e3473fc5050a3a146c20084df07ae12a404a81e104851d660b5808f1bda1d6472685051c4a157c253834711f9157e275855f050614346224e7d9cb6321473dc0cd08dd39e62b6856f12a5350649f856f0d6a1b146a0816b1c2e250c70ec45d1c3a165a73bc3f50745385e0b584551c2e112a73ac56f0d6939c6173821909fd35066a08e71124939ce0f1885c9ce324fc48a8c7b128539be0e78e409cdb07842554e6b891612aa545c3af0a3928b65458489145939a622f84389ccf09a418d4e658cb619ba731cc790871398600d8031069d397e2b8856f124539766d78691095128ce2a7848b146524c62b789309c9b123c2468e4c9cb30d142564ded88b6141400e80a7069637426d7c547091e382a6a0cd4102d637b472d845b0a0a11bc06980d907360fe41fe8e59138a0d141a3834b0a7615142a4842300660ba420f8daf09ba13da72dc0cf1c4d39661f7839b07a137b62828ded0e352ac60468093018a034c5584d419a820d1c4844e57811e007c7274e35805a109471a4e559c920b8a729c02303be08b407044d79946135a6a9c08f0052382a6a0c5051a8238942cf845b0a0a374404680a71446354c06b822d1c993506018801d091a3502728c3f508dd3396171831b04d23392727c2e505ce02447244e4d9c9200cc725c1671c15392614c829b0065391e047808d0325391624781de9c8715c42b7892e9ba337441ec48ed861a23b2720c269045d38fe49188ed1c7b15c463f4e3b8d6638e63398c669c6f0ca41d14e358a9e15dc14c848f0a9538ce2448a2d14e538c627585669c5f053c1724e2d9a12164a715c4d909aa38a61fd8ca29c4f036c0db8cb29b4f14146d34e258a9e14146fe4e2385da384a710c4df0a35381e10c8e0683a307440f74e138ab20a4c7094e1f89fa14842c949318ada15c44984e1d85da33ca70dcd6d070938661768c7e9c2f11543888de70a0a37b2709c2e505c6058c0b3841f1c25385619483a69c270b1c56b82cd027138462ad84930a95383e0f481e7107d383620f82e29c13151429d8e089c170ba41728273045d382610484dc9c0f0bb41734e0585260c141714e039902339c5394e018a9a15dc14985590a95354e6a9822e8143116c0504dff993a32526a9c48f1aa537f62bb8c7c9bf70a2c5144df983d237626fbc52d0a62134a6facb491be710c45a74671823e19c424e4df18526288c17d85590596107c15f49e3895e12a41a589e29bdf2bb41514ded88a605ac22485450a921a4425683c3032137ae1498de98ab60b0a4f5ca290b25197619e86b90d4e27ac32e867f077208e46bb471188aa1c42669c33519a534b669685789bcf1ba46f2c16b0321378e14982fb05c91a2602880ae8ce319c43444171884605c42244de187d60e8a311c6230ce319c42144ddf865e0fcc1d14ddd8526376e18382e29bb315bc2438c9d093532ae2b784871955375619a8117193e0ea26d6c0cb019a36b26e9c55308be1aaa6e8c3a907d60f6a5f4cbe9095d373e13482349b9b00b4017823501be0ea26e5c0db01ba36b26e4c1af0611371607c807c93b3053c4ec4dc3805e00740954dc18a9a16642c64dbf8ae62aaa6dcc3f704ea36b26dbcc79087936c619b8329094d36be0ee81cf095136b611a80310751369e1a38c3c9b4706b408781749b430cec2144d9589d6122c6ca4d3189d634c2502ca050851322e3498c8a9b3f15442c84d97890e1c726cac55709a5363e65882a28f2f047c3cb4d8d803a07d26c5c27f04bd04be2a6812e9b0b0bbc46c4d53839e12b26a5c4dd09aa13bc6514d338d1e1b1c2c94d2f869607b425649f98ada27e2138c1d504e208d24f5c56f090e27aa0c3c11f030d22e62b6856f117134760128d2e9a2b138468a498583462612425c0ed10952b462c38ad0896f154425b4ae795ce303a53cc05f14f1335607581be898f0fec263406f81da01ba427c08d109d169602f85a4834b069466a482181d220824d9c03f13651a9613286a48d2f00dc34b4cd98ad2119a38dc4550e3532e602c8d5298df0f7c66c4ae38362350a50bc03f1a65284622d8d1c940f1384509425381ea094a099c05d0265089e07b82268ef7021c0458a110112281c5718a1682f315d42bb8179005e05dc06e83a9035e010225dc4bb1a951d4e0238cb8888306c4220418b809e062a374c6e90162006c00e822f01be0e8a38dc16b08951c460b584490a920ba2376c08701122762374c0cb019a08bc01883a28cb30ff413a80e0876f1bb432c86f501161ba42c58583010a0eda37dc2df06350ede1db871b0ed9197e2b685710ec9196632c865f0cb619fc30c86fa8e1315cc35446fb8dea1aa429286fb010a022411f87108df71bd4384871d0df51d460f482408e13141c3bd46f58116022438346e9810a022437485070a0a1d4c37a87088e1b31bc11f46e98dd2021404487510a121c343bd86f5847e15bc63746e99b0a1ba4284875313aa121c34a867f0e3a1bd26c2c089010a07a412086151962186414e85270af11ba638889d5090e1a5433f871d0dd12b5e14982be8e3b079c56b471b88021202383c56f13f11bb638e86ed0e3636143834d878d32186411f4d858116) (ReplayFast.packedGroup 6 0xca42564e0384e608d2656ccad10dd33de018802d0aea330467b80dd1bf3345c0204df1866a0e826f3c45f12490ce62a485470671374e13b820c861f0bbc1874daf861a18e46bd489b88aa108c0b4889b1cee113244dc455113611241d18169193d05960b284489b4304dc0dc4d878a7638aa6a9c55b15fa152a6a7c0391b69352e33484fe9a8b0a3416a4ce583c635ea65bcafd057d32b6447821b116d2bf614a8afc9113019c06b88888d6f014c35b4b25836a052a57ec29700652be613c820c8aa316442cb855111b60bbc47a4a6d81562be24e9c549057d271602b812a928311646e04931821604342a548c9983e084c592447f88b611fa44dc455088d22561778a729113019406a8309057921e621184488e370bf4464449d91360a4c24e8879112a1c6a43cc931111210e443c471b9262274a24ec89b12620a4c38d8941093a10e4445494183ba11642cc85590aca0b344e287b88e37225438d489b852629b238dc56f0526226c38d849d0872244238dc2930e35226e73c829303ba103444d89d305260774206889b1cf2116424e86a70cda2d8c23c858308ba282c2388e6307ea053c1e88afd031d226e0b582e91c16226c1168940912b0a4c0ee85990ab215842b28a6d09be0b344988cad0fd237e444a4cad83ba11644e24ca9881a11e244dc1dd1cb611e244ac8950872226a281c219071a140a19cc3391c91220e1fb85c6893b1274499422f8526220c0ee859d14460bec18d831904d20b241178ce5003604ac4d34c9d88ba324256bc55b09a928f619e88fa9417058c72d49d392a610e4497449d83ba116443d8553114a07a424e859305da0b8c10c8a0b1c691c6e0ee845902d60b94174821904e62504232871b03220e3404a8d8713a5198e51e8662940f155c5034a6d82d60b9418283071281281e2cc84ef0ac119d62a9845f0cea16424e2c59916c525066a981dd02d6382c657802301c20e6c231871a926b104420480e08873117c21c49239952319a476ca29061923ae2b78e3a8d8f12446a744398d72374c33c82ed1c5e10e232ec2c906311096273885c83bb07743638425126d077614986c7110222bc0f4893f1cf20774492865d0af21acc22d86190ce623aa0eec6c7110222bc0f4893f03ba327448a46cb8d96288a475c8eb029e36bc21e48eb85d2086472f41dd8d8e39e46a9816b05ca0ba410c8e0b11d6077420f82ed0d22115465683071ca60e6c38d845d19cd23ae45d887f83d231c23b5c2191c691b2e10c823c8cbb24fc49288810cba2452363cdf1084a1b1c49a856f11d6388c63f46c79be21b1c3b589411246154c22f8e1305da32dc365863d11d91dae6f386c708aa05ac43f88ad03d21dac4a089c50aa6152417482e5043209cc1768cad047a18446318307196e29b422e8da08a5714ac214465d8ade1972478c2931c1a2b5a473c4e71bb11b1e6f886c68ea3154c22f8675196d1b1e3a88e1305da1b1a441c02d1c951b1e363856f18fd1b1e4788dd311cd127624386c50d8e1a0c30986930b6a127412184fd1ca2147243ec0a71a89171e04985c68ea339c422a816b1c3a379c2a285491aa60b941748e0b0d220bb410c841f195a1d44729839b0e3611741fe83f91c12339c71a8883127a1a540f4867f140d1d460b58e1d0a920ba420f821905ca0bb46a984551ce210842a2853b01ba389c6a58191089602541c689d30d3218643a888831c0621f2738c16b1c3a152417282e905da086445885531a6539a60a7818e95db2bb438e4ce79c6a339c2cb4a27944e13fa72fc1e9047919761c9865c9cbb139c28d4daf871a15e430c8243012a1aa4343849d067636bc55b4e51812a0cec1c68dae9c9b366451e8c6e9c7f154c1624d339a6638d624384fe9a9727cc6a54de788aa05ac70e85491c160ba400d8de71cb611bc06680b103212a1e2bb8a871c15379e22a816b1bce112a70ec45502d627a42268e5b1ca1385e16685649bff15bc6ff49c582d627144f4839b1cb611ba687c1e50f411a866878ade8c7718ec186451f8d42147a6d7c40107a52b163548487158936861cd844a9aef32a427e46c380d21b0a1dac393076935061988156993b15bc64e8d7693ff27fc33b4c73831e263c0c8463b8b6a18ea57ec11b1b41249e28d869f124e1a72516c3eb0749249e3498c631c6524860298192922f31ac2534907859a159a3bbc2a905c51d9e2b78ac88abf0d2425544259a8237c421245218a761132212c4251a82157c290876705261ddc72e8e7d1c2d1d9e278890a8a4310946a0856d0ece1ad435986c50cd21ddc70b845d0b22165c29082ed1ce11dde14985591c1600c471a47678ada10946a086b50af21a9c36286190cda1d9c3bb8e1d1c2d1dde43f8daf12461ddc10c8c73047e078404a84a90956162c19d8afd03251dde17382ed1c7d1d9e27889068abf1414212855f052639722afcd410abe38923acc4df159110966a08df102d6397c0b3814f1a8215dc3ac86b90d6619e433487670eee0a4c2ac8e69145a24842758a3311fa10942c18563059a1fc2212cd31068610923bbc91718ce249a3b3ce5f0d7219e44918e6912811d660b58e5f1a821ad42bc86b90d3e186433c875902d637b422d814f011e1ddc44189271c9a3a023acc29302d637b47418e5f0d6619a435c86790af2186435a869f029e023c3ac843d071a))) (q (q (ReplayFast.packedGroup 6 0xa404784df05ce1bbc36785630e0a160c00f82ef050e144c10686fd04b636541ca46cf859a1b3a37ec70f1d3d1bae06880c5002e00a414081ef0e05007e26f80d301a2007c062808d0056005c048808f0b0616642898e4f050e096c75186f30e0a1bbc37e86ea8e73137c2cd470384260854602430986121c0c3c7856f03e608540e987228e5f034406787278122023c4af45118a0e2b4a184c3510e6d07ce0f984df18c2156475284df0612034c06885110e4d1cb6282872c8e4f00a4068820d0ed21c9c590472d95620d1c740472789662cba0f9c1f309be3bcc6b7471796be2d72387c08d01222b9a37ec2ef012228943b7444f9676125c5a341f383e6137c56983098ab2031400b890719dd07ce0f980d1019e137c1a8844f0f0e1e24397859b06121d0c17780d1002e00a410686f903ea2c7c1088b16889f0d440f98ef509be12cc22784e30e06034406780290b360c2410687050dde1c3c58f444f81a2033c01487830f0a1cb42cd83090e7e0bbc1068b1e86a30244047895483e707cc77b83511dea3bcc2188b3083e707cc049808f09be1c5c37e844b089e161429d854509b20aa42b187748dfb1bf438bc093011e137c228844d0a76151477984d286a307cc06980cf0126023c26f83511dee11bc228844d0a7615144a284d28ca706040df435186a207cc06980d109be156c15b8d0c86a312c477a8093011e137c5828b0d161210d41f4832506a20e643298d3706b50d4658680931612023c5828435011a2c04015801707560ebc1d88b0b160e1c5c1a88ef90ec51c5e0498b09011a2c0406980c50056005c1d583b1160e0d44503841a83e707cc56946fd81a6033c23741f38aae034c06880c5011a005c0488029011e137c2cd82e70e2e158c2c18513050e096c0f986fd16451c5e047809105ce137c2cd82cd0efa1c9c369870f802e00a40fa8091011e0bbc39f87170e1e1bca393c017005207d4048808f0f0a1ce438287270e1f079c387477d81a203141438b268e1f2c3c1698b108dfb023404882570dfa139c3be870f04361cb237ec6fd1d3e086c3774ad395a61e0a77cc093011e112c06980c50056005c228845308360d541c24ef781a6033c2384ef5965e3bce06980d10a25278e28289e29de31414253435787b60f5c19d838d06ad3bbe1cd8463088d1bee37d825a9d7f097407980ae85230b842a5411d8522047414f41c39d7e070a35fc54f15221afc5494eed867a3252775c0ed15353ba668d84d48403071c10782009dcf079c4094ee58a520a72771c3c306a93b861e489c09dbf153c2a688b3023e20d276ec0ed1b7920ce08f88329c8f1f240f48804971f046c2c4854d1c8e2e3a76dc5890b02104c2404add885e10b456e42db851a086c16d4ed98ae631fa76bc93100653b5611582e89da7013c05a4ed18ae21a9a610c50709512ca65948c21041e3052147c28f053d008e01880290046006c72a4ecf839a26e2766c45108b205d25c8cdf9065201024a2c3fd1ad5060e5c8818312892f9628284ae972306144a24b8b84ce080a4e9c53b13a52d9e2b786a90d1e16dc70f4b5d96922e440c08b8a928b2d9c0bf8b5c8307060c5f24867928a219427088669d97219442381e9107d3b260f181e51165074602581d0928b139c27289449d8f00ec6da4ec5841a0abc0ec4ec382060572760c3f50886335a75fcd5700d92ebe0ce8bae9d7b0db41b14ebb864a0f941ad4eb9806e36d275bc0c901ba106275ac3eb1c6d38fe71f89109d67025c3df46478336191c6aa4eb1998e12020ffc1c703fd3abe02581f503de3ab628384a69d5703bc0df4ea9891613ac254460d81ee1832711c10f1c452746024812a8d5b0fcc197815680270dd403e400d93a20d6c00680130d5934266848a729d4f09bc0568c88897712ec54a84ac8bb70ca473b41f780b2176c0fb43378a8a112422683371ced0c5e16483169917322c27e4ea58b321582751c06b1d4323246214cb385ca14d417380911bfa142465945ab864601142d54e9f8122023412b86ea9cfb00e4080817f01d6057473e8db481f30a941578d4080e303e403181b700e13a761b688449d3704040cc815c92d70ec44b54cd5833e335274cc10f15c53a5e0b582e485af0a3416b4e9580ce01942a3853905853a4e2b9828d0b5d1dc6034806700ca156c72d8547058d1b6636c87709d2309d40ed8cf49d1f134457c447f815611fa728c59d192134be2848d2e909f06dc42749b381ce26ca43cc45510f1385e2838e50919f15b446748df8ada237a67bc57719ed348e2ac85991c2d2b962ba8ae5197e329c02043d580ba348a1e9c3d50b160f4a746c27f04fa0382745c11f1afd3a2611482e69d0f097c12e827d0469362e04f8d8a9d0b013403f4e8385de38b2740c08d01260f6272bc08f0122033c068895f1cad39fe2a38539058139f668985ba9ce3133c2a54e5f836e0c2272dc55b09b1394624781eb0951392e01981671c9d38ee10d823c987730645be8239187538be1468e2a9b5f078c6d748df8ae615bc46f48cf8ae215cc4674c37811e02441744ae795ce30da709c0931c2538ae17782d690f305a443c48d58b1a23540c84e2788de112a711c1ad0271387602c84a69043010c4104d69835e33024e5c02d139500960128191032a023c67b81091ad2015c0208e13865200ca706c3a7091a) (ReplayFast.packedGroup 6 0x26341228b3f199a12c46448b5282df0a9459e80db1aba12d459d8b3f1682040e122898c801b00340758b38801b080c1528b3d0426065c0818b490966003413389891689040e0818b4b0116080c1528b3d0426277c5a780730b7a29e45a281b3085a2cd2081c2a5167a084c4ef82030bb20db45a38073007a16e42e0817b0cfa2d4c0b78263167e2d04081899882df0a9459e805f032e33ac0438b37035a1dd2081c4b106da377c65383bf0206073c22784e8820710cc0cb80db046a0b440b78b37089205842a4810305ca06cc59a41db83b608d2101c2a5167a084c05b89df169e0fa45a4820314b316e403949df854a2cf40cb81b5036e2cd426d8b44840733ec06082a5167a277c258820293bf02dc1528b3d032e29645a289df169e06d426d8b3494b306dc5a789df87ce1ab45a54989836606dc6f98b34854b1e3c5a98a690192006c52c8cef01ba262c4c38147054a0abc53289890662277c5824a6594ca2cd2582c07916812c061428b4094d33a3c5a48a6915eb2d3c0da8aef885e2cd2534ce8f14d1296652c8ad3968a06cc0db8a9995ca2cd252ccb3903aa2cfc1328aff039a2a640448b3b0076016c0cb80eb19d62b4c6938b4f16a206d452c8b3495a70fa42e88b4895332cec10a8d2716a129a62158b4894b32bfc075819701aa033c4c5898716a62d04569821516762d0c0e68a9514d20abc15284b109922d242a58431169e06c459b8a550caa2a642f28ca1168e19342df86671b6a108c003815106b62d341f28a5895a72bfc0758ad3167600ec3588ae7966e06c4572c42d169d2b4e5a98aff01d629a45a4843100e62d3c2dc81b11a16195459b4a6981b61344540472b848a0a12304c7891689020610984b30e5501e607b826b041a02046778079028d020659a80f704d601345a18a690c1203dc0408381156313445a94a6981ee291c040837514cb10bc5a44a4781ee1822520c32506b507fe10781fe944b066c59a819d056e2d124fbc5fd00d927be1558b4293bf0ddc2628a2f06c91cbe00b8093018a007c5a58b5100fa0dfc5a683770c1a2d2235bc06301ee03822ffcb3f05730914141417382fa05ca159c08904ca34ea038c07113bd01d61318b4114d22cfa038c98b130e01d45a686b7168a0acc15c85ff169201c413d8b528bff0cc42ff4075827e01941f083df16922d2c5a98093065e1ab42ec872f0ab6134403a8cb693bf0f744c5898715fe053415682b1054e0aac59e8b4513be1adc1098b4d16a20f845a48b53097e35024efcaff016e0f744c58987029a0ac415382ab168a1adc5a683e1169201cc6a085b90962277a35bc6b7137f03ec5a046b7826e019405b83dd1316261c35b8aff029a0ab415882a7167a26fc5a48d41066212c440f836d06e62d1c5a88dbd042616e44efccfb171526fe1ee83e516962d4c04980e1137709bc5a0495f865e17fa397c3dd01260f841f18b49169e2d4c1978ca300ee230a333c32d148d18365a0806301ee10ac5a7860d033a06645a28b37011e230c5a9460d9326299407b80ef00c20f7c04584070cc2199c32785f904c236cc0e0425786b612cc5a841c583aa073412b8b4d07c2018411b8b3901de183412e85830b1606540e281d786262d0a0e2c1d5167e02240eb81c5005a2d14171831912be09940b98d990e5e2cda306c1d5039a183412b4989806208240ab407187d201c45a7498181da01b24afc1a7120f0ab459a478f855a2d0a3c4c2a916851e1e1b886cc8f0b0224695477d877a3ad2038c3e507c22d2c5a6809300e1002e000800b13011dd63018b348edf2a7459f46b7827e2d0a315c62b05ad12f612786b6897312f425c476986de143a0c1c18315e91d0e6c288f28e7f209c08f889282cb11540b2473993be10bc52047378a9e1752288c0890a211cbe6a386a48e4f01641aa45a981ca16a2387c04f02591c0e029854f0e051c1602b812c8e070ca477146fd8f42047c3ca46f38dde153445746ef8a9e153449b81e710c11bae217842b13ed1b9656e89ee8dbb2a7454a825c8da71b4c60c8c31041e2cb2369c6d30426084458a46d3980e085458e446d8422084c58c435988da0d6407045c9965217243818b128b932ca410a821116350f2e1e585c88d9f03dc366c04d00f916de1778ed8886f047c30f4309872635dc21b401f803e0c243ba435981a6033c049808f1c4d007e00f80d300560d640ab451184ca0f521acc55709be241c1a88309002e009c095808d011e0634366851106b21b4c14687188a230234047818d0ae626ec4c489bf03021b721acc08d011e005c013812b031a1b3430f87188613007c069802b0612328c5038156861316dc38a878f06122aa4372809114461cdc2ce801f06b2034c068808d002e00a42898ae50a2209744d7858d08ae11443ab876302a623aa2dbc0910612288c39b878f15521b9406980d1011a0244047821b0a262fbc5ba818117f10c2606880cf0e4e1d1c048808f05ce0c2439b45b38a1231f2184c78f0ade1e4c17785b70503154c2c941f39c76086c6a58610803f07cc06880c506121ce400f828715dd007e00f8739018a0344140821500b6024c0468083002e0244014808f03de1bac6068c1317d630445b68c0b041a0ab415483e5064a03942588bbd181e0d6c0d082650b65007e39c872f0e721bcc2ac80d301a2031404680170122)) (q (ReplayFast.packedGroup 6 0x1d457f808100ce2cf410981c50ded0806100803b13ed07165a18081038a035c6d241c589be1dc2040c08116a507060ec820c8103007c03a8aff001a04141378b4d01c206cc1ee83fb07ee2d245a581550c9616c40e081c5136e00ec59d8a9501022cf20e2c07515fe084c10a8b3d152a2cea0e0c00d003e04145a6807515fe0fdc5a583fb1692055432685c30c9616c41fe8b4f07ba06cc0408b3d099e36d403a8aff0002262c4c3803d00762d1c59d81cd0cce0ad412b408180ea020457f407580ea12c42ca81c080eb165403a8b4904422d440e28b3d096607065a0807516922d4c1108b51003e2ce4031800d020a09bc2748287169a03845a5830b03660f841fe8325169e0d6c0cf86490bf207020e2c07516922d4c1108b51003e018c006827915f2165407083f1038a2c022cac0f71681143e0258d9a86d32d0459d82690e5508861108b4084470ddc2628a2f06d1088659c872f16a608845a68b39001a088c2748b490c1a2d2a110c221168113a61fb826f0d6d0efe1df84b987f62d4a1dfc3bf001a326a23bc00d07f22d0413583bf1935113e00683bf1a3505865a18b4104d628940758067001a0ab410e8b35169a05842888a55011e11dc1128df482c303ec00683dd1a3605845a943bf81f62d34199cb43043b0ab41548b35089e2d12081c1031681084613c84c1193507fe193876882072d441f8898b130e03ec1378999020610640fe8b4301f625f418a85090509040e2608b3d04422bfc2588379168e00f45a186df16722d14075820304ce16e40818cfb03fe2cea0fec41908ae10720cbc19f14f5041607d8210816f2bfc0828b4100d22d241f28b4b016e03040338b3d1686035c06383dd1316261c0618b3b050a094468e8473077e106a082c161001a2d04137810482c3000401480170056024c00f8b4b16a20f945a484bf06e6337a06ac08900433374666400180022d2406a8aee800b05545a5400181aa2cd400083f915c900060178ca300022cf45a0802d04d60582000c07515fe008465085bf0bc616c40028b41016e000203acb4104462d4a002c075000a084c5a8836f032d0016036800503f9008601080bf00022d02010c0d5166a03f46aa400b8426002c10e4001844e035459a807501fa0084013800d01c21adc0718aff1672066c6aa83d5194200042df8db482c32d4c268820c81ab03544dd8b5281ab0354088c9ef168903560878b37022203f401682ed16a616542f680d507fa0fdc2d28b4e81ab16542f68b530a1e043c59b82ed0f1e2cf40898111004e00b44c5898701aa12c419984b916922d442d384e9034601d407e802f05a61e140b083e508660ea45a545a7801a084c5a086b715fd16965a581a505a613a22cacb530a1e043c59b81a30f1e2cf402f80870226044403a898b130e0ffc2ca83e107be2d245a583330d5916565a9810f166e068c04380750f1e2cf402f850f07fe009c010800d07ba03842ca8b4f169a04145a0459587c601e2287c021004e003407181b301c20fc45a644e9967e02e6172823480f326fc5a6407596a602e41fd83fd16922d3c12b80751316261c087811305760adc5a28e9100f1095e2188b34817301d4130802d017208d459f82650c1102e60138261004201d40178019005a262c4c38e490172083405dc4c91ce102e603a8261001a044c2118b350a2e13445a4843108e22d3a03ac26116a6144c59e8263167e0984016823516a60fdc5a583fb16920c941fe8b4f004201d45a68263167e2d041338b45018202ec05c80fd005e006401382d11c920b7c59b8435034a17ac2f78d370b4631bc5a38d611676071c2d3803b15fe264c12b407596a600341f88074896b06ac1558b4483ab0dcc40f4151852a3824708407984ca2cfa008c1a70b7a01740d982b3167e16e43218131001200443278267167a2d0403c8aff153a12c42688151169101e60ea8a9d098201e2227c1a700ba06cc152844f0b7216f43218d0b1aaa00445a985d116920f840a882b309621dba227c1b31b690a960d38007000600ec6aa8b3b0bca2a5432684b102a22ac45a44173968a067459c41038b761b7c1b98379168a2d245a382670642040c59f81cb0b4a03f40b9822784de2d4a0b9c103167e1b7c5a285bf0bf216e4303800d12fa263418582371672280c352819d05a22cdc0b981bc820709a4081422387f6003413786b7002e007c1138b5084432ce407d800d00c61cbc5a9821184de35c2101c0eb1b69065e6de8b46801b00345a6819707c62d3c0da8b35167206c452a81b30422191a0cbcad3001a2d340d9820316720a9459e805f032e099c1ff85f90382084606480db06160a1c5a04203810e2cdc0d681b1153106ce0778b3882df12c406ac51516a500361528b3d0192003457f816f16a203541088b3b0366165206ac0d50367003457f8375169210ac57a40d5801a2bfc064807d003a00642ca816f16a2331c22780d5019e3adc4f1885482df003457f898b130e2d041bf80dd0192036c142897d083a088c75b400d801a2d145a186df168100360068b51054a2cf40cb80db04ce05bc59a81ad036a2cdc5a78b39010e03ac5a081b3040617cc0e04203854a2cf402f819714f6193c5a583e916a62d241b9832f0a1d06ce185897c82df0a9459e816f04422b9a0b7c2a5167a037406d85e30b6205bc1078b3b1682) (ReplayFast.packedGroup 6 0x39f2113c03d044d00b601685a68b4b15142d240258aee00921eec59d07b9075e16681d689d3024c27445eb81f6256a2f1c4511ddd175e0728eb88ba30fdc4f945a382fe3a6a015c02b0b45170607a8ee085330a6472945b18ae236da2d3c019113516962108d868b47005c72b459588ae2d8a1ebc4451ba90d8e2ec836307ad015602a8cba8abf039c329451f87ce0eb463786630d35135e22b84810b060f421b2c4d706c9143e1f58d3e89b7019404781ad18c9133e0d78a5e898b14ec6c044bf88ae1414206834707a112e62848dfc88db11b445644b5841a2a5424784a887170e2c3cd83888967122c67c8a3909a5077e10481de8937137c752447799a2367a236c8b71a461f1a227c59d08b228540b9441582a6398a1f4c11b1cd10f7622c847a87ab142464c43d38a9e34621e2c4530a0a0e741a283d8877f147c64a43698c6e2032150c28d05410d6e6f78a1285831164240427783ce37bc38e41c185820b0c13b81c086a70e4c49184fc83b3076457c434d83ce0cce35485790d0e1894772849a8103020426a4331836a11ba192ccd10b2d0c560cd81be85730d1c5f242b38662328a158c02d006239844f18352854f0f6c22983a907a50a962ce8c9884af0914287422799aa355c101422187ce298210ec191009e063a108c10902e902be02780ae83fb379c4a1416588ca059203fc04b00fd07ce0f98c351836083c59941f388da2c8410a8c0883af15642b341c5891613b42af41b380aa012c0a441ab8c76146a0d4c40108f10496017801d024900360068b7a82e7167418c416f8ab2058671182c082730e4c364843a8223019c038410384760dac14e40c38a0e12b2060c33b071a11fa05fc1b708dd02f62b88e62816f142453640818a8e14e415f4079891207ca03ac56d159101b61f181ab0c9d00861e18e1480232eb40c08b56800f0f8c07483af086a05742f785ed0b46172c1cc80070135003661c82391829002e0778976801303cc1238a6e800b0f0c54740019682000459e8609000a03ec5a68001167a00840058b3500ea2bfc00480c1017a038c1528b5300da16e40088d1e80032d0c0058b3500ea2bfc00280e300f22cec01d800904ce2d141318b3f0042000400686b1166e0b7c53a8cf1198101e60048267168a2d0418982630bfd0086004807515fe020459e826704c6083c5a08b45167e2cec5a18313057100260048021169202fc0058b35000a038c06680cb018a01d457f8079167a030c1ef8b5316960cbc30185a710362d4203cc00500f200845a4807515fe0f8c5a78b5309a211da010c07507c20fa45a68b53016e2d3a004c009167a1e2401040098012002c59a800501c601d457f8b390336180a004c00b166a001407180cd0196031403a8aff00b6169c1078b4116a22cec59c819b0012193c2dc810300060f52004c00b166a2ce40cd80088207001407180751b6a2bfa010c021167a020604080c380f20012040c315168101c60e686668043002c59a8b45034e0014071807515fe016c26d80c304262cec5a88b410012193c1ea85b9000636d2004c00500162cd4071807515fe02240048b3f1aaa32e46508b470b7e36f2005cb41022200140108b490002003409c8071019a032c3c78b3d02de0014071807515fe099c0618b3b1672067402d89a500162d1c5a88cb902c22cfa010c00500f20004006813900e2001407180cd00ea2bfc4c5898716a62d0459c814d043a0aac15882a7167a2d146a08267033a12c425f800b16a1001603a8aff168202045a8800500422cf413584c5077d00860818b4d16820014034800d03ae00841ef8b53169609bc04980e0804305cc0d48b3f04c6022403a8aff02062d340d981c500b600820b9cb431682232c0b941d7968212e400241a980ea2bfc0d4820f06d106a65a0800500d200340d484b9135106a65a18103169a06cc5a0800500d207140408b5100ea2bfc02d800d167e022413187290b62089c0eb80e107ba0fe42eb8b4f096a06a459a41d78df212fc5a94103864a2d02002c08104420012037c41903fa10742848c96800b00145a481c5001a2d340eb8b4b04222cfc04889a91a362cf41598065166a01d457f825700de099c081425783362ce2108cb49038a01d457f8b4d03ae2d2c0aa864b0b6208446668b3c842300140408b51001a08445a941d7969a075c12b42b3801a34044d441d7800a00340498d1b167a2d240e28b5303ae27cc59f41d787c201d457f81b300b62d0c1898b4502e605861598d5b199900165a480df02c20a1c1ee81c5010201d457f8333167a2ce40758b5307fa0fdc0028b4f169634dc0458a790207075c5a2400580ea2bfc08183f7000a2d32199c7310b1602040e283dd16a21b7418a8b4d167201d457f80eb0b1600040068209134a2d1c1bc83c5082a3b346f1834d09463a1a18ac07506662bfa0b0c0df06b60a1406f807515fe0c54143824904a22cfc59d820f167a2d0c1898b3902c22d1218ac0df050e262c4c3831486b707145a4807515fe262c4c38325169a2d4c4ab814307ee2d2c0aa864d0b86260401d8b3b04a20c5618a8b42864b0204110425782862d4a110c10316a50716258850d16a5020603a8aff003e020425881c5167a113c1108b4916a60ff45a78b430862241a110c26b00ea0efc57f41c58102007c00684b316a62d2413786c28103))))) (q (q (q (ReplayFast.packedGroup 6 0x48408c810d009633bc0658a810ab60df407f801f0e6e018c0e6810f06e2095c03880fd065a18c439882af017617542508d6f02661bdc2d682f7176e2eb45e98b5717aa00440cc800681770df407f801f0096043467780cb15020abc39881190ab61cdc03181cd021e0dc42f3825700e203340648631031a056c32280bb084611c20c6c37d0a21056e15480fd0e6e191405d811703461dd208cc10d009633bc0658a81039a04641be804b021a33bc0658a8106e203fc03181cd003e043c2ad825702b61cdc038854b022e108c663804b19de0bdc23c8631031a0dc43cc842f0e2d095e67780cb0a7e3594269415b809633bc0658a810ab6007c39b81cd00c601c4090c9310233122c0fa410f852e1dba086c1cd021a2be46a4839506e21782086c39506fa03fc00f8371039a012c031820b0c8a1da41a184a5068e31ac1d081ef0232093c12589a10242043408782790bfd043e090817d01fa012c322820b0962043c0d18d7302b6095c2fb8eab085e2ed212bcd371a423aec6aa842b17c5056e0d18bfb1d5617dc2f98d211aaa2f645e08bb102f6056a086c1cd00c60df407f801f0ed231ac1a38119134204841ca810d021f0aa40a3410d839a018c1be80ff003e1da4635804b06860d1c08c89a102420e54087810d02fa331c1b8864503de092c07e820b094a0e8425881a31aaa17742f28d130c9a0a8475d8c0104ae2e7a150cbf518b6056c6204119809607340318cc706fa03fc00f83950ab60dc43228769068631ac57e81ef0416129426481d70e6e078409981190d62051c24882a919ea096a08cc5410aee15ac23a8119023615e431282a0826704cc2bf802502f11dd63ba8baa821b0e54663810d170d1dd65e68b85176a2d545e4817f000d19160e68d6f03e917865e885c5885e31321cac37d01fe007c0e6804b00c607d409a8c6a821b04346638bca821b0df407f801f06e2331c0e6804b00c603dc2f38a9504d61784128810d096207d46b7823706860d1c63583a1026a2f845ee8b5907ca29043228d4d13662eea12bc3710e6201dc663878504ae0e542f082370b8a10bc5c04257998e043c55283710096018c5e58bb313ea2f745ac8bdb04ae040403080e70eea2f0c4c283e517c11e16663873100ee04345e5873100ee04341caccc706e20e52398c0ff003e0dc466385e7055e2f2c1cac42f18910abe0258cef019a156c39b81cd00c60adc15a8b9100e2044c3c2410f998e043c15789d700961cdc0e6806303ea128409942af839a2be45d2410f81fe007c663804b0e6e0734031839503ea12841a18c6b022e043c6778a2b0196354c540410f839a018c07f801f009607d46358115022e12841ca810f198e1cdc5158147055e152a1cacd67021e03fc00f837100961cdc0e68063072a0bb42ff8cef019603345408b910e62132409981f48e6335bc3b445ff8e6e07340fa8147094212941a385ff18d60abc08b854b0aea38540204395846e043c66383950552051c2f38631179617145bc4395846e2f6c62385c5049e2dfa13cc27900960aa40a38d64821f03fc00f81cd0096018c087876e821b093c2f040ff809607340fa839501fe034c41d40ff86860e540e68af90992043428880ff00961cdc0318c6b179e0adc08980411aa50e5608680ff009607340318395041a03440658cef03ea31ac09a8bce8a2316b419481cd00960e5410680df03ea0d1c1d143a187420fdc68b410d821a2a541ca8491809607342f381f5068609ac6b182c9028e04d464f851281ff10bc07f837118050e8604983f7074217fc37b41338686023c63581171aa503fe086837103361e2407f8491026634842fb842f1d5605f40c28b83049635b2248c42f174103fe098810d0f1e03fc2f38a47028d03fe6b383710f121e3c540839501de066c098810d0096018c3b48343094a0d1c2488cef028e0aa45cd80ff0a221dd41fb8575074114462178c3f18b231741ef8510892303c412d43958ab60dc40258d6f0e62134c1ca850909220d523c7c37104d61e6a3c4ccc706e21f523bac1cd1c260a5c39b81f5028e12841a382af0a96108c70a410d998e1e3c3ba810d02823152086caf3021a0a5c0e6804b19de032c3c28a808eeb1e3c08480fd0eea1e240cd8371039a012c6aa8d210bee10bc5f98eab0abe05f45c180f1015e0d1c0fa478f8f1e1f1a3eac42f18bd1f1e3ea878906e210bc628479b885e312a3c7c04b039a018c3c7478980960734031878905f2041c3c7c0c50edd1e265e7896317ad1e1651981f48eeb1dd40a08bfe8eeb179c5fe476f98d607d2398c7310ed3012c2ea47319ade0dc461e472f9afa1c14256472b80a207d2150c8af0542235a0d3c56d0ae623820d1c1a30342066c0d38be683471cac0cc81a317711cae5d78ba88df3047c69646f780ce00cc106842314651b7e2768d6e8dbb0fdc1d1465981221962361c45f11611ade1d684fc8d63018c0248ed68d572544270894a8d4b03ec20e46a183620fd4661802f1a2d19f629e854709a9198e1fb8cd685670acc26e434d89ce0d32329c4ed1a49192e24580c28c8f385c48b463b80b2205a306c79d023e1f22304c2ef0ada1acc3558d510a4638aa0e0c5470381181e146860383ce1a822ffc547052e245a133c93b1b3e250a132c26704ca3072187c17f061d17be1d785a88abf06642af45a78332) (q (ReplayFast.packedGroup 6 0x16642b247498aea1d224c2c5710ae623324adc57f0aea15f40208b9112b5260604b824292ef15ac701496b9c460af211ccc0716e208e460e495b87b60e924abc3b30b51242e1228e6e8d631ac44854001807200dc000493587de11ea491c57508aa0f4a302ca430c0a1792187ce2f061e35fa490c091011a097248bc7531639241e3a9899304bd23f622181b11a0d232e26480c2918709746e7825e8b8b28442e280b68eff1dfc458402781ca230a00cc02700311e162288784810309ac040429797120a5a21fc45b087d0ac601482b087c303bc1f044cb9076132a032c59d058100be2498064805b00bc01640258afe009241dc48d107503e604380f8918f0ad471f42cb8ade2aea0b7c2cb02dd070e07581c29187010c4b5429980520a6225ac26b096916ae2b78ac48563006c158400b833e002a100c20f04010f861f084068a07022c2d542b385ee140c23f40a98a760aca00ec01d0152015c6e848b789021ffa144c459134e04240c842238b1615f42a589310445093e1278288882b117c20a48ad8b3a1202450c14d020e052a2eec1670065006601780190bba134c114816d01c11df66ef877d070d226e3568e1a877339941dc47698ed20962344c0f50d1122261c9821b012e2dca42ac129000120ee1a28ef08f172a743c5481f8baa0c6a40dca81058d205e22c8c968feb0a4c71947d58a0e325a3e3cd250b16160c24044b39a4a162c2c18e6b090211ec1b684b28f1f00c43c746458a0e19123cdc539058d1e3e017801d1992141c3ba478b841a09ac12c478984d62632003c00709551e16232847c8eff223417788908eeb007c26f84c90bc2129a3b8c2c9060604dc15e476f86e202ec67c47698d12096a03fc07f1d0a12ba3a5c26b1d891d26228858c8e8b051c0a580491b891d060648e7a870b003c0ac4007800e0e1239dc4470b12152a398c2bf027e0b1a38fc305060e038238dc2bf05860c144b94717864e38a2388c2590e56096a37fc05907091bde23b84808de30bec18c46df88a2120423d846508ed02062ad826d04de020231ccd7b0c7220322f1c2c9089d0e7e23184470bc639441cf8de08db7388c16346d98412396a36ac2ed1a511b062b686c08d8f0c0c07041278212049a311c6231afd1b0e22b84808d63117c47e468b8156116c0c846678b3a0c6a227caa9089e0f7232cc6810cd238d2323ccc10321189e3138258856715142a482b280c7018c32c411980c60462086c0630219015603180548c8b018c32344cf80c6133a227c063089d0ac603182b08c0b018c36345ff80c6199a082c063020917960318d528bc3018c4f0435980c60d622eec0631ca917560318e8c8ba7018c725433980c60ce22e2c0631c2515ae031871a8a33018c49a451580c62bf2288c0631c91134e0318e4e8997018c4f144c980c631aa250c0631351127e0318a5e8933018c461449180c6231a070c06301c111de0318c648067018c0194475872632aa21fc3d509390e862108de0872b3adc648432d8a1204ba0adc15b15bd0bde28480ab04b9056e0ad868a856b15b4485856d1222348c3f642af947a243214bc0630e2227a4115810c83a71414649406584122b5a031c063197a0192031c06300ca0b2436d40c78ae6074a033cc23041e2caa032c0670db20a5c75280c70daa019c2778064852f156403340d988660572033c0c7059e019a06bc5591d49031e06c806581ae031c143806481b303642ad829709da33f214bc067059a1dfc15a8067055e0b3414b871f03ce0c3431b82bb8d061874772871c856b019c16686fe855f019c16686ff00ce0b3438f82ed00ce03643b884ed09be0b343c5851b0d3e1a0c6cb877e81b3019c166874a80d302ac284825e80cb036406b806900ca14542f042a1833e06fa033c06700c70194031814b0db5019e0338065098a3a547008888852f1d2436c873b01b2035c03480650e8a281c14b8515085610b45ef42978e76281c3a0847709ca1bc213cc48509c21262133c0571241095e311829f0a4e2812111c117031d085e35b851883f7123c0e684a88347012403e418d8d8622820adc6191c7504ce48684e710ad048604b80008177012c0e6800700fa032c0668a810242088c3fa80ba8243012c003807d0242033441d4121800e174c626842f000e174c5e882ad188903e6042808b16c101c621f83f51be100461718cc0800f07340388af91a92004400382230b89001e0e6807115f2012c10680df1ba635240088131000e1cdc0998eaf0a7e03e42e240ff90b2139c48c4071839a012c68880fe8023001c0e6801100e2048405d81cd0096018c106813503ea03444f08eae824304840e68d4915f22f42099ce7f1d5d048607f8071839a01c410680df01b603441bf84df00961cdc0f081fb00d6018c0fa84f1093e048415d82b5023211c423c8861042e181463181fd04cd048603881cd024235240038b85084e2f1a090c1cd00e23524008813b02822f12038c04b00e104662ba854b021b108c086410f88b2063a086c421006503fe00381cd0177012c0fa848b1d5d01c60e68d108023012c67780cb1502001c0e6801109821324757401180e2088c0084071809633bc0658a81039a1b7c0fa4011809633bc0658a81000e07342658eae800f012c39b81cd00c60df41b880ff003e043467780cb1502156c087825700e2) (ReplayFast.packedGroup 6 0x6e44b981590192368467741b982f232d40a881b902b21d4c6d38c8c82a315d4233412f894615fc283806f84b60f6c435858f09f500962a780ab004a2874345810900de12e42d9892311aa35a467b80db01ba256c11a8a6c80df28743458109011e0094055806f05ee31dc0f681eb15b6171467083c512fa3814660406f80de15ec50e868b0212023c055854f025e2b6c1a283c508fe334c1708dcb149904be50e868b0212023c012806902a237b42f080c3068a00cc115812e82a301a4134868b00de15ec012854f02d6278c0ed406f8af628743458109011e153c29d85391a5e01bc26580c30aba0d1c1a285e509ed04be6708cc080df01bc50e868b0212023c0558adb068a0f1423f812f1b963302097ca1d0d1604240478adb1076157405583c500de00940b18aef0b3d01be29c8d2f0a7a28743458109011e009405582f718ee07ac56d8ce10b8a0f144be8a7b198100960128a1d0d1604244128025083a1a2c40484a31422163c23f83eb08b6141c03784f1025e05440ac406f8156009420e8a1d0d16042456d83c503da07ac40484a308fe28441f5854f0a0e01bc6d3840f062e12ec3b885d4862f1a2c63b84cf062d01be23f868b07ae28740848a1107d613dc0a88c77065a01bc3028dac865b15dc6e58cc282a3175435281af0b3a1972012c809083a116c2a780ab0a0e0bdc034826910fa287434581090ed20fa42f084ad068e0d140128033065a13dc22d8a3d02a11da650e868b021202ac22d8507138a285444d816b0ed12026404841d812603140698aa90839202641d8a65143a0424345441d816e11fc1a3841c8f5322d44a8856d10121ea441b8b0b11b61ad421b894d0d8a0a2c29189eb161924b6115849c90132c2c46d880905da254414982e5029e2c4c33a892c96270bb45858d2911b52026404856f129923d61c98b669013202463f88f492771acc2bc8d5112752c2e5858950903b287408d8d7f0c3a2072585c8090b6e23d249dc62505ad202649d8b0b0bc62022588c1e304792c2e45a8b0b11b620dc2b98b0f851a10da585cb0b05922022586c56f059614a430f4b0b85f605cc49d4ae585f62b92584c0eb0fb92c1e2a784ad0afa152a0aec15d0866119a582c10507fa11f248dc91b1b3e2472580c3bf10dd293e0f88a4f15fb2bf47654af39bda2bca57ecafd1d92383c4374aff89a20e2257ec8651d92221257cc1b7093d2bd62ab8e3095e714142f08e590ba52bbe114822b1bda14642e24ae785160b8a2b1c5570ac52b96164877694ab0ad452a477785261ddc36d4a2998fe28a4638436b83c638ec1b58ce4861f18f4312862f061d2b7e48888e305de230256dc1ed03d600ca56bc559059d00060008db48ce314e42a386711cfd2b4e0758072958b214442682ef10d92ace0ca819102122742558c4eb1841014e02c8053118518162bb83510c090ace6ff8dd90d520cec0f0868f05652a962b98b6715661acc3628d510b2e10d47174a798b3a29e254ccc711592078456d4a798a9e29e254ac24503e12a3e1ef83ad0d352a060448b7684a3094414140ad81be02b253dc26d05c529e62828c688acb15642b24a759c8e1efa27ac3fd09e9158e275856294db25f463b40079aea001a534c22b03bd1da628388c2841b141c54e820d0976032c3b44a659c2e00cc0f684ca9137141c24781eb095912fe2ba845306590c96192886c8243369c09040b381661efa090c40d097e14141a3889b192502ce3f781290c1a02cc090879c945f35b45174a6189120b2a52fc69f012a184c1214a5589ca2b22523c4f103ad0586149816105c9235622d850511a90e5e22d839694870d141a58514945f3b4c0a6499990ce13cc60a47b789ce204a3d4c11f106d0efe08f881481830efc0608c8a8f3f0cf43d4474b945e1e7c0f387b682df0a4c17d816f1bc50e9e66983a68d571aac3a5467d8aa60b12262cdeb1bd20af426289990cf929062a9845f058928f62ec836307b128e619e891c826f04dc0a545858b0a0c62517c1e91a1d181614986048d1b376423644b78d1a1b1425b4a2b8d8a187431482d6938b02ac22d8a1d138a0642512c16705d1103e20780a0878f0f1c1e48025102d271608489c4942b370c4e28dd090fb28fc0828c87016d0fa6091887c806300c46c642d79afe0fa416b439583620e52509c22901c127be31f8d04929f27bc461481f8ada1a9a25bcd9f085612da0efc49303bd1e162ce87848edf031440f437d86fa1dba39dc5750e751d2e64a8b6b129d19c63a582c6873f0cf43384165955211641cf816493bf1674378478b85f6277c51146f185921bc236dc2930db60b92103c2070f1524d649a848093df013c4f741c18a8a14fc0e0496b92621cba14ac29305f6288c20f896a83bf0a540ef4a059c1a0102323c4590512191a259c4ed0965280e1a483430ba527de2768e6a93eb06c40704207953a081c31349ef930e02bc06582348eef2a743bb47498b3a1d22189ce4106260b8a4f4c4510891278e4be8445016d179e31885e704b527863fb83930fdd277e12486668cb3196456f49d789ce22124dfc4e51275093e273885880a3014412749bb909a139c46c499984f626624d4c743129525ae4b582e49333372472f84489317243c47d839311fd262604b870c82cb059407042c58ada0b124c3cebf04b105c622881708acb))) (q (q (ReplayFast.packedGroup 6 0x307c6eb84a0804f027461381b9024a0be458e803d0286009c5b881b9024a0be458e809d184e30ac19185b90b7e18fc2fc8157036a06b46178bf717da3354110817d075602ba0abc02716e204940c581570372000c09282f9013a068c1c383ed163a309c0be8bf7044e11bc617418b820e1c3a013c1571862007c0dc812505f202740d18387163a309c6158003004e2fdc0c08bed183e30cc0d6826f0449055e0dc812505f22c7404e8c2718560c8c00181a306e630a41f2815716e2175c1d885b9085618fc617839907de06d423441579856068c001837318520f9404e8c270372049417c8b1d007a016c045808d02ae05f40c48bf717da03ac1018227033216e4617864f07de06d40bac26101c1055e0278dc7024b000c0d18bbf024a0dcc2178c288287080c5fb4125977e000c0d1842d085e30bc61483ef06ea050c0a581250ffe185c0ab4143963a30ac04e8c27000605f40138b71031606240a587ff19b214842b3409d8006068c1b68c290016068c001836d185210ac61783ef0661000e04e8c27034606e40018371024f0be4614800b885e2efa001cc2d17ee03bc0058c2f013a309c02b8b1d0006050c5b881270bae05740a585c3036a18cc0ed8c2b07be08ca0a1c0ef037202bc1d583c318560f7c20386650b7a3b1c0a14003963a30b45fb800b185e0274613817d02ba000c5b8415d81de00dc2eb85bb0b7e35342fc809b14c6157c1d58270800705f458e800b185e30b40c48bed03323aac2fb85f50b7a344c101800302b9002e04e8c27185a068c0dc83e3001605f42168bbf05f22c740768bf7033e335442585f70bf610ac2de86331852175c763840706de2dc460383ab00a23a82005cbf700160d92093c12704961e62005c19f185a03bc1f1809d184e06e417c8b1d00b605d420383ab13822dc404280370bae07cc2dc830b0532002a0bac0ef0cca16f42eb8ec716e2050e6038cb5183d027661681b9013a30bc1f18bf7085a2efc17c8b1d1dba089c2e1817d0c660e5c34d409d97ee0cec0d181b9013a2efc0da82f907060fe4237409d985a03bc1d48397013a2fb408481b115c60b840ba409d813a157c5b88143163a04c4619884f0579027661683a9072e050c58e80ef14b629742fa85fb1a9a18cc217840718520f7c6198c2b183e13a46eb8237013a2dc4263870e8753066c616817d1d5617dc2fa8d211a9a20845b881890caa2fb20a1c19b185a03bc0dc803d03e60c2c6198143183d0e5e0dc83ab076602bc5b843639a7a1b4a14cc261050e307a0d1c299184e06e41cb87e306c630b40d1846708662c7476e85b90c7e31bc61583f5164a11ba1cbcc2f17ee0a6461381b9085630a42ec8c2b06460f9c1cb8b1d007a03ac6da86b10b7210cc31f851f073230b41d58416872f1f8c09d8365885a2efa14cc29918520d941b3c42b185d0d9614c8c29085e2efc0da846f07fa30ca1b1c4cd036a1d12158c50d18650a6602b8a5b14ba0f3c14c87051996122c498855712110a6602b8327069e0f3c22d872d00ae0f3c193834f004a0a644e58057079e0ac4245875d18650ac602b83cf064e0d3c2828a5b14ba24c425484c306cd0a6602b83cf064e0d3c1b18bed006617840128365183e0ac460381b9050a036c06f826904da0a644bc8c1d184a2bd416988751132078c4264365864e06e431d86cd06ca3a844294365850a037c137836486c7015c1e78327069e141404781090bc21cbc02b83cf064e0d3c282845b03120d8a1abc42d105e30ba1a5c42f069604ec5df434b885610bc6178dab177d0d060dc83eb08350c5e09d85ce848f3af46144233875e101a118c18117ed07ee024812c83e72b3410141b9848e06e45fb41e587be30aa0dcc1fb163a00dc11881b9185a080c2dd85bf0b8635342fc86330abe2fb40f98c2703ca0eac1d7823283cb06e461680e30192285c04d8407172e0f7c0f241f383f62c7401b82030b8618cc2dd8d4d037230b411880c9076620845478a1703e50b86615843307be27bc637427197da08ce7608c2a846330bc1198b71046230cc0dc8c2d07c6038c1388665080e0eac1d783b31856309c19486dc84e316f42eb425d8dba30ca125c18117d9091e5b8823381e6307a118cb1d03f703dc60f41f3972e079661581db82fa06045f681091a8506e607d8c1e8183121c055835708020302051c4eb0145064e2a7839682b738ec574861482b30794273815a82a3064c10c89d8825f2bb414e40dd89aa13641fd89f2814f029c1a583d8814714142ac854d0aea34c46d3848b0696290c2a5811903f61692037c1f31d4e1722010c2ef1549003e29f8d2f004a141c007883b1842129c1a38021196a1d4c0ac4021804201f436780cb0462096a010c57500420ea41fb84fa804301041c282a90bd1003e2bf85070042003c12284a3049605441ed400f8aee008413885750a8614fc29b85410a0e2c1c1a3890700de097c0078db909f501be1238158804314fc6978575004a141c037825d14620d0401089930082003c17682330b4101be2bf8507094601bc0128cb50a0e14fc69780dd014604bc0dc857f09460f440ed81590a8614dc3988cee83b716b405d84fa837315fc25183d1197e15d413d8882825f32d40a840dd8a0e14fc6978025025e32d406e81518b1e056206ec4a3196a037406480db0afe3a040bc86c302a2) (ReplayFast.packedGroup 6 0xc5cb8b1d007201cc61683e31b6a170c3198407075610ac6ef8c2880e706e402a850f06da015a035c427184d01761f68057885630a201fc05500062e5c01f80570652017458e81db0d2e0eac11b807300d601640fb834f09460e22039c003172e00fc02b805d163a076c1d58dde80d708dc04a81b9183e29bc11c405d80aa06e43c3805700aa0ca402e83ab04b901766168c2901d2000c5cb803f0136173431983e117ed015e0018b97007e30b461583af01d2026c2e6863307be101a02acc270093000c2138b968087000c5cb817f0086109c58e8049184d01361378c1e80930ca4026837b1a71010e0018b9703323aac6168427184e11ac21985a6804f257c614401380062e5c0da81b1177e2fdc5f6817f0629002e76e8dbb151d000e0138043184e004c5df8107000630b41cb8d59163a01cc02440038006004c5df8107004e356402b8b1c8007002c61483ed0006328c01386ae800716ec320800b1852010c6138027000606e41ba840d06e62c740578c310ad200f45b88055063e0cbc1af8c2b0762329419f4055801630a41b98c31003e000c2b4837500262efc0838043184e296c52e805d0a9214f42a38055180e1b4c255849710c901760058c2906ea2c740dc8027000610340578b7101ca0dcc618801f00b616fc2fc85b907da004c5df8bf70abe2fb46d185df09b609840358c2f00ba065c2228c2a80d7216c2ad871a80bb004c5df8003020e06b476680271b46002c614837306ea10343be84468027004c0058c2914b629742638c32802704c4013801317da01740fd8b1c80bb2fdc0218c27004e01ac027814b0b7e17e42af821f16e1015e01385d700931c3c5b8401380ae04c40058c29004e000c0dc84790026052c09440138092004a02bc08f026201740058c290086309c01381b907f206c4571821101c230ac2198261011604a45fb814b0336012403e8375185a0f7c0778e4c809f00f4101400b804e002c5b8842f03162efa005c00b0086309c0138d59009e2c7461580e507ca269425882b0809f009c6ac8b1d085630bc74c81568087009c0218c2900ae04b4083800a8087015c0dc832700862c741b8807b0276013a021c0431d7a30b2021c04316e20494001807307560ebc615809307e6320c61984010372307c13780e10f0a3382039c5d70b8618cc2df85f901ca009c20383e307be30bc6158ae302862fb2021c0270b8230b40ae8b1d01da010c33285bd1d8e01cc6038cb51d4207fc622415d80ae06e41b8807c824b0c9c01381b9020e04245df8bed00ba021c0d0812516e202bc2e08c2d024e0d5a021c0270b8230b40dc80af01da010a093c3c318560f7c1b8836f163a30c407680430cca19842de864f00e609841b188c8824b041c5df810917da0c9c092837106da2c746168231024d0496083804f86ae2efa013c02716e2057c0ae8c27009e30b45fb818917da06640be80ef037e17dc2de8edd163a17ec3198125034608846418407075a30aa092c15d184e013c616802716e22fdc0c48bed033205f407781bf0bee16f476e8b1d0bea344c0dc84331d860492110c3df1bbe30aa0afc15d184e013c616802716e22fdc0c48bed0332000c0be80ef037e17dc2de8edd163a17ec31985f51a260eac23c84d707c230a4619884f0ba2309460e82d302be10cc653404f82ba309c0138b7117ee06245f6819902fa013c58e803d03cb03ac0df882b0bed013e0138b71009e000c0dc81e507da0dd403d813b177e106452d8a5d079a11cc2168c2e83cb30a40138b71009e000c52d8a5d183e094c239836682bb009c5b88bf703122fb40cc817d02ba07940f9ccc71639079607581bf0bee16f40f28ec7180d079625e8c1e82bb009c5b88bf703122fb40cc817d185a03bc0df85f70bf616f4319815d163a3b1c0218c0700a2307a0aec15d03470d2c614415d837205743c38b1c82bb009c5b88bf703122fb40cc800302fa30b407781bf0bf618cc2fb85bd08b206e452e806b15a63b1c60382551b82010c0288ea106de25ba021c3ab07860794203402782fa009c6138043163a2fdc0d18c2d01ca175c0ae85bf185e17e415041a383462fb45fb8043163a023c072817d0bae16fc2fc81bf19aa06746178c2503ab124460f41a3812a000c22c814f0321049e0d0803703b6175c1d583af0b7230ac0bd8ec30866198c61940438086000c0138c27037211e40738126824b0be45df40e786e22112021c027184e0dec18b8bbf008630a419383568087009c61383170015009e07381b9004e2efc021812502af2fb42eb85bf0bf2050e2af8bf68087009c5df817d03722fdc02183ab07660ec46168c2b05f22c741138c2f088628b2021c0430372076c092c2f91639027624c8c32804f010c0be842f085a30a4617802717ee0c542fa8d4d01360eac1d88ccf1855009e021817d013a0eac04d80270b9502765f68003008605f404e83cb01350276098844f08b20ecc1d88c2d18560cbc64186ad03aa1312013c5f9062a2fda001c1b90346000c04e8c27004e04940be815707560f045b8804303b6050c58e40e781ce2fda0edc5d701ca259a0abc0030682009a092c027000606e409283c1015d04960928b1d0372068c001814386ea049a092cb710006009c1f581250006009c1f581b908360eac2d482370d0904965b881b908360eac2d482370472)) (q (ReplayFast.packedGroup 6 0x97a11cc0330a223b52119c8cf00ae2aac0a84231909a188c423422d8af2187c312828d054621340f18870844f364c18e41cd839a1caa112c4e509ce200a110c56b05c9087e0948631156508460f384e306b507fe6c1882483f70a4c189829483ef15e435e86251dc907ce1a681a083b715b41a6816e80ff05443eb8cbd0fae009c50387d303b61f44242812500fe05bc6af871c83b71f5c076c59909e2158456b8c8e80ff05bc3eb84e5004e1f4c503815080df078c06340278fd201bc3f5816f004e1ee415a84df0b361f6409281e306d631fc63887cd05da086451040278fd632f401384df00df0ad4564402782de1f643f5854d01da1f9c27284890a361a7c341861d0d26320427f838d043215640928d97035605fc176850700fe010401381e11af60a7457387cc804f141c610806f0a8a12d401340ed82de076c3ec87ed024a1fac0dc81e10a0e122c0768e170dae18e43e68e01021a29043f041db82fe239c0f3812482df1ecc0b781db0f5e1e7c0f98dff0f6107ce2ac849b0f5905be3d9816f0f4a04942a687ad08ae16643da856d03e60f543d182ef103a1e54187857883e71ed42b687ad0b32153409281db0f5e012406386a70f4632c421f86fd054506d66fd829c82df1ed43d981db036a0124092816f03ed06d63d981f30f2a12fc3d5816f036a1e8a0f9c12503b61ebc0f98049093a07de06387a283e7076c3d787b1090e15bc15984df0b361eca0f2c45907a5076e3d987ad0b32283c0d040a98a6602a201bc03703b5027661b809c814f116c05341d98aea0cb20eac05f150106c629c81b0834716740d141c18f1e00c20dfc10b1af906f624986d88373122c55841b58ae21052054c541015106c629881c0834703243b741a190a6066e42b8d230f4d003e2bd800e833330dc2ee8e0a832f047c37c825703c20cec5f2418d8d4e095c658833b1cda0a8a0c5c6a703c6363a0bfc903121a348c3f240a389122b6202bc8af197a05fc42180a300ae22ac27388971b4e22a2051c8b108da224428d81ab115e1a7c34e82ed0efe1a4c631829305c6086427f8a270146063202bc05709ca210a02bc8b11122334444a8a7302a20bb4149846d00ae0b8a0c4c76708d906166558a0d075a2b1a051c719090e122445480a3115505fe44e88af117211b43548687112e1f0c52381d71152137c776417b82a635fc71c861a82eb07a40ad415f88820a420aec83b14c9054646b88bf0f9e291c0a888d082af09dc292834c82a3235c44688bf03ae13bc424804d11a5050e0f3885c8277079c3d94125827604943e5413b8f82050c3e484f10f8604ec7524143997a1f2209dcad70ad1049e22b83d4824b15b43d087c5020f139c5644101823e095a077c9e1101503b670e84a881d30b8c173829b1d99039e24684ac81cb0344069851681b31fbc759879c81830bfc18d40af845a3812050cafd147501263a58048813b15ac171409b95fa306204cc58d0a6a0b8a03ec45b0a12030203dc56d0aa614aa039c60d10a901ae2a787d480c71044050406188b602ac0a882f680bb1a8c38440578432298202ac5531c5901360f3834d0a4e3452024c7bd0f8a078c3d74043808601244eb883e80930a0c0f88afd008628dc50d8c71018e00e410c89bb18fe0a4c17682e2808f1edc41a404383e22bf41418a37159100fe199868c80732144449834d11e5009e2e481d9189e2cac10a8c16801b007c04680911542003438a4013819609bc774400380062fda005c2df1c05000e0058c270006004c38b8c328027011c614400b8006010c01f8b71185a009c615800b122d000e0018b9700d6011c6148043007e2dc40098c2d033e009c615808b00062e5c0dc8371163a016c01c812702fa2702023c42b0025010e02a801300862efc21882468087010c6638b1d008e2fb404781ad00b6009c615801307ce067c04581b900ba05d45844047963a03ac0018b9700b6010c0138c2b00260f9c0cf808b086a168c2f6817b07fe17cc13081bd061625f460f403980720792021c003172e05f40c285c116e1004e0138c2b185e004c1f283df1852015c61640139866010c612819d185e009c615808b00062e5c0dc8049163a00e40758203008e16fc13285f90026018a024c003172e30bc61981b90086309402680610092099403181b5177e109c2178c2701ce30a2030cc2f00062e5c0308c2901ce01aa02bc003172e3a74035404d80062e5c0778c2d198e01aa024cc2f18660ff40218c25033a009c615808b00062e5c0dc8d990c9e35342f9804916e2023402b817f17da06c402680e080af06740138c2b01161f72024c19d00062e5c0c2803f136606f411b8c1f061617aa023c05b19c6080a021c003172e01ac02181f301d6000c5cb8039185e010c10185bb1a9a011c5b88185013208dc60f826d1319011e04681d4808730bc0dc803f16e2023404e403f80062e5c0c2803e804f009c5b88043008e015c0248c2707860dc4504405780f6015c617404380f630bc0138b71071a01cc0218c2c80f7009c5b8807b0786015203dc5db00a901ce58e80ed00e5010e1e083eb07460cbc02b402780062e5c5fb8185004e00fc617804317da110c235806a80872fdc0018b97030a00fc0808199084e010c61385f508d6344c06c4027871a01ec0018b97030a00fc215802680f72c7407280739856) (ReplayFast.packedGroup 6 0x27dc329857d0686153c24581c50bca14542768c2101f2369c2ad81bd1cb6132408c841f0226045c4988223074e382c05a804101fa21dc4438815160221ec0bd887081fb0cec07e8b9303c608c207ec1470c1900362768da70916153c2ad8abf046a06f472d80fd01f227dc32981c518420d0c20f800d099214542f281171262088c2118e0b173a02d41d3804118760efa07ec4ed091608d472d8c5102ea369c25880bb165a08ec1f881791c6e314c75d864d0b8603f404685d716f903f6276823518a212c40ba823b07e2369c0bc8e3718a63aec3248ca106920d0c24581bd157e153c26480fd0bc905e624581791cb508ee24584ed046a396c05d8388846b13b40ba83611886020428941c39ad60afa0bccead0f12310a0bac4ed18ad059608989310293052403240fd81fa044c08b8bd70ca22fc20b0ccbd09e504ee283800f140904be0f1898081f3158c2c18ea881df39cc06340d981b224cc4808a470ff1036649588a710be0d34292852710be079c09740c188da079c4a440b39842232c27b4089823e211a03dc3ef13e901ce06d82ff02c603040c78191196629dc17340658ffe00d6032802d006a03bc03d80d90c1a04a40598073019a03cc1d28b9880f700d43fb80650fde00b43ce8161101602243ef81250c1a01ec402850702f61f5c0bc8cb10cda0a7c214828b06760bec6f18a23095a192c54e8da30f3501ee01680650fde1e74405812502760e7a01ac80f08a215d4092880b01121f7c2ce881f0cfe00d41e980f9100900d603d814f006901ee016806501b21e74092880b0ade061a01ac80f08a2019404487df0b3a154c162845d13d2112c1d0847c805b019404487df0b3a116401a807b124600b43df8125101615bc6398579029e05ac31782db00fd01ee3fb806501de02243ef87ef10160f7422e86d10d92203a034c4590b3a06441ca8646806b01a408d880508b201943f7880b067a00d404a8191029e01ec3fb84290cd6319a03dc459006a02540c8880500ca1fbc19e80690236202c243812502d6203c03f828d00f500d603480651b86331440287ef067a046c044817d02c204940b2802d131e27440958b6916062dbc01a81e7038505963f780ef077210a2034c80b100a121c03287ef134e0254034833d00fe203c03287ef024a02243ef84590b3a154c74988b70cae10041dd406988b2063c0a789a7012a01943f7880b1a061fdc077833d13fe319a032c16101121f7c4058125046a01a43df8065100a12740ba406581121f7c0b082350b3a153c0c985050a7e12b41e3806480d3115c2ce80690a1231b40558d8b143a09f41448165142908d622b816101121f7c2ce81250c1a08ec3eb857714f2201412083d5025208d2120c80b04761f5c2bb80890fbe29e4092879d0ade29d437c423b8c1a36fc09242358276270a0fcc0ab134d05d60ba807e82c30584658817882c30784092816101121f7c17d8a231216199a0bcc81f101d05866bd807e820727ac27f40898112203a030c11b00c103e66cb87b281bf3864694408b8daa38b2044c5b70fae15b418586b31016318c33485790c7a0a4c71987a90ab60b3c18682ed02c1021e2728926810b1c3435487070b6a2a2a041c89f1032025c437404188da227c40c88a5111e2224437400b8082002c043808b010a020c3b286e7087a19ec2f880f88107010432f89db0082022c0448c790a02021c04589fd0ebd010606f87790082002c0bc808281f3277439240df8082002c0bc80df0eda020e22883b71b81010637a878c801701041ae800b0f2215b435440418016010412e87128083021c0428089008207e40b5808316b603e42e88b64810701040fc81030106029404f829708c61194114c0e1045238120fcc00b0ec207e413086768083002c020873483f3021c045843c8207002c3b9404180161c842b988110dd9002e081800b008101c62ac82cd0eed0106038804103b90766314836880e30104043808501121cf43bc81510e16090416c4041808201c422a8de50469037e045808913f101c63bc807101561d6c22f80de80e311540ec80a501561de40fc8235052e0cdc0388e00846b1de439e8087011602240a882d90c5a1a3c280876c83f31cf40418087089a112c211842108ba08e4304815083b3021c0458089008205ac39e876d0ef205442808acb05b1037e043874f0eda1de409c875a8083021c3bc86750eb5002e132823b0116021404485770aea1dec005899d03b226aa005c77b19ee15d42bb80ab03f2002c11a804101be0e920fcc77b03f2022c04489e514fa336c3508a8484cb16640458085011208ec3bd8d79133a29f467686a1192109760428089047d0906316835d047d040e65e810283b337340ec417982f21dea11dc3b71281040e08186e30f1a1c842b78087010a061a081c78d0e42040c11d878113aa1a6431786ed05f61cd211dc23b04ba1674043808b124616c43b0423b8e261e343808721010a02240f1823b0c22090211dc08b011227c2081c72104ba116404482650e6a15dc081806b0e021e0427381e70cb21e32081c2650e6a0974333859d010e022c04280890e261c040f1823b02061844145867305c63a5c1348761131a327421d42658dda18b4130c68f0112022c280878c84bb32f43b9425583e22e52129c3010d8d092e63186690b2638d44a942479b52)))) (q (q (ReplayFast.packedGroup 6 0x2a44156854f03e208dc0008a1f14ae013c2dc85bb19f6353466689b314e236744cf4029800225a200bc54f027a07fa009c0590002153c2c381f1006226bc1aa83c9048d002e544800180020022001c54f0a9a04ca000c001002e0244014808d15a22a82000c001006e0b2400180130a9e05842608ac08007000c00080130a9e0582001c00100261624298852d0b02014418c800306ee0dfc26e88ad005e2abc2158ab88007014425880010016032406680e30246000c4b682011475002e01b8051007e002c0008581063214c429685350a66052c4b9836109ea13741fb873b029a1bc408d823280a300041648036807f000401b858104da1972005c5890b0204dc37b40018b121604670800104d61bdc009800104d625f42a684df0b12153c29785810b0e358c27980430c16130411b86f314a2014439b8059007e0aa404c800a807f268c55a896d12ae2ab2005c54f0a9a069c2bc803f0c4a22cc6bd88d88003004c039897d0a9e153414182371ac613cc143860b0962038c76d8741016a0144000895912c225fc4bd8965033e017c1f1826301a900062a78d8300b600045358a83001626c202dca6714fe26b4005c1cb04c602fc2eb400187c6015c00081851321000602d819f0002002c34b899704c6266a000c17d023e35f44e389c9000207542dc40b580e60a0c1438edb0c16358c11b897d016a257452489950b521a5c0bf8056816b01cc1438edb0de501ce00984df04da153429a826905c6237c2a7803918fe26a4562803f03ce01cc2db88ba8027004c01bc54d00c9004e00980b5006d01ce2a7854d11b2223c0f3884c806f05e401b8179002616242a785310a5a15342998867143613646fb807307e20fdc1fe88ad088e07f43778a4b01761bfc39b407380e605e205ac0f701f60e22039c5810592028413f8253063100de1648abc8027004c2a7854d06c201ca009c17b006e004a023c54f0a9a011a009c01304fa038418185810cb9004e2a785310a5a15346eb8a53050a02d40098866806f153c2a680c9019a03dc07d80f304fe048c57e80b51492257450c899510ce0d7c01b8ddf01fe0ebc5224037932a175c2dd8d4d0b0e0eac1538037142e05f40c089c314020424382417b8a9e15340bc80f701f603cc76d817b1bbe0eac021819b046e260c2d489b482f715342a78043046e05ec0cdc54f0a9a063643084e7126d03fe2a7854d01fd061634b85a902ff0ecc080417b93062bc457585ef136905e60568ce10a9e14c4296854d01c2004c039c86700e504ae0f48ede8247153c56185d503e102862a7854d03e2028205ac54f0a9a293a039c50d15f501a62a6886680a3153c54a402795fa270a004c0270012348c15a805102fe07cc02b405180a2002427581d70fc501464828a550341008e2438184801b139c303400991320ad4004817b02fd002600488e3056a003456f8c7e801b008c47d890f001a23fc63d8910801b003441480510012248c2cf800d105201440b588c708ba019414b8123021d014643a80730012238c15a8579018e31fc6388625036a2302011c00d10520024471874d056a014446085790c3201a4012887518fe0bb4011811b1a5a01ce0f188568047116c0ca818f1a0602540b3823f048608640f0802315e501a60bf82b50012238c354868f00a2230463f82ed0526243c3b582e280a3244400688290012238c177881d031a21d2006c00d00d205fa006c051001a21d42838be906760402006c2b51212003437c4051856a078437c400991320024414811f056a36fc35488c106ba014443a88991446086458881a080d30ad40bd405180a205fc00488991052047c0ab885680a300244848051118215dc41482b500d6003c22880b50d52120c347890f131613f2028c899001220a415a8b0e8013242444c800911821674487891100e621d40958923001e262c034805105da2d9a028c00f0b3a248c0f2866700a204ea095c1a1051a05fc099860280e70dac42b40098b3a116403985770e9a0a4c51182fb1bc61bc4333816700120654095801b03f605e40f284f904922c140998afb102d06366d7885682f70d3442b417985c6068c509409b83e2026a029c48d1c2e141c56d803300a612ba0bac4f11d4905961c6850082b707a4199411985da0b5a07ec48906a503e60f58a68817f17f4102400f88ae003c03540b5856a226447d811f0d52095c30f818d0d1e16d429484df042e243a040c54f12d5002e0058b0880db002c3ee4041801601b200ac00b002900be1fe80be801b066c0f18898800f010424584ed001a3ab425385830ac600bc05d800709a2020405a82b71b22052205ac5830631001e10584ed0916001c6b7408184a23112017c4ed0916003401784a70b06158c2be8ead008207842a7855b19f213541b08d6b0a26274c04081d11d4221a4423883f02b62132017c48b09da0034756855b11e200bc15b8cf909aa0d846b5402f891613b400684a70082156c75682930b06158c161820903de06cc032400d89da185c2ad800d00820df42f4801f09da00bc24583430692145451984a5037a1dd42a78164805f0d84006801f09da156c2a7848b0c2e01041be85e906860d2428a8a3302ca1324017811103850106006801f09da122c2a7855b01f227dc32981c5068615f42f2804106e20594264820901ba077a020c00d003e) (q (ReplayFast.packedGroup 6 0x16dc06c400b90f6002c00180d9005208bc02a88e880530bb44978e4310f60044489829305c608640424011805224a400883470011002e497800b119900464978003005224a46f6802510f600442418547091a123c0cc88cd04360b2a008c011119a00bc0044011802200a44948505094e137c25681e10006009443d81dd0812074c52f851a802300a44948505094e137c25681e10006009443d845b00220774031851b0d3e184c121823d012a08641ec8e051bba171a008c8cd000600a449480250021002e00588a4805f00a44948505095a07844978003004a21ec6d380790f5100a62128003005203642b6887b02b62292014c07d125d004643d80ef1149000e0178831002203642b6800312261acc3348101086e14a449786b7156d000e06c856d005e20c4008800312521d640cb4011802200a469188a4805f0044009cd2300510046008802900261fcc01a80ed0011004e06c856d092a0494009816e805303642b689250d6a1a7c71081d70fe1009e0008126802f079c15d4011997a0042009c34d0fe500464528011119a0a344c284371061004617d892f114a20c414982e30432047c586400b86d62172001c831114a047c0ab885c800300040048011000616242a785310a5a16042a6800b0902004c1bb84f309ba1bcc05d8738802716242c0800b0902153c2a6818d002d002e00080090022000c2a7854d06fe0dd46fb886715c210bc4fd40018006002c00185310022002400983770a5a15342a780010b0e13cc26e80bb0c62097c15680a0802700042a7854d0052000c0098631002200042c3854f0a6214b426a80bb055a28ec12f80488027000c005c13f0015004600580030b0e004c2a781f1009626bc000824705ea00bc004801106ee1bac3724011802200bc001800b0b0e004c2a781f1009626bc000824705ea27ec2168af68023000c009854f001214b401785810b1211ec05d85310a9a137c008837509b200fc3d4401189be000c00585870026153c0f8804b135e073c2f38141000202ec00485310a5a15344338a1b09b20fec1b88011004e2874023811f1399004601780010b0e153c009800303e2012c4d782470b120f4400889a0805f000c00585870026153c0f8804b135e000412382f501e22b0c05d852d0a6a013a008c0130006012c00589af039e161c2a781f10bce05042c4818f0002091c0788d83158614d42998447147e038413d8010804f000c00980bb0a5a14c46ef84d88027004c0048003004e00bc1bb8371084e2b52017c01302361534017860d0ffe000c31889a6805f004c5c7811b0012002c00180010b12153c2c0854d0b0e04fc03b873915fa1bcc12f82590902103423d827500b62682013c02709be004c004800b000614c4296802f06f6017c26c82ad084e2b3c21789ec805f009c26f800900160e0400185890b02153475888b70de604fc39c4027802600240018371084e0004548401380061624009821f0b0e0004017825f0a9e1534013402f802618c400140138016000c00081411399000e0098003000200bc258803b006225a45388a571dd61ca467d8a58806300ec2c380010a9e004c01b81f10e22006c12d80311b0600bc2588003153625a45388a571dd60144551803d15221afc3818727152e02ac0aa812d0c9a27342e18d4e807b00f42588db50b7233ec666403b800600042a7803b03e2073c6ce8237135e016454d8969133e255c548403b800228d40098a5712d2000c775802f0962080201bc00112d228d41078a56805f00042a7854d005d004e000854f0a9a004c017c4f30053219c5514013802600040398aa280270004001800909be2bfc5534003800225a401780030026000451a8a91042a125c2a7854d10c9000e001836d000200a401b803b01d6287a02dc3ef00f6043c20d403b802600bc000854f0a9a2a4c51a82150076016c4db403f89c224da01bc001006e0ef454b4037800200dc3818a96806f153c3008013000215342c3825f006e1c1451a899f139a020c0958b00806f000454b85890a9e0ca466281948007000c017c013000228d40008969006e00045498009000200bc1bc8aa2805f00bc01b800900020e1c5488001064200fc107808c807f00ec258800100d216e43218cfb007e023652b807389822a9a034c0010406287a01fc1c719d100de00b854f0a9a0dcc27c402f80022a8c2a7854d09e5005e0008aa28027004c034803705da00bc00b800b0a9a153c43384b10a5a14d4163803f084e25d2034c02f0236005c2c4854f0a9a073450d811f032a011a01bc02f002e002c2a7854d006e01a443384b1007d01a6155897080a300041098968806f00bc08d8145006d00be00b854f0a9a219c01b8017003e137c004800b000214c4296806909aa014409e896913ce287c52b80eb042634d4546802f085a2a7a017c5890b0209ec0db86f7005d01a6000854f1d9e273202fc54f00d1016e2588866802f0024000801706e62a8a00bc00900520e1c004800b0002153c298852d0b02153456184f3002e016c1678add044e0c6c26e8301060600bc36f838e80b704c40a2854f1b0607c456180010b1214c429685350b02161c76789b91afa137412381cf18ee0fc407a841b08f6013e24c82c6802f002c000804f002e279a027c04f00a300044e6404f8a9a153c00584f3096200044f3803f8002) (ReplayFast.packedGroup 6 0x42c014850d0209013e2ce829b009d00f6088809b0a0e00b400780eb00220064017868903da002420980130b3a128c1b9837f010a0e14014803d009e06fc19c808f01ca0412027cc37013a088412286fa807b006404d850700120dfc01784df005a044400881091afa04a416488a0805f002400c84130136141c0168111001e00442ce8921005e00f4257889b0186137c29c804f129e0422027c56b15ca0c6201ec50712420d241bc83431382261c70b804f1186132404885d502da134a00cc09b0a0e028c00c82590432026c283802d0f520164244801b8ae22aea00cc0190136141c051802d0222004400787a90026322400d8859118a139402e401b80b203ac1c98ba3129e006c35d402f87a63234046402d813200ba00cc01905f6021a00cc1110136141c0518921007a003c008856b01c2006401689871bb6006c2a380b2805b026c28380a31242044401e80e101b615ac00c859d063608ac0598547017206b4016402f814200ba051c09b00d607840078013115a11e4050845d054601643d486210c361a3c63180a3123504460888009081611e2088c7a900b2122404d800f08ba0334184810d94822472084c09b001e004c286805901d62e8c1c9805d1189039e04d8011001e143400980e7020b03ac5c68ba7086a2e8a07fce791591026e0008867013603fc3d48013042201aa07fc07510d9026e009886715fa13cc04d81f1020a2664004896301fd0416279886715fa095207fccbd10ce03fc6eb8aa114a604141c540ff95fa306a07dc14f01c503e640f891c81d3319c05f4013802232f4306859d0de2004a070c0e10b3a0bf473380e8802700440048cbd0b3a18342ca801301f20b24008811b028e28bc2ef818281f3004465e808900262c0440c806f1045004e65e806b002632f4008811f103e20f2009c11f1962002465e80110112167407c81e10026000428386530f52139403a883c81f318346bd86f110450226044881281ef00040f3806b15f903d622f894281df22bc45d856d03522ada076c43308e103ae21983a481cf10cc0bb40038892000a071c44b0005037e226800281b30e6c00140d5873a000a066c463000503062328002817f05ac00140b58842000a055c4230005029e22a80028143114400140998aea000a048c09112ed014607c8050805b14fc016408d8aea04ea045c505014d021e06681a2810b226c106406b917601ac2b686a914361a8a035c8bb0e46021444f806b010e016401380f918f6000c08681ed038a0022043c7a900d622ec02c88470526021a035c08b0aea223c45d88af08a201ac046408b810a227c001888f117615b435486b90d1e19e4045408d8b6e224a045c8bb00b223d463382d318e9021645d88af010a29040014085801e224c2b687230d6a1a7c2a986c1058a0bbc22e888f02e238840ae40278916156c0134083995a01644478573108e05640428001113e14146388ac914c2078426f8d250f5101ee74182ef0a460b5203cc12f10a101a614d8a2480b705a4001405980b6221c73c805910721ad44a9846d00f210dc08081e10a520cec43480c10c9633fc3d484df096d016e02c846d00f2078c434405980b2254c02d88f711ba0bbc034405980b6016400188f71cf2037a02cc93f00b2237414989531cf210e202cc05b11ee254c73c82ef00b220e422c86b30af2354431282d708d901664a9805b11ee0bbc0a9805908d9016e03d88dd010620e44a9881f1962016a041c011127d01ee03282fb059205cc49f4079907239e437c404b8d4e1acc6588d51009501de24e8e25000101ce74480e080d3069c63f40638a0a0d14073406190f2000a013c5770526009a02fc2c9026a06c202dce8b08d9012617d8172805b151402440139dce2062008ccbd0bc600b2000c937002600040084013906a22cc08f801300be016c49b40018002017e0018a411295016e402800113be23ca000c94b000224da008c8f3002223cc44288b3129208bc46c836b10c9004602d88d90022252a02dc59d08b21e2c01840119292004448c805b18f6000a02dc8b308b21e0c1ee845d08c611942ea85530cce16441768a2a802736fc46c400180b60154176829310ca017c2ba82e319e608644a480870f52156c009869f0a3a100423c82cb0906000202fc5530115016e185874300b60c2c3a1830c80b718d4631828080b3047c31540518a0e0a4c0f5822b1c8a288c103404f8b16097a025cd7b1afe078403040018002057a024c0010ce1011e0008604807f000440b403d80020a9201dc001022100de00085fe806b0004543403180023262017c001192d00a60008472804f00042a5401d88a6000a008c00108b21674284802703f216cc055868b0e92007467b81f51185000e00880291146000c2ac800902ea015a014c0111082397434f80d9002715b435a40118022004c001401181b2076c0088029123d002e149800a805300240018a470fe1004606c856d0eb2035c001400b83c628a2001c8a5000624a40a188a50022244c001892901b215b42bc8625053a14a419e86bc80070364001800b005224bc72185070d6a1acc36286690fea1ea43ac8d248007002c00180291c861d8c0f581ed0aa61b0456482ed001207042e940298002233445289850016141c00186b30d4e031c6a88cb103c200a4474892508b2325c08c813a8053))) (q (q (ReplayFast.packedGroup 6 0x1542016c50709be3084692848300a6154456c8060800b00140178553005900be002889300de22f2002c005006200bc0258058800b00142b685790c3231fc17782370056213411681e30236090c04a8194800b08dc00280250a160164023802f00970a4c2b685790d6a1aa45648ab700c61b1434784df0802078471987c70f51011e11b8082800b00142db888e804b0094023804b00d5011e02c8025008e017c034888b0b6e21ca034c05906d6020a02fc85110da01ec41f4025804a01a402f80428083154c2c8846100823412034c047034e2b243d4804700d100960128001008e223c42681a70699012e2b9804a808f011c002402d80b215bc002804711ca1aa463d86c10d1e02fc703802c80c31174030407383b22392037c06f10a101a6272884c80cf141c2a280ab0c8a0caa028ccbd006d000e06f8e77000500de01b8e7900020144353867f00b2121c035871d10d9014601b800100b239e414984870d521acc3478c630aa6040a01bc06b0036016473c86b50d661a7c362866900a220f43fa87a91c4200da028ce790df204040f0833b0eb233fa01bc48b0aee141c00d855b0102009c0288351052634947568037022e044c67982e901ba0aa405d814880ab39e4354835d00b22c440448b0c809f1174071403f9176117433e4033823e208a015c033014e15c4359867300561b4402c4033814e15c42bc863d0b16001422d88c511ca203448e402b88b203d40534029805202fc002801b03ba011c033858b0b06013a014c01b000a0774554804700ce160c1498e0b015e11dc1604005852600a4174821905ca0bb46f180050ae200d463f85710d520d740344029829e00ac014801b00aa00c2014c16702c6053c0028571003600a40188577007e064c117859f017a36dc22e838d011600cc057851908f101a64498b1110a100fe0a7802b803615dc0ee803f00b2001401a88eb11ca00ac44f40638c7a18640314031806200ba033c0c902c63212027c04f08f500c601880470036142a031c8ed047900c62bb803f0061013e49a80ec808f160c00d8076806b006c0238877006a00142c18076806b006c01a8043009e006c023887700bf369c00440559992018a027c01b006a222c43987a91a120bb414982e5029e19d2023c293003600d4439888b00b20154176803d85ca053c47580be806b006c117402b852615c463f82ed05c6086443f800100561ea453080588057122c54c4005817e0012014c577005600fc0ee40058aee029c0028093018a033c06880d3005600a401f8358800b006c00285450a8e14e401a4005805e00f4053801b000a00a406f854903220b94174869115f203cc07889450036107c1768577007e010c22e84a909be0c940338c16800b00bc01e8577007e029c00d80050006282c0c8821d008e0ba402785110196035405840478dd232bc06a849f09a50016017803d014e006c2a480b505d21a4470583a3125a32bc0008191000a12b201ec0a70036033400180290a92036417486e9032100c600d8042805f077400dc02f05da006c05f814f0062004401e875111f100f6017801b05da38f405f402f85260b8c10c802f000216ac02c401b99e61a2c0188073005e00440db894505da00f400d853b0a8a1524174821901da017c27a82a9015a311200dc03100fa00bc0008059090e00f402380690432006a03ec4590439011e017807308ba0bb40008059090e0a4c02382e90f52086427f8ce70d2a28e433f827880e71a2c0188459031e046c039802f00020a4c17480590432121c27f86950cda10a2039c031060e0044015802f055e0c1423b847880bf016400087a90aaa092c699868114721aaa01ec03108b20644018801100561164052809f007a033402f80c100e5017e0188459002200ac052803d019a027c38f403d80c2000c05a8238806300f405f8de3007a029c2cf8031007a029c05f805f049a064202fc0bf12a900f601e868b005e000402c8475122900f6430802f0002139c01e807d00b100f64a1814f122a03d409c8058805f00bc01e8059004a01ac283810d072615bc76886b90d6632c433c866909fa31d4294821918ce0a740a781e105ce26f4313404f85d20b9c0db82dc805f00f40158577017e029c01783d30b3e03040668191013e08a201ec03d017e378a01ec0111212013c028803c809f009400889090a0e30f43d480591bc6053c07e8914807b0bec1a88a02805f029c05f802900c2000c0498545066a00f2016ce35000213fc24487a90a020e3424180bf014e00b406f8549016a02ac61b802f007b141c11c8adb04ce12b2017c0bf0a920ba417282730a760774348841f019a144c25980a8805b0594014c0bf014e038a00cc0011436010c099818d003200b40148e79049e0cf435982570ce6046c0878059029e03a2016c18d008626ec2b98001143604cc00c84590052093c19e857903ee189431781e7158a0b5a014c40d0d1632a447e80b6803300043db8a1b1cf21be424b8100801f026c0178019001e00242008507005a04440098059007a03fc0e0804f005214e4756833b085219bc336865b076a03e2027cc8d1bf100a608880190012104c07f809b0a0e00bc0f581ed0eea0214008800f0d12013c01680130052143402f80e7020a036c2ef81af1035017e040805f0251021604d8507005a003c0098543022a) (ReplayFast.packedGroup 5 0x8b2000c003001a003c0098007000a0144411884d0202055c0d3833b000234b40f0864a801b39e40028003001a012451182c9043201543df400d8006004c11640078ae60a342bc8625053e0014001801310650016001800d0022006c0d38019003a031c07b80650d660a344a182c90012016400387a90912001200ec003001a004400d88d68033000c0088860802b36fc46b400d801a00a4004400d801a01640d380030236004c3598d51002a0544001801306d6220200ac003107e213416d8d4500ca053c17682c90b0a063a006c1a7045900162b685530b5d000e02c8005000615bc41388930e7e15e4312885103163a2c4398037117900160018005001a005402c88bb111e39d436282ef0b2e1174077401580b215bc2bc862f0c4a39d43628019002a3a2c47040158ade15e4312811f05461aa434785f1003a0bbc1788733086e040408e828f161a14a402284fd0646140c00a85ed0c1e072429189dd034a0b1200ec6c10a4610da00cc059107a208c41682ef1c5e00845b38597029e00741c6804e801b00dc02c80031cea1a7c002851b09be002400c800d102620b46d38121137d003602c8e750d3e1b1400c851d0a36002426f8637000a003448e8755061a0c4417881bb0081006601b8042801b00dc00180590ade048415c81e10df222ba002c00d00b215bc63f800d00b2000c002881f0cda32c417982f10032008e01f80ee803315bc00186a90d1e39d431b856f156e101420183110032047c370806c803310a414f85290d6d00360068059000615bc45e8827006e21cc2bc861900f2224a006c003000a207c65885b7104e3a2c449400580b215bc41e85790c4a0014470800d11163a2c035400d8ade086c4c4400591f200dc4458097131208641498c7f05da0bac45d814f030d000e012800311f2247402c8e7918fe0bb400288e1052600f2002c00511160b44034886c800b00dc47088bb1b7e046c06381e10056069c35986730f2606540c780a5029e0164633805b000a00042f08c2109be0172002c00d10d9000e02c802f000a00d4012802b0006227c46282ef0ada24ea001c003000215b400c8022800700bc0028035004a00ac016889f118a1d5c43b8073004238bc177814f0006137c0d540038a0e019c0018db101bd00b62b6802b0d66318c6a8866900ea00b41778e1f0d8223d42cb838d0a46117407d8e2a805b007c2b686a90b6a15e4312863d006a05f4447873310e200b40f0829d0a520c4418684fd0a3a06741788391080a01b2017c005006a15b4012874710e6239445e86a90d6a1a3c3628893018e078402c80390a0e00b45068401001223bc23c865308ba)) (q (ReplayFast.packedGroup 4 0x1c005800100260014001856d020e200a000c00b000a251c0018001002e1a7c72e400b8026001400584b10006201c2b682251591001600280088017000402680028003000426f8188800f0074000400580320002001c00700460006009801110020004005800f03ba000a000c56d001e003428387fd1cea18dc00285b715920c3403f801f05da15dc1498cf300021b6c013802d004a045c01d400f801e00a4010400d82de0014092800d100215b41a680290ff500360028028800300040064005800a0032009c0130019002e00680130f76049411b800b02de04a400d89cf0315002e00a86fd1b1215bc092836b001601fa00ac02b02490036007800d002a008e26f8074801b00bc0048023001a24f400680070062013402b4031801a002400c893880470074011402f801e0052000c071000100b60dc8000800b001456b402b800a1e5a014cea50001009669880008047185c0004021800a1f6a00ec4ef0001006e0028282803313c400040158ace0002009c2cd0001004606b8000801f1564000400d8aca0002003c8630002348c0b74005997a0002001c5b700fd000601180070006001401980010029000e0018051001a0004440400d80b215bc0068001000a000c354835d001e02240f186ca801f34b40f18860801b08dc00380050066) (ReplayFast.packedGroup 0 0x12))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26310 : (runProg 6 (evenMask 217) (s26310,get4 s26310 0) p26310).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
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
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  intro h24 h28 h30 h42 h43 h44 h46 h54 h55 h56 h64 h80 h84 h90 h91 h94 h106 h107 h117 h120 h127
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u108 := (R u44 Z2242 44)
  have u48 := (R u44 (R u43 (R u42 Z2243 42) 43) 44)
  have u36 := (R u44 (R u43 (R u42 Z2244 42) 43) 44)
  have u60 := (R u44 (R u43 (R u42 Z2245 42) 43) 44)
  have u12 := (R u44 (R u43 (R u42 Z2246 42) 43) 44)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u41 := (R u57 (R u43 (R u42 Z2086 42) 43) 57)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have good : Claims4 f s26310 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4888 u12 12) u48 48) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z941 u27 27),Z6238,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2030,(R Z7469 u80 80),Z2030,Z2030⟩,Z3503⟩,⟨⟨(R Z192 u84 84),(R (R Z5296 u48 48) u60 60),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1229 u84 84),Z6476,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R Z2506 u80 80) u108 108),Z3775⟩,⟨⟨(R u1 Z392 1),(R (R Z5686 u36 36) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1584 91),Z6714,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R (R Z2743 u54 54) u55 55),(R (R Z4183 u60 60) u84 84)⟩,⟨⟨Z654,Z6020,Z654,Z654⟩,⟨(R Z1865 u108 108),Z7017,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u126 Z3200 126),(R Z4687 u60 60)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4975 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1044,(R (R Z6308 u24 24) u80 80),Z1044,Z1044⟩,⟨(R u121 Z2126 121),(R Z7586 u24 24),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3568⟩,⟨⟨Z288,(R (R Z5390 u48 48) u90 90),Z288,Z288⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z6524 u24 24),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2596,Z3828⟩,⟨⟨Z467,(R Z5818 u48 48),Z467,Z467⟩,⟨(R u1 Z1663 1),(R Z6817 u55 55),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u57 Z2939 57),(R (R Z4307 u60 60) u90 90)⟩,⟨⟨(R u7 Z716 7),(R Z6060 u24 24),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1919,Z7156,Z1919,Z1919⟩,Z3317,(R (R (R Z4752 u12 12) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5080 u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1101 u30 30) u54 54),Z6374,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2334,Z7673,Z2334,Z2334⟩,Z3633⟩,⟨⟨(R u7 Z316 7),(R (R Z5530 u36 36) u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u91 Z1390 91),(R (R Z6566 u28 28) u55 55),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2646,Z3880⟩,⟨⟨Z586,(R (R (R Z5849 u48 48) u117 117) u127 127),Z586,Z586⟩,⟨Z1739,(R Z6890 u24 24),Z1739,Z1739⟩,(R u121 Z2959 121),Z4450⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R Z6112 u80 80),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1954,Z7231,Z1954,Z1954⟩,Z3357,(R (R (R Z4787 u12 12) u36 36) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5176 u48 48) u60 60) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,Z6420,Z1129,Z1129⟩,(R u43 Z2418 43),Z3689⟩,⟨⟨(R u71 Z333 71),(R (R Z5586 u60 60) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1490,Z6646,Z1490,Z1490⟩,(R u56 Z2667 56),(R Z4113 u60 60)⟩,⟨⟨Z625,Z5978,Z625,Z625⟩,⟨Z1797,Z6926,Z1797,Z1797⟩,(R Z3118 u108 108),(R Z4643 u60 60)⟩,⟨⟨Z864,Z6180,Z864,Z864⟩,⟨(R u7 Z1984 7),Z7278,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3427,(R (R Z4841 u12 12) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4896 u12 12) u60 60),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z958 91),(R Z6252 u24 24),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z2058,(R Z7500 u55 55),Z2058,Z2058⟩,Z3519⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5309 u117 117) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z6494 u24 24) u28 28),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u57 Z2518 57),Z3782⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5691 u36 36) u48 48) u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1603 u127 127),Z6758,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u126 Z2818 126),Z4211⟩,⟨⟨Z683,Z6031,Z683,Z683⟩,⟨(R Z1869 u108 108),(R Z7058 u28 28),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u126 Z3205 126),(R Z4708 u127 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5000 u36 36) u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1051,(R Z6328 u80 80),Z1051,Z1051⟩,⟨(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),(R Z7590 u28 28),(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58)⟩,Z3591⟩,⟨⟨Z292,(R (R Z5397 u48 48) u90 90),Z292,Z292⟩,⟨(R u91 Z1372 91),(R (R Z6532 u24 24) u55 55),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2608,Z3840⟩,⟨⟨(R (R Z489 u90 90) u106 106),(R Z5826 u60 60),(R (R Z489 u90 90) u106 106),(R (R Z489 u90 90) u106 106)⟩,⟨(R u65 Z1692 65),(R Z6837 u24 24),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z2946 57),Z4390⟩,⟨⟨(R u7 Z723 7),Z6076,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1923 u117 117),(R Z7173 u80 80),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3322,(R (R Z4757 u12 12) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5108 u48 48) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1106,Z6382,Z1106,Z1106⟩,⟨Z2344,(R Z7713 u24 24),Z2344,Z2344⟩,Z3647⟩,⟨⟨(R u71 Z320 71),Z5561,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u91 Z1426 91),Z6584,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2652,Z3885⟩,⟨⟨(R Z596 u108 108),(R (R Z5858 u60 60) u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1754,Z6894,Z1754,Z1754⟩,(R u121 Z2963 121),(R Z4466 u127 127)⟩,⟨⟨(R u1 Z817 1),Z6122,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1963,(R Z7242 u24 24),Z1963,Z1963⟩,Z3375,(R (R (R Z4797 u12 12) u60 60) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5188 u60 60) u84 84) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1158 71),Z6432,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2449 u107 107),Z3696⟩,⟨⟨(R u7 Z338 7),(R Z5630 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1498 u94 94),Z6664,(R Z1498 u94 94),(R Z1498 u94 94)⟩,(R (R Z2690 u36 36) u60 60),(R Z4123 u84 84)⟩,⟨⟨Z632,(R Z5986 u24 24),Z632,Z632⟩,⟨(R Z1816 u107 107),(R Z6938 u80 80),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R Z3123 u108 108),(R Z4656 u48 48)⟩,⟨⟨Z882,(R Z6192 u24 24),Z882,Z882⟩,⟨(R u7 Z1995 7),(R Z7300 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3443,(R (R (R Z4845 u12 12) u36 36) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4910 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z974,Z6272,Z974,Z974⟩,⟨Z2071,(R Z7515 u24 24),Z2071,Z2071⟩,Z3527⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5345 u48 48) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1245 57),(R Z6502 u24 24),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u121 Z2547 121),Z3801⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5707 u36 36) u60 60) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),Z6794,(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u24 24) u28 28) u30 30) u64 64)⟩,(R (R Z2874 u117 117) u120 120),(R Z4239 u117 117)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z6042 u80 80),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1874,(R Z7075 u80 80),Z1874,Z1874⟩,(R (R Z3232 u55 55) u64 64),(R (R Z4731 u60 60) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5034 u60 60),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1073 u117 117),Z6352,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u43 Z2207 43),(R Z7595 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3610⟩,⟨⟨Z296,(R (R (R Z5402 u48 48) u90 90) u127 127),Z296,Z296⟩,⟨(R u91 Z1377 91),(R Z6544 u28 28),(R u91 Z1377 91),(R u91 Z1377 91)⟩,Z2613,Z3868⟩,⟨⟨Z493,(R (R Z5834 u117 117) u127 127),Z493,Z493⟩,⟨(R u65 Z1700 65),(R Z6882 u55 55),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2951 121),(R Z4408 u117 117)⟩,⟨⟨(R u71 Z746 71),Z6090,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1931,Z7181,Z1931,Z1931⟩,Z3326,(R (R (R Z4764 u12 12) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5125 u60 60) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1115,(R Z6398 u55 55),Z1115,Z1115⟩,⟨(R u126 Z2377 126),(R Z7752 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3663⟩,⟨⟨(R u71 Z325 71),(R Z5566 u48 48),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1447,Z6604,Z1447,Z1447⟩,Z2658,(R (R Z3988 u12 12) u90 90)⟩,⟨⟨Z606,(R (R Z5868 u60 60) u127 127),Z606,Z606⟩,⟨Z1761,Z6899,Z1761,Z1761⟩,(R u57 Z3029 57),Z4531⟩,⟨⟨(R u65 Z845 65),(R Z6128 u24 24),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1971,(R (R Z7247 u24 24) u55 55),Z1971,Z1971⟩,Z3384,(R Z4820 u12 12)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5233 u60 60),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u71 Z1167 71),(R Z6450 u24 24),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2453 u107 107) u127 127),Z3713⟩,⟨⟨(R u71 Z361 71),(R (R Z5637 u48 48) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1562,Z6682,Z1562,Z1562⟩,Z2706,(R Z4138 u84 84)⟩,⟨⟨Z644,Z5994,Z644,Z644⟩,⟨Z1848,(R Z6961 u28 28),Z1848,Z1848⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4666 u48 48) u60 60)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6208,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2013 71),(R Z7360 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3458,(R (R Z4876 u12 12) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4950 u60 60) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R Z6294 u80 80),Z1023,Z1023⟩,⟨(R Z2079 u120 120),(R Z7529 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3534⟩,⟨⟨Z268,(R (R (R Z5361 u36 36) u60 60) u90 90),Z268,Z268⟩,⟨(R u121 Z1279 121),(R Z6512 u24 24),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2581 u54 54) u58 58),Z3809⟩,⟨⟨Z436,(R Z5741 u60 60),Z436,Z436⟩,⟨(R (R Z1655 u80 80) u94 94),(R Z6805 u55 55),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R (R Z4288 u48 48) u90 90)⟩,⟨⟨(R u7 Z707 7),Z6052,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1893,(R Z7122 u24 24),Z1893,Z1893⟩,(R u126 Z3302 126),(R (R Z4744 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5052 u60 60) u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R Z6360 u24 24),Z1082,Z1082⟩,⟨(R (R Z2318 u41 41) u46 46),(R Z7641 u24 24),(R (R Z2318 u41 41) u46 46),(R (R Z2318 u41 41) u46 46)⟩,Z3616⟩,⟨⟨(R u7 Z309 7),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u91 Z1386 91),(R Z6558 u28 28),(R u91 Z1386 91),(R u91 Z1386 91)⟩,Z2640,Z3876⟩,⟨⟨(R Z541 u107 107),(R (R Z5842 u48 48) u127 127),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1706,(R Z6886 u80 80),Z1706,Z1706⟩,(R u121 Z2955 121),(R Z4420 u127 127)⟩,⟨⟨(R Z754 u80 80),Z6104,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z7193 u80 80),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3351,(R (R Z4772 u12 12) u36 36)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5146 u60 60) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1124 u94 94),(R Z6408 u24 24),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u126 Z2390 126),Z7780,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3674⟩,⟨⟨(R u71 Z329 71),(R Z5575 u60 60),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1471 u30 30),Z6632,(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2663,(R (R Z4022 u12 12) u48 48)⟩,⟨⟨Z618,(R Z5970 u80 80),Z618,Z618⟩,⟨Z1765,Z6912,Z1765,Z1765⟩,(R u121 (R u91 Z3048 91) 121),(R Z4622 u48 48)⟩,⟨⟨(R u65 Z853 65),(R Z6168 u55 55),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1975,Z7258,Z1975,Z1975⟩,Z3390,(R (R Z4826 u12 12) u36 36)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z5288 u117 117),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1174 71),Z6464,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2502 u80 80) u108 108),Z3739⟩,⟨⟨(R u71 Z367 71),(R (R Z5652 u60 60) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1579 u27 27),(R Z6708 u55 55),(R Z1579 u27 27),(R Z1579 u27 27)⟩,(R (R Z2718 u84 84) u120 120),(R Z4172 u84 84)⟩,⟨⟨Z650,Z6008,Z650,Z650⟩,⟨Z1856,(R Z6987 u24 24),Z1856,Z1856⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) 62) u64 64),(R (R Z4671 u48 48) u127 127)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6224,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R (R Z7433 u55 55) u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3472,(R (R Z4882 u12 12) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4889 u12 12),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z942 u27 27),Z6240,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u56 Z2033 56),(R Z7472 u80 80),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3505⟩,⟨⟨Z194,(R (R Z5297 u48 48) u127 127),Z194,Z194⟩,⟨(R (R Z1230 u84 84) u120 120),Z6482,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2507,Z3776⟩,⟨⟨(R u1 Z398 1),(R (R Z5687 u36 36) u48 48),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1585 91),Z6723,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R Z2744 u54 54),(R (R Z4184 u60 60) u84 84)⟩,⟨⟨Z657,Z6022,Z657,Z657⟩,⟨(R Z1866 u108 108),Z7020,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u126 Z3201 126),(R Z4688 u60 60)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4977 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1046,(R (R Z6312 u28 28) u80 80),Z1046,Z1046⟩,⟨(R u121 Z2128 121),(R (R Z7587 u24 24) u55 55),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3569⟩,⟨⟨Z289,(R Z5391 u90 90),Z289,Z289⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z6526 u24 24),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,Z2602,Z3829⟩,⟨⟨Z477,(R (R Z5819 u48 48) u117 117),Z477,Z477⟩,⟨(R u1 Z1666 1),(R Z6828 u55 55),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2941 57),(R (R Z4308 u60 60) u90 90)⟩,⟨⟨(R u7 Z719 7),(R Z6062 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1920 u117 117),(R Z7162 u55 55),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3318,(R (R Z4754 u12 12) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5081 u48 48) u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1102 u24 24) u30 30) u54 54),Z6376,(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,⟨Z2336,(R (R Z7695 u24 24) u28 28),Z2336,Z2336⟩,Z3642⟩,⟨⟨(R u7 Z317 7),(R Z5538 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u91 Z1391 91),(R (R Z6568 u28 28) u55 55),(R u91 Z1391 91),(R u91 Z1391 91)⟩,Z2647,Z3881⟩,⟨⟨(R Z593 u80 80),(R (R (R Z5852 u48 48) u60 60) u127 127),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1741,(R Z6891 u28 28),Z1741,Z1741⟩,(R u121 Z2960 121),Z4452⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z6114,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1957,Z7233,Z1957,Z1957⟩,Z3359,(R (R (R Z4792 u12 12) u48 48) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5177 u48 48) u84 84) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),Z6424,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2429,Z3690⟩,⟨⟨Z334,(R (R Z5596 u36 36) u60 60),Z334,Z334⟩,⟨(R Z1495 u94 94),Z6648,(R Z1495 u94 94),(R Z1495 u94 94)⟩,Z2670,(R Z4115 u60 60)⟩,⟨⟨Z628,Z5980,Z628,Z628⟩,⟨(R Z1813 u107 107),Z6927,(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3119,(R Z4644 u60 60)⟩,⟨⟨Z875,Z6184,Z875,Z875⟩,⟨(R u7 Z1986 7),Z7280,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3428,(R (R (R Z4842 u12 12) u36 36) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4899 u12 12) u60 60) u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u91 Z961 91),(R Z6256 u28 28),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2061,(R Z7501 u24 24),Z2061,Z2061⟩,Z3521⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5312 u60 60) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,(R (R Z6496 u24 24) u28 28),Z1235,Z1235⟩,(R u121 Z2535 121),Z3783⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5692 u36 36) u48 48) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1606,Z6759,Z1606,Z1606⟩,(R (R Z2821 u117 117) u120 120),(R Z4227 u48 48)⟩,⟨⟨Z696,Z6032,Z696,Z696⟩,⟨(R Z1870 u108 108),Z7061,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u126 Z3207 126),(R (R Z4714 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5005 u48 48),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1054,(R Z6332 u80 80),Z1054,Z1054⟩,⟨(R u44 (R u43 Z2194 43) 44),(R Z7591 u28 28),(R u44 (R u43 Z2194 43) 44),(R u44 (R u43 Z2194 43) 44)⟩,Z3593⟩,⟨⟨Z293,(R (R Z5398 u48 48) u90 90),Z293,Z293⟩,⟨(R u91 Z1373 91),(R Z6536 u28 28),(R u91 Z1373 91),(R u91 Z1373 91)⟩,Z2610,Z3854⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R Z5827 u127 127),(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,⟨(R u65 Z1694 65),(R (R Z6838 u24 24) u55 55),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R u57 (R Z2948 u41 41) 57) u58 58),Z4392⟩,⟨⟨(R u7 Z725 7),Z6080,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1924,(R Z7177 u24 24),Z1924,Z1924⟩,Z3323,(R (R Z4760 u12 12) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5111 u84 84) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z6390,Z1108,Z1108⟩,⟨Z2345,(R Z7716 u24 24),Z2345,Z2345⟩,Z3649⟩,⟨⟨(R u71 Z321 71),(R Z5562 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u91 Z1427 91),Z6592,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2655,Z3886⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R (R Z5862 u60 60) u127 127),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨Z1757,Z6895,Z1757,Z1757⟩,(R u121 Z2964 121),(R (R Z4506 u36 36) u60 60)⟩,⟨⟨(R u1 Z823 1),Z6124,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1965,(R Z7243 u24 24),Z1965,Z1965⟩,Z3376,(R (R (R Z4798 u12 12) u90 90) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5189 u84 84) u117 117) u127 127),Z141,Z141⟩,⟨(R u71 Z1161 71),Z6438,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2450 u107 107) u127 127),Z3707⟩,⟨⟨(R u7 Z339 7),(R Z5632 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1499,Z6666,Z1499,Z1499⟩,Z2694,(R Z4124 u84 84)⟩,⟨⟨Z635,(R Z5988 u24 24),Z635,Z635⟩,⟨(R Z1817 u107 107),(R Z6939 u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3124,(R (R Z4658 u48 48) u117 117)⟩,⟨⟨Z897,Z6200,Z897,Z897⟩,⟨(R u71 Z2007 71),(R Z7309 u24 24),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3445,(R (R (R Z4847 u12 12) u36 36) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4919 u60 60) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z980,Z6276,Z980,Z980⟩,⟨Z2074,(R Z7516 u24 24),Z2074,Z2074⟩,Z3528⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5350 u60 60) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6506 u24 24),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u121 Z2548 121),Z3803⟩,⟨⟨(R u65 Z428 65),(R Z5730 u60 60),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1637,(R Z6795 u24 24),Z1637,Z1637⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4247 u60 60)⟩,⟨⟨(R Z703 u94 94),(R Z6044 u80 80),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1879,(R Z7085 u28 28),Z1879,Z1879⟩,(R (R Z3233 u55 55) u64 64),(R (R Z4732 u60 60) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5040 u48 48) u60 60),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1074 u117 117),Z6356,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2295,(R (R Z7596 u28 28) u55 55),Z2295,Z2295⟩,Z3613⟩,⟨⟨Z297,(R (R Z5406 u60 60) u90 90),Z297,Z297⟩,⟨(R u91 Z1379 91),(R Z6548 u28 28),(R u91 Z1379 91),(R u91 Z1379 91)⟩,Z2623,Z3873⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R Z5837 u60 60) u127 127),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u65 Z1701 65),(R Z6883 u55 55),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2952 121),(R Z4413 u60 60)⟩,⟨⟨(R u71 Z748 71),Z6092,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1937,Z7183,Z1937,Z1937⟩,Z3328,(R (R (R Z4766 u12 12) u60 60) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5131 u36 36) u48 48) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1118,(R Z6400 u55 55),Z1118,Z1118⟩,⟨(R u126 Z2382 126),(R Z7757 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3665⟩,⟨⟨(R u71 Z326 71),(R Z5567 u48 48),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1461,Z6612,Z1461,Z1461⟩,Z2660,(R Z3996 u12 12)⟩,⟨⟨Z609,(R (R (R Z5871 u60 60) u117 117) u127 127),Z609,Z609⟩,⟨(R Z1762 u106 106),(R Z6900 u55 55),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u57 (R u43 Z3030 43) 57),(R Z4539 u117 117)⟩,⟨⟨(R u65 Z847 65),Z6136,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1972,(R Z7251 u28 28),Z1972,Z1972⟩,Z3385,(R Z4821 u12 12)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5245 u60 60),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u71 Z1169 71),(R Z6452 u24 24),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2482,Z3733⟩,⟨⟨(R u71 Z363 71),(R Z5641 u60 60),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1563,Z6684,Z1563,Z1563⟩,(R (R Z2714 u84 84) u120 120),(R Z4140 u84 84)⟩,⟨⟨Z646,Z5996,Z646,Z646⟩,⟨Z1850,Z6976,Z1850,Z1850⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4667 u48 48) u60 60)⟩,⟨⟨(R Z913 u84 84),Z6212,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2016 71),Z7381,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3469,(R Z4877 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4967 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1032,(R Z6300 u80 80),Z1032,Z1032⟩,⟨(R Z2080 u120 120),(R Z7566 u55 55),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3563⟩,⟨⟨Z269,(R (R (R Z5362 u36 36) u90 90) u127 127),Z269,Z269⟩,⟨(R u121 Z1280 121),(R Z6514 u24 24),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2582 u54 54) u58 58),Z3823⟩,⟨⟨Z440,(R Z5745 u60 60),Z440,Z440⟩,⟨(R (R Z1656 u80 80) u94 94),(R Z6807 u24 24),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R (R u56 (R (R (R Z2900 u24 24) u54 54) u55 55) 56) u64 64),(R Z4291 u90 90)⟩,⟨⟨(R u7 Z710 7),Z6054,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1899,(R Z7126 u24 24),Z1899,Z1899⟩,(R u126 Z3303 126),(R (R Z4747 u12 12) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5053 u117 117) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1097 u24 24) u30 30),(R Z6362 u28 28),(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R Z2319 u46 46),(R Z7650 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3617⟩,⟨⟨(R u7 Z312 7),(R (R (R Z5417 u60 60) u90 90) u127 127),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u91 Z1387 91),(R Z6560 u28 28),(R u91 Z1387 91),(R u91 Z1387 91)⟩,Z2643,Z3877⟩,⟨⟨Z574,(R (R Z5845 u48 48) u60 60),Z574,Z574⟩,⟨Z1712,Z6887,Z1712,Z1712⟩,(R u121 Z2956 121),(R Z4422 u36 36)⟩,⟨⟨Z772,Z6107,Z772,Z772⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7197 u80 80),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3352,(R (R Z4777 u12 12) u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5168 u84 84) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u94 94),(R Z6410 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u126 Z2394 126),Z7782,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3675⟩,⟨⟨(R u71 Z330 71),(R Z5579 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1472 u30 30),Z6636,(R Z1472 u30 30),(R Z1472 u30 30)⟩,Z2664,(R (R Z4042 u12 12) u60 60)⟩,⟨⟨Z620,(R Z5972 u80 80),Z620,Z620⟩,⟨(R Z1788 u36 36),Z6920,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u121 (R u91 Z3059 91) 121),(R Z4623 u48 48)⟩,⟨⟨(R u65 Z854 65),Z6172,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1976,Z7260,Z1976,Z1976⟩,Z3422,(R (R Z4831 u12 12) u48 48)⟩⟩,⟨⟨⟨Z189,(R Z5290 u60 60),Z189,Z189⟩,⟨(R u71 Z1175 71),Z6468,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R Z2503 u80 80) u108 108),Z3741⟩,⟨⟨(R u71 Z370 71),(R (R Z5661 u36 36) u60 60),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u91 Z1580 91),(R Z6710 u55 55),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2738,(R (R Z4175 u84 84) u117 117)⟩,⟨⟨Z651,Z6010,Z651,Z651⟩,⟨Z1857,(R Z6990 u24 24),Z1857,Z1857⟩,(R u126 Z3195 126),(R Z4679 u117 117)⟩,⟨⟨Z917,Z6226,Z917,Z917⟩,⟨(R u71 Z2022 71),(R (R Z7437 u24 24) u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3475,(R (R Z4883 u12 12) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4892 u12 12) u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z943 u27 27),Z6244,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u56 Z2046 56),(R Z7490 u24 24),(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3508⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5301 u60 60),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6484,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u57 Z2509 57),Z3778⟩,⟨⟨(R u1 Z404 1),(R (R Z5688 u36 36) u48 48),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1590 91),Z6748,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u126 Z2815 126),(R (R Z4188 u84 84) u127 127)⟩,⟨⟨Z663,(R Z6028 u55 55),Z663,Z663⟩,⟨Z1867,(R Z7042 u24 24),Z1867,Z1867⟩,(R u126 Z3202 126),(R Z4692 u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4987 u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1047,(R Z6316 u80 80),Z1047,Z1047⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z7588 u28 28),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3570⟩,⟨⟨Z290,(R (R Z5395 u60 60) u90 90),Z290,Z290⟩,⟨(R u91 Z1369 91),(R Z6528 u24 24),(R u91 Z1369 91),(R u91 Z1369 91)⟩,Z2605,Z3830⟩,⟨⟨(R Z487 u90 90),(R (R Z5821 u48 48) u60 60),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u1 Z1672 1),(R (R Z6829 u24 24) u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2942 57),(R (R Z4311 u90 90) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z6064 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1921 u117 117),(R Z7166 u55 55),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3319,(R (R Z4755 u12 12) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5084 u84 84) u90 90) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1103,Z6378,Z1103,Z1103⟩,⟨Z2339,(R (R (R Z7696 u24 24) u28 28) u55 55),Z2339,Z2339⟩,Z3644⟩,⟨⟨(R u71 Z318 71),(R Z5540 u60 60),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u91 Z1392 91),Z6576,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2649,Z3882⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z5855 u60 60),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨Z1744,Z6892,Z1744,Z1744⟩,(R u121 Z2961 121),(R Z4462 u60 60)⟩,⟨⟨Z811,Z6116,Z811,Z811⟩,⟨Z1961,(R (R Z7238 u24 24) u28 28),Z1961,Z1961⟩,Z3372,(R (R Z4793 u12 12) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5181 u60 60) u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),Z6428,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2431,Z3691⟩,⟨⟨(R u7 Z335 7),(R Z5606 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1496 u94 94),(R Z6652 u55 55),(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R u56 Z2673 56),(R Z4116 u60 60)⟩,⟨⟨Z629,Z5982,Z629,Z629⟩,⟨Z1814,(R Z6931 u55 55),Z1814,Z1814⟩,(R Z3120 u108 108),(R Z4647 u127 127)⟩,⟨⟨Z877,Z6188,Z877,Z877⟩,⟨(R u7 Z1990 7),(R (R Z7297 u28 28) u80 80),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3430,(R (R Z4843 u12 12) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4900 u12 12) u117 117) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z966 u84 84),Z6260,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2067,(R (R Z7512 u24 24) u28 28),Z2067,Z2067⟩,Z3522⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5333 u48 48) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1242 57),(R Z6498 u24 24),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u121 Z2541 121),Z3786⟩,⟨⟨(R u65 Z422 65),(R (R Z5696 u36 36) u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z6761,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),Z4231⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z6036,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1871,(R Z7067 u55 55),Z1871,Z1871⟩,(R u126 (R Z3210 u94 94) 126),(R (R Z4715 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5010 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1060,(R Z6340 u80 80),Z1060,Z1060⟩,⟨(R u44 (R u43 Z2196 43) 44),(R Z7592 u28 28),(R u44 (R u43 Z2196 43) 44),(R u44 (R u43 Z2196 43) 44)⟩,Z3594⟩,⟨⟨Z294,(R (R (R Z5399 u48 48) u90 90) u117 117),Z294,Z294⟩,⟨(R u91 Z1375 91),(R Z6538 u28 28),(R u91 Z1375 91),(R u91 Z1375 91)⟩,Z2611,Z3861⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5830 u60 60),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u65 Z1695 65),(R Z6846 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2949 121),Z4400⟩,⟨⟨(R u71 Z742 71),Z6082,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1925,(R Z7178 u28 28),Z1925,Z1925⟩,Z3324,(R (R (R Z4761 u12 12) u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5113 u60 60) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1112,Z6392,Z1112,Z1112⟩,⟨Z2346,(R (R Z7717 u24 24) u55 55),Z2346,Z2346⟩,Z3651⟩,⟨⟨(R u71 Z322 71),(R Z5564 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u91 Z1430 91),(R Z6600 u55 55),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2656,(R Z3976 u12 12)⟩,⟨⟨(R (R Z598 u80 80) u108 108),(R (R Z5864 u60 60) u117 117),(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R Z1759 u106 106),Z6896,(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z4508 u36 36) u60 60)⟩,⟨⟨(R u65 Z840 65),(R Z6126 u24 24),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1966,(R Z7245 u24 24),Z1966,Z1966⟩,Z3380,(R (R Z4814 u12 12) u36 36)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z5192 u60 60) u84 84) u127 127),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u71 Z1163 71),Z6440,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2451 u127 127),Z3710⟩,⟨⟨(R u7 Z341 7),(R (R Z5634 u48 48) u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1553,(R Z6672 u55 55),Z1553,Z1553⟩,Z2695,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z637,(R Z5990 u28 28),Z637,Z637⟩,⟨Z1845,(R Z6948 u24 24),Z1845,Z1845⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4659 u48 48) u117 117)⟩,⟨⟨Z909,Z6202,Z909,Z909⟩,⟨(R u71 Z2010 71),(R Z7322 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3446,(R (R (R Z4848 u12 12) u36 36) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4935 u60 60),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z986,Z6284,Z986,Z986⟩,⟨(R Z2077 u120 120),(R Z7520 u24 24),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3530⟩,⟨⟨Z247,(R (R Z5355 u36 36) u90 90),Z247,Z247⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6508 u24 24),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,Z2560,Z3805⟩,⟨⟨(R u65 Z430 65),(R (R Z5736 u48 48) u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1650,(R Z6796 u28 28),Z1650,Z1650⟩,(R (R Z2876 u120 120) u127 127),(R Z4248 u60 60)⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z6046,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1885,Z7093,Z1885,Z1885⟩,(R Z3234 u64 64),(R (R Z4733 u12 12) u84 84)⟩⟩,⟨⟨⟨Z35,(R Z5045 u60 60),Z35,Z35⟩,⟨(R Z1075 u117 117),(R Z6358 u24 24),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2310,(R Z7632 u55 55),Z2310,Z2310⟩,Z3614⟩,⟨⟨Z298,(R (R Z5410 u60 60) u90 90),Z298,Z298⟩,⟨(R u91 Z1381 91),(R Z6550 u28 28),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2629,Z3874⟩,⟨⟨(R u91 Z522 91),(R (R Z5839 u48 48) u117 117),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u65 Z1703 65),Z6884,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2953 121),(R Z4415 u60 60)⟩,⟨⟨(R u71 Z749 71),Z6094,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z7191 u24 24) u80 80),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3335,(R (R (R Z4767 u12 12) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5132 u36 36) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1121,Z6404,Z1121,Z1121⟩,⟨(R u126 Z2384 126),(R Z7761 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3670⟩,⟨⟨(R u71 Z327 71),(R (R Z5568 u48 48) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1469 u30 30),Z6622,(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2661,(R (R Z4002 u12 12) u36 36)⟩,⟨⟨Z612,Z5956,Z612,Z612⟩,⟨(R Z1763 u106 106),(R Z6906 u24 24),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u57 (R u43 Z3032 43) 57),(R Z4545 u60 60)⟩,⟨⟨(R u65 Z849 65),Z6148,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1973,(R Z7254 u28 28),Z1973,Z1973⟩,Z3386,(R (R Z4822 u12 12) u117 117)⟩⟩,⟨⟨⟨Z182,(R (R Z5256 u36 36) u60 60),Z182,Z182⟩,⟨(R u71 Z1171 71),(R Z6456 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2488,Z3735⟩,⟨⟨(R u71 Z364 71),(R Z5645 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1568,(R Z6688 u55 55),Z1568,Z1568⟩,(R (R Z2715 u84 84) u120 120),(R Z4147 u84 84)⟩,⟨⟨Z647,Z5998,Z647,Z647⟩,⟨Z1851,(R Z6981 u55 55),Z1851,Z1851⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4668 u48 48) u60 60)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6216,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z7383,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3470,(R (R Z4879 u12 12) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4968,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1034,(R Z6304 u80 80),Z1034,Z1034⟩,⟨(R Z2081 u120 120),(R Z7568 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3564⟩,⟨⟨Z270,(R (R Z5366 u48 48) u90 90),Z270,Z270⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z6516 u24 24),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R (R Z2585 u54 54) u58 58),Z3826⟩,⟨⟨Z446,(R (R Z5752 u60 60) u127 127),Z446,Z446⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6808 u28 28),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R (R u56 (R (R (R Z2902 u24 24) u54 54) u55 55) 56) u64 64),(R (R Z4299 u90 90) u117 117)⟩,⟨⟨(R u7 Z713 7),Z6056,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1902,(R Z7135 u28 28),Z1902,Z1902⟩,(R u126 Z3306 126),(R (R Z4749 u12 12) u60 60)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5056 u60 60) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1098 u24 24) u30 30) u54 54),(R Z6364 u28 28),(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,⟨(R (R Z2320 u41 41) u46 46),(R Z7659 u55 55),(R (R Z2320 u41 41) u46 46),(R (R Z2320 u41 41) u46 46)⟩,Z3619⟩,⟨⟨(R u7 Z314 7),(R Z5519 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u91 Z1388 91),(R Z6562 u28 28),(R u91 Z1388 91),(R u91 Z1388 91)⟩,Z2644,Z3878⟩,⟨⟨Z575,(R (R Z5846 u48 48) u127 127),Z575,Z575⟩,⟨(R u42 Z1729 42),Z6888,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u121 Z2957 121),(R Z4443 u48 48)⟩,⟨⟨(R Z779 u12 12),Z6108,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1951,(R Z7204 u24 24),Z1951,Z1951⟩,Z3353,(R Z4778 u12 12)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5170 u60 60) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),(R Z6412 u28 28),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2401,Z7821,Z2401,Z2401⟩,Z3677⟩,⟨⟨(R u71 Z331 71),(R (R Z5582 u60 60) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1485,Z6642,Z1485,Z1485⟩,Z2665,Z4068⟩,⟨⟨Z621,Z5974,Z621,Z621⟩,⟨Z1792,(R Z6922 u28 28),Z1792,Z1792⟩,Z3102,(R Z4624 u48 48)⟩,⟨⟨(R u65 Z856 65),(R Z6176 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,Z7273,Z1977,Z1977⟩,Z3424,(R (R Z4834 u12 12) u117 117)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5293 u48 48),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1210,Z6472,Z1210,Z1210⟩,(R Z2504 u80 80),Z3756⟩,⟨⟨Z387,(R (R Z5680 u36 36) u48 48),Z387,Z387⟩,⟨Z1581,(R Z6712 u55 55),Z1581,Z1581⟩,(R (R Z2740 u54 54) u55 55),(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z652,Z6012,Z652,Z652⟩,⟨Z1860,(R Z6999 u28 28),Z1860,Z1860⟩,(R u126 Z3197 126),(R Z4680 u117 117)⟩,⟨⟨(R Z938 u27 27),(R Z6232 u55 55),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u71 Z2023 71),(R (R Z7442 u24 24) u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3498,(R (R (R Z4885 u12 12) u48 48) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4893 u12 12) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z954 91),Z6248,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R (R Z2052 u36 36) u48 48),(R Z7491 u28 28),(R (R Z2052 u36 36) u48 48),(R (R Z2052 u36 36) u48 48)⟩,Z3517⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5308 u60 60) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z6492 u55 55),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u57 Z2512 57),Z3780⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5689 u36 36) u48 48) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1591 91),Z6756,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u126 Z2816 126),(R Z4191 u90 90)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z6030,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1868 u108 108),Z7048,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u126 Z3204 126),(R Z4704 u60 60)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4989 u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1049,(R Z6324 u80 80),Z1049,Z1049⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z7589 u28 28),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,Z3589⟩,⟨⟨Z291,(R (R Z5396 u90 90) u127 127),Z291,Z291⟩,⟨(R u91 Z1370 91),(R (R Z6530 u24 24) u55 55),(R u91 Z1370 91),(R u91 Z1370 91)⟩,Z2607,Z3833⟩,⟨⟨(R Z488 u106 106),(R (R Z5822 u48 48) u127 127),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R u65 Z1689 65),(R Z6830 u24 24),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2944 57),(R (R Z4312 u90 90) u127 127)⟩,⟨⟨(R u7 Z722 7),Z6068,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1922 u117 117),(R Z7171 u55 55),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3321,(R (R (R Z4756 u12 12) u36 36) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5086 u60 60) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,Z6380,Z1105,Z1105⟩,⟨Z2342,(R Z7700 u24 24),Z2342,Z2342⟩,Z3645⟩,⟨⟨(R u71 Z319 71),(R Z5559 u48 48),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u91 Z1393 91),Z6580,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2651,Z3884⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z5856 u127 127),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨Z1750,Z6893,Z1750,Z1750⟩,(R u121 Z2962 121),(R Z4464 u60 60)⟩,⟨⟨(R u1 Z814 1),Z6118,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1962,(R Z7240 u24 24),Z1962,Z1962⟩,Z3373,(R (R (R Z4795 u12 12) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5185 u60 60) u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1146 7),Z6430,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2448 u107 107) u127 127),Z3692⟩,⟨⟨(R u7 Z336 7),(R Z5625 u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1497 u94 94),Z6656,(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R u56 Z2679 56),(R Z4119 u127 127)⟩,⟨⟨Z631,Z5984,Z631,Z631⟩,⟨(R Z1815 u107 107),(R (R Z6936 u28 28) u80 80),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z3121 u108 108),(R Z4654 u48 48)⟩,⟨⟨Z879,(R Z6190 u24 24),Z879,Z879⟩,⟨(R u7 Z1992 7),(R Z7298 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3441,(R (R Z4844 u12 12) u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4903 u12 12) u60 60) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,Z6268,Z973,Z973⟩,⟨Z2069,(R Z7513 u24 24),Z2069,Z2069⟩,Z3524⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5338 u60 60) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1244 57),(R Z6500 u24 24),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u121 Z2542 121),Z3799⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5703 u36 36) u60 60) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6765,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),Z4232⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z6040,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1873,(R (R Z7072 u28 28) u80 80),Z1873,Z1873⟩,Z3230,(R (R Z4716 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5032 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),(R (R Z6348 u55 55) u80 80),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u44 (R u43 Z2198 43) 44),(R Z7594 u28 28),(R u44 (R u43 Z2198 43) 44),(R u44 (R u43 Z2198 43) 44)⟩,Z3596⟩,⟨⟨Z295,(R (R (R Z5401 u48 48) u60 60) u90 90),Z295,Z295⟩,⟨(R u91 Z1376 91),(R Z6542 u28 28),(R u91 Z1376 91),(R u91 Z1376 91)⟩,Z2612,Z3866⟩,⟨⟨(R (R Z492 u90 90) u106 106),(R (R Z5833 u60 60) u117 117),(R (R Z492 u90 90) u106 106),(R (R Z492 u90 90) u106 106)⟩,⟨(R u65 Z1698 65),(R Z6868 u55 55),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2950 121),Z4404⟩,⟨⟨(R u71 Z745 71),Z6084,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1928,Z7179,Z1928,Z1928⟩,Z3325,(R (R Z4762 u12 12) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5123 u84 84) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z6394,Z1114,Z1114⟩,⟨Z2347,(R (R Z7732 u24 24) u55 55),Z2347,Z2347⟩,Z3661⟩,⟨⟨(R u71 Z324 71),(R Z5565 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6602,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,Z2657,(R (R Z3980 u12 12) u84 84)⟩,⟨⟨Z599,(R (R Z5865 u117 117) u127 127),Z599,Z599⟩,⟨(R Z1760 u106 106),Z6898,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4527 u48 48)⟩,⟨⟨(R u65 Z843 65),(R Z6127 u24 24),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1969,(R Z7246 u24 24),Z1969,Z1969⟩,Z3382,(R (R Z4819 u12 12) u48 48)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5206 u60 60) u90 90),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u71 Z1165 71),(R Z6448 u55 55),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2452 u107 107) u127 127),Z3712⟩,⟨⟨(R u7 Z343 7),(R (R Z5636 u48 48) u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1557,Z6680,Z1557,Z1557⟩,Z2700,(R Z4136 u84 84)⟩,⟨⟨Z641,(R Z5992 u28 28),Z641,Z641⟩,⟨Z1847,Z6951,Z1847,Z1847⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4660 u48 48) u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6206,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2012 71),(R Z7342 u55 55),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3449,(R (R Z4857 u12 12) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4948 u90 90) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z993 u24 24),(R Z6292 u55 55),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨Z2078,(R (R Z7521 u24 24) u55 55),Z2078,Z2078⟩,Z3531⟩,⟨⟨Z267,(R (R (R Z5356 u36 36) u48 48) u90 90),Z267,Z267⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6510 u24 24),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2576,Z3806⟩,⟨⟨(R u65 Z431 65),(R (R Z5737 u48 48) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6797,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R (R Z2877 u117 117) u127 127),(R Z4264 u90 90)⟩,⟨⟨Z705,Z6050,Z705,Z705⟩,⟨Z1888,(R Z7097 u28 28),Z1888,Z1888⟩,(R (R Z3235 u55 55) u64 64),(R Z4738 u12 12)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5049 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R Z6359 u24 24),Z1076,Z1076⟩,⟨(R (R Z2316 u41 41) u46 46),(R Z7634 u24 24),(R (R Z2316 u41 41) u46 46),(R (R Z2316 u41 41) u46 46)⟩,Z3615⟩,⟨⟨(R u7 Z306 7),(R (R (R Z5413 u60 60) u90 90) u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u91 Z1384 91),(R Z6552 u28 28),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R Z2634 u55 55),Z3875⟩,⟨⟨(R u91 Z525 91),(R (R Z5841 u48 48) u60 60),(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u65 Z1704 65),Z6885,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2954 121),(R Z4416 u60 60)⟩,⟨⟨(R u71 Z751 71),(R Z6100 u55 55),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z7192 u28 28) u80 80),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3341,(R (R Z4768 u12 12) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5136 u36 36) u60 60) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1123 u94 94),(R Z6406 u24 24),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u126 Z2388 126),(R (R Z7768 u28 28) u55 55),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3671⟩,⟨⟨(R u71 Z328 71),(R (R Z5570 u48 48) u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1470 u30 30),(R Z6628 u55 55),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2662,(R (R Z4004 u12 12) u36 36)⟩,⟨⟨Z615,Z5968,Z615,Z615⟩,⟨(R Z1764 u106 106),(R Z6907 u28 28),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R u121 Z3046 121),(R Z4548 u60 60)⟩,⟨⟨(R u65 Z851 65),Z6152,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1974,(R Z7255 u28 28),Z1974,Z1974⟩,Z3388,(R (R Z4824 u12 12) u60 60)⟩⟩,⟨⟨⟨Z185,(R Z5266 u60 60),Z185,Z185⟩,⟨(R u71 Z1172 71),Z6460,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2501 u108 108),Z3738⟩,⟨⟨(R u71 Z366 71),(R (R Z5648 u60 60) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1574 u27 27),Z6702,(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R (R Z2717 u84 84) u120 120),(R Z4170 u84 84)⟩,⟨⟨Z649,Z6004,Z649,Z649⟩,⟨Z1854,(R Z6983 u24 24),Z1854,Z1854⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4670 u48 48) u127 127)⟩,⟨⟨(R Z915 u90 90),Z6222,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2019 71),(R (R Z7413 u28 28) u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3471,(R (R Z4881 u12 12) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4971,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1038,(R (R Z6306 u24 24) u80 80),Z1038,Z1038⟩,⟨(R Z2082 u120 120),(R (R Z7578 u24 24) u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3566⟩,⟨⟨Z287,(R (R Z5371 u60 60) u90 90),Z287,Z287⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z6522 u24 24),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,Z2590,Z3827⟩,⟨⟨(R u42 Z459 42),(R Z5817 u48 48),(R u42 Z459 42),(R u42 Z459 42)⟩,⟨Z1659,Z6809,Z1659,Z1659⟩,(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R (R Z4306 u60 60) u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z6058 u24 24),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1908,Z7153,Z1908,Z1908⟩,(R (R Z3315 u120 120) u127 127),(R (R Z4751 u12 12) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5071 u60 60) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1100 u24 24) u30 30) u54 54),Z6368,(R (R (R Z1100 u24 24) u30 30) u54 54),(R (R (R Z1100 u24 24) u30 30) u54 54)⟩,⟨Z2332,Z7671,Z2332,Z2332⟩,Z3620⟩,⟨⟨(R u7 Z315 7),(R (R Z5525 u36 36) u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u91 Z1389 91),(R Z6564 u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2645,Z3879⟩,⟨⟨Z580,(R (R (R Z5848 u48 48) u60 60) u117 117),Z580,Z580⟩,⟨(R Z1735 u36 36),Z6889,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u121 Z2958 121),Z4448⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z6111 u80 80),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1952,(R Z7217 u28 28),Z1952,Z1952⟩,Z3355,(R (R Z4782 u12 12) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5171 u84 84) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),Z6416,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u43 Z2413 43),Z7825,(R u43 Z2413 43),(R u43 Z2413 43)⟩,Z3679⟩,⟨⟨(R u71 Z332 71),(R (R Z5583 u117 117) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1487,Z6644,Z1487,Z1487⟩,Z2666,Z4092⟩,⟨⟨Z623,Z5976,Z623,Z623⟩,⟨Z1794,Z6925,Z1794,Z1794⟩,Z3115,(R Z4635 u117 117)⟩,⟨⟨Z859,Z6178,Z859,Z859⟩,⟨(R u7 Z1981 7),(R Z7277 u55 55),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3425,(R (R Z4836 u12 12) u60 60)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5294 u48 48) u117 117),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1222,Z6474,Z1222,Z1222⟩,(R (R Z2505 u80 80) u108 108),Z3763⟩,⟨⟨(R u1 Z389 1),(R (R Z5685 u36 36) u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1582,Z6713,Z1582,Z1582⟩,(R (R Z2741 u54 54) u55 55),(R (R Z4182 u60 60) u84 84)⟩,⟨⟨Z653,Z6018,Z653,Z653⟩,⟨Z1863,Z7004,Z1863,Z1863⟩,(R u126 Z3198 126),(R Z4686 u60 60)⟩,⟨⟨Z940,(R Z6236 u80 80),Z940,Z940⟩,⟨Z2024,(R (R Z7451 u28 28) u80 80),Z2024,Z2024⟩,Z3501,(R (R (R Z4887 u12 12) u48 48) u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26310 ok26310)
