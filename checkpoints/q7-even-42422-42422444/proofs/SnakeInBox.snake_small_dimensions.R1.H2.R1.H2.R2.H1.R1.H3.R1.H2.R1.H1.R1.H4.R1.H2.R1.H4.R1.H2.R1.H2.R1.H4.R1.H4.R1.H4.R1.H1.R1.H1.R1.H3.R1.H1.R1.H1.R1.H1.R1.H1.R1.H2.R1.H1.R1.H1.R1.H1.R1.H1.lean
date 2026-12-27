import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s35341 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8265060178308352278580) (lf 155653) (lf 155653)) (node (lf 102266259726498) (lf 1130507971483648042) (lf 102266259726498) (lf 102266259726498)) (node (lf 130305886871693) (lf 82470352060438) (lf 130305886871693) (lf 130305886871693)) (lf 2040053)) (node (node (lf 385055) (lf 126456722931776) (lf 385055) (lf 385055)) (node (lf 16174817457) (lf 7305577260705321746440) (lf 16174817457) (lf 16174817457)) (node (lf 1098995421161226388) (lf 7010528450110397169700) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3195173)) (node (node (lf 32437539397651) (lf 9150621013826612281444) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362584096) (lf 828743704692031500) (lf 4362584096) (lf 4362584096)) (node (lf 53332220182560) (lf 855780693203468336) (lf 53332220182560) (lf 53332220182560)) (lf 98967589650476)) (node (node (lf 12013838499) (lf 1130500273559961622) (lf 12013838499) (lf 12013838499)) (node (lf 12027736546106405347394) (lf 855765297221812244) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 7449894987) (lf 1071961172301447230) (lf 7449894987) (lf 7449894987)) (lf 1884262))) (node (node (node (lf 1409359877) (lf 123157382692916) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 1130534360165761072) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 122058139484186) (lf 7449731143) (lf 7449731143)) (lf 2056379)) (node (node (lf 2214731785) (lf 9150620998433449492552) (lf 2214731785) (lf 2214731785)) (node (lf 1482805) (lf 6272631650169745866760) (lf 1482805) (lf 1482805)) (node (lf 53332287332425) (lf 90166933454884) (lf 53332287332425) (lf 53332287332425)) (lf 3326257)) (node (node (lf 87971467526284) (lf 1130496974085505032) (lf 87971467526284) (lf 87971467526284)) (node (lf 6644359235) (lf 891789696731136012) (lf 6644359235) (lf 6644359235)) (node (lf 15504007331) (lf 999903583229689918) (lf 15504007331) (lf 15504007331)) (lf 1474612)) (node (node (lf 10773348923200854310916) (lf 138001460477978) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57729796874311) (lf 8781397857995132813332) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584211023) (lf 999906876395864132) (lf 7584211023) (lf 7584211023)) (lf 8855355975473992138780))) (node (node (node (lf 13221666949) (lf 8486403096093294919738) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 1130534361105285182) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 765699902952259616) (lf 62128917192777) (lf 62128917192777)) (lf 3211529)) (node (node (lf 1812127763) (lf 9150621000632472748108) (lf 1812127763) (lf 1812127763)) (node (lf 16711622837) (lf 1071957875511640072) (lf 16711622837) (lf 16711622837)) (node (lf 52232909905995) (lf 8781505954281794551846) (lf 52232909905995) (lf 52232909905995)) (lf 3342667)) (node (node (lf 10805829783) (lf 1130491476795719692) (lf 10805829783) (lf 10805829783)) (node (lf 55531042086981) (lf 8781397853597086302220) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029942616135) (lf 111063023091786) (lf 61029942616135) (lf 61029942616135)) (lf 123158724870216)) (node (node (lf 6912598055) (lf 1130512368859136032) (lf 6912598055) (lf 6912598055)) (node (lf 110514274869385) (lf 855766396733440022) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856913457) (lf 111057654382666) (lf 62129856913457) (lf 62129856913457)) (lf 8043618180232095678508))) (node (node (node (lf 9887652997286160605188) (lf 125356808634426) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11215908654132681342992) (lf 138003205521488) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 891800692518862880) (lf 14698569923) (lf 14698569923)) (lf 3326223)) (node (node (lf 117110136283283) (lf 9150593986731289870426) (lf 117110136283283) (lf 117110136283283)) (node (lf 35738356244527) (lf 8191246156226359771144) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025195727) (lf 7231979454286396899370) (lf 123710025195727) (lf 123710025195727)) (lf 3244399)) (node (node (lf 123708011454623) (lf 1130491477332590612) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853765) (lf 7305766414088694906892) (lf 117111478853765) (lf 117111478853765)) (node (lf 1071983720075411622) (lf 8191237178713918963774) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 126458065109076)) (node (node (lf 101166882275492) (lf 1130534359360454692) (lf 101166882275492) (lf 101166882275492)) (node (lf 120410282221763) (lf 8781397859094644441110) (lf 120410282221763) (lf 120410282221763)) (lf 2023669) (lf 125355869110316)))) (node (node (node (node (lf 548883) (lf 8043735278220454035508) (lf 548883) (lf 548883)) (node (lf 24741897609229) (lf 138000118448170) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756131049612) (lf 855771894291628058) (lf 129756131049612) (lf 129756131049612)) (lf 16712130791)) (node (node (lf 1302673) (lf 112163608428616) (lf 1302673) (lf 1302673)) (node (lf 1466419) (lf 7010438362724686807048) (lf 1466419) (lf 1466419)) (node (lf 5973270551) (lf 7305703376888051138596) (lf 5973270551) (lf 5973270551)) (lf 3227943)) (node (node (lf 50031738707987) (lf 136354743648356) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691389089) (lf 7453151215494289850380) (lf 106115691389089) (lf 106115691389089)) (node (lf 123709958062240) (lf 891809490222497840) (lf 123709958062240) (lf 123709958062240)) (lf 123156845821996)) (node (node (lf 15235080355) (lf 1130512368188047382) (lf 15235080355) (lf 15235080355)) (node (lf 127007486173379) (lf 81370839990292) (lf 127007486173379) (lf 127007486173379)) (node (lf 7382777930) (lf 999903577860980798) (lf 7382777930) (lf 7382777930)) (lf 6641602571436743295004))) (node (node (node (lf 2483134469) (lf 9150666023434607001652) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 16845832272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714443) (lf 108858631045146) (lf 16040714443) (lf 16040714443)) (lf 3162371)) (node (node (lf 5436088337) (lf 8265096220299510841420) (lf 5436088337) (lf 5436088337)) (node (lf 101716973740197) (lf 828753600028393480) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691900407449987481672) (lf 855785095410728998) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3195205)) (node (node (lf 87971467526284) (lf 1130511267736879112) (lf 87971467526284) (lf 87971467526284)) (node (lf 15235326147) (lf 7305631306099873546252) (lf 15235326147) (lf 15235326147)) (node (lf 57181383442500) (lf 909834889216999492) (lf 57181383442500) (lf 57181383442500)) (lf 1523770)) (node (node (lf 99517413499043) (lf 16844980250) (lf 99517413499043) (lf 99517413499043)) (node (lf 57729259986953) (lf 792714905257377812) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927759) (lf 8781560015069509140550) (lf 7449927759) (lf 7449927759)) (lf 8855446047466539712540))) (node (node (node (lf 145136608681988) (lf 8486421110491804434490) (lf 145136608681988) (lf 145136608681988)) (node (lf 16040468655) (lf 1130522266879852612) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298454544) (lf 792721502327144480) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3326217)) (node (node (lf 12013723795) (lf 136353133035596) (lf 12013723795) (lf 12013723795)) (node (lf 34638576115755) (lf 8191210127429340741640) (lf 34638576115755) (lf 34638576115755)) (node (lf 51683154083914) (lf 8191246172719034187814) (lf 51683154083914) (lf 51683154083914)) (lf 3260753)) (node (node (lf 14966579351) (lf 1130500272888872972) (lf 14966579351) (lf 14966579351)) (node (lf 97926681115941660810297348) (lf 7010555458514021908492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029808365607) (lf 122058139484240) (lf 61029808365607) (lf 61029808365607)) (lf 136352864600136)) (node (node (lf 126455515504802) (lf 137999447556128) (lf 126455515504802) (lf 126455515504802)) (node (lf 972888033719779464) (lf 7010483406417541988374) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129789599792) (lf 999917870841004112) (lf 62129789599792) (lf 62129789599792)) (lf 7527172396562072010796))) (node (node (node (lf 112710479126669) (lf 136351925076026) (lf 112710479126669) (lf 112710479126669)) (node (lf 11216124835161333661712) (lf 138003608305758) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 48933972254741) (lf 909815091028377632) (lf 48933972254741) (lf 48933972254741)) (lf 3162395)) (node (node (lf 117110136283269) (lf 8855473103149164445786) (lf 117110136283269) (lf 117110136283269)) (node (lf 11732417495893935505438) (lf 972852292208951304) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123160269373598) (lf 855777394668585002) (lf 123160269373598) (lf 123160269373598)) (lf 3187075)) (node (node (lf 123708011454609) (lf 1130500273425743892) (lf 123708011454609) (lf 123708011454609)) (node (lf 125907840311429) (lf 882782499758440460) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129454243941) (lf 891817185193279550) (lf 62129454243941) (lf 62129454243941)) (lf 136354072559706)) (node (node (lf 101166882259080) (lf 138001058676774) (lf 101166882259080) (lf 101166882259080)) (node (lf 119860593524939) (lf 8781442895090918227990) (lf 119860593524939) (lf 119860593524939)) (lf 2007219) (lf 136350985551916)))) (node (node (node (node (lf 1335429) (lf 116560312827956) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 1130534359763107882) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 87967909806106) (lf 5436465227) (lf 5436465227)) (lf 991320)) (node (node (lf 1695903) (lf 119860189937736) (lf 1695903) (lf 1695903)) (node (lf 3557187603) (lf 855758700152045576) (lf 3557187603) (lf 3557187603)) (node (lf 6375923735) (lf 7305766427282834440228) (lf 6375923735) (lf 6375923735)) (lf 3195179)) (node (node (lf 10404369013426501148690) (lf 136355548954736) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 106115624272032) (lf 666609717644263436) (lf 106115624272032) (lf 106115624272032)) (node (lf 6778806339) (lf 1071953475720052784) (lf 6778806339) (lf 6778806339)) (lf 109963242962996)) (node (node (lf 1351717) (lf 137998776467478) (lf 1351717) (lf 1351717)) (node (lf 126457663258823) (lf 720657311219318804) (lf 126457663258823) (lf 126457663258823)) (node (lf 16175177933) (lf 7969885260326791331908) (lf 16175177933) (lf 16175177933)) (lf 98966515908636))) (node (node (node (lf 9463472261) (lf 8043645209526441345082) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 138004682702958) (lf 3288719399) (lf 3288719399)) (node (lf 1071978770998051014) (lf 7305649331493499338784) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 3227907)) (node (node (lf 11879456909) (lf 119860458373196) (lf 11879456909) (lf 11879456909)) (node (lf 1098979476296319124) (lf 792708308187611144) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136904298930377) (lf 101166210482214) (lf 136904298930377) (lf 136904298930377)) (lf 3162439)) (node (node (lf 4228128799) (lf 1130522262853320712) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 7305649320498383061004) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 107764488405060) (lf 125909316706469) (lf 125909316706469)) (lf 125357211287616)) (node (node (lf 11611185285) (lf 138004682096666) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745221) (lf 101165002522644) (lf 57730333745221) (lf 57730333745221)) (node (lf 131957436235982) (lf 1071965570347958342) (lf 131957436235982) (lf 131957436235982)) (lf 125354795368476))) (node (node (node (lf 145140366835721) (lf 9150539925943575281722) (lf 145140366835721) (lf 145140366835721)) (node (lf 12819226791) (lf 138001997496390) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 972878685319921696) (lf 6107603027) (lf 6107603027)) (lf 3260685)) (node (node (lf 29139004465171) (lf 8855446078252865290324) (lf 29139004465171) (lf 29139004465171)) (node (lf 34088820293674) (lf 7453367386077380771848) (lf 34088820293674) (lf 34088820293674)) (node (lf 137453853434058) (lf 1071947978161913894) (lf 137453853434058) (lf 137453853434058)) (lf 3227993)) (node (node (lf 53330676293661) (lf 1130512367516958732) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907571876035) (lf 8781442889593360089100) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143526567) (lf 118759604682840) (lf 131407143526567) (lf 131407143526567)) (lf 125358016593996)) (node (node (lf 12416589991) (lf 1130500274499485732) (lf 12416589991) (lf 12416589991)) (node (lf 118760746287240) (lf 828752501456273430) (lf 118760746287240) (lf 118760746287240)) (node (lf 132507124990128) (lf 130849266532432) (lf 132507124990128) (lf 132507124990128)) (lf 8412670155297269645356))) (node (node (node (lf 112711552966797) (lf 9150503900445091135552) (lf 112711552966797) (lf 112711552966797)) (node (lf 16174686383) (lf 630578716367486984) (lf 16174686383) (lf 16174686383)) (node (lf 46734747664404) (lf 1071944679627030560) (lf 46734747664404) (lf 46734747664404)) (lf 3293467)) (node (node (lf 954862087049461892) (lf 136354072559706) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 105565935583406) (lf 999873891047030792) (lf 105565935583406) (lf 105565935583406)) (node (lf 1843297) (lf 999892582073499690) (lf 1843297) (lf 1843297)) (lf 109961632350236)) (node (node (lf 1008911880453079184) (lf 137998642053140) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412634141899923931268) (lf 8781541968785162420236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243913) (lf 8781541996272953114686) (lf 62129454243913) (lf 62129454243913)) (lf 131956428636256)) (node (node (lf 3959808043) (lf 1130514568285077542) (lf 3959808043) (lf 3959808043)) (node (lf 44535388921925) (lf 999900282413105174) (lf 44535388921925) (lf 44535388921925)) (lf 2023603) (lf 105565196386356)))) (node (node (node (node (lf 1597603) (lf 9150566944242804670516) (lf 1597603) (lf 1597603)) (node (lf 130303739125925) (lf 1130514568956166192) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302214727) (lf 107764488110106) (lf 5302214727) (lf 5302214727)) (lf 1121531563521802424)) (node (node (lf 1140957193) (lf 8855464086054305038408) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 74773770223624) (lf 12148170899) (lf 12148170899)) (node (lf 8120901717) (lf 882795693897973796) (lf 8120901717) (lf 8120901717)) (lf 3211569)) (node (node (lf 15944730714125) (lf 137997836304392) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 675616916899020812) (lf 1597507) (lf 1597507)) (node (lf 15504023779) (lf 891817192172601406) (lf 15504023779) (lf 15504023779)) (lf 125356405981236)) (node (node (lf 55528894341157) (lf 137999849668634) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 8781388850795878055956) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906480301) (lf 972885277557784644) (lf 15906480301) (lf 15906480301)) (lf 105563585773596))) (node (node (node (lf 10000375941) (lf 7822320309438543102010) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 138001460625470) (lf 4228243499) (lf 4228243499)) (node (lf 62128917192783) (lf 7305658338692754096160) (lf 62128917192783) (lf 62128917192783)) (lf 3318163)) (node (node (lf 792721505079361672) (lf 8855464088253328293964) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4228276247) (lf 101164197216264) (lf 4228276247) (lf 4228276247)) (node (lf 136354006204616) (lf 1071957877524906022) (lf 136354006204616) (lf 136354006204616)) (lf 3342663)) (node (node (lf 6375596059) (lf 1103463281961631756) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150531) (lf 828753600296828940) (lf 55530505150531) (lf 55530505150531)) (node (lf 1099004218327990436) (lf 972886383511928902) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1572928)) (node (node (lf 15369281669) (lf 1130500274231050272) (lf 15369281669) (lf 15369281669)) (node (lf 48933703852041) (lf 909808493958610964) (lf 48933703852041) (lf 48933703852041)) (node (lf 1080995317645164718) (lf 8781650087062056714310) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 7527082324569524437036))) (node (node (node (lf 109960827576452) (lf 8855419042361449857082) (lf 109960827576452) (lf 109960827576452)) (node (lf 1450033) (lf 138002265931850) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 8191210140623480274976) (lf 6107586579) (lf 6107586579)) (lf 3211535)) (node (node (lf 10182836931262867980292) (lf 126458065109076) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 137451705688234) (lf 882780300735184904) (lf 137451705688234) (lf 137451705688234)) (node (lf 6510338139) (lf 7305703380186586021930) (lf 6510338139) (lf 6510338139)) (lf 3318163)) (node (node (lf 10625756967207516225552) (lf 137998105378828) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 117111747322053) (lf 101164465651724) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143297191) (lf 130854232637544) (lf 131407143297191) (lf 131407143297191)) (lf 1671244)) (node (node (lf 11879620745) (lf 1130514568150859812) (lf 11879620745) (lf 11879620745)) (node (lf 6107553867) (lf 6494001593950499291158) (lf 6107553867) (lf 6107553867)) (node (lf 811091) (lf 1071978764487688286) (lf 811091) (lf 811091)) (lf 119858310889516))) (node (node (node (lf 918828892453732493) (lf 8265123235300205346880) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16174686381) (lf 6493884492663606050824) (lf 16174686381) (lf 16174686381)) (node (lf 117112149942421) (lf 1071944679627227168) (lf 117112149942421) (lf 117112149942421)) (lf 3244321)) (node (node (lf 10604437650) (lf 9150666047623862812768) (lf 10604437650) (lf 10604437650)) (node (lf 105015844126878) (lf 6051198665889813790732) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332287299617) (lf 972878686393663536) (lf 53332287299617) (lf 53332287299617)) (lf 126454307012636)) (node (node (lf 2885984291) (lf 1130491477466808342) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 1071933684510949388) (lf 1630279) (lf 1630279)) (node (lf 66527500738633) (lf 909831585313407038) (lf 66527500738633) (lf 66527500738633)) (lf 131956697071716)) (node (node (lf 837765199746654370) (lf 137999850209318) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 43985633099844) (lf 8191210135125922136086) (lf 43985633099844) (lf 43985633099844)) (lf 1859795) (lf 8265042163909842763828))))) (node (node (node (node (node (lf 286725) (lf 8855355988668131672116) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 1130511270018580522) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 972859989864153110) (lf 130305886822541) (lf 130305886822541)) (lf 2007269)) (node (node (lf 647199) (lf 131954281152576) (lf 647199) (lf 647199)) (node (lf 16174686353) (lf 666607517010395144) (lf 16174686353) (lf 16174686353)) (node (lf 1098997070629994644) (lf 7305676355290286866468) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3227941)) (node (node (lf 50029725442067) (lf 126459138850916) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738289045536) (lf 7010429357724455305228) (lf 35738289045536) (lf 35738289045536)) (node (lf 123710025179297) (lf 8781505959779352690736) (lf 123710025179297) (lf 123710025179297)) (lf 105564659515436)) (node (node (lf 15235063971) (lf 138001058545686) (lf 15235063971) (lf 15235063971)) (node (lf 113812943986883) (lf 882786895388688404) (lf 113812943986883) (lf 113812943986883)) (node (lf 7449894955) (lf 8191327250706466537534) (lf 7449894955) (lf 7449894955)) (lf 136355548954736))) (node (node (node (lf 2483101701) (lf 125356405981236) (lf 2483101701) (lf 2483101701)) (node (lf 792728653582860428) (lf 138001461477438) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 999903577189629978) (lf 7449862223) (lf 7449862223)) (lf 2056429)) (node (node (lf 3288473609) (lf 126457259802696) (lf 3288473609) (lf 3288473609)) (node (lf 3557179428) (lf 6493992579054663139336) (lf 3557179428) (lf 3557179428)) (node (lf 66526963769429) (lf 999889284209819684) (lf 66526963769429) (lf 66526963769429)) (lf 3244351)) (node (node (lf 10738704532) (lf 1130500272620437512) (lf 10738704532) (lf 10738704532)) (node (lf 13356277955) (lf 76972793479180) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 104465953521726) (lf 1876069) (lf 1876069)) (lf 105565599039546)) (node (node (lf 11611185315) (lf 138001863180314) (lf 11611185315) (lf 11611185315)) (node (lf 44535120453641) (lf 765693305882492948) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584210991) (lf 909835981749305414) (lf 7584210991) (lf 7584210991)) (lf 8265096193911231774748))) (node (node (node (lf 13221798021) (lf 109963645616186) (lf 13221798021) (lf 13221798021)) (node (lf 11879702699) (lf 1130512371275055172) (lf 11879702699) (lf 11879702699)) (node (lf 101553310987325458780586000) (lf 7305703374689027883040) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227913)) (node (node (lf 10134659219) (lf 126457528238156) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 7231979435594699227144) (lf 16711688377) (lf 16711688377)) (node (lf 52232909905947) (lf 7453376409769309945894) (lf 52232909905947) (lf 52232909905947)) (lf 3178833)) (node (node (lf 12819112095) (lf 1130493675819008012) (lf 12819112095) (lf 12819112095)) (node (lf 46734412128261) (lf 7010528436916257636364) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029942616103) (lf 972888582535184458) (lf 61029942616103) (lf 61029942616103)) (lf 125357748158536)) (node (node (lf 1324114368627269666) (lf 1130514567882424352) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 119310502125705) (lf 999881586956779542) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856716849) (lf 8191327257303536304202) (lf 62129856716849) (lf 62129856716849)) (lf 102266124582956))) (node (node (node (lf 9887797112474236461060) (lf 8855473085556978401338) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 11216124826914795126800) (lf 138003608223824) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698569875) (lf 7969885240535582031904) (lf 14698569875) (lf 14698569875)) (lf 3178773)) (node (node (lf 99516339626117) (lf 123159932829786) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738356244511) (lf 891787499989942280) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025195679) (lf 7305766430581369323562) (lf 123710025195679) (lf 123710025195679)) (lf 3285391)) (node (node (lf 106113677893777) (lf 1130493676355878932) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907571875973) (lf 855760900383555596) (lf 125907571875973) (lf 125907571875973)) (node (lf 1108012517094375590) (lf 882809987549134910) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 131955623329876)) (node (node (lf 96768164659336) (lf 1130496976098770982) (lf 96768164659336) (lf 96768164659336)) (node (lf 120410416439491) (lf 7305703369191469744150) (lf 120410416439491) (lf 120410416439491)) (lf 2056437) (lf 8855473077860397006892)))) (node (node (node (node (lf 548899) (lf 8265096207105371308084) (lf 548899) (lf 548899)) (node (lf 26941055082509) (lf 1130522265135022122) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062962225558880396) (lf 882793492458504218) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16645021926)) (node (node (lf 1433745) (lf 8265096218100487585864) (lf 1433745) (lf 1433745)) (node (lf 434227) (lf 675614717875765256) (lf 434227) (lf 434227)) (node (lf 6376022087) (lf 8191147092427720228900) (lf 6376022087) (lf 6376022087)) (lf 3309863)) (node (node (lf 10404224882845128286226) (lf 9150666050922397696102) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115691323553) (lf 666609716033650700) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101264032) (lf 909823887121399856) (lf 15101264032) (lf 15101264032)) (lf 125355869110316)) (node (node (lf 12013887651) (lf 1130514567211335702) (lf 12013887651) (lf 12013887651)) (node (lf 113263121064130) (lf 7010483405318030360596) (lf 113263121064130) (lf 113263121064130)) (node (lf 7382777898) (lf 8781650082664010203198) (lf 7382777898) (lf 7382777898)) (lf 8855211860285916020764))) (node (node (node (lf 4630618117) (lf 131953475846196) (lf 4630618117) (lf 4630618117)) (node (lf 1062946280693858444) (lf 138003206307928) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972615) (lf 122052099571738) (lf 14966972615) (lf 14966972615)) (lf 3187075)) (node (node (lf 5436219409) (lf 8855392030659290234956) (lf 5436219409) (lf 5436219409)) (node (lf 99517816152213) (lf 6494019600652427411464) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709622493385) (lf 882806693175001126) (lf 123709622493385) (lf 123709622493385)) (lf 3227973)) (node (node (lf 1302559) (lf 1130512367248523272) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 720652911562194956) (lf 13624729795) (lf 13624729795)) (node (lf 57181383442468) (lf 107764488208452) (lf 57181383442468) (lf 57181383442468)) (lf 112163071557696)) (node (node (lf 125905692565667) (lf 138003205521434) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852101) (lf 8781442893991406600212) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503521126143398363182) (lf 972886377069412422) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 9150593952646429409308))) (node (node (node (lf 1188989885118226436) (lf 112162668904506) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11745452199) (lf 1130525565414785092) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461164236816) (lf 8781442900588476366880) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 3178765)) (node (node (lf 14161207443) (lf 8265123246295321624660) (lf 14161207443) (lf 14161207443)) (node (lf 34638576115739) (lf 855758702970912776) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033282596890) (lf 909818391173873702) (lf 50033282596890) (lf 50033282596890)) (lf 3293521)) (node (node (lf 14966841503) (lf 138001058463756) (lf 14966841503) (lf 14966841503)) (node (lf 97926681115943860034904068) (lf 7305703363693911605260) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029808136231) (lf 12348883024) (lf 61029808136231) (lf 61029808136231)) (lf 1638472)) (node (node (lf 11879637157) (lf 1130534359092019232) (lf 11879637157) (lf 11879637157)) (node (lf 110514207752328) (lf 8191075027137100775446) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129386946608) (lf 118754235842640) (lf 62129386946608) (lf 62129386946608)) (lf 9150503889449974857772))) (node (node (node (lf 112711552868493) (lf 109964048269376) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702701) (lf 1130534363252768862) (lf 11879702701) (lf 11879702701)) (node (lf 48384216547396) (lf 909815092638990368) (lf 48384216547396) (lf 48384216547396)) (lf 3195163)) (node (node (lf 810733704834072708) (lf 9150621008329054142554) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115691405487) (lf 999873890375827464) (lf 106115691405487) (lf 106115691405487)) (node (lf 1008928926708908190) (lf 8781505956480817807402) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3219847)) (node (node (lf 864779649745649808) (lf 1130511268542185492) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 125908377182341) (lf 891789697402585100) (lf 125908377182341) (lf 125908377182341)) (node (lf 66527500755045) (lf 7969885257028256448574) (lf 66527500755045) (lf 66527500755045)) (lf 1785946)) (node (node (lf 1400875) (lf 1130507971215212582) (lf 1400875) (lf 1400875)) (node (lf 119860459299010) (lf 855785094336987158) (lf 119860459299010) (lf 119860459299010)) (lf 2056439) (lf 7084387492795500675124)))) (node (node (node (node (lf 1597573) (lf 8265123228703135580212) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 138001058758704) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 101166210138138) (lf 5436465223) (lf 5436465223)) (lf 136905775325369)) (node (node (lf 1695919) (lf 9150593976835685220424) (lf 1695919) (lf 1695919)) (node (lf 483379) (lf 882780298318921736) (lf 483379) (lf 483379)) (node (lf 1777753) (lf 7969849213937586257956) (lf 1777753) (lf 1777753)) (lf 3244331)) (node (node (lf 1286173) (lf 1130480481410842632) (lf 1286173) (lf 1286173)) (node (lf 106115624206496) (lf 8781316788803793485836) (lf 106115624206496) (lf 106115624206496)) (node (lf 6778806307) (lf 972874283515314224) (lf 6778806307) (lf 6778806307)) (lf 112162266251316)) (node (node (lf 29140078338083) (lf 1130534358420930582) (lf 29140078338083) (lf 29140078338083)) (node (lf 126457663250626) (lf 6493992585651732906004) (lf 126457663250626) (lf 126457663250626)) (node (lf 16175177901) (lf 891820485338775620) (lf 16175177901) (lf 16175177901)) (lf 7527109337371195686940))) (node (node (node (lf 10000343173) (lf 8855301948771138011194) (lf 10000343173) (lf 10000343173)) (node (lf 4228259887) (lf 1130511271360757822) (lf 4228259887) (lf 4228259887)) (node (lf 44535523156041) (lf 738678305187987488) (lf 44535523156041) (lf 44535523156041)) (lf 3252619)) (node (node (lf 10805715081) (lf 9150593979034708475980) (lf 10805715081) (lf 10805715081)) (node (lf 1098977826827436180) (lf 882806691161735176) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867454554312) (lf 972878685722574886) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211591)) (node (node (lf 6375612447) (lf 1130525561388253192) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 738667310071709708) (lf 15235375299) (lf 15235375299)) (node (lf 130307497435301) (lf 1071964475802632260) (lf 130307497435301) (lf 130307497435301)) (lf 126456722931776)) (node (node (lf 15369347237) (lf 1130493677161185312) (lf 15369347237) (lf 15369347237)) (node (lf 48933166948361) (lf 101165002719252) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957436235950) (lf 972886378143219782) (lf 131957436235950) (lf 131957436235950)) (lf 8855473069064303984668))) (node (node (node (lf 9731907717) (lf 116560715481146) (lf 9731907717) (lf 9731907717)) (node (lf 16040452263) (lf 1130525565549002822) (lf 16040452263) (lf 16040452263)) (node (lf 5704933443) (lf 999900283084193824) (lf 5704933443) (lf 5704933443)) (lf 3293453)) (node (node (lf 46732801122323) (lf 9150593983432754987092) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911276715) (lf 882780299124572168) (lf 105015911276715) (lf 105015911276715)) (node (lf 137453652033738) (lf 999890383721447462) (lf 137453652033738) (lf 137453652033738)) (lf 3277145)) (node (node (lf 10625612834976808796176) (lf 1130514566540247052) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111747289283) (lf 855785093665898508) (lf 117111747289283) (lf 117111747289283)) (node (lf 127008828350631) (lf 1071975470918910040) (lf 127008828350631) (lf 127008828350631)) (lf 126457528238156)) (node (node (lf 11879637129) (lf 138001058660388) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 7305649325995941199894) (lf 1663051) (lf 1663051)) (node (lf 132507124990128) (lf 999917871512141912) (lf 132507124990128) (lf 132507124990128)) (lf 9150539918246993887276))) (node (node (node (lf 774704907479523460) (lf 112163071557696) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132504104607919) (lf 5903588682303826657288) (lf 132504104607919) (lf 132504104607919)) (node (lf 48384216432660) (lf 972865487422292000) (lf 48384216432660) (lf 48384216432660)) (lf 3326235)) (node (node (lf 7822230220957683957892) (lf 125359358771296) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105565935583390) (lf 5534689831825006821388) (lf 105565935583390) (lf 105565935583390)) (node (lf 53332690018385) (lf 8191327239711350259754) (lf 53332690018385) (lf 53332690018385)) (lf 112160655638556)) (node (node (lf 1008911880453062800) (lf 1130525562193559572) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 8412670170696942895236) (lf 76972793921548) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755017) (lf 909831583702794302) (lf 66527500755017) (lf 66527500755017)) (lf 136354475212896)) (node (node (lf 10994520702001000833058) (lf 137999850012710) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 44535388921869) (lf 1071957876451164182) (lf 44535388921869) (lf 44535388921869)) (lf 2056419) (lf 7527172400960118521908)))) (node (node (node (node (lf 106663500726404) (lf 119858847760436) (lf 106663500726404) (lf 106663500726404)) (node (lf 130303739125901) (lf 138000521101360) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989323) (lf 108863999754266) (lf 6375989323) (lf 6375989323)) (lf 1121531563521802424)) (node (node (lf 2214731789) (lf 9150611991234194735176) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 7305631303900850290696) (lf 12550824099) (lf 12550824099)) (node (lf 6510288969) (lf 8191246171619522560036) (lf 6510288969) (lf 6510288969)) (lf 3244337)) (node (node (lf 18143888187405) (lf 1130491476527284232) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 8781325796003048243212) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 909831590682116158) (lf 15369789635) (lf 15369789635)) (lf 126455917625396)) (node (node (lf 55528357404677) (lf 138000118136858) (lf 55528357404677) (lf 55528357404677)) (node (lf 57729259987013) (lf 6494001592850987663380) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080994217999302828) (lf 999906875724660804) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 8265042150715703230492))) (node (node (node (lf 11074117765) (lf 8043681238323460374586) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 1130522266477199422) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395977) (lf 747685504442744864) (lf 53331750395977) (lf 53331750395977)) (lf 3326211)) (node (node (lf 1204243) (lf 9150611993433217990732) (lf 1204243) (lf 1204243)) (node (lf 4228177943) (lf 972878683709308936) (lf 4228177943) (lf 4228177943)) (node (lf 136354476007624) (lf 7231979452087373643814) (lf 136354476007624) (lf 136354476007624)) (lf 3162443)) (node (node (lf 4228112407) (lf 1130484879725854732) (lf 4228112407) (lf 4228112407)) (node (lf 46734412161093) (lf 7305658327697637818380) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074083391570215076) (lf 999907981276201030) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 112163608428616)) (node (node (lf 99517413499013) (lf 138001058627616) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 1071938082557263892) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407076245678) (lf 1071965570348154950) (lf 131407076245678) (lf 131407076245678)) (lf 8412526040109193527340))) (node (node (node (lf 1155085) (lf 119859250413626) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 1130525565817438282) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698586323) (lf 7305793446681575456800) (lf 14698586323) (lf 14698586323)) (lf 3244303)) (node (node (lf 10182981046450943836164) (lf 9150666041026793046100) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 137451504287914) (lf 7453376393276635529224) (lf 137451504287914) (lf 137451504287914)) (node (lf 53332690034719) (lf 792726999885283370) (lf 53332690034719) (lf 53332690034719)) (lf 3309929)) (node (node (lf 10625756967207516209168) (lf 1130534357749841932) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 125907840344261) (lf 972878683977744396) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805189808295) (lf 7305793463174249873470) (lf 135805189808295) (lf 135805189808295)) (lf 119860995244116)) (node (node (lf 12416491657) (lf 137999715794980) (lf 12416491657) (lf 12416491657)) (node (lf 6107521091) (lf 828753600967917590) (lf 6107521091) (lf 6107521091)) (lf 811059) (lf 9150593961442522431532))) (node (node (node (lf 918828892453707908) (lf 119859653066816) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132504104607917) (lf 7010393326728413020168) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307415701) (lf 828753601907441700) (lf 119311307415701) (lf 119311307415701)) (lf 3277089)) (node (node (lf 10604437650) (lf 131956428636256) (lf 10604437650) (lf 10604437650)) (node (lf 1581121) (lf 6124985642184786214924) (lf 1581121) (lf 1581121)) (node (lf 53332622901328) (lf 101166881767472) (lf 53332622901328) (lf 53332622901328)) (lf 131951865233436)) (node (node (lf 2886000675) (lf 1130493676490096662) (lf 2886000675) (lf 2886000675)) (node (lf 5302198343) (lf 7305586274501646270484) (lf 5302198343) (lf 5302198343)) (node (lf 66528037642313) (lf 972881979022901310) (lf 66528037642313) (lf 66528037642313)) (lf 136354743648356)) (node (node (lf 95669055742114) (lf 1130534359494672422) (lf 95669055742114) (lf 95669055742114)) (node (lf 42336164282380) (lf 855766399552307222) (lf 42336164282380) (lf 42336164282380)) (lf 1859763) (lf 9150485879449511854132))))) (node (node (node (node (node (lf 548869) (lf 9150503893848021368884) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 1130512369530224682) (lf 26941055131685) (lf 26941055131685)) (node (lf 129756131049668) (lf 8781623039076013375510) (lf 129756131049668) (lf 129756131049668)) (lf 2007253)) (node (node (lf 647215) (lf 136352327729216) (lf 647215) (lf 647215)) (node (lf 132504104607889) (lf 666607518621007880) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376071239) (lf 765702103586127908) (lf 6376071239) (lf 6376071239)) (lf 3162407)) (node (node (lf 50031738724379) (lf 9150666049822886068324) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362469408) (lf 7231790286609372577804) (lf 4362469408) (lf 4362469408)) (node (lf 15101313240) (lf 891809488611885104) (lf 15101313240) (lf 15101313240)) (lf 109962706092076)) (node (node (lf 11476983971) (lf 1130507970141470742) (lf 11476983971) (lf 11476983971)) (node (lf 127007083520195) (lf 891794094777647124) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449698347) (lf 972881980096708670) (lf 7449698347) (lf 7449698347)) (lf 1966192))) (node (node (node (lf 4630585349) (lf 8855473082258443518004) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907620) (lf 138001998348358) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 13893198023) (lf 107757508788250) (lf 13893198023) (lf 13893198023)) (lf 2007277)) (node (node (lf 5435957257) (lf 9150666034429723279432) (lf 5435957257) (lf 5435957257)) (node (lf 3557179412) (lf 8191093033839028895752) (lf 3557179412) (lf 3557179412)) (node (lf 66526426865737) (lf 828755801064947750) (lf 66526426865737) (lf 66526426865737)) (lf 3350935)) (node (node (lf 10738704524) (lf 138001058430984) (lf 10738704524) (lf 10738704524)) (node (lf 13624713411) (lf 7010483400919983849484) (lf 13624713411) (lf 13624713411)) (node (lf 57731139264549) (lf 1071961177267748926) (lf 57731139264549) (lf 57731139264549)) (lf 123157785346106)) (node (node (lf 12148056227) (lf 138001997414426) (lf 12148056227) (lf 12148056227)) (node (lf 57730333745223) (lf 7305703368091958116372) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129856897103) (lf 8191264204709729747014) (lf 62129856897103) (lf 62129856897103)) (lf 9150539909450900865052))) (node (node (node (lf 7231862348606289805445) (lf 7822338323837052616762) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879702695) (lf 1130514570298343492) (lf 11879702695) (lf 11879702695)) (node (lf 101553901283135817486237712) (lf 792721500716531744) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3260681)) (node (node (lf 12013707411) (lf 9150666036628746534988) (lf 12013707411) (lf 12013707411)) (node (lf 136352328261812) (lf 7453340364479616499720) (lf 136352328261812) (lf 136352328261812)) (node (lf 52232909840411) (lf 891803991053746214) (lf 52232909840411) (lf 52232909840411)) (lf 3211601)) (node (node (lf 14966595743) (lf 1130494775330652172) (lf 14966595743) (lf 14966595743)) (node (lf 97926090784102505085681668) (lf 7305676342096147333132) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731273252903) (lf 999910180299456586) (lf 57731273252903) (lf 57731273252903)) (lf 126457259802696)) (node (node (lf 15503515811) (lf 137999447359520) (lf 15503515811) (lf 15503515811)) (node (lf 119310502109321) (lf 6125039690877872898070) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129454063665) (lf 999910174930747466) (lf 62129454063665) (lf 62129454063665)) (lf 8043645201829859950636))) (node (node (node (lf 9887797121270329483268) (lf 126456320278586) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 91882494649641645491191824) (lf 16845176912) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 981901281160872082) (lf 891800694129475616) (lf 981901281160872082) (lf 981901281160872082)) (lf 3195157)) (node (node (lf 117108525670533) (lf 8486529214475047567450) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592303) (lf 909801896888844296) (lf 4362592303) (lf 4362592303)) (node (lf 123160269373646) (lf 7969849217236121141290) (lf 123160269373646) (lf 123160269373646)) (lf 3309935)) (node (node (lf 123705863938193) (lf 1130494775867523092) (lf 123705863938193) (lf 123705863938193)) (node (lf 125908377247941) (lf 8191210129628363997196) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720617126) (lf 8781532989073698357310) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 136353669906516)) (node (node (lf 101166211170440) (lf 1130500274633703462) (lf 101166211170440) (lf 101166211170440)) (node (lf 981897982156300482) (lf 792716003158392854) (lf 981897982156300482) (lf 981897982156300482)) (lf 2007267) (lf 126455380754476)))) (node (node (node (node (lf 1161964990027153412) (lf 8412670159695316156468) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 26391299309604) (lf 1130525563669954602) (lf 26391299309604) (lf 26391299309604)) (node (lf 129756131000460) (lf 891800691847462938) (lf 129756131000460) (lf 129756131000460)) (lf 2039929)) (node (node (lf 1695889) (lf 8855392028460266979400) (lf 1695889) (lf 1695889)) (node (lf 3959857203) (lf 720650709317664776) (lf 3959857203) (lf 3959857203)) (node (lf 6376022039) (lf 792723701350400036) (lf 6376022039) (lf 6376022039)) (lf 3326247)) (node (node (lf 10404368998033204142098) (lf 131956831289446) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 106115288670369) (lf 7969660049559096819724) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 972874282441506864) (lf 6913040483) (lf 6913040483)) (lf 136350985551916)) (node (node (lf 15235113123) (lf 137998776270870) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278210) (lf 7231844334202947633172) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 6577274922) (lf 1071961172301643838) (lf 6577274922) (lf 6577274922)) (lf 94568469331996))) (node (node (node (lf 4630683653) (lf 136351522422836) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 138003608961118) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 6979977242) (lf 16040714439) (lf 16040714439)) (lf 3195139)) (node (node (lf 9731940489) (lf 9150539935839179931724) (lf 9731940489) (lf 9731940489)) (node (lf 101716973625493) (lf 765686708812726280) (lf 101716973625493) (lf 101716973625493)) (node (lf 136904298930389) (lf 891813892429758502) (lf 136904298930389) (lf 136904298930389)) (lf 3260741)) (node (node (lf 2214846491) (lf 1130514566271811592) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 720652913172807692) (lf 14161600707) (lf 14161600707)) (node (lf 55531914428452) (lf 972885284000301124) (lf 55531914428452) (lf 55531914428452)) (lf 116561118134336)) (node (node (lf 125906229436579) (lf 138003608223770) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874309) (lf 882806691967041556) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192058063) (lf 999907975236288582) (lf 132507192058063) (lf 132507192058063)) (lf 8486529180390187106332))) (node (node (node (lf 1188989885118226436) (lf 8265096210403906191418) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 12819226795) (lf 1130534361507938372) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 855785095008075808) (lf 1728595) (lf 1728595)) (lf 3195149)) (node (node (lf 945853788350218387) (lf 9150566961834990714964) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 34638576050203) (lf 8781505937789120135176) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066955) (lf 8781559997477323096102) (lf 122610245066955) (lf 122610245066955)) (lf 3342673)) (node (node (lf 999903581619609750) (lf 1130507969470382092) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 112713432342723) (lf 792710505600253964) (lf 112713432342723) (lf 112713432342723)) (node (lf 495453140528414790) (lf 130854232637520) (lf 495453140528414790) (lf 495453140528414790)) (lf 116561923440716)) (node (node (lf 12416508069) (lf 1130494776941264932) (lf 12416508069) (lf 12416508069)) (node (lf 972888033719779464) (lf 8781370837496880168982) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507192107185) (lf 1071975465952673872) (lf 132507192107185) (lf 132507192107185)) (lf 112161729380396))) (node (node (node (lf 112710479093893) (lf 7822338327135587500096) (lf 112710479093893) (lf 112710479093893)) (node (lf 132503030849709) (lf 138004682096744) (lf 132503030849709) (lf 132503030849709)) (node (lf 48384216547348) (lf 999887084515360800) (lf 48384216547348) (lf 48384216547348)) (lf 3244315)) (node (node (lf 954848892909928580) (lf 126458467762266) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691405471) (lf 74773770665992) (lf 106115691405471) (lf 106115691405471)) (node (lf 123160269275294) (lf 891806191687614506) (lf 123160269275294) (lf 123160269275294)) (lf 94568469331996)) (node (node (lf 1008894837821505680) (lf 1130512368053829652) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172896167502018) (lf 8191246158425383026700) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 57731273498697) (lf 8191246185913173721150) (lf 57731273498697) (lf 57731273498697)) (lf 125359358771296)) (node (node (lf 3959791659) (lf 1130511269750145062) (lf 3959791659) (lf 3959791659)) (node (lf 119860593516738) (lf 101165136740374) (lf 119860593516738) (lf 119860593516738)) (lf 2023651) (lf 102266661453876)))) (node (node (node (node (lf 1335443) (lf 8412697181293080428596) (lf 1335443) (lf 1335443)) (node (lf 130304007577771) (lf 1130507971886301232) (lf 130304007577771) (lf 130304007577771)) (node (lf 6376005711) (lf 93463857414170) (lf 6376005711) (lf 6376005711)) (lf 136905708437720)) (node (node (lf 113261375897744) (lf 123158724870216) (lf 113261375897744) (lf 113261375897744)) (node (lf 12550840499) (lf 891787497707880456) (lf 12550840499) (lf 12550840499)) (node (lf 6510288981) (lf 855774096133701668) (lf 6510288981) (lf 6510288981)) (lf 3309867)) (node (node (lf 18143888236565) (lf 1130484879457419272) (lf 18143888236565) (lf 18143888236565)) (node (lf 869299194036617376) (lf 6493929530858903093260) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 843875) (lf 8781623053369664536624) (lf 843875) (lf 843875)) (lf 119858847760436)) (node (node (lf 55528894275619) (lf 137999446966298) (lf 55528894275619) (lf 55528894275619)) (node (lf 1646665) (lf 7305649324896429572116) (lf 1646665) (lf 1646665)) (node (lf 15906676941) (lf 909834882237677636) (lf 15906676941) (lf 15906676941)) (lf 8043618171436002656284))) (node (node (node (lf 11074084997) (lf 105565599039546) (lf 11074084997) (lf 11074084997)) (node (lf 7449485359) (lf 1130512370872401982) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412361) (lf 738678306798600224) (lf 53331750412361) (lf 53331750412361)) (lf 3260675)) (node (node (lf 11879456905) (lf 123158993305676) (lf 11879456905) (lf 11879456905)) (node (lf 1098979476296204436) (lf 891813890416492552) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123159866671304) (lf 999900283486847014) (lf 123159866671304) (lf 123159866671304)) (lf 3227975)) (node (node (lf 2080595991) (lf 137997836943368) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 738667311682322444) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820260036) (lf 909835988728627270) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 131954281152576)) (node (node (lf 12148056197) (lf 1130494776672829472) (lf 12148056197) (lf 12148056197)) (node (lf 57729259970569) (lf 891794095449096212) (lf 57729259970569) (lf 57729259970569)) (node (lf 1080995317645164718) (lf 8781623065464292442182) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 126454307012636))) (node (node (node (lf 13490004101) (lf 8265123232001670463546) (lf 13490004101) (lf 13490004101)) (node (lf 16040583343) (lf 138001997692998) (lf 16040583343) (lf 16040583343)) (node (lf 745555) (lf 855771895499833376) (lf 745555) (lf 745555)) (lf 3326221)) (node (node (lf 46732801187861) (lf 123159530176596) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998078634) (lf 7969876220142187741192) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1126021967331868874) (lf 8781650069469870669862) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3244383)) (node (node (lf 10625756950164884652048) (lf 137998105182220) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907840311491) (lf 882806691430170636) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805726941383) (lf 122058139566174) (lf 135805726941383) (lf 135805726941383)) (lf 131955086458956)) (node (node (lf 12416508041) (lf 1130507971080994852) (lf 12416508041) (lf 12416508041)) (node (lf 50032947060803) (lf 738672807629848598) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175186096) (lf 8781650096957661364312) (lf 16175186096) (lf 16175186096)) (lf 116559775957036))) (node (node (node (lf 918820095555379332) (lf 8412670166292385923136) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12953460909) (lf 6051162634893771505672) (lf 12953460909) (lf 12953460909)) (node (lf 119311307530437) (lf 8781623044573571514400) (lf 119311307530437) (lf 119311307530437)) (lf 3178785)) (node (node (lf 954862087519248516) (lf 8855473106447699329120) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 864796144299262110) (lf 666609712409772044) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018337) (lf 855785096081817648) (lf 53332690018337) (lf 53332690018337)) (lf 123155772080156)) (node (node (lf 1335331) (lf 1130534358286712852) (lf 1335331) (lf 1335331)) (node (lf 8412670172895966150788) (lf 1071933684510752780) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642341) (lf 7969903271426765963326) (lf 66528037642341) (lf 66528037642341)) (lf 1835104)) (node (node (lf 102815948431523) (lf 1130522264866586662) (lf 102815948431523) (lf 102815948431523)) (node (lf 42336231399437) (lf 7305766419586253045782) (lf 42336231399437) (lf 42336231399437)) (lf 2056403) (lf 7822320306140008218676)))) (node (node (node (node (lf 1089541) (lf 8855446060660679245876) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 1130525564072607792) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731147) (lf 12348686362) (lf 7449731147) (lf 7449731147)) (lf 136905573990584)) (node (node (lf 3288473613) (lf 125357748158536) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 720650712538939400) (lf 12550824083) (lf 12550824083)) (node (lf 8120967257) (lf 891802893152731172) (lf 8120967257) (lf 8120967257)) (lf 3260721)) (node (node (lf 17594132414484) (lf 1130493675550572552) (lf 17594132414484) (lf 17594132414484)) (node (lf 5033730115) (lf 855760899175301132) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 104465953325118) (lf 15369789603) (lf 15369789603)) (lf 131953475846196)) (node (node (lf 55528894275589) (lf 138000520839194) (lf 55528894275589) (lf 55528894275589)) (node (lf 40136939708425) (lf 828753600833699860) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 107759119499332) (lf 1957999) (lf 1957999)) (lf 8486403079600620503068))) (node (node (node (lf 13221601413) (lf 8265042167208377647162) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 1130525565012131902) (lf 4228243495) (lf 4228243495)) (node (lf 62127843418185) (lf 747685506053357600) (lf 62127843418185) (lf 62127843418185)) (lf 3350935)) (node (node (lf 1543675923) (lf 125358016593996) (lf 1543675923) (lf 1543675923)) (node (lf 12953526453) (lf 999900281473581064) (lf 12953526453) (lf 12953526453)) (node (lf 1117015867454554312) (lf 7305766428382346068006) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3195211)) (node (node (lf 6375596055) (lf 1130485979237498892) (lf 6375596055) (lf 6375596055)) (node (lf 55530505183301) (lf 747674509326467084) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008066820014244) (lf 108864000032838) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 116561655005256)) (node (node (lf 125906229436549) (lf 1130507970812559392) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745161) (lf 720658405899059222) (lf 57730333745161) (lf 57730333745161)) (node (lf 1974385) (lf 972888576092667978) (lf 1974385) (lf 1974385)) (lf 7379535393577343860780))) (node (node (node (lf 42333143932933) (lf 123157785346106) (lf 42333143932933) (lf 42333143932933)) (node (lf 62126769446959) (lf 138002266128458) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916739) (lf 882793494874718240) (lf 14295916739) (lf 14295916739)) (lf 3260687)) (node (node (lf 99516339626131) (lf 131955623329876) (lf 99516339626131) (lf 99516339626131)) (node (lf 1564735) (lf 891787498379329544) (lf 1564735) (lf 1564735)) (node (lf 6376087631) (lf 972878685991010346) (lf 6376087631) (lf 6376087631)) (lf 3342697)) (node (node (lf 106113677910173) (lf 1130485979774369812) (lf 106113677910173) (lf 106113677910173)) (node (lf 112713432342661) (lf 999900281742016524) (lf 112713432342661) (lf 112713432342661)) (node (lf 1108016365720846534) (lf 882809985938522174) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 123159530176596)) (node (node (lf 12416589961) (lf 1130525563267301412) (lf 12416589961) (lf 12416589961)) (node (lf 12175256455500821782594) (lf 7305658333195195957270) (lf 12175256455500821782594) (lf 12175256455500821782594)) (lf 679987) (lf 123156845821996))) (node (node (node (lf 385041) (lf 123158187999296) (lf 385041) (lf 385041)) (node (lf 132503030833297) (lf 666607513386516488) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070630109380) (lf 7010510435711887654948) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3326241)) (node (node (lf 1237138) (lf 136354475212896) (lf 1237138) (lf 1237138)) (node (lf 35738356162593) (lf 6272559594774731063308) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332622901280) (lf 1071957878195994672) (lf 53332622901280) (lf 53332622901280)) (lf 136349911810076)) (node (node (lf 11208532131) (lf 1130494776001740822) (lf 11208532131) (lf 11208532131)) (node (lf 6912811079) (lf 675621313334919188) (lf 6912811079) (lf 6912811079)) (node (lf 13282160193960349040712) (lf 999903577189777470) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 1867876)) (node (node (lf 102266259734699) (lf 1130500274902138922) (lf 102266259734699) (lf 102266259734699)) (node (lf 130305886871749) (lf 891795196571336726) (lf 130305886871749) (lf 130305886871749)) (lf 1728691) (lf 109963242962996))))) (node (node (node (node (node (lf 286739) (lf 112162266251316) (lf 286739) (lf 286739)) (node (lf 26941055131661) (lf 1130514568553513002) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713499443340) (lf 747685501624123418) (lf 112713499443340) (lf 112713499443340)) (lf 2007221)) (node (node (lf 1216014783430770704) (lf 8855355999663247949896) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 8855301943827497320592) (lf 675614712641273864) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 6376071191) (lf 7010555471708161441828) (lf 6376071191) (lf 6376071191)) (lf 3211559)) (node (node (lf 50031738740763) (lf 131956697071716) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389105) (lf 7305577262904345001996) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101313184) (lf 8191246178216592326704) (lf 15101313184) (lf 15101313184)) (lf 116559775957036)) (node (node (lf 12013854883) (lf 1130511268676403222) (lf 12013854883) (lf 12013854883)) (node (lf 127007486189767) (lf 81369229377556) (lf 127007486189767) (lf 127007486189767)) (node (lf 6644391979) (lf 8781623061066245931070) (lf 6644391979) (lf 6644391979)) (lf 2031736))) (node (node (node (lf 1409392645) (lf 126455917625396) (lf 1409392645) (lf 1409392645)) (node (lf 1062946280693907596) (lf 138002266783818) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972619) (lf 107759119400986) (lf 14966972619) (lf 14966972619)) (lf 16779215084)) (node (node (lf 3288604689) (lf 136352864600136) (lf 3288604689) (lf 3288604689)) (node (lf 3557064724) (lf 738665112659066888) (lf 3557064724) (lf 3557064724)) (node (lf 66526963769417) (lf 828759099599880230) (lf 66526963769417) (lf 66526963769417)) (lf 3178821)) (node (node (lf 10537304204) (lf 1130507969201946632) (lf 10537304204) (lf 10537304204)) (node (lf 14161584323) (lf 7231844329804901122060) (lf 14161584323) (lf 14161584323)) (node (lf 57731139018789) (lf 891820490707484740) (lf 57731139018789) (lf 57731139018789)) (lf 136351925076026)) (node (node (lf 15369281699) (lf 138002265882650) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964745) (lf 792714903646765076) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856897071) (lf 909835983359918150) (lf 62129856897071) (lf 62129856897071)) (lf 119857237147676))) (node (node (node (lf 1122313) (lf 8043699252721969889338) (lf 1122313) (lf 1122313)) (node (lf 12819243183) (lf 138001863278660) (lf 12819243183) (lf 12819243183)) (node (lf 101553901350691461298487312) (lf 8191147090228696973344) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3293449)) (node (node (lf 14161191059) (lf 131955086458956) (lf 14161191059) (lf 14161191059)) (node (lf 1531963) (lf 855758701360300040) (lf 1531963) (lf 1531963)) (node (lf 50033349713947) (lf 7969885243834116915238) (lf 50033349713947) (lf 50033349713947)) (lf 3244369)) (node (node (lf 12819095703) (lf 1130496974353940492) (lf 12819095703) (lf 12819095703)) (node (lf 97926681079912863791333380) (lf 765688909446594572) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808365639) (lf 118759604551760) (lf 61029808365639) (lf 61029808365639)) (lf 131954818023496)) (node (node (lf 15503581351) (lf 1130525562998865952) (lf 15503581351) (lf 15503581351)) (node (lf 118760746303684) (lf 6493974572352735019030) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129789796400) (lf 1071967769371410506) (lf 62129789796400) (lf 62129789796400)) (lf 105564659515436))) (node (node (node (lf 9887797121271134814221) (lf 131953878499386) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 11216124835161333678096) (lf 138004682096720) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 8781541979780278698016) (lf 1744981) (lf 1744981)) (lf 3227925)) (node (node (lf 117110136348821) (lf 125358956118106) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228341807) (lf 909801898499457032) (lf 4228341807) (lf 4228341807)) (node (lf 1008928926708908190) (lf 8191210146121038413866) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3252619)) (node (node (lf 123708011454621) (lf 1130496974890811412) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289221) (lf 855760901994168332) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870067985174806694) (lf 7453376422963449479230) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1736788)) (node (node (lf 101166882275464) (lf 134702523793446) (lf 101166882275464) (lf 101166882275464)) (node (lf 113263389532354) (lf 792716004769005590) (lf 113263389532354) (lf 113263389532354)) (lf 2007251) (lf 131952938975276)))) (node (node (node (node (lf 1204357) (lf 9150539922645040398388) (lf 1204357) (lf 1204357)) (node (lf 26391299309580) (lf 138000118644778) (lf 26391299309580) (lf 26391299309580)) (node (lf 1695823) (lf 87966299193370) (lf 1695823) (lf 1695823)) (lf 991336)) (node (node (lf 1433759) (lf 116561655005256) (lf 1433759) (lf 1433759)) (node (lf 3557187619) (lf 101164196773896) (lf 3557187619) (lf 3557187619)) (node (lf 5570617367) (lf 855785095276511268) (lf 5570617367) (lf 5570617367)) (lf 3162411)) (node (node (lf 10404369013426501156891) (lf 136354877866086) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115624272048) (lf 8191020978444014092300) (lf 106115624272048) (lf 106115624272048)) (node (lf 827491) (lf 96764003221552) (lf 827491) (lf 827491)) (lf 1409068)) (node (node (lf 8338730055520019054755) (lf 1130525562327777302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457260597442) (lf 7305631310497920057364) (lf 126457260597442) (lf 126457260597442)) (node (lf 16175177957) (lf 891820483728162884) (lf 16175177957) (lf 16175177957)) (lf 7084360458003596869660))) (node (node (node (lf 4630814725) (lf 7379562422871689527354) (lf 4630814725) (lf 4630814725)) (node (lf 3288719403) (lf 16845832296) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 122052770775066) (lf 16040845519) (lf 16040845519)) (lf 3219847)) (node (node (lf 10805715085) (lf 116561923440716) (lf 10805715085) (lf 10805715085)) (node (lf 1098979476296319140) (lf 792708306576998408) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 136903762026697) (lf 909828290939273254) (lf 136903762026697) (lf 136903762026697)) (lf 3342661)) (node (node (lf 2214846487) (lf 137997836746760) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 7010501415318493364236) (lf 15235342531) (lf 15235342531)) (node (lf 57181383196708) (lf 999906881764573252) (lf 57181383196708) (lf 57181383196708)) (lf 123158187999296)) (node (node (lf 12148121765) (lf 16845176858) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 891813891221798932) (lf 44535120437257) (lf 44535120437257)) (node (lf 132507192058031) (lf 108858631127110) (lf 132507192058031) (lf 132507192058031)) (lf 8855464061865049227292))) (node (node (node (lf 145140366778372) (lf 8412670162993851039802) (lf 145140366778372) (lf 145140366778372)) (node (lf 16040452267) (lf 1130514570432561222) (lf 16040452267) (lf 16040452267)) (node (lf 696403) (lf 101165807829024) (lf 696403) (lf 696403)) (lf 3244301)) (node (node (lf 1220629) (lf 119860995244116) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 7305793433487435923464) (lf 32439015923739) (lf 32439015923739)) (node (lf 137453853434066) (lf 91266445082662) (lf 137453853434066) (lf 137453853434066)) (lf 3211609)) (node (node (lf 1318945) (lf 1130511268005314572) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 792710507210866700) (lf 117111478853827) (lf 117111478853827)) (node (lf 131407143526599) (lf 999917876880851032) (lf 131407143526599) (lf 131407143526599)) (lf 123158993305676)) (node (node (lf 11208532105) (lf 1130496975964553252) (lf 11208532105) (lf 11208532105)) (node (lf 118760746303624) (lf 6493992586751244533782) (lf 118760746303624) (lf 118760746303624)) (node (lf 16175186156) (lf 122052770775120) (lf 16175186156) (lf 16175186156)) (lf 8265096202707324796972))) (node (node (node (lf 112711552835717) (lf 8265060184905422045248) (lf 112711552835717) (lf 112711552835717)) (node (lf 12953460911) (lf 5460866824533992112136) (lf 12953460911) (lf 12953460911)) (node (lf 396363501956268052) (lf 87967910199328) (lf 396363501956268052) (lf 396363501956268052)) (lf 3277083)) (node (node (lf 954862087519248530) (lf 131956025983066) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 864796144299262110) (lf 972852293282758664) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 122610177917086) (lf 909820588586516522) (lf 122610177917086) (lf 122610177917086)) (lf 105563585773596)) (node (node (lf 1008911880453079196) (lf 1130514567077117972) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7822338331541218279556) (lf 891789699013197836) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 66528037642343) (lf 891817186803892286) (lf 66528037642343) (lf 66528037642343)) (lf 126458870415456)) (node (node (lf 32438747488291) (lf 1130512369261789222) (lf 32438747488291) (lf 32438747488291)) (node (lf 1679437) (lf 972878684648833046) (lf 1679437) (lf 1679437)) (lf 2023635) (lf 8043645206227906461748)))) (node (node (node (node (lf 1597587) (lf 8855419039062914973748) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 1130512369932877872) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 104465953177626) (lf 7449747535) (lf 7449747535)) (lf 136905708437688)) (node (node (lf 1187857) (lf 8486529204579442917448) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 74772159610888) (lf 12148170915) (lf 12148170915)) (node (lf 5973385289) (lf 8781505953182282924068) (lf 5973385289) (lf 5973385289)) (lf 3178801)) (node (node (lf 18143888236557) (lf 1130485978969063432) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115221553312) (lf 675616915288408076) (lf 106115221553312) (lf 106115221553312)) (node (lf 811075) (lf 999895881279586352) (lf 811075) (lf 811075)) (lf 123157382692916)) (node (node (lf 29140078338053) (lf 137999715434522) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453701) (lf 738671708118220820) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 909834883848290372) (lf 15906676909) (lf 15906676909)) (lf 102265050841116))) (node (node (node (lf 13221568645) (lf 7527172404258653405242) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 1130514569895690302) (lf 3154468903) (lf 3154468903)) (node (lf 62127843434569) (lf 828753601639006240) (lf 62127843434569) (lf 62127843434569)) (lf 3285391)) (node (node (lf 11879587985) (lf 8486529206778466173004) (lf 11879587985) (lf 11879587985)) (node (lf 4228276263) (lf 909828288926007304) (lf 4228276263) (lf 4228276263)) (node (lf 136354476007636) (lf 101166210678822) (lf 136354476007636) (lf 136354476007636)) (lf 3293511)) (node (node (lf 4228112411) (lf 1130534357481406472) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 6494001588452941152268) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260004) (lf 108863999836230) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 136352327729216)) (node (node (lf 15369412773) (lf 1130496975696117792) (lf 15369412773) (lf 15369412773)) (node (lf 57730333810761) (lf 8781541973183208931348) (lf 57730333810761) (lf 57730333810761)) (node (lf 131957436039342) (lf 999907975907491910) (lf 131957436039342) (lf 131957436039342)) (lf 131951865233436))) (node (node (node (lf 13490069641) (lf 8486484160886587736122) (lf 13490069641) (lf 13490069641)) (node (lf 8781505959783715651750) (lf 1130534361642156102) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 7969849211738563002400) (lf 6107586627) (lf 6107586627)) (lf 3162383)) (node (node (lf 46732801122309) (lf 125358553464916) (lf 46732801122309) (lf 46732801122309)) (node (lf 137451705688242) (lf 8191237149027105013768) (lf 137451705688242) (lf 137451705688242)) (node (lf 1826911) (lf 7010555475006696325162) (lf 1826911) (lf 1826911)) (lf 3277151)) (node (node (lf 87046201075363972919820304) (lf 1130525561656688652) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377182403) (lf 909828289194442764) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805726941351) (lf 1071978769453793374) (lf 135805726941351) (lf 135805726941351)) (lf 136353133035596)) (node (node (lf 12416589989) (lf 1130512369127571492) (lf 12416589989) (lf 12416589989)) (node (lf 6107537483) (lf 8781388851895389683734) (lf 6107537483) (lf 6107537483)) (node (lf 16175169712) (lf 1071975465952804952) (lf 16175169712) (lf 16175169712)) (lf 8265123224305089069100))) (node (node (node (lf 918828891648401540) (lf 116561118134336) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879686289) (lf 6272523563778688778248) (lf 11879686289) (lf 11879686289)) (node (lf 119311307530389) (lf 999887085186564128) (lf 119311307530389) (lf 119311307530389)) (lf 3211553)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (node (lf 105565935485086) (lf 5903624713299868942348) (lf 105565935485086) (lf 105565935485086)) (node (lf 53332689952801) (lf 101166881570864) (lf 53332689952801) (lf 53332689952801)) (lf 125354795368476)) (node (node (lf 2617548835) (lf 137998775828502) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172896167501956) (lf 999876090070286348) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454227529) (lf 8191264200311683235902) (lf 62129454227529) (lf 62129454227529)) (lf 126459138850916)) (node (node (lf 102816082649251) (lf 1130525563401519142) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388872717) (lf 7969849206241004863510) (lf 44535388872717) (lf 44535388872717)) (lf 2056371) (lf 8043681235024925491252)))) (node (node (node (node (lf 872488965) (lf 9150593965840568942644) (lf 872488965) (lf 872488965)) (node (lf 130304007577741) (lf 138000521297968) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 118759604551706) (lf 6375989319) (lf 6375989319)) (lf 2056411)) (node (node (lf 5435957261) (lf 8855473093253559795784) (lf 5435957261) (lf 5435957261)) (node (lf 837768498751226002) (lf 720650714149552136) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8120901705) (lf 8191264186018032074788) (lf 8120901705) (lf 8120901705)) (lf 3309873)) (node (node (lf 88521223348365) (lf 1130494775062216712) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033746499) (lf 882782497342177292) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 972881985465417790) (lf 15504007363) (lf 15504007363)) (lf 136351522422836)) (node (node (lf 10773132750418740527108) (lf 16845832218) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852103) (lf 7305658332095684329492) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584211047) (lf 972885278631592004) (lf 7584211047) (lf 7584211047)) (lf 8265060165114212745244))) (node (node (node (lf 11074183301) (lf 8412616119798322495546) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 138001460822078) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192781) (lf 7305676353091263610912) (lf 62128917192781) (lf 62128917192781)) (lf 3178761)) (node (node (lf 1812111379) (lf 8855473095452583051340) (lf 1812111379) (lf 1812111379)) (node (lf 136902151184565) (lf 101164197412872) (lf 136902151184565) (lf 136902151184565)) (node (lf 1794139) (lf 855775195645329446) (lf 1794139) (lf 1794139)) (lf 3244363)) (node (node (lf 6375858207) (lf 137998104739852) (lf 6375858207) (lf 6375858207)) (node (lf 55531042054213) (lf 747674510937079820) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 1071965575314260038) (lf 1892455) (lf 1892455)) (lf 119860189937736)) (node (node (lf 8412526040113556504708) (lf 1130511269347491872) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 119310502125765) (lf 747680004065935382) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129856913489) (lf 999910174259544138) (lf 62129856913489) (lf 62129856913489)) (lf 7527109346167288709164))) (node (node (node (lf 42334217805837) (lf 9150611983537613340730) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446957) (lf 1130534361910591562) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 7453376406470775062560) (lf 14295916691) (lf 14295916691)) (lf 3293455)) (node (node (lf 117108525670547) (lf 136353669906516) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592315) (lf 7969885227341442498568) (lf 4362592315) (lf 4362592315)) (node (lf 12913153249393756454942) (lf 999900283755282474) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3162479)) (node (node (lf 123705863954589) (lf 137998641610772) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377215173) (lf 101164465848332) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846502) (lf 7969876249829001691198) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 125358553464916)) (node (node (lf 828759099600830600) (lf 137999715991588) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 120410416455883) (lf 747680008495218710) (lf 120410416455883) (lf 120410416455883)) (lf 6577340466) (lf 9150611975841031946284))) (node (node (node (lf 647185) (lf 125357211287616) (lf 647185) (lf 647185)) (node (lf 12953460881) (lf 5903624711100845686792) (lf 12953460881) (lf 12953460881)) (node (lf 1098997070630109332) (lf 747687703466000420) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3178789)) (node (node (lf 1294487) (lf 8855473108646722584676) (lf 1294487) (lf 1294487)) (node (lf 4362584112) (lf 6493920523659648335884) (lf 4362584112) (lf 4362584112)) (node (lf 53332622835744) (lf 7969849220534656024624) (lf 53332622835744) (lf 53332622835744)) (lf 1277980)) (node (node (lf 11476967587) (lf 1130496975025029142) (lf 11476967587) (lf 11476967587)) (node (lf 6912794691) (lf 8781325800401094754324) (lf 6912794691) (lf 6912794691)) (node (lf 13282196226605860044872) (lf 104460584615998) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 131956831289446)) (node (node (lf 102266125508770) (lf 138001058709546) (lf 102266125508770) (lf 102266125508770)) (node (lf 112713566560397) (lf 8781541974282720559126) (lf 112713566560397) (lf 112713566560397)) (lf 9224480056518695862450) (lf 7822338320538517733428))))))
set_option maxRecDepth 524288 in
private def p35341 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b064cd813512fd3afe08f8e609d7b044c08a80730072258a75dc02301423ace0248e75810e39a6734863e9cb707c41288e751cb63ae40a1814b0256188430f85f30bd60bc40e482fb0aba389c7594eb98286052c09589fd141a26dc11a8423014e021c32b862b0d2e08d431082f105f6099c745c5c1141d19be371866e9cb70064008862304a239d411281f10c42187c1788e5b05f20bec03980910256052c0a3814302260fb47598e8a9d6f16144c54eb38b0a3a62745ce8b12fd3a6611d8a1913b2270c52d8205014e108c7374e8b936e27f44cd8a0d140e029c11a80c10846131474c4e758c423aca0f8c6230c4207c473a8e7104a23a2c1128eb3830a0802748c6211d2139c673a81f10c461884759812b1ce2272c74a82251d6b093417c4eb39d662884745c6211d160bc2759ce7513f607c4101862304b208941268eb31d52029c4e58e8d14613ace1268e5b081e397c04a814b14d53aa611886211d6239ba73ace7502563aa40f8821714220874510822f029629ac72f81431396029c04386570c561a5c10182610c423ac617d82f09d5f094417c4e759cea044c72d8a311d5e272c184816a9d5f3aa40f8821d1442085c508822f0406188473882f105f63a1273ace751d623abc49b4eb19d5207c410b8a11043a2884117862105e20bec21b4eaf83b628c2756c6e90d093aa64ad81f11d4e3a544e5809b0c463aa450882291d5a052c0a38a6b132626c408b8e5f1ce239dc0438237039627ea756c1f11d4e091c3108e8b05e93aae375866a9d53256c0f88ea71d2a272c04d8e71048e080c310861f042208044f08019005226c408b80610c9618ac3348ea905ea02440a5814707da29ac4c98a5f018213140864ea983e23a2c753c6230c42089c115824d1d4b05fc1004ea387de187c71383ff14ae293453383971d3a29ac750c42709dd3a7e37486b09d3b104c09c80870cae18ac36184d908853a6e33586eb0cb13a66086862f8cd618bc74bc659010d3a560a18621048e0c2c17a41f183e228c2749c67502a939de0608e769ccb0be4123831683e318847328e8d03e22884748c30705e13a36310814306120bd20f8ce79142207c410289e1040e256c01d8e6513963a340898e5b00e53a360538e71045e3a0c0a5814714d6264c4d88e5f1d1303040438e778cae1964315862f0cea19ac0aa84d9021939960f88e7914221884045822d048e2884102820713c2256c01d807302260bc417d8309139610dc0ed89368c6f030c07c4437814e39c40a986750cf219ec31586330c6e195c321869d010e0144133843714cd398e33b86658dd619920f8c6211cc607c41784e638c3e39dc73c8a110112052c0a3814314d6264c4d880c11cc63a320f8c62105f20bec73c8a110c3e188474487c103e239dc7324e899cee39e450886210f8607c47488e7b05f63a24732c08b0126091c5108e6513960c245184e918c3e052c0a38a6b132626c4747c4c51d1b297c713849114ad3a267448e8b860e28c2744c2fb1cf2284431087c303e239dc5108e830296050c53589cb1cbe029c7374e798c4239e2743c09309dd3a167338a669d07188417c4e818c721a2a73fc50f0b1139f634580870c72197a73dc62105e139e612681fc9cef39c473ac9cb146239ce310830905e139c609689b09cdf0984736c0871cd71a5c734c6e90cad399e30f80ab04c21a5c3158657010e10442098e5c9ccb187c05382610d2e1a7431586370cae19ec0438e5f14d613ac278815712ea26c2731c9b1139625d472f86210c3e13143e081f1021a19ac3178659010e02a453349758226045408b897512b6398601c80729cbf187c20f841b1cbb295c7138a5e9cb718840448e5981160be272bc47b01e139560db88c09ca710ac27742f38be617ac2af42f185e6023c1784e518c0a0d6423e4189830e06242ff4bff97fe2f742a18bfc8c2f180416186169c9f180425786149c9b096417f4e4b889e11b2724c09309d9391e30086169c8b060c00d4e438c021852720c1670a150a1631082d705b20a6c0fd4273850a09cc04a4e3f80d205940924e3d82c601a409245e58be617943134e3b849a07e271cc24b03f538de2ca8365080938d624b8e33889e11aa718c00f002e0dba717c18102fe0b6a716c2d705b605fc715c24d03f538a62158e0a9bef0cac6fb4e27884a0cac1f648c18c0e0af415748b99172389c2b485751181389e462856b117d22e645d88b90ade22da56fce2715d20e8456f4e279c3a2bb41d28adc9c4b098c711c6850dd21a5a16dc62105b53886044808d09cd387e046809102d938761db839f15c5386e05980589c330a5415741838302060c2ff4e17884a0e2a70ac42707d9384e059814102d538462e785d71c1f0924706c42f0129382e0a284e68c37182430d4e098822111a703c0b3028205b2702c0b3078a01620b9c0c301d905be0b9808902dd1876258861c9c07180430e4e01816e0a1a6ffc4431bfb1ac46fdc6e90d8537e612485b89bef10941f24df5925a131449944e98c0e06dc29e44e589d202442724df3837a06b400d4df187ae13226f7c18503f137b62fa85e71bd716643134de987ae132a6f3c5591bbd234624e849911a1379622e845f0035378e2d085a3010d378614982df05a1377e0c2824b0391377626c8ddb88aa1322106c25f041922ce21e84411165) (ReplayFast.packedGroup 6 0x3e4e7738a0c9f23108c72f4f8f9386389c4e04f8d9efa24f27c5c61f0836107c4c58e2713113e2620d80869d4b285415d89808d2b1b6434a49d18c42274475289fc9f0f030c7c14f85849216ea7c0cf8113613dd60bf8f749f07052407d4f81859a28427bfc3ed14311aae37386aa8d731a9435c4f7d8c42084c0fe4f7b9e06021a74dc2cd010e3a6c0854dfb810e11246fd86569ef309242e74f7793fa0b3450a494b8226045c7b4894a9eeb188410881fe9ee73b640a94969859a042a4b1c01f0042258c49d8f6912d13dc64ef864e916f23941eb88b69edf090c1004f6d8c423d9a7b5c6cd0d4a19527b4c0b1043a3c227b3c185049608027b2c0871cd339a40254f638cbe021a146c28d05493d861f68a369ebf124451a4f5d8c463ce27adca410b8628e27acc20114013d5e51181cd03a227541028a149eab3be451b4f53946e10745204f51883e106c20a8ef9134d3d3e12a8f4d848e18aa7a5c25505f13d260578ebe9e8f266c2c289a69e8b11442ef4df59bea24627a1c5f30bd63d062b185ba9e7f0c7c0064f3d84b2188c31582551d063cee0488f398bae16da79bc41f08361f9a79ac0ad1df93cce0448e6092c32584799893b022a24fa799c11b022e257a4b0c961132a04644a04f31828e03e2797c5b30b7616f420782649e4726dc096899a8d1f1ba43474ee59dca3c8c4a34f2b8c3e281c7138a049e530bec1334f1d8dce1a22772c20b040e273a76cc67913bf1b9c32148e98c3e107421087e793e2389c4f7462b8fce396c47489f103e23b6476e861f1c4e27bc210897d1e1a08d431082f105f63c74043865713e618ac2e1869704cd209605580868fcf23a40f88ed91cb6188c2f985eb0fce17442af882510c73b0452e48258322188430f8e271e26277c3f281af1d32218c4128ea7851a0a8a4efc61f1c4e3c4c794877f0b823bec0f68a0e8fcf23a476c8e5b03e2188c2f985eb0ba2157c3f389d913be3ca42e08543044a273c77287e48fcf17cc2f186230a6e078c7538f2b1e5208943f385c10b3e283c10287e48fcf1f9c102820b140a251c507854b015a00c447f80770a4e0ffc5014f298c42187c7944f2b82ee08d43118f1714ba3cac0e187e50b821a14112862b049a1a5c76a8263014e270a753c61f1c4e297479585c10a861f9c47f8ea70a4e02b40188a451e5b0f0402c4f2b8406081473c8a069e530934100801907da3c9e04882f89e3312445064ef98c3e389c5284ecd814e028c48d48e983e216140f88ed91e3223a473c8e5b0c4617cc2f585d10abe283c760c5c11d53150c3bf48e99d9a07c420e8edd1db208d4311820311d208940ed8a0f124217040518ec11cd923a675382031e4e3c640f8841d1db2396c311861f0be617ac1268ed51e523aa405389950ba2157c4e485c10a8623a477c83d700e222fa794c12f026a2652793cf1903e2107476e8ed90c4216144bf824d03fa3b541018979014e25dc0968ea89e4b044c0864ecd83e23b3476a824d0b0a27fa791c20512853c860198e1a9e3f00840244f1d826a266278cc1f11cb63b6476e8f191e3716144f14f1992fa107411a8621049a07f41018999026a3b544da80a71cda17044fc4ed58c423b5278bc9f10a96293a78ac6eb0c9939b673682629e27152c2a18a549e23187c4cc89a70a963c3e71389a49e1b02ac4f94f0b94a23c145314f09807601ca783c167062d3c162158eb89dcb18847724f038cae1ba43254f01807a01da77fc09d0416098a77ec03100e53bee31088649df3188430f88e910c604143d94ef7806200cc0934ef5803e18e402681c30c7e002c31586b107013b1e20e8421149d18f635c80870c7a198231cc6850d1618ac31c863f0d6e3b1a779c65b010d3b0e76182350c42187c4cd8a051412248421085c311d2218c0838633810e195c32d862b0c6618fc35a8ec79d8e0132778c6e70d693bbe10b81fc9ddb1a2c36c86b69dd708d4310861f1dd6105c2e188e910c607b413186970c56195c34280871dc6041c4cc4eeb8c3e27cc5288ee308421a2c31c86b707020c7c7508a589dd3070c773c175040139ce4e38e7314593b8e0bd81c29dbb051c07f4ed99dba3b8c49180a11db226e2771ce5b03e23b8c75a8a1313ca27f431186210be617ac0ed85d10abe287c1128543143616fc3f1c7e31dcb07b44314ee39dba050c4dc80a914353b363108ecc9dc3124450b4edd83e23b5c72d89e5047e188476e808f0256021c32d86330d12287c2a181c302ea05ec10089fc9dbb396c4f281f11d6a27f4741809302f608fc76e899d1dae08fc34486330cb6021c09c8eb914393ad63108eb49dbf152c1c04ed98c423b641784edd83863b6e2a18a1e9db30c245094ed78c3e10742108a191c4e285a75cc61f09dd396e31082511cb604ac17c4e998b8617045324e5b83e23ae472d82510c423a6476ac14305f13a663108ecd0476094431081cd03aa0bc417c82fb02963a6476a8ec51282250c75d89129dab26e44e88ebb12453b16103809d1d893a6630f841d0846108474c8ed39c4e294a75cce5b1d4e39e412881f10c423ae417c4ed1882e2822132c265010d3b3e03082611d97193437586989cb7396c0e686211d96050c766c31705e13b2e1288e8284cb197c1328ec98c721a7a763c00507013b1611a8e6e9d8702ac051892e9cb709443108e5b05f1)) (q (ReplayFast.packedGroup 6 0x1b64374865f0d2e0ba475282670b7a378c2db899285d3052407b897712fa052c4c2823d02561a2c36c86890dce1a8c329826512fe0b341744265829225dc0a289790142023c31081fd1efa080c7db893c81ef099415d80f6855b187c20e84211f1d03de73c89a1055a26f41328f5901ee023c7ee8fd51f7e288c73d8ee714821f1475280a31c451f16048808f0b6e16ec30f85f30bd618842b18e27146e1314418827903fa1f140f68a009dcf3d6407b812b011e08fc2118ec51d4a3f6c0e1868b0db2197c0438f5f013228dc4a68f7d1dab16145004ec5847e028c04386570cb61ba437386970d12099c2cf81c29cf73d640958089011e18840ae830d1d4a028c1188e231482108c737820303fa28047628205129a3c244ea4e238462024404785bb0b6e14fc2de81c31c46099a73cc08f055a3efc13280911daa39ec7738231046e08fc4dc89b7139639e413d85b69dcf0244047862113760c1c4dc80a31fae272c2dd85b70a7e16f4133869b0dce1a240e18ee31dcd3f8610089b69faf16743154fbf855a023c7df8fdd1fae268476a89949fbb05140a589bc9faf023c07b82ad1f7e3f5417d82650122188473d8fdd046208dc11f8fd71d493f767ac80c102560244047861f1472029420a80870cae196432d86e90dd61b9c31f862d0cd61af434481c30a7e16ec520854b146a389c51b84c5021a044c7ee8319000a3f7e1c6839500993f76044800d07ba007400f83ef00ea25327afc61f1ebd3f6e2a18a3e9faf280452081fd04f216da7eaca3d1daa271a7dfc2bb04c939de0bd82cd11d3080c0f9469d935a05144ca4435814a26a2132c2ad011e187c4cc89b51daa05144f589f704ca0dec26289f11c4e12444f7437b8c3e188416f885a84cb0ab44da814513ee3cdc0478ed513d6266409580910c3e18841bd89fb0b6e16f421a89e3040207f400c820307da27c426285a504f62794051823304c9169630f887a886b0ab44da808f1daa27ac4cc8621059a20d404782ad136a3b544f5823901220dec4fd85b70b7a05144fb8f3702ba10d44f28437861a27a221ac12b0112028c1328203040e08144a28f0913990dee15689b5011e3b544f589990c420dec4f182cd0e510dee15689b5028a27dc0478ed513d6090479b89990256024430f8621040207f400c820307da27c4262887b13d20c344f280a31cdd0ab67df82ad06f610d474889e8886b0ab4048808f0c463ce4315437b829602841bd8fd5086a19e433d86e70dc6190c344865d0d3a01240508091011e01441ca843713a2287411b8ee3092214fc1c88a16886f007c001801d014204ac048808f046223a413380870386044c2de85a50b6e10da474c12b01220224047823104c2099c04381c3040616f42d280730b6e256a21ac12b0142054c0ac837b02963f5c73b869b0d3e23a437386d9143a190c32f823100a2021c21a8a629faf23a44d64fd58c420dec050812b011e3eec32186e70cf21a6c0ac81531cee26741188261040608140fe899a9cef044c0a58115022e23a450e895712e608c4130894b84063cca474c61f0e4713643b5437b829602840958e91145a0dec4e98fbb0c861b9c33c815909ee28a21bdc99f014204ac7ba894b13fe39dc11b8087082a106c20f8ef9144d0ab60a780f7029a3efc050808f0c420dec4cc89eb05723f544a28fd7022604544b28f331fb6278c16682ad11d21c8a156c99913d6278c166896513d2188c3108313044a0ab415287ea9fb7080c7be821713ca27341198fd98046098402489df0d353f5e7ea894513323efc050812b011e18840a98fc90cf60b9c16686e313c61a740fe8f7d040609844f24fd593323efc050812b011e188408b81531f9219ec16686e313c619440fe82031f9b007c03048e9825602440478f7d1ed2278c4e68239059a05e47e4811512ca3ccc101827b03e616dc34889fb0dd623a474b4fc981823f14085437b829e02840958091011e0aec4d08a231eb203047e68113024a3f240a983130cf219ec7be86e70dc6280431886430cba08dc0438fd5009600341ca837b06320e2c51a4fd58046075c4ea4fcd85763d6405080f7025602247e68a391fa2007400f8023004a25344ea8a3300e601d47b4820307fe3a9451b8231082239ba7dfc0a101ee04ac044862105f60bc47df82bb1f923f347ac8a391fa2007400f8023004a25344ea8a3300ea3da41ff8ea5146e08c42088fd39cea01427e8c9a10182053c07b814d0142024430f804b0c7e1ba4314800d06320fb42728a370a160c7418f8a33146a3f3e1df838a9eb3023c310817502f63d627e4c62105e20aec050812b02263f240aa86790dce190c7e38fcd94720e5404883a3075e28d45198fcb86460e2a7e4c14f0c420bc407b814d0c3e3f027e3c0a100a13f1630f866b0dd619dc7e1c1551f8313c42724fbf85f6188417889eb1f7b0b7c3944fbb804601227dbc01f1f6d3ee629f85ba9f6f045c0304fb594223dd44f04fb38b7628827d8c239045e28527d7c0a11f5b02944e24fab8122023c20c841d14a629ac7d4c5590b753e9e2c28a5a9e6f187c79b4fa5848228427d1c2fd04cd3e8630f89d91c4e12444eb4f9f89223caa7cec61f146e3d7e7138f5e9f373aec4e74f998122023c30f8e2707da262400c8319064a07244c3853f1f2f0e741c04f9589ee1122773cee7136d) (q (ReplayFast.packedGroup 6 0x25fc50686590dd619ac7cf848d818213142c08111059612342ef4f5b884205147694f579c4e296a7aacf6d1fba26f45208a01147a05044c285851f393a2e07b8f6d1402024430f802302f2003418c85851ec13a1607b8091011e194c2db8e5b1eaa3a1417e8f5a9d0b194c07b8091011e16dc72d814f06263d547458f6d04ca04ac742812b0b4239ba745c091011e16dc7ad825f0c4220d4048808f0b6e03dc7b68f8103da3a2a7aac14f01ee024404786530b6e396c1898f5511063db417e8f5714013d5607b8f6d0122023c32985b71cb609940a7831311060bf45208f93082e10742108f549f2704ac7364ec79d8e295c20c8a5e9f1b28f40a489849e6f195c0434e7980060132329c6230bad09967d88233140103de07b81411f1a26d40508e79025609944fb8f37010e195c37486c30122023c32985b70b7a27e44f984f7077611227c6ce790122023c32985bb0a7e03dc0a082651f1a271c0508f931f7f024404785bb0c3e17cc2f5856314c6389c2088a5a9f2704ac043865b0dce1a2404786210d163b8c7c94fb784023eb60ba868a9f2f266c7c7c17b0d153e3673c8091011e194c2dd853f01ee0504095861f1f1a3e5c7d6868b0836107c7c74f97811e18840ba817b1fc13e3673c8091011e194c2dd853f0256187c2f985eb0c4202842b183791c4e3e340ba800302f60804795841b1d653e3634584151f17106c52c4f5f810e0bf4735ce6b04cd3d661d184489dcf0b3442a4e798122023c32985b701ee051c3108e79047a08c411b8a011c46285273cc091011e194c2db80f7028e18844f582390466278c4f28e2384f207f2329c0f7028e194c4bac975047e09044f5497593f608f452046538ca603dc0a0814704ca04ac04786211c4627ec4e58a4114d6397c04386570dd218fc33f8975142208040fe817502fe080c4f080230d1601340d0856d14d925d64d8812b1cbe021c32c86eb0d2219ac04880890c3e0b340bd81f3040625d408784c514be389c1f483ed14ae0fbc1928a4d073a3a745334e238ca6099430f8e2313ee39e420e84211da73b4c52d4e799cf2283409580910c3e021c32d86e70d6a161452d8e2707da294c18c83250a963b167cb8a4a9cf304ac048808f0c3e1884100801902ea05fc1f689dd14b6008c20e868b010e14fc2a5865714a61ba47844e238ca603dc0a081470256187c2118ee70626388c7af80870cb61b9c35a8e791d8a26d44f589f11f162792762cec5028e0504189808f0c3e18840ba81771eb208044e889b7140e3e2e17e84c510f53b16211812b028e0504189868b0a963e347c58ec5138613141bd4f8d8a7e02440478621146a2804100801907253e2e76282fd1f160dea762c4230c3e21ec7628f8b898a28627afc0f7028e0504211812b011e18844cc89a1132a26744cd82fd040205d47624e2381ee051c0a08ee7084604ac7118999134226544ce817b05fa3b12773c4230ca604ac048861f1dce26647af899b1e8e021c2c28e2707da196c78889a506320c9437389a30d6a3e5a7afc12b0122023c31082011efa00640ba893f003e021c34586570a7e152c37489a51e1318fc7ef4ee781ee050404786211c463b9c4db8201002a03f2773c4230ca604ac043865b0dce1ad47118e790cba1b8c36b86570dd218fc325808f0c423b9c2628a0703fa3df41018fb712a53b9e32980f7028204ac26f84f71412023c30f8f7d1eea04943d381171f76250a245c48b0bbd3b7e30f8a07098a23b273cc091011e187c31083d307da006418c83250402280c4f18e7b1e55388e32980f7028e187c2f985eb1c46389c2b38e789cfb152c7714e7b8a963e5a73cc0910c3e03dc0a38141084604ac0438e2307da0c64713865b0dce1ad473c89b5138a27041d18ede9cf3099407b81410a0e187c0488147084604ac0438e2307d20fbc71386570dd21b0c3108e79059a219442e84f71df2152c4f94e79947228d427b83a30885388e4c38de38b0a28da4c3c61f0c420b3442d84c50986160c4f887c5856e177a329c0f702823eba174c585138503de13280f70256023c310897d131e194c7c582e912fe080400c87c5132608fc4c3868b014602647c68980930f024429f854b072626223e2c0f704ca263c0488621011e0ba44bf897d03fa3e2c329812b0b7616dc29f85a90d1608c413c89808d1739f40e142e981ee09944c78f8b12fa194c0958091011e08dc17489930b7614fc0e1868b0db2197c04385a9814a2632174c0f712fa08dc132898f1f163adc32989770256024430f8e2707d20fb44c483ef002e004c18c83250a96261c012839d07021ac435986b50dd21bac37386a70c5a196c1a2800d010e119c05f80a1013225744bc893d023e03b2132c0f7029225f4329814b130a08f40a28979014217ac0958091011e187c2f9826506f60ba44c985bb0a7e070c2b1898d0d16389c36c898b0cbe104404342e98ca608f4050812b05d21a2c36c865f010e0f6420b84211df2262a174c23d0386150c4c8426581ee05244be86530296261411e814512f202840958091011e187c17481c30a7e16a42dd89811326152c4c48e271316107404386570dd2192c13286a38b0a25fa2d4c65312f202840958e23132616a47624653811e18840ba817b040225fa174c0f70292052c4c2897d028a25e4050823d02560244047868b0d0a) (ReplayFast.packedGroup 6 0x1ac47bf808712d6252c0a081451e323d8432c86eb0d22024430f8623039625c47ea8fdf1fae28bc1018f33129e3f442044a2f83e605e44f089dd0b0a3e824b8c08f01ee16043588f6d0d7204ac7bf808712d6252c0e580890c46016c114897102c2173c143497181ee1ac47b686b902563dfc00f8f6112e20e541d383a314c2291c23d84b492e303dc7b686b902561ac47bf8f6492d71ac4048861f1f3a0fb47ad83251345252e07b8f6d0d7204ac3588f7f010e197437186d70cae1ba433a894b12e228244db896b1f1a283427b84de92e3252c07b8f6d0d7204ac3588f7f010e196437586910cd61604166810b000e07cc1018a2e92d7252c07b8f6d0d7204ac3588f7f010e195c37486c30cea024430f8a09136e0e8c7c68a0d098a13dc503844312c30fbc1f4494b81ee3db435c812b0d623dfc04386590dd61a4433580890226252c4b8896113660b347b08111000e02fc0f9896b0406273e01e8072936726dc08a896692e3252c08980f71eda1ae409586b11efe021c32c86eb0d2219ac2c0808912e20b347d981111366001c7ea81f3040601cc75e83a312a925c608980f71eda1ae409586b11efe021c32b86e90c7e160450489b70746045c4a38f69139e258e011804a9297044c07b8f6d0d7204ac3588f7f010e196437586910b0209640828fb3136625c4001802312c6273c4a1894b03e525c607b8f6d0d7204ac3588f7f010e195c374863f12e2141c0a48fe91fca27141d1804a9fcb04544ae84551fc93fa64b88507029203dc7b686b11efe1ae409580870cb21bac34881050b023ecc4d981131fbe123c7f24fe787de110a7f2c0f71eda1ae409586b11efe021c32b86e90c7e012c1d18a6714123f8e2c182b892e3187c27289709fbf25fc49e897b1e6623a60bc88e89367045c4db89b3137f05e410481f292e316040828fb302260b740a689bf022a045c7ef862112e225cc7f0c4f710b93f7e2c080f70bc617dc0618fd501d607441574fd78122022430f83e900ea254c26289569fab03dc7b686b11efe1ae4095804100723d844a749bf81ee3db43588f7f0d7204ac048861f139626dc7b082e9137e3f4619283ec9f67072c07b4a2f9d7a0ea40e88a2e9d7b03dc7b686b902561ac47bf80870cb21bac33586570dd218fc2c0808903960134000801f0046042c4d98ebd12853e964c7897312ae030408c810a9f3f12444c94f9d81ee3db47cccf4713613e3607b8f6d133604ac7c64f9381ee3db44db899b0256251c09281170f4e28347c6c14912fe3f2416f81528f4f187c26287a69e333c644bf4f7f84723e927b0c0871eb7195c374863f107d3b160768960907f00941ce804a8d731ac4210841314cd1ac61bc858101ee3db40958091008e178c30f85f30c461884358841f0832104c5318a091352299452c8145029605241d483e907da271451c898d064a0b341e58535148e10347e4883f0226149c7b489da8d63024404785b70b7a16ec29f80f71eda04ac30f86b10d72283c53282390746021c7ad865b088a1b9c1f786b507d20e0418f8a5c8d731ac4048808f0b7614fc07b8f6d0c3e0ea47b086b91d8a0e042488319063e0fb44c5814113853b1609586b50dce196c0438239136e0504248897e8d73024409580f71eda023c2dd853f0d620ea47ad85b70b7a3b140a28a0d0d72298a762cf61012204ac07b8f6d011e16ec29f86b107523d6c2db85bd136e271435cc2390892021c27886610d723b127b0c091025603dc7b6808f0b7614fc35883a91eb616dc2de861f1efe3d8422484f11d8a1ad4373865b010e08e42728a0c9d8b187c1c0831f09ca3b127b0c3a90d62024404785bb0a7e03dc7b6812b1ec13dfe048812b01ee3db404785bb0a7e1ac41d48f5b0b6e16f47ca8f61941208e43194f5b8c3e1b1c36686e70d4a1ad43308381010e0c6418f823907da281a770c4f71bf51ac63588a3f028e052c4c846b18d623a1477089bd02823d5624889849dc31604748814313753a167ee8a3d0286271a358c3a90122023c2db85bd0b7614fc30f8e8509ae052c7c68a391dc20e0435886e90d863f042244ee1800a002c7e84e858b023a1451e8ed19d2228b2742c3a90122023c2db85bd0b7614fc768814709223a12768c0910c3e28e427b84490d8e1b9c35a838106320c7c7b04e85829e16040a68e91130526064ef86c68b0303dc048808f0b023a1450a81470296396c4c08a1d1f523b82742c5810122023c3118e851dae3ce45104e8581ee3db42c089fd0122023c30f8e85142e389c50c8fa91d1f161451043db859a00241ed81109d0b03dc7b6858113fa08e409580870cb61b9c35a80910c3e287c1d48e8507020c6418f8f7e9d0b0244047853f0a823eca2c0c091011e188c79c8580932329a424889909cbf0ea4319469d883a3d6a2c0c0f71eda396c1328e850256187c7aa85811362272c7c08141028a264c53580c11cbe021c32c86eb0cd63a3c088458181ee3a1472d8f6d04ca3d5430f85810b0a160c7ad8ed1132a1a744d381411c4e25dc24889a49d8b024430f8a5b1c4e0fb45298319064a3b127adc61f055a108c7ad4ed1859a188430f885b1d0a03dc09580870cb61b9c35a8f9302823b4422a82b89f273db43118621137607344d98225040a1f0a768c0f71f32262a15cc2b90bbd160609589b713363b440a08145010e)))) (q (q (ReplayFast.packedGroup 6 0x397672e861f1e7e10a41f483ef1f1a08b412a8a391cd21ae27c6c6231e7e187c21483e907da0c9420680f7012a3d6e0588f5c9e7f397426280f70c423d2c51b4f198c420b345068f6d049e3adc10089f714b605d40bf823d13ba008c53180a508221a2c043853f0cb216ec375842d0c5a3cfc5294ef98162175a72ec4c5020e18841668e5d0d623db4127820102ea3ac475bc621049e080400c861f08520fb2758ca4f14b227c421680a5082a08f474ec5bb1d1714fc3454e5d859a041c474c8e9083e131407b861f0c4616a421483e907da0fbc00c8325081a39740578e69012a093c50445a98c42281c52c8f6d049e02942d448e9883e131407b861f0c461884474842907d20fb41f78019064a103472e8e6914123a2612782009cd302941d18e9c9cbb18841168233012a080405889fc91d318844e18a0714b202847b6824f0b5308041d189f102fe08f44ec8101810e008c73440f78202029407b89a88573161453540f78b52187c310885b0572050c08080a501ee0b3451c40f781ee04040528f6d141116a62d48101014a3be452c85a905720514047809101ee04040528e5d11d23db42c286b09cbb3ea45284a559f3e29aa2d4c2b9028a050408080a50b52124453142b99f5e040607b8091011e187c08082b9134a389c7d48f9c931f0014025497b9d2227fa15cc2b90c8525b651a8a411c4e378a4b4c61f0c421a76166885a8c87187c3b545818cc2021a15cc1010b0203dc7b6861f057205040a181450d721ac4321869d1c4e23a44a7858514b6130c7f1494f931e13144c548e994d613144a5469d83a22892321c0f7011e024408082b9028625a4095814512f6021c32b86e90d86187c2db8fa90b7a29545298a51077613142228961149d0ae608080f702560244047861f129e052c0a482b912d223a44b686431c4e3ea47a982cd1cba3f2434e4e5d932610744c546438292052c08080f71eda04ac4e08fc50c8525b67b68a051f5225b24b4c969047208ec51a8fa9148125a67b68a01140a3ea47bf48e98572253c0a4814b020203dc7b6812b0122023c30f80870cb21bac33586431c4e3ea447489690216030475b899292d3253c15c88e90cae1ba433a814b0256187c1668fc3137923a632b86e90cea052c07b8f6d14023e344db46439312281451a80c112d10ae608282b9010a23a4321869d8d3a272a321c0f71eda04044b680850206041408985810122045408b8e5d082e107477c896f12a6293c7b48f3313b2080c011817903e61a4c37386310c86003402583191d0b0e541c54e5d929610445334a618dce18c24b6cf2b083a2842474c1010b0203dc7b68091011e3ea452a8a0514a20eec474869312d71b9c53042b9929e052c07b8f6d12d60ae44aecf7f1e310ae64a7814b12d6041408981010b0204ac30f80870cb21bac3488e5d11d2389c15c82e985d2272a15cc105022605240a581010b0203dc7b68115022e257422a896d0b06161415c8a3692db29044a58587057125764ae893d1ed23f7a474c1131382045408b896d12a23da479988e913ad397607b8f6d0256021c32b86e90cea04042c08a011e5626dc7c98f691f3525ae08981010b0203dc7b6812b0122023c7d489c1140a28d408b823912a23da475d89d6929f040407b8f6d02561884358897b129e053472e81f10476021c32b86e90cea25ac7448e85138d3a264b580f71eda0404358894f029a39740f8823b12f604ac30f84c51d16389c4e18e8913153a2e080812b13823a244c4496b81ee3db408086b1129e053472e81f10c3e3a2c4b58a529d17041431084d90a0e217272ec58101ee053474881010122023c7d48a2494c3190c028497b8122023c30f897b1f22294c7d58f5692f73ea4529841514a1253e07b8f6d02021ac40a3894e92e329ac4b5ce271f4d253e35c82cd0c421ca24a5c61f1cb91ae630f8a35147a389c2628a368d633cac2628a0c820303dc7b6812b0d621ae408089b1133625ac11d80868203187c4b881010c42216c4b8810114c2252c095894f12f6052c7ee8fc9130925ee4b88a610d721ac40958e8b12f6021a745c94f12e23a2a4a7c9710206253a4b8ca611296053c4b84101820229844a586b90d6203dc7b6812b1d62021c4bd814b1e33280411d8a4092f703dc7b6814d12f607c2758c94b0256187c32b86e90cea3a2c7e18fdc9d17195c374867514c216040958621029a3a444dd8e859d62054a530c94b0d6203dc7b68147140229046f180f71eda1ae4095894b0d622904500823b010e024430f83ed1eb60c945194101929604044a7814f028225c60a18f551d09253e4a7814b12e125ee11d8f1892e3253c0a385811d22260c2488a2c929f044c4a586b90d62160407b8f6d0256280452089bd0476045c043894d0cb23da437589d50c5a3a2a4a5c6b90d62160407b8f6d02563dfc04386590dd619ac348896b129605040a28a2f129e25c40858f19000e02fc06081f312ba080c0e58f4912f6082449e4971828a050407b8f6d12e128be30f862110b625c61668f18929f044c07b8f6d0d7204ac3588f7f010e25ac4a581450282196437586910cd616040828f19129e25c40e58a611d7a080c0f98a2f02f225ea75ec0910112187c311807300f2004c01e83ed080929867d28491127925c602d81191f4a12444ae494f825603dc7b685810d72) (ReplayFast.packedGroup 6 0x28d474a89c10a0e3f827d7c3a30a963e544f58e9513690c8609c823b010e130c08282cf06423eba512ca3505ea0c1c51243218cae1ba433a80f706423ac651a8eb11d2a13dc4e04faf81ee18844f58faf05e90c8632d86e70d6a152c1904fd181ee188417c8a389d63188451a82f51d2a0bec0ab89c09d5f04244c382cb059a3ac47574fc9864a02c42064eb18c4217ac30f8e270be6159c432859f10ce188c2e74eaf93f617ac30f8e270be6159c30f8e271d47295c31088651cd3151453642cb81ee18841658e691eda3abc5004e6982120b2c52089871f2204e430f8e691d46024c116824d04860fb435c89eb142a0c942a580a31d6228ca751ce6902120b2c520898701ee18847d38ea312ea08d411f82f513ca3ebe18389e89d47187c310820100320fac1f781fd040617ac71385f30ace3e4409c80870cae1ba43258fc31f5e0ffc7be8fc8948307c45204e69859628047ad81091422278c11f86b1130e187c04983e907de39a2165c98702123e4409c861f0596024c11683ed064a3a8c7b682450d62280c4fe8025073a028c7b24ea3930e187c165809307da006411686211d46090c0ff8fd11fab028c0528a1a9fa304242f5861f130e389c2f9856707da0c941f48f910272021c32b86e90c7e20fc7e4c6230c4210342e980710f6e0414432859f10cd20fe52b883f14993a8e4c3861f0596024c1f483ef045a1ac4734ce6914110b2e4c381091f4e3a8c7b686b109863db450882cb1f8b187c71386230b9e3cfa165cf6d14123e4409c8f7f010e196c37386b514220b2c1908fb38a82283a7d3c0a3013202945048a1b1efa2552751c10905ba25d42f5861f130e389c2f985671f2204e43118621010e195c374864b1d463e9c0fe8201040600641f583ef1f660414432859f10ce174c7be8faf1f87007c0324fb387de080c04386570dd2192c2f585f30ace188c0338faf1efa01c42e987b78f6e167c3da4faf92aa25144a883a31f57152c3194fa782123e4409c82dd12ea021c32d86e70d6a17ac30f89871c4e17cc2b384c30c421ac44f1854b10ca0b2c50483219f3e0c842ef4ea381ee187c3108a1103fa0804101801902fe0fac4f083ef1d46008c032895a9f43150452e4f3f8c4217cc2f588670b3e3c262ae88649497297c2f985eb0c423e824c3c109098a130c5258f3f140e261c7a78a36930f131452c8a5f0c4618841668987048a3c224c3c4c5130e297a7d0c5671e2e219279fcf9102722964052822d010e197c36c86e514be188c310824d1eda090c51b89f10ba628642e188670b560b2c73cc5490bbd292e2628a59014a042452f8f91027203dc3108a4b1bfa281c79f8a5914be188c31082cd012a39e405b8f098ba628642e188669cf3296431085071fc2270a6fec6211eda08044f8801902ea05fc11f89d9010e008c32b868b0dd214fc7848f169497131408480f70c4210c41bc8a4b140e37f417c86b89bfb131452f8a590c460b342e7862110ce16fc52e4a4b898a03dc3108f6d040227c400a80f905f2253c15d8a368213187c0848e791c4e10a41f483ed14a60fbc18c8325149600941ce8a63014a104c6fe822d04aa28f409b8f649bfb104c05285b70b7616f429f84451bfa3e7a7cec54514d13e3605184191cbd39e60848a5b098e39e41298255049e27dc51e8a0d0b0e1f1273cc10914c603dc3108e791f3a28347d081371f193e860848a5b01ee18847d08f8c9f4b104418f8f9e9f4316ec29f8411014a08e404386590cb61bac373866b0d6a1a241ed8f9f14a63ea477189f69f3f0e8c1c04f9d8b6e03dc311862103fa025413e85d69cf3042452d8a631cf23d6c51e4f61860e28b27adc0f71d0539e6084842d14a60e8c18f8411014a04dc4748a0d0472021c32b865b0dd21b9c36186b5070214fc2d985bd07ae111272ec2031e0123a63108f6d040227dc0bf823d02022772084c10904aa08b404984c50c3e23a435c8a3714720fa41f78e6891d304241298249045a024c26184c50272187c4748e5d1c4e0fa41f683ef064a39e429f85b10b7a3d6c50d8a51148e028c20f8f609eb704e405284151cd2021c5218657075e1ba478cc6c3088939e609c8e791436294452380a3083e3ac61ce86329cf304e405284151cd23e3c4f74e5d94b227c4052841502f61a2c28a87c491d3042412784c5027223a2084c0f70c3e188c72e8f5b1cba16dc08484c501ee188451b82f504e6194a72ec109098a03dc31084291e7d042607b861f0c463e7472e82391e32131409c8109129e296406080a5082a021c32b86590dd21bac31f86c30cd61a440858e790b6e16f47cd8a4f1f520aec4f84e7994b20294046842d149e0e8c73c8eb103e53c6608480f70c3e188c72e82391e323e762148f5b87d20fb404a83251eb6103278cc4c5027229640528415010e195c32d86e90dce1b0c3448f190b6e16ec2de853f1f36293c7d48ee313e13e6e20a80a507463e4e26c84489e33131452c80a50272105404386590dd61a4433586570dd218fc07b808d085a293c1d18e7903e63ac408580bb01f53ac6089862304063ac40398079007a1012758c6230c4210244a9805f1095397626281391cba3adc474c8e91e5539763108a59140e10547b682010b5205d47584109820e042472e8f9304aa3c6451e4f9381ee188478c8f8d85f228f279fc2f9146d)) (q (ReplayFast.packedGroup 6 0x3d04166809701ee011c30f85f30bd618841bc8f0909d63d8473c8f5914ce159c1f489c513e60ffc281854b14920f244204f61848a0252784c109084e3c227acc3791cf23d3652c858514cd3d064aa87c514113cfe50887c512b539e62f985eb1cf13c264a180a50132028c08489f514b2286c4aa87c50b0a2822777c3a914c9291e30f842707da0c9418c8017148d29261d3839d1491291e07b89f3148e05ec012839d009a18fc3748629001a030407c898c9287187c08480f71d42250a774c3af0885250e08480f70c3e250c20784ee9caf094c7d449d78be617ac12485bb1e0a158a4a1c943021203dc30f8e571dd216144eb4ee99cae042407b861f09de3ac6215842f14ad395e4a182391cae161452c83a3026e021c32d86e70d6a195c374863f131e3e847cf4e8789e2112272bc1090c463a1c7588e5714be10bc75ac2531e713ac64a18239026e021c32d86e70d12395c4f88ee30a8a2972743c943047204dc04386570dd21b0c08480f70c3e3a1c1228e5714be10bc2db84eb0b7a29642788f589d0f0de408485f30bd6395c52f842f1cf309247a04e57928608e409b80870cae1ba436181091cae0f5c4b24e5781ee187c27789f5885e299a4b2c61f07463f042214943821225944a149ed882628224b2c61f01ee3a824a1c10901ee152475a8eb1048204dc08480f70c3e021c32d86e70d6a250c7b68a0712ca3ba24ecc0f71d7125967b68a091f663e924a1ceb1021203dc30f8eef128625944ebce53149d2596084813713ae131c4b249d781ee187c72989ee92cb090404380f70c3e3a1c07b861f0c4207f4100820302ea05fc729865b0dce1a2432b86e90cfe09044eb8023033e070c1458e789287090409b80f7059e27c415d80ff13150b3e04380f70c3e0c7c1678e870cb21bac31686570dd219fc31f862103fa08041018011002a05d40bf89cd004600340cf804d017e0a841d3839d12ca27d472b89ec859f03dc30f86210a9613bc0498fb68207021c08480f70c42090c7ba87c503fa0804101817502063c1452786590dd618b432b86e90c96275c4a88023059d040e04386590dd618b432b86e90c96250c0118e7b13e2251418f810292871964375862d0cae1ba432589d912860c7c00f810382060182777c241026e021c32d86e70d6a03dc30f8a0713c63b44774ce5314093b462a58fa514113ac6084854901ee3ac475acf051d8d3ac65088f6d05ba25d409b80f70c3e021c32b86e90c7e3a8c7298a569d473a8c1d18a669d4703dc30f8621009a007c01184ef12b627840498eee9cfb28447b689fb01ee18841218201002a0aec739c0f913252706119823d13c9261e311824f1e7118ce31089ef140a093c77445498c3e03dc16543218c3e0b2e21784ee8213187c08482cb0642389c5298549138218cc51e8987025a39ca4c3ca6b130e08ec210817b1cf7152c3454633859a18ca433c6230c42170c2e988668c673f14535454982120b2c535861f0642389c5298421141a3db44fb823f0a9639ec2a48a3d026e18ca73dc2cb141a028c7d38243143918ce73d861f1c4e18cc5294e7b8c3e389c52983a314c50c8616583211383029453147c584863df2190c2cb14b60c843e28a3c930f27dc7688e5a8f8b0424165862b01ee18841238f6105e9152607b8eb4864304241658a6b06423db42a4432182120b2c53583210a9316145064321859627dc0848a6b083a04dc1208087098e0c8450e83d587aa170453443d584821884736820303fe05d434585490f890c8632c86eb0c5a195c374864b059618841218f7d03fa08044ab820302ea007c167cfc300c20f54081c10300190b2e084898705960c8475182cf0142029451c8e7d1cb50b3e1658109130e0c847518a4104763e4409c80870cae196c37486e70d861ad41678e5b0d72151c51c42cf82123e4409c82cb130e0c847518a410476021c32d86e70d6a195c37486c3059e39ec30f8e270c4227042a3c3a30986167c7c944c38746187c7a642cf827208ec2618105059e151c73dca391d2228a22a3c245010e195c37486750c3e389c07b8eb11cf6151c2ef4ea382720b3475182451faa3a8c12282391f22021c79f86570cb61ba437386c30d6a3f42751c61f1c4e3a8c0528a671e12029430f8e2714a215045324f098be617ac3108f089d4708e47514fd19fa2188c31085d314363a644334fd18c42187c7138f910c46174c433859f0b86285c1d18f4d9f3e0c6426c8fe707d53cfe31186211442299c2e988671d5f17145364ea39f22021c32f86d90dca187c71386230c423a8c757859f0b9e219a757c5ab0b7a3cfa751cf91010e195c374863f0c3e389c52b8a67074639ec29f81c902fa258c4f04e7b874618ca190c2cb130e04241908ea31cf6028c0528a39048e286a73dc109130e0b2c1908ea30c3e024c1f68325063208b47c88139010e196c37386b51e9a042452086b913d639ec5194ea38c3e389c0f582dd059a095c2f585f30ace188475188650b3e09c44334ea38bd617cc2b38ea313f50c8675783211f5f028405180a51472286c73ece9513890c8616581091d5e187c4c38e2706423ebc7c88139148208ec043865b0dce1a2473e862b13d53ebe3158a34864304247c8813905963abc520823b010e195c37486c30bd6187c4c38e270be6159c3108fd1064221942cf8faf1383) (q (ReplayFast.packedGroup 6 0xdfc07b861f10ae13ba474c2430129215e09b837f085610bc2138975010e195c37486c310ae27bc4f889fb1dd6259242bc137010e196437586bd0d22195c374864b084e10ac04981030c42215c1d18eb1149e23a41ee8585000a254242bc137010e196437586bd0d22195c374863f0bd610bc2f9842b0ace109c0818857149e23a44acc98f07b9215e09b80870cb21bac335810301ee187c3108959059a044442b80bb0182152c7394959826e3eac73e437f8206187c1bf8a2f1406256451e89eb146a04e47138a37149225d452080870cae196437486eb0c7e1af452183190016263c1ca8a0a949303dc12485b70b763c8c29f8a3f14020eec11b8f089407187c20a84111da5256609b8a2f06fe040c07b861f0c4225644ba80870cba1b8c36b8ed5140627dc42d84df059a13dc4f189b5048602dc04a4a038c3e389c09b8087020618845018a490d3a197437186d70cb21bac35e813702063d62524c395026e0c640058a0b9d160e32501c61f02061884524869d0c3e389c32e86e30dae196437586bd026e040c07b8e7d1e72137c44884f31406090c6fe8f2307ba10fc4774a039e56282c1ee83bf07e2280a76ac61f0be617ac3108a570ace23b442d859f059a23bc50282431e45256608180f70c3e188473c82490b6e16ec71385bd0a7e3c8c76a89590d3a278a4acc137020603dc11e80870cb21bac35e8f09077629741ee83f312b202c404a4f09810e195c374863f009a000c3454ed5826e002476a89f713f20eec4f18f090472021a791c62103fa09f613e80949e13040c07b86570cb21ba437586c30cd611247ca810d09e226d408980b702d93b560058137047a1a2a517c37f0206187c049840f145e28f451a81391c4e10b451b89751482021c32b86590dd21bac32586bd1486001476a86210f8a07f44a6820307e60192521c58507ba28041f987c5129928be207837f0206187c3108137145e25d404386590cba1bac37186bd0dae290c7138f091e461a747acc61f0c463ce426f843b07ba22c479587c508113ce652d8a0d07ba1f141f989569e470dfc0818a2f081e04dc4ba8087148603dc32c86eb0cd6187c7138f231e120e5432d86e70d120c64005838f0a7e070a791c13713ee27c44fd848d01fe25f2784c61f0206188c5248f0911220e1c476859f0b9e23ba784c6590dd61af43358137081e0234081894b1cfa0f7416683ef07e20fcc0878a4d12b639de0898e69807a01d2524c6570dd218fc4c74a438126040c30f85f30bd6188452b856710b623b4166859f140a388c4774a2f826e103c0498621085210b452789ef047a021c32b86590dd21bac325866b0d221af447483dd000a0f6c4a8ca050f8a07f44a8820300c923a611e808d07de0fc41f98a4312a21f1401e8a051cee01da1bfc1030c3e17cc2f5837911d239e42b3837f13d63b0c520437f86f223a473c89750826040c07b861f026e021c52480b706fe0fb400b8095048603ec517437f8cb61b9c35a86590dd61af42f583790be6159c209810306fe3e7c7348f170a960f74775c58507e63b9e4f187c5128939a632d86e70d6a104c08185eb06f217cc2b3837f1f3e39a44fd437f8c3e0dfc4764a4986f239e432d86e70d6a195c37486c30c7e29241d18413131e3e7c2a589f7136a167c7ca4a498a0e040c30f862114d6272c73e84f71dcd23a61bc81030c3e17cc2f588e9147a27ac09c8a4914823b462b38ec38a9623b2524c413020610a451b831f14923e942a28a3e94931acc35a86eb0dce1af432d83dd010e0fcc11b8991929a1f1450048e98746104c07b899112ea03fc09b8093020618845178a5511d2080424881751cf625f24c8c1370126104c07b86211322021c11c823d13ee278c248820112fa26ce00a80fa932310a420980f70cb2196c37586e70cd61ad41e48f9f01fe26442a289f7092225f22d4c0fb026e024c31080150176030c1008111021a0b344d943c9826e040c004831f02220b342d4410387923ebc0814a2584aa3d6a084c2551e71040e084861f01ee040c277497b8c3e0fb2081c3c9021210ac2178103146a18ac07b80930c420f24084842b144a040e1e48109085e040c51c862b01ee024c31083c9020628e417a83071451040e1e48109085e2904213810312f6292472d8de294930424217862312f6174c1e48a4102060e8c213842b0be617ac2b3858501ee286478b8eea92f70f24084842712f628dc7488a2692f70f24084842f14821614081c109085e0f24081897b1eda396c500497b821210bc31181030ba60e8c1e48a41084e10ac20780930be617ac31085670c9a07f410182cf020e3bec2a5886713c90b3e4a182cf143225562e18e6c928708d411f89e48c9b011c4fe89e30a963b0a081c3c902063db44bd8a0082070f24084842f1482109c215840f0be617ac2b3864d12aa250c08187c51402278c74a823f1da23c8c31e4103879225340818e95025a25024a1c62300b60fcc204894292ab3c5c77d49438c42212a326c3c90212103c04980f70c42041c08289430c9a040c3e28a0105ea0c1c4ff4103879204242178a41084e103c4a381031289250e1e48109085e2904213840f140e27c4081c23f0205193600f83f300c6193437586c512c90f2608480f7128602941e484d71e1521062158a50879304244a180a1013202944aa80a31436) (ReplayFast.packedGroup 6 0x195c374863f1eda02341bf86230212174c080810301ee187c3108859085625c424683da90b3187c3108a57140a170c1668858907f0b3c1bf86230212174c08081030fce10ac4c7861f02060404084837f0c46174c16787e71c4e25d40498621107e290451b85c31cda1614101895983fa280241fc0930c4220fc0fe894d8406250e081837b1cdd20fe04386590dd61af433586570dd218fc1bf86230212174c08081030c3e188452a83db929628447c083db13a2216421e83dc8fcf295452b42cf86fe188c08485d30202040c30f8a15142e28844b38e2714321f9c4ec8a1d059e04dc12080870cbe1b64372865d0dc61b5c32c86eb0d7a195c374863f0206137c2d58441087e25623f3c37f1eda279412081370206187c3108093040205d434582cf8b3e23ba084c0f70c423d2c080837f0206187c31081091eda0f2421689ba8213040408480f70c3e0b3c517810102120b3c1bf81030fce27ac4c382311402021c0bd86591d161bac2dd85b10cd6022c2de8e6d0406081c102894d13aa00ec039811303da043a3f3c37f0c46175c08081090466021c32c86eb0d7a19ac32b86e90c7e0b3c081861f0c4216c441f82cd13a2044442c8009000e10f474583dd0fcd20fe0808109059e16dc12789430776283a167c103012610bc216898f13de28d411e80870cae196c37486e70d2e1a24167853f0b6618ce2de837b04cd0b3e4f78ee30c6504261bf8623142a285c09b842d130e395c4fe89e5138205ec74585d70b6104061bf81030c3e17cc2f5862306f204242e981011cb639c42b38a551d862792080c10101ee187c5178109059e3db44ae810306fe259c08083a30c3e021c32b86e90d8620fc5208a010b8616142228961146d20fe08482cf1eda257404386590dd619ac32b86e90c7e040c1bf86230ba6259c1d1883f059a274241fc61f107d0b3e1bf81090202040c31185d301ee187c27782cf13b629562e1864c93b703dc07f8a54859f0de42f585f30ace187c4f28ec314410426080837f0c4604241bf8101079203dc30f8a2f059d0f263118eb4859f0e8c1bf82cf1f623f4a167c37f059e0f244e0823113d50f2616781010746021c4a18eb7049e3ee41e44943810e1964375866b0cae1ba434b863f0206278c5008f09009a14fc00085b1022216f416f8266859f0dfc50a89fd1d6e093c6fe410186fe04047b682cf1cb6250c09b898f148228042138de29287040c1bf81011eda0b3c72d86230ba6259c4ae83a30c3e021c32b86590dd21bac31f866b1286274416685a91481274608189da92cf187c3108f7710b5250e31185d30c3e27f441fca110b53170c47742cf812603dc310842f12ce024c07b862105f210a4049837f0c460b3c7d88a64859f10a40808f6d01260dfc3118a0113fa08cc532410186fe040c31181010ba60b3c09b8a410c9a170c2d48a148c9b187c47742cf86fe0404315837f0202193416783a303d60dfc3268103107e25a44f5483f810e1964375866b0cae1ba431f81031e1201342a5800114823e04088464d92ea250c73842cf8c460dfc04986210746040432681fd040205fc115820300320de404386570dd218fc36189d1107e10c41678ea2907f0e8c1bc861f07d60fbc1ff84450b8620fa326c3790bd617cc2b386230ba6193450849d193ca274451081771cf5040604980f70c4210bc080896785f2263a080c09301ee188417c81008b5303dc0498e82820310bc1d1810113ee28f411e8f9d1e110406214809307460dfc31089670b5208040bf8dfd13d628544ea8231020137f61bf86231382299604383c9149314fc519c5d70b65259e214808d01260e8c1bf8fb1010e195c1e486e90a7e1b0c2d985bd088a25941f78a37142a0fcc1f88e6d129a397451945a9811a024c1bf810301ee27f450089e30466021c78486570cb214fc37486eb092216cc31f86970cd625fc2de804d04c616a400f80210406251c75f8966948710b45284a2f89de263a4b8c61f14a625c45064841869a0f2a1bfc37f048a03dc31082f91081282e30f862110b525b64b68a00891b3db430f862110b6137c16684f109ee3cac24689b712fe03ec0b680bb1e49276e0888001009926ee51a869d1409263e09b813914792106420837f1eda27fc5118965820625a2420c1d106fd0f2632d86e70d6a1964375866b1f4a3e7c1e48a368f4f03dc123862105ea0c1c74a89ba86ff0dfc07b82471d050dfe1bf8a3906fe040c07b861f0f4e103c277840f0c3e21047c88a6b084210747ab8ed49083103c30f8e791c4e3e2c53147a78f4e0dfc4ec81030c3e17cc2f5842b085e27d44208ed113e51e9e1bf89f3026e0dfc4b2898f0206187c31089db14ce1a7430f8e2706f204dc53187a71e56090c6fe47a781ee1e9c04a824314111e9e05880b71e82271409281170f4d276e08180f70c3e17cc2f585671daa3b0c081861f0c421a7473e498f81ee09242db8f2313e6282411e817b1d39259609b837f0206187c310896512ea021c32b86e90c7e216c1668a091eea3eec4ed4965826e0dfc214842d14b227cc528831f047a021c32d86e70d6a215c777838090af1514532437f86fe215c20789d890af215c4f5837f01ee187c2778103085610bc2138a35148228dc2a5831f1f4a290c35989518dd61af242bc37f01ee215c2078413082e10444eb894a90af))))) (q (q (q (ReplayFast.packedGroup 6 0x195c32d86e90dce1b0c35a8547092213bc4d64549820203dc4ce89b10146108404386570cb61ba437386c30d6a151c4bd801701f5151e08089b1084226740518623084e26a42e989ad0a8e2952164c4290791013630f8103020203dc02682b79d420dfa026c61f0206389c08089a504ee040c4e0804d07a604044d8899d13323c4421080a31f2e0adc4bd832513460e7478442b7820226c421083d31e220adc4cc404d8c3e389c08084291d6e25ec19289a3133a26944cc899b004a0e74051804d0c7e1ba434285a51dc5040e08185490592040c13b8975020203dc4d8899d134e26944cc841d0b063c141bf45838146040404386570dd218fc2c18587857625da2c1c0a30202160c0618f1f12bd160e07b80fa8593040c16485499eda160a261c2fd02a513063518992886b286474789fc8593040c13b82c8859f124452d42c986f217ac2f985670202188c4d8899d1332152c2e989a90b86243215bc621012608040ba81c30c720e8c261410384ee040c1e482770206270408080f70c3e269c4cc84ef0202261c4cd817b0b0e2674051861f0c420dfc4d68f511d1616c42de8e6d03da0adc42d84c10bbd040e13b810284cb3ec413289fc82070404217837f086a10b4207808d012603dc4ce89a7135226b44d28233059e040c1d1808707de0fc41f9853f0cae268c49f85b30dd200f403b85bd0d86080c2248f951e5e13c44ca82fb02e109de08089a10a9203dc30f8623059209dc7b6858307d20fb47e48f6084ef040430f86bd1e1e152416480f70c42160c12181fd04ee025235ec2c901ee187c277854912ea0b24080861f06fe1af41e983ed06320c944d189b11e220e7421083810d6a1b9c32d8435010d1af6261854902020dfc4ba80a506f23b1c08089b11332269c2a581028b0704047cc42c98592130e08089a88593152408082c90b060dfc35e8f6d1efe130a35ec1010592160c1bf854912ea130a2c1c0f71e0a1af2261c0a5081e024c080861f0c4226944d88e271e8e269c7ba87c503fa265c49f8203010e008c1f98f0300c90b262a482c8891728442a589e2859304044d884c31eda266c7a38583084e26b47e282c90915130e08089b104820e8c1bc80a5081e187c2f985eb0ace26642a587a71e8e109c26188ec8f4f04043e28ef5127d130e08089b11332152c1bc8241014a103c1bf8431135a021c32b865b0dd21b9c36186b50985152608089a104921e9c2db854901ee09cc1bd47a7820220fc3d389a8907f10b435e47a7820210a44d387a71eda0404217837f081e023421a8249133608e4167810307de0fc41f9853f134624fc2d9803d04f201da3d3c10108521e9c4d347e7847a278a3d3c101085e0dfc2078435133208f408185a58a8a26ba2a4c101134204044d484350a9204043d385a51cae26922d2c61f086a152473c8e270f4e09242db85bb0a7e169411c810101ee275c04a837f140602dc04386570dd21b0c3f389f114ba0eec78447e78b7a10d41eb8e09088a0eec53484f713911e9e12484350a9216dc2de85a50472040420989d906fe021c32b86e90d863e6c4d64435820210d22a4c101085e0dfc2168429081e169411c82490d7a26a40808549134d169608085a51eda266a34ece9f0c7d16963f38249020203dc2d28e790b7616dc1bc853f1e463cac50489e3141e104411e83bb1e0a0dfc78445a58fce0404214842f085a1a7435e85a506fe08f43d347e7813202947a047a7881e0924080854913511af608089a48d3b04044cc45a58202269a2a4c3d7059d0dfe09f89ac859f0e8c08180870a7e195c2d986e90b7a3c62081c63d1f49040608080a3014a286c081810101421e9a081c1030202028c04c80a50c3e188450d8a390d3a3d02080c6bd0a920b3c08080f70c3e0dfc5288e2714b2106c785437f86fe0b3c20783c90202106420f8a59148e298a1bdc37b0b4915262a486bc8daf0bf42d246bd859e040430f8a67084210745288e2714b118ce76b8a208a930b3c1bf85a913da3cac20d8549141916a62078986859f0dfc167862b144a0b3e0808a3912ca0b3a246c5c111dd0b3e1678f6d020228221edc08d00e50b3e08082cf12ca28e2167c101147212341bf81030c460f6c16789fa87b7040435e848d12ea0f6c1bf81030c4628242e98a670b52167c32645a9810e195c37486970c421a2c0ba837b03fe080c130448d82021af41bf848d1f62021c32b86e90d2e16a452183db020627cc51c817b1d1618cc2d846bd826e28e22d4c48d06fe3ec408089f3147205ec09b88570d1512361ed81010c4227cc5048a39047a093c0fe813712990f6e080837f14350b3e2e8861f0be617ac477859f0213157c47641018202104c20b8411140615244a5410186fe0424315837f0c4604242e98103059e2954084848d1eda2574081810106fe188c2e986d7026e021c32c86eb0d7a19ac32b86e90c7e187c31083da891b123407b861f145e0424167837f0c46174c08185a914aa29022d4c109059e0dfc31185d30206187c2d4810912ea021c32b86e90c7e040c080837f0c46174c16787e7091a252c41f804d072a0ebc7e58a4c907f021c32c86eb0d7a19ac081801d000a000400f83dd021a250c4ad83ef0226080c03d448d859e0424080883f1eda257436b813709191b5e30f896c891b021c32e86e30dae196437586bd0cd6) (ReplayFast.packedGroup 6 0x5344e0861f06260b2416580ad026e0bcc166817b09161964375866b0d2207cc1018efd06f2044c087810b0182253a245c48b1436271453180a71f11122e2088087015602a44dc4379815a3bf431b812285e7141c30f89fd136e283450482cf85fa131427b8878859303dc189861f0c46102409282cb0c46089c30f86210a0e0b241668587098a1e54423885510621f0402f815112810b2628389fd128e26dc5068a0907e60bf427b886e829b270409b804d123e24bc490892301561044166817b010e1964375866b0d2207cc1018207040a244c48e803b029a3d24057891500e602fc089810a829b0b3430f82cb098103de31080f7011e04ac0a689a1134e266411e82c91f3226c47ba87c503fa10744cb893f040600a4167895d013e26a2167c3f313510b264cc823d134e04ac048808f0c4216ec4d4853f08220b3c3e28201127e05d416442cf934e26a4208808f012216ec29f8e791332013448c812b011217dc2f985f505e6027c054893f132a00c4167814106f10bce11e8f96829b05341794379823e01640ec80cd070a063c00d42cf8122023c35885b68593027c345414d829a013449681dd144d053631080f7011e0b241008019002a00440fe820306f205143e28f750bd60534167812b0122178c2f986230bea257c20485cf0abe14dc1c683c30782185423e848b024a3b143db448b8c46173c533895b14da0fcc45c42c98592053421bc7a70b0a122a1bcc2c9029a0de43e2894c86f3216c3d342c981ee05240a0837903ba0c4416443798a0e013430f8df5126624bc35a891a829b0b3c07b8091011e16dc2de814d13e2297411e87e714b20de40958091028205244e1858314b6280c04386570dd21b0c7ca8395075a3f2c522414d81ee024404785b70c42388c2d280f7011e02442db812b0a9205340a284370f4e0b342a3897d13e626d406084110152021c32c86eb0cd6042c08986b184f23af22a3c04d0576252c48b44378c46188420481250f4e0b3421b82bb13e626d42a38944886f18844bc898d0a8e24f20a6c5a501ee053421b86b110ae0dea358c091011e16dc0ae827b1d7910de4b28857057610da2d2c0f70122023c2db86211c4603dc0a48141059e0de42a486b1059a130435c89f702f6169235cc141098a0dec0ee83108b4b05240a0808f012216ec29f812b1f7e271c2d28a628d63141c30f8a09136e1ac450686b589ee238a2c3c62112ae271c5318547822e0fcc3c944c18a0e013430f86211bea24cc497891b09ee2152167c2cf05e7013442c42cf81ee0b3c4f887e7012239e452f8f170bd617cc2b3861f0282292c47682cd020a281c3da87c502490b3e07b80911cf225d4763812b011e188416782f3028a122c26081eb1eea1f140fe8201040605d42a389ef12fa26d477389cd063e030408b8029013600344b380608a8f0aec4c48979127a152c04d868a8983130478d448b93f60aec4c942f3859e03dc0488e79011e188435a82f312e207f2167c0f7012239e40a08149059e077418882b706f510de21b837a85e7122c50640f781ee01342a340f781ee188c1798a410b0e0de478286b91472173c51f85bf0c99161e2c381eb05e626447ba89d5005203dc7a98a3712ea1884121820102ea28d418f892b130a030409a800d0c5a1bac32c8087013e28e2179c0f70b0e1f14311883f1e0a24ac17985cf129a29744f88a5f14b225a62df8ea8929b188c2e78965129a215c15d864d13e616fc4fc495f809a24dc20e895e907f03dc2c3892b12d220fa4b6c4551be125a63e28f75048618840fe8203040204dc4b685eb0be6159c0ba81eb12d225dc0ee89e892ef188c20482bb131a24f44c483f30a96230a4b4c99314ce3cfc7da8a57018225a24b8c85712e125b6763804d12be24b2495c6210b0e090c4d98200859f17ac2f98567009a187c48f8937125637d476140f78c42161c1218201059e10bc21680f7135a26944d9849112ed03de2c382cf085a10bc3108243040203dc51e8a3513663d52167c2431e4616da07bc5870486188410080f7136625b4167898a92db03dc3e28621048608040ba81fd04063dd44b280c112da13144b8c27506f525b65318a5313ba255c4b4c31f00520fcc04f8065001a259e530864e92cb188c204861f129e263449e896187e622c24afc04d123e24bc48e8913047a00a41f9809f12bb3dec032494d857627ea4a5c1dd1305216e42b89688b0f01342c3885990b6249a2c3c0ff0b0e20fe4f887e78576262a2c3c7e70b0e03fc260858513f5130615d84c08fcf03fc3f3458781fe20fc4d08587133120fe07f87e710b210b4124883f128702d404a4859907e216442dc1dd1445216607b82cd1416253c42b82cf859e293a42bc4c5129e0aec4fb483f809a247c48b82bb124d1f9e50087a793c60aec4bf46bd84e2025235ac58514d613144b446a38ac616ca2d2c0a90d15160e52c80a91385122e2f985eb140a159c2458ede8a93152411c823713d515263f38a008a8f24640ee899e859301341bd8df503ba289c15bc4c5145909de0f9800702f604444f884c513ed099604982f881ef10bc73c404d809a3d3c31080f705f20132080c24705f10136080804d1341040e21783c8809b09dc08080f70c3e040c0268f6d04ca0b2415b861f1c4e04044d28549020203dc30f899d12ee26c40518421010e)) (q (ReplayFast.packedGroup 6 0x3dc08389a1062627044ce8995014e04c44d68f51010e195c37486c305fa26b44ca80a7134e187c4d4850709ee21e41eb8e09021317144d7410781ee188c0848a3713d628540a682f314823d4c13b81451472174c0558107086e288a083ca4113d617cc2f58f050ace28d452a854b020e3bea21bc04d124e076c4ea817704623f6c345427784ee0bce1798321828a0c82179c9eb131e28f420d8a23142a013449381db13aa05dc1188623147202ac345853f05e6093c51942f3942a02ac4ea8a01040a39b42e28a3e829b042407b8a37029a290450a89eb0be617ac31185d10abe3b0451f4277947a13145208a150c46174451f85c10c9905365118a15137a029c4f58231009a249c310814d085e076c4ea817704ee16f475c808f0b7614fc0e186850dd21a5c1318203040a256213bc42f0c3e09da165c42f0c3e16f413bc5b7011e13ba0a6c9bd147a131430f8a390a0e1ad2084c0f7009a04dc4e0814d04ee04240a282cb125a286452f8a59082e02ac2e180870cae1ba434b86c305e60f56059816b02e23bdc278843685e73ca450c42cb81ee053413b8109028a0b2c24582f3083a270409b804d07aa247c78689f30166170c0b581711dee13c402c839508921b3435286610a910f5607b814d04ee042431185d30596051424582f30be617ac2af8e9907a9122e4e081371442299c20880ab010e195c37486c30156013449b80b302d605c45368ef709e2171421bc059072a1122165c6230ba6270409b85f30bd60bec18782cb05e6157c74c84371e1a27cc133869f0db2197c2a44437828a0f564868f051e250dee04385c31cd50bce31185d30be617ac4f28a1b0abe25a450f42cb85f6187c0a2804d126e288453380b303b6104405589e1059639bc4ad8203040a3bf45088167091a13aa084c14d01ee17cc2f58623021227c450c8a5f0ba2157c431410981ee09dc0a685f30bd6188c179810913ee17442af837a82130bcc08485f30bd6188c2e8855f06f63b04534437b8c3e13141bcc64d0b3e23b2179c9fb0576264c174c14101fd0b2e4f082b9813a082c7374109943a131451089e50c3e17cc2f58edb02110ab610287c084ef053407b89c106260ab413b89f11432270c17e80a705e6296c0a487e684ef0ab404780f7062605343108277029210dc0fe82b904060dec4e0813705960bf405383d91cdd0b2e75289e4857326d415d897884ef03dc13b83d5059509de07b8313029a09dc16682b905d20bf416542b98c3e188441884c505710b2e1bc8a1c855b03dc189814d138204dc30f82ad1432270c17e80a705960bcc52d84ef081e131a179c9c3026e187c3108f91010e21ec41a8657020a1ba433a815709ee2962156c0f7029a270409b861f05e6122c1ea84c1139613bc1568621012607f44e2820301562552260c9c1014e0bf409b861f0982107427784c78c42024c0fe82031cdd130617e81370c3e13bc246c621012627d40fe82031ccd0f5607b814d091a0f541bc89f6891b187c31189cb138e13142e8848d13910f56189861f05fa130443d80a706f2131c20e813707a9130653584c50dad122e4e081370c3e27943198a2106f2287427789b90c42024c21582011436285c0ba80a91cf50de630f84c50ed50bce07b8313029a188c21a85d305e60b347a686210b0a272c17e8eaf10650bce50889b714120bf42e18882859f24dc2c28920829b03dc3118621029a093c0fe820102fe08ac16780af05e6188c07b814d049e3cea179c095085a17cc2f586230bae1a8a167c14d0c42093c0fe820301ee270409b82cf1432270c17e80a70b5239ba167c0f7029a093c16780911eb90b3e311824f0c4207f4100817f045605d410189c1026e01342d482cf085e0254056837912450b3e189861f05e6141c24589f3136a0b3c4fb448b826e2704245865b0dce1a243118a4903850de6026891b1d9a0bf473742f38c3e26e450e84c50a0e1ad450d414d829a024404785b701ee194a13bc0f706260bca0a6c0f7138204dc0268623029a24b44f88a0702f60b34165837904ee10bc260822503b6289a13bc2cd1432270409b8a5b04ee1bac32c8a59086702ac20a808684ef013449680b30cd61a4413b82031dfa3d24089854712dd0de65038a19009a24b43118621044e254c103809d03e61a443758659010e296420484130f7e293c21983f70f7a0f0452242cb940e0b3450c831313860bf4310883485931974043414d81ee188c0a682c913c60b341658379085e160c260822503b627a22c1c9e513c627cc3118621044e10244a283f3040e1efa1bcc9e3059a160c4fb42cb8592278c16680f713ca187c3108313136a0bf441884c5059627da164c0f7029a0b2419083788a93104441244c1806202cc2f985eb0c4601dc20280590782175c2b185b086f3270409b837909820b340bd858314c610442a44583898a282a2a4c0b3143a02ac04386590dd619ac34881f304063bf47a4811312e6151e05f810a898300c405989c1026e188c4fe8a0d141202ac20d84c5010e151c32b81db0dd2016411286c3072a01dc50783ef0b8a11121bcc61f0c461884113840906f20b342a484c11436298c10384c50f81152631182270c3e18844a48957098a1f0477281db0a8f0c3c1bd44c18c3e18841f987bf108e081c2628a1c86f3187c4a38a0d141213144b042c981ee) (q (ReplayFast.packedGroup 6 0x26042224793805a1e4a4dbc24d012926d605e80c115e926ce191803d080601dc2cb8374936318b432049af8086006a4d6c4210a820e024d5c3f3041601944d4cecb04c5269e2e18266932310944c8421f843e269605880769347113c24a846c93431434295499f84ea0c5a4cec2c31c0503d60d782ae81df03d400780ee933717e429a499988b639424cbc24d05ed265622d847c932710bc2dc499186560e321bbc58f0bad0db61b6801306ed263e2f98626931b00f41ff898b864a0dba4c4c45b08fd261e22d8480930b0d7c2414983836e0ad24bfc4930a0925f628e801a92f30a0418b49778a3a146c00d427d88b61352136c26d04f925d6283897382ca057c04a4971892618424b7c0e70565083e12f820e92d312643084967836e0aba4b2c24f12c305fc0fd495f84ea0c3a4aec50f0b19256e22884ca92b310743354957815e02524aac3231f9d254e1f483ed064a10324a7c953026a253a4a9c953178204f46114953827604dc09f8bc2929f04e409b8bf8929b0c7c1d4869c929734441198d809293009405183b500951a761c0869d0095251e0188074928b023404585b690cf018443381548bc317843134941828605c2490c9211c2524fe25f84e6927b24f420a841f1b4524f66df84131b4924de00b80c5018e0e4c2a7c54f0aaa17fa49ac6050c4d24ce197832d0bfd24c611c8e9a925f0c9c1b7492d9c221412495c5ed1c8d24a61e18058924f10543354925803e0ebc1fb892380963dc4031492184ea3cd2418c0991061247e11d8ef2923b1644313491b859a04dc085491985da025248bc14b10ad245607680f5018a0aba489c4f90885220e021836e90f303ec00b838a90df055403188679e2a19da431c01f022e10d242dc42f0f4d2166215839290af0954706485588560e42423c0511302110a41fc3b909f2014476c8154906b0c8c419c42b071520c600f8048904b0fdc03147e789f205523e2c32306dd1f0600c83708f7f180431347bd8462150c2e08e2503851ede3358e928f6b19ac78c47a784aa16e20dfc015037d1e5606e81a500351e4e23480da8dd70c8c1c946e9858e042a110c2210c4d060e0c181be8dcf277c02546e58a8a1aa477146e38a8a1b7e18d83808dbb10b404a46db86b2101236cc25505ed1b5e00a80c9056206fa2f2c5e50a691b4e19183728da30184366c64f0d83277c024432786520c9c2ff46bb8076088420180768d7304e4335469385160a8a33dc19f0cf61a4a35ac2310d630274014820b1d9d1abe21e83f88d533bb41c046a5825e3aea351c0a51dd11a7e20a8f948d2308cc7d146898c4238b2342c3b91c391876300861c8d0710fc1fc46318dce18c2340c6e70da119ee37386828ccf1b9c333466b8dd23cda314c6e90c5119a637486de8cc31ba435d465f8d4a1b7232ec6a50d99196e35286ae8cb31b6437246578db21b6a329c6e30da51936371867a8c5b1bac316463b8dd61aa231ac6eb0d01003631d800c8c6718d400646318c620032316c62d001918a6314800c886b028421a43d9825a0f6230dc6091c9d18662818e288c2b180430d45378c0614da159c60705650b5e31082d688ff181423f44cf8c3e133a268c61f09a1134e30f84d28a6b180c29a453d8c0614f229cc6030a7114ee301853a89071814241447d8c0a11f2240c60509010ac630382b0856b181c15a42af8c0e0aba2f1c6010c310b6631082d885ab188416a44d58c3e13520f8c3d303e116a63048e428b4b181c70c45878656385a2c1c0371c09013602689308acf01344974549809a24b22a3c04d1251131e02689228983013448d448d809a244a245c04d124d10de0268934886b3dcc0244433828218da1ecc0bf022a042a1eac0c301f9040e34981030d210dfe11980a705fa09821bcc59908090c860a2850302d90bce0a284ee859f140c165c14509d90ade70f84ec83e3021c748899f010e091c31082f901220bc430f85f30bd60adc14085b703e10ade04382470c420be40a58e91056d0ab635286c083e3157c1bc81f084ef1ba43344107813a082c014806082071b9c37586830d121a640d081c30ad2098a07bc04d1249021e026808701ee24640ea899e81ef021c02680f7010e3db4311810704ee0b3415681d5039e089451382cb020610d4518886714510b2e166861f0c42284c51684c50f8208144e942ad84ee0b3408380871eda013416582cf055a073449242ad809a248c30f86230c42247411282ac81f3050407c42cf809a040c6fa42cb809a0b3c4964277810e3db4026892103aa27fa083c08703a6041a084c1410129041e02681d1124903de49381d51445021e31180f7020e2674043810913520c844d885d30b8626c44cc85f30bd6157c75489ae8213021c08380f7134227041bf89ad021226c44d3899d009a246431185d31352295405584330b860f5c32b88c70dd2102420286c30062381470484f3135504264d68f5113420dfc4cc89c1133a013448c8623135202ac21986570dd21b0c084899f03b6265c2eb89af02ee171434583d5029b14fc04785b2821326841bf899d135a10cc32b86e90d2e02ac17d810904cd021e0838999134e03dc4d089c1133a1884189899502620bf4053814d04ee3e644d8841d010e195c37486971cde3e8c101859f1f5a07fa13bc9a104ee0f6436b42778596029c0988f5e829b) (ReplayFast.packedGroup 6 0x1ec4265810510c13cde0f583d31e0a257447344cb89961632782c18d0402024c1f68efb86663bea772c2431dc906360c68f049dd33ba43108ee29e5f136427e4efb864a14d2774cf2503d60f4c77d8ee88f6325743d84f2b885216da794c50d1cb93c963008a4c9e4712d47014f1b8c12157278cc0d50dfd228613c85d48d0b22843424f1781561ed2789c4290ba525d612689749e23023c0b84f0f8b3e2362786c37d0a993c2e0bf853a9bdb37b42674f0582fe14da781c4cf0bce3bf630f86269df725a44ae89089def03545094ef593f623ca777c5db05493bb61b4840c9dd706cc29e4ee992ba235a773c33f0a5929262bb8a489dcb093c2e84ee38c06189a76fc2790bad20364ae880c9db7128425187fa9daf113c513471f89461c7a534c0a514d1219e04d88668f2b06d43ca4931826e24c241fc0a5107d1b5e06186d69d9f02747674e8b814a3a2a507c56b0c1d21be04d886e8d7f0c7435f4a0d941e283276ac33d147d269e05589a69da702840aa4937885a24da711c0bf1c45019601480649a670ea46994a5d827229724e9c56b13a5209604f882493c7091c4f14ed18b22175a492c09f12491a7e054869e8d23029c3484e73882239ca712c0271c493b362b489a09383094c4e046d982961b624c1c2bd13053b1e14a82d49bdf092c6f74ec59d4a3aec03b4ec383f6093c12185d49d830fa41f3845b1d7f0c942404ebd83ba175275dc01100263ae60fd809307cd3ad62a58638899717642654eb187d20f9c19884ce9d5f133c2fe82da9d4b022c04681fb00320f9a751c42f049e0252750c42b12a93a7625585049d37182430b4e99895e11f42f78e42924702644914e958bf6158a749c29505ad3a46102837e8d3b10a412785b48c731a7431c4e8f868214b2480c5770ae215ec4804da3816208741434adf874636fa451c59f114522861d38ade91370b6c10886888d0b0e9c576868515dd0e9e1d38da2913315a42bb85751141225e44d8899112d1b4600f86d090af02b442b4e8b877213e42244947815a251a741c03302e539f622d84ce9cf717fc1938e798a42006a739c31d07e20f72738c2db05f138e60c28e388da302643684e6b805e0eb429383468b6705f40e445b18b62024c2d94e67846602ac6fdc5c51bf5397614585de94d7152c5354e5b88a211aa72bc4cf07d921be013886e93df029c558469583e61a544f74d458c96018a66fcd571a8a161466f4e5193120dba716c25f060936fe6df83af076a36ba360c6c10cf1389608d809b00c5388e013811901b5387606d86670cd921be08d886e9c3317bc23f4e1786ca266c2404add875a2b72699c3a11a65384e31f804880cb082c0324dbf9b7e363a708c58f14812a161d08a849c1307b46f04c0d81423032601c491180538160cc82a69bfb08dc77146998c6a1a626fac5930c4d378e0f885489b7f0eec6c943a787460ea41d34da39b460ee41dd8db29b4736ac1de8dae981b045c6064d3387362b4a688c5190a6d0e9e1d38dca8acb0e746ce45618aca17b42b04c07825e301a66ac01f1d65303600f86cd00c52c865908c0d02322ca2590c11b022a2c82546c59900e2103253fc177164929ce18f83dc94e329c453f8a6f022e29f2538ca7114e604645464a71823604545384cd3833214ba34ec00b00061a72664c28b144d321e012804b068e313631d86409847124c0a784fc97870e8c1d08af09717165c3134b818c760d125a4cb4919a633242a08cd496932d246db85431b712d262a2854b1bb12cbe28c8562964b08c434546398c72070a58ec5f90bfa063a560c0c5024529b60bb8a6b847e070a534c4430dcf1b9c3634a67806202b402c46bf88220fc41ee83450d561afa532c42d0719298e048808d02e129861ff8a5f864a0f9252ec4c50221296e09e8f6294b30ccc2ff4a5780820dc41ba8a5588f60f3a529c18503f52946214833307cd293e38c86f701aa1d7a526c6210c4d292e2578e5094930cfc523c50f0a5129160a189b694870494091803900ed290628c8534947f15b451ec50d0a51262e29b85350086262a51cc29901c20aca51bc59f0a2a162251ac35106c6006a519c03d00f528c66998ac1073a34fa517cca5195e161465c4a2d835e088a514c1af0569289e28a85de944b16442044863825a218a511c6091c8d28862ba860e943f0d042354a1d8b1e189a50dc3d71bb9286614085d6942f12743084a15895611f2509c28b054928462d586591ec5283e1048205169128365978207190d14ae287852a9417049c504c0cf0549281e28781ed07ae1632502c45b09a527e600f894d883225324fac9f5182d27de4fc89f71716046459249f993f23022501c1d9062d2806303862693ff007c0258f711f8527f616f830093f7128c30849f99702046c58e49f7822a045c58149f596a6045c62642d183da0b424f9c18b031a17fa4f8c5ff031a0b6a4f7c22f1ec527b620d866a93d708f409f8ef293cb02c4109807693c702dc4f0c14301290ff61fe862693bb02dc4edc14501292766216839093af090c108817f03f1275601a805893a715e42ba889e913315bc2b9856b113114b6287852c93a30fcc1f88b04939b097c17f49cb815e2c2a4e4c20503e5271e00f83f300c5271626283dc938700fc07849c18ab207224dec5bf113d26ee09a80c1021526ae01489aa9373)))) (q (q (ReplayFast.packedGroup 6 0x36f46e5857b100a0f5c40c457b8af6200a275c8131002207427587f8902f116c73e84d3084e3e622bdc57b102d1fce21f84410fe5063677d818d05b53f1624d849d0ff53f0e28a859f0b1520b67cf882c9f83109c2764fbf8ac615740e385b6905b20b414a80e709020acc7abc45d1d33117c6f9482d905a0fe44108f571d323ede24d87109eaf20b474c882d07f2188452c8f571042206c4158817088213ea40dc4d91035205e3f98a1b0fed200e4018a1b102d20b61fc8fb701ce20b47df8717893a1c5a7dfc61110593ee618881d706253ede24085f91eb614e27dacfa705ae050c0914f5b83723d6a7d9c2950d113ec67d482d69f5f3ea477d4c59893e1d0262acc551afa13e462c4c5589ea13cc62a4fab98ae35ec27b8d829f530a6c14e801a9f4f048c09380af02e13e8e26c8df09f43090c0fd4a1d8c0628721fcc3f91f3f116c73e8f9d89a6109c7cdcf8509d93e661b28f97864a0f9a357c6030c420a6c28e85fe89d70f5c35743f987f213ac3b58f959bba0f5c3ac4f8b839a391a71bca1b119113ae2758e369337180c3108a1c87f31884471899b066e0d941af88b5112a0f5c1fc843d11f6296450588fc9337238c310899b11fa296447d8f8b116a0f5c51b88f70a3214e40c8868905120a8a52cc58f0f7d266e471899b11f63dfc45a83d7146e23dc28c8a590bfa1a2429c499b8b1e266a7c9c5ef08ea390a7c8c5ef08ee390a79dcf3b09013e2e2ca8f749f13158c2af8ebf885a0e2a275cebf084e13ac7c2c08f02960a127c0cddd11dd3d5e7b78f569d7f39f430186210c4e0a2c2ca82a507d6033c1988ebe860b0a9418280cf029e048a7bfc6030b2a29327bec693032214e22e4c25f0b913ae628c853880d33abc75c859500d125764ae81229ef7188400d829b1cf53dc619283ea9edf17ec28e8efa9eb7069c6f24f5786ca3d562ca85349e4b164c5264f0b847e1a2a72ec5bb0ba9228625685048f7306642964789807201ce058807280bb397402e83e908521ee472e805d07d210a44508e5d00ba0fac00c83e9012607ec04880930f113c1602c81e89df70b6c71582d69337266c52c4ef59e0a0b6a777cf350819017602e86051d7716445264d8f876e0ec41d28d8e9cbb39f402e4a5992e211f2507c45b08fa2624192804106e125760678a1291af14740d38536835714740d585368f77029c53f45db808600fc24045898b1e3bea265c58903f501762658f73099601741f484290f71132e02e87bb099621dc02e84cb12ba235c2ed85911ead176e1e983e90852176a4bac5d50ac2074c1e748d78996235a2edc5cf0bb6164c0cc87d492bb132c408495b8b22173a3ddc58f0f75254e2c887be89970174265859107d60fa42148593012600640fd80910f721e22338c50f1cb9162628e8f0a89973c94265858900ba141c7aa83ed12a6004c0578a4d00e617a416d897505ad162602e87bb0b11177619d84a11cb51626265858900ba0f4c52c8ebb0bba242470287e88bbb11442de82c71dea39fc4ae85dd0476034c264895b084604e408586710cb2283c2d54ebb91c627ec4784a599ee220b2265c05d099629623f0c11907f516263f080d507a6173c2ce8eef0b1139367bb8f4a94b33d541f447e187a63aec3f0497f8be217ec2ae47e180ba208c3ddcefb1eaa0fb23c4c2f705b11bce2488b0e80bb1bcc7b785930b22393402e858f0f7638142c987d48de7204402ec3d30f121bcc52c8f6f0b1e164c2c88e4d00ba1eee1458a4f05491e3632b86b68de73dbc2c985911c9a1e342c886f28f1b01743c48f6f0b22163c06a897e8f133dbc2c985911c9a01742c987890f761e341a08f5a8f7716442c987cc8f13163c2c987e080bb3dbc1e9878900b91ee614085d48f131ee452c87888f73164440347898b1e208a02ecf6f0b2616447268f6f0b260f4c163858f0b221e243dd805d0f71393675c8eae92fb14f429b836912f9176e15185db051216342c481eb0b3a0b542ea82dd1c993de6140830e9eef3de42eb453b8b9e3e142eb40699e9e0f7c75784cf0bf217f434482d70a760ffc1b4812500d229127bac5350a7a17ec34447db9c0a1f6a7b9c2811da13dc64fd8820951b0a0c2ea406980d22a322eec2a7054a177423885270c1d3dbe52685e7099d1af614186bc9edb12c47214f5f807601ea702c1990d2529661a0895d07f6082474749bf866229624bfce05117919ee4bf861080bb25741a08e7f04760fec747805f00ba05e433d89be9eaf0f4c75dcf571cfd3ae675c8ebb1d8a2a32772cee503f53ae600a80171d713d7601d80749eb703547acc2a50bba11c27abc59d0b9d3d5621485ce9ea70b7417f4f5183220a8a7a7c463099d287e2278a1e9e9b0cac21283e69e9710a42dd4f498516115622a85de8997132c16d85e914993d1e2f482da84f709ec2eb4f4182a21db279fc05903c53cee06f801a9e7318145264f3781220bda6f6c4290ba9282e24f86108f630d640758480899737b426580710f62282c09389c301e208ac0088f6e9417005400b820101260fb23d8c4cb1bda1ec403881eb07a616342ed8a0a9e0b07ac4ae4ee984f208aa546c0f1024d205600b801301e11ec63108ee30f6120360b881248f6307ac1e9880d07a607ac3d8845100e2049c0678471066e2a323d8c95d1029132e6f68ee903d60f4c79b8f0512ba) (ReplayFast.packedGroup 6 0x189a0fbc341067e221a0cdc19b03ee01a6034876c833707dc10685170335083e47188b507ae3bd20cdc1f7033608363ee8e051041066e14a819b101e3a4a0cdc1f70fba07dc31089530e5e0c2476381eb07de143c08983050b1a162c47d8e2d0b46083410781310336026c4ac8d44861318844a982dd060b273447d41f780d21df41fc81f70a1e3d2470287d883ef0fe40fb80690c421fec2f785fd08b6118c16b82db0612254c1828e4686130b6c16b82ed0c0229342cd8e3d136e0f7c26884d705420c241fd8c230bc50fe6390851703ed0c2616b8efb061200541fd41f783ee3e541fc480781ce0ac21fcc3f90ed51fe616085e289f7299c0f141f783ee0a5427d80cf05120a9439044fb82463e9c0478143050907de77d82db0c42254c403880503ee02241438e3900221a2427d87f914963cfa403cfb507f23bec00c80151f2211922eec62113e23bea1fcc5dd0ff617f41fc47fb9f3a133a1fcc2db07f23e1440245dd8bba201c22d87fa900f134c26783df1f35200e16183108ffb15dc523458b8a1e162a2eec2950bb91fe63fc8efa8fcb15b44d047158bae07641e546838682291a2eec68909f70b042d243fb8246049401c80f08217126c39e406987f6042c27d806887f71f941fd810a8997125c3a043f989a23ac47628ea501222032034c3f900d23e1426588050bfa139e7e084d289970fe403484cb1f0a13b4049808d084e0a1452184d3061217bc72343fb852a1a2474982db0b4a0c147498295101d0c1617683091486023475284ed09a1063621784e682170c14306810b052a06341fd83050c1a042c14a88fb0bba395443e45dd8fba097c7a98e9287f73dfc182860d02160a541fd818d8b1e06321fdc76b07f20c14306810b052a17744fd88af11ba0f5c41587fd0d050c161fd88f1060a200c38a43fb87f623f4182880310410fee1fd880702160a5472a480787f60c143908517852a0afc3e643fb9efe145c403810b110a1fa474983fb05ba27344884807860a0fe440388031021201e18284511006201c40d8df090070a544014809884e0fa2401c2c112cd1ff619b87f7836e14e23f2c2950b2a06323e6c689055d145e27d8517060a201c1fc87cc8a2f0fbc1fc83050a2e1f3614a8dbc8bbb038c0de82b28a2f208428b87fd0bba204228bc809105a1fda27fc0f111a50c1615084ff060a145c7b78617058626742f886891df60b6c29c8185078a079228bc3f91efe145a38fc2c312f11726688881d1c8d145e7b78dbd05120a9415180cf032214e4469803d024d0c161fc830500d23dbc7c284fb100a17f414e84d3084e0f9c00983250e3e234a182c517103e1724401876b0fca286c43983050f991f9646383d71f01172640f851707f213ec40c85c908a2332448687e5060a22022e4c8b111de23b43ec887b087e167c2e4481f8996188452c481d808614641b78323039a158a40bc5f11c8d200e28c85951006205a40cc8af119e236446e83d7146d203e40280890286290a402c2db132e0b5a3fcc011002a1fe23ffc3630a711fee2fe84631df600443fc471f938614e228bc4cb07f2145c46a828b0c2e182476b88f68a2f21f43ee8517060a23ea28bcf6f0b1e063429b82891ea113ee2ca8f7506d22072265c3f91efe042c26584ff0a2e2014407881f105210fc38f84fa8a2f285c28b475b811a13b228bc3f90a2e13fe7bf83f90216132c27f88fd11be24443ad88c889ff0fe4085806909ae3dfc26587fb07f227ec3a687ff087e13fc0a7895c8fff234430847fb92d20fe446a475b887e125427dc50109f6053c26b81251d5e3b1426844cb8b1e0fec03484cb0bfa134c2c48633884e0f9a265c2db05ae093426543058516097c182406980d21342085c10b0c6620641fc8969101118ce1fc810b0c66203c7bf8805103e11447d146339efe042c31983f913f6286c3ff463387f2145e4b4880a87f7163c0c68f7505360a7451a410b87f23dfc08583fb119a238424a83f907f62334227828b08d6289c19b87fb11d5115e0e2856287f738dc47e410b82160fec4fd845688b305fc7d0445787f21d6a1fdc3f912d2232a085cf7f0c6625a408541978b1e34420c9c58f0a79042e50b83f9072a044c29182c70f9e22a41eb828b054a0a8c0cb81930216176422b84590b1a18a410486a706920fea085cdf10bbe37a409c8517017e042a319cf7f0c6520b619d8e348ff714647be463387f21fec31989fb11e223242ee88a68c670fe43fd882d11f9042e085866f0c651fee46a88df0ff618426decf6f0d123bec008801906de14e2469c123024e02bc03b44cb899607ec449c01100320dba416c89511c620b42528e5a911706e429e482d916a0cec44a482b8a3a146c7d7481d9ede165440bc5350a6e0d547178fae900716540368eec8ff7129c44747f981e23ed23fac7f50ff6207c250880e8feb1fe476d84a70fe91fe63fc84a5101520063b9874909421d923f9cfa905a91abe0c781f7012915ee2bd8495093a1d922bdc6af093215ea357c8d3093e222a2bdc49711250fe61fc829509d7039c34482b287f320b41b2835f0c4213ac52c881706d60d5c1fc84e5104220ac40d87f31f6e372423a8faf0d5e184c6a444eb905a0dac1ab84eb052a039c15981ad1f5d13ae416836506be188440b8a1d06ae0fac19b83f909d612ec7e288030fe6)) (q (ReplayFast.packedGroup 6 0x196c32a4c7d98fa151464885271ab531f663e852719751e763ce85770f651f9e05487e698ab31547d54eb1806603c2757c0b302e13a9607f80fd0112003c02c4e79884a0cac1c94e558a8629b4346865f0af918f631e838100161a2a71ec7390eea054437f4913873e244a71bc3250c6538d61758ec711d20c3a718c411088938be16081b71c23205c1574ded884e0f926dec1431a8702cc0b64d399bca11f23d1c4990f4534b674d82c31bbe078267cc043094933762a585431a79311e16b85e9149a16641424c1f8156098c222865d0d412f1e01080bf022a0284086899b00952d6e1f88e6a957702fc096810c89eb13d40998ed294570c6c1cc8a1988d20d124fccc47188612445e349b199660aec68f46a9884205dc35449a78142054c76c804a931f26c4025492d8b1e0d7c520491b846a269a42bc5971dd5204e0a5885680cb027403241ab8b2e06aa081c23102051aa62a586a914d520061d78025009500d601a8e448feb09e40d781e88c5f25c4285458983663442251c03300b10dde020836e8607097c181436984922772166c08f012216da138c6030b1e09c40db898e84e3163c1bb827100e206cc774427186ee0b341b28270859b163c7bb85cf1c223d2c20242718b1e09c42eb8283097224b2138c37706d2163c46b827106ca335c29a85f91e7509c625e83771b7a28642c788d704e238440ff84a30af60b141788d2d1aa2337469c8d1f0736307c166884289472644202427186ee28641b4858f11ae128c28c8531058a162404582711e09162616281c913f20a0c0f044a38b1e235c6de84a303fe0ddc2c788d706d228641aa801b08c6134c4c680bb0226161c25e82c505e215ec6a38c1f19ba2d6c69c8d1f082604dc48d8239013e18ba251c58f0a6e06446de84a31b7a163c46b81ff0a6e0ddc1b48a1906aa006c05d84bd02261fd429f84e5058a0bc460f8cdd1a9e347c48d866d1e3a37f465981cb039e162467c8abb1a86028c6f647f58b1e235c1bb836914320d5400d84bd0c061fd41bb8355071e139450c84bd058a204a3fac0cb019228aa251c7f510023a9c2514a2b858a182c51585fe9be309c42d785d49bdb106c498488b8bde17c406643698b1e0da44454a198b1e28626dec3770c063aea1bbc58f0c060ddc0d9898f931e14da6a2c0ad00ed335e28d83570a6927ee0b3897886ef163c2eb858f06ee34440ec81d701ee3b8a1bbc58f0c060ddc0ec81d701ee189a1bbc27105060a041bb858f0a7a14dc1b5851d039227e6162805903c91796249850a86ef163c1bb85e493373aac32043778b1e0ddc2eb498b8aae17fa497c16702510dde14183771336163c49781b90a6207640e581d706de262c19189f9092624b6285815f125927e678089fb0972354469c8cdd16b62aec6a18cb308320ea42a28099046e18e21bbc3771c62163c4cd860305063c044978191037214c40d381d903ae35141b7898b053e03dc19183270c1614fc2598b5b1aa2350c69c8abb1a8e027c4fc492f850209c42c786031a2214dc2f985fb0bda147449781c9006e335a6a2c6930fe9335e16281e491630dac45849f181163c424aec04101e122164f88884837b06f44ae4c819cc6036a263cf3d098d25a64b4808698b30d942064c23840a0bfa5a1c35708ba120251bc58f0a6d286e46585d4941b283466b8b4304163202504c14b05ad16262c48ded07d927ee12181fc909b010c29a48258056209241ec17f03fd129e14a82b0894b0c9400d44a3894620f4252884c8947128c253497b92f6021a228c08908a1238e12a85ba8fd3238c3f449f185be21a24e6c3e10809265e23184cf0c66134a4b4cf1307d125766f988cd01ba0ac248cc0210095242e19188cc9073127462c44a7894e20e2475c0cb0bfd0bd6045808905e9238e0f6886891c336dc5e18dce91a30e841dd8ab4919f037400d48cd852e0a6400d48b186ae22c2465c08b011a16ea463ca8b09222b8a460c253039122c607388b0910f221c7d348b194720acc14b801a915f039c15a472d8e5a1cda454cde50036037c23f410b892a042a453c0c5018e17fa443c1450245128621d84a090f7052c17b44a1867612846cc42eb85d62462396c4990e5920b621583ce90571264383449f8932127c39e48298bfa11f2410c765092e1d2240dc4ef0a0920660a7850a90272fbc6a784911a71203e045808905ed202e191838e8fbb079c4ea81e08faf15b448547cf857a25e23dcc7fb055d0fee14e83fa8d2b167c7864671857e0c42275c6091ed9114604684ee87f30cfc51f419b8ad2167c1fc40698336203c03442a185160a84308419b901e066c2fe84511036124c23e833709d61ee438444eb83360a5434a44518fba203c2758e050f9e1f5c22886708fbb143c407819b052a0a2440584eb1e8a204a275c7dd03350a862498a0908fd083e2fc845d1f11066e0cd88211f3e13ac150880f09ca083c3078a210af223ec40c88948fb7147c73c419b901e066c3ed84ea8db7164436d44578a42115a275c4eb0d2b1a5438b881a89d713ac410c695101e206c40fc4990eb920761a984809037184434a48198b22017436d480f942e1a523fdc1a5036a006a3eec5fd0ff51f662c8840c8b8f0a542e3469583361e1a2e3c689118116367b5844287f314ac2e382050b150c261178694860b113c338420d8b36) (q (ReplayFast.packedGroup 6 0x2bfc7118e2a9d533bc43638dab082610bc58784f31c563a5657f8e3183ba2c02715c0ab0b8a1122711c4f3161e051404a822d049e094c57e8afb02f6371e2a281c29b7f19a45884dab87460e7c1cb8a6f161a160c582469d849e10a434e83e70032080479281fa9a8b08141314ccd8a822c145c9839b135a1e342be4331884e0cc244dc2d31135332e20b8b0a998717042a18c8184621a2c736817502f6080c7158afc8d1b076c58043fd8a7e0514215855915f62c44118868d012a2c2c0598a6f07762fa458483fd0b0d2fa62088f0887fb02cc21582cf07fa0f42346cb110ab22bec118853f049e2bf40bd8dfd0d161a3432e8be918ff2c2c605c4110b0e2c225f4c14508560e5427684f116161714208844b1612285e1f78f4c87fb0c8c319893b12720ff2370c2bb15e51a5e07d8af28cd315041d082350b86104c33483810d6e19642d546698b8608d42a084130cd21b842d54669801600142e18235015619a413182030a820e844ef8f1d0096070c5378afb039e2be41028e3915f919a62a082350b86104c34b86690b5520ee57f823501560e8c41d8afb142e2f9e0e68b00942f2bfc58885410746170c20980ab15f2008c02586470c92195c32e857f142e1122440c413161521fe2df8b0a90cb164452142918b2609e4148486191020b7c43247c790fe0b7c43047c38f8e0b7c3e14be59f7a1ce25e7c5b303d11c1e5e787668e031c1c37680d50e012ee65f28bb907ea2c2a5f2c3f707e22c225f1c0a50dce2f5a5f0c41309f20e7c2244bdf823e2f624ffc09913fd2f6601c80f297af0fc47184bd5814a0ee4373844897a73dac2224bcf9e321c825e5c85305be21da5e0c0b5177700dc02c4bb787460e5c56c4bab875a36aa5d4caeb075236b25d2c28103d12e86255850a930b12ac4c24b9f895611fa5cdc2930bbd2c861a0847295470b045114a85875236fa53cc5b70ac129de5908a8494eb29dc5518a75040a29e2551c20704122a8a5ccc1d50ac52e5e2f88e94972b081457f4b9395f2149c5824b91822e0552555c47b06e52a86727837494ef29dc550820b155525f62ca897c971f006400b829e971b164c3df4b8988c2134a5c3c0b100e90a460d7822481a30a4406882a4970b02cc4ea46258c4a175a5c1c23103852dfe052880096fb0fcc5344b7b8ade1de2515c02d14551c8e391877496f30af47bc4b758586257a198c331099a0fb23e0c0110f812dc62cb853686d310bc1b446958ae21a525a8c6030c4e100c2cb8f00969b04d4096813917952d0605185c51d892cfe27b8156967b02940508c448fe7006400887f2967700c46a24b3792f60c940434589808211f2288c5970b110ce6105800b000a1a1c78a863500ca068428883390a512cce2ca853c964f031c267463d8a8a18f241dc4211d6920de0f6883707ae20ea58fc0990095160609880a90b012c6e2568e4296332c646658da70a96371a58ccb19198615046664b198a8a150c6d44b17962e046408a8b26962f2c7c08d8c0a950b2a145834a879706045c5c64a85971e045c5c247b397222c4408b8b888d83046c08c8c108d6309542db4007829e001c23d850a8c5f0054075443586ae166a0adc0c10219001e04d80070c5e10d4013846709e20bec77486b1029e056c33c866701b6388c05d85071f062a1a358c4f105f6026c21a80270c5e1b040ad4435829e026c003862f0a1612ac54287b3029e141c2858ea1003e10d409686b0962b12fc541443585f610d23d9c09b000e18bc0a7850b09562a142838ea10f652a1602d892f0de12a0e2138a5e950304bc4d34a7d82622f024dec2bf1c05246e18f84190701227e00f804a8c5f053c28584ab095a18bc3a4809b000e053c285847b0a0e3a8408d81170d611ff63bd87fd0f051ece5408a85150518be0a7862e8d6b003c77146b1970a2e1c1d18a7c86f7052407f42b99d921a42003c14f0a1612ac752814f1d76142c25580ad08f624bc2838ea1016a0bec27884671dae07540ed8edb1d7a158444f800705720dec0978be717ca2f8c5ec8545074226f21bdc37b174e2e4c5d48b9b174a104c0bb85451e150dee08d8ee902ae2f9c5f18bcf17b219e42a28f1d14d90ae65f48ee91755001e35887b30462001c1bd82b9176d0dee08d8ee90d6a2f5a15ccbbb1732104c15c40078462246c2a58421164a0dec15c800717aa32045cb491b8462246c08d8ee90d6a2f4a48dcb95176a105c15c47b38f66246c5cf8ee917b9246e11a842105720dec63f47b397c23ba45d0437b846a0dea358c561010604bc58a86b11236170c35087b30cba2cdc22483a117bd1ece2b08b7b17fe046c3d946b1825e02045ea86b116f92c56097808117ae2dfc358c11b0d61227e2b08b15167608c45a68b33025e2c5c58d8b190b860e842a5889e96772cf459f8b3b1682170c1d0874696672ccc209842116e92d365b58b6f16e2170c7544b3396662dcc5bc8b378b86152c3bf4b338a8a18f453f83a116652c5658a8b4b169a2d445a78b37025e104c1d08541047e18f2774c0bd19013b8e00b83709db7053c75d850b1dae0754045808d0a0e3a847a1847b08ea0234302845109a60ff47604ec78032005c7634ed7829e3aec05a8316990304bc08d802719020562763c29f064d39be11782051cdd3aee0a78eba9d8b08bc1334ebb806e01641e2850a9923) (ReplayFast.packedGroup 6 0x2c1458684f9029a2c1c73c8b0b00fa2bec095808f16122ee418e84430d8e1b0c355866b16b608dc1188af915fa2bfc0bf821103f51b8e0a68b0701220e420e0c53f029a2c1c09580910382294c1c683230dc5070603e81c115f5294e5f38b0d14a62c425f3c14d160e04ac1df86e3960a00947b2414d80fa2bec5f38af3028e2c0c11e8b0b02822bdc05486e314de0e8c20986390a962c4c5858be715e6050457b80a9025601f457d8147160608f40a48b0f0dc629bc1d18ee10b7a0532371cbe715e63a94585841317ce2bcc095807d15f6050457b80a9028e2c0c11e8ef31de2052458786e3090a2c325f3c07d15f61244587814b0d491b8e1ca83c516221b8c5824b9387222c1a529c07d15f6252458783bd00a2277c4f58b03028e121c57949b593e608024a4c07d15f61b960a4814b15e61a9615d8b0289bb0eec5f3407d8afa01f41bfc0a701460b9657b824f14dd01f60478b0103aa07345378af91292191c76484dd160601f4579814115ee3a441bf8afd0406294a03ecb0103aa1374581823314de25243238ec90dca2c3c4ef81cd15f2333413b807d17262c4c57b82e504c212441028b071bce2bf226ec1471c622bcc583807d16261a944e042e5825605040a18af315ea26d458182e505be044426e8ef29c63051c0a586f315e5333631f89491999099e11a826692932c442be8091014625240288b05077a0ea4709cb0d12aa2c1a706c3bb014a2f9e20a8f648dcb052c0a28be680fb1b940a1807d15ed33360bd8a6e8dcb05ec3724be797262bda372ca6f160609045c98af7028a2c3c2118be700462be40e586e501462bfa5f3c145161e108c120812b1d66028c2bec87f15fd01f60bd814b161e108c095809114de02842be807d16212e4e43f808f15fe29bc58182fd046602845f38af91fb2080c1028a5315f921fe0e88b0084cf170413346e582561b94759457d89223334583407d8122023c537807d0476090411a8afd16062bfc0c2814702962bcc58781cb15f2008c02486470cae0724248853f090e2c1c5868955160a2e4c1da887f0af933367598487004a2e5658689551609299633580031c25216e0528f648d4b061457e817d15f21a942ac82631c1a2c1a352c18515fa05f457c801910b62c1c2488489161e2c3421789170d4a0b3c05c49638ab2216e21683928dcb008c76d4699887e056417282fe883f02dc084424f801605ee0ea8b0080172c440598afb12c6002c5868583049e2c1c1e1885b1c36275457e8013003a2be45c9817b14c9093e0058b0d0dca2c3c2c18b0512c62bec58880b30a8a0e6c18d841f07021adc7788e810d8e37f457e824f0d322bcc084842916162c247188aff015628462e28bd68d33002c58686e50de5002e5858a1112c62c44059800b160e10b442d8afd0d320254084814515e6121c587469992c62bec588824915fe02ac2e2868d02f608dc5828af9172600bc1028d450d320682532ca650a7e37f43438635160206840ee8b9492c7258c508c583161a00dc58880b300b20f04585800b160d258e5888afb16262c145088ccd161a0ec43468962999b2c4c5088b0516222bec6668963075a2c2a666cb11016627541e18b0b199a2c1a508cb110b823a524b1caf9172639523c6c78d0afd250e1ca83b5071a0c8c58248eb863a2d6a42dc42d0166093c04a8109028a2bcc5878487161a0f0c70d80131d7d1b661228aff04a62c4c11680ab082e170c50845578b863c5a131c559160e2c4404b808d0112022c1318a6f0166250c5858af715fe104c2e2822f040a3b1473642638ab22c1c588809700460ea4025863f0c8e155c7648aff045e081413185c51615155e58585570826105c58385591625155e05b8af71616025c0468089004624ec49c885b160e0e8c6d586450c9a258c040823904762c0c58985510aae23ac5798491161e1b6427682fb09e20562475c0fb019223aa4b1cec50cd5216e05b8af7161602340118b11077636ac29f81910c7e191c3248ead0cae197442d8afb0ab22c4c58883bb0b7e15f47458b9312aa2c3242dc179046e070a352cb0b1dda02d45378b0b016e2bdc3528afb0116216c5838ef50391216e05b8af7016a29bc0978b0b012e023404483a30922258c587863f0c92277c335865d07fa08ec5818b1310b616f474384ec9deb006404683929ddb10442098b091cf22c1a352c2370d4a0aec20a841716022c0c5878b131dd70c1c36c4ee989221a5a770c4151dc13b8e0288a6e9db72c040e68af89daf1a3457c49af826208cc33543fd84723bca041c07f0106104c2088415082e2c1c5848b0f162639e41b483fd15fd0c9e19389ae8dcb02cc2c181450a062c147578ed7160e2c2c18d8413072e2c44666842f012a08b4127825315fa1b9457d4ed78786215474d84ba9d8b04b457a4ebb87422c4275ac3811d5315145884e2382722bd2706c9170de536ae052804a999b002c5868583160a0c6c58986690b7e2bfc0ec8ccc801702cc6d584131c1a002c18f8b091c4610a4754854515f6094c04a812b028a050c5878b0309e6399c74a4ea98166104c244848515e62c3c0a0809506d2245c57a825315fe2c0c09b8afb01562c92706ce0d1c472c4c3348e949c1b02cc6d584131c460e042a28489090a2bec5798b0f04a605047064e23816636ac20986b71de23a043638ea91c62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c427984bb1619093e1278a5a8c7b051c537802300fe002c4a68b09084e3ba4587424f83822c4c0a38a6f001608fc15c88e915fa16d46fe8ead0c7e18f45838421049d18f60a38a6f1286051c77142b9847e051c537840f0b6a093c583842b084a2c2c5878b090776388c5f4424f875218e20e0c14714de002c1248b0b012a0b94207842d085210bc5838b09161e3e9435b8ef11d0225340118af903962bec4f58dfd16062bf444d89d682f7006c191832b160a2c241d68bd682b308d477941479d2a2c2c0bd807f00161a5c118837f1622093c57b812f028e2c1c20983a10c79051e346824f15ee04bc1188b110b8a0dfc0a38b0d0786302c7b18ec90d222c0c5808cc303b62c4c0ac8af8828f093c57b812f04622c442e2837f076e3b84587814700ae1b7c20b841116262c2448b81c116060ae436546df846237ea346c24f15ee04bc346824f15ee13e458684f7161e13c41bf8b1115f205dc36f8b071d4210ac1e1838b096a1bce19684808dbf104c2a28b248d4b104c1cb86de8d172c4c217868b161d1966216842516262c240e481850b0a2bf22abc3bb046a103c2ab8f6513a20074191801a860f21fc2158aff07260c8c582802506562c241838b0d07722f8c2e28b10860f3a8452e8b051cf200945848b1110fe2bfc2e28be284c70dfc4b5407f80fe2bd211bc42f059d01fe03f8b070afa2bcc379807f160e22041318b03060e2bfc32c800b06fe1a9404a857d15e604d411b80bb1d2e3aac17c82c7022212fc228426384c6230657d857d0dc10c1e1838b1304c62bec2be8af300fe2c1c5808491161e200615d8eeb16051a961838b130afa2bcc03f8b07085e1bca345c57d09222bca32cc3071626098c57d857d15e6095435243078b6a01fc583842104c62bec2be8af3026a08dc7b18e81060e2bfc4c58a6b14ca29ba183c57d15e6098c57d8b0100fe2c1c2108135046e3d8c740854b03ae29b457c4263802a098c183837f15fe16ae12281c8860f098c183857d15e604d403f8b07046e16ac5898b0103aa2c4453785411cbd16ae131801511810c1e03f8b07002a10844608b1284c72c4403f8b07110216d429f857d15e604d403f8b07046e2c040ea8e5f14dd01fe2be8af3046e200429f807f04c62bec2ac8b1316222bd409a85b51ec6196443f8aff0b8216aa131c57d15e62d6c2be8af305762c0c11b88010a7e01fc4b1800b1602098c57f830705de2c2c1728f8f15fa1a2c0bb889b15f1098e1318a6f00fe200429f8237002e0dfc49d842d07160e54784493b86fe01fc2be8af305762c0c49d8b1292c7091c1268aff15fa0dfc7c7426382f6200403f857d15e6093c57b812f16160b9429f8b0103ba076c57f8a7f15f101fe03f8a6f0afa2bcc1318b03057605ee0bd8afa84c701fc537840f0016098c04a825519962c4a131c05718fd01fe131807f081e005c4b14263808e103c2be8af30c7e3ab45858417082a020c5898b0f04c62bec15d8bb916062c0477580b89773200429f857d15e6002c15d8dfd160626dc57e4801802e20041c94b958c8a0142400cb0b05ca15f4579840f08562c3c09e82370cd618fc00b8487071e2c341df83c3160a20045374263882e098a5adc13515e929761dd8b1094b721fc57d426384c62c4a529c0930391262e1bf854b14fe3b5a4b1ce8500a124ee6618b1092730b1c52e45b585ca2c2a2bec00b01fd0a0e2a9855b0bfd098e00b8962846f08dc1318b13046a15f2131c237045a00540e48263085a2c1c2148b09063e10bc5878b0b010a02ec29f8b1107420e043598eab05060b1c52e8af4850708b400a800b04022bf411c82f91605098e11b822d002a002c04a893904022bf41178aff0506098c76d4283850616d249cc22d046e005c0078015127624e47d48a53039215462a8898a94a708dc11680150016032c2318af303921564583849109de2c3a11bc22d002a002c57d823f046208dc5898aff15fa294c0fd826d0b6d294e57d823d160608b400582f9047e2c4c2148b09085a2c1c18f842f161e2c2c04280bb058e2bd452e866d1de23aec75a49ed82663b824a4c01500161a5c29f8949038a2bea4a4c949047e105c1728fac929304f4097813b161e2bdc581842b13c51b9620b82411de50e362448af3090a0dec58741c1872a13e41728b110b8a285c22541598462093c57b80a7085a04bc1e181590a7e0e344c8885506320c8c5848b0f160a27b44e886a71cd62c420acc231014e05dc0e186871d0218ec0ac8b0f082a296a0acc42d0b0e3a841c58b09160a0c645ad8b10829b02840254147962220cc1958323160a2c2c2038bb9075a1cea005c14714de002c1ca814d02b22c1a0a3c00b16160534583809107720ebc5ca407d8786161a005c07d15f62c2c00584150dca2c3a005c00b1606051c0a58af3161e07042438b0c83830704537814d160e0f0c0acc09101123332005cb0b05ca0704537800b15ee01f457d812b047a0b24326894915e6052458784f714a60562718c3c3199b0e2c5f3c01300b1294e17e8e94929301f415d8afa8383002c57b8b0b05ca070403e8afb025625247848b0f047a08c427b80510c8a193417f81588dc71974221400b96160b940e0807d15f604ac005814314de2c0c11e8f0885cb029405482e4838314fc0a68b0716160704537824f15ee1b8c1e083c31622) (ReplayFast.packedGroup 6 0x6c6314867f034103ce00b801301e5068e0d181b100351e6616f87988313062414f82828fdb0b7c3f64a5b94b631142e08c7094b717142df8c4a847b347467a85c31a4908e611e823919491cd63b8873502a21bea525c1911d4d27ae2f885e90bee17f44da49e181923cc24edc5fb0be217dc2fe89f31ece3a242af49d38122024c7d482ee918304b446049d1825a2f1a2b9c0250ae5272e0548be0938b0e845db49ab87c22e224d4c0a300a1262e20c8a7292ef10ac167496381462cf24a4c01f163d250e08a8aba86cf047c1b346b18bd617cc2d88563085a187c71386b1010d1abe14d86ae927702744d547cd852a1f32410c0a312991b5e00786d6893f127c41046f386461bca494c5870811249e5e781e6920302bc73448ff807e3912460c09b172122ae1038fcc914b00f419283ff06e1018604e89a900c1226e07280df0fb5226624c8e32912f164c49a4893903e01a2446ca4b0bde393a440c27f02c60c5a43fc6091a220734597486b87a21bac1e742b7828a0ada065c0c3019611fa432c58706f120ee30485191a223e2c7c4481f8b322932400c60317151d76256899c8c5b069c13d44cb86fa364a19cc90f0b3e24420cfc09919a903460bb820b00521a1c19c8f150c6a18b408380d1033d042e08584cb0eb91ffe0208aaa8faf02dc0b8471b971e24ca370c25103911b7e15785f10bc51b762568e028db3104c222431380560d14648806284e709cc18946cb98f6323c15d8bd083ef07dc446833d11551a6613f83168d2f04bc0aa468f8b9a189a346c35b16651a2e020881506e519a6499838a8cb3005400c889312fa0dca31ec4eb0c12299c7908e4716360b0409280ee8c730fdc1fa8d728b6b1be43b080d50e3515f616f886a8af3149c0278c4d069115ce1d984f51db205322abc7e71cc61e4a26ec41b13890f76092803902450e3601f803b024d0dfe59683f518b90d9e0578307807201d2172c81705610b8e499838e8553181c72382a90bfd0ae671e816f18a101fe03f8901057215e42b988fe85732404482852312021f5a159c01903fd0ab62c9886484f725dc29c42698b2609ea131c5390bf60aca130c3670901095628c87fe847f02c40f342378b3208aa0f9c017002603aa0e1c42713b5020e0418b4f166a08145a341c183821dcc24a87648383127440f41bb899e05f62698a091f8105ee0a584ec82b306ec07482b2828f09544f0413f814e0562042c0331251001620a809f07e6131408686730cde0ab432883dd000a018a041c08319b6082464640838416081c64240818152249a03fc89713a62264452400b807a1292001c00315f621fc0a3807f027d000e5808003047a2c0c11f8b1300162c2c1188aff028e29bc03f8af7010a020404b808315f2008c7dd86450c92193432e8b1107763bac58784f70d3e1a645344083800608c40eb8afe80ff000c00580b715fe08d4589857d15e601fc583838d09222c3411b8b0e80ff000c1178afd046a2c4c1188de715f5000e005800300fe020c4e5407f828e01fc09fc0b9001501fe001857d15e6332c5858b13082a01fc5878afb10022c0203fc881160e051c5378415082e2c3c5898559060d000e09f800315f605ec57f800b012e051c5378eb3003a0094011807f1609000e09f800b012e02340a38a6f0cd63bcc759863f1e3a000c02881c3072a0df429f8b9282f715f4579800b016e2bdc0978b0b012e02340a38a6f0cd63acc31f802500a205ec58283a31c2501fe57c817d0016022c0a38a6f00fe072429f801b094a0c8c5848b071f1a2c420bdc3b900a1002e005813f8afa2d6c579400b961605ec0e0800b15f608c40a38a6f06fe04fc5828025075e3d9209fc17b027e2c1c0e0800b15f608c41bf832303e63bca125c3950b0d07ce09f8b0704960e2c1258b0b02f604fc58381c100162bec1bf842d1626170c1c7853f03e63204581424b828e29bc0e0839504c507ce00588c082f72c2c0bd8b0f00162bec2be86e11606105c48b8b1282f71054585413f961607040058afb0462051c537837f0746104c75486388017070412c814714de09a41298b131616002c41d8b068017002c13481c713220ae2005c26904a62c4c0e08b0b0b86105c1258afd04a22c0c116837f028e29bc03f800b072a07cc57c817d1b7e2c1c588813f161e0c1c29f80fb15e604ec36c413f828e29bc03f813f09ba19ac00e86c302f507ce011820502f2012c31f86470d1e3b240f982e504c20b8c2d0866a857309a41258afd04a62c4c2c28b0884d32c2c0e0800b162202541348659160e19a43454269828e29bc58881c106fe01fc0058269160e1564215842516262c3c58481c501f60ae42ab42698a7e103c0a38a6f077607042e2837f001619a4589842f08522c3c5848fa50d6e3bc476486c71c561a7c2788af702e20bec5a0826915fa080c71c42e5845e351215cc13d15e5093e01283af17c5070657f8b1114b6070400585430a8a2c4c583824784921b720e0c1c11626051c537800b049e0b9457d8561057223a404a8afd0b6a091c6fe8b031e3a3ab431f8051028e29bc1da83bd160a2c347508ccb13d62c3a172c24f03822c4c0058f6105ca2c1c0e58af90b6a18f2172c40f00fe10ac1c4838716162c3c172801d1292006a172c14714de2c2c1dd85bf05ca36ac32386490cae19742bf84490c1a)) (q (ReplayFast.packedGroup 6 0x143c24c492d8c22047461148998bde115c6f2476d8aea12743b648759a3a346c6908c17000a2d4a024c4c5009104765ab811c90e7134c26885fd1411212e42787d11c1221d229dc2bd10450a962c8834d080a273471383ca823b0474152884b0b1e14ec2e7484b823a1e042b5877c8f1f232c5464717850216ce0f481e70b660944187411d941604743c782a509561c5a411c0e7169e0ac43d8c361069e23323c8c87305be212a36dc713036a069436d478f823a1494505861109261c5e6f889730b5a0e1c4ba4713855e0ad407188cc8db7233c46682b08a4b18340e0861085f30a047bc8317028637c417c427381160224046816305f209ca179c34d070a0f2a0b4c7db0ac504761528169023a282c17986110db6149462646db89262f946294525852a3a74504880485e705a439c42a598961842142c27d0e45066601f801a82d304743e78b79028637c42e382f8823b282c08e892d02d2065e57a861082d304740cb81910d250476292879114160a940cc852502d2184424985df17423a744cd82f31be231fc0a780cf05ee1fac08e834f08f218cc14284d30f1e1fb462941698a4a282c0b481988bbf1c5c30841698c2205a438b42f393122e8474e899b173e0bcc72985ef0bf23202292c1990efa0a2c1518525093334442ef4169850212ac5d0899b1be217540b48d0c833322640cc871909320a940cc8e8f0e2512660cc84991046149c71942a594160a942c883590db6324420684ab1e6a0f2c1c38e27130e116c79980390f6213b459342a5854a226640881998d260a2c0cc42a5913234520ccc1990549345650587d91e6a25c41e84c9186b21b6c4cc8c9089f7164c14881af04f2377c27d822a9a2311341504b3386ca2cca686c5ad01292d0e0738b4312de3a6423f4a0b94161d2a2ccc599126933d6228850696830d5c14b8c2095bb2d041488eb7010d2a165428d3315ba2b3a468c8d115720ea469b4ce994ce07a2473c4d911cd226619b8898962706dc5894c8f8fb6157a301c6030a62323a66dc08d050d335e12481e699ab0d547aa4ccd914e03b2665c03b007e04a2661c519165e0c8c7c44c5186be330a33dc67b1eb611f259ec1910cf52cce2ca8b3d1666037c6284cc3895628547ad867a998306e40d3801a9923389c1e349c39386257429c467b8a7217e423e451d8a72098c28d851d184114ee29d842f0cf5314666b86030a6a17e42f985ed18a11dbe3918d4e8df31be40a8876e991f11d42ff4a658c660172385c4d911ed017e37b875100be1c2a3a9ce8f0ea5293e24c876092b7256c2c88e4d14c922a61a788a88e0305745214199949e0664380475b81121d6a642c03d025132062d6855c98ff0d841e8803309050f261e485d48c4b07d411243c9879218942a84c718b222992610c0e9184131ae1918ebe8b13162423f4c5390320c02628c8ff0901313624c876692e725cc2854c4b893a1dd2611c49d0ee13086070801a981705a434c4c09852a0af407a4a6f96f21f3c421c1431cb205b2417c0e714de11fa2bec8430afa20ba421c2df1085297652e8632980f27cc0ff4c058d6a2c125abc5931dbd225e44b806894431d1c3a18a210e910336066826100352d566028b5707e60fc45aa4b579a520fdc5ab4c0596b235041fa8d2a97f308bc6524bf782ce039c0914a0f941e28125facec706e12fbe0f28bef03c12f060f28bc103c12fbe05a805897d32e3c33447118de203543884be386821cea5f0c60712392f6615e8275035e2f62114c6071bd501c62cc807104512f6651481e91e420c5a5e8cda11b2e13146134bcf80f628cc01c848097932f6400d8de5178f0d4c23e48cf81c6233a34ac5150d292f1625b83ce977f0c6c1a24bb997720ac25dec59112692e460738b9092df039c4b78bb98bfa11fa5dbcb1b095a38625c9c0c117252eae25f83e4972712fc0864b9192de17f42404b8b8b2e24d25c4cd8d198215146b84b5d85be308c6f04b5b81ce120a581cb0317f108de0388236936326c45f74b4f81ce2d1e24085fd05612d062c98a0095bf124460249c596062fda2b2c9c515da15946d7424d849a27aa4e2cadf138a2b8a59ec5951c2d0d6e1ad8f54966b36346bc858519d12c962df85c51a292c8e4a3837986f23cd258fc3c110152c4e2ca8d1096230c8c1e0808d07152c3e1cd8baa961b367c6d983971b952c2e05580a918852c266298b5d022e30821bfc37f18d52c1e2c985d6960b37942404b03960612442438d6a960735b42448d8296030e144bf4aff8c3e17fc231c46308c2006a57ec4170b8611224cdc50b028a1412024c94313360122558cafd1562170c5764afd8b7e170455748c7918e2bc257dcafb025a04d45e24afb980e2efa53eca7d026a04bc09d8c0894fb29f40968137179129f653e8bbc95f3012c4a480210005284621483e68f3302ac1d68a108147028c11a84211d651e5e3cc879695ef356466e8cb695eb12644084af39b9a17046864abb921e24442b48908809300840508048955712dc1e34a7f845e3bca539c8390e9129962eb8409016229924fdc2bd13f529be2fe845d08be1fec4b74a6d890a121c5fa4a6b8be217ec2af4a658812273c2024a5d83e63b020b5c08d012205aa3f7c42914bd1fae2558a150906117c075478f8fde1e3c08287ea8d8301947658efe8cff1b0459681151645) (q (ReplayFast.packedGroup 6 0xe7453981df074e0e745a380e9095a06dc0d2816100fe24d421b8a010aca01ca0b0c39d034a0e9c5a380e907f206dc23b81df02c2079c13788950b0e01cc6f18a0082c306943e782ab0396071c18b830f02c239c23e7c1fb03fe022c04780931c6915962c3856514410e9e1ce83a7055e0ad414b80e907f21f3c1d382af073a17f423e89cd09751f3e23d8517864626921d3c39d074e145c25d87cf16f20a044b98e1f0286117c2ea847f0b760aac1e44517932e0e9e1ce8a85149e145c41c81b700fe2244577897510160e9a559ca3100e52a161ce8a4f0c2a06dc0da81a5150a0fe41918a8d8d0a2882542c39d149e29ce22f847c907320e453941ad835a0d5c1fc41df83be0e72527c4bb0a2f145c1ce4a4992e60c52518c5870ac925d653985b11146375a448c995112220e44ba489194e622442728dd2945b387c18b43f9919a0fe23aac43b08821d5241cc839093528563918d5491f307645c2831691b717bc19a485b90b63d9404c8b58918b23142a185451a7d231665685411971128645988c511b6128447c4a0b995a280e1d18cb0933715943a54559857e0c5a1cec39d133615643e782bd13d73c8415a49db9b3e36641dd8ad4939b0afc70849af80820dca4cdc39d0ab2076c5c289788ab30af44cd839d0502079c2ea8559134b1a143a545598ab227624cdc39d09720afc4cbca230e2d262662e8c2716d2218c56c42bb9a422fc415d8cb4930f10341f4439d873a183424f84b9023a0af46a849759b3e25d4577498586de0c8c3424983802e004c076497d922a0ad24bac3af1b9525ce045808f02d9225628f85611e560cd222cc8950ac508461088458912b24cc00d48919122136444a49718042007c001493583ce1b84187419b83361d1a2b2ca850ac9210e18b8843061d23be47783bb07522daa477c8ef07462dca496c5710aee240a039c59b00e6101a489c1cd1f1123be6dd8da70b0a33b234ac69511de0eec1d68ab291df2afc1d78d3091a3275402c80e90569213e468884e91cb11ec422c3531089126e24d87729163117c23e847f06a603843dcc56f0f7103460bb80d1170520762ca893486b30d646eb8d130b86372a28bc8b1103a145a451c8a30e8d145e4588e9b0b62145c3a388a3057e08dc5f988ef0ce2387c15b88e491df099445588e59aae0e442488d3e916312b44de481d857e380c40e8784909f2afc6a583a31a79207674d85b10a2e0afc74d881d0ce2387c1c88e470be20abc1588b8508f6239228bc1df0a2d207674d82bf11560e4472385f1055e0ac40da847b11ca386c50147d1916223ea382c5fb066914862fd851f0a420fe661082b0873b0e7424989bd093d0e761fc8749057a1c141fc84b9103a0e7442787648e0b1e0c1fcc3f90fa20afc5118e2f17b2066e3a2870503361d0a3e8c7d107f12396518859f0f01213e524877c8fa30afc74d8e2f0fa2213a45cc5710eed213e2d8875f0aee3c3c6ac47d1949218923b1c84f03da1f421fcc7470ec63a6c717877f07f21de245bc1ed0fa522c626c88ee9157024c7934265829609940bd48999a7e32e42a28d58903b0ce440e489780821ffc00b80ec90ef215419a485391a2183a34acd4b15720ed4695426b84d60ad22ecc33f0a52176423546258ef21a543bb41a3803209e40d185930c4921162b782b087c30f84269482b9c2a017240ec5b11aa513a62c784e8858b06dc16247eb90aa141a302c59304f2181479282f115ba174a398c6f71e821cc23f0c38f065a11f22b7c5fd0add1f5631088968f4702ac57e476d8bd2276a3a6c09911551c0605487008cf702a433d472d85a625f2162c8b10589146e00b899685a7146c66a424d85a609322bcc45d1039008e0118578820705dc08146598022196238ec0a7135d02060998080800b04e40024719815e2d42380c413122519ee0998b3e837b06f4389460f9a6234f41cb8d4a893b12743d1439d857a14640db87f7130609ae0208914846f0f5407e82990561077e15e8a2901d2302413a81df1ece183a100cd6f15960e746b1407180e208dc135820083bf03d40d781df14ce0164516808b13d5196e19f833d0e99183e0d78ce914590f2670f816d01660f240f3406d867e0cf4422404580da01122efc1b500820ad22bacc210ff60ad22b7c29718420984466452597320f2a22fc2bd0bfa117c28ec45d0f71126608e860e86b32c9457941978c46229c469411d823a15d43be81970cb6282a1a4c0890e01065e0cb8524861b214c43b8e090fa9065e505830d032e0d2408e8c510c22124c288860d1056390439688191c590d265058c5106910c36505830d189a18421a4c11d0ade293c308430d86be261450a851d01c211746f942c581ce2e447ab84808547052c08042a19996087610e89a48197032c07e411d823a1e120cbca0b05460b141508c51032d0b1615082c50aea1c62162c2a1023a1c72150c2c5069215d42b782550546282c2558c7f023a183462887eb0f5a0cdc1ac8a13054222e4226845b11ca22dc3f08de8858b09541518a0b095631fc30687eb05421a4c44c8de503220f040e281e503c60b14186850a869304741518a0b04aa314424c42558e0e284a0dcc1b904a90a8e2ef852514160d241af82a28cb70d7c4b8867a869318443b6892c801b003432d8348854718441458493167a0a8a24cc28b0ef2) (ReplayFast.packedGroup 6 0xf1a18ac8d3024e189c1a6845e857f08dc15e804d094e001c26082b1036a233412b82650be2391c2fe81b7062a0cac26a88431ed20afc1a4c11d15750c5615e804d094e210c15e80070982013415885f11c8e07645e287b10795095e45585fb0be20e147df4237857a013411b8007056217c472384c1035e06d446685fd094e06941a48823096e070421a825706560e0c175831502ba13b426a876e85d709bc13f809505d6131a12bc4b7079a07fc2d884630126095c0e7886a88c7070425b81c913610f360e583cc886b0e145cb81cf079d0d2615e804d046e001c15885f11c8e13040da88cd0bfa069421a846309ce07241a481d9079a242c1e84349862a0adc23f84cf06910f360ec83cd069e07044d844e78bf617c41c28b971f7e072c5164463857a013400382b10be2391c2fe84b70f62120221ac26f14910f2646488df1d1e242215fc2fb03b20c2c272872316ee2bc463b8863185d013626081af057a013414089791ef20afc034827384e622ac0a385d4857f0af40268f7912f2050c14084c1055606d40d280070c0e29bc15f86210bde17e46f28ccc857f05b44b983c900ae249a026c4c1035e0afc03484c1035e069415f88cf036a0134175846307c1013615e82bf01ce01344ce83498382131a026c2bf01ce13041a4804d036e064424984b70ab2053c21a84e70efa13f4766869889cf23cc42e88d5089e143c5cd44358fa213f43b843e38b3e240a1a4c4c1057e1e540d7834908c20bac1f0c4e7099d0d2600382bf0a760af451181c1096e131a15fc4c1009a0aac0d782bd0d12210a080c1e70ab60f32026c4c1035e013403484c1009a1e54003853b039606bc15e8237057e26740e084c705d604044d842eb88c20f841a442bf898201343ca80070a7609fc13782bd096e391c2f782bf05d602541f184d285d70574267814b0ce10afe15e84c1000e013429d84b71c8e17ac0d781b704de275c3ca827f03b2181c15f8435012a189c1c182ea886b0af426080070a7612dc27281b7144602440ae8df90f0a184421a832b19bd10d615e8e4709ca17b42f585ef000e10d41a68a01024a117e2008334886b0fa466f42eb9082166a15fc2bd09ca2852026c4c104fe07640d281b7036a0af400382fb1ed2117c3fd83f9018e171c0268e9306160bac2128387085613543c282bf137a0efc21a87130ef910d639189891b8a2bc46178b7718ee373c1f88c0c857f12dc0e0876e809b171c22f82bd009a288c15f8392809b13044eb85c708be1fec06382bd035e06dc36b81a5036a0fe40e5827f04de07640038607096e07040268d51126e10d43058e7910b21352305c387012a2c9c0a589b0886b070425b8e2709ca04742a8843485db0bb474945c78982076400383cf098206bc30582b71f72171c132460b898206bc2e3860a8e2715a43c046118c221a642b488e68d331364476461191ee15a4479460b857a13040d281b508be0fe425b8a230ff6031c15f8df91cae13544eb872319bd117e26081d9055606d40038607002e03b422f834f0c22267430583cc8c2313040da801701da001c257845f069e181c15581d90796182e1c28e79065e182c0f885fe8acb03dc2ff455191fa13644784549864a39e41e344c789ca1dba260c2bd055e17c41dece47073b12643c3437393aa016401982b486ab26d411142f98c3e188c0438b37130d07c60438549098e072c0f842bf9156387c33842a1898a2b9a0b0c16109820ef41d883b715a5059e30f896882c313040b083b307562bb20b0cad907723672071cb8513d5001e00382bd02c223e415a4007857a058400380e31e421a6402c416186e638bc003839d06aa0dcc0b082bf054212d42a8819102ce141c5118855109e0be22a8c2bf02ce1c4c15785fd0bee17ec3df81250806100474d88770a0d0a864728b4e82c3001c1b982bf02c215447838167056a0a844974551800e038c1b98161057e3c1c0b38551043a04922a8c2bf1e0e059c15785f70f7e145e10f812482c3001c1b982bf06aa12d40b08b4e86e715441aac9bd000e18442b282bd06e60d540de43738c22145c02180070aca0af42ef837306460e7454645df81ce211228bc0070aca0af415a80dd0e5a184415e85df000e25bc28b83728acb184400386951686127c15e85df130a159234ac82f06d918460038b5b093e13042b2c6110e9113064ed84c1075a0ebc57744c195d20ed46e5439d8982001c1ce85510aca0afc0b0439d937a130400382710d2a039c4b7839d08fd1a5600382710982127c1b6804d17c115964fd84b48aa3001c25c8bf70975130615e848d8d2a1d2a21acdc31baa16146794007857a001a1cec5f508ba010c5de837084f71d1c39d843f0e81098e13180e904f5001e1ce800711a209fc0598316874f13940ef87231b910be63a387451d9a1d0a0efc7550ee210f43a741619c8e380c2f8847b0561001e1ce81df000e0abc15a85f7052e03a450083f902c20d4c5a08ba50b3505861ce8007055e17dc50082b501d217ec0ef81e9050214e4559874a800f0e740038b790502117c263816103cd06b65058aa882c30a045bc81a50c0e1b8417c82950dc215442ea4007873a058402181ad03be0e741d38161008610d40d28c0b11620fe403a859b064a28042468087000e131c18584c0886b11ec15885f7119a239421a8a0082c3)))) (q (q (ReplayFast.packedGroup 6 0x2b246b683a31af90b46259857b09ca15446c142bd8932221411b42bb89321fa215cc49911be0d2434188c8855707a42d581e480db01b42be42938aa213943f48ce6846f217c149823684c7357c67282630ec60cec19f88ba84c70cf419f88ac846f217c16887de81d3098c3e9405380a608dc074426b893208f62d8823c81d309ac0d78fb305560b94026826b035e0aac0da81a501d203b439480c703fe380c24982bb099e135c15c42bb97ca0bc40f6c4e50e461c3c0f68ce6857338f427e877485570aac14a826b035e1a22155c2ab009a03a45f282f103e10aa62b4878284d703a4157826b05510aae07484b6855317ec3fb804d0b4a0bc42f8816f05521fe45f281c11926357c62b8d850a4e1cc2154c5f104cb391c25b41f18382347a074c05303e203a40d281b505520ac46f28264855317f4155847e84cb30841a7847c83e3014c15780e90f6220a2074c05300e712bc1ce405f84f20a447b381e080a701cc02f80e30a16017c1b98089009a014c07481f112fa06dc046880f011602d425c8aa31c8e17c415889830ffe286c1324299872e358a140c3a107363572132c3910b7210d42be88a31a4907c614a88048327023c143892680bf017c03dc29501ea1f3202fc05f03260ac42f885e300be01ec02682f104c9064e02f807b009a0bc40f88e2f036e09ac0c98eb9093216c44428339093e361a0f8c07b130626bc0f842739aea33942c28d8684cb2f9424f8d1e84c70b4442841f18e96058402fc07b00be28a40d78915002609ac25c8aa3071e066e429874a80bf017c15a82b10bfa17dc2f885fb055207c202fc07b03e238bc44b81f11546017c4ad81f1154638bc0cd81f1154638bc03d862504c6064470842638fca3b9c3b04201809a2f9202fc1f1154638bc026849300f6391c2f882af032206d47af80ed002e0e3c02f873d0e86287c39d405f85e22f9410082630eee017c1be8b6084c715b43a9876080db1f1c43084630a1a14a476a833f00da0b7c436425f910a08f619c8d2483e312e403dc07b035e03a436f804d00f618140748a2901ea17f423e82bd066e1d2c24c87fc81d301cc070c4ad073901ee03d8bb900f6038411e847d03e2097c5078e0301d1097e5a08966847b17f428e41f186a61ee203dc073095a01ec15a82b1168e06940db81b50bfa0a6425288e509a603a624c828080ff141c404887680f711ec2464073809a01cc07a85f100f603a42f1807e81d312d403dc07301ea17dc0d785fd052a17c41aa87f5052e28a4610807b057a2f1c50785e30bfa0c5203dc073145203d414b8c210bee06bc2fe82950be20d5402682f108f61d2c429832b140a13943918be51afa35841d78ac880e701cc03d804d1c0601fe2bd82b880f712d4039c7cd009a01cc70184990e4e0a4c03d407380e601fc158407b89322f9438682d10e4d01ce07481a5036a0fe400b807308f607c479a807b04ca1644202874b1c4e214a0f8c0e9055606940da83f9002e379402682f100e6181c0f8837303b2073c04685d505f2232c290840b08b107c623d82ab002e069402682f10c0e03f43a5885306560cbc0f88a050bfe139420583910126072439182ba81d30abc03fc5f11c8e12ea039c7cd009a01cc0c881a5036e06d46f283f9047a2f1c0748e0300fd03a630a80e8847b08f41b9808900e606940da83f9128a073c5338de5036e064402682f104be0ac4535875b07c22c1419b82630f8e15f4231852e80ff12643a5807f1a9622cc139425f8112251404681910c0e0aac23d825f08161d6c1c883e105e2098c1ac857c84bf005c17882f9137e323c50284ed04be098e69182571a41097e181857c847b01cc0d281b507f2097c00b81a5036a37940db804d05e22f940748615033608f423e425f80e606940da83f9036e0134131857900f6097a131c073036e06d43a5860708f6098c2f5840b0c4e166c42984c107b60e42205c6090975098e23d8073055601340db81a5036a1d2c1fc8de503220bc430382630606122c499885286071f1c43084631341098e30385210ac901ce02682af0be201cc13142bd8bfa2d0423e42638bc603a211ec4a506a628140ef84e5057903a65f284990e1a1bf43c187730e6e05441814073855e28e415a847b00e60dcc13185f70c0e17f42f88c07128a299c044804d05e202d42fe875b07c203a411e42bd8e4635f211ec23d0fa23482074c16f0f2e0af43e88b0880e70ad423d82af052e28e42ba8263056a1d2c039878903d101ce15a81e9009a11ec074885300e60e44175c09319b501ce143847b05e2214c1958389140a01cc20584ed17ca1c8c17544c1880e264442943558c0e0dcc53380b501160d52253c57d1a3d118e430856d0f8d117e36b80fc886b0d6469183a79a320e8468e435990c21f1c2b6860e862b20e425d8a21178e0e9a175c1df1af90a1e0478089050d097e5f282f102de1c3c4fb86ef0de21bec37b81df04be15dc2e542bf8df21cca15ec7c70afa1f0c2bb808285031da4393877b0eae281c38642738a562412132c9ab0035095e30887d0809b013415e8007046f18741ce404d857a01342538237050225e47bc827314dd08de00382bd009a0ac42f88e47098206bc0da88cd0bf617dc2fe84a70c0e08dc455826504ae1e9c15f8823096e0704175831506560d6426a89110fa204746e943cd864a) (ReplayFast.packedGroup 6 0x24242bd84b31abe339419f820c80e335c46c083a3159901b60f6804d00a601b40e582d300e20cdc2ef834d03ee099410088a3046e15dc2b6890c83ef21843e381f70ada15f2100c3e3120d01c602681ed00da014c00c807105a60bc41598201039609ac12b849906720a040f8832d07062cd41498e02850326ac27282811ada3624673854111da23dc2c28ddc85031f442cf835284af0b4c1788d8d1356095c2728d8a84d7013417882d304d6241c1f18d2484d72d3c00c807105660134178826b11460d6419f8d6319c215b42bb87e284d70134132c2f11a49094e53182ce846f228c1ac810b0bb1083645b885080e306bc03841f78f8e28f443041cb80da07b4029851f03960d341c282531e3604020e5c1ed00da2c4c029804d09320bc4551874b110a072c1918b4f0af612cc48889090aee36120e5c56112fe0abc0e5849b097633fc6c38d850b822442036c019009a0bc4106826500da080411b81af03ee09aa11bc019041a0c8c19787f704ca01b4026805303da07c41c18201065a0bc40ff8237120e23cc45e843f166a0a4c1e88b3b1aba18e45b14237809a0bc4106832f06461fdc00c826500da014c0f681f1070608045a78499065a0a0411b81f703220a4c3fc85f10562033c296830d06820a642b488c28533268c47d42938786064c27684d504ae35dc6be8d8b159235842df824e83ef07dc1574281809a12641788d8d06720a4c3fc85f105020aba149c3c305560a060c8852a83ef17c415583c30ff101b6132820d065e0c8c3fb8053169e013417881f1010e0cb400c81ed00da07dc07a81af05a107de17881ff03ee134c14c41f7966a07dc496890683ef15dc2b688bf03ee23d421d8d5c80db01340364265841a0c8c0298b4f009a0bc41c2849904ca1d2c2bd84b3050109961c28264850322142508d7a841b00640f68053041a0a4c19a82b9050203d40d785f105560f143fc4281841a014c0f68293066a0ae400b8019146a0cdc140804d05e207fc1f087f90be20abc0c88be5079e07642968907166a0f8c6c085c51a050f86106829300a607b419a82b9066e208c0268493102e0ac4067847306190ae600b8019146a208c026849905e2221419c8237035e0aac1e282b8866b005c00c820d052628d41948053104612640f68f1b16020abc0c883c885270a040f6825307c20a4c22c87f88527014c14082cd055e013410680f503da094c41181b707c20ac4067819109260a4c4958334858b150c2a08cbc8527113423688d910963b3446e42538a3e236c2ae420d809a0bc4140808700a612640f68463041a0b14717888506720a4a106c053009a0bc4140808704a6181c1b680e714520832237c08b124d118e303897f12ce03d41064253850207b40298b4f059a0abc0db825307c212d42f184598bde17b419a42538a3e3c6c12943e1809a126419c888500320bc416680f503fe0f6e3f48cea859b17f4382429985e2228c1668d811aca33ac1f888370f910a4e25e857b1b0d0a060f6833305263c6c140854907b60a621aac3550d96149c6ad86a919750d566b28527192d0d266c68d6f192a1aa465f4299864a07b419982931e360a041e58e2f0b36005c07e8053169e181c2498efd05310a060f6833305263c6c7178053064a2d3c026828085a317c41aa82aa85030f4c17882cd05021f1c5e5886108c60cfc26542cd914639fc44e429380a60c94199804d093207b4178888505261fdc080833906923632080c325169e0ccc2b08b010aba0abc25b81cf0396040215cc1c11b0d08de44282b9046d0a66272804d05e2044c59d8127019e0f8414c82571ada35f46b08d8b16ca15042df83f7117d0a662728d8d1ade35fc6b18b671b122fec210809f104a0d4c3e8813d0c96169c335428185320a046ad83ad1ad10a666b782991afd0a4e5a787f704a712cc22c41ed80a61b6c02981ed03e210b400c89c104a60a4c7018e470be2182415888cb0b76021466b429380323a24148804d09320cb4178888509a60a4a129c1ed003227040298253085a0b341c28df903ce0f0c70142cd885a0e44132c323169e12d430a425380a607b41918b4f065a07c402682f1093216c4442838509a60b420f8c32b0db507b602682f103da094c0438be103e22a8c2d841f1809a0bc4129808703da280424c8945059a22140f8840300a6013440641f180a62d3c25b81f084a707b4129826512a617ac723426580a601340f686db09320c945a7888504a62aac2c882f1097a15ec51d8a0084a7014c02684290b6e2514166825304ca1ac45004265880220320f6c04d05e2014c132839d1c06391c24985ef0be217b407a82af0562069406780e703fe1b6c19a833708de134c0f6872888df2f2c227846e891b033c1f042df90ba0b7c43e44598d2a0c521edc81701e9099613280530db60064744829101ea17c452884291f7e16c2132c0530db60c945a7804d04ca0abc15881b7019e1164701819107b5116624984359c960c321f0ce4b17950c561e383150e950f6e24c83c8879b004c00c8aff07d1099613283db00a60f3436d43db80a61b6c1328325169e0134085831505e2129a132c5f100a61b6c1928b4f04c90e6650484ec86b33c3c46e43538d3223da19ecba907762f0c5704315867a363c18a8d9d073e364a19ecb0d161e36641d08d90862b0eac1cc8dae8607)) (q (ReplayFast.packedGroup 6 0x2d419a8b38874f0d3465883a716720f24655894916222aa21e4ce73098a304a1d3c34d015a26a4554438d96fe32aa1b9c34d1962025c22183f3167202c41b98ca686a732c465a8415069a0d4c59c80b1015e329c1b98c37196202043614383869a0dcc6584353996232d420a834d012e02341a98bdb027a19ac361844307ee32ac243895519650d4e6588cb5082a0d3404b808d01160d4c61b80b3083e2aa4653801f0096192432e83739c5632da1accaa9003e32c420a834d16f90d4e6588cb5082a02041a943558406082c1038c7b12c232921a9c34d1962025c31f86c308860fdc1f98cab195e161c1e0889f15510d36658808d072a0d3465983ab073e32ac7e58cac869b32c4046834d196e0eb44aa8caa869b32c465683a1196d0d2674b833f825a304a19ec11718250ce64ff80650406081c63d896519490cd64a48aa881d33a6c1348b750b6203a2197c609097107b64fa81ec86531c4439e426584ca2712188c7590f0a10fc3ba430d8232009c05f8421046a0b2474b866f1e2a043403184bf07de0f92181c47b12b9061e0c382da85cb004431742d18cbe12642bf42cd8b7e26b42a086b70932195c2bf42c18b7e111215ec6771d56030408682bb897e139215cc5190c12244a15ac48518050ace1d18af88563328c64d8aa5193e208464542af8bde2c6c093816e81bb127406e42a5998e121c5ee42998ad20d1a0fec06903f90a5e44d848085272adc55e84c5151d021e178808685232fa41c5428987ee37fc352428188220fc4351427b80422532139c3970db109c60558e6d0f6a080c1f78b3a84d700940258b7f014230ea073c22101cd09965368b0284c70e441c7808d17cd097e52d8c6f18f2170c62441c1892639040e0407b8f3601ec3d442579cf209f2122c33d11c108261048cd8847b22e43a1423783e61bca10ec1f30af1083658e847c8347068c00d420183ea1fca0fbc08f012216ea0f8c8a91a7101464c0805083bf399418841d3880e047c24041cb8bd617820dfc3fb05ad06de6b7854b197d06d601f81bf01d5013e320804e835f1d443af833b0e85014e32d80528353004431641a588ba2f1a0c4c005031103362bc80cc833f109c52e4183800a060a0c9c0391791056605489ec80470ed40114101971e26fa07ac1e5048a3802074c2750c55039e1c688d2807700ec10e40e382b20abc0d483f881bb1eac24a87a480ff20b4435407b888210f43cf4003962e2a1c001407183be09ea02fc6bd1da1001600282c10739015e4ec85ce80a71cf45f18742809b0f1415540058c0e01c400282950b4a3c943444005809a181c038849905e2015c002891d0bd6391c442848b03b23b42002c057036e017c02981910932001430e88230791001602f805300ae06dc0d7883d036a0134073807b1c06391c0e585ef000a049428184ce800b013402f805300ae06dc0d781b5107a117c073807b0dba391c2f882b101ba17b42f781cb1c06069408980e300362f941b6849305e201fc28180e9000a28c444e40e986da033c5f282f101d200166918d2116aa001444483b507763572074c36d14622224590873c80f70bc424c807a81cf015c0db81af00a620f40da804d05e21264551807b910a01ec07388d280af0134178805300be181c0388499056a0abc45785fd0bee17c414b8df5123a28747238c07110a01ec02b878f0556064c0748a4309a6133c19583250a060f1a074c49905e2221403d828901ea0af4074815f089e04020c9c6db00a504061ca83d5019e064c080833708e1040608082cc83270e0c042881a82030c6419583e9012610a40e483550691015e30385f71bea37c4080850701ea138427180950d7a015c0f441019be2057c0b286db1a1a2c0207ac50708a2290a03dc36d0e9612e424f826280e301ec02986db009a126402f80710c3a22141788101047901c6029810100e2118407a804d05e22f942d88d231a4a0e9c45140f583e2215426a407183a60b9402f81d31c5e0134178810100a6039c07181f701ea2f9424587bf0b36380c0c98e3f00e207c41918855080e047c2834071802e124c2cd801903fe03f42d882f10226266c19b8325080604942818431012a08b4038888f1cb61cfa038c94f00e20c0c2118005033e23ba0fbc81703a500165628a8915222b1c53d80c1000907b64a78beb182e030443a41d3820216c4026849905e2097a071c37301c633d20e5c21d00ee2cec237410195460e7202fc05300be0a5407a806880db024c79b405f80a61b6c0368101035e017a080c06d0396074c0298823009a04047018e47092617c415880cf0869074e1a884e88203014c02682f103da072c00c81ff03ee040424c890903a60cdc19283230402243c28685290a82359c2c28ce284030bc41ed41d380a601340f6806d03961264411890905e207dc00c81ff02020e5418c82010b220a942ea840503b2074c195834918fa243a100c2f1121221a446f820106820aec670420190e238243e5410190460e1408081c1096e09ca0fbc0530396013424c8823110a380c72384930be2123415841cb80da072c07a82910eda13ea0e5c04d00a601b40fb82710e9607b424c888500320bc40ff81cb066e0c9419183290402242451f890e84031574205849b04e507de7238f230be2201a0e5c01903fe013424c82f1169e13a4791874b110a) (q (ReplayFast.packedGroup 6 0xfc05ac33d186d02b601f8c37015a2ce419e8035195632c40568b39000200fc61b8181104a192c13b80b513c211445ed8b93182502d665880ad167200d465588250ca2193405a8ca7000200fc61b8181012e130c65440af815a0492032c10d01822f6a01ac001007e019455480ad006a32cc07980af024103ce01f8c3700ca2aa40568b39006a32cc19e83c5069a1bc201ac065155202b459c803f186e0cf40328aa9015a2ce4000803f186e060465887e70cfa1974079803506460c946568caf07e61c02079ccb1007e30dc00081810fce19dc78a84f900ca2aa40568b39016a329c04b886700c603cc1f98325195d0606098812f1952043e4f08bda806b02b459c80010be217f44f389e90052009c63d8b9d018a00d2032c03f186e32c4023806517b604bc0878cb309f2093c322864d1da60cf411f8b3882b32744609410f8002011c01f8c371d4232b408780b1194e01945ed812f1962104c04b815913be29fc6528181049a32a20c0c047007e30dc7508cad021e02c46538cb108261c7431f824e80cb00040648f82807f00fc655808d01162774653808912ae2ce40598aa9196201941f783f31c6e32ba079c0010116080c105820718f632940c080431f5207e2032c34d1292190478a801f000217c42fe80970116279c4f489ff00ca018c101820718f6044c6528c130302010c0c181f902323ea41ab829501e62e7201fc08d01162774653808912ae2ce40598aa9000217c42fe834d1962025c4f389e907ee304c49289ff0232080c1058b9d18f6031401f88ff03060c642918c86849f2aa40acc34d1f8d02be00280c5060500061448157011a05640458001186e277465380af15520d341aa89fe83331044657415782b232c41f78258800302bc554801f000232cc1a68cb109f2053408bc6450c9a0b82057c0ad01662ce461b833d015a2ce465880af19560fdc0008cb3016630dc27c80b5194e0d3404b88250caa19741b9844a815f02bc5888cac815f02b459c80b3186e02d46538001196605646588097015e32ac0cc83ef07e632bc54184bf1826045c0968157021a02ec0608f8317b5055e20984f90ce619bc13b865d059219d44e5825d02ad066665880b3186e02b459c80011966022438086c51e2a38945ce84890c6e2f6a057c0b3186e02b459c834d1962025c1fb802b0e021b1c36286ab1e2a12245df8a2b00c62f6c2338b9d02263a0a000ccb1012e093c65680af1672066405a80b3194e30dc0008cab07ee00ac65b85c504e61b1478a8334800306640598c37016a329c0578b391962093c6568097011a00dc1e2800107de0fcc657832506de304c23d812d173a0c341c68cb8800306640578b39049e32b40ac80b3186e32c4209834d012e1d6c22884f1097e110c3628eab1e2a0cd47128001173a0cf47c38c1315f604320ccc0af167232c41278cad08260564046808b1552043c61b89dd194e06641f78159015e2ce4658825987e632bc1fb8e371955043e59c8aa9069a053c1d380b90cda19e412c89490c7e043c170c8c11825043e6588413012e13c471084bf1826045c0968153021e19ac17082fe866b025c19e8062815f0d3405680af155230dc7e38cb102b2093c65680af186e02c46538413069a025c04686470c923b2432e8335089213c4348817b19510cd60588ca706e632c2127c24f05130d4c59c424f811a056465b8ea119560d34658809707ee093c65380b515520cd41608cb9051239e46578bd70b7a37e2160c41705810a266558cb107ee05641a6809713ce27a42a78331195e104422184f10eb5093e0ac8ea1195632c41fb805b13d2279c0468cb7069a09642e2828907862aa405c81990a06382c1278417195e32e473c84cd0a9d0a2642a86690e8e15542ea4199869a32c404b8cb7129217144dc415982b232c465a84f7186e02cc05b81e682b332d40cc8cad06a62ce40ac8c3701660a241ac8cae851302cc554801f196210541a68a69196202341f783f71f2e32aa0acccb1082a0d3404b81330512056477983a7155202d41b98ca685130a24658841507922aa405a8ca7045e32941c186c512a23c541ed8caf063e0fcc26e8c1287b732c404b808b071a019463d896104060cf4033438d87de0fdc1c643c9851232c420a834d012e0e9c363844307de0fcc1fb8caf071b32ac1928a10851332c420a834d012e32e41c68ca7016a2aa41448caf07e6110c19ac3a70d8d0a2665c838d194e02d455480b7186e0d34658833505120f6c34f4289871a329c05b8c37026602d45548cb1082a0d3404b808d0b4e0a2465583a70d8e1b5422184df07de12fc52f43a7869a0f2219acc3719620d34040863f06690e366588415069a025c11a87a30d861ae460943738b8a32da1a9c0b1015a079a0ccccb1196a10541a98373195e0cac0cc8b39015a02c45548ca7046a0e0c65c86c71422277c1ff838c833332d46588415069a0664327865513be19741c18ca7016a0cd20ccccb506a60dcc657832b074e2aa405a80b3194e30dc11a822f1972329450883ef1c4e01947128c7b173a2c9c0bf8198874f32c420a83e1194e02dc1d343e1869a0e0c1edc6c70793277c4a443a7996210541a68097011a30dc1d386450c92193432e844307ee32ac4aa8cb3067a13d21d3c34d12910dce6588415069a0dcc36386c513be25441d38ca70162) (ReplayFast.packedGroup 6 0x4fe0618cb5016232cc658825900ca00040a08035027d030e0588cb300ca00040618c37028a054c0b6cd4302e226740e041538002030c61b8145196204fe554826b02d9030e19b80b100ee01940908bdb07a200d606180330069048609780b1196632c4032800501de044c3f382bd1825042e000813f046632e448b8ca8818b25ac55440b1996201dc1ca8065000206f461b80a9024232ac0858aa9010a32b465b8005063603bc7588113018a031c0618c1315f62f6c2488cb5057a054c17d84b70c1a02c4272891703760ab214cc0a90d2e00fc33e8b390cba0034221410b82160a6212ec00107de0fdc1838b38821704846558b7f0c921974322864d0c7e09dc0238c37015201dc1ca8065000227a408989251672304c096815509ee32d47c384b717b6042c0ad825d17ae3772090cc3705320b845ed800502410b8603b83bf195a0f1455480a9072a124465a8b9509ca12fc09781130cde056c60942ad97ca32a214cc06500cd06f66588077072a01940008299195601041e283bf195a06f419081730303060465a41bd99622aa40528cad0226047c59c8c13003e252431f864104ee3c5403189c707de32bc1928a57037a0c0c09080bb17b604d4248810d162a32d214cc077072a019400082ad155202146568cb7000a0c6c20980ef0226047c59c802b07ee209408782730c9e1a943558298855b019400080a516fe18fc13b826b064203bc0b7816d196a04ac0a08143082a2f6c60982ed1952030435c82e70e4a1364088426b8226047c4928b3884bb02a4554802516fe269c31f864505f619340aa84390cd608b412e8ca71b460792085c2ad0f7d01de03b8065021632ca03bc4b500cb32c40328cb300ee09c43a0826b195a0b841918cb100ca32cc03b84f3106632d2170c2e1155232c40328cb300ee09ac6568cab132a0aa417fcb7f0c92197414082dc85c301dc00084a284e30edc65b426b80ca099e1338cb284af0de4203407780ca32cc658807705c209ac1e0825704e20e1c17f84f909e630dc1658cb485ff12643b94271996621ac03f8091196a18dc12c42578c2a09c403f825684d7019413542fd9f0e2f6a170ccb3196232ac4ca83c71bee32bc1f8874f055313e42798c371c5232d203bc065133209c2032ccb108ce00044f389e908f611dc6558077095e01941f782e1155202146568cb705fa09cc35288c505520bfc34781e085ff00042338cb108ee11ec655807700ca0fbc1708aa9010a32dc65682730d4a12bc17e82a90b221c52139c31b0d663bc431d86c71cd631ec0ec8ca70156171413942a985522dec3bd42fd8b2a2ccc42b8eee855315ac15442e185a2279c4f480a5004a2dfc32086490c7619745df8345069632b418c831d195e32dc73c82c10a4e32e463d89370aaa23fa03bc2e107de01da170ccb108f632ac16884670002128c554802516fe190431d8bbf068a32b418e82dd8b0e32ba168c001072e0ebc656808515510196658807700ca12bc3ab811d196d019623d8cab00ca32b418d8413072a00041fb83f116720d9c01c8307186e044c609812d05a22aa400680c107aa2f6a168c12d01522dfc31f864504ee19340aa84f7196a3e1c5ed848f0992056a032c4af08f632ac00083c3155232dc5bf863f04ee0b441fb83f1167232bc1b383071bee30dc08980df097e304c73e8f83025a0192168c11d0ead01de23d8cab1962119c0008077195a02142c38aa9195e0ebc0128b7f07e20c74168407788f632ac658839700ed0b465c0864080ef00044f4873b097601c41fb8b3900722e3403b42c9996a32b4144c485196509c62728723196909ae6598cad04cf12242428bdb1f0e32d212dc48917b509662438bda849f0e9465b424d890a32b201dc03b03c9090e17d8aa9014a279c4f48627007a000435d840318f63c0410f821b194e39bc65240e7996e30dc17d8cad0826329c05585c501ce32e4462826705a21a82073c11f03c2329c0558b9d182602fc08989e713d20c3c073881307de32d409c80b6847f08e470641f993c6079a0d8c2e917b506062488bda82ff121c659415785d230da084c24908520422090c0c30605043e04f8bd300c503e61d68cb681e703e45ed402f882e105465c83691969003665b800107de01dc101802f03b227940068c7b194a0d041a180f182f206c2017ccb7194e07842e28271042e2fe2006c1d913ca31ec652802f0a4e05e400640b7996e329c0f085c504e21114119822f0d8a32a46528eab02fe085c3748e3a816b0fdc18940b1995a32e446289ad0b7e1e32056c00101fa003c02c83c3195a32c420980a9196e0e5400b8015010232ac6098b9d017e04540968cb509ee00fc59c80ad1dba32a2056c2dd1cce24c46538ca50486084c7d881f881030f1401b8bef03b21f72033c00501dd00d600280f080030a2401a8cb5000230dc65884f7082a0d3404b815708861b1436186c91e2a1934056867b00c600a400f808118f62aa40ec8ca704b6019a056c0b5000300d465a8c1302720004044808b011a255c59c80b31552007c05b8ca7196200d465a8415069a216c119822f19520934652403f87ee1634412403580020d346588097007e30dc0c08035195602b4554826b004a18fc320864504ee3c543268c1301e620944d38155167213c40588e21194e12fc17e810d1952030408740f38512))))) (q (q (q (ReplayFast.packedGroup 6 0x119c0b980d9021e32b41e1803b0969043e412864f0d563bc432583f7021e0c6c35283470c5206547664173803e2e7405ac0bf18250026412864f0cce027c01380b50012036a0b6c8250c9e199c04f84690f26002405a415b8782161a076c4bf01da304a0a9ccb5092206c2087c413021d04fe26c8cb4821f0fdc1cb810e82430004040411f8d3e12440d88c36822f0efc2c340ed803e2e7408c80bf0c7e190413b8f15021a007c5ce8119000204e409b8cb51952109c52289e30241029e05384c280cf100c1b6403b800200ec03380cb806e3cb2033c03b064613c4658801f173a2aa401080a500ce0e2c048840f196e0eec37380c680cf32c455480a5003e2e7401084f100020e541df804b196e1914324864d0cba019c063840f082e025466b8cb8818f00042248e2b0b7e329c1238cb880cf32cc278803f196a1424243814117b500fe00f8b9d029205145ed80c7186d00ee2788cb1003e2e74655803f00ce04ac0658aa916fe0294322864d0076105465a8503186e038e609811502a900ee65b8cb115522dfc324865d09e20ebc3518e2b07de0fdc653803b1671032e04880011c61019e01f8cab09e232c40338503196a10540658aa9078612e4511826281972dfc0328649195e197450b86a280cf00fc65584f11962007c5ce8c370152019c5548b7f0c8a193407f8bdb018f010434b4067803e0f0c2c380c717b6019c21580ac818f32ac6588caf07e2104405484f1003e2e74000812f10de2ce459181130d2e1edc33e822d0cba0254223842d0b4632e2060ca67167101de1bd8bda80cf0f0c43c406596fe26041404041822a304a01fccab1966007c5ce8469196e380c08e8764806b0f4417f401f80ca00d400f8bdb0866142a00fc01f006a0104063847d00cd007e0208cab006a32cc00f8039876232da00fc01f182600fc01c80cb155100e661b8041195600d400f806509e2000401286450c9a230459c80391cc20c1c07680eb034a15bc071403f808232ac01a801f0002279c4f48077196a0514658825d01962aa4060803f1672105c7308307197208a41108ea317be08340c940cb806600140754077806a05fa012c025029901060208cad006a099a028c4271bda29841f78b39013e110a020c0410002032c6588051167203041f783f300ed030601a8cb307722524324865d0c8a19343208f15013201942788443082e32e419c8c13194e23040178c3680a300d46598cb1022e2aa405283b900a2030208bc04100023cb2060c01f1962000418380351966019427880a5077202c2042c39507822aa405281ba806b030408b8085006a32ac020847b06461b4c1bb8595125100d6658808501820004032801f006a2aa401f841105b9045e0328001003e0c1c73080c1022e12ac23d8864822f000400f83071cc227a411480ee81830004032801f006a2aa42788cad010a32c40d68413014a00fc655847b01820fbc22180c50d8d030601f8cab014a007c03284f1000239a41bb8b39064a2524657864907e61b8a042c0650956019e00f8066807f007c03284f104ba2dfc4c086a2806b128c2558066803f019427880010226007c59c8039023e30dc609812d007e32ac65880a902aa19e44ef8b7f1552045c659808505a200d46568bdb0636104c0608298822f019400f8b39023e179201fc01f1672047c61b8c13025a044c03284f1196202a40aa867913be00fc08b8aa9035a3f1a08bc03f195a007c59c811f00ca00040408cb30a12122417e403f803e2ce401c8001007e032e7968aa8807f007c59c811f186e304c096806509e2044c65880a902aa19e44ef803f1f8d02c61f783ff0332110a01fccb1077632da00fc06509e200fc65580b11552007c61b80cb022d0486652874d194d032e28585071d4206b200fc0b1007e32ac0898065182606f455484f11962007c65b40c3826a09dc33589bb045a0b9c16382ef1951007e09a801f01320eec491894907de0fcc31f8649195e09dc32e815b097e297c3f7840f197216fc22440b1807e32ac0008081196602c461b8f21078232b4219825a8163019401f8cab0002020440c403f807e027c658403f822601942788001016232cc0618085094632c46568395082600fa061c113155224946584035894612ac01a40b1892602c45ed80c31552032c01a40c39826019427883b31292191432688c1086630da058c493091232b4015833700b6044c6098135018202c41f780630c9609dc08684bf1c4e101a058cc1300ca3904015811309e202c4031864b0ca209dc32689bb0d2e27f439540b187ea01de7a68cae80cb02c4659812100ee32c406184f9186e054c65a814500ca00040b683ce824332c406180b1196613e461b8153024232d2061c0c308662f6c0a98cb5018602c46598489195a048621582ca8187054c65a8065186e030c01a812117b5030e6588c37018632ac03b8395155205cc0e0813f167107060548001060e06ee1f783ff195e1044423417382e630da08bc117129105ce0898aa9016232cc6588c13025a20fa0a9c0b1196632c40328153022605cc5ed8035155207040dd8c36838305cc0dec43317b506ee099883e82e702c40bf4153816232cc0618cab008201940b98258827f0cf437a40c3816232cc6588065018632d42798415027e30dc2438bdb006a2aa45bf85730c92044c32e825d0d45) (ReplayFast.packedGroup 6 0x2aa201dc01f173a32d404f8aa90042028402586490cba18fc13b89df0076002c6578035195a1064658805b167200f405b8bdb025e19ac056814b182632a417383d8816f32d401d805b167200f46588035195a007c5ce809f15520084050804b0c7e192432e89df02920cfc056c00b195e106418f8e9f07020004335822d02160254653842f1972247c2d38ca5016e111204fc001010200ee0058caf006a32b420c831f195600ec04f86c5015a0e0465880a917ae0d242de853f045a169c4c98cb8807732ac01d800b195e00d46568419003e2e742788cb101520fc4032844315521b1478a8e25018102b60058caf006a32b420c86b31de21b1c04f84f1196202a41f88442813f002c6578cb100fb254415d8e72807700ec1ca800b195e00d4656831f0832007c5ce8001078a32c45548cb70152008402580c50c7e19b474f8381118a245c654813107fa3294751814918262f6c08a83d91bc22a0201dc03519560e546568cb7079600ec6094051800217142df8ca71c1e32e201dc00b195e32c41f880a9003e2e74016831f0832000405f811500122ce40288799058200ec6538cb918f6092448b88eb19521a9c4988629194a05d410981fa80a3045409680bf07e200b418f86c70d8a199c35586311d5603641a3828f0a261154086403b801632bc3cc81d9194d00d60058caf003e2e747508cab005a0c7465880a908220fc401a839507862aa465b8b7f190e18fc324852704ee197463d87991826329c10880bf025a0f64759898f03de329201ac01f1d4210ac1c5832d006a120401d403590aa288c25d400d89a61392005c01f173a003461b800b00a22ce2005c119001a007c0058aa90246251a005ccb1001632ac01a84d7001a30dc00f8b9d07a62dfc31f8277182602fc09681151bb6043201ac00d186e32c4054801f173a32d409984f701c6002c65580350cf2277c5bf8aa9013e01f4656409f801632ac33c89df16fe2aa465a800d186e00d400f8491005f02b45ed400d801632ac0008cb1001a2aa40528b7f0c7e09dc03b809f195a1094195802f012a070c0958143196a304c65484150d720b9c08880bb897e0fb2017ccb1001a027c656842505d22f6c0058cab15522dfc4ef808f19622aa4052800103f232a409d81e7005e23a41fe8ca4813f027c0d840b787de279204fc413001632ac0068aa916fe277c0528001092232d40e18c13045a04d47794077803e2e7405d80bd01e500360768b39001632ac01a8001006201641ca83c3195a32dc18d8413001a09cc0b98381118a10a40a38ca900ee329c05585c50466307c1018f351826044c09b80b680ef000408483690301003601a800101da2ce40188059078632b4209800b19560c6c1ca801f173a304c05f800d027204d403b8cb480eb0e6c65b400b803e2e7400580c71671002e192801f173a00041ff803d00ea044c04f8aa9004203741ca8cb1014a012c320866500160dd423380b501b5002e00083ff1e0206ac005811707fe109c7a78f70822f0ffc7cb40dd807a00041ff8f01064a27a41b78b8b1149027e0008081006b007c0768b39006a00c408f80dd19560ffc1e0809e81bb03740898c13022e32d409c801f173a02fc659848717b632c42ab815681bb047c0768b39006a00c408b8cb5182632cc00f8b9d000201d41ff8483196232ac1d584f308d2048425484870c1a00ec5ed80dd1c0e045461b412189e610541d58031000201d41f7801f173a02fc36786810cca1b1c3c98487088604545ed80ab186e2484653411f822e0b2201ac117196a0f4c01a8cb0822f045c0768b39023310044f389e90c4d045e08b80130c65045e71b8cab084e007c5ce8c13017e03b459c8cb3000201d408987930cc609dc08b8c3707d2146c25f810d026a03ca08bc01f173a32cc60980bf025a155c658410f817e045470e83d8806b2aa4052803481db007c5ce80c798260464004405b803e2e74028c11b001100d66598caf155232c4279805b00a232ac24280351959016e6578425049901466598cb109e62aa41dc8415003e2e74010804b0c92197422183ef14be12fc0288587049901465548cb319620ee400f8b9d0042012c2438bdb00a2192432e84f3082a0f3c0638cb680a3007c5ce814102b230da013c20b046a17040304009803e2e7405a80091962007c5ce802700a232cc0768325021e016c554892312920fbc320866501b6119c08b81e500860f3c1b74117803e2e740138cb100a232cc076810f00b62aa450b892280b70024076815b00b5027e1928e511bed016e02d83ef195a00240288cb301da0c94242816c80b732c4656841300a232cc076810f013e007c5ce802700c6193c32a86670cba016c06d410f873e092c65640ed80a232cc658809f003e2e740138caf07e6018c327866701b609c400f8b9d004e32c46598caf07e6027c03186550cba104402dc49508850146658809f003e2e74013810f1552014465786cd138d01460878aa909260024658809f003e2e74013805b022e32b40d682b3124618fc320864904ee199432e80db024230dc08f8153003e027c02d8117195a0acc324865d08260c940768050823f0fbc08b8cad064a10fc08f816d8c6632d2090c01f173a002419b8e5b1286304a087c121001332c465580f9196232ac412864f0cce2494554801f173a009c0b68cb30012)) (q (ReplayFast.packedGroup 6 0x8bc0bc89c880cb14640324035806a299203ac51916e101be00a81a880d7156c0c440658c12330c29c405f80be1e743d6405f8ada15c43d7405d800a284c3904035806a20aa02dc0050e410146028841b084636a2028cda5083a36e2027c32906fa16d2025c84d0a6d01062c785d70082075c0ec80f7143901061ce8a370be6296201fc5150a9900ee6828d0b174e09ec5574039918a2bda01ac0350c3e16447a38626806b164401c83df1e0600d4271805e806b00d401c85911e060cc4772818b02f900e62c88efd0bce134a01ac591006a00e44398279007608ac112806b1d46174a01dc0390b22187c31380350076085c204403b84f217a42c8822705aa01ac48b85d0807300d42c8861f07be00ec31385e904f2282416b82db136e01ac01c403b806a0f7c14e8a0904da3b4201ac0351e9e13542308a2500de068a01cc591044e08ac3ec81f519f100d6002805c8063050c4b98d43124d00be5338124805b026c04e8c48804b146429a895510fd008e30485c914810026004802c803f333c6e8854b1b5d002e66885451b61002666e88988003009461b802307de00046558009005e32c40058caf07e62ce448089e9064600f40168aa9072a007c5ce8021014a012c32086650226304c05f80db08ce1c641ba4023805a2aa40178395003e2e740108cb1014a012c324865d001632bc2088cb7006232cc0128c37088611142798cb5028a0142000c02f072a007c5ce802d15520084027801f173a00c46598469005a2aa40058caf063a00bc0108395196e008c63d80010c7619941a283ef07ea2ce47ae8113016a1e4a018c02f072a007c5ce802d155200840048025186e002c6578001077e32c465b8cab014a2dfc03283f1063a321c31f86490a4e198432e8c7b1ce61e6416084bf194e32e41088619085a051c65a8ca909b608fa017ccb1001632bc0178cab005a2aa45bf80650c7e1904278866100fa04fc739402f80120c8c1c58ebf004a30dc03b82e9001210ac65a802d155232c40528cb9081e007c5ce802117b604f40178ca7046a3aca017c009085632d45ed813d005a2aa40528cb90122024c0128c37001632bc017863f13be09dc3728ca906160bbc49c8c12805f00b455480a5003e3c7c5ce402d80120004065802f196632c4004800b195e007c5ce8cab005a0c741d583f108d20d1435f86ad097e194c65b811d095213c4154402f996200240128c3700160f0c2c18a6719562d5420380f90e7500260128c3705d2002c6578cad063e009461b800117b600bc2488489196a32cc0a28503064205c4089800914ce0e546588cb701ce0b341b48cb88013002459c402f955200bc5ed8cad0922122465a8cb31406009461b8503028a007c5ce8021001632bc656841919620294025863f0c923a7c330865d1236262c222859f097e063465c402f97b632c41f7800b195e32b40128c3707e60fc459c8cab1202044c609802f014a2aa42c18489196500be09a801f173a002c6578cad0832009461b8491091232d465981450b062aa40d680210096090c061863e804b009465884f70152002c657841b0266007c5ce802f00821eda017c035195600c401d802f18d632e411a8039194d00be018805b167232b40178a67035900be4ef8cb10152007c5ce802f12322aa201dc025196213dc0548133003e2e7433c80e28073016c59c8035195600f44f389e9047632944f284030c4d00d602d8b39004a32c427b800b195e106c09983f100ca2aa407c83370152110c364864d02aa044c5914031804a32c427b80a9001632bc20d801f173a0e5401a8cad006232ac016831d07e201942218aa90d8e0f0c3558a19196500c601a8cad072a016c59c8025196213dc099801f173a00041e08aa90062021473b4035804a00d46558039051100d60058caf004a32c427b8065006900e61ca805b1672009465884f7015204cc00083c5018a19e4363809f02a900d6554802f804a135c00f8485092200bc65940318042053476c8ed2804b002c6578025082232c2012c035196600941ca8cb5006232ac41a8074806300d46598039004b009465c803b195204c401a8cb3196a007c5ce800100622aa401080a1029a029c32282390c9a3a8c01f84f9196100c600f8b9d196a009465c8001007632a401880ad04723a8c6098115017e05245ed8131006a32cc6588557091232ac0408cac815b00ec65480351966007c5ce8041026219ac33a87e719610096012805b167101d61278cac804b00d465a802500ea32c2053ce75029900960128cab007632a41208035196632c40988001015213e42c087b70cba027e08980b11cd102061e08834804b00d46598039006a32cc01d8ca9004a00c60548cb0804b002c657813104820094554831d003e2e74234802d1de625643558675068a0fbc1fa8b390062251c08980a70102329a012c3b3014239d4012403b806a32cc65a800b195e007c5ce80011962016c05484f91672245c65c803b1552008403283b9029a2f5465586490b8600f432e8ca7016202064f28585194900ee01a8cb31962000465a805b1672245c65c8075007632b40058caf063e32dc2df89ad1de21b1c4e5403b885600ea03accb3072a0eac1cf8cab106a32b201dc00b0002204c0a589b7145d00d601d8cb5006a32b404080751955020665a8001007600d465680811406) (q (ReplayFast.packedGroup 6 0x6d44b0881d05b608dc0c682a300e9085e1ce880301270e7430b85ef05863a6c000899d095e1d7470f83910126066a018c39d1d360b0c000875d04ea267c018895e83a7326465081e11939058e2c3807480030e741618000820304040dd81a903b22b3a080c10115b20784571415d886e151c0d4856680eb05740b1807503a6068c0efc225152d074e6ca84c5184901d60dd81a900e9058e0b181bb03522b5a0b1caeb0346366a0aec20717a206f41134101837a07046c94001873a09344ce84af0eba391c51185ef0902000407182170202077c0e98e79033504061ce824d1c8e17bc240899d095e085c51180910722066a000c39d049a391c2f7848101ca072c000815d0a2e0c5a000c39d0eba04040ef800100d104061ce824d1c8e17bc240899d095e1d74790816305760e74257819b0b0e0404119424d873a0b0c1ce899d095e288c4408bbb0497202c124c249048707e41218d3c849307e455a424789b21dd2122cbfd03823002121c1bb1a6d090612089f90b822f3463a848918cd09066328c77090a31ca11fce03073908ee2c381e28297052c0ca416382da058c0ac8185038708d40e142398576352211bc16d045108d60478e4880d712040b080df12fe01ac535423388ee03240ad4101820206f4149422f81920a4c0e08d3b1836131469a41f983f206dc0ec8ab883f307e455f422d83c206f455a422b8bf617c42af842d172d08a60c286330315089e6168dcf098a3702112cae5098a2baa110cc6d18d2131460742179102128a0abc15708d5084e10d8124835f21ec16c40c981923502029c053035d08465d98211175a202c5d781d9176108460d48bb0803f007c65081c11939081e57882a1153104fe09f8c6118de06dc54e413f827e07040ec8a9e827f2a6c0dd8c64819335242628c1c809304fc7c985190c120d941ab836b06be1444519821101e614443048cc31f5237bc0e2801b01921464108811d1d3605bc51182b903aa0744103838b0b0e3afc41a840f13a629f41098a750376258c4b88eb3009208ec4a5421382de02043e1825f13ee1e2a103c16f040e002437642118c4620ea09fc5111f260d9409f8e9b04261464304821101e5084e7a68086842304fc1ab836b1f5217dc74d860906ae0d7c1c58cc314c62b04035413f8c120d941ab836b06be115c00d85190c1204fc41d400994ea06dc004420d959206dc6b642098e62065c39a420794e206dc53b420585861c5a100c16d08fd07e60e08d4a83eb12e41978e4683df051449f41e382da056a0f0c3970e9507661d0874a839f0e7c3a541c187461d2a0dec3af0e9506ee1dd874a836f0ea43a541b187661d2a0d6c3b70e9506ae1d2874a83530eb43a541a587361d2a0d1c3b50e9506661be874a832f15dc3a54195897e13ba0c9c4bf08c9063625f83ea8317133c3b5418789a21daa0c2c4d30ed505f60c281868033010400c40278052009a09fc00f027d014e291805282870ccc0a1400982fa00245a282051695002600482088313128c24040c38186062c0c48bfe8317150415a40c381862ffc2438db483130a9424385431b65060e03983ce830300d451240198032004455087c082631ad4098417f8946120425a417d99062cc41038c8882eb288c1ce417388761d2a0b8cf4f0ed505b622d876a816f023431080b682c30a5c079415b89aa1daa0acce7d0ed5055e19d874a80a324f420c805082ab125c3a54153802a30120a8cb5d1d4d04066978d29098a3062063c1e30e42292c394407595261314568405f80be1d2a025c5970a3201d4520804b018e1f1443f40cb81960402021c0cb008505360658bf48293032c38d414781960a420a1c0cb0799050606582e2827f032c0cb413d8196301a09cc0cb1be901ae065806a826f032c334413581962472099c0cb050504c60658326825b032c34e412181963b1a08fc0cb1bd5047606588a68233032c2ee411781963c9208ac0cb1ef504460658a4c821b032c73d410b819627ca084c0cb044103e6065862681e7032c2ff40ed911a0e72073c2f104ca0b7c43084d91691038e065889281bb032c2ed8182815b02b439440db8ae21d2a06cc81f019718041ce40c78c4218241ab8fa90572180c30a40c59d360e7200fcc8d03ba2a9a005c00b003d030e2428ade817f02fc5c440c184fa1d2c39182448017002c2a18541198902fe16281b6817b075403240b785ea0be205ac59518b102c6036817a8057215c0344009840e082c6414001933e02c40158275000234b4111400184ea26740598001144609a44ea81cf078616c4004877f016a33f42e28d4c816b16fc2e08cf68057391c2f885eb12be09d405a40018162267c72385f10bd6267451182fb0b0634c44af8275016a2d7c0158000816b050c30086270442086c0f082511ce1000667d820316be00043708185039e088a000c0b300021f74118861d1d9e044c6de40b1944609d42d940af8ada1d2a052c005051a1c82050c0cf0149027e04f874a805b02840168b2c810f188404340599e4202bc02c403b8076343a024ccf118822e8c60a8aad009233ba050c0a113dd02b675387208153080403440a78b0e101a052c721051a1ca204fc6851016058204ec38f07220064529409b846e0e2a049cf210901021602c803709010206376870302a21c22021c043030501f6220874a80ef) (ReplayFast.packedGroup 6 0x18e0108093037e0944037851103fe05940538063029e188c05681a71336073438c809c815b0084311806f0a2207fc0028063037e05241388eb9136602760d88253141a0c0407a4093804214440028519008203a40df816f047600943118069028e3efa03ec02102ba3a3459b404d8602068201cc245151500860ba8781004203f400a817501fe023c0e48091002e0e4c2dd80388093015c0e081bb1b4e36dc2628c28808f161c4aa803180ea061a015cd8903762b22010c031009a001402380490042064403e802b015901f611f80730322001439086ff054e03540b1404d8062012411f80210a620d4466083c501ee14cc02681cb0239013644583bc804305d4026807d004200c402481b3008202741c880bd03cd00860fc8021045a090c140407d809a02341c88248809b08fc02384b50062010453380b5020101260188175009a01f446b853d055601245e0407d809a00c402380410b2a03ba026c03102ea0104023823f0d1a01342cb83bd0bda14e41b18351078a07940f482ab050609b405e821f04de05f427683e704a607b2026c03102ea08fc46b804d0a7901260e4808b177500c602d804700921dd404981990efa02bc702870f006201f43c240318b2600c203ec07d004101260028721047e01cc049876700921df2080c23f00e603be0388020808f07d4002823f01c2011c07782070e0e0842023c047049607d411f8207008e04040cd82070fd50406023823f0042140c0fa8207077a04042f7858700ea0952023c23f040e299c02385830249011e11f820703ea098c533812502ca0084142804683eb08fc070820703e90a160f081a91a79011e023823f040e0a040ec8d30849708fc070820703ea092a141c1b102fa1b820a5c06d02950a066938bbb156909fe11e804e84ab161c42a815a82e706c40b941a7837e2cba08dc7ed023505ce132825501862d2203dc07b02e601f43d0406f834e01ba104c42b07261bac22e847c80030004104401980320e7205bc001016d012e025839c84fb00043c840e78002039a13dc001057d02c600080b084ef00044f840878002021a13ac83b07390196032839c810300040404025804a0e72011c023073909ce1ce8001055d09c615c839c84df00043eb426d80020a1a036c00100d909ae00082de84d30004398416b800205aa133c0011c01097e000873484bb21fc1ce425b91420e7212cc63d07390956000886084a700045f2425196360e72127c0011c7909360008eae847b0004407423b8002298a11cc001110d08de7b6839c846713ac1ce422f80023ed2113cf93073908960008804842f3c6c1ce42138c360e72103c4b107390816721839c83af184c1ce41bf8c120e720d8c00105e106ae00082f682df00040b741a180021cba0cbc0010e71046e00087f081eb000438140e98b520e72064c02904161a1c78e86350d3606840cb8efe817b000417540a7873a076c05e4063873a07440eb806480a70004129404f80022502010c39d0002008430e823f095e001402780b11a3a2f94029816f1c7a313a029c75b01d206fa027c39d0042013c69b861d042635240b880fd09222fb2027c39d004218741098e470bde182473c815b073a008430e800c804300846a3804f1a6e06ac6a5404f809e014c1318ab880a7013c0108d470362202c695404f873a1854010c001000a08145d8811b040e00840b581f50722013c69b4021804234ac103811b1a9606940d18d371572299c5c28063014e014a031c39d125614e2010c207023608145d88583157200840314099880603e2031c5831572044c12189770646018c5ac898d0191018e000809910621b4432082031e2a018c1f7836d1106010407a81e8840f046c10381f5042e141c42a8d37005e07e210bc39d040e046c1028bb1000a288c027850710aa34da103c4b5023705d4103811b1a6d084e1238238840b0e7410282131446081a109c39d000a2054511838f0409081e1ce8587095a21541428d48840b34dc0028d4b03f206940198d2b08f6016407740c98192061a0efc835047506be000816d02b2061411a81af084e0b2c10941c390161f820dac00102d605140ca418d976e0e720b1c00504aa2042062cfcb0b0e0e2c009832d1c36058c0ad40018002031402d844f19921e02001c00314ee0694082c67f0f6503a60e182bb05ae17f40c24093873a288c3c04057840e015c0ec81de80af015c570406f8cb201ba02bcadb098a2a52000c0010ecd01262278f2880630e7451180571a7900061ce82c30001001e1ce8041009100061ce899d000212bc533809280030e744ce84af006205d4405847b00021d7400380e90b32267c70f8583056e3b0411781e281d303a41ce4093873a00c44ce84af1446092a003c70f01263dcc1ce803101260d944ce84af000e1c8474d8337020a334c3be4105820a1de4057877e820b065c11e4093873a2674257800100621d740498e1f0b060b3c0c680710dfe0e74018899d0b0600043ae89731d36391c49385f106160b5c0ac8729048e0414615418d873a3a6c1024093873a2674257800100623a6c405847b0eba1c7c03886ff0126046e0cc878081272ed45b5811b18c100c61ce82c301260c5c1ce86170bde2674257827f03120e7430b85ef09020e7410b826f0c2e17c401885eb05863a6c000899d095e001c0f982e50556)))) (q (q (ReplayFast.packedGroup 6 0x8c21580270057093c09f402780e601fa011c013001e000c0c28399046a05ec14a8c47033d003e0098f39035e01a2005c003001e002c011802701c201cc11d8391133611ec0158239031500ae013807301c2002c007823b072207bc012c2470049009e00180268047000c011802788fa11fc0238048804703840b7400b8006002c039804708f9002e05980031e420212001c0130bde17f4128820508ee000c117816e8007000c0b685ef04a20aec1028073044e008a001c5ef040a11dc0398a670252000c2f7820500e6009c035820f011e02440318e5d0b7205b412882bb002618842fe813708ba00ac5d58051025617e411380550a72299c02f807b03a6013c6678d0f00161eea001c027012217bc1028073044e004c31085fd026e299c23b8002805711740b682270176095a013c5fd044a004a010c16d0b0e00840f14025804a01146d681bb15c100966e78af1038236da010c5870019004e009809300260134278823b05960ba4129800f03620e44132802109b20562010c0a31ada36242c181a51ac1004e0098073009a13c401082bb0402033c05287288043004c02681b104a601cc62a4013813a0134278801305761d6c0b68021177605fa010c09d00ce004c02684f10576190c010899b027e11ec091824e804300140a4883280270274033804d09e206c401085f50bf217f423a816d08ba094c009806b1f12050401382471b110086018802b04a614fc002809d00ce01340d8808700c6299c02a806b004200942b0802714ce00dc5dd808b011a02dc0a68ed10b6d021e050813e805702740338005009a13c40d88587010e078c0a3808d04a6027c5dd802b048e35f2015c4f1048e00aa04fc17f002500c604e8067000a00c473c838f010e0522018c09d009a06c40188481013e04fc12980a1814213dc051c20d1b1102866b48d7f036e2b1a04fc1b100c62eec035808b011a39742db8253017e1e02018c04d09e206c423d801100c605fc02a8a6700d6022c0468e5d0b6e094c05f8030813b013427882050bde06fc23f81c307aa027c031806b0946022c046875b1cba16e40b9409380e6011c049847c809b02743ba80e1001e1414104818d062a0134024409d8eea0266070850a809f0aec63b837f009d011e023847f012717bc102404f89b222d2026c04708fe17bc11b4047869e003c023839310b2096c11d4047869e10cc23c80cf06c2003c026806b01660014049804701be026412d824d0036013c05481f701cd0266076800f09ae05140a581951f6210bc2138099013a02fc1468826813b0a3408d409981322c6405f83d704f902664b68848812703b41144021814e008200fc01f0041012e025802080fb0974010406f9d7a0082035c1d50041019e0eb802080c70774010405783a2008202ac1db0041014e0e68020809b2954024c00f1e42027a023c16f036a096a008c3cb1335003e007816f037e0944002870700b9003e0df800f046e004412c8a67024d00c60128027804e06a40d28d68804f35740ec8d5a804b32fc5b38c9501a23402008c0e9037e003c11b85030022008e4cd85870061004e0098023035206f45654023958e068c6bf40139aba2b0c0dd8d62802306fc0078251004608dc002868b0022019c093401181f2049c4528086801f003c074823b096a0044029802500263c8400b401384e61202008c0e9001e004425a823b1f2e11d40098145127e0612009c0e90476003c00884b508ea3e5c009811302b60084074823b04ee160c03e895500461ad47cb87c105d206fc29f827f0b6e3efc4bf85610fb604c40e8801d007a091c1588027007237644638d891a2e36dc09d80a2804f01145b68d07004e36e2022c1d9036e2baa009c0e9001e004425a823b0faa09fc16580130b063e5c4aa847502b6091c02b80491b9e06dc6d6401381d212d411d8005037e009417c814713363c84059827302fd004600780e9047600442c882cb0026009420640138476004413f8b370269002600480828023003c07480e3096a08ec13b81bf04fe16dc1658011004a0be4009816d00d500965338017808e266a009c00505f2101c06580ba802303a411d827704fe003c07184b5004606fc0a78b3708ea047c04c80dd027a099c04e400f801e004413f80130b2604e413c8166802703a400780110926053c01287748023004408f400f801e004c008813480270084074800501c608ec165801304ee124c0df814f04ce16dc3ba84fd002e01347df855f077e0f0c0e681c500360284022404d800a1f6c1ae80550796154c063401789b205c2009c021002200140df851f02420e142924011804208ec13b81bf0be6021c746897b0656158c0ea82f2801f008411d8277037e003c2fb80871d1a050c4bd400f8022005c00780e90476124c0a7827f05963ec40b88f2f00250046074823b0926053c00885f90a3e01a41f382cb00263cbc0ad401384d60132008c06301d201cc0df80130022001411d806907ce0a7c07982cb0326061a031c0e9000a01cc27f402586221402011c02101d206fc28c80050a22008c119807306b606e40b7823b004a188c03189c311a5018e08e88d2804701040748519037e024c281802302d603147df4023837e024c12880230a2214640af806300de3e240e38e3903560b62037c5950a220014009881511a5008e01182d304e9) (ReplayFast.packedGroup 5 0x940078023037e084c128800b00ca001c02b808300d6020409f40258036004c310859b01f1008601181bf0006004c3108037021a008c0358b968037006c0108041002e003c01181bf0426001400580030026120408b86b50f82009401385d50b5a16bc04d8095017200dc0358168804f008c00985cd00ae29ac77d4025804606fc00d80210426000c00b8481001e001412885d70b9e018c2d6809b09da3e5c0604021801e0014009821d0301006e00b800f0006004c00d80d90902164477c89ce8037003c009801b022e28ca00dc0170006120200bc0230426006c04684a3002d006e00986210006008c0df801b053a047408c859904260014007820503e608a412882db01f208540f5851908f6026c008806b0ac216740108045006100860078023037e09442c582688037003c00280eb0066005e0118213000a003c0df820503e611ec12880110b0e20cc03a8020801f002c09180df004606fc1028013004a003c115806b0536039423d801b07120042007c023042606fc128800f040a002c15d812307ba016423d8016804b008c0df82050026002c001862102c211ec642810c8047002c04c802300c6008c013805514ce00ac1c88025002600a413d802f033232745b78d090416020408b825f0b3e00fa014c023004e0154533802b0722002c0248029186631146308b2b00d6011a014c023004e0154533802b0722002c00982c703b22ca46188c43161600a410585c500d630e4081823102ee01dc360893b0f7a30fc1f78c5f025a319a024c023004e0154533802b0722002c6328c49186a2cb40358c3d03320342022c05514ce002c0228c33188a31845958047987608c40bb80c91b8d011602a8a67001606b40d481d91652316c6318c31188600a4105847b0b8a01ac53b8061046230e2018c05514ce002c6378c65189230d45968c11039e078420980ab18e6317423d8bbb00d604140448ea5187a041c49f82311e2a2d3474b402f81b602bc12f804104d100ae0138023000602345dd8188804f01cc001847d069e16240138fb10025009e011806d004e238c0374027800601cc23e806d016211fc012802300d60f540318b1f00161e9c0138b4904f609043c2402780e601b43d380b1000611fc011847d02b201ac1ea8b1f01861c2a012c0230016004c79c8025006e009c03981f1040a0a6c05485ed047a01b402a806b0d5e063c092808f043607f2013c023001600ba012c00308fa01cc011848100660162011c023004e00942c3880b10aa01d2012c02700460aec0124027802601cc10285f110d6024411240238046078c73c81830046078c73c800f001600aa011c00f0016)) (q (ReplayFast.packedGroup 4 0x54003812b0112003c01181bf04a2084c00580130c42004409f805b04be005c2cc88011cd209a4000802d003a07ac00d858b033a2ac42d185a11d65007600a8023000e0044044800f0026188400b85991cd20b6c1118053172d006e01181bf04a2003c00a800b042604fc0098621100209a408881eb0432162c65085c3003d005e00a800b0046084c0df8251000e04fc0088089011e003c00180130c42273c01380810012042c0fd4015800e022400b80230426000c04240078046001c0018017090206fc0098005001e08741308115002a3ea407f80cc800f005c0118213037e000c00986210902001c191801b19860dac7d481328037008c0df82050426000c00b8481000e003c19181df1d42161c00d82510016004c163846706e20074010822100ba00040878247185d008601181bf04a2084c03840078006005c240801b001e008c0df821304a214fc00580130c420b1c0038a67179e00f4734804b027e080c0848153170e1f6c04b88a504d2000407d82170072167409780710b1639fc6d78ca1007605e420c8308800f000c00b8481066e006c0078023037e084c128800b0026188400388010d6a008409f82690002291a003c027000e009401182131c720192013c003002e120401181bf0026188406e853300f9001e00180170902) (q (ReplayFast.packedGroup 3 0x14445138780801300043b3844f0e421c3c1458e090e523dfc3ac8009144e08cc3c04009889e05540ab40078f0a00040028003032e001c10187670e42148c42b851105160cdc3c08f591f86289c06b80d308a603c434940078e420004387876702a23bdc39480690dfd000e002872100021d9c182877c8003008c1098005001e001c048809b000e024404780230002000c02b8a78800700540038091004606fc1288213000600240088f97001a0302004c00f000a004c06c821d006a31c2000c0011da2000458380230426010400a80070112003c0df82510016000c009862100f2004409f80190086020476180088003) (ReplayFast.packedGroup 1 0xa000c000872116ae381438740038efa0104000c001000a000c0cb80070ece113c00487210516)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35341 : (runProg 6 (evenMask 217) (s35341,get4 s35341 0) p35341).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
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
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h94 h104 h107 h110 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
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
  have u3 := (R (R (R (R Z4045 u12 12) u63 63) u76 76) u127 127)
  have u67 := (R (R (R (R Z4046 u12 12) u63 63) u76 76) u127 127)
  have u5 := (R (R (R (R Z4047 u12 12) u63 63) u76 76) u127 127)
  have u69 := (R (R (R (R Z4048 u12 12) u63 63) u76 76) u127 127)
  have u27 := (R (R (R (R (R Z4812 u12 12) u63 63) u76 76) u91 91) u127 127)
  have u53 := (R (R (R (R (R Z4900 u12 12) u63 63) u76 76) u117 117) u127 127)
  have u59 := (R u57 (R u43 (R u27 Z3034 27) 43) 57)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35341 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5366,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1075 u69 69) u117 117),Z6460,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1960,(R (R Z7285 u104 104) u116 116),Z1960,Z1960⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z314 7),(R (R Z5646 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1226 84),Z6741,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2187 u110 110),Z7503,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3489⟩,⟨⟨Z605,Z5855,Z605,Z605⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6891 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7703 u116 116),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R (R Z4768 u12 12) u76 76)⟩,⟨⟨(R u65 Z845 65),Z6192,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1788 u3 3),(R Z7059 u77 77),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u53 Z2731 53),(R Z7790 u104 104),(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R (R (R (R Z4897 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5402 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1121,Z6532,Z1121,Z1121⟩,⟨(R u7 Z1996 7),(R (R Z7359 u28 28) u77 77),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u7 Z339 7),Z5700,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1288,Z6794,Z1288,Z1288⟩,⟨Z2253,(R (R Z7559 u104 104) u116 116),Z2253,Z2253⟩,Z3551⟩,⟨⟨(R (R Z700 u77 77) u110 110),Z5984,(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R u1 Z1675 1),(R Z6925 u77 77),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2548 121),(R Z7738 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R (R (R Z4798 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R Z887 u20 20),(R Z6260 u77 77),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1824,Z7106,Z1824,Z1824⟩,⟨(R u53 Z2828 53),(R Z7815 u116 116),(R u53 Z2828 53),(R u53 Z2828 53)⟩,Z5009⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5527,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),Z6600,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,(R Z7429 u104 104),Z2047,Z2047⟩,Z3352⟩,⟨⟨(R u1 Z398 1),Z5745,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1435 84),(R Z6847 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2306,Z7604,Z2306,Z2306⟩,Z3670⟩,⟨⟨(R u71 Z736 71),Z6044,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1729,Z6970,Z1729,Z1729⟩,⟨Z2619,(R (R Z7754 u28 28) u104 104),Z2619,Z2619⟩,(R (R Z4842 u12 12) u76 76)⟩,⟨⟨(R u27 Z935 27),Z6324,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1848,(R Z7179 u77 77),Z1848,Z1848⟩,⟨Z2885,(R (R Z7835 u104 104) u116 116),Z2885,Z2885⟩,Z5227⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5576 u63 63) u127 127),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1203 u20 20),(R Z6676 u104 104),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2126 121),(R Z7469 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390⟩,⟨⟨Z476,Z5821,Z476,Z476⟩,⟨Z1555,Z6866,Z1555,Z1555⟩,⟨Z2429,Z7652,Z2429,Z2429⟩,Z3821⟩,⟨⟨Z794,Z6112,Z794,Z794⟩,⟨Z1753,Z7002,Z1753,Z1753⟩,⟨(R Z2662 u116 116),Z7773,(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R (R Z4863 u12 12) u76 76)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6400,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1902,Z7226,Z1902,Z1902⟩,(R u121 Z2949 121),(R (R Z5302 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5374,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1082,(R Z6476 u104 104),Z1082,Z1082⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7298 u77 77),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z5662 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1235,Z6755,Z1235,Z1235⟩,⟨(R u43 Z2198 43),Z7515,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3501⟩,⟨⟨Z618,(R (R Z5862 u63 63) u127 127),Z618,Z618⟩,⟨Z1638,Z6895,Z1638,Z1638⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7716 u116 116),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,(R (R Z4777 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),Z6208,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1803,(R (R Z7066 u77 77) u116 116),Z1803,Z1803⟩,⟨(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),(R Z7794 u116 116),(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181)⟩,Z4921⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5415,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1127 u94 94),(R (R Z6552 u28 28) u104 104),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2019 71),(R (R Z7381 u77 77) u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3317⟩,⟨⟨(R u7 Z343 7),Z5710,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1316,(R Z6808 u28 28),Z1316,Z1316⟩,⟨(R Z2268 u12 12),(R Z7588 u28 28),(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3633⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z6000,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1695 65),Z6939,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7742 u28 28),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R (R (R (R Z4825 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z895,(R (R Z6276 u77 77) u104 104),Z895,Z895⟩,⟨Z1828,(R Z7126 u116 116),Z1828,Z1828⟩,⟨(R u53 Z2837 53),Z7822,(R u53 Z2837 53),(R u53 Z2837 53)⟩,Z5039⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z5537,(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u71 Z1165 71),Z6616,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2055,(R Z7442 u116 116),Z2055,Z2055⟩,Z3359⟩,⟨⟨(R u65 Z427 65),(R (R Z5752 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1458,Z6853,Z1458,Z1458⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7615,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3692⟩,⟨⟨(R u71 Z749 71),Z6060,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1736,Z6983,Z1736,Z1736⟩,⟨Z2626,(R (R Z7760 u28 28) u104 104),Z2626,Z2626⟩,(R (R Z4847 u12 12) u76 76)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z6344 u116 116),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R Z1866 u104 104),Z7193,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7843 u104 104),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,Z5247⟩⟩,⟨⟨⟨Z288,(R (R Z5586 u63 63) u127 127),Z288,Z288⟩,⟨(R Z1208 u20 20),(R Z6704 u116 116),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2151,(R Z7474 u104 104),Z2151,Z2151⟩,Z3441⟩,⟨⟨Z486,Z5829,Z486,Z486⟩,⟨(R Z1577 u63 63),(R Z6874 u104 104),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7658 u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3866⟩,⟨⟨Z804,Z6128,Z804,Z804⟩,⟨Z1757,(R Z7014 u116 116),Z1757,Z1757⟩,⟨Z2667,(R Z7777 u104 104),Z2667,Z2667⟩,(R (R Z4881 u12 12) u76 76)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R Z6412 u28 28),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1921 u69 69) u117 117),Z7247,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,(R u121 Z2953 121),(R (R Z5312 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5381 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,Z6492,Z1103,Z1103⟩,⟨(R u7 Z1981 7),(R (R Z7305 u77 77) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z331 71),(R (R Z5686 u63 63) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1245 57),(R Z6770 u77 77),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u43 Z2207 43),Z7532,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3519⟩,⟨⟨(R Z625 u5 5),(R (R Z5872 u63 63) u127 127),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z6899 u116 116),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u57 Z2515 57),(R Z7726 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R (R Z4787 u12 12) u76 76)⟩,⟨⟨Z864,(R Z6228 u116 116),Z864,Z864⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z7080 u116 116),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u126 Z2812 126),Z7799,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4951 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5513,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),(R Z6568 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2024 u104 104),Z7404,(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3321⟩,⟨⟨(R u71 Z363 71),(R (R Z5731 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1337 u94 94),(R Z6837 u116 116),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2285,(R (R Z7592 u28 28) u104 104),Z2285,Z2285⟩,Z3642⟩,⟨⟨(R u7 Z713 7),Z6016,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z6952,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,(R (R Z7746 u28 28) u116 116),Z2596,Z2596⟩,(R (R Z4832 u12 12) u76 76)⟩,⟨⟨(R u84 Z902 84),(R Z6292 u77 77),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1832,(R (R Z7132 u28 28) u104 104),Z1832,Z1832⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7826 u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z5549,(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R u71 Z1172 71),(R Z6636 u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R Z7449 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3376⟩,⟨⟨Z446,Z5771,Z446,Z446⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6857,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2345 u77 77) u110 110),(R Z7626 u104 104),(R (R Z2345 u77 77) u110 110),(R (R Z2345 u77 77) u110 110)⟩,Z3727⟩,⟨⟨Z774,Z6076,Z774,Z774⟩,⟨Z1741,Z6991,Z1741,Z1741⟩,⟨Z2652,(R (R Z7764 u28 28) u116 116),Z2652,Z2652⟩,(R (R Z4853 u12 12) u76 76)⟩,⟨⟨(R u84 Z1001 84),Z6360,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z7205 u28 28),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7848 u104 104) u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,Z5271⟩⟩,⟨⟨⟨Z293,Z5606,Z293,Z293⟩,⟨(R u84 Z1215 84),(R Z6715 u77 77),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7482 u104 104),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3447⟩,⟨⟨(R Z490 u76 76),(R (R Z5837 u63 63) u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6881 u116 116),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2454,(R Z7679 u104 104),Z2454,Z2454⟩,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),(R Z6152 u104 104),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1761,Z7021,Z1761,Z1761⟩,⟨Z2672,Z7781,Z2672,Z2672⟩,(R (R Z4886 u12 12) u76 76)⟩,⟨⟨(R u53 Z1038 53),Z6428,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1925,(R Z7254 u28 28),Z1925,Z1925⟩,(R u121 Z2957 121),(R (R Z5351 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5395,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1109,Z6512,Z1109,Z1109⟩,⟨(R u7 Z1990 7),(R (R Z7354 u28 28) u77 77),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u7 Z335 7),Z5695,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),(R (R Z6777 u77 77) u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u43 Z2245 43),(R Z7544 u116 116),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3546⟩,⟨⟨Z657,(R Z5968 u77 77),Z657,Z657⟩,⟨Z1659,(R Z6915 u116 116),Z1659,Z1659⟩,⟨(R u121 Z2535 121),(R Z7734 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4793 u12 12) u76 76)⟩,⟨⟨Z882,(R Z6244 u77 77),Z882,Z882⟩,⟨Z1820,Z7094,Z1820,Z1820⟩,⟨(R u126 Z2818 126),(R Z7808 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5522,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),(R Z6584 u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2038,Z7416,Z2038,Z2038⟩,Z3326⟩,⟨⟨(R Z386 u104 104),Z5740,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u27 Z1353 27),(R (R Z6843 u28 28) u104 104),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z7596 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3651⟩,⟨⟨(R u7 Z720 7),Z6030,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1718,(R Z6961 u28 28),Z1718,Z1718⟩,⟨(R Z2610 u116 116),(R Z7750 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R (R (R (R Z4837 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z906 84),Z6308,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1836,(R Z7158 u104 104),Z1836,Z1836⟩,⟨(R Z2876 u127 127),Z7831,(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z5197⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z5563,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1182,(R Z6656 u104 104),Z1182,Z1182⟩,⟨(R u57 Z2102 57),Z7458,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3384⟩,⟨⟨(R Z461 u12 12),(R (R Z5782 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R Z1497 u77 77) u94 94),(R Z6861 u116 116),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,⟨(R u43 Z2402 43),Z7636,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3756⟩,⟨⟨(R Z783 u12 12),(R Z6096 u116 116),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1749,(R (R Z6996 u28 28) u104 104),Z1749,Z1749⟩,⟨Z2658,(R (R Z7768 u28 28) u116 116),Z2658,Z2658⟩,(R (R (R (R Z4858 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z1008 84),Z6380,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u53 Z1885 53),Z7216,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2945 57),(R Z7852 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5625,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1221 84),Z6720,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2171,(R Z7488 u116 116),Z2171,Z2171⟩,Z3471⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),Z5850,(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6887,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2472,(R Z7693 u28 28),Z2472,Z2472⟩,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨(R u1 Z817 1),Z6176,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z7036 u116 116),Z1765,Z1765⟩,⟨Z2680,(R Z7785 u116 116),Z2680,Z2680⟩,(R (R Z4891 u12 12) u76 76)⟩,⟨⟨(R Z1070 u69 69),(R Z6444 u116 116),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7262,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u121 Z2961 121),Z5356⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5370,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,Z6464,Z1076,Z1076⟩,⟨Z1969,(R Z7288 u116 116),Z1969,Z1969⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z315 7),(R (R Z5651 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1227 84),(R Z6743 u104 104),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2188 u110 110),Z7505,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3491⟩,⟨⟨Z606,(R (R Z5856 u63 63) u127 127),Z606,Z606⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6892,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2487,Z7704,Z2487,Z2487⟩,(R (R Z4771 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z6196 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1792,(R Z7060 u77 77),Z1792,Z1792⟩,⟨(R u53 Z2732 53),Z7791,(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R (R Z4901 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5407 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1123 u94 94),(R Z6536 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1997 7),(R Z7367 u77 77),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z340 7),(R (R Z5701 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6795,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2254,(R Z7564 u116 116),Z2254,Z2254⟩,Z3609⟩,⟨⟨(R (R (R Z701 u77 77) u94 94) u110 110),Z5988,(R (R (R Z701 u77 77) u94 94) u110 110),(R (R (R Z701 u77 77) u94 94) u110 110)⟩,⟨(R u65 Z1689 65),(R (R Z6930 u77 77) u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R (R Z7739 u28 28) u116 116),Z2560,Z2560⟩,(R (R Z4813 u12 12) u76 76)⟩,⟨⟨(R u84 Z891 84),(R Z6264 u77 77),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1825,(R Z7113 u104 104),Z1825,Z1825⟩,⟨(R u53 Z2829 53),(R Z7818 u104 104),(R u53 Z2829 53),(R u53 Z2829 53)⟩,Z5014⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5531 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1158 71),Z6604,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2052,Z7437,Z2052,Z2052⟩,Z3353⟩,⟨⟨(R u65 Z415 65),(R (R Z5746 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1438 84),Z6848,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2308,Z7612,Z2308,Z2308⟩,Z3689⟩,⟨⟨(R u71 Z739 71),Z6048,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1730,Z6973,Z1730,Z1730⟩,⟨Z2620,(R Z7755 u28 28),Z2620,Z2620⟩,(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z6328,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z1853,(R Z7185 u77 77),Z1853,Z1853⟩,⟨Z2888,Z7837,Z2888,Z2888⟩,(R (R Z5234 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5578,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R Z1205 u20 20),(R Z6680 u104 104),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2128 121),Z7470,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3412⟩,⟨⟨Z483,(R (R Z5822 u63 63) u127 127),Z483,Z483⟩,⟨Z1556,(R Z6867 u116 116),Z1556,Z1556⟩,⟨Z2431,Z7653,Z2431,Z2431⟩,Z3823⟩,⟨⟨Z798,Z6116,Z798,Z798⟩,⟨Z1754,(R Z7004 u104 104),Z1754,Z1754⟩,⟨(R Z2663 u116 116),(R Z7774 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R (R Z4865 u12 12) u76 76)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z6404,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1908,Z7241,Z1908,Z1908⟩,(R u121 Z2950 121),Z5304⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5375,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1088,Z6480,Z1088,Z1088⟩,⟨(R Z1975 u110 110),(R Z7299 u77 77),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,⟨⟨(R u71 Z321 71),Z5665,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z6762 u116 116),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u43 Z2200 43),Z7519,(R u43 Z2200 43),(R u43 Z2200 43)⟩,Z3505⟩,⟨⟨(R Z620 u5 5),Z5866,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1640,(R Z6896 u104 104),Z1640,Z1640⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7718 u104 104),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u65 Z854 65),Z6212,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1813 u67 67) u107 107),Z7073,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),Z7795,(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181)⟩,Z4934⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5416 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1128 u94 94),(R Z6556 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2021 71),(R (R Z7389 u77 77) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3318⟩,⟨⟨(R u7 Z344 7),Z5714,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1322,Z6818,Z1322,Z1322⟩,⟨Z2279,(R Z7589 u28 28),Z2279,Z2279⟩,Z3635⟩,⟨⟨Z705,Z6004,Z705,Z705⟩,⟨(R u65 Z1698 65),(R Z6941 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z7743 u28 28) u104 104),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z4827 u12 12) u76 76)⟩,⟨⟨Z897,(R Z6280 u77 77),Z897,Z897⟩,⟨Z1829,Z7127,Z1829,Z1829⟩,⟨(R Z2850 u63 63),(R Z7823 u104 104),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z5040⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5541 u63 63) u127 127),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u71 Z1167 71),Z6620,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2056,Z7443,Z2056,Z2056⟩,Z3372⟩,⟨⟨(R u65 Z428 65),Z5761,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1459,(R Z6854 u116 116),Z1459,Z1459⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7621 u116 116),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3694⟩,⟨⟨(R u71 Z751 71),(R Z6064 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1738,Z6985,Z1738,Z1738⟩,⟨Z2632,(R (R (R Z7761 u28 28) u104 104) u116 116),Z2632,Z2632⟩,(R (R (R (R Z4848 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z997 84),Z6348,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1867 u104 104) u116 116),Z7199,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R Z7844 u104 104) u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,Z5266⟩⟩,⟨⟨⟨Z289,(R (R Z5597 u63 63) u127 127),Z289,Z289⟩,⟨(R u84 Z1209 84),Z6708,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z7477 u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3443⟩,⟨⟨(R Z487 u76 76),Z5830,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1581,(R Z6875 u104 104),Z1581,Z1581⟩,⟨(R Z2451 u127 127),Z7659,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3868⟩,⟨⟨(R Z805 u76 76),Z6140,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1758,(R Z7017 u104 104),Z1758,Z1758⟩,⟨Z2668,Z7778,Z2668,Z2668⟩,(R (R (R (R Z4882 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1023,Z6416,Z1023,Z1023⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z7248 u28 28),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,(R u121 Z2954 121),Z5327⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5390,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R Z6496 u28 28),Z1105,Z1105⟩,⟨(R u7 Z1984 7),(R (R Z7322 u28 28) u77 77),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3107⟩,⟨⟨(R u71 Z332 71),Z5691,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z6771 u77 77),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2242,Z7535,Z2242,Z2242⟩,Z3521⟩,⟨⟨Z652,Z5956,Z652,Z652⟩,⟨(R (R Z1656 u94 94) u128 128),Z6900,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u57 Z2516 57),(R Z7728 u116 116),(R u57 Z2516 57),(R u57 Z2516 57)⟩,(R (R Z4788 u12 12) u76 76)⟩,⟨⟨Z869,Z6232,Z869,Z869⟩,⟨(R (R Z1817 u67 67) u107 107),Z7084,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R u126 Z2813 126),(R Z7801 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4968⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5518,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),Z6572,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2031,(R Z7406 u104 104),Z2031,Z2031⟩,Z3322⟩,⟨⟨(R u71 Z365 71),Z5736,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1339 u94 94),(R Z6840 u28 28),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2289 u107 107),(R Z7593 u28 28),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3644⟩,⟨⟨(R u7 Z714 7),Z6020,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R Z6954 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2605,(R Z7747 u28 28),Z2605,Z2605⟩,(R (R Z4833 u12 12) u76 76)⟩,⟨⟨(R u84 Z903 84),Z6296,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1833,(R (R Z7135 u28 28) u116 116),Z1833,Z1833⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7828 u116 116),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z5048⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5550 u63 63) u127 127),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u71 Z1174 71),Z6644,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2091 57),(R Z7450 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3378⟩,⟨⟨Z450,Z5772,Z450,Z450⟩,⟨Z1484,(R Z6858 u104 104),Z1484,Z1484⟩,⟨(R (R Z2346 u77 77) u110 110),(R Z7630 u116 116),(R (R Z2346 u77 77) u110 110),(R (R Z2346 u77 77) u110 110)⟩,Z3729⟩,⟨⟨(R Z779 u12 12),Z6080,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1743,(R Z6992 u28 28),Z1743,Z1743⟩,⟨Z2655,(R Z7765 u28 28),Z2655,Z2655⟩,(R (R Z4854 u12 12) u76 76)⟩,⟨⟨(R u84 Z1002 84),(R Z6364 u28 28),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,Z7208,Z1871,Z1871⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7849 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,Z5275⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5607 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1217,Z6716,Z1217,Z1217⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7484 u116 116),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3449⟩,⟨⟨Z491,(R (R Z5842 u63 63) u127 127),Z491,Z491⟩,⟨(R (R Z1602 u91 91) u127 127),Z6884,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2459,Z7682,Z2459,Z2459⟩,(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),Z6160,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1762,(R (R Z7029 u104 104) u116 116),Z1762,Z1762⟩,⟨Z2674,(R Z7782 u104 104),Z2674,Z2674⟩,(R (R Z4887 u12 12) u76 76)⟩,⟨⟨(R Z1044 u5 5),(R Z6432 u104 104),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z1928,(R Z7256 u28 28),Z1928,Z1928⟩,(R u121 Z2958 121),Z5352⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5396 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1112,(R Z6516 u104 104),Z1112,Z1112⟩,⟨(R u7 Z1992 7),(R (R Z7355 u28 28) u77 77),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3121 u116 116)⟩,⟨⟨(R u7 Z336 7),Z5696,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1279 121),Z6786,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2247 43),Z7549,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3547⟩,⟨⟨Z663,Z5972,Z663,Z663⟩,⟨(R u1 Z1663 1),Z6916,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),(R Z7735 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z4794 u12 12) u76 76)⟩,⟨⟨Z883,(R Z6248 u77 77),Z883,Z883⟩,⟨Z1821,Z7096,Z1821,Z1821⟩,⟨(R Z2821 u117 117),(R Z7809 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4995⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5524,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),Z6588,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2041,(R Z7418 u104 104),Z2041,Z2041⟩,Z3327⟩,⟨⟨Z387,Z5741,Z387,Z387⟩,⟨(R u27 Z1358 27),(R Z6844 u28 28),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7597,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3661⟩,⟨⟨(R u7 Z722 7),Z6032,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1723,Z6964,Z1723,Z1723⟩,⟨Z2611,(R Z7751 u28 28),Z2611,Z2611⟩,(R (R Z4838 u12 12) u76 76)⟩,⟨⟨Z907,(R Z6312 u28 28),Z907,Z907⟩,⟨Z1837,(R Z7166 u104 104),Z1837,Z1837⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7832 u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z5202⟩⟩,⟨⟨⟨Z247,(R (R Z5565 u63 63) u127 127),Z247,Z247⟩,⟨Z1184,Z6664,Z1184,Z1184⟩,⟨(R u121 Z2115 121),Z7461,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3385⟩,⟨⟨(R Z462 u12 12),Z5786,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1498 u77 77) u94 94),Z6863,(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,⟨Z2405,(R Z7641 u116 116),Z2405,Z2405⟩,Z3799⟩,⟨⟨(R Z784 u12 12),Z6100,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1750,(R Z6997 u28 28),Z1750,Z1750⟩,⟨Z2659,Z7769,Z2659,Z2659⟩,(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R u84 Z1010 84),(R Z6384 u104 104),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u53 Z1888 53),(R Z7217 u28 28),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u57 Z2946 57),Z5296⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5631 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1223,Z6722,Z1223,Z1223⟩,⟨Z2177,(R Z7491 u28 28),Z2177,Z2177⟩,Z3472⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z5851 u63 63) u127 127),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1606,Z6888,Z1606,Z1606⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z7695 u28 28) u116 116),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R u1 Z823 1),Z6180,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u43 Z1770 43),Z7046,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨Z2683,(R Z7787 u104 104),Z2683,Z2683⟩,(R (R Z4892 u12 12) u76 76)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z6448,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7263 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u121 Z2962 121),Z5361⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5371,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,Z6468,Z1077,Z1077⟩,⟨(R (R Z1971 u104 104) u110 110),Z7289,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z316 7),(R (R Z5652 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1228,(R Z6746 u116 116),Z1228,Z1228⟩,⟨(R u43 Z2194 43),(R Z7510 u116 116),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3498⟩,⟨⟨Z609,Z5860,Z609,Z609⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6893,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z7713 u104 104),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),Z6200,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1794,(R Z7061 u77 77),Z1794,Z1794⟩,⟨(R u53 Z2735 53),(R Z7792 u116 116),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R (R (R (R Z4902 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5409,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1124 u94 94),(R Z6544 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2016 71),(R (R Z7372 u77 77) u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z341 7),Z5705,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6803,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2256,(R Z7568 u28 28),Z2256,Z2256⟩,Z3613⟩,⟨⟨(R (R (R Z702 u77 77) u94 94) u110 110),(R Z5992 u28 28),(R (R (R Z702 u77 77) u94 94) u110 110),(R (R (R Z702 u77 77) u94 94) u110 110)⟩,⟨(R u65 Z1692 65),Z6937,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2564,(R Z7740 u28 28),Z2564,Z2564⟩,(R (R Z4819 u12 12) u76 76)⟩,⟨⟨(R u84 Z892 84),(R Z6268 u77 77),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1826,Z7121,Z1826,Z1826⟩,⟨Z2831,Z7820,Z2831,Z2831⟩,Z5019⟩⟩,⟨⟨⟨Z87,Z5532,Z87,Z87⟩,⟨(R u71 Z1161 71),Z6608,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2053,(R Z7439 u104 104),Z2053,Z2053⟩,Z3355⟩,⟨⟨(R u65 Z421 65),Z5750,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1443 u76 76) u91 91),Z6850,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2310,(R Z7613 u104 104),Z2310,Z2310⟩,Z3690⟩,⟨⟨(R u71 Z740 71),Z6052,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1734,Z6975,Z1734,Z1734⟩,⟨Z2623,(R Z7756 u28 28),Z2623,Z2623⟩,(R (R Z4844 u12 12) u76 76)⟩,⟨⟨(R u84 Z947 84),(R Z6332 u104 104),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1859,Z7189,Z1859,Z1859⟩,⟨Z2897,(R Z7840 u116 116),Z2897,Z2897⟩,Z5239⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5580 u63 63) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1206,(R (R Z6684 u104 104) u116 116),Z1206,Z1206⟩,⟨(R Z2131 u107 107),(R Z7472 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3413⟩,⟨⟨Z484,Z5823,Z484,Z484⟩,⟨(R u27 Z1558 27),(R Z6869 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2448 u107 107) u127 127),Z7656,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3824⟩,⟨⟨Z799,Z6120,Z799,Z799⟩,⟨Z1755,Z7006,Z1755,Z1755⟩,⟨(R Z2664 u116 116),Z7775,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R (R Z4866 u12 12) u76 76)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z6408,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1919 u69 69),(R Z7243 u104 104),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R u121 Z2951 121),(R (R Z5306 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5376,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6484,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7300 u77 77),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z3071⟩,⟨⟨(R u71 Z322 71),Z5669,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1242 57),(R Z6764 u77 77),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2202 43),(R Z7520 u116 116),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3506⟩,⟨⟨(R Z621 u5 5),(R (R Z5867 u63 63) u127 127),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1649,Z6897,Z1649,Z1649⟩,⟨(R u57 Z2509 57),(R Z7723 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z6216 u104 104),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1814 u67 67),Z7074,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),(R Z7796 u116 116),(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181)⟩,(R (R Z4936 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5417 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,(R Z6560 u28 28),Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R (R (R Z7390 u77 77) u104 104) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3319⟩,⟨⟨(R u71 Z361 71),Z5715,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1328,(R Z6824 u104 104),Z1328,Z1328⟩,⟨Z2280,(R Z7590 u28 28),Z2280,Z2280⟩,Z3637⟩,⟨⟨(R u7 Z707 7),Z6008,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z6944 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7744 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4828 u12 12) u76 76)⟩,⟨⟨Z899,(R Z6284 u77 77),Z899,Z899⟩,⟨Z1830,(R Z7129 u28 28),Z1830,Z1830⟩,⟨Z2857,(R Z7824 u104 104),Z2857,Z2857⟩,Z5042⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5544,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R u71 Z1169 71),Z6628,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z7444 u28 28),Z2083,Z2083⟩,Z3373⟩,⟨⟨(R Z436 u77 77),Z5766,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1461,Z6855,Z1461,Z1461⟩,⟨Z2332,Z7622,Z2332,Z2332⟩,Z3696⟩,⟨⟨(R Z754 u77 77),Z6068,(R Z754 u77 77),(R Z754 u77 77)⟩,⟨Z1739,(R Z6987 u104 104),Z1739,Z1739⟩,⟨(R (R Z2634 u59 59) u179 179),(R (R Z7762 u28 28) u104 104),(R (R Z2634 u59 59) u179 179),(R (R Z2634 u59 59) u179 179)⟩,(R (R Z4849 u12 12) u76 76)⟩,⟨⟨(R u84 Z998 84),Z6352,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z1868 u116 116),Z7201,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2908,(R Z7845 u104 104),Z2908,Z2908⟩,(R (R Z5267 u63 63) u127 127)⟩⟩,⟨⟨⟨Z291,Z5598,Z291,Z291⟩,⟨Z1212,(R Z6712 u116 116),Z1212,Z1212⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7480 u104 104),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3445⟩,⟨⟨(R Z488 u76 76),(R (R Z5831 u63 63) u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1582,(R (R Z6876 u104 104) u116 116),Z1582,Z1582⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7671 u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R Z806 u76 76),Z6144,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1759,Z7019,Z1759,Z1759⟩,⟨Z2669,Z7779,Z2669,Z2669⟩,(R (R Z4883 u12 12) u76 76)⟩,⟨⟨(R u53 Z1032 53),Z6420,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z7252 u28 28) u104 104),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,(R u121 Z2955 121),(R (R Z5339 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5391,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,Z6500,Z1106,Z1106⟩,⟨(R u7 Z1986 7),(R (R Z7338 u77 77) u104 104),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5692 u63 63) u127 127),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u121 Z1268 121),(R Z6772 u77 77),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u43 Z2243 43),(R Z7537 u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3524⟩,⟨⟨Z653,Z5960,Z653,Z653⟩,⟨(R Z1657 u128 128),Z6906,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7729,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,(R (R Z4791 u12 12) u76 76)⟩,⟨⟨Z873,(R Z6236 u77 77),Z873,Z873⟩,⟨Z1818,Z7088,Z1818,Z1818⟩,⟨(R u126 Z2815 126),(R Z7803 u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4971⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5520 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1139 7),Z6576,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2035,(R Z7409 u116 116),Z2035,Z2035⟩,Z3323⟩,⟨⟨(R u71 Z366 71),(R (R Z5737 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1340 u94 94),(R Z6841 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7594 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3645⟩,⟨⟨(R u7 Z716 7),(R Z6024 u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,(R Z6957 u116 116),Z1706,Z1706⟩,⟨(R Z2607 u116 116),(R Z7748 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,(R (R Z4835 u12 12) u76 76)⟩,⟨⟨(R u84 Z904 84),Z6300,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1834,(R Z7153 u104 104),Z1834,Z1834⟩,⟨(R Z2874 u117 117),Z7829,(R Z2874 u117 117),(R Z2874 u117 117)⟩,(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5559,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u71 Z1175 71),(R Z6648 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7456 u104 104),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3380⟩,⟨⟨Z459,(R (R Z5773 u63 63) u127 127),Z459,Z459⟩,⟨(R Z1495 u94 94),Z6859,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2347 u77 77),Z7631,(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3753⟩,⟨⟨(R Z780 u12 12),(R Z6084 u104 104),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1744,(R Z6993 u28 28),Z1744,Z1744⟩,⟨Z2656,(R (R Z7766 u28 28) u116 116),Z2656,Z2656⟩,(R (R Z4856 u12 12) u76 76)⟩,⟨⟨(R u84 Z1004 84),Z6368,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1876,(R Z7210 u104 104),Z1876,Z1876⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7850,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5611,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1219 84),Z6717,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2164,Z7485,Z2164,Z2164⟩,Z3469⟩,⟨⟨(R Z492 u76 76),Z5844,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1603 u127 127),(R Z6885 u77 77),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2461,(R Z7688 u28 28),Z2461,Z2461⟩,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z811,Z6168,Z811,Z811⟩,⟨Z1763,(R Z7030 u104 104),Z1763,Z1763⟩,⟨Z2677,Z7783,Z2677,Z2677⟩,(R (R (R (R Z4888 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z1054,Z6436,Z1054,Z1054⟩,⟨Z1931,Z7258,Z1931,Z1931⟩,(R u121 Z2959 121),Z5353⟩⟩⟩,⟨⟨⟨⟨Z35,Z5400,Z35,Z35⟩,⟨Z1114,Z6524,Z1114,Z1114⟩,⟨(R u7 Z1993 7),(R (R (R Z7357 u28 28) u77 77) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u7 Z337 7),(R (R Z5697 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1280 121),(R Z6788 u104 104),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2248 43),(R Z7550 u116 116),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3548⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5976,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1666 1),(R Z6923 u77 77),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),(R (R Z7736 u28 28) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R Z4796 u12 12) u76 76)⟩,⟨⟨Z884,(R Z6252 u77 77),Z884,Z884⟩,⟨Z1822,(R Z7097 u28 28),Z1822,Z1822⟩,⟨Z2825,(R (R Z7810 u104 104) u116 116),Z2825,Z2825⟩,Z4997⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5525,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),Z6592,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2042,(R Z7421 u116 116),Z2042,Z2042⟩,Z3328⟩,⟨⟨(R u1 Z389 1),(R (R Z5742 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1431 84),(R Z6845 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2294 u76 76),Z7598,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3663⟩,⟨⟨(R u7 Z723 7),Z6036,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1724,(R Z6966 u104 104),Z1724,Z1724⟩,⟨(R Z2612 u116 116),(R (R Z7752 u28 28) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R Z4839 u12 12) u76 76)⟩,⟨⟨Z910,Z6316,Z910,Z910⟩,⟨Z1838,(R Z7173 u77 77),Z1838,Z1838⟩,⟨Z2878,(R Z7833 u104 104),Z2878,Z2878⟩,Z5223⟩⟩,⟨⟨⟨Z265,(R (R Z5571 u63 63) u127 127),Z265,Z265⟩,⟨Z1191,(R Z6668 u116 116),Z1191,Z1191⟩,⟨(R u121 Z2117 121),(R Z7466 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3386⟩,⟨⟨Z472,(R (R Z5787 u63 63) u127 127),Z472,Z472⟩,⟨Z1553,(R Z6864 u104 104),Z1553,Z1553⟩,⟨(R u43 Z2412 43),(R Z7648 u28 28),(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3800⟩,⟨⟨Z787,Z6104,Z787,Z787⟩,⟨Z1751,(R Z6998 u28 28),Z1751,Z1751⟩,⟨(R Z2660 u116 116),(R Z7771 u104 104),(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R u84 Z1013 84),Z6392,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1893 u5 5),Z7220,(R Z1893 u5 5),(R Z1893 u5 5)⟩,(R u57 Z2947 57),(R (R Z5297 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5637 u63 63) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1224,(R Z6732 u77 77),Z1224,Z1224⟩,⟨(R Z2183 u110 110),Z7492,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3475⟩,⟨⟨(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R Z5852 u63 63) u127 127),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z543 u67 67) u76 76) u91 91) u107 107)⟩,⟨Z1614,Z6889,Z1614,Z1614⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7696 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),Z6184,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u43 Z1773 43),(R Z7048 u104 104),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R Z2689 u20 20),(R Z7788 u104 104),(R Z2689 u20 20),(R Z2689 u20 20)⟩,(R (R (R (R Z4893 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z6452,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1956,(R Z7276 u116 116),Z1956,Z1956⟩,(R u121 Z2963 121),(R (R Z5362 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5372 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1079,Z6472,Z1079,Z1079⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z7294 u77 77),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5660,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1232,(R Z6748 u77 77),Z1232,Z1232⟩,⟨(R u43 Z2196 43),Z7513,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3500⟩,⟨⟨Z615,(R (R Z5861 u63 63) u127 127),Z615,Z615⟩,⟨Z1637,Z6894,Z1637,Z1637⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z7715,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u65 Z851 65),Z6204,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1797,(R (R Z7063 u77 77) u104 104),Z1797,Z1797⟩,⟨(R u53 Z2738 53),Z7793,(R u53 Z2738 53),(R u53 Z2738 53)⟩,(R (R (R (R Z4903 u12 12) u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5411 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1126 u94 94),(R Z6548 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2018 71),(R (R Z7375 u77 77) u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩,⟨⟨(R u7 Z342 7),(R (R Z5707 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z6804 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2259,(R Z7578 u28 28),Z2259,Z2259⟩,Z3632⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),Z5996,(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,⟨(R u65 Z1694 65),Z6938,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2576,(R Z7741 u28 28),Z2576,Z2576⟩,(R (R Z4824 u12 12) u76 76)⟩,⟨⟨(R u84 Z894 84),(R Z6272 u77 77),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1827,(R Z7123 u104 104),Z1827,Z1827⟩,⟨Z2832,(R Z7821 u116 116),Z2832,Z2832⟩,(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z5534,Z141,Z141⟩,⟨(R u71 Z1163 71),(R Z6612 u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2054,Z7441,Z2054,Z2054⟩,Z3357⟩,⟨⟨(R u65 Z422 65),(R (R Z5751 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1447,(R Z6851 u104 104),Z1447,Z1447⟩,⟨Z2313,Z7614,Z2313,Z2313⟩,Z3691⟩,⟨⟨(R u71 Z748 71),Z6056,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1735,(R Z6980 u116 116),Z1735,Z1735⟩,⟨Z2625,(R (R Z7759 u28 28) u104 104),Z2625,Z2625⟩,(R (R Z4846 u12 12) u76 76)⟩,⟨⟨(R u84 Z950 84),Z6340,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1865 u104 104) u116 116),Z7191,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7842 u116 116),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z271 u5 5),(R (R Z5585 u63 63) u127 127),(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R Z1207 u20 20),(R Z6688 u104 104),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2136,Z7473,Z2136,Z2136⟩,Z3415⟩,⟨⟨Z485,(R (R Z5827 u63 63) u127 127),Z485,Z485⟩,⟨(R u27 Z1564 27),(R Z6872 u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2449 u107 107),Z7657,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3854⟩,⟨⟨Z800,Z6124,Z800,Z800⟩,⟨Z1756,(R Z7007 u116 116),Z1756,Z1756⟩,⟨Z2665,Z7776,Z2665,Z2665⟩,(R (R (R (R Z4867 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z6410 u28 28),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z7246 u116 116),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,(R u121 Z2952 121),(R (R Z5311 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6488 u116 116),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1977,(R (R Z7302 u77 77) u104 104),Z1977,Z1977⟩,(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z330 71),(R (R Z5671 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1244 57),(R (R Z6769 u28 28) u77 77),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u43 Z2204 43),(R Z7522 u28 28),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3517⟩,⟨⟨(R Z623 u5 5),(R (R Z5868 u63 63) u127 127),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6898,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7725 u104 104) u116 116),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,(R (R (R (R Z4783 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨Z859,Z6224,Z859,Z859⟩,⟨(R (R Z1815 u67 67) u107 107),Z7075,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u126 Z2809 126),(R Z7798 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4939⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5509,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1132 7),(R (R Z6564 u28 28) u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R (R Z7395 u77 77) u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3320⟩,⟨⟨(R u71 Z362 71),(R (R Z5716 u63 63) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1336 u94 94),(R Z6834 u104 104),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2282,(R Z7591 u28 28),Z2282,Z2282⟩,Z3641⟩,⟨⟨(R u7 Z710 7),(R Z6012 u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z6950,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7745 u28 28),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R u84 Z901 84),(R (R Z6288 u77 77) u116 116),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1831,(R Z7130 u28 28),Z1831,Z1831⟩,⟨Z2858,(R (R Z7825 u104 104) u116 116),Z2858,Z2858⟩,Z5044⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),Z5545,(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨(R u71 Z1171 71),Z6632,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z7448 u28 28) u104 104),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3375⟩,⟨⟨Z440,(R (R Z5767 u63 63) u127 127),Z440,Z440⟩,⟨Z1464,Z6856,Z1464,Z1464⟩,⟨(R (R Z2344 u77 77) u110 110),(R (R Z7625 u104 104) u116 116),(R (R Z2344 u77 77) u110 110),(R (R Z2344 u77 77) u110 110)⟩,Z3726⟩,⟨⟨Z758,Z6072,Z758,Z758⟩,⟨Z1740,(R Z6990 u116 116),Z1740,Z1740⟩,⟨Z2651,(R Z7763 u28 28),Z2651,Z2651⟩,(R (R Z4852 u12 12) u76 76)⟩,⟨⟨(R u84 Z999 84),Z6356,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1869 u104 104) u116 116),Z7204,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z7846 u104 104) u116 116),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,Z5270⟩⟩,⟨⟨⟨Z292,Z5601,Z292,Z292⟩,⟨(R u84 Z1213 84),Z6713,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2160 u58 58) u170 170),(R (R Z7481 u104 104) u116 116),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3446⟩,⟨⟨(R Z489 u76 76),(R (R Z5836 u63 63) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1600 u91 91),(R Z6879 u116 116),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7673 u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,(R (R Z4738 u12 12) u76 76)⟩,⟨⟨(R Z807 u76 76),Z6148,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1760,(R Z7020 u116 116),Z1760,Z1760⟩,⟨Z2671,(R Z7780 u116 116),Z2671,Z2671⟩,(R (R Z4884 u12 12) u76 76)⟩,⟨⟨Z1034,Z6424,Z1034,Z1034⟩,⟨Z1924,(R Z7253 u28 28),Z1924,Z1924⟩,(R u121 Z2956 121),Z5344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5394,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z6508,Z1108,Z1108⟩,⟨(R u7 Z1987 7),(R (R Z7353 u28 28) u77 77),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨Z334,Z5693,Z334,Z334⟩,⟨(R u121 Z1270 121),(R (R Z6774 u77 77) u104 104),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 Z2244 43),Z7538,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3545⟩,⟨⟨Z654,Z5964,Z654,Z654⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6912 u104 104),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7730 u116 116),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,(R (R Z4792 u12 12) u76 76)⟩,⟨⟨Z881,(R Z6240 u77 77),Z881,Z881⟩,⟨Z1819,(R Z7090 u104 104),Z1819,Z1819⟩,⟨(R u126 Z2816 126),(R Z7806 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5521,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),Z6580,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2036,(R Z7413 u28 28),Z2036,Z2036⟩,Z3324⟩,⟨⟨(R u71 Z368 71),Z5738,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u27 Z1352 27),(R Z6842 u28 28),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z7595 u28 28) u116 116),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3649⟩,⟨⟨(R u7 Z719 7),Z6028,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,Z6960,Z1712,Z1712⟩,⟨(R Z2608 u116 116),(R (R Z7749 u28 28) u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R (R Z4836 u12 12) u76 76)⟩,⟨⟨(R u84 Z905 84),Z6304,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1835,Z7157,Z1835,Z1835⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7830 u116 116),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R (R Z5055 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5561,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1177,Z6652,Z1177,Z1177⟩,⟨(R u57 Z2100 57),Z7457,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3382⟩,⟨⟨Z460,(R (R Z5778 u63 63) u127 127),Z460,Z460⟩,⟨(R (R Z1496 u77 77) u94 94),Z6860,(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2401,Z7634,Z2401,Z2401⟩,Z3754⟩,⟨⟨Z782,Z6092,Z782,Z782⟩,⟨Z1746,(R Z6995 u28 28),Z1746,Z1746⟩,⟨Z2657,(R Z7767 u28 28),Z2657,Z2657⟩,(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R u84 Z1007 84),Z6376,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u53 Z1879 53),Z7214,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7851 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,Z5285⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5616 u63 63) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1220 84),Z6719,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2166,(R Z7486 u116 116),Z2166,Z2166⟩,Z3470⟩,⟨⟨Z493,(R (R Z5846 u63 63) u127 127),Z493,Z493⟩,⟨(R (R Z1604 u91 91) u127 127),Z6886,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2463,(R (R Z7692 u28 28) u104 104),Z2463,Z2463⟩,(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z6172 u77 77),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1764,(R Z7034 u116 116),Z1764,Z1764⟩,⟨Z2678,Z7784,Z2678,Z2678⟩,(R (R Z4889 u12 12) u76 76)⟩,⟨⟨Z1060,Z6440,Z1060,Z1060⟩,⟨Z1937,Z7261,Z1937,Z1937⟩,(R u121 Z2960 121),Z5355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5401,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1118,(R Z6528 u116 116),Z1118,Z1118⟩,⟨(R u7 Z1995 7),(R (R Z7358 u28 28) u77 77),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u7 Z338 7),Z5699,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1282 u91 91),(R Z6791 u116 116),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u43 Z2250 43),Z7554,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3550⟩,⟨⟨Z689,Z5980,Z689,Z689⟩,⟨(R u1 Z1672 1),(R Z6924 u77 77),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),(R Z7737 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4797 u12 12) u76 76)⟩,⟨⟨(R Z885 u20 20),(R (R Z6256 u28 28) u77 77),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1823,Z7100,Z1823,Z1823⟩,⟨(R u53 Z2826 53),(R Z7813 u116 116),(R u53 Z2826 53),(R u53 Z2826 53)⟩,Z5005⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5526,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),(R Z6596 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2044,Z7427,Z2044,Z2044⟩,Z3351⟩,⟨⟨(R u1 Z392 1),Z5744,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1433,(R (R Z6846 u28 28) u116 116),Z1433,Z1433⟩,⟨Z2295,(R Z7603 u116 116),Z2295,Z2295⟩,Z3665⟩,⟨⟨(R u7 Z725 7),(R Z6040 u77 77),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1726,(R Z6969 u116 116),Z1726,Z1726⟩,⟨Z2613,(R Z7753 u28 28),Z2613,Z2613⟩,(R (R Z4841 u12 12) u76 76)⟩,⟨⟨Z915,Z6320,Z915,Z915⟩,⟨Z1846,(R Z7175 u77 77),Z1846,Z1846⟩,⟨Z2884,(R Z7834 u104 104),Z2884,Z2884⟩,Z5224⟩⟩,⟨⟨⟨Z267,Z5575,Z267,Z267⟩,⟨Z1197,Z6672,Z1197,Z1197⟩,⟨(R u121 Z2119 121),Z7468,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3388⟩,⟨⟨Z473,(R (R Z5788 u63 63) u127 127),Z473,Z473⟩,⟨(R u27 Z1554 27),Z6865,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2425 u63 63),(R Z7649 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3818⟩,⟨⟨Z788,(R Z6108 u77 77),Z788,Z788⟩,⟨Z1752,(R (R Z6999 u28 28) u116 116),Z1752,Z1752⟩,⟨(R Z2661 u116 116),Z7772,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u84 Z1017 84),(R Z6396 u116 116),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1899,(R Z7225 u116 116),Z1899,Z1899⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z5301⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5642 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1225 84),Z6733,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2185 u110 110),(R Z7496 u104 104),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3488⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z5854,(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6890,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),Z7701,(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R (R (R (R Z4750 u12 12) u63 63) u76 76) u127 127)⟩,⟨⟨(R u65 Z843 65),Z6188,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u43 Z1779 43),Z7052,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R Z2691 u20 20),(R (R Z7789 u104 104) u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩,(R (R Z4895 u12 12) u76 76)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),(R Z6456 u28 28),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1957,Z7277,Z1957,Z1957⟩,(R u121 Z2964 121),Z5363⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35341 ok35341)
