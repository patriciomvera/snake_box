import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s32463 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954857684640038923) (lf 107759119499332) (lf 57349)) (node (lf 10847144912193109417990) (lf 918844280247222326) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 50033081294923) (lf 1130507969470382092) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507124990128) (lf 6272640659568023879692) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 80999653353768227677749252) (lf 119853881704459) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 8855473085556978401338) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 1130534358689366042) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 7453367392674450538516) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 10469851164) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296204436) (lf 9150593979034708475980) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1558297154224275482) (lf 16443179088) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309873) (lf 101165405175834) (lf 3309873) (lf 3309873))) (node (node (lf 6375596055) (lf 98963160481844) (lf 6375596055) (lf 6375596055)) (node (lf 1728707) (lf 15301689444) (lf 1728707) (lf 1728707)) (node (lf 13208400242012188368994) (lf 738665111048454152) (lf 13208400242012188368994) (lf 13208400242012188368994)) (node (lf 3514795) (lf 8781505956480817807402) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 1008905281906409524) (lf 1335435) (lf 1335435)) (node (lf 828759099600830600) (lf 1117009263874179126) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 981897982089117834) (lf 1103478675661520916) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007219) (lf 909828289194442764) (lf 2007219) (lf 2007219))) (node (node (lf 253969) (lf 136347495776267) (lf 253969) (lf 253969)) (node (lf 8781505959783715651750) (lf 123158187999296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 119311307415701) (lf 1130496976098770982) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178765) (lf 8191093041535610290198) (lf 3178765) (lf 3178765))) (node (node (lf 10604437650) (lf 1116987273641377836) (lf 10604437650) (lf 10604437650)) (node (lf 34638576115739) (lf 8265123246295321624660) (lf 34638576115739) (lf 34638576115739)) (node (lf 6376087631) (lf 134703328395332) (lf 6376087631) (lf 6376087631)) (node (lf 3244351) (lf 765702103586127908) (lf 3244351) (lf 3244351))) (node (node (lf 15100780689) (lf 7822338320538517733428) (lf 15100780689) (lf 15100780689)) (node (lf 97926681115943860034904068) (lf 138002266234954) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 62129454227529) (lf 855758702970912776) (lf 62129454227529) (lf 62129454227529)) (node (lf 3162479) (lf 972874282441506864) (lf 3162479) (lf 3162479)))) (node (node (node (lf 9463472261) (lf 136348770959414) (lf 9463472261) (lf 9463472261)) (node (lf 837765199746654346) (lf 1080990361923141686) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 129756131049612) (lf 1130488178931875862) (lf 129756131049612) (lf 129756131049612)) (node (lf 2040053) (lf 6272568606372032331796) (lf 2040053) (lf 2040053))) (node (node (lf 927837191354318986) (lf 810733701947621404) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 132504104607917) (lf 112163608428616) (lf 132504104607917) (lf 132504104607917)) (node (lf 6510288969) (lf 1130500274902138922) (lf 6510288969) (lf 6510288969)) (node (lf 3162395) (lf 999900282413105174) (lf 3162395) (lf 3162395))) (node (node (lf 85232590957989897477251082) (lf 9150503889449974857772) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356211759) (lf 126458065109076) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101321433) (lf 134704670769240) (lf 15101321433) (lf 15101321433)) (node (lf 3195211) (lf 1071946878650482724) (lf 3195211) (lf 3195211))) (node (node (lf 11476983971) (lf 8855419039062914973748) (lf 11476983971) (lf 11476983971)) (node (lf 125908377182341) (lf 134702523547656) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177933) (lf 6272559594774731063308) (lf 16175177933) (lf 16175177933)) (node (lf 3408249) (lf 122058139484240) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13490004101) (lf 1008918476045942860) (lf 13490004101) (lf 13490004101)) (node (lf 130303739125925) (lf 109963645616186) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750412365) (lf 1130534358420930582) (lf 53331750412365) (lf 53331750412365)) (node (lf 1693419988264583256) (lf 828753600833699860) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1812127763) (lf 8412670146501176623132) (lf 1812127763) (lf 1812127763)) (node (lf 12148170899) (lf 9150620998433449492552) (lf 12148170899) (lf 12148170899)) (node (lf 123709622493385) (lf 1130507971886301232) (lf 123709622493385) (lf 123709622493385)) (node (lf 3227943) (lf 972859989864153110) (lf 3227943) (lf 3227943))) (node (node (lf 1286173) (lf 9150611975841031946284) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 131956025983066) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604255219359170628) (lf 828743704423596040) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3359063) (lf 1071947978162110502) (lf 3359063) (lf 3359063))) (node (node (lf 125905692565667) (lf 1116991671688314932) (lf 125905692565667) (lf 125905692565667)) (node (lf 1646665) (lf 1103463281961631756) (lf 1646665) (lf 1646665)) (node (lf 1080995317645164718) (lf 7453160222693544607756) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 774704907143184412) (lf 8191264200311683235902) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 548869) (lf 1008900883859898412) (lf 972888576092667978) (lf 548869)) (node (lf 15503581351) (lf 109958276907062) (lf 15503581351) (lf 15503581351)) (node (lf 58829979639883) (lf 1130525561656688652) (lf 58829979639883) (lf 58829979639883)) (node (lf 958547) (lf 828755799320117260) (lf 958547) (lf 958547))) (node (node (lf 81000834017453136196747268) (lf 123152416636939) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7449468967) (lf 9150666026733141884986) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 1103478676735262756) (lf 14698569875) (lf 14698569875)) (node (lf 3318163) (lf 972858889278717972) (lf 3318163) (lf 3318163))) (node (node (lf 99516339626117) (lf 7527082324569524437036) (lf 99516339626117) (lf 99516339626117)) (node (lf 65425170161703) (lf 8855464088253328293964) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610245066907) (lf 138003608961118) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424565) (lf 882790194729222170) (lf 3424565) (lf 3424565))) (node (node (lf 1564831) (lf 9150422829054728552500) (lf 1564831) (lf 1564831)) (node (lf 1613893) (lf 1080990361923174502) (lf 1613893) (lf 1613893)) (node (lf 16577847527) (lf 855785093397463048) (lf 16577847527) (lf 16577847527)) (node (lf 3506533) (lf 101166881570864) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597603) (lf 1116991671687872523) (lf 1597603) (lf 1597603)) (node (lf 101166882275464) (lf 1080983764853276726) (lf 101166882275464) (lf 101166882275464)) (node (lf 42336231399437) (lf 1103486372243030036) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 1071957875780075532) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 1117024657037197323) (lf 647199) (lf 647199)) (node (lf 11216124826914795126800) (lf 126456722931776) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1098995421161226388) (lf 134702523793446) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3293453) (lf 6494019608349008805910) (lf 3293453) (lf 3293453))) (node (node (lf 5972877333) (lf 8043618180232095678508) (lf 5972877333) (lf 5972877333)) (node (lf 1414162721943142426) (lf 1008922871877861460) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123160269373646) (lf 138002265931850) (lf 123160269373646) (lf 123160269373646)) (node (lf 3408193) (lf 7969786163542802956324) (lf 3408193) (lf 3408193))) (node (node (lf 123155906789520) (lf 8855355988668131672116) (lf 123155906789520) (lf 123155906789520)) (node (lf 117111747289283) (lf 1103463281693196296) (lf 117111747289283) (lf 117111747289283)) (node (lf 13282196222757368004680) (lf 8191237149027105013768) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375473) (lf 104465953325118) (lf 3375473) (lf 3375473)))) (node (node (node (lf 10000375941) (lf 954865384912748602) (lf 10000375941) (lf 10000375941)) (node (lf 26941055131685) (lf 868406) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 1103478675795738646) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 675621313334919188) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 954848888547098652) (lf 5435957261) (lf 5435957261)) (node (lf 16174686353) (lf 8855392028460266979400) (lf 16174686353) (lf 16174686353)) (node (lf 729161) (lf 1130511270018580522) (lf 729161) (lf 729161)) (node (lf 3326235) (lf 8191210135125922136086) (lf 3326235) (lf 3326235))) (node (node (lf 120407194837147) (lf 8412670155297269645356) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732412989545260630046) (lf 131955623329876) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181475939) (lf 1130534363252768862) (lf 7181475939) (lf 7181475939)) (node (lf 3457357) (lf 828759099599880230) (lf 3457357) (lf 3457357))) (node (node (lf 15235113123) (lf 8855446060660679245876) (lf 15235113123) (lf 15235113123)) (node (lf 8412670170696942895236) (lf 1103492968507588616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906480301) (lf 7231790286609372577804) (lf 15906480301) (lf 15906480301)) (node (lf 3539321) (lf 118759604682840) (lf 3539321) (lf 3539321)))) (node (node (node (lf 106507) (lf 1117004867103031372) (lf 106507) (lf 106507)) (node (lf 130304007577741) (lf 9150503897146556252218) (lf 130304007577741) (lf 130304007577741)) (node (lf 62128917192777) (lf 1130496975293464602) (lf 62128917192777) (lf 62128917192777)) (node (lf 136905708437688) (lf 7010528441314304147476) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161191059) (lf 116558702215196) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 9150666034429723279432) (lf 1482805) (lf 1482805)) (node (lf 1117015867454554312) (lf 138000521101360) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3162411) (lf 6272631660065350516762) (lf 3162411) (lf 3162411))) (node (node (lf 1279038238836817932) (lf 126455380754476) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12953575609) (lf 125359358771296) (lf 12953575609) (lf 12953575609)) (node (lf 130307497435301) (lf 7231799291609604079624) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359067) (lf 7969786166841337839658) (lf 3359067) (lf 3359067))) (node (node (lf 15369347237) (lf 136351522422836) (lf 15369347237) (lf 15369347237)) (node (lf 57729259970569) (lf 1130488178260787212) (lf 57729259970569) (lf 57729259970569)) (node (lf 1974385) (lf 6125012663782550487052) (lf 1974385) (lf 1974385)) (node (lf 918820095219302428) (lf 104460584615998) (lf 918820095219302428) (lf 918820095219302428))))) (node (node (node (node (lf 548883) (lf 1116987274916986924) (lf 118754235842640) (lf 548883)) (node (lf 11208532105) (lf 981896874993221686) (lf 11208532105) (lf 11208532105)) (node (lf 99740291233317385788735498) (lf 1103464382010146836) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 7969759128750899150860) (lf 811091) (lf 811091))) (node (node (lf 112710479093893) (lf 15033524320) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819243183) (lf 7822338327135587500096) (lf 12819243183) (lf 12819243183)) (node (lf 12544308436063486623812) (lf 1130507971080994852) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3514795) (lf 1071938082557460500) (lf 3514795) (lf 3514795))) (node (node (lf 810733704834072708) (lf 810742498040643628) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11437512780695877238806) (lf 8855473095452583051340) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1126021967331868826) (lf 1130514569895690302) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3359031) (lf 6272640672762163413028) (lf 3359031) (lf 3359031))) (node (node (lf 14966579355) (lf 7822320306140008218676) (lf 14966579355) (lf 14966579355)) (node (lf 46734412161093) (lf 136354877866086) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846502) (lf 972878683709308936) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3178857) (lf 7231979457584931782704) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1409359877) (lf 102263909990454) (lf 1409359877) (lf 1409359877)) (node (lf 90067113590792198824411146) (lf 1080987063388209206) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1495239061920104460) (lf 134700107169812) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859795) (lf 7969849200743446724620) (lf 1859795) (lf 1859795))) (node (node (lf 1433745) (lf 16644137080) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 9150666030031676768320) (lf 11879702701) (lf 11879702701)) (node (lf 7986733079) (lf 1130514568285077542) (lf 7986733079) (lf 7986733079)) (node (lf 3244303) (lf 8191120063133374562326) (lf 3244303) (lf 3244303))) (node (node (lf 153937533648904) (lf 864785693569187884) (lf 153937533648904) (lf 153937533648904)) (node (lf 1126004372998078618) (lf 8486529211176512684116) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123160269275294) (lf 1130534361910591562) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522881) (lf 101166076264484) (lf 3522881) (lf 3522881))) (node (node (lf 1335331) (lf 8265096207105371308084) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 1103472077786349576) (lf 125907840344261) (lf 125907840344261)) (node (lf 61030076801067) (lf 999873890375827464) (lf 61030076801067) (lf 61030076801067)) (node (lf 3539313) (lf 1071961177267748926) (lf 3539313) (lf 3539313)))) (node (node (node (lf 13221666949) (lf 102263910383674) (lf 13221666949) (lf 13221666949)) (node (lf 1351106279510458404) (lf 7379562422871689527354) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 138001058545686) (lf 7449731147) (lf 7449731147)) (node (lf 974951) (lf 828747003763834900) (lf 974951) (lf 974951))) (node (node (lf 9731940489) (lf 10469425180) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 119860189937736) (lf 3691421747) (lf 3691421747)) (node (lf 6510288981) (lf 1130522265135022122) (lf 6510288981) (lf 6510288981)) (node (lf 3490077) (lf 882787995705966614) (lf 3490077) (lf 3490077))) (node (node (lf 102815008776339) (lf 116559775957036) (lf 102815008776339) (lf 102815008776339)) (node (lf 105565935583406) (lf 9150612001129799385178) (lf 105565935583406) (lf 105565935583406)) (node (lf 15504023779) (lf 5460866824533992112136) (lf 15504023779) (lf 15504023779)) (node (lf 3244369) (lf 101166210482214) (lf 3244369) (lf 3244369))) (node (node (lf 29140078338053) (lf 1026919678201331764) (lf 29140078338053) (lf 29140078338053)) (node (lf 15503794371) (lf 1103500665089097736) (lf 15503794371) (lf 15503794371)) (node (lf 62129856929871) (lf 8191020978444014092300) (lf 62129856929871) (lf 62129856929871)) (node (lf 3391869) (lf 130854232637544) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1155211) (lf 1008922871206674443) (lf 1155211) (lf 1155211)) (node (lf 1062946280693907596) (lf 9150539925943575281722) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 101553901350691461298454544) (lf 1130507970409906202) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056411) (lf 792714903646765076) (lf 2056411) (lf 2056411))) (node (node (lf 12013756563) (lf 123155772080156) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461588500) (lf 8265096220299510841420) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136354476007624) (lf 134701986414640) (lf 136354476007624) (lf 136354476007624)) (node (lf 3375405) (lf 828753601236353050) (lf 3375405) (lf 3375405))) (node (node (lf 86322065875085) (lf 9150666019036560490540) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 15033253984) (lf 1597507) (lf 1597507)) (node (lf 9003074083391570215076) (lf 828747002958528520) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3490139) (lf 909828291207708714) (lf 3490139) (lf 3490139))) (node (node (lf 99517413499013) (lf 102261695397942) (lf 99517413499013) (lf 99517413499013)) (node (lf 57730333745161) (lf 1130494775330652172) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454063665) (lf 7010456379322219577356) (lf 62129454063665) (lf 62129454063665)) (node (lf 85769020735499) (lf 8781623061066245931070) (lf 85769020735499) (lf 85769020735499))))) (node (node (node (node (lf 1204357) (lf 837768496066019380) (lf 8781650096957661364312) (lf 1204357)) (node (lf 12416589989) (lf 981901273039798326) (lf 12416589989) (lf 12416589989)) (node (lf 8043708269824413548682) (lf 1103473178103300116) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023669) (lf 7969786150348663422988) (lf 2023669) (lf 2023669))) (node (node (lf 7526974222789667537028) (lf 15301640203) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 9150539929242110165056) (lf 16040452267) (lf 16040452267)) (node (lf 12544308436063486509076) (lf 1103500666968145956) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3211529) (lf 8191048005539336503318) (lf 3211529) (lf 3211529))) (node (node (lf 7822230220957683957892) (lf 900814488306368556) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16711688377) (lf 13691076684) (lf 16711688377) (lf 16711688377)) (node (lf 6510338139) (lf 138001460822078) (lf 6510338139) (lf 6510338139)) (node (lf 3391803) (lf 7010528450110397169700) (lf 3391803) (lf 3391803))) (node (node (lf 12953313437) (lf 900818888634728500) (lf 12953313437) (lf 12953313437)) (node (lf 55531042021381) (lf 137999045009434) (lf 55531042021381) (lf 55531042021381)) (node (lf 66528037642343) (lf 7453340364479616499720) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359083) (lf 8191210149419573297200) (lf 3359083) (lf 3359083)))) (node (node (node (lf 2483134469) (lf 123154631229494) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 1080989262411497526) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886871693) (lf 134700107366420) (lf 130305886871693) (lf 130305886871693)) (node (lf 991349) (lf 909804097522712588) (lf 991349) (lf 991349))) (node (node (lf 1695883) (lf 9150359765465805717532) (lf 1695883) (lf 1695883)) (node (lf 132504104607919) (lf 8265060189303468556360) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510288981) (lf 134701315325990) (lf 6510288981) (lf 6510288981)) (node (lf 3408153) (lf 882806692101259286) (lf 3408153) (lf 3408153))) (node (node (lf 50031738724379) (lf 900814490588217388) (lf 50031738724379) (lf 50031738724379)) (node (lf 1564735) (lf 125358553464916) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 16442523728) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3195205) (lf 7231979450987862016036) (lf 3195205) (lf 3195205))) (node (node (lf 11208532131) (lf 9150539922645040398388) (lf 11208532131) (lf 11208532131)) (node (lf 125907571875973) (lf 1103475376321282056) (lf 125907571875973) (lf 125907571875973)) (node (lf 1630363545429098538) (lf 5534689831825006821388) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506547) (lf 107764488405060) (lf 3506547) (lf 3506547)))) (node (node (node (lf 188423) (lf 105560230330379) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 7527172404258653405242) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 1103500666028621846) (lf 16040714443) (lf 16040714443)) (node (lf 16645021926) (lf 6493992585651732906004) (lf 16645021926) (lf 16645021926))) (node (node (lf 11879456905) (lf 109961632350236) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 8855464086054305038408) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 1130534359763107882) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227941) (lf 909809593470238742) (lf 3227941) (lf 3227941))) (node (node (lf 8043492070650799079562) (lf 1008900881645305900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015844126878) (lf 1080983764853407834) (lf 105015844126878) (lf 105015844126878)) (node (lf 15504007331) (lf 7010393326728413020168) (lf 15504007331) (lf 15504007331)) (node (lf 3424597) (lf 1071957877524906022) (lf 3424597) (lf 3424597))) (node (node (lf 10773348927598900822020) (lf 8855473082258443518004) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 126457663258818) (lf 134699302060040) (lf 126457663258818) (lf 126457663258818)) (node (lf 132507192058063) (lf 6051207673089068548108) (lf 132507192058063) (lf 132507192058063)) (node (lf 3506557) (lf 882809987549134910) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1155085) (lf 1080980468130512980) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 119859250413626) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 999883787524096026) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 972878684514615316) (lf 2007277) (lf 2007277))) (node (node (lf 29139004465171) (lf 1035913683316555804) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716973625493) (lf 116561923440716) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232909905947) (lf 134702926594110) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522861) (lf 7453250302382673575962) (lf 3522861) (lf 3522861))) (node (node (lf 2080595991) (lf 954862082686631988) (lf 2080595991) (lf 2080595991)) (node (lf 13624713411) (lf 8855473108646722584676) (lf 13624713411) (lf 13624713411)) (node (lf 57731273482279) (lf 693629116385280008) (lf 57731273482279) (lf 57731273482279)) (node (lf 3375457) (lf 7453340383171314171946) (lf 3375457) (lf 3375457))) (node (node (lf 8412526040113556504708) (lf 918839882200645686) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14564270217) (lf 1130500272888872972) (lf 14564270217) (lf 14564270217)) (node (lf 1657386792259289136) (lf 7453223273088327909388) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 1116978478823964700) (lf 7969903274725300846660) (lf 1116978478823964700) (lf 1116978478823964700)))))) (node (node (node (node (node (lf 90117) (lf 954857688331354156) (lf 972885278631592004) (lf 90117)) (node (lf 88859811120685952352403462) (lf 954873077803057206) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829174317131) (lf 1130514566540247052) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175186096) (lf 828753600296828940) (lf 16175186096) (lf 16175186096))) (node (node (lf 81000833945388945089052676) (lf 1117012563684425818) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 126456320278586) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 1130494776941264932) (lf 14295916739) (lf 14295916739)) (node (lf 3227907) (lf 882786896194338836) (lf 3227907) (lf 3227907))) (node (node (lf 99516339626131) (lf 9150666010240467468316) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638307680295) (lf 123158993305676) (lf 34638307680295) (lf 34638307680295)) (node (lf 1558297154224209946) (lf 16845832272) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3326257) (lf 972878684917268506) (lf 3326257) (lf 3326257))) (node (node (lf 6375858207) (lf 1080962874132054068) (lf 6375858207) (lf 6375858207)) (node (lf 1859779) (lf 9150666049822886068324) (lf 1859779) (lf 1859779)) (node (lf 16040911075) (lf 8781388844198808289288) (lf 16040911075) (lf 16040911075)) (node (lf 3391845) (lf 909820590197129258) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597579) (lf 1026919680415924276) (lf 1597579) (lf 1597579)) (node (lf 101166882275492) (lf 14227767350) (lf 101166882275492) (lf 101166882275492)) (node (lf 1679437) (lf 1130500273425743892) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 101164465651724) (lf 2056439) (lf 2056439))) (node (node (lf 385041) (lf 136348770959466) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 1026926275271098432) (lf 1450033) (lf 1450033)) (node (lf 1098997070630109380) (lf 1103478676869480486) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3195149) (lf 828753600967917590) (lf 3195149) (lf 3195149))) (node (node (lf 10604437650) (lf 11543167020) (lf 10604437650) (lf 10604437650)) (node (lf 34638576050203) (lf 981901274113589332) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913153249393756454942) (lf 1103500669115629636) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277119) (lf 8781415881189735350308) (lf 3277119) (lf 3277119))) (node (node (lf 15101075613) (lf 8265060178308352278580) (lf 15101075613) (lf 15101075613)) (node (lf 112713432342723) (lf 138003608412254) (lf 112713432342723) (lf 112713432342723)) (node (lf 66527500738633) (lf 7453367386077380771848) (lf 66527500738633) (lf 66527500738633)) (node (lf 3285391) (lf 972874283515314224) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000343173) (lf 442379) (lf 10000343173) (lf 10000343173)) (node (lf 837764100167843978) (lf 1117019159478976566) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1062962225558880396) (lf 1130493676490096662) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007269) (lf 828744804740546580) (lf 2007269) (lf 2007269))) (node (node (lf 1187857) (lf 8855247889082935050268) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 8043735289215570313288) (lf 132503030833297) (lf 132503030833297)) (node (lf 8120967257) (lf 138001058709546) (lf 8120967257) (lf 8120967257)) (node (lf 3195163) (lf 101165136936982) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 112161729380396) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 34638576148527) (lf 1117009263874359380) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101313240) (lf 1103512765085892696) (lf 15101313240) (lf 15101313240)) (node (lf 3244363) (lf 6494019617145101828134) (lf 3244363) (lf 3244363))) (node (node (lf 12013854883) (lf 9150566944242804670516) (lf 12013854883) (lf 12013854883)) (node (lf 8412670172896167502018) (lf 138001058430984) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175177901) (lf 6493920523659648335884) (lf 16175177901) (lf 16175177901)) (node (lf 3424633) (lf 12348883024) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13490069641) (lf 112157300195339) (lf 13490069641) (lf 13490069641)) (node (lf 130303739125901) (lf 7822338323837052616762) (lf 130303739125901) (lf 130303739125901)) (node (lf 53331750395977) (lf 1130493676758532122) (lf 53331750395977) (lf 53331750395977)) (node (lf 1693419988130267224) (lf 747678907372978196) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10134659219) (lf 954848890023739420) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 126457259802696) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930389) (lf 1103489672657010736) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260711) (lf 8781623039076013375510) (lf 3260711) (lf 3260711))) (node (node (lf 15944730714125) (lf 125355869110316) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926223028272) (lf 136354072559706) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604255219359170596) (lf 666607517010395144) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3408215) (lf 828759099868315690) (lf 3408215) (lf 3408215))) (node (node (lf 125906229436579) (lf 12080463924) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729796874309) (lf 1130484879725854732) (lf 57729796874309) (lf 57729796874309)) (node (lf 131957436039342) (lf 675616915288408076) (lf 131957436039342) (lf 131957436039342)) (node (lf 810733704162213916) (lf 909831585313407038) (lf 810733704162213916) (lf 810733704162213916))))) (node (node (node (node (lf 286727) (lf 94565113888779) (lf 111057654382666) (lf 286727)) (node (lf 126455515504802) (lf 1080973869248479286) (lf 126455515504802) (lf 126455515504802)) (node (lf 58829979607107) (lf 134699570495500) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 7010528436916257636364) (lf 974947) (lf 974947))) (node (node (lf 112710479126669) (lf 123154631311456) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449600047) (lf 131953878499386) (lf 7449600047) (lf 7449600047)) (node (lf 981901281160872082) (lf 1130500274499485732) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3416479) (lf 999880487445594132) (lf 3416479) (lf 3416479))) (node (node (lf 117108525670533) (lf 7822230229749414133804) (lf 117108525670533) (lf 117108525670533)) (node (lf 65425170161687) (lf 9150611993433217990732) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610245001371) (lf 16443179112) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 882790196339834906) (lf 3473717) (lf 3473717))) (node (node (lf 1826975) (lf 102266661453876) (lf 1826975) (lf 1826975)) (node (lf 55530236715075) (lf 15435907174) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805726941351) (lf 882806691161735176) (lf 135805726941351) (lf 135805726941351)) (node (lf 3539301) (lf 972878686393663536) (lf 3539301) (lf 3539301)))) (node (node (node (lf 873787397950750852) (lf 1116991672963498036) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 101166882259080) (lf 1117012562409111606) (lf 101166882259080) (lf 101166882259080)) (node (lf 44535388872717) (lf 1130507970007253012) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056419) (lf 7231979437793722482700) (lf 2056419) (lf 2056419))) (node (node (lf 81605370723245044590002182) (lf 1117024658312331376) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491191824) (lf 1080969471202246720) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1098997070629994644) (lf 138001058676774) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3326221) (lf 828755799991205910) (lf 3326221) (lf 3326221))) (node (node (lf 5972877321) (lf 9150422824656682041388) (lf 5972877321) (lf 5972877321)) (node (lf 105015911276699) (lf 8855446078252865290324) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008928926708908190) (lf 1130525565817438282) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3440961) (lf 792723701350400036) (lf 3440961) (lf 3440961))) (node (node (lf 123158188507292) (lf 9150503893848021368884) (lf 123158188507292) (lf 123158188507292)) (node (lf 125907840311491) (lf 1130484879457419272) (lf 125907840311491) (lf 125907840311491)) (node (lf 13282196226605860044872) (lf 909801896888844296) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3408241) (lf 972881985465417790) (lf 3408241) (lf 3408241)))) (node (node (node (lf 11074117765) (lf 981886982677020730) (lf 11074117765) (lf 11074117765)) (node (lf 26941055131661) (lf 1117024657037197366) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1130500273559961622) (lf 6376005711) (lf 6376005711)) (node (lf 8121147495) (lf 6051225691885624573972) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 1026906483658768412) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607889) (lf 9150539933640156676168) (lf 132504104607889) (lf 132504104607889)) (node (lf 991321) (lf 1130514568553513002) (lf 991321) (lf 991321)) (node (lf 3375389) (lf 855766399552307222) (lf 3375389) (lf 3375389))) (node (node (lf 102814874558611) (lf 954857686116761644) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 136353669906516) (lf 106115691405487) (lf 106115691405487)) (node (lf 6778806339) (lf 130849736343656) (lf 6778806339) (lf 6778806339)) (node (lf 3490125) (lf 855785095410728998) (lf 3490125) (lf 3490125))) (node (node (lf 8338730055520019054755) (lf 9150593965840568942644) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172895966150788) (lf 1130514566271811592) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1080994217999302828) (lf 7453151215494289850380) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 3187075) (lf 1071975470918910040) (lf 3187075) (lf 3187075)))) (node (node (node (lf 221195) (lf 13690830859) (lf 221195) (lf 221195)) (node (lf 130303739076749) (lf 112162668904506) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553310987325458780586000) (lf 1130500273828397082) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1121531563521802424) (lf 765693305882492948) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10403111059) (lf 119857237147676) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461703204) (lf 131954818023496) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 123159866671304) (lf 1103500667773452336) (lf 123159866671304) (lf 123159866671304)) (node (lf 3195179) (lf 6493992588950267789338) (lf 3195179) (lf 3195179))) (node (node (lf 156132597465100) (lf 1080958476085968940) (lf 156132597465100) (lf 156132597465100)) (node (lf 12953575601) (lf 1035951066711900256) (lf 12953575601) (lf 12953575601)) (node (lf 1099008066820260036) (lf 7969669054559328321544) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3391835) (lf 792726999885283370) (lf 3391835) (lf 3391835))) (node (node (lf 12148056197) (lf 918836583665713206) (lf 12148056197) (lf 12148056197)) (node (lf 57730333810761) (lf 1103472078054785036) (lf 57730333810761) (lf 57730333810761)) (node (lf 62129856913489) (lf 6272586616372495335436) (lf 62129856913489) (lf 62129856913489)) (node (lf 954848892238331932) (lf 1071961172301447230) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 548899) (lf 11543085067) (lf 1071975465952673872) (lf 548899)) (node (lf 12416589991) (lf 1035940071326974006) (lf 12416589991) (lf 12416589991)) (node (lf 113813212455107) (lf 1130485979774369812) (lf 113813212455107) (lf 113813212455107)) (node (lf 811059) (lf 765688909446594572) (lf 811059) (lf 811059))) (node (node (lf 112711552835717) (lf 125351439925259) (lf 112711552835717) (lf 112711552835717)) (node (lf 16040468655) (lf 9150503900445091135552) (lf 16040468655) (lf 16040468655)) (node (lf 12544308436063486623764) (lf 1130514568150859812) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3547567) (lf 6272586621870053474326) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 9150395803058917769260) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953526453) (lf 9150621000632472748108) (lf 12953526453) (lf 12953526453)) (node (lf 1126021967331803290) (lf 138001460625470) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3408183) (lf 828753601907441700) (lf 3408183) (lf 3408183))) (node (node (lf 12819095703) (lf 8043681235024925491252) (lf 12819095703) (lf 12819095703)) (node (lf 55530505183301) (lf 16107044970) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129454243941) (lf 999900281473581064) (lf 62129454243941) (lf 62129454243941)) (node (lf 3228009) (lf 7453340386469849055280) (lf 3228009) (lf 3228009)))) (node (node (node (lf 2483101701) (lf 112159514787894) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 1117015860944044086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1495237412451287052) (lf 137998642053140) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859763) (lf 855760901994168332) (lf 1859763) (lf 1859763))) (node (node (lf 1695889) (lf 6641602571436743295004) (lf 1695889) (lf 1695889)) (node (lf 132503030849709) (lf 131954281152576) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856315781142) (lf 134701315129382) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3260687) (lf 828759098526138390) (lf 3260687) (lf 3260687))) (node (node (lf 153937533632520) (lf 105564659515436) (lf 153937533632520) (lf 153937533632520)) (node (lf 1126004372998013082) (lf 1026937270387376212) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610177917086) (lf 134704670638160) (lf 122610177917086) (lf 122610177917086)) (node (lf 3547567) (lf 972878685588357156) (lf 3547567) (lf 3547567))) (node (node (lf 2617548835) (lf 8412670159695316156468) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342661) (lf 1130493675550572552) (lf 112713432342661) (lf 112713432342661)) (node (lf 61030076604459) (lf 972852293282758664) (lf 61030076604459) (lf 61030076604459)) (node (lf 3359091) (lf 909834889216999492) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221798021) (lf 1080966174479351866) (lf 13221798021) (lf 13221798021)) (node (lf 1351106279510458380) (lf 8043645209526441345082) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449862223) (lf 1130507970141470742) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 7453178241490100633620) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187981) (lf 102265050841116) (lf 1187981) (lf 1187981)) (node (lf 3959857203) (lf 9150593976835685220424) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 1130525563669954602) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522845) (lf 7969876227838769135638) (lf 3522845) (lf 3522845))) (node (node (lf 120409073901723) (lf 8265123224305089069100) (lf 120409073901723) (lf 120409073901723)) (node (lf 105565935583390) (lf 125358956118106) (lf 105565935583390) (lf 105565935583390)) (node (lf 15369789635) (lf 6051162634893771505672) (lf 15369789635) (lf 15369789635)) (node (lf 3342673) (lf 972878685722574886) (lf 3342673) (lf 3342673))) (node (node (lf 55528894341157) (lf 8855464075059188760628) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503843529) (lf 1130522262853320712) (lf 15503843529) (lf 15503843529)) (node (lf 13503521126143666995246) (lf 666609717644263436) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3416479) (lf 882809985938522174) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1269899) (lf 1008922874092453972) (lf 1269899) (lf 1269899)) (node (lf 1062944631225090188) (lf 116560715481146) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461164236816) (lf 1130514567479771162) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2056379) (lf 855785094202769428) (lf 2056379) (lf 2056379))) (node (node (lf 14161240211) (lf 1026906484061798428) (lf 14161240211) (lf 14161240211)) (node (lf 101716973740197) (lf 954875278302806092) (lf 101716973740197) (lf 101716973740197)) (node (lf 1117015867454554312) (lf 138000521297968) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3440941) (lf 6494019610548032061466) (lf 3440941) (lf 3440941))) (node (node (lf 10537312397) (lf 136350985551916) (lf 10537312397) (lf 10537312397)) (node (lf 5033730115) (lf 9150666047623862812768) (lf 5033730115) (lf 5033730115)) (node (lf 1099008066820014244) (lf 7010456377123196321800) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3539291) (lf 972878685991010346) (lf 3539291) (lf 3539291))) (node (node (lf 125906229502117) (lf 1116994970222805046) (lf 125906229502117) (lf 125906229502117)) (node (lf 12101532535098593321028) (lf 1103475376589717516) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1657386792662138960) (lf 7453178237092054122508) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 85771235967004) (lf 8781650082664010203198) (lf 85771235967004) (lf 85771235967004))))) (node (node (node (node (lf 1335429) (lf 918833289358835764) (lf 1071975465952804952) (lf 1335429)) (node (lf 11879620745) (lf 1008922871206674486) (lf 11879620745) (lf 11879620745)) (node (lf 927853687049044106) (lf 1130494775867523092) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056437) (lf 792710507210866700) (lf 2056437) (lf 2056437))) (node (node (lf 7527046280383705464964) (lf 15435874315) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 116561118134336) (lf 12819226791) (lf 12819226791)) (node (lf 119311307530437) (lf 134701181108260) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227913) (lf 6272631657866327261206) (lf 3227913) (lf 3227913))) (node (node (lf 954862087519248516) (lf 981879282806997036) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136352328261812) (lf 9150666036628746534988) (lf 136352328261812) (lf 136352328261812)) (node (lf 53332690034719) (lf 1071961172771455038) (lf 53332690034719) (lf 53332690034719)) (node (lf 3440955) (lf 7453250307880231714852) (lf 3440955) (lf 3440955))) (node (node (lf 15100797085) (lf 8855337974269622157364) (lf 15100797085) (lf 15100797085)) (node (lf 97926090784102505085681668) (lf 137999850315814) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129454243913) (lf 855758701360300040) (lf 62129454243913) (lf 62129454243913)) (node (lf 3441003) (lf 855780693203468336) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630618117) (lf 9329000502) (lf 4630618117) (lf 4630618117)) (node (lf 102816082649251) (lf 1117018059967332406) (lf 102816082649251) (lf 102816082649251)) (node (lf 130305886822541) (lf 137998642249748) (lf 130305886822541) (lf 130305886822541)) (node (lf 958565) (lf 8781559983183671934988) (lf 958565) (lf 958565))) (node (node (lf 1433759) (lf 94568469331996) (lf 1433759) (lf 1433759)) (node (lf 12953460909) (lf 918844282260521032) (lf 12953460909) (lf 12953460909)) (node (lf 5973385289) (lf 137999850209318) (lf 5973385289) (lf 5973385289)) (node (lf 3424537) (lf 909828289865531414) (lf 3424537) (lf 3424537))) (node (node (lf 50031738740763) (lf 9150485875051465343020) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 1035944469642133588) (lf 35738356244535) (lf 35738356244535)) (node (lf 193520556818520) (lf 134706147213392) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227973) (lf 855774094523088932) (lf 3227973) (lf 3227973))) (node (node (lf 11476967587) (lf 116560312827956) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 1130496974085505032) (lf 125908377247941) (lf 125908377247941)) (node (lf 1630363545428901930) (lf 5682263784414951669772) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539315) (lf 111063023091786) (lf 3539315) (lf 3539315)))) (node (node (node (lf 319495) (lf 109958276907019) (lf 319495) (lf 319495)) (node (lf 97318390292621) (lf 8043681238323460374586) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827023) (lf 1130525562327777302) (lf 1827023) (lf 1827023)) (node (lf 2039929) (lf 828752501322055700) (lf 2039929) (lf 2039929))) (node (node (lf 1450129) (lf 8412634117704157593628) (lf 1450129) (lf 1450129)) (node (lf 3691405331) (lf 9150611991234194735176) (lf 3691405331) (lf 3691405331)) (node (lf 6510288969) (lf 134702523875376) (lf 6510288969) (lf 6510288969)) (node (lf 3326245) (lf 972859988790345750) (lf 3326245) (lf 3326245))) (node (node (lf 8043618172539944263818) (lf 9150593961442522431532) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581121) (lf 1117012562409242714) (lf 1581121) (lf 1581121)) (node (lf 1035953273856082082) (lf 7231754255613330292744) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3473749) (lf 7231979452087373643814) (lf 3473749) (lf 3473749))) (node (node (lf 11611185315) (lf 9150620987438333214772) (lf 11611185315) (lf 11611185315)) (node (lf 15436677314) (lf 137997836943368) (lf 15436677314) (lf 15436677314)) (node (lf 132507192058031) (lf 6272568601973985820684) (lf 132507192058031) (lf 132507192058031)) (node (lf 3539325) (lf 8781532989073698357310) (lf 3539325) (lf 3539325)))) (node (node (node (lf 42333143965709) (lf 1117009265149542484) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288719399) (lf 123157785346106) (lf 3288719399) (lf 3288719399)) (node (lf 745555) (lf 1130525562596212762) (lf 745555) (lf 745555)) (node (lf 16779215084) (lf 101165002719252) (lf 16779215084) (lf 16779215084))) (node (node (lf 3557007381) (lf 9150620974244193681436) (lf 3557007381) (lf 3557007381)) (node (lf 1098979476296319140) (lf 981896876067078220) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232909840411) (lf 138001461477438) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 828759098794573850) (lf 3178801) (lf 3178801))) (node (node (lf 4228112411) (lf 981883680853508148) (lf 4228112411) (lf 4228112411)) (node (lf 14161584323) (lf 9150621013826612281444) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616103) (lf 6272631650169745866760) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408225) (lf 7969849217236121141290) (lf 3408225) (lf 3408225))) (node (node (lf 1368103) (lf 1008911876090232886) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 134702523580428) (lf 119310502109321) (lf 119310502109321)) (node (lf 132507192107185) (lf 738667310071709708) (lf 132507192107185) (lf 132507192107185)) (node (lf 810742500255236140) (lf 909834883848290372) (lf 810742500255236140) (lf 810742500255236140)))))) (node (node (node (node (node (lf 155653) (lf 981879282806915083) (lf 999906876395864132) (lf 155653)) (node (lf 11745419427) (lf 981894675969933366) (lf 11745419427) (lf 11745419427)) (node (lf 50032947060803) (lf 134699570298892) (lf 50032947060803) (lf 50032947060803)) (node (lf 16175169712) (lf 7453232280287582666764) (lf 16175169712) (lf 16175169712))) (node (node (lf 81000834017446539126980612) (lf 14630871130) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449468971) (lf 1080966172667363386) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 1103475378200330276) (lf 14295916691) (lf 14295916691)) (node (lf 3260675) (lf 882786897804951572) (lf 3260675) (lf 3260675))) (node (node (lf 117108525670547) (lf 136349911810076) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307680279) (lf 8486529206778466173004) (lf 34638307680279) (lf 34638307680279)) (node (lf 1558295504352788506) (lf 134704671424600) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375413) (lf 999900282681540634) (lf 3375413) (lf 3375413))) (node (node (lf 1302683) (lf 1116991671687888948) (lf 1302683) (lf 1302683)) (node (lf 14161633475) (lf 131956697071716) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 828753600028393480) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424613) (lf 8191327239711350259754) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335443) (lf 98965375500340) (lf 1335443) (lf 1335443)) (node (lf 96768164659336) (lf 1026940568519524406) (lf 96768164659336) (lf 96768164659336)) (node (lf 44535388921925) (lf 134702523645972) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 972878683977744396) (lf 2023651) (lf 2023651))) (node (node (lf 647185) (lf 868363) (lf 647185) (lf 647185)) (node (lf 62126769446957) (lf 125357211287616) (lf 62126769446957) (lf 62126769446957)) (node (lf 1098997070630109332) (lf 1130500274633703462) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3244301) (lf 7969741119849947774998) (lf 3244301) (lf 3244301))) (node (node (lf 1294487) (lf 7527109346167288709164) (lf 1294487) (lf 1294487)) (node (lf 1414164371814629418) (lf 9150566961834990714964) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 123710025195727) (lf 134703328591940) (lf 123710025195727) (lf 123710025195727)) (node (lf 3350935) (lf 7010555471708161441828) (lf 3350935) (lf 3350935))) (node (node (lf 15101075601) (lf 8412634130898297126964) (lf 15101075601) (lf 15101075601)) (node (lf 117111478853827) (lf 1103458883646619656) (lf 117111478853827) (lf 117111478853827)) (node (lf 66528037642313) (lf 882780299124572168) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309935) (lf 8781623053369664536624) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074084997) (lf 1138742) (lf 11074084997) (lf 11074084997)) (node (lf 837765199679471754) (lf 15435874358) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 129756131000460) (lf 1130494776001740822) (lf 129756131000460) (lf 129756131000460)) (node (lf 2007253) (lf 7010438369321756573716) (lf 2007253) (lf 2007253))) (node (node (lf 1140957193) (lf 9150395794262824747036) (lf 1140957193) (lf 1140957193)) (node (lf 12953460881) (lf 8265096218100487585864) (lf 12953460881) (lf 12953460881)) (node (lf 794713) (lf 855777395541000234) (lf 794713) (lf 794713)) (node (lf 3277083) (lf 1071957876451164182) (lf 3277083) (lf 3277083))) (node (node (lf 87421711769747) (lf 8043735273822407524396) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576148511) (lf 14227947604) (lf 34638576148511) (lf 34638576148511)) (node (lf 1859683) (lf 134705073422430) (lf 1859683) (lf 1859683)) (node (lf 3342667) (lf 828755801064947750) (lf 3342667) (lf 3342667))) (node (node (lf 15235080355) (lf 119858847760436) (lf 15235080355) (lf 15235080355)) (node (lf 7822338331541218279556) (lf 1130507969201946632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676941) (lf 828743704692031500) (lf 15906676941) (lf 15906676941)) (node (lf 3449251) (lf 130854232637520) (lf 3449251) (lf 3449251)))) (node (node (node (lf 109960827576452) (lf 112159515033676) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390243469) (lf 8043699252721969889338) (lf 97318390243469) (lf 97318390243469)) (node (lf 62127843418185) (lf 1130494776270176282) (lf 62127843418185) (lf 62127843418185)) (node (lf 136905775325369) (lf 6494019607249497178132) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403094675) (lf 8855392004271011168284) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1117002666804592712) (lf 12550824083) (lf 12550824083)) (node (lf 136903762026697) (lf 1130514568956166192) (lf 136903762026697) (lf 136903762026697)) (node (lf 3309863) (lf 999881587628425238) (lf 3309863) (lf 3309863))) (node (node (lf 156132597514260) (lf 8855473077860397006892) (lf 156132597514260) (lf 156132597514260)) (node (lf 21475369008) (lf 1026943867457142880) (lf 21475369008) (lf 21475369008)) (node (lf 13134604253569890156580) (lf 828744803935240200) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424599) (lf 7010555475006696325162) (lf 3424599) (lf 3424599))) (node (node (lf 12148121765) (lf 9150666023434607001652) (lf 12148121765) (lf 12148121765)) (node (lf 44535120437257) (lf 1103464381473275916) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080995317645164718) (lf 8191029985643268849676) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 85771235541020) (lf 972881979022901310) (lf 85771235541020) (lf 85771235541020))))) (node (node (node (node (lf 286731) (lf 94567328989228) (lf 8191327257303536304202) (lf 286731)) (node (lf 11879637157) (lf 13422362678) (lf 11879637157) (lf 11879637157)) (node (lf 99739700883462732043010058) (lf 137998105378828) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 7231889365801174908940) (lf 974931) (lf 974931))) (node (node (lf 112711552868493) (lf 1080987065200279648) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879702699) (lf 136351925076026) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 134702523777060) (lf 1744981) (lf 1744981)) (node (lf 3449251) (lf 81370840432660) (lf 3449251) (lf 3449251))) (node (node (lf 117110136348821) (lf 8043591158634331406380) (lf 117110136348821) (lf 117110136348821)) (node (lf 11437512784544503578662) (lf 125358016593996) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410684874907) (lf 134706147819630) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506485) (lf 909811792493494298) (lf 3506485) (lf 3506485))) (node (node (lf 10671579287) (lf 105565196386356) (lf 10671579287) (lf 10671579287)) (node (lf 55530505150531) (lf 9150666050922397696102) (lf 55530505150531) (lf 55530505150531)) (node (lf 16040911015) (lf 909828288926007304) (lf 16040911015) (lf 16040911015)) (node (lf 3359079) (lf 101166881767472) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1089541) (lf 12080021511) (lf 1089541) (lf 1089541)) (node (lf 1400875) (lf 14630469686) (lf 1400875) (lf 1400875)) (node (lf 1495239061920104516) (lf 1103489670777962516) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2056403) (lf 7453340366678639755276) (lf 2056403) (lf 2056403))) (node (node (lf 1187979) (lf 16643981319) (lf 1187979) (lf 1187979)) (node (lf 11216124835161333678096) (lf 1116998268758081600) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6376071191) (lf 1103486373450989606) (lf 6376071191) (lf 6376071191)) (node (lf 3162383) (lf 7453250300183650320406) (lf 3162383) (lf 3162383))) (node (node (lf 5972860937) (lf 102266124582956) (lf 5972860937) (lf 5972860937)) (node (lf 105015911211163) (lf 9150593983432754987092) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160269373598) (lf 134703731245130) (lf 123160269373598) (lf 123160269373598)) (node (lf 3473729) (lf 8781442902787499622436) (lf 3473729) (lf 3473729))) (node (node (lf 123158188507280) (lf 112162266251316) (lf 123158188507280) (lf 123158188507280)) (node (lf 125908377182403) (lf 1130485978969063432) (lf 125908377182403) (lf 125908377182403)) (node (lf 13282196226605860028488) (lf 909801898499457032) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3457393) (lf 999903583229689918) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221601413) (lf 1008908580441292858) (lf 13221601413) (lf 13221601413)) (node (lf 24741897609229) (lf 16107044918) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 101165137043478) (lf 7449747535) (lf 7449747535)) (node (lf 991351) (lf 6272586620770541846548) (lf 991351) (lf 991351))) (node (node (lf 5435957257) (lf 1080949679992520732) (lf 5435957257) (lf 5435957257)) (node (lf 8855301943827497320592) (lf 116561655005256) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287332425) (lf 134701583564842) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391773) (lf 8781505945485701529622) (lf 3391773) (lf 3391773))) (node (node (lf 120407060603027) (lf 8855392013067104190508) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405471) (lf 9150593986731289870426) (lf 106115691405471) (lf 106115691405471)) (node (lf 7181492323) (lf 134706147213416) (lf 7181492323) (lf 7181492323)) (node (lf 3178833) (lf 882806693175001126) (lf 3178833) (lf 3178833))) (node (node (lf 1351717) (lf 123157382692916) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167501956) (lf 134699301863432) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1957999) (lf 666609716033650700) (lf 1957999) (lf 1957999)) (node (lf 3219847) (lf 122058139566174) (lf 3219847) (lf 3219847)))) (node (node (node (lf 352267) (lf 13691347020) (lf 352267) (lf 352267)) (node (lf 792728653582860428) (lf 8412670162993851039802) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 101553901283135817486237712) (lf 134702523695130) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1121531563521802424) (lf 828759098391920660) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013723795) (lf 1008892085552283676) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461703188) (lf 136352864600136) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136354476007636) (lf 1103503966308384816) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244331) (lf 828752501724708890) (lf 3244331) (lf 3244331))) (node (node (lf 10537361557) (lf 1116987273641803820) (lf 10537361557) (lf 10537361557)) (node (lf 12953526449) (lf 8855473106447699329120) (lf 12953526449) (lf 12953526449)) (node (lf 1099008066820260004) (lf 8191029983444245594120) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3440987) (lf 8781442906086034505770) (lf 3440987) (lf 3440987))) (node (node (lf 15369412773) (lf 981886979388424246) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852041) (lf 1130493675819008012) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129856913457) (lf 6493947545257412608012) (lf 62129856913457) (lf 62129856913457)) (node (lf 981870490002604060) (lf 8191327250706466537534) (lf 981870490002604060) (lf 981870490002604060))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543863340) (lf 122052770775120) (lf 77978150488493595035746308)) (node (lf 11879637129) (lf 1117004865827602486) (lf 11879637129) (lf 11879637129)) (node (lf 120410416455883) (lf 1130488178797658132) (lf 120410416455883) (lf 120410416455883)) (node (lf 679987) (lf 8781415867995595816972) (lf 679987) (lf 679987))) (node (node (lf 112711552966797) (lf 1080989262411497483) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 112163071557696) (lf 11745452199) (lf 11745452199)) (node (lf 102762974708232082422267924) (lf 134701180911652) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3383707) (lf 828747003898052630) (lf 3383707) (lf 3383707))) (node (node (lf 954862087519248530) (lf 98967589650476) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 136902151184565) (lf 126457528238156) (lf 136902151184565) (lf 136902151184565)) (node (lf 1126020317460381850) (lf 1130525565012131902) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3522871) (lf 6494019616045590200356) (lf 3522871) (lf 3522871))) (node (node (lf 14966579351) (lf 8265042163909842763828) (lf 14966579351) (lf 14966579351)) (node (lf 55531042054213) (lf 16643981418) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500755045) (lf 101164197412872) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309929) (lf 855780691592855600) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630585349) (lf 116557561364534) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 15033172022) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871749) (lf 1103500665894404116) (lf 130305886871749) (lf 130305886871749)) (node (lf 1728691) (lf 882782498147827724) (lf 1728691) (lf 1728691))) (node (node (lf 1302667) (lf 7822194192156302082076) (lf 1302667) (lf 1302667)) (node (lf 12953460911) (lf 136352327729216) (lf 12953460911) (lf 12953460911)) (node (lf 1540295949653000214) (lf 137999850012710) (lf 1540295949653000214) (lf 1540295949653000214)) (node (lf 3293455) (lf 7969786155846221561878) (lf 3293455) (lf 3293455))) (node (node (lf 1269787) (lf 7527172396562072010796) (lf 1269787) (lf 1269787)) (node (lf 1126002723126591642) (lf 8855464092651374805076) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 122053643190352) (lf 1843297) (lf 1843297)) (node (lf 3359043) (lf 101166076461092) (lf 3359043) (lf 3359043))) (node (node (lf 2885984291) (lf 954862084163272756) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 1103473177297993736) (lf 125908377215173) (lf 125908377215173)) (node (lf 58830516477995) (lf 999873891047030792) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391859) (lf 107764488208452) (lf 3391859) (lf 3391859)))) (node (node (node (lf 7231862348606289805445) (lf 1116994971498381370) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1351104630041640972) (lf 864793390150582330) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1695947) (lf 1130514567211335702) (lf 1695947) (lf 1695947)) (node (lf 974903) (lf 693635711844433940) (lf 974903) (lf 974903))) (node (node (lf 11879456909) (lf 105563585773596) (lf 11879456909) (lf 11879456909)) (node (lf 3557187619) (lf 123158724870216) (lf 3557187619) (lf 3557187619)) (node (lf 5973385289) (lf 134701583761450) (lf 5973385289) (lf 5973385289)) (node (lf 3178789) (lf 8191237156723686408214) (lf 3178789) (lf 3178789))) (node (node (lf 120409073868947) (lf 9150566939844758159404) (lf 120409073868947) (lf 120409073868947)) (node (lf 864796144299262110) (lf 9150621008329054142554) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15369789603) (lf 6272523563778688778248) (lf 15369789603) (lf 15369789603)) (node (lf 3375445) (lf 999900283486847014) (lf 3375445) (lf 3375445))) (node (node (lf 10773132750418740527108) (lf 9150611980239078457396) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503843523) (lf 1103503963624030216) (lf 15503843523) (lf 15503843523)) (node (lf 13503521126143666798638) (lf 8781316788803793485836) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 3441021) (lf 7969876249829001691198) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1400971) (lf 116555346771979) (lf 1400971) (lf 1400971)) (node (lf 1062946280693858444) (lf 981886980462428218) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1728595) (lf 137999044706330) (lf 1728595) (lf 1728595)) (node (lf 3113076) (lf 882806691967041556) (lf 3113076) (lf 3113076))) (node (node (lf 7748434236364146507923) (lf 9150611967044938924060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973740181) (lf 8855392030659290234956) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 1103512762401538096) (lf 1794139) (lf 1794139)) (node (lf 3457325) (lf 828755800259641370) (lf 3457325) (lf 3457325))) (node (node (lf 86321998758028) (lf 900818886352879668) (lf 86321998758028) (lf 86321998758028)) (node (lf 11880144581317376901187) (lf 131956428636256) (lf 11880144581317376901187) (lf 11880144581317376901187)) (node (lf 1892455) (lf 7231817306008113594376) (lf 1892455) (lf 1892455)) (node (lf 3277151) (lf 101166479114282) (lf 3277151) (lf 3277151))) (node (node (lf 125905692565637) (lf 12482723894) (lf 125905692565637) (lf 125905692565637)) (node (lf 14564270277) (lf 1130496974353940492) (lf 14564270277) (lf 14564270277)) (node (lf 1657386792662138928) (lf 6272631652368769122316) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 1080949681804935196) (lf 1071961172301643838) (lf 1080949681804935196) (lf 1080949681804935196))))) (node (node (node (node (lf 1597573) (lf 954862086377865268) (lf 1597573) (lf 1597573)) (node (lf 12416491657) (lf 116555346772022) (lf 12416491657) (lf 12416491657)) (node (lf 981897982156300426) (lf 1103475377126588436) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007267) (lf 855785093665898508) (lf 2007267) (lf 2007267))) (node (node (lf 7527046286980976582794) (lf 131948912394251) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040452263) (lf 981890278997311552) (lf 16040452263) (lf 16040452263)) (node (lf 119311307530389) (lf 1103512761596231716) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293449) (lf 6493992586751244533782) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 1008900880973873196) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 131955086458956) (lf 1531963) (lf 1531963)) (node (lf 6510338127) (lf 1103512763341062206) (lf 6510338127) (lf 6510338127)) (node (lf 3522875) (lf 765702101975515172) (lf 3522875) (lf 3522875))) (node (node (lf 15101075615) (lf 9150485879449511854132) (lf 15101075615) (lf 15101075615)) (node (lf 97926681079912863791333380) (lf 138000118751274) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500755017) (lf 7969849198544423469064) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457387) (lf 882802289357127728) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483200005) (lf 131948911968267) (lf 2483200005) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 15301640246) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129756131049668) (lf 1103512760522489876) (lf 129756131049668) (lf 129756131049668)) (node (lf 958549) (lf 1071933684510949388) (lf 958549) (lf 958549))) (node (node (lf 1695903) (lf 7527082315773431414812) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 8855355999663247949896) (lf 11879686289) (lf 11879686289)) (node (lf 8120901717) (lf 1130534359494672422) (lf 8120901717) (lf 8120901717)) (node (lf 3490073) (lf 101165136740374) (lf 3490073) (lf 3490073))) (node (node (lf 85231410240267290920763402) (lf 109962706092076) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35738356244527) (lf 8855473099850629562452) (lf 35738356244527) (lf 35738356244527)) (node (lf 193520556818512) (lf 138004682096720) (lf 193520556818512) (lf 193520556818512)) (node (lf 3342661) (lf 855774096133701668) (lf 3342661) (lf 3342661))) (node (node (lf 12013838499) (lf 8265123228703135580212) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 1103478674856214536) (lf 117111747289221) (lf 117111747289221)) (node (lf 1630361895557480490) (lf 6051198665889813790732) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3252619) (lf 972888582535184458) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122313) (lf 1080973871060746312) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 8855337977568157040698) (lf 130304007577771) (lf 130304007577771)) (node (lf 1958095) (lf 134700241584150) (lf 1958095) (lf 1958095)) (node (lf 13872496543863466164312) (lf 738671708118220820) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1204243) (lf 918820093004709916) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 125357748158536) (lf 12550840499) (lf 12550840499)) (node (lf 8120967257) (lf 138001058758704) (lf 8120967257) (lf 8120967257)) (node (lf 3162407) (lf 82470352060438) (lf 3162407) (lf 3162407))) (node (node (lf 8043618171440365453450) (lf 123156845821996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 175926223028272) (lf 14630600794) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876069) (lf 7453115184498247565320) (lf 1876069) (lf 1876069)) (node (lf 3490133) (lf 855775195645329446) (lf 3490133) (lf 3490133))) (node (node (lf 12148056227) (lf 126455917625396) (lf 12148056227) (lf 12148056227)) (node (lf 15436726472) (lf 1103512759717183496) (lf 15436726472) (lf 15436726472)) (node (lf 131957436235982) (lf 6493929530858903093260) (lf 131957436235982) (lf 131957436235982)) (node (lf 3383707) (lf 909831583702794302) (lf 3383707) (lf 3383707)))) (node (node (node (lf 42333143932933) (lf 14228217940) (lf 42333143932933) (lf 42333143932933)) (node (lf 4228259887) (lf 9150611983537613340730) (lf 4228259887) (lf 4228259887)) (node (lf 6107586627) (lf 134700510019610) (lf 6107586627) (lf 6107586627)) (node (lf 3162371) (lf 1071957876316946452) (lf 3162371) (lf 3162371))) (node (node (lf 5704491029) (lf 126454307012636) (lf 5704491029) (lf 5704491029)) (node (lf 1098979476296319124) (lf 9150566957436944203852) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 50033349713947) (lf 134703329247300) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211569) (lf 7010555466210603302938) (lf 3211569) (lf 3211569))) (node (node (lf 6375596059) (lf 1008905279020384308) (lf 6375596059) (lf 6375596059)) (node (lf 15235326147) (lf 126459138850916) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365607) (lf 6493992579054663139336) (lf 61029808365607) (lf 61029808365607)) (node (lf 3440993) (lf 8191210146121038413866) (lf 3440993) (lf 3440993))) (node (node (lf 10846928735012479320070) (lf 1116998268757737526) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 118760746287240) (lf 138001058463756) (lf 118760746287240) (lf 118760746287240)) (node (lf 16175186156) (lf 7969732107153134878732) (lf 16175186156) (lf 16175186156)) (node (lf 94567328563244) (lf 972885277557784644) (lf 94567328563244) (lf 94567328563244)))))) (node (node (node (node (node (lf 286725) (lf 981879286095626284) (lf 1071964470836527172) (lf 286725)) (node (lf 15503515811) (lf 1008916274136809526) (lf 15503515811) (lf 15503515811)) (node (lf 58829979623499) (lf 137998105182220) (lf 58829979623499) (lf 58829979623499)) (node (lf 958563) (lf 6494019602851450667020) (lf 958563) (lf 958563))) (node (node (lf 81000834017453136398098442) (lf 1026943869671735392) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 4228243495) (lf 12483117114) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1130496975964553252) (lf 14698569923) (lf 14698569923)) (node (lf 3293443) (lf 909808493958610964) (lf 3293443) (lf 3293443))) (node (node (lf 117110136283283) (lf 810742494550982700) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307581975) (lf 1026932872340865100) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 134705074077790) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391797) (lf 8191210137324945391642) (lf 3391797) (lf 3391797))) (node (node (lf 1302679) (lf 12080037940) (lf 1302679) (lf 1302679)) (node (lf 15235375299) (lf 136354743648356) (lf 15235375299) (lf 15235375299)) (node (lf 15504007335) (lf 6494019600652427411464) (lf 15504007335) (lf 15504007335)) (node (lf 3457381) (lf 855785096081817648) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597587) (lf 1080962875944468532) (lf 1597587) (lf 1597587)) (node (lf 101166211170440) (lf 1035947767908483126) (lf 101166211170440) (lf 101166211170440)) (node (lf 44535388921869) (lf 138001058529300) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023635) (lf 101164465848332) (lf 2023635) (lf 2023635))) (node (node (lf 253963) (lf 1138794) (lf 253963) (lf 253963)) (node (lf 11215908654132681342992) (lf 1035933474525855808) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9002984002601856041108) (lf 101166210785318) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260685) (lf 747680008495218710) (lf 3260685) (lf 3260685))) (node (node (lf 1543675913) (lf 7822257251347178405932) (lf 1543675913) (lf 1543675913)) (node (lf 1414164371814629402) (lf 119860995244116) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195679) (lf 1130534361507938372) (lf 123710025195679) (lf 123710025195679)) (node (lf 3375425) (lf 792723699739787300) (lf 3375425) (lf 3375425))) (node (node (lf 105563720745104) (lf 918833287144243252) (lf 105563720745104) (lf 105563720745104)) (node (lf 125907571876035) (lf 1130480481410842632) (lf 125907571876035) (lf 125907571876035)) (node (lf 13282160193960349040712) (lf 7969876220142187741192) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3342703) (lf 1071953475720249392) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221568645) (lf 918836587893719098) (lf 13221568645) (lf 13221568645)) (node (lf 1417261) (lf 136347495776310) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1130496975025029142) (lf 1695823) (lf 1695823)) (node (lf 2007221) (lf 7453160227091591118868) (lf 2007221) (lf 2007221))) (node (node (lf 3288473613) (lf 98966515908636) (lf 3288473613) (lf 3288473613)) (node (lf 16174817457) (lf 954873079279550536) (lf 16174817457) (lf 16174817457)) (node (lf 8120901705) (lf 1130507971483648042) (lf 8120901705) (lf 8120901705)) (node (lf 3293467) (lf 7969849206241004863510) (lf 3293467) (lf 3293467))) (node (node (lf 102815008792731) (lf 8265096202707324796972) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893667069982) (lf 9150666041026793046100) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6913040483) (lf 138003608305758) (lf 6913040483) (lf 6913040483)) (node (lf 3440973) (lf 7453250308979743342630) (lf 3440973) (lf 3440973))) (node (node (lf 12013887651) (lf 1008905279691817012) (lf 12013887651) (lf 12013887651)) (node (lf 8412634141899923931268) (lf 1103489669972656136) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676909) (lf 7010429357724455305228) (lf 15906676909) (lf 15906676909)) (node (lf 3506553) (lf 999917876880851032) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1138699) (lf 1080976070084001868) (lf 1138699) (lf 1138699)) (node (lf 130304007577765) (lf 8855355991966666555450) (lf 130304007577765) (lf 130304007577765)) (node (lf 62128917192781) (lf 765696606900404250) (lf 62128917192781) (lf 62128917192781)) (node (lf 136905708437720) (lf 828755799856988180) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12013707411) (lf 9150539909450900865052) (lf 12013707411) (lf 12013707411)) (node (lf 837768498751226002) (lf 13422641224) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 136904298930377) (lf 134701986218032) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326247) (lf 1071939182069088278) (lf 3326247) (lf 3326247))) (node (node (lf 156132597514252) (lf 9150620983040286703660) (lf 156132597514252) (lf 156132597514252)) (node (lf 106115691389105) (lf 9150612004428334268512) (lf 106115691389105) (lf 106115691389105)) (node (lf 13134604255219358924836) (lf 7010438362724686807048) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3490135) (lf 7453277332776530870314) (lf 3490135) (lf 3490135))) (node (node (lf 11611185285) (lf 131953475846196) (lf 11611185285) (lf 11611185285)) (node (lf 57730333745221) (lf 1130485979237498892) (lf 57730333745221) (lf 57730333745221)) (node (lf 131407076245678) (lf 6051225687487578062860) (lf 131407076245678) (lf 131407076245678)) (node (lf 837755301926486044) (lf 999903577189777470) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 286739) (lf 1080958476085461003) (lf 999917870841004112) (lf 286739)) (node (lf 12416508069) (lf 954875276826345526) (lf 12416508069) (lf 12416508069)) (node (lf 99740291233317385855918090) (lf 1130534357749841932) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974899) (lf 7453250294686092181516) (lf 974899) (lf 974899))) (node (node (lf 95118293049477) (lf 1117015862219309152) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702695) (lf 109964048269376) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 138001058660388) (lf 48933972254741) (lf 48933972254741)) (node (lf 3482023) (lf 1071938082557263892) (lf 3482023) (lf 3482023))) (node (node (lf 117110136283269) (lf 8412526040109193527340) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437512784544503578646) (lf 1035940071595622476) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1126021967331868874) (lf 138004682702958) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3522869) (lf 84669375315994) (lf 3522869) (lf 3522869))) (node (node (lf 12819095707) (lf 7527172400960118521908) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021443) (lf 131956831289446) (lf 55531042021443) (lf 55531042021443)) (node (lf 16577781927) (lf 101164197216264) (lf 16577781927) (lf 16577781927)) (node (lf 3424615) (lf 1071957878195994672) (lf 3424615) (lf 3424615)))) (node (node (node (lf 872488965) (lf 12080021515) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 123152416636982) (lf 58827831877675) (lf 58827831877675)) (node (lf 12248998395249496195084) (lf 1130514567077117972) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2056371) (lf 855760900383555596) (lf 2056371) (lf 2056371))) (node (node (lf 1302673) (lf 16643981323) (lf 1302673) (lf 1302673)) (node (lf 11216124835161333661712) (lf 12885770304) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6376022039) (lf 1130507971215212582) (lf 6376022039) (lf 6376022039)) (node (lf 3211535) (lf 7969759134248457289750) (lf 3211535) (lf 3211535))) (node (node (lf 153937533648916) (lf 8043645201829859950636) (lf 153937533648916) (lf 153937533648916)) (node (lf 1126004372998078634) (lf 123159530176596) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1008928926708908190) (lf 138002266128458) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3506497) (lf 909828290805055524) (lf 3506497) (lf 3506497))) (node (node (lf 123158188490896) (lf 8043735278220454035508) (lf 123158188490896) (lf 123158188490896)) (node (lf 117111747322053) (lf 1130488177992351752) (lf 117111747322053) (lf 117111747322053)) (node (lf 61030076801099) (lf 972852292208951304) (lf 61030076801099) (lf 61030076801099)) (node (lf 3482023) (lf 104465953521726) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 1026922978950807610) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 16643981366) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 134702523662358) (lf 6375989323) (lf 6375989323)) (node (lf 8121147447) (lf 6493947549655459119124) (lf 8121147447) (lf 8121147447))) (node (node (lf 5436219409) (lf 1116978477548355612) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 8265123239698251857992) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 138000118448170) (lf 66526963769429) (lf 66526963769429)) (node (lf 3440925) (lf 7453367393773962166294) (lf 3440925) (lf 3440925))) (node (node (lf 120409073885339) (lf 9150539918246993887276) (lf 120409073885339) (lf 120409073885339)) (node (lf 864796144299262110) (lf 123159932829786) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7181459523) (lf 138004682096744) (lf 7181459523) (lf 7181459523)) (node (lf 3211601) (lf 909828290939273254) (lf 3211601) (lf 3211601))) (node (node (lf 29140078338083) (lf 8486529193584326639668) (lf 29140078338083) (lf 29140078338083)) (node (lf 13893181635) (lf 137997836746760) (lf 13893181635) (lf 13893181635)) (node (lf 62129856929895) (lf 7969660049559096819724) (lf 62129856929895) (lf 62129856929895)) (node (lf 3375485) (lf 1071978769453793374) (lf 3375485) (lf 3375485)))) (node (node (node (lf 614411) (lf 1008922871206674439) (lf 614411) (lf 614411)) (node (lf 1062946280693907620) (lf 8855392020763685584954) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 101553901350691461298487312) (lf 138001058578458) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 136905573990584) (lf 7010555462912068419604) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14161207443) (lf 9150593952646429409308) (lf 14161207443) (lf 14161207443)) (node (lf 11363716796102272647188) (lf 8043735291414593568844) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136354006204616) (lf 1130525564072607792) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309867) (lf 6272640667264605274138) (lf 3309867) (lf 3309867))) (node (node (lf 10537361549) (lf 11543593004) (lf 10537361549) (lf 10537361549)) (node (lf 106115624272048) (lf 126458870415456) (lf 106115624272048) (lf 106115624272048)) (node (lf 1099004218327990436) (lf 675614717875765256) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473755) (lf 855785095679164458) (lf 3473755) (lf 3473755))) (node (node (lf 15369281669) (lf 1008908577555300406) (lf 15369281669) (lf 15369281669)) (node (lf 57729796874249) (lf 1103473177566429196) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129856716849) (lf 828747003226963980) (lf 62129856716849) (lf 62129856716849)) (node (lf 1026906486276390940) (lf 972881980096708670) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 1138821) (lf 98965375074356) (lf 130849266532432) (lf 1138821)) (node (lf 12416508041) (lf 13690830902) (lf 12416508041) (lf 12416508041)) (node (lf 120410282221763) (lf 1103472078591655956) (lf 120410282221763) (lf 120410282221763)) (node (lf 13651122103079349665842) (lf 7010555458514021908492) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 6346382602072256233604) (lf 1080989264223535204) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 8855392024062220468288) (lf 12819226795) (lf 12819226795)) (node (lf 12544308434414017740820) (lf 137999715794980) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178761) (lf 7010456384819777716246) (lf 3178761) (lf 3178761))) (node (node (lf 954862087049461892) (lf 837764092583657516) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16711622837) (lf 1117004865827848268) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 134702925938750) (lf 1826911) (lf 1826911)) (node (lf 3359035) (lf 828755800930730020) (lf 3359035) (lf 3359035))) (node (node (lf 14966841503) (lf 8412616116499787612212) (lf 14966841503) (lf 14966841503)) (node (lf 55531042086981) (lf 136355548954736) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273498697) (lf 7231979435594699227144) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342697) (lf 7969849220534656024624) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409392645) (lf 119856096297014) (lf 1409392645) (lf 1409392645)) (node (lf 102816082665643) (lf 1035953265466703926) (lf 102816082665643) (lf 102816082665643)) (node (lf 112713566560397) (lf 1130525562193559572) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 7969876222341210996748) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1433739) (lf 774704904928591900) (lf 1433739) (lf 1433739)) (node (lf 16174686383) (lf 8043699260418551283784) (lf 16174686383) (lf 16174686383)) (node (lf 1777753) (lf 1130525563401519142) (lf 1777753) (lf 1777753)) (node (lf 3326223) (lf 855785094336987158) (lf 3326223) (lf 3326223))) (node (node (lf 50029725442067) (lf 8265042159511796252716) (lf 50029725442067) (lf 50029725442067)) (node (lf 9224227823600260169882) (lf 9150611997831264501844) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690018385) (lf 138003608223824) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178821) (lf 1071957877390688292) (lf 3178821) (lf 3178821))) (node (node (lf 2886000675) (lf 8855392017465150701620) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 1130494775062216712) (lf 117111478853765) (lf 117111478853765)) (node (lf 1630363545429098570) (lf 1071931485487693832) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424627) (lf 999906881764573252) (lf 3424627) (lf 3424627)))) (node (node (node (lf 73735) (lf 12483387450) (lf 73735) (lf 73735)) (node (lf 1351106279510409228) (lf 105565599039546) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972619) (lf 137998776270870) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 6272631656766815633428) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187977) (lf 9150485866255372320796) (lf 1187977) (lf 1187977)) (node (lf 3557187603) (lf 8486529204579442917448) (lf 3557187603) (lf 3557187603)) (node (lf 8120901717) (lf 138000118644778) (lf 8120901717) (lf 8120901717)) (node (lf 3195173) (lf 882787997316579350) (lf 3195173) (lf 3195173))) (node (node (lf 6862900449933387776138) (lf 119858310889516) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 105565935485086) (lf 126458467762266) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504007363) (lf 6493884492663606050824) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 101166210678822) (lf 3391829) (lf 3391829))) (node (node (lf 10773348923200854310916) (lf 125356405981236) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13826064578) (lf 1130525561388253192) (lf 13826064578) (lf 13826064578)) (node (lf 13503521126143398363182) (lf 5682272791614206427148) (lf 13503521126143398363182) (lf 13503521126143398363182)) (node (lf 3473789) (lf 8191237178713918963774) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1663115) (lf 116557561544788) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 8855419042361449857082) (lf 1433647) (lf 1433647)) (node (lf 696403) (lf 1130522264061280282) (lf 696403) (lf 696403)) (node (lf 2056429) (lf 101165002522644) (lf 2056429) (lf 2056429))) (node (node (lf 1220629) (lf 125354795368476) (lf 1220629) (lf 1220629)) (node (lf 99517816152213) (lf 9150539935839179931724) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909905995) (lf 1130534360165761072) (lf 52232909905995) (lf 52232909905995)) (node (lf 3506477) (lf 7010528444612839030810) (lf 3506477) (lf 3506477))) (node (node (lf 1302559) (lf 918833285130797108) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 136354475212896) (lf 1614019) (lf 1614019)) (node (lf 61029942616163) (lf 693629114774667272) (lf 61029942616163) (lf 61029942616163)) (node (lf 3318163) (lf 7231979454286396899370) (lf 3318163) (lf 3318163))) (node (node (lf 125906229436549) (lf 900825483422728246) (lf 125906229436549) (lf 125906229436549)) (node (lf 13490495625) (lf 1103478675124649996) (lf 13490495625) (lf 13490495625)) (node (lf 1657386792661942320) (lf 7010501415318493364236) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 1116978477548142603) (lf 909834882237677636) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 1204363) (lf 981883684142137396) (lf 1204363) (lf 1204363)) (node (lf 12416589961) (lf 1080980466318344246) (lf 12416589961) (lf 12416589961)) (node (lf 981896882577490058) (lf 1130496974890811412) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007251) (lf 882806691430170636) (lf 2007251) (lf 2007251))) (node (node (lf 7527046286980775231620) (lf 131950724382826) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040583343) (lf 119859653066816) (lf 16040583343) (lf 16040583343)) (node (lf 117112149942421) (lf 1130534359360454692) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326217) (lf 828752501456273430) (lf 3326217) (lf 3326217))) (node (node (lf 450583) (lf 94565113970732) (lf 450583) (lf 450583)) (node (lf 34638576115755) (lf 136353133035596) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510338079) (lf 1130534361105285182) (lf 6510338079) (lf 6510338079)) (node (lf 3211583) (lf 7969759141945038684196) (lf 3211583) (lf 3211583))) (node (node (lf 12953297041) (lf 109963242962996) (lf 12953297041) (lf 12953297041)) (node (lf 97926681115941660810297348) (lf 138001460928574) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642341) (lf 8191210127429340741640) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506539) (lf 882802290967740464) (lf 3506539) (lf 3506539)))) (node (node (node (lf 4630814725) (lf 131950724382774) (lf 4630814725) (lf 4630814725)) (node (lf 783720904639398026) (lf 126450951569462) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 112713499443340) (lf 1130534358286712852) (lf 112713499443340) (lf 112713499443340)) (node (lf 958517) (lf 5682272796012252938260) (lf 958517) (lf 958517))) (node (node (lf 1695919) (lf 8412526031313100505116) (lf 1695919) (lf 1695919)) (node (lf 16174686381) (lf 9150503904843137646664) (lf 16174686381) (lf 16174686381)) (node (lf 729173) (lf 1103478677137915946) (lf 729173) (lf 729173)) (node (lf 3522841) (lf 972878684648833046) (lf 3522841) (lf 3522841))) (node (node (lf 85232590831888008332066826) (lf 918828889097732140) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356244511) (lf 9150621005030519259220) (lf 35738356244511) (lf 35738356244511)) (node (lf 193520556769360) (lf 1103503968992739416) (lf 193520556769360) (lf 193520556769360)) (node (lf 3457353) (lf 882795692287361060) (lf 3457353) (lf 3457353))) (node (node (lf 15235063971) (lf 981883681927544884) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 1130500272620437512) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177957) (lf 6124985642184786214924) (lf 16175177957) (lf 16175177957)) (node (lf 3375481) (lf 118759604551760) (lf 3375481) (lf 3375481)))) (node (node (node (lf 9740205138888510980100) (lf 981896878281670732) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95119232770189) (lf 9150485882748046737466) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 137998776467478) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583272) (lf 6272640663966070390804) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1812111379) (lf 9150503880653881835548) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 8855473093253559795784) (lf 12148170915) (lf 12148170915)) (node (lf 8120901705) (lf 1103486374122078256) (lf 8120901705) (lf 8120901705)) (node (lf 3211559) (lf 8191327228716233981974) (lf 3211559) (lf 3211559))) (node (node (lf 8043618172539877081226) (lf 1026915280154820652) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 21475369022) (lf 9150666044325327929434) (lf 21475369022) (lf 21475369022)) (node (lf 57731139018789) (lf 630578719991365640) (lf 57731139018789) (lf 57731139018789)) (node (lf 3539285) (lf 882796791798988838) (lf 3539285) (lf 3539285))) (node (node (lf 15369281699) (lf 1080962874132480052) (lf 15369281699) (lf 15369281699)) (node (lf 15436726466) (lf 1130534357481406472) (lf 15436726466) (lf 15436726466)) (node (lf 131957436235950) (lf 7231799293808627335180) (lf 131957436235950) (lf 131957436235950)) (node (lf 136348770959367) (lf 7969903271426765963326) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 42334217805837) (lf 1008926172627337306) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 125356808634426) (lf 7449485359) (lf 7449485359)) (node (lf 6107586579) (lf 137999044902938) (lf 6107586579) (lf 6107586579)) (node (lf 3187075) (lf 855765298430066708) (lf 3187075) (lf 3187075))) (node (node (lf 5704687637) (lf 1116978477548781596) (lf 5704687637) (lf 5704687637)) (node (lf 1098977826827436180) (lf 119860458373196) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558297154224275530) (lf 138002266783818) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244337) (lf 882806692369694746) (lf 3244337) (lf 3244337))) (node (node (lf 4228112407) (lf 1026919677798301748) (lf 4228112407) (lf 4228112407)) (node (lf 1663171) (lf 1117018059967381604) (lf 1663171) (lf 1663171)) (node (lf 65428391780391) (lf 828752500516749320) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490145) (lf 855777394668585002) (lf 3490145) (lf 3490145))) (node (node (lf 10847144907794593103878) (lf 12885426230) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 1103486371706159116) (lf 1663051) (lf 1663051)) (node (lf 132507124990128) (lf 738667311682322444) (lf 132507124990128) (lf 132507124990128)) (node (lf 837764098019508268) (lf 999906875724660804) (lf 837764098019508268) (lf 837764098019508268)))))))
set_option maxRecDepth 524288 in
private def p32463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc7c524833b155e45748b08185045a0db48768bed17f209346455161830a43b45fe824d191d457633880730c3618bc3118673039a457c0c2866902be056c5ca80e5034618e417e8b7122ba278a8afc1cd00e619c4339831906262e544f181850c72056c17581a30e1e2dc439987c92089457626e9025a04a19d28adc18521d945660c2915782be03948aac1271855430e0c690c2a2a301cc338867301ca05c40ae5103a2a619cc0c7915122060d528a9c29f052219fa881c18f0ce6440c15a8358a2a3063c33982a30cfe453e14f8358a177034c85d514d98d216cc639514b88f240f25ebcbd7175d452630285e2a28f0a8c33f829f21a545162279136a287064c090514186d2035c0d351398f961ba25f6d13917da2fd289fc67120e6332a89ec7bd0dc1441e6239107183d44ee06580c7174d44e6127824b190d1a6e3de869aa26f41cc65851358df60ab2899c0cf015544c63ee8716a25f0fdc032467f8ce619fc1a8512d817a0d62895c11f147d19fe33f836919fe431e33890728cff431c33f5107824e2eea87cc6eb21f20aa233fd10b18a2434c05f81890ce60d4433f8179030219c463791071a1119fe88590d3052e19cc1a8835b0312432422891031986002c5fe90ed0cfe31ba879c161027d19fe86490d3052e330c2d990f308a201bc881827f0cee180468180cf0bde19fa5f6c24917d944a60219068a1e743cc8638caaa20f441c86f50d58f9a1a8a85fd0bf055119fe0db805b0ce619c45ac91290cfe1bec86a82aca07b185c33a903d0f6544a635686e9015604ec11a5127a0c2158a892c5cf16b9448e0258096a24301b402d81b7221a08cc36f87cd0dd543de87b86e0a23f016c886511d88b6440288dc0ab0106446635687cb0d41445e063824f055144560388041012d444e020804302e9444635880aaa21f06c4122510d836e07fa885c193024944260b981a6950308bc5405107834614ba882c57b19e5440e339835106d23372861c073218544063388532801701b412580c7001543fe8398c728e03033c226870085570aac05550fd81020a9c87dc6a321f31f3437e50f78f7a1ac2380c0ab0bde0aae35a82ab0d131a24380400b84fe19c415390c10df6002c02c867f188e1ba483982330b66315287ac06b00da31a2879c29b21a543c60c48358a17701c40b990ba8d8b1e8c36250ef8ce6070412250db8ce6436a86ac35b06a11b7686a86dca17b42f469e50ed82de437a875c7cb0db943a63e686c2a1cf06ec12250e58d861f3435750e383124386339829106d60d5286fc6730ce24376039815aa1b70d9c1a850d98ce606241b48354a1af063c85850d58f961a5a869c18921a319cc1ac505b80ee416a867c5490b6e1a5634a8798a19b1b9405586890d69432e3398350a18719cc33890c2a193343c863c67306d20d42862c1b703f9430e075815ea1830a9c85fc0ab0df61f2c35650bd8ce2033c15386fb0cfe1ab40558449216d42ee0248096a17319c422790b7a0e634c285ac0b106b11eb62fa868f8d1e1eb2859c1ed162542c63398671215f01cc0af50ad88b614ca855c45b0a850d4e31586230b210d461a980bb06a11c5632283af09451a4e3498714838b070c0e28636a153427c29c50a78c820c6433450a58c82139433346918d221f1a851c13902c9410e3e0868b8d161f4482150a18f821c1e3e98706a12f02fc298453d8cea14f484b87d08d2b1a543e7c7cf0ce9427e848877aa13b190433447278d2a1c9a84dc77f0d221cbc1af50998e4e1c463ee87108eb318f4346c7590d1a1f563ea8674a12f1f4c3bd505f85da1c2633a905f0e1142561af90938e52424634587d10ce9198631c8660861f047c18747b78f6e185a367c6cf211f1f143ac46bd8d221af2846c7550ed31f743b4508b8c82199a844c7550ec31f743b050878ce60cc419982e3047d42163e2870885730b2c15c80c08ab70094013855aa1071954262811f09654206315861d0cf541fe14b823ca0fb0a5411f507b8b8a0eec21e50798c7a12ec23b8490a0ef006401383c4837b06f40dd8334a0eb0cc419a807503760a5c11f507380ee11541bf84209627191c18982fa960b2c1483985930b3e2c4a839cb1b0b2a2c42582cb0b161216645824001800e000413d81ff20e30aa4837c6dd20db1f2c37d43358ce60cd2835c0b3017a06a2834c0d700c9419e16e82faa0cb02e401550638c76159c830c6750f0a417e3e287d4837f06f40df8636a0bb11541eb505b88ae108282cc6670cae0f7a82bc45f01814156074848a8cdb195c336446f889211ba829c0d707f601920d7c0e3022506ae0d780af035519be273866ea0a31904337504f8ce62a1a826c0db0599412e14985e497af2f2c27d8bd68a5b191c0f685728a5314b405e8528a09319d41ae87d10fa61ca2823c1f703c600aa812c7d50d1a1c243e8868b0f824092822c64f09ba1982821c6390ce9410630f867a89ff101c27f903f8cea1da481ec7dd0f9d40ee31c865f0ac61f043c1c7d30f0540e612890378cea1bd43d787d6a06b172433d5033880e1412818c58d204140be31c864d09961982816c0f302b12cae26184bd165540ae31c864f0cc140a624184850055409e31c90258cc2183c175502385b20cec192502183820a54105501f8a3211ec27f501d854a094232ec6390cb92c0623284691601) (ReplayFast.packedGroup 6 0x2ec05a80570ce606641b6917b019609ec8658d1f08a643041238241198e002c1248c0122463242865c27b017a02ec2f385e30aea17a40ff906fa0de0ab2836c0bb21a514860c280bb0a42062c83690d318e141b605d811d0a42210c1ad82ab017a02d433990cb230a467413d8281051241b48bd519d92d603840358177017a015c3388d13019a112c05586ad0d5e1ac43e587cd0f7a1a5c34086c30e821b840ff857520e6344427d813f02c246741b88009233f0f641f0805ea33b02bc05a8057002a1034016802f08460264600519b8af634623dac7d30f6a185a8c2c67120e6344427d8a2ca0db331c68f8241057e178a421d0d31a2914861558185017602d433b8673060e46142908843031641b40938c3713ea0c8c09c8cd311a209141208173037609d2836c3070ce627d40358287017602d402b8673064604e46698245048245c40d88247181207f4062802f010241b43724843831631ea290c307230a0a1c8cd818502ee02ec05a8057108614848ce80ab0d621ef43708aaaa33b06140668c74a33746148a2813911a2066c8cbc5191469451633989f48557061405d867118ca434c0c58caf196e0aac52b84fb226d295e3388673230a0cec53c42ab831632dc8a280bb21a632bc0c28c6500d605dc05e80b500ae19c43399197197a178c2f48a57194209141208029048e108465884fb19060b0465280cb04fa0aaa641c671153d295e05d90d3195e061463286730646295c05d90d3195e0a0c05e9197197a178c2f4818b196e45140cc8c83194a46661b68caa99070614632806b02ee02bc05a805701960aac123824b04922fc48918c82a32f02ec8698caf030a3194339919719420c8c08f89f4a32f062c65b80bb21a632bc1459145030a31940358177017a02d402b86710ce609141208029048e108465884fb153e32ac1b68ca5019643028cac69b0dfd25ae05d80b50ce606c40db896aa3270ddc1eb4c9f99b2459464f519180da01bc89f518f850609e4670518d817a02ec2288d49231716342f351458ce245128c4c28b19b1461e8398d10a173114c85c50f7a1ee08028c2c6711459460e05583470d6646063d18722a2ff45c45f3517d8ce2113c8398c54a2f733841838c4aa2bb19cc148915c8ddf1ddc37750e78ce6322c660807521cd45de8bb8c80a2cb06ec8b25179832a048a8bbc32319b11cee3de873aa2eb06ec138517381c6450a8b8c0710ce6096c120516fa23202aa872c3230156439409e516d852617f28b5ccc1064633828b4c075154d459e1d39046a2cb19cc03a82590485440e31586232205458e34d86a4a2c30c8c118515f88f61464280515580da08c28a8c28d04892a9e3398aa68e331f4c38c46ab8ea61c94355510f8dde41b63bb86a8985701c406a826522452e7e3e1872a954f070414a8244926303ec07f88e28d0f1ddc34348a58cbe1f4633a87c10fa61f42348c6910eb91dae3e9876a8f871f143e1480d8d6a02aa3abcc712186314a380c7d30ead0c7e16982ec82b70c7c4988aa702b61c02374c6772291056e40688a519c219c4339818502be056c876802501ca05846008c2b00d2031c01b80810d461a843e687cb0dfa1ba45cf824504ee0a641548d1f0bde344a5cfcc0100d233846638279046606dc0da8caf1922083c67d4a5599c219c4339835b030a057c0ad90ed004a03940b08c01185601a4063803701021a8c3e686fd054e09dc13c896b848a331a452c677114a25bc52a836f062606148768275209e278c52482d322bd1c065538c710e0222961ad896b209d1c0618f8aa718e225bc4988c6b04fa19dc52a836f0e0231a487a910f04de319410e81b7175e08cc06586e920da0a9a380c931154e31c45cf8c6b04fa0c7c14a829918ca320402d904f114a29241a2870118e929563398a54a1df17bc5424b9f954e31c4498831f21de31948a88b9ea1df2034877910f8cee25bc137820f18dd2e7e18f8931101a2a9c5cf836f0632443a406c67700ea01c4138880ca2a3061c62083071491443e524893118d62a9c638827d063e19dc339830712de2e546208121004a0914634826f224207a463f859517012e7e8278aa712d631c2555c05b0ce643140fe910f18d129564b58a54954f454c8694931863e438c827893122aa25ae524833b155d24c68a882a3173e3464824862b0c36086433b856d12d6084c311893115460afc1588aab0b26440c553472786ba1c5e393871692d70aec18c82c712d6257c2cf896ca2a345448aac2bb12dd4546557904f19f60cec52451038b2211742f1431f863e413a60ac2d305d718fc175431f863e30548818247190e331c8618c5319f64554124824d19c2300410f91511789321e0398673190d455667d8073048e19cc648821d04322f1467091551802092c66381bb048545568618c5322a345448aa515d831e0d6260ac31f0ce631c48a990f0863f091c339831f14920b6419d88a7155e30546348243048200940e080bb18ca0c1c0908c40982b229c123862f0ce6457458989e3182a321e1218241004a02ec8584c158c3618ac33b9161190d0c7e524831f048e186c31586770676229c557916318de083c10c831318ca31ac4f18307049631045f481870242034c02590bb004a026c60a81f901fe15ac1dd8b44a2c7186c317862b0cee318c58989e322c3074c2b68b80863f)) (q (ReplayFast.packedGroup 6 0x46946948d310cee19cc19188570182036c4b5c60119ca17bc54545b180ae19cc03a8aa7048a32c401481b103760a2464980ab00661ab442187cb0aea25aa184c4fb1a52033409d800b0ce60c2466585b106b246222d8c4fb1a6234a433b83230bfa19cc54585eb1a5d14860be82850a410c2605c813b09f634c485c817d00d6002c02b8673154e0914658802503620a2405586b10f7a1b840fe812106b2468c1838d10827719c483985b11a5613f45d1813b00d6015c69b80cd0892443413b829d053e0a6465b8d1519a606dc0bd80ab0d5e1ac43e687bd0dd61b8411a90c50b6a0c22886c5b11a6e002c339845d22fa334c886817b235144362d88d2b001619cc8d485e70aea1124066806b00ae0a0c05586b10f7a1b848c5910d196d45f62f1800b0cee19cc03a824101820b0c302436786ce3422868c00b21a143d606580c517f116c62d8829f231216c414e827709f213ec0be813b00d619c487a907322f946763a6846ca2fb015c5d08d291962033422581b70156210c35786b10f9a1ef437586e1046a07f42a68308a1eb16c414c84fb227d16c600586710cee43d42d8807722f916c687a85e30b6213ec68890e321cd43d62d884fb001619cc22c91a48b63002c33886770b620a0c87a807708b245f620e842101820de48d38444a1eb13ec0be806b00ae34a4066844b01561ac43de86e108ba179c2ba918b221a32c22d8c4fb02fa01ac2d890f5227d16c63398ccb00ea2a9c12281b10b6104ee09d917d23560a7c8ce8d14a357002c339919d23530d6468a51a586b234428bed17d234a0a7c8c451a58cee469403b867108b210742108379088a002c06091a781aa1ba28d2d17d09f6002c339914f1a21467603586730646334c03a8aa7053243d41228cb71a5606c41438d3700ae033422488430aea11742f3518d81aa18128bec4fb027601ac3398323230e01d45538299048a06c42d890f58ce601d414c8245005219c422c84208b63015c6948cb108ba033422582870bce16be2ba8842801706142d880cd18ea16bc338867314f206242d880cd00160c8c689400b801616c406690c7a2d2333a2d7c5b1019a431c69484fb0b6203342d745b1801602f405d86710b6241cc8c5917c8b630614005916921ea05dc05e80bb00ae16c40c38189031646748c680ab0d5e1f3436186eb0e82462c33890732352469c8d280e102860c8c1558d10a34f31848d38d1ea35319c45ce8cc7227e311c6698cd9095e2d728d3c0e10646050a8d2cc5318aa0c2c208519f8ce219cc827c32314f11ade35b80aa8b630614005916921ea05dc05e80bb00ae19c40c38189031646248ce9187231a02ac35987a30e46467c83991a123460c8c2058d2b174213e482785b10691102e19186730815468e62d84fb18a946866a484fb216d467e00580bb017a462a8ced19d05060a148c58d1ea33b45a4663918b150d466e2248d3ca30b2a1c8c2518d817a02ec338918b2172463452950b78ce242da8c4c6711a2a41cc27d8d10a30f44fc27d8cd2a30b331c1428d1ea30702f405780b50ce219dc04b809d003a0134210843ca2ff02ac35687cb0d2e017a2d8c5b1060945f60059169030a45160ad914d190110462d98410950f0a0c8c445af831634da258c69b0ea1102e2d98a8686170a0c19180110026050c2058234860b0c2c182903c895f038427d85af02860c8425884af2079448e35680aaa1cf19dc30250d3a31e09f4663400b830e002a866d0f518d206dc42150cb8ce2113c87f50bd889e34a2837c671089e461a836c2bf04812aae5558289051632ba555ccbd050e347a529d0731a5525ae34b919e8a4319c4339832314f20d2454384fb09f216c46588ba106130c241a3c303207904762d98a748017062c005818502ee02ec05a80570ce631046228c5b00d604748be8347188e0914014852118c20a244b58843019603148bf8c4a92d702f4497c57507bd148600581851882062c62d80b5017a19cc05d8347188e3114120917d023a01ac0bb80570bce178c2ba8521108609ec15f8c4a908743340ff43478016062c62d917d188a04740c28c4100d605dc05e80bb00ae0a041a38c610bce15d40ff86e50eee1ad40558521819a315a1a3c00b0316316c0c28c410ce2431c62a84fb055716cc5ae411d817602d433981b1036e0914623400b85561484005892f060e210c143817700ae04740d9834703f924be155852100160c1c421828700ae032c497896b0316352403582870ce6294c6698a9d864627d2529c177017a02ec05a86710ce609141208029048e108486084511a5525ae02b8287060e032c497884300d606140bb80bb016a45144b58453230525ae33990bd22ee091c120492f817a02ec2f385e30aea17a4837820090870a1c0c28177017602d455583478dc21ef43908346823b02ec8a2832321ce04741b689fe823b330c8b28c8e801706148368c71055625ac08e80bb0316210c2908057230a33ec00590d31a3e24bc8bd80cb219524be05e80bb0bc602d4338867320e6344427d8a53153a0afc120892f045e331a869c18518e201ac4b5811d02ee02ec02b86710512114c869917b233607fc37287770d6a02ac86380c51a22300427d9171153a16cc66350d38512015c06580ab0d5a1ac43e587bd0df61b8415681ff0b9e2aba005c18518e201ac4b58177015e) (ReplayFast.packedGroup 6 0x1d45538ca5051605ec09b806b00ae19c433980bf048a06c4421840f96ba173c5b04011801619cc8a782ab002211742bf4011801619c422e885f21e61174155813700d6015c3388011195e41cc1aa827b1a22331c05581b70d5e25ac3e685e70bba1b0c3a080b7016217a485f8247049609246008c910096026c04b842302c2103c117814080230aac33b860500d6015c879827d01561abc3e687410d861ab43e5869708ba04dc33886730bba43441918c0d028629dc008800f08ca25ac2069136a1a343cc22e85e3053243441f78cd6a1ef17a452b82aca1e70aac035867719c205ec22e8355151633046528367036e25ac30285dca1c317bc664457f8cee15fa868c06b00ae02ac35887bd0dc21abc3e686c30d5a1f2c37d8697026e3284663917d00be15d400280070bba050c0fe85e906760ab285ecd110b662d62606c13700d6015c6064d2b8ce219cc8b58a7899a317bc5b04cc98ce22d825cec6050bbd217e2998b9a823b19c43398cd31a9241cc191811d1a551b56213885e85570aac147800b0ce60d6436a44af8ce219cc53c40dda2d201ac338867314f22d7429183230a6a44fc5ce84af188e048c0d480dd21e530360a1800500bd2e6e0bd817d1a291b5636a82ab22d2330c67d8723826e467a36ac2130555104687b80aa85570aac00590e085570aac68982ab001619c420884470a6619c483990bd1a6d10461558411026e19c4339904f026e002c338888501b603041468cce882305ec155813700d6015c3388673017202fc22e8aab01561ab43e586a10daa29e41918ccf174645941228241005e325c00d80250362091c0ea808105d203ec0b0811118650aae155800b0ce2104429945af80ea0a34060441d80ee1072208c45b0555102e391840c855704dc03580570ce20aac529840b1a2a32bc0be90731a222e6c555852101561ab435787cb0f9a1a5c3a0841106e2004c39183e10b5d2e6e00582930bc6179c8c585751a32331c1f7828122f9294e338844b0892294a205c2ab026e002c338867317362aac2058a79110a0c8c650828d0b63036c060440b8ce241cc035817b00ae02ac09b8673081616c482786b30f461dd435787cd0e8205ec09b806b22e116c61f0806b02f6015c1b880130b5f16bc1ec440b8ce204dc33990d1209e19c483986b30f461dd435787cd0e8205ec09b806b0016102c886852315a214dc606828d0b62462c206846716c1303689f8cd1081a0fd42128cc8973704dc00586710ce60a4c2f185e720e617a42ba918b173630348278ca0981b05ec09b806b0016015c3388673050e02ac35787cd0e8245f41f78d2f19ae10342138323181a212c06a80c0a2fb015c05586ad0f961a5c02f800710852e6e0bd806b00ae00445cd8cbb07de32848be82830155462e339807504820b0e16180c0a2fb04dc035800b0d5a1abc3e587cd0e9a1b0c238813f0a6a0584880c0db03512e6e009817b00d6015c1438842855704dc03580570ce202e405f8447173634540be907308ba3444555852101561ab435787cb0f9a1a843a08411001244041558cc6a20319cc09d82411802091c2138084882310442068cc7084e04ec6004b9b888e04dc03580570ce219cc0bd845d155602ac35786b30f9a1e8c3a0877520e644045cd904f22e319c433b910d0a46118c2068aff227e04ec220510d9a56334c206813b084e30225cdc057026e1174223806b02f62aac055800b0d5e1f34361867120e62e6c88083e10d621ef4370837100260f6c2ba81fe973705ec0358671173632dc6588cbd16ba12bc0928c44a20319c409b867721a244045ae8ad107a62d5c2e785fd16c1440635787cd0e821b0c0bd8447016602e409b806b216e102c20683230846109421381411a4e303c0b0804d0131434635687cb0d2e1c8a85cc29f21a1347e338842180ee108264fc28f01812e8e603813b199d2e8666c813b181d2a2e14e918a92d7015c2d7472380ae002402f457f853a45222bec00b220113f6168910c826f04dc005911c88171ac43de86e119b201d45538cbd06722aac00580570ce6327c14681b3048a07f40128307024231821b3c27d050e32921aac67705324522184c67100160c221a3c6710613117c29942358cee19cc2f78601151504de3389073061204dc0668d3682770a348b84137861234ac09b8d1502760c2433f800b0ce60a441b38354826f04ec1848d49026e45a42058cd2826f04ec1848d4908a201ac0bd8057051602ac35787cd0dd632dc09b8cd30b660c8c0db8234826f0c2465b813b1a921144035817b00ae0a2c05584fd026e33bc1a385ed1a8d101632a903c868f01d414580ab0d621ef43708ba30ce642fc12382430362210c0fe857f0afa0d1a09bc0750d5e1f3434086ad0f961a84184806b00ae19cc1469171048209146048247036200bc1908081080a04dc00a4521a192347a27cc51914f50c26338907306110c860178084861304ec27d84f9217205f403580571a520334184827701561acc3d187230642332c29091531a21148627d8d291a6219dc33983230a420a3c4b5452189f614846984321a17201ac0be8d29019a015c13b80ab0d6a1ddc3d280b71a622e8433b8673052e2a9c1468d111962180467285ef1516175c190910d8afe15f481e430989f634a4066813b1a6242e40be806b001619cc18485b11996))) (q (q (ReplayFast.packedGroup 6 0x19cc039800b02be0394861801102b645a427b87410b66049c60f42ab8022002c33882ab215a0472155c2ab06062aac2be86710ce601cc005815f01ca430c207830315560aac2be85b5081611448cd440b990e19c433980730016057c07286b521861dd4374840b00de015c05586b10f7a1b8435687cb0df61a84123801102b60aa486085cf14ae210c1008407000e06cc18380851886097c5f346e99896049c61145b58ce219cc039800b02be03948618a870ee915f6008800b19021ec46358c7318ca01bc228857d223a04722bec0cb00ea00440ad80570ce602ac35686b10f961ef437d86e10b6a3104183841103fa173c0d8857c8b6b032c03a80110ce616d40128243048e0aa42f78c748b6b002c09144f78f4631821aacce5198216cc67b4303855611742bf845d14a6117400586710a660aac22e830300e6430c00586710ce6057c0728355081731140938c1a86ab0aac22e830300e6430c00586b50ce219cc0af80e50dd20a64013836710be0f7c20781b700da25ac227840a86070d9c008800b0ce231cc632853300220d5463481b702b616d40378c6b01962e6402b86710ce6047463d90cb108602ac4b586b10bba1ef42f486e1217e43141178653060629e427b903c94a7004400586710a66047235ac00b21da43d2184d18f21a63302155c011001619c433982ab18e21d5c0399156855719c483982ab0d6a002c5298309051a19c433980730016057c07290c314ee103c543c6710ce601cc005815f01ca430c008815b0b66217a53bc6710ce601cc005815f01ca430c3ba4a53801619cc3d88075051a0904436c2bd01811ec600891448d6b004435a80bf01720aac00586710ce621b463a46b5817e02e41558011001619c4339845b023a294c8b48a870f62430c0af802501ca082c839857522d22a1c008811d019a111c0ad805707a629dc03680ab0d6a1ddc3d287750b6634bc553c5eb0bad29de33b85fd19b2335c2f583ef15d5294e008845b023a0aac55580bf0172002c33886730f6221b6861815f004a039412290730022056c42f87750b66103a42fc05d220d1ec60668447017e02e4008815b00ae19c43398c8120e645346399165027609040378c6317d2091c0558033084e446404247a38b66311a3bacc610e83049c61f440f98aa049c617440b98b6049c61b42ab8022002c149840f05260044005845d08160aac0088723052611742f182ab00160ae40a047238ce219dc039807100ee2fa422086d518e5148e1438ca0881f31c4039845d0b61102e63a830980e616c2155c01102b619c433b9073055601cc0388c730882101c43642ab88ba0a4c00585b0823b05fc0c18c5b218631ea008c0110196033467490e3023904de3d887330e620d9208ec1370022032c06280cd0ce219cc6748d13209e2e8a008c2ab002219fc85c8011823a111c0058671002241bc2998d1480231c8c008414194ae320a008c141023a00443388d3d08a241cc6944141823a0aac0a0913f089e0c246694141888e0d5208ec2ab023a19fc85c811d8022344c3918141023a0aac2059169026e19c433b8cd90bfe335c2f68b6082830044291806b00ae0474155840b22d2434c05586af0f9a1bac36190c71a260044155813700d619c433983231096050c0a0800f01be05841188247049609246198c07192e15fc02780b3012d102e008840b0e46344a205c0111a26103c15581370cee1d042058cbc8e830044291806b00ae103c555811d055604dc3388677199e180469e8741224a33223a0c07501561ab43e586fb0ce6210c0d88a570486091c153457d8486091c85f440f8022148c03580570556103c8c780ab0d5a1f2c37d845d023a04dc65a8d13036e25ac87b85dc8a4705ec689440f823a00443398cb5199e344c1438075053209040bd857c881717fc3388b5d0c56188c5b085cf061716445ab411d80220aac6744011802211342248a53061242da06ec323060e27b2008c2ab002219fc15586770022180409b840b21c2004406e9169230a01ac02b8137055619dc300840b023a05ec05586af0f9a1d0437586c30d5a1f2c34b81350ce219cc18540dd81ba002c338885f0022102c15586770c0204dc20790e10a41103e008840b055619dc30081370ce23344207807500222aac035805701561ab43e586970816037485b852300be0f841f291931a4d148e035805701561abc3e687410d8604dc0168009000a00bc206813f0a46303c2118161048e027a207c0111556103c20540dd88160aac33b80110c0204dc53b9169230a04740bd80dc823b19c42908cc70bde41cc85e40dd80d6015c05586b30f461dd435787cd0e821bac36186ad0f961a5c8b480b3055619dc0088601026e04d400586710ce6116c08e80dd061529de22d8b9b0ce204dc00882ab0cee18042059073155602fc05c806b00ae19cc53b85211a2217bc5ac90bf0b66091c1208cc694ef02fc05c8673081e09042bec2470a4701ac02b813714ae4302207c06b00ae02ac35787cd0e821bac36186ad0f961a5c15586770022180409b81350ce219cc870830ba16e33648bb830b181a29dc232840c88170aac33b80110c0204dc3388ce119ee34ac8398ce5154e15f4677840f02f601ac02b828b01561ad43bb87a50d661e8c3ba86af0f9a1d0435687cb0d2e04dc29185d708d2119c2054aa78556) (ReplayFast.packedGroup 6 0x1d342058c6f043a318c3028c7f036617c442186c30aea02ec2ef440b98e20474635805b18f602ac35687cb0df6033c1ad82ad0be231fa09dc0dd0276344420585210e460d1e0c583468e4732bc0358b9b1a2a113c67d8ce100162f1410e8c91036609ec02d86771a26033c42185750e460a645ce472399c2033c6488cc7049242fc2f88d188a43345427d852119c219dc2ff8d190bda3322375c2990bcd1b0e06b81a7035a444c29a86c28277102c09d46c380ca0f84238440b83164472185c00b0ce62eec5e783230b6643ba09dc13b01ba0c2c6988ce5196218ac31186770e450c2e361813b01ba102c18586eb196e18ac31186770bfe16443a046eb8c56188c33b86ea8817102c6a446c38276037431586230cee1b0c6588ce51a621c8e2ff85910e4634ba361c0dd06de04ec31586230cee1b0c3ab8cb70dd717fc2c886ea8eaf1b0c185862b0c4619dc2ff85910dd61d066a387238bda211a375c67109f633245ae86e98b9e2d5a361c00b0c3619c431586230cee2f7c65e8d49043a13ec2ff85910ada353c361830718c21b560c381248d87289c514859314490c2e67784fb19ee3294338862b0c46441418546b3849224a2350c05b03fd04ee06e86770ce604ec03a8299048209140dd827501a60d4c33b80dd02760a6405e914886a71174060413b827602f405d85e301ba439a09dc0dd001619dc09d8bcb19960c8c350835304de087467f40ab819e112c05546a19996339433b867304e2300c125892c84631acc055413b81ba19dc09d823119420c8c350835304de087465546a1994a328465a86770ce609c42208bf1084e092c492423181ba04ec1a38230895f11248994353808201c406b8677013644bc21e423180b60d9c0bd83530d420c8c0db84af1a6e112411844af89f612ba118c0d700d633bc06780ab0d5e1f3436186eb0462091c88a90bb02c230dc06f813c8d43010403880d706ce05ec03586771982334c66780cf089e13ec05586d50d5a08743e5806504de1d341f0809b19ae108c2f8846c86a719c433b867304e211041a983230dd21a846748d37049613ec49446e98cee09c4338867317f2302427d892917da087436ac36f02811a863388673084e2494532824b09f633ba1a9c67117ea334c66784fb0e8104ee1b3817b00d6002c5db8bcf17762efc02d80cf08920c8c0db80ab0d5e1f3436186eb0462091c1258249174e2ecc038804b2176034c5d5809701be058409e40dd8ce6037405a80bb02ee0d4c6388c7318ca01bc02d82870d4245146409165027609042288c6317d2091c01c86d50d62032463a46d5884e31d2350cc65050e016c639806f02ee02f405d80b50ce6179c63a857508921b5409d824517d206c435046d598e631d422480bb017a179c2ba8c6500162ebc0bb80af016a18bc315862d0daa03245f480410dd2061c39146d5850e016c866435386a61b52391c17300ca086c07a83d1039600aa374c0bd01761ba42f146a18192210a1a9c35300162f2c10f8cfe8afb19dc2fe8d3d181e353c2138b0486a703740c5857d06a61a84116813b0c56188c2c887b08d431a8419187230ead1a866508c47060e1a823abc6710ce627c44f685b323410d4e06e80bd017602d42f183531962061c62a87570ce641b46654757860e19cc54e435381ba02f405d85e3016a19cc83680dd03160d4a374c2bf23050d4e2be80dd017a002c33b83530eae05045eb91870dd20c8c3ba843d07ee464a3abc0bd0176178c0cc82c123050d4e33b87570882217c19187750dd20c1c1a9485f8ce2333c6508bf5230e109c1838a108eeb19c433989f113da101c4f546d580161ad22bec18701b90d4e8cc814081bb0374005857c81bb1dd433b80dd0a4244748c48d130bfa34642f58cc881bb1dd406e813b045a19dc88e86d506a617f43d88d2f196234c469488518bd6211e2bd8b8e8f6319dc2fe84410eae1ec43d186e9060e332465a85eb19751e8e3d18a490b9e29323d8ccbd060e19c469e8ba12342109c50847a38ce2289c51f840714251b5633980dd00ea0a3436a82448eeb037422e828d2316178a3abc677088219c48d18c5717ce1d062138afe8dab009409046b1a2de021206ec00b024a03748a286b10d6a19cc19186d51962315418389f48dab0c8c33886730daa1d043ab8a7509ee16cc1838cbc8eaf1b5433885330dd11d0622d8723a33e1ba627d91a3060e32da36ac3230ce219cc4f689f109f616cc8568d488d6b1ad45e246b181ba45140928671198e32846238307215a1a86338918714590376092800b0cee0a4c06e815b18e231cc5d78c65188231d406c830708ba030403886a10e45037609286b108ba447414986710cee037406c80c100e211043748d112312344c36a8c008dd319c433983231062212c42888472346101c1838cb08d6b087c67d40dd801619c43398bb7175a2f145eb80dc8d630a4c00586710cee2eec6638ccb1942311c06c830708ba0304038883b106e1a862208407106516d615a80c08aff0adc06045238a460a0c1408cae8a47148c663457d975e087c637440f89f63422205c4fb02810aae88185de8023117c2bf400b8022454c339800b06b2004600882ab0eae31c4338867300e64562181c5ef08d90aae338907306060aac8b487b10ce219cc039800b02be0394861840f06060aac8b487b10ce2)) (q (ReplayFast.packedGroup 6 0x1e3e14091208cdf1904337405f80ae017a2b2c63b0ac904f6035813c83fb016c0fe408580d20212119c06d046504fe035813e828701ac0a1408180d20202101c05b0405080602d8200881b01bc206408380d2020a043c069010d1e36233842c85df18fc17742ed8c7e0bb2178c63f05e1125631e8494893318f424c44978c7a125a249c63d0925197e31c865e8cc718e433144918c7a12422b3c63b0acd158631d85608ac718ec2b147878f8a1eda3c2c7c50f1d1d963e287648d771f1435d47818f8a1e12366c7d30d991a0e3de86828eff1ef43c946d98f7a1b623bbc7cb224519f63e5867c8e671f2c3d047318e661cc238ec7330e391c3e399870e8df31ccc37c46d38e661b4a35fc7330d7d1dd63c0877e8ee31e043b847678f021d9a3aec7810eb91d2e3c0874a8da31e0436847578f5e1e723a4c7af0e911cfe3d7873e8ea71ebc3c346858fba1a121bac7dd06e91d163ee87988e831f743c647258e4a1e9a39ec7250f2d1ce639287528e6b1c9439e47238eee1e9237dc7770f291a063e686808deb1f3439c46d78f9a1b5a33ac7db0ce91ba63ec86748dcb1f5c33a46178f76185a370c7b90c2d1a163d9861686eb1cd41ba40158d0a0052341c68300291a0634080148cfb19f400a431f8c7e0c7a361c18922811b0632b90a48d6b01d483e46b380ea41fa336c6410cd9106603b8418813f01c404f409b80e2026a2b6c6430ad90bfe32382fe883701dc20d441f80ee107a122c075048908f603a823c847f01d411f424180ea0902121c07504850cc63398330894b191425245118ce21442289c6710a25145633885148a1f19c4287409980e2026204bc071012d0276038809c8ad7190c2b545738c8615ca2b7c6430add15c632185708957191425544a78c8a129a251c645094512a632284a885fb191c17e43018c8e0c0217dc64705f519ae320866a866f19cc19b43338ce60cca197c673065d1ac6039902c82b301cc0ac415780e6055a0aec07302b902261ff80888a4301d429046af8cae422a356c64720cd1aa61bf905c8d47011c829400b80162f7a343c00b17a519a60058bca8ccf002c5df457d80162f12291c00b17b512be2e2867a881f038c09043678f5e1bd2185c67b0b8a0c4c0fc43098b9209ba11ad03f203d07fe0c585410351057e0c5853282b715040a0c18b0a6104ee8358530811300448ae867101122d74044813b02b5022600890db18de0044148867306b202f41a886710c56188c09d82c70bc6022209dc011052219cc1ac819721b6103a08ec7250e8902262c890c90dd2332201ec7cb0d8100460448cff0022022467d40118022061486f816d21da01bc09a90c30112056c11a836f061605042048407023a45a41848c5100b205fc09d821117da323c6138bfd007a031c358413b846a022466e411d802204d4861808902b608d41b7818521da19dc08e84410275022611a80112186002c0448bcb1a22339462a8217043a0d9c02c8cb119260c1c0d981fd0dca1ddc354818521da437c6018161015701a4063824f00720202044c13502b6430c039861b0ce218bc33b867300de12bc10b821d0156061487680d721be057c13a816102da006464382ff00ca148c0ff808917da15f41ad81a314aa01bc338817f0cce4304223844f081214bc65b83071235199e06780c7180d15f630d8623035a0c6c27386668113148c33b8275015601bc3388ca518462fe46458cc122f600f412681b303fa246c37284070eee1aa404441ff815631146258c5f18862f9c6098bed0366031c01b80810d4a1a8c3de87cd0db21b8437e81d703fe164c15444f7802a1a1c37244af80162f14185c06f030a437c0b6816121da430c0058bbf175a44ec5d38bab04fa01640bf80370616020435187cd0d5e12bc5e7430b8016091c1258c87177508d60058235042608545e142ab804e0f2a11ac01100161ad403986710ce606140af80250a42036c876813502b6430c18582ab09ee19dc22082348557186c861813502b60614876830b0c460d54334862b043619dc2b6811d056a0b1c155910319fe19dc22087a30af90c2e1b6821f06151486339915089ef01cc237c29306a504ee09d8140823b0474628435580162f0a185c141001619dc5db8bcb175a0c1c2038441142d08d667f814109ee101c50b8307194216cc65e413b880e285a08ec307195502ae02c805b1889004600580ab00222ebc10b8c6e802302ac005811d015645a433b813b08de0c8c1858217042209bc67f85210c0a00441aa8d0f046a340a1aac67319e60d5467b8ce90bd62a12290c3230ce219cc66e8d0909f624a41248c8e861711bc191813b015645a4005830b0a421ab41078bc28d5b002c5df86710cee19cc5d9826f0d6504860c381208a43002c0088bd68617002c5df8bcb0cee2f7c300830a88df02ac8b4800b1776085c661413b8156085409d440b830e03021a3c029079504ee0058213178504765e2821719f5037622e8a8a815719dc06e813b18d602ac63a8347190218042f78c8118ca18ac3118591108e31fa055c13b18ca016c639806f01ba31c41b3811d18f6102c6408c7300de31ac0058baf02b619dc3008c7521c2033c05585ef080e1ab458e87cb088210f43a6804120a611bc29b8c76881731ec8658c71023a319402d836718d6002c5d7867718ea033c05586ad0f96) (q (ReplayFast.packedGroup 6 0x195418747f988ee12fc249407b90aa01ec41587f90272220c420807700e6144c28a851708ea120443d8de78caa047c25f80fd096642242494c67845e101c6338f789057210416c882a98cf3ab41838f46905701c40398313105618fc0ba80f720bd25ae20385bc90d30bb4408c70f0ebd01ee03d87f910d20d14408836d00e201d4039888f114608bc6f5824f1de5223e038807500e6379c774824b1dd521a6189882b10820b640e68219182a1c1489881a3065221a4408822f114521a603b8071003e01d403982710b8605d44478d0311061f7e2408514868b01c403a836d04d901ee03d834502c201c400f801700ea01cc1898111105603ec6dd8e4b049a39321a2c16100e2007c00b807500e608641898111105603ec6dd8e4f0496393203dc84105b220446338343068a01ea201c47b206501ee408807100ea25ac40881610fbe0d6c03b807100ce007c00b807500e608640f28271022220ac2e480fb114621a46dd8e531c9e01ec20190c098cf01c403a83270e36421415d826d039a3054189882a92d70aec13648ab80ea01cc1948c6712d5223e455888f00ee01cc45190bd0b9221a420384671e1942f603880752179431e2e182708f5b1eb437250c58dca1d4c2b050c38d2a16e285ec2bb04e142e62a4859f0ac542de38c8712a07f40fc28050818c8e19ea83fc7c7205541f6169905ea0eb20d426788389e0701d40398f031ee60c8c7d5507186764252837c01f016a048a836c68f0dc9419e3468490980f18e4603505d809a026a82cc63f21210c9611787cf22620c92829c1c7039218da827c63703920cd2816c51919793c1e036827910193b4e2a08530889f01bc22787769d930a1c0c191109d7706cc0ea4e99884a10ac7164e9781b6353e0c480c0886b10d433d4d4981b6351e0c580c084b311741ee423d851a09640dd823c806f389c01b8e7a9a7b01140324adf8b46167c56f4ad98b3216742ca8ad89a6f11e42804d318a921592697c427084a3722695c6391a531f448154d27854a412268cd08f0f3534566e7812b1b71344e0698dcc9a2309248aa4d0f8bde1ef62d987bc99ff092c67f4d0987da0f947694d03809e045a67fc081221e455267bc58d041533ce8b1808099df16cc2ea4ce980ea0a5c0604ce586ee013421d809b0b8e0f2a670c1b5049a4552119c279036a09241194cdda1f60aa266cc18d01d6048a657c455195d335e06a809a8e5742143954cd38a8e158a668c4770972124a667c31705f9332e18c90509993079417d411b81ca055a08ac11b00320452663c6cd0ef5330e2518cc18c6215aa65ec76b0ef614ea65dc4810e2932de14b8356996b149420d4cb18902128a657c37f07b1329631e8ca18d1a124a64bc63d0d1a41e2649c68d093132462df8604879b18fc37243c3878600741e64c8f8dca1a3c2fc4c8b8c5619ea641c2d119031c3c1754c7f8f4210ca63dc6130ac131de16e833498eb12042544c1f80d201b460f4c7383e60bfa638c095029e05d22ddc7cf0e8a16ea637c2c70bfd31ae0f6830098d3423c2484c658dca1d5c2de4c6383be00aa630c6210cf5316e3bd853898af053c2884c558aaa00aa628c75d0f8e1982625c7c10cc1311e3e184930c1a1982622c60b0ac1310e08584a8988315542a9802a987f1e8421842c38902143a159c2b3058510be1c8842f0e8e423c83c4b9f973e0d7a61bc1a103360302617c10d05fd308e3e1902e983f0a941294c1b897a2fb2609c1ed05f5303e1da84a28d9744c43654c0d8c8619ea604c6d30ce9301e3e8865c98030b4c1944bfd85322fe60dd823e97cf01bc0348be697e301bc0368bde97db1f443304be985760dba5f3c46708612f7e2a485bc97b711e42824bd780de11443bb4bd380e2034c0604bcf86ee0fd41eb4bcb883a10841bc8444978b2f2c0bc8bc497972f2c74b81811e0d2f2e0bf817b03063a625e2c17d02f63b22284c45b030a2ebc28481a10a552f0e01a80cb177f0fa402f4bbb818e10a401d8084976f010404c4bb38b92110a5d7c5090d612eb605980b10bc52eae072818502da055a3dec249036a1ef25acc0db16b244225d3c6190cf52e8e0c481ac974300cc02f4b9d89ea14aa5cdc02701ce03a41ef85898b06162431b4b99881e3aea5acc36d217605cc024826904ca28fc555c6450cf52a7614882cc95170e0c1c08636950f01b414190e4950b0ebc21e4a778dba1a8253ac3f900c9299605d81a694af151c2b24a558b8219ea529c34d018128960cb8a24947f044c08d80e705f528a622f8846944f116c1ef4a25853e415a509c45b07b92846169832493e310ac04149ed8a2a14ca4b5d1310f9d24a601483c6924b190433d491b84f615ec2f690710d41217e3bb919c908f0a7c2f24843804a07e23eec10303ba00aa3edc70905d51f661bb83de8faf150484541bf837e07e23e9c69b00bd1f3622e837707b11f2e34287048f8b157c71c4353853e0d4a3dec27921f208ca3ddc29f06ad1ee683085648f6f009407682fd03f11ece1d885c5210215aa349c7670dc1185e34986168f630ddc1e447afa1221c4a1bec37d06f618da3d3c17d0eed1e9618687110e0909ae135867a8ddb075436c86ec8f47031c01c824f0f391e863a586e88f3b01a487e479980b6210a208c05b08211e5e03691608f2b190482c47938ce641d2190c0690641) (ReplayFast.packedGroup 6 0x1ec05b80b5058e1fb240bc5470c7640f23f6c35906dd1fa63f685170fd21ff603b80730a251fd63fa8de3084a377a3fac42708523b423f6c1ff00f641bc05c80b7016a0d6429887ec8fdf195c84e47ed80ea01cc7828fad0646047c75847e9910a146444847e5823e3b021a1c38918d107fe03b807303fe20e41a1883710f620d43f285170a251f9631e84b90fd50d0e41c807100e60d0c3f287e902ea043428c8817098a18fc3f5d09f0a751fa61a187e5107201c403988350c7a05d407b852b8d1a33421a1c139107213d405c80b500e614ac8af85190ee231e437441ff83fe210403d87e903461f9409c83430ff91fa603d80b9016a01dc03988370a2614543138ed30cd507fe0ff8844868701d4039881f1de907fe0ff834320de3c4403d88230fd61fa416c863900e201cc3f681390cea22ac6f78e950e3a092c12683271df63bb4183820d1de11fb603d83430fd621ec05c802310fe1fb427083d68fdb1fb42658f028fdb0ce441587bf205d1fa643d8f110fda2aac327807b00ee01d43f787e9109e1fca3f7c639104e17143fa87ef0b3e22923f5c1ff06863c4403d88230fd620c411782d900e2007c00b8075115638240b181131ccd20c641888768fd720c43f5482390462122427c22f080e3dc2426c6e110971d742484849834621cc26b8d2b107120962df867a9047068c03b807100ea01cc322887b10fe05d40868823111608bc7b88407095e2182411c821002e01d4010888703f2074c78b822f11150d0e4128823068520fe203901e90770b1c30243438a6a18e43f2834320ea20d4374875d0eea14ec28b807700e201cc0ba851301ee394c41b434380e201cc0ba810d0685209631c87fb104620d43e7887b0ed220dc403c13922bd200e261902a8fff1f3c3b4915e8ff7133c3f0c639068b42443e0864d0cc10ca633090590f8107fe3fe81ff1062200a0ffc7fd00f641bc43d880700e607fc3f08139023e3a520ffc63900e201cc0d18175101203dc08690450ff61f04383831e80f741bc18c807b03fe0ca43ff87fd06261fec16c864f068a200c26b80ff10490d161a281a3104620221a2c87b100e0c4c3fd80730fc20d1407d8139023e38fa418c64f0c72306a413c5c11e8d2096176870f0f931f2433048238c723c323ffc2bb107618e4038807504e209b42e485c7039a1ffc41f8897113e219c32782d90a920c4c4138c150e161c1438787530d0a1f242b1856508ea41142d18389072e223442e88791033138425147ff839a0c4c81787c10f061c1c60a88252172208a3f3c5630cbf1d4c385432983fe0c6403d807100ea20c43ff864f1076214c19487c10cbe167c15d884f03d209b2194c1ff0ffe0c6403d883106521f9c3838818907701c403a82c1218d206618988190fc70b4407d82ec8e370b441764345803e005c1898110865318e40d18345109a073418580f705f22064168871b05dd0c2e038807302e907fe18c807b20de07fc418864f00ee007c00b807506262064168830b02221f9c07d82ed0e0a1c343b0875d0ff2212443d884b0996047c23d84b31c82391c27d8df086172064168863900e201cc0d1884d208a1f04383888305d907fe18c807b1e2241bc038807500e60c4c0ff836d06d2068c3f1834306160ca21a1c639102e391483e430b86260db41b481a30fc602dc03b807100ce01d4010830b10760d0c42a824f1bb60c1c70048559d520c1c7a143438416085c1a1483b80e201d47b2824f1c150d0e2ba817b068621547078ddb1c0e384c6aa80590196163470a85ed107521562ba824f00723aa46c38f6b1ece0164062858d1eda2f5c41d86970b4a017a41dc4511067175c391880c86170c4c1b6836903461f8c1ad80b700ee01c403a802106163c647758e9b1bea3c6c78a817b0686082c02c80c71e42163479185ed17ae44d2185c6391e1a091c00b802103f2190c10781a306d201c400f8073061605d4430811710f6319a3f1c63900e208bc41983231c2e1f8a419c22f0c7237b43f1c83b104a222c60a871ba14241120ffc313048e0c6403d8f1120de01c400f8017004201cc088836d06d207fc38d822f103e1f8c6f88ded103a223c322820f0616375c03f88648fc7007c00b811100e204e419187e31b8e092c737481f845e20ea38dc36906da007c00b8111048e01c403a80210e36205c07d8c1d1b82399403f824f10660c2c72b471b803e005c088807100ea01cc1948139217a1f8c6e0824f0e351f8e40e887b01f6207a38dc8551cd2395c183820f1cbd0ca66f58e931de63bdc183824f1dde083c77441ff80e201d403987e50fc60b640ff8e4b065237ac779871b049e421460a41ff8996047c72580ad00ee01d40398eaf1d5a07fc2898eb109f61fb2725c22f0fe537c603880731b76092c1268e4f0432392a6f4ce33049a3cf26ebcdd71bd20c1c6f850bd80e201d470381631cc9385e12682491c2d3de63848c149bdb01c4039824d049237b26fbcdf704963c927a3c07700e21102453c22f114d3c4605b80b500ee0d640084c6780ee01d441c887f18ce222a623c639099e1ba43ea875d188d3c363e890449dd73c6474d83071e21394e2688e4d88f2124a722c07100e6220e07b817490f701dc03987de90ab21541b48e44903b21ec07e80fb103921ee3f180ff0fd5215672083231c7d20ae16c8711061f))))) (q (q (q (ReplayFast.packedGroup 6 0x108c407809d105e094c400843110c6108c22a850c913b087c301450d80d201b40358deb0b7e107420d850d0052009c1bc81f91c1a37d470981110abe3704254887c9127006c00e885b847e02fc20d4805905e094c400843110c6108c42d80bf1009216e4318423047e00a437b409d905e094c400885b01a60272440c6110a090276217888110c6108c04e806b00de01b4449816f1df1224e211809b00361ad411f828d0846026c020804b044922260a785129103218c33c867700de01a403685c70b8609ac13188951e362fc43cf874b0866157c7c1485b905e094c40088630846216c43ac0b31009216e43184230862026c407c01d0def115420d46f3829e1bc62888635066910c6217863f086110be431806f00d201b444e842f0b7e224c0e982550de61bc437b87c30ed21d2c2198389072e0e4c43a885b10d6222440784a30902432a407c4e5205e2282405c0b1016608fc014841a9003094c417886300d601bc034806d0a2e200444e842f0b7e224c0e982550de61bc437b90850ed21d2c281843311020e241cb8875090230fa400c82f04a62004405880f00d601bc0368ef9032201a470780670b76035415b845b018116ee036806f0c7e180c2e685ba901f20bc12988010c7e10c435a880f17cf02c411f81bb0592035c112480f905e18fc1298431101620044078be700d601a40378df30322116c2d74be780d201bc0358df30322019c301885988be0a64060480f8d6a218c211809b00360104025823f051a0892405c82f10c6108c22b880586fe106a400c63f10c610c42118545901e172c372806f00d201b41b387490eae095421985bd039a0e242a2856e8fe3116c5e744318b8e170c84c8894885f22742e1880a84a720bc86890c904a601ac21788630c7e01a45f38889034643343f8442f84a6145c431863f00d601bc034843121421b943e787490ed22f9c219850311120e241cb8881085e32c443a443190b2094c28b88630c7e01ac03780692172307c86386e50f9e1d243b48be70866140c4448389072e20144008431196121661298858a1a320bc129886321922f9c444842f0a8543366048166a19701bc80f8880a1931d241e6442f84a6218c2188875085e216c27388a10d2342a4348902e885f01bc0348465085d431e850880a886312dc129886309c2138c21850bd8c9a301a3a3c7470cb910c6037806910b6228423285a50862198c3a3c7c30e8d42862e38892987f12a407b82f090d713842a14695829e3d9a129c86304a61a545f888130b8e226234ac63f0d29094e31f806f00da16ec037806900da40dc12985ef187d218e43185c510d5218e44c863f217a42842e48862a17b01b403481d304aa42e637c863f0ce9428631f90a0a15303fc3fc50a1a132202a431c86321331a545f850898cae429a83ac4e5094641be313908aa08b0314041916300bd3e1e16e83309ef3116414c85e0840706dc1014f71872e34c2587ccd30ac615245874b7b8b42166c2d28b7a95c32b8c2e78ae695b3164c2d0859f15c12b5e56d8ad915ad3db60d9828703f92ede0688bb69ecf1204288411b8322046a7a1c55900553c8e2678c069e230cd41ac46b583821ad2782c03f07c6157c1ce4f0388ae142c29740eb81d6450a2efc1b9041517762ee80bf0bbd3bee0268096965b12fc26284cb16593bde168903c9deb1a9436c81d69de705bc04c4eef88f21242776c51108413bae84f853e9c0b01a40378e049dd30d9429f872f8eea1cba75dc1f904411e8e127827b0f463ba41ad86a50db23aec174831a9dd3093c0404ed3854a0d92758d08b1d5f189c2524ead8c6212a2755ccc109513a5612780849cdf16fc42e4e69845e408a72fc5c90599393e0db87989c9715ec53b4e478502447a722c6d70df939062e1867a9c7f02243344d5f9b5610a46af4e158c1e0bb2704c5510ad9381e2e48095088938060d98c1a9be31f0438382ea8acf074c2b34def85a2208a6f6c5bf0ad5378e25b87ea9bbf171c33d4dd788ee124267fd1950551320631f90a898f71c1c1764c6998d2420a63cc811063d31a63b0877898cf11dc60e90892105307607f8cd0983709ec3cc4bd7a1320d7a5cfc6310c6a072a53bc1b305121a82453c46b0fa71f4c3a847978082034403246ef88ba0f62363c0bd016606b2007c0b30162179a002c32304961b1c09e8005001e229a363c6c70d8a1bbc3538797000e0202455c28b0691229e13c8cfe913f034c0b7809684070a041014897851e096c0e0823e911f03bc091488d8782013c2b8488b973e198a443c7570edd21fe3a2870490fb21f407d80ff11c121f645f80fd136521e6339867a90ef120c1e3487389ca1c52433c39510cb15242b04861831233a242ec5510ad5215e842878118f60bb23d0c2e1020e0bfa3c6c7a10f1921562e7854d0b6d214e1d383b900550aae00c82aa909f18fc7bc48498a92158c422cc810f1520e641c81fe908301c403a85c703e609ca41cc07100ea0aec41bc1e504d920d60f28300906329dc02f48159d663d241838f868fe73dd4713824b1f1907fe0ff88568fd314643f241ff83fe1fa440a807b034641bc41887f3045e01d408f8eaa906301ec4188139114e01d40398ef4906320c4442807700e6144c28a887d0a2e11d46f3483190f62212415c0fd0ff1208e329854d2079207e1278e088fdb) (ReplayFast.packedGroup 6 0x236c03e863d0faa421446582d110fa0bb246dc89300fa1a3403f81010c7a22ee37486d102d5224e346807d0b9a170c2e08887112616fc2e088ed11b5224e03e868d0b9a17042df8101112522ce88a8788892f18f424b468d8b9a170c2e0888700fa170c459890911760e5c080863d0d1924262e085c3128522ce2df85c312c501f62e683ff116601f2464c2c70c0522ce4648df3116523262e089ac916716fc4eb407d8b9a170c2e088870b9a170c1ff831d0b7e1704459890f00fa2422443c2530de5183688e88c88b9b18342e6910511d117362e680770dee443c20b8c5502c218146158887088931562b9856d077e31522e6c3ff0c1a1732883c2c706dd31be32f82f08b9b26ec5a28b390c7e19d486787310b9a31bc3018a9b20fb0a8c1b25067a2da1812045d10f082a053c37985110c6218d43c983310ae20efc0454e0d8c661e4a635c1cd0ad9318e7068cd0981b18f4883460d981a1832443c3bf18c51bb631e90668c1b1834339907d0c1a1bb444348f79466447c4ad48ed83a618f433a870f01fe0bc2443c673124a2e1a306d1250dee1054635888711ee23b42a19105096e183277cc2c7100123b68878ef911d937c66f8902a91db23b4267860c91ef221c89286f718d610541ff88f722321bcc1168c3e91ef443c47b8ef9829e1bcc288863506620a5c11f801b0117022c4304887a24a19cc463814f1df1022e0458886a24b31ac89281010c7a44cc3ea908510b6040438d8922a267040431e87d5210a1c6c51e512593c6275c376c63d07fe1bb2891c11f0ebe1afc097457f859215fa890c4e7211523fe12b88f98b9a0a8c30144bd83a60e5c25e88ff0c7a1ba43ea875d0f0215943088547092223e425b86ae897b18f437487d50eba1e042b28611097a124288fc1d3223b0b441755119897a1832886c48f1a6137ce1cb863d0dd21f545f8874b0f0210cc1268f70927f18f449f910d12bd33860e98df6912718f433a870f161a216e0e982f08ddb433c2e685fc80fb18f45f883970c7a1ba43ea90cf0e961e0414284331ee201fc03e81b50dda3382129c85b1126094c0a788869907320c33a4c7f9be608fa0c6c07f0319244631e891090b70094013885a922324444e889a7072e01fc63f50278cbe0bba331c2a304dd125e374870905da1d7430a84968c1b18f433a86e921222fb4387875d0f82183433190270922157c47b51158eba1262887c48902aa1442886c3970d1b11dc34651098c7e441e23b8ca08def0dfc37b5105829e38b2881c1e904dd43fe2a491269be30b446f842c18582181287ec0b3084143e60328224a1ef01dc81484a3094a0de4082802aa1eb191443c50f3817a0d5a877c4f10949310e1de8c42a1db18e431d89d4a1cf19c455550e5804a009c12280bf0841438605d80bd21c1438e3b58c5a980304d460050db88ee1e1a11ac63f046941f64928b94910f045c0ba4881804e007408b46098c7e41f2303c75d0f1116f644086070c1216f4443850491031f3c6328769110138e61c390da9be70a346f941c9839238e2870c2450052108286fc3b110b9307e3838701183d30363398c0ca1bb14643f550db86f215aa869c5eb1dd543462a3859321891a363468496a19b1da480f4c6796ba2d14524851918cd432e3208878a19313ac82850c79cfa17bc73b50b9823e3b12846c47917b6423424850a18e3642663958364a083033c42f50378ed21de27c1c4590c013c6e2cf903a9e0702ec0d64ef9a0821442764c5cf16810d1626183449d2f06ec2b84e958c7a1ba43ae90a89c77139c2a14c478202311a71cc1bb0ad938b6288861f1c2f19c433d4e0f897a0d12706c75f0e1e1c6a702c6390c7a26e26fcc3bf0889059660481649bef1c241784df583d215ca6f9c2990bfd331e29f8cc702c937ae0e082950489379e072811898d70afc30242bd857a09d261fc63b17e1307e249861505d92fc62a48c6497cf0a642f14bafa1221f045cdd02b130d2b7e26684cf13392a1e23b8822914f0334453400584fa00123eec1eb0fb927c60bd8a868f6f038c3db479d818e1e72455ce171bed228602d8ec8913311745cd489580723a5243ac59515bd218e06489f090270a4474b480f88ee379a400c5c10c091f160c88f028f77164c66946e3853a33da2ddc1970f7515161898c6a86430314190443980d619c403790fe82bb19c4339815d004e437405e8421031e0042218c2dd065d10be0c88bae84c310e413182539016224c04d418da06e095204ec04b03f1019e129882f10c6108c31f8801085e027421880670a8a01a4036806f1c1e218c2e38261112a37e45f8879f0e961f142194067813a01a4037843100da383c41785c30b7e019c05f823f037637e444c81d31025019e04e843100ce01a404e806d00de10c470785c30d6a2f9a033c06900de170c0368e0f00ce37e40dd80a7847e0a64146860280cf01a4036806f1c1e170c35a8e0500d637cc05380671c7638e4301857b051a16bc53b8241031a063c371831d1bc238b48c083071155019e035806900de37cc0368e0f00ce0a64286c185018110c64178253100210bc43184230c7e10c42a2882f10c6108c43a8455013a01b4034806b105e218c211880104a610c4286880f1bd610bc033841d0292030415b85ba901f1154402c41d083600a41c28c5704851436402882f10c6)) (q (ReplayFast.packedGroup 6 0x237411f91af803600a41e251ad808e08928d5cad5169e46942698892a34b2c0c1c88ad4a34715ac807c5550aa6466a330c3ab0cc106f66f785c50ad615b41d581bd23351986330856c9bf317140488df889b313645664def8c66155488a4d35822e469a56fcadf133a272c26689b895bf34d456f84d9132134d64ca84d31361272605a9176933711dc3764993a31e0cba410c073016a02dc1ab91a08eeb077c62a474780e6008488a466183be466a297cebf1b22049c73c44c79a6a0eb41e087471a6a0eec1da8673098e38543ba83c1075a14bc29489cd13ce44648d584c5201e126c250830b233619843328fc0898f34d41e083ad098e1d1e16e810d06160bfc0f1919a8b4b20848cd44c79a6a0eec1da86730eea20941d6841f071214bc26384f11bde266c8d59009202216944f089ab080e270a2d2c5a51335131e4de89a3138e272c4e489952346101c32684c708ca1d1c216477589021a540a7851508ae1dd22d2d1a50b4a264a8d5c46708d2263a0e4d11503920cd26f7c4c1098626724e0c4c3138526a628c8def0a72101c3be87652355266e4d489c113be266c20384631bdd438e8af851921c546ae4c089bf229f11ec84150378a9a173c2dc45038a7240dc28149bf8a3226fa69ac7c31a69427e22b85309a6b34d416e810d09520c2c17f907b890641d624290469a6b14bc4e684c5229e41d48a7852f0ce6385483d89cd223214a44f389e3132611a429c8d35213d446628c89c49327263c8c18992a0f7446483d4baf8c722eba8a7d14f0a5e0434821c9e9205e410c4f451a9a22a05d400d819f0135453e25486310616453c2b751a7a3160624198514f83de453a8d2c9df0b4a26628d1c9950b4a27228d0c331066601d48c7519f80e601d4199519d815a02d40d6519ba31e00ac8ccc14b22294656168905ea31f0b8c172802aa31705d406981aca307119c8c151899456285452391878a3213fa8c2d1632239460e2038deea2f70a941ae4e6f851a08fa412c643104914be29787c3890221ec34a814f0a2a115c8bb85308eeb0eec1bc841a8cc3190c33982e30aaa18da297c66122a219cc297877515fe2d8c70a8b6108ce131431f8eea8eeb1314737863f0dd21dd43e190cd8f9e1da43ea87650a32407c23d84072106285a755c20f21391f0e5c98b1908ce1f0a737c63f0ce6385458f8b950f9e101c866452f8a5e41ea6f7c51921c6407a3e1c5190a71198631f867316e22d3c330838907760ed45818ad50dca101c3a4842d08ca2dd470a8b770c9a37ba330cb71169e14bc31f86730cc22ddc23d8e1516ea1f0c58186e50cea1f3c20387570e1e1da42828855026a2dbc2a8856f039a1e4c16782ea9c2b16fc492466196e22d3c31f866116ea459458186e5080e1d5c42a8b6f0aa22dc431f87cf0ed2385423a8635206604d43c9856e8cc318fc2df8e6f16de1f5432586609c1b189c24e908a8f8717142218cc302e21f0a661c56b1c1a15ca3e1c5c51d5519863e18661096e330a8b7c5910f8b11741eb452f80ee45bc22b87c50a5e45de05d8197210d437e2e290dea2e3407c5b05119a29a18c488c516f8d2a41ca1b0c33906c145b616888838c7e1f54372908506ce0bbc12a8079110545ae5c0839716310ca63278328a2cb190c2e28878a2c707342b745f7854a17da379c3392091094e2a8856e81171bcc12985c50115424e8498364a2c3093c178515d8e0e1d8a8acc76d0eca420a8abc7650ed9454631f8344a2330eec25485c50c6615541c391150842039405e911902b1453e0ef9028a29b0eec8a4c5c50ad528be0e988bb145d2d9631f895916ca28bc641c1d3190545162e18878a287179c3015141856e0882670c1d319c101f603e86f6a27f03ec82fc63f20bd23ce31d88f2a27728cc89bc1d3117544d6024913381aa025a892c595180d446603b8c4300560de422281710951445619a83311d2f0a5c11f4e158c721f5484284a3095212dc07b8e15065101f603e86451c73170443c4def89be0ca2579c0bd15e533863ea89d1a10a1e0417789d10ac931be2aa81df0ad9312e2aa81e10ad930ae5ef8b86984731bc6984bdf8c72308c3ea4af38166069a4e8c38901ee12a24a5c48100a6013c25449319262252a49fc5bf1c7124c60e988bb14392446842911c91bb237411f490f86ae0cba425c8650f13212c3c449098b8217f247fc5c1124923e631e909080fb01f483948f3a0c22192476ca171bde2c52471c5490c7a3bdc48e48e1872e0e5455d48dd8aaa3a5a46dc3970dd9232e09a822d066922d61c884cd112711e4376488785a21ed462546f1899e1a3632683288c1b074c81245cd823e248a0b4c23f065d01f603e85cd0b8216fc2e188870d1a183457988e3129601fc59981d30c7e1b9437483670da2095411686f1026a24c40b4460d8d1a17342e185c1110e01f444985bf11c2170c45a81d30c7e1f54842860c91830d9c3ab825711f216da45dc2d1116f18fc3ed48938d1a01f42e6863f0b8216fc1ff8b391126074c57c807f0dca433c1b388fe9127170c4a8468d80fa26ea25ec22d17bd01f62e685c10b7e170c1ff888700fa1a3447988c1116e12f446e468d8b8216fc2e1863d0d1a24440808ce1020224fa346c63d160e27444af807f020222ea03ec3ff0d1a224c6f9807c90fb21a424c407d8b9a16fc2e185c1110e) (ReplayFast.packedGroup 6 0x1d5c7268a86873f45940de84c7164200544588ab512e62d2c31e87cf0cea1da439891b3026a3e1c1cf833922f62e5a590c0df098e2c8457889ba9643037c31e847915e226b488c84fe95e30b745784acf85ba1d1c46e900f0b7e0e7c6f68acf0ad92bc618b8c12959f052c8b347ad87121c060f6856e837b45940de46618f260bea260c2a50f5906f60de8b03098e06f457c81bd15fe06f456084cd0c7a43720dec4c7037a2cbc2608acf0722325a260c47915aa0e4425d86ec837b108c26380df037a0b748db81350e02198456684630982438a330c4c70846037c0de82dd236e04d4380863d0cc123b616e87470055198633087cf0ed246c2380c4c7164e1c0456848dd821207dc17f4701872213344cd41bd939a27144cf89bb099a1c0206fc4c705d206f48b280df029e022c46e91152352006c012811691bb053c31a82e50a2a115c45ac41b003a20fe08b91b48807456480f40df898e0ba420180df18cd198645a8ae681bf131c17480df037a100c31f87cf0faa1da48478661107e37bc8538319199618a43c99115066a15bc0e083fb044d20fe09a90a922be2c9a330c4c722ca198417480df0ce6385409a863f098e0ba406f81bd22ca20fc3e7874511ba422454348dd8c7e1f3c3b487d52362423c83c8ad0907f131c17480df037a459458c9165211220fa42acaf11c1120fe57c8aff0c7e11e447647a9829e2372330c63f0cea1c3c6f791b7059e417c17580f7039a15bc2fbd1b50a9f01340ba41c988f6146484141bd898e07240a7808b1bde27240de89af0c6a0b9428a8457083600741bc87a92369072620184c703922c842a786610bee28b4411c67d164d17de31f86e90ee2424439485f7107e2a5476989428bef18fc3748771163a101c8b8454f96420724201863f098e153c84887cf0f561d1454385f70c7e4244394847910462e3c4b48ed31551208e31f87cf0e8a208c168885490471f3c3a2882310ab293442a8a168bef2bfc5b08b5712ae2a7c23385cf0bed153e0de8073164a0eac0a585c51bf2153a592cdf90b8a468a590c47f0ce63852578c05315bf0ddc1e24aaf8c5242720e4c4030c7e07248488729155e25bc7698b928cc315442e28df90ad63d1c33041c98c7e1ba40e48771026a457c5ae4a8795f22c9c5a08b4910ab101c42a4a1d866226fe0c489af866a32dc19849a38b9e267615285f492f3006c0128d3487730ee42b7493f81fe303233ec2d10cf9237631a8489222a006c69a47a99a0615ba201c63f08fe131c2018b2f16e228d416890a70cae2a1c5b747418e821ea2201c4030c7e2a844ae9091039221c63948ed316e907266f7863f0b7e07242b682cf077f07343ed41bd8b8a330c1df8f47037919f607f905e8807053c09a863f098e19f4374877116e23a542014775960646c45a744039642100c578467d88fe19cc2e289248a9f1dd48cd447f898e459400a847f01be38142a789ab1372272c33e89e48a9f131c00a916508fe037c702854f10de133c26c86f112ed21be78689788fa302cc298454f898e037c4d88e051c1d037e8b284c7002a11fc06f8b770c7e2d2c5cb867d163d037e26380150116145c8b2847f01be18fc263854f099e1faa378c4671dd5153e31f8af90a9e119c29e454f9656153a06fc015029e4594378863f1bde1f548428a3511220b4419480df05d6134c17182e5039a2b5439bc8530add1bc62638b2e8cfb119c25c8eea88ff053c2df847f011619f431a8515127e1a4622b841a8cfb0cd4198829711b9153e1948a1e88ff37bc2df8ded03920ee41d3863505c60b94832841b0a29022e0a7808b0a25005626380151c0a11fc4e184c71c1e26ba23fc4c7002a11fc4dc91651356272c7028479230e278226ccd29130511fe00a84c71c0a11fc4dd84cf175d11fe2638e0f136111f607f8e52873f16fc0e48cc305c60b944294015898e459400a839f164a2d3425c84c7073e2d6c5928a2b08ee0b4431f87d5210a1bb44118389230a2d521cfc63f0dd21dc45ca8b77107e2c7a00ac015073e1bc42638b26873f18fc2638e0f164100568b284d90d22005218ec3291469073e2df8e0881bf445400d905f01ee46d200ac4c7002a073c06f8407046907462df857281bf037c50e41cf802a131c50780df89860ca200ac4c70c7e0f840b0855d063a21c4437894716522bc420386e90faa1d2c3b8908514360b4432782ed05d607440e780150c2211f423f8c650cfa093439b839f0865005627f8787206605f42a780df002913668b284d9098e2b7c4d187d1135626744dc89c313c211e420391aa8fa313648b284c713462b7c70287d1137e25ee694897a937f38144bb89bf1a5225d24dfc479072246ac77784070eba41fc4c0470188f20e4423191ab1dde101c38089bf18b525de69489768fa313642638adf1c0a1f44815897893472b7c4d1899512fa272c4d88c51137913668b284d8a3570e442318491085a1d243ad5079872241e28c2c551230931461c8864f18a1136626384d9235646f45b18b1f116a2bb28dec4cf065228b426783291126285c1c88a0ca357131c8d584d898a3314477751aba3562dda00ac13d0d8a005226ccb2f169613641948a22a377124c09a80f72373445400d91b4a36f37bc3c99115003600a41e2856ea36b05d4069809aa3672f6c58f8407172946c623c903291bb))) (q (q (ReplayFast.packedGroup 6 0x1d9c8414871833e0302417c397072a2af23c4c3970f111eee4cc85008f130e5455c44038f123dc2045c40301161dd600a8b688cc30bb48ae84b28807100c0458b708807100c2a4808b0f761dd416e83150cc21fa60b682fc8f7718ec5a787bb12b91f9631d8b4f160611ec3e784070ed21fa23bac08b0eea100c5a787e512b920b601291988fd314144658bf08fcb152431d87bb946a1eec4e6477585ba2ca4045840305ba1f9431d86e90ee21dd409a8bae8eeb1dd459747e581162574045867311fe2a8431d909110e11eee0e982d108f61eb632a87cb22391ea629587d48f1b195416887ca8e8712dc8454403829e190400a87430cc221e42018c650b9618d40cf874706620d341a580c1082a116c44447438e860ba43d48c648e871f0c0a785490c76022c3a1878d0f5225e44be8c570caa047c23b84bf059e145c3da876309651d0e3d689b085b70b4407f82ec8117005404587e905b62d4c4eb8a3d08f6146431f90910d831d8c841453985a218ec295847513a1100e0a78c650c6a4454240867311fe1bca1c7c1d322d9022e045863b0ce60b6c1c7853911fe42443ea876308061b0431d90cc8d83072452445398c76424437287d50ec61dec3a9840308f6146426290830a72248c526846903a628343dd86c11489100e4ab8a2d03a624421c7c63b0faa423c1c78c1d16890e3e31d90910ec61f542a4838f0732423c23e84028a570b4432a87868807453c511438f8c761f54847838e873328b459382d10caa436a1c7c519183a2c9a16dc403029e3194313863506620da484e408b8c7614ac4c382db138a11ec848876301150b6e32a89e30a9220bc416863b09ea053c63284750c6a120419a9115137608b40d884b90dda30fc3e7903d072e0e3c1cc874505b6325c34184510e861032295c63b08060b7418a866105fa053c07b810d0fca14ac59347e98806005418a86611c6e053c2948b530fd228f271bccd902420094706c2e5222932de02788428fcb14a420182dd062a198417e813519b203dc086851922be1db48478cd10fca288a395c38907fe10fa201c01508061cac65b8b53161a2e042038cbd8a3232f265bccb71c19383e1ca8af89c1b3834201863b12ae27140e986750e1e44745164e0d996e38326f9c4071be532f62628cbd203d32de31d8519196d383616e863b08061ba426286bd062e28b417e811f01ee04ba702c4c50de137be26884bc8cd70c5c3354c6787fe0a9431d86750df2095c03c86e50ea634c41c4843e92c742443b9c7291da51cae39581350ce623fc201801518ce2a945c2896316a6457c3b987311da537b61c48564996f13143f54c678e5618ec09a867311fe100c6f68cb718cd37b64ab84c5205a457a65bd0910f9e1ca43b48ed322be2d82633c7ff153d220e0e988828e5b18ec848472b802a32dc39682dd233a319c07b872b0672421c69ac0b11e05330e3cb8224996f1cb416e919d18ce03dc167840320be131465b4c6798ce462a65bc63b22321faa633c0bb0312421a396d115066a19cc47f8c67135e08ec05782cd0d6a006c3c9872d12f221cc87c4c978a9216e2633d1a70806445401480251c1a122a395c9d7154a28f4168872a98a319cc8279114880731446328635080531960a78c570a2a272484f4403829e0cd420189c9135d316e20b918e98a31e3462887a989021ea2628c14f0a2a315c20a89c90a612ebe4df8f8696ab310c1d4918e90930b442fcc1d3109104de09b85f896571df43b281c896530434667472b86be1cac1764b258e0e1ae23c6c2dd029e1e32504c421087d25e64bc91149333455c25947db83a61f6a3efc14f0fbd10b6203842c9273282449c8c8313312c861ca889296330e5c25c86ec954703dc24c44bd880e0e5c777908d0eb604d43ab84bd0669257e4af82a515452bc61cb899a950f18ec5434acf85a211ec2024a878ece1ba24efc5190a7521a63399115066a009443449a995160f7a434c0290916414a41fc63b21fd202e31e90611ee1201614c823e8f5b0b743c6c7930e5b0c5c35646f38036009441f466185ba0c54330468f87223ff47fc84271c6d131e07f8868873f012408b408b930e4464841401581160e7c00a44038a26201440580bd0359022e00a814f098e022c4e48403135e18d423fd09f0a29100e263808b08fe053c4e48531017202fc22b90870a2a0da4313909c873f0b740a787931f0e1ab41b48f8705ba26fa0dec68f0e5903be26a899481bf03bc0904015a2ca037c32d8015037a2b3c263839f01be196c00a82dd0c722cbc5ba840321662a82201c95d16e20a943e787690eea04d43798f86873f459406f865b002a06f4263839f159e2d1458c840317250e7e06f865b002a06f456784c701be0e7c5b08b2715fe100e26784670c723baa1cfc4c701be196c00a82dd11ba1d1c1cf8af91692101c80786390f5a1e321cfc4cf05ba18e41cf84031a52285a201c4cf23050e7e23c8b1d0f9e1ba43b4875d237646c206fc39f16e245941cf8b9516ba06f406f8403159e278a201c4c701be2bc44d389b513be119c26889a8873f0e7c5b180df15e227121cfc39f16ee037c57889cc873f45941cf8403002a0b748594403873e037c2638a87223226ec23c89ad130e101c2014a878ce60b7418a909d05f60bf482886570f2603dc25b81351c2a457c3b6876f211e) (ReplayFast.packedGroup 6 0x169489085f596422baa2e6c5a508f2005433988ff105a1a342fa86570bba1cac49e896909ce38ec2e7818b02461734771472b8c76022c4b18aa88beb169427a8641002a21a409a912108f21a3449e84790d1a18ec2fa8e3b0a2e40fa346c3950b42212a2fac4790c762a3c374875d0ee2124c28280f718ce07340e982ff133d169633988ff1692169432b895101162d022d2c4f50c8221a409a863b12a22a6c374847b0ee214146338539839a074c4dd84d9862e0bea1ccc0150346133c5ae8549099e136431d853907321f5229cc4770c761ba43ae849301ee333c4e244df8e8e00540d080c1082a149444444d9964e133e00a814f08fb066c4d744098c7614e21c7c395157d0d86591894514322bbc56181d305a20e4c4224329872e0ca21a2cb4311b62c5a194c395156d09561b083308117164c2e785f4802b09543ba80150c720d1200ac01504aa022c5c3431d96aa12a212ac329071e0b7412a89c7145e256212ac329071e0b9417182cf0c6a0954204831d096e129425180f702160e2423e86c1101200ac26f83a5126d11f612a838f0c6a0c7425b84a50216128c204832905ba0b8c2d284df074a265218ec4cf08120ca418e440981160ca41c782dd139618d412a895b059e11f212ac72b09b2095419484090d1a251c48e89530c9e11e4471468d90061a32395c2550a920ca41c782dd059e18ec4be89b10c9e10248a589bc89b30954194831d099f0ca41c782dd13990ca61c782e505c618d404584d9099e0ca425b84a50946042c26188a30056136c1d28ae486530e3c26c872b0f6a0b3c31d86750e1e0bac0e983288f871eb44b647b58e561364045896d099e0e3c31a87ac8e5713641c782dd01161cac4f044cf89b20e3c16e82550f6a133c49889b48f6b095426c87b512de074c6f88a488f6b0e3c16e84d904aa1cae4bc89808d83074c8138d3089ff0b3c3c644d98f6a0e3c16e86c10812136448684c309fd136639584090d820e3c16e808b0ffe130c26c472b8e561ed68a886c08f1b18ec3ed472b8d820e3c16e863b09861cac437440988120e3a23ec54908f91b062a4838f059e18d431d808b18ca1b0449089550c1b195430646c1811618ec1c782cf05ba152412a863518ca33844c286551386183628c847b0f6a1b0223ec63b19c10e3e23e838f0c1a00545b2460d8f1a11f41c785490c1a1f0c31d87e512a6247423d84cb110d1f963c685490c1a1f0c23e82e9071e074c29487e50c9a40ec78d85a316ea232c56a48838aae3d0a3c6c38f011618343e18b4d08fa152423d878c900718ec0e987d5210a1e0455e468da26e286a306c60d09960952306c25508fa0e3c31d860d12b911f634684cb08f91fee81487bf875212a2346cab908fb0e3c04589cb0116095408687fb05fd0e3e1c784c308f90ca6194891e88fb11f4346838e88fb0e3c261880313c6220c1c7880309b211f227fc9070a3211ec3df902a89b31914326863b0a3211ec60384ff0b3e25dc71c84d89197170403e8a849107220c8a8838e908b2114698488388fa0e3c401808b0f8624343ffc9c112f51eb631d81d30f571f543c0908505e20bac07b86130e8b37b4254453983a60b443d6438f8a72022c40188cb0e8a04d41c7474589ea18ec3a2847b11ed1d1630887fe871f022c4018539119618ec19a822d071e15243a281d3159e24821c7c96d071e291a3a2c8cb09ea0954322808b0a9218ec3ea87cf21fe42143a285b90f56447449047ab8c7619d437c87d5210a220c128861505a217b48c48e390f55232e045863b130a1ba428c847b119514e612a808b10061f0c4aa8b5b1386074c51585490c7614e43ea4803900611f2476c1dd03d623b2401c10d05fe022c3fdc82d0e8e07ac0ee87e9205212a425283a509e11fa60ee81eb00551d563f4879288fb11f412a472b8c721b943a986750e1e42443e08b9b06523074491447d8ff618e484887c11006288a12ac08b002a2e1c045847d12b6095489d89ca88fb022c4b9825508fa022c167863b0fb627a223ecf0d04aa022c23e814f066a08b44f4838f149d16f64f4911f149d11f631d87d5211e27a423e8b62881318d46324255811609545bb43418b82111212ac08b1e1a09541a084088a370e5c4598f7088130b745ca8b6316261e4c0e682dd1bde2c7c204831305f9102609a81711ca61d6c3aa87530ed234c43958bda86830b746944255811625cc0458f0d149e2e54556900f1f0e10c409a822d05ba18ec0b088ad115e2ad45b186e91be616f433a86e50eba1dc420486f90ea634dc28d8ff90682394c17f81cd04aa094469880c70076446a729c0f71ca53fe631d8ff8a01f18ec19c8ff9a12a2ad2556c2dd0e8e053c7c38335135e0ce411691770a260ffc31d8c3f15593c360458b4a9a53053c3c98b12983b18ec0e9885b221a40925f8c6ab08d525ee31d860d12f51eae4f2911f1495182e30585628beb18ec84887cf21fe1eac3a285f50492325a556d09515592fb606785ef04fe42fa443c64f110d1ffe31d88f70a921ffc5ad48f78faa1ba4295877122be28aa3c6c63b14661e3447b4baf88ee152431d87a8965319544264abd9a62123c17842c98592180a55cc64d0c762fb24e8c11f1dc126665788afc8f7f420c3b087be92f318ec69447bb8caa1eea488c5cb0cf51eee08f87ba8dc3195416886e09197)) (q (ReplayFast.packedGroup 6 0x416c21f40a78922095432280a70a7238e418e8635059e18a417184a5094603dc0858389211607e418d8f330bea43dc7de8405083e25b40e989e0883f101c4e186c112a910160a78514863b095429c80a7092210144f48767002a191471c831d105a066c09185cd063612942558f330906014c20f83c703f221ac0dd853308be182a379c5cd00291a3631384a2863b0054240814f222a00a418e45cd833605b44d745398ce609543228491014e14e42e689108c93053c34a8505135d1736324831b0b99192631a84a318860ea4410918e8b9b005471b8ebf033606844d7816d095639e41de83af00ca049c6c84539814e095432280150ce624942e584050c6a0b8c17284a50946310c1d4843520ca150c282816d13d9101612a80a7065711f40b68eb0863b1a5465a8514814f005412a84e30922029c31a82cf063a12a41c489e90ece21143e1431d8656029c171849104aa0054271831b09c20c7408581f902da44a419986b5228208fa195c0a705c618d42488255002a138c18d8645063a38e427087ab0656066c1ab829105361bcc08591291d75029e248801504aa1384271831d0c8a38e429c91b913d21d9c5ca85cd065e1d1c18d8e370342101400d80a6880b01943249029080a466a324c1bb1cb63a7c0938d7e8b9b053c0a3831b0f560cb41ab80bf05220a7c14d841d0b9a34f411445398a7205b4198453984aa124400a84e30636138434689be863b095432286731222192412a831d04aa14e41978331029e1cac00d801d077a024411f80bf14111cae248801504aa138c29c831b09c20cbc35a86490616068483487b509520ea4395919a8f6b0c6c35a90290e5706ec11d82cd0441192612a849d002a138c248872a8a730954324863506561eac29c831d0de71bcc0ba453984aa1914339853912211eae05880af06ad14e6324825502160cac3b785388eeb0a6c1104539a0e614e23b7c63510f6316c28a472b93d21cac3b3c1d312e51cae31d87aa8d1b051c34646f3a0ba12a223ec47d0029192600a825509c613842488649028e0c6c346c35701620a4414d85008c9300543c99115066a068400d823b0d6a0b3487c460b86363afc7e58fbd1ee616cc08f8a468beb25040e989aa8b9b3c5c79b85b31e5d16f61bb83da863b18d4185831c8a731284295c173087d14061148d3d044513fe2cb8b8c8923095416e810d05fe20b44768409890610161bb84a888070a441ab4255957209521c7c7d5180e1e0430543618fd20bea177c397071d095612a82ef05ba0ca631d87d5210a16f44b942ef880a005431482ef22420b3c248836108060ca447084c71ddd100e1778015080a0d84248862922420b7427f840286c32d142a480150c524484248836108f625442048a22897b18a4845440585ba0bbc20289a715e226d2202c2ef09220b741678549080a100c23c863b135a261c1cb8b2889230b741728635002a053c62b85150a4a22d2202c2dd13750d1600b811706150bbe1a280150c5244845a282dd08ee0bba1a2c0150346188400a8e3905ba18a41678345092212f4890840509ff13fc29544bd938a140425e89568a5711e42a4863b11261f541ca852b1231101623c85490c762c842028974897b2ebc502839501fe1b021a2c621002a38e416e8629097a25442a48b2713760d1484584e709b2168429c45a58b9e160226cc54909b2280a29cca1f09b311ec20444bd802a124631486350fae315a1a2c9bb1092288a182c97103a62792177c63b0dda0e5449c425584aa0bbc2488305172a2d8c25e8b1e860b09541778305029e0d12248c25505de2d2a1a2c793222a2c4c379430596960c144cc847b163e12f41a24305829e2872177c015034628740a78305092213645a2916b12de278c77781d30eb61d7c3a9870f0aca184c07f82ee89b32bec5788b2289230c1450e8147002a20b426c812307862d144708a49023e1692194cb230652266a182ca1d029e19cc49285cb060a100c23d8549143a053c09a8015092212f44a189ad0812285a201caff12ae2c9c4e2839708ee074c20144d9862e19ba182c82d143a051c091814f060a28740a78135002a19cc49285cb08f6124425e8a1708f604d43dd811f0a2e38ec1e18ac102da0e5417f82fd10963b4410e83ef1ad112462a4895115f214e420390330eda1dbc3c08d3107262b3446084e7085641cc804430595fe2c9c1cb847709221d6c3a984d91ee1095618282548a0b051c4e44255868609545ca44df8b82137c00a4255802a19cc4b98b4b08ee09542e0908113d2074c26f85cd0b8219cc8408e3902de14122e6c5c1088201f422b8bca8a0b27a45a5882d0f26445400d811701fe305a26fc14f220a0cc419a81a10a4a149c674425592e62ad431d8b97054a137c5b186e921221d743b88729092603dc12a81350a0a319c0e681d305fe27a226fc015029e0cc419a82970336137a26cc1cd09b1169618b8eb88a032d844ab8a9f054a139c71d818b034214cc05f845f059a3e942e78b570733195c8904305802a068c182434383460052182c399060a00545a2834316422b9a182c673002a23fc1cc85a50b9a1a343248304868711e427a8e3b0a2e062c4d78533026a05bc22b8501087e0d0c3b6430588f2152431d8ab30bea29343748e3b21221d9c28b872909660c141af468d8ce6005447f83990b9a) (q (ReplayFast.packedGroup 6 0x18ec867483998ee20e26fec3170fdd37d6109826c9be708bc3934d7b824e39ca6abc5c51e8d355631f90489aa735546bd8d530492355a6bdc24b049a35f203dc07b1af50d3e05b80b503fe0d3a6f8c0ad016a069a6f7c2491b8537b66de855f1b91361e05b80b90bcd35ee8cf8be903fd01ee03a8073066601ea63bc07500e631da6aacd551af6093c6c34d918b82110262ac5c518a935fe014802705cd1d1623a86110e8935a62e1892482af14540ab850e9a931054292850e9a6f07941374d2985ae03e41764865872e219268fc6410c8a191c4f280ff168d33fe06b8d3c99270f946494ce18c82191427749cf8cf2181218ec31d139e16644e94ccf819a032c6734cb5993e1642650c61305d5324e69280531839322e0d98c6784f61a82632c4370795316e2a390c4989719043228b2c9887011c3d84c1d8c8619143d84b3f8c8619043228b3c91cf239c07f88c4903b03dc32286470616207259ecb37168e164c59f4b318c86191459e85990b3e2cc259ec6430c8a2cd42ca8b3c91f723ec2c98902980f24c42fe4bdb8626441a331c31917d10d7619d902306ba08b4331450787f20f5a210c33b20910e161c2850708412ebe26f802a973718ec830411b8a2a046c2874b8d84720cd2494c01b1251027e024809e8adb07a42e3856c96cb0eec251493188be24c2451c191114516962cd85a496b7190c33d843b0b8e417216ac2d505d9241e0208906963b014425149458b8e25122a5c45f16390e36127801300121b7c86a86d7112a075c2a5838d21892d5607280e90a21296e1178a59080e296a062c0c500bd2d3614c82448e4f408c19d872696530e4c2b04b2389c6422a590c039049e3bd444a4b1d853e178a57dc02502212bbe1d685ca959f038409f4ac789ea0562561c24b04f20a9a55ec3c7004e044255cc31520a12ace00c8ab2956f0b6419341578322055a0cac19502492ace01383c686fb00a401382e706f92ab606b818703592a660218116950b035c0d64a7788aa0dfc1ef4a538af629dc373873d0b4d1a461bc86909493170c1374a4781fe31ea517c34b086216bc1b74a2b819633fc02f4a1d853a177a1a3c053068e07e250dc44908d9286602981f894130c5c0f68a05955e0bea1c7c59f0c760e3a4adc6711249251e4a784d112b5137626e84d7128d12462658490940706244f7c0d703510efe31f83be93db40a425149e1a1120c644ecd0210445272e33890809393014c42249c7830a055a181c0cf0605270e02b917e9383033c154846d0e721c0a4dec075052a03024dacf53060e3eaa4d3c0cb00bd266e39d839c93330734113499585a60c9a186c2d906760c324c0c5c71d5a15c227bc1b309ee3db24bec5c71be92256063889492f7171c62549798c7e43b2416c673105925de83980108f4703143d149758c7e3bda4b7d099063d25b684887d50e5242148b0836492d3092c70e49598c7a324a263d0a905a6131a4aac0fd1941254e0289077022525160f48e089273010c032493784121642367c47901fa124c36790a292630a4c6a4491f817602f42f1444380e201dc2214919856e176c301483b8b7e20ea486cc8b0ad9241e068809a800b031c002460b8996182a37cc58b0c6d0f061e086f891ef061485748ed80a2045a3ffc7ff1569238e015814b23411f5e0fb87d691b70b3c17e4251845e094243fc87f0b71199e8a386668fb71f6c00848cb87761112460c3ad090612a245ac07300ea0cd240fcf63103e3c5a455c8ab1eca382c1278f18908b01dc42248a3832e0cc2444c8891ed238641268f2891132224124824f1c2122266fe824b1e3d221e19d8986899f0534267486f851a0902434cf331c4a093c7c548638076218a425c1bb0485212616e82fc908b0de40154297852e09123dac7b5122520b601480250ce242bc86b80bd1013347c0084803853e179a0a2c145030e03d23c5c78b12e51ffe546833b149d1f9620b843c8fb73e0c20e47d7a08e1d5408182fc8f870ddc3aa47bb9f163ccc1248f728f6b262411789e08f172e541178a8c8edf15b431985530aaa0bfc3b3c10300551d5616f82e100551be61d6810d0df11d0e0a685148df31e8417f82df00551b060868300883f132c20f4649a05200ac08284a48a730254220450595d6118c58e44df81ce03a431b44d985a60b444f744cd88c61332267c4890a2113361c884cd1ff90d2e1a58a52897b1d5417d447d897e1324566441f897e2a62194c3430651104e25f86c0868b12fc5a34329814e12dc00a83290b8238e42a186210336137c4d7816f08822f2c209905a86530ca426580a68657007c1a243298a720ca405384b7002a0cac3a186270c521734252432b8656029c25f89508657005405384b708fa107c195863505c60b9462184a3075241942a185050a65107e20f864884ab32ec12a447d8a72029c25f84b7097a11f45a284cf164e26ec26484d888fb2d1400a91211c7618a40cd847d099e05bc29980bf08ae0d5c21f832f071208b44dd81d31a621e2c37c8b49203a2a6a3a3c63509451cae26a8aec8c1712fc30546c189922b1a305c4c9159514e605384b705ba00540cd85cd135e0bfc0a78539017e17d629985428a730d5c5fc8430892312fc4a740a78686029a20fc6351886053c3b740a79572029a18ec5950b3e276212ac3af0e2a12ac241854302e6) (ReplayFast.packedGroup 6 0xa3c10540a199ee36e408f8cf71b72016414080270142111c22d845508ba37446e58dcd1baa0604037900f0d6e1ce42568dcf04060f6c1f083f51b92374c2f58a1a8407028422d8dd119ee36e422381811b9a403c14084551b9601bc02c880d0e4611746ea8575154e374a050c02707ae0f8467b8db9004e061c5f18be1205e371c40980a1015206040bc8dd11b7637b407880f31aa214246df83df04061624689835386a63752101c2031b860a04013818717c62f841ef85750b1208046ea86e70bde1ce423885350a61142614d8508902740bc6e383e119ee0a04013801f1bda0f7c6a885751a2a2f3c6e48dcd1ba6204c01a900f014a20f2817c3e119ee36e4140802702fe0f7c2ba8ded1aa234545e78dc91b9a374c0528035201e080c41ec5b11b8636fc2f8858d1386180c41e45b190621042101ccf71b72016414080270b620a3c148828d1b7e371c6e0817f00da080c7fc91108b63007c0c385b0925f0fbc6e94509803e061c0608cf71b72009c5f18be1030205e46e88dbb0a1203c4497502d983636fa812c0bf041524be3cc83de840744f4497820283fb0c1c0fe435386a6374a811cdcb0aea29da7fcd00f1b993e2e2bd8dd299ef061c09247998b0e163c31b428185021e646ea827f1ff11be62c286f88f330a0413b802519ed0a0613b801f004a061c6df828904f60a046ea8dc31b821e6411f82b30bc51e666df828908ba3752392c57b05121a8437387251f15174e01281871d3a15d42e982071b7d174e2e98021030e1e64036806f1b82372c14684550b611e66144844d201e06c43cc45d3804206040bf8dd11b8e116c40941878ba635440c383e12045174e0c38dcd017a0fb41f285d2830f37340c3844b03163742811c0bd015e0f5c529c01d00c9061e6e6900f030e408c6df817714a606140c48d511b76371c035828722f9403e066900e830f403c2ba8177017a40940c383d9195e0ddc6e58dc900de40b2812d0231b7e0a1c0c48dc6830f15d40c3817707ea372401a89c300de4092816c03513853db61838f6ca057009c0905027a0a60912812ca771b95408e0bb8ded030a062c0c48d511b7637446e3806b1b8a084c1078dd31b8636f4065827d0066373480ec3ef2039407e065900ea03b112c4e1500f9bda35420c3c1871a2940262268dcc9ff3370c60dc2131b89174e6e78bcf1b910d4e34580c119d20a6c1488dc11b7e370c03681b706a6032c2e98c1a9f170a2422385d69ecb03344e14e4588ba0f7a6f7c45d0bc137b652982171b89294e6e980d71b7e294c7228dcf0d460fe47b290691a7a370400e802d1b7a37b40db8dee9e4b17c450d4e459b9a3cbc529868b01ae11747b28dc11c8a0304205818b1b7212b46e84e4594a636fc6e982931b86033c2f88f25036e0a046e48dbd1bda00fc1248f291c8a075a6f7c6ef0aea391c36f86d71b8a075c10f8dee94a7294c797c04701ae44ba529cdd31b7e37546e48f2f1f16373c1f38f2514a53e2e6ea8f2f1b92374c6df8f8314a60f8c6e64f8381ae3dc61fc8d3c9e5f374c2f68f2e94a736f46f68a529ed30f841f483d906ee37227b2c45d01ae01d414c80c10816062c6dc8dd1095a373c1fc9069003a1f121a9c68b0af60d4c6ea4f63852a3704036828f1b860a746ea805904ee033c22685ef1065223e2f790408dbb1b7402f428380da0a0c88840a5814a02a4224844b089a372c6e88dd500ee29dc498888f1b8534de0c0817d1a6e36e27a1c0331e67033402f4f2f9b86087c6e24f2984920aa21c2c4570709393e0368e4e9e3f142c83945d38af6391c37387250ba616cc78f8dca8ba717b42bd827b0ba53a5e13d805b0f3242fc0d881b7048e3a5c6e04f25843a371278fd0731e4a3c7c6e34f25830605ec6e8850b1b753c7e0bb8f1f1b7605e40928db89e3f142c6e8818101d636e278ccdcd0aea09ec418917d089a112c6ea888f1ba120c6001800d1061223e2ba818b08b616346df8dd304f61a2c78c80c11b9a035c6a883ef1e36372c44786a89e3701bc224917c911f035c22d815b111e0ff278ccdd30b1a36fc13d85750532370403681b71c8e1e6437387391e32373422486a91b953c660c5845b07c214c429a8dcd0be211242398dcb1e2f108c37b488f8fe20de40c5845717c62f844478d151aa20fdc1eb488f8246223c07685889d3b048c6dc4ddd841e371269bccd91b7529fe2e182bf1a6d28f65548a8306762912496ca3d154a0cec53f49239266248c19d892c9bb3177c1154947928e09341248ddc928f37641258e9c89bb13744a34f159a5e3a0a786cf0d1d0e10a46e64f0d885610946e54ef79dee3c5413e8f189def09e41418f248fa703343e98a1a9c23014c1e5411980920462632c04d0c8619141bc8c649437109450d4cef9c2209ca355c6ab08d930760268c1c850b0a146774ef5866a063c1974eef81fe03f44634ed1944629cc19d8a9a9d7703ec8504eb981b23ac602380649d5b006c01483c89d3f0b1c1154e73821a0c2a72cc4670a7d1c9e15287269c3b171470e4e5383da073a70ec3bb0885384600b80211c391f0627084a48d171a2c3e0902f1c211a2e3458e109c6f02dc05a835900f5389663b81fe9c2338444584e1d857e07e2708c0b900460f7c8448e1123393866126824b1cb1384605c802311620f5c1cc83de9043008c00b88209c17)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x408419742d787860f24026844083ab2e445cb85cf172903e60d9805b049e00e403486df071a435436b86810156075416b80f920bd229660386049143131425f84c915891c8e39189471bb5226e06d81ac911f35fc5454875823e0c4241ec11f0a1120c60a79114905f047c76348138536082a0c7c18f06ad1b2e09c833b21461b2c55b480d89c641423c1c0fb2329193e32786391149158e0e987830e0e32842b1480380b2015c09844c395da130c56a47fb8b42167c57647d3905e2b241c98af48e9b36942138da28e671fd4767472580a222041e4472380f2251c74d824f1d511bbe54583d68dd7006c01281128dcf02c453246dd804a00a48d78c5507911b264cb86c5931e0e5c4c846b785f2340a353c3992251175e21584291fb9175619d8a8e8ba70a1c7b2404b809e012c0ba42778dd6200c19741f3988207cc13b45d181ca05622d8c0e5030a05622cec0d30133012404c4539955e0bf2297c2e10241142607d812f164a1c6a27fc11f146902860508b7b09fe168c2ce8b7889ff2dec27f8b82826f119409b44ff8aba2dec27f44558052090a228cc410add07c608481f08583170c16044118ade18cc17f43bd877a12a21dcc551077110362e4827483e307c4006435386a603f407f88c286a7239407d89b6852b01dc22b8d46814b029470d8dff0492384a147cebd1cee049c6c74289830a27ba096c52f0512390c0968d64851304ac0948d60850b0b840818c7285030ebc25542778b8e15c20c3c7fb005504fe2e485388247112c0c18776823b0a7c6a740b787f61922054c04314e9002622580c9084e13ec09f86c90d8a0474353840d0012020a052c0a51ed6093479540a5849e092c79040a195ae21d456c8ae8800702a406d8dc3000609e46e0827f1baa09ec8188dbe800702a400180a51a25003616e82fe8007000c0548dc506d21eaa001c0a90006036c6e140038152030c6f68d5100ae33dc6dc8dc702fe000c3bb86970166048c6e4800d1b7e0c1c20885750fb1003667b8db91b8e05fc6f68d5100ae02a406180030eee1a5c0918dc9001a00b40198dbd037202a405680a10b61003667b8db91b8e05fc6f68d5100ae02a406180030eee1a5c05b8d128007371c67b8db9014201b4037800d1b82372c0018dbd037627246e481230d2e43ac0fe8ddd1b7d048e0548ded1aa208cc6894003854637b40e682250152344c6f68d5100da370400180c3204215d46e985f107de017c34b87330b1a175c6ea40b79bda354405480c3125e017a054c0b70152116c69b8dd0815337b46a880b719ee36e40bf8dc70152061c0bc8dbb00e606046e88a2506a502de6e680a9051202dc6df827b1bda354480f81231b9200d41f289c3106201bc81141238502370403a80a9051202dc6df827b1bda354480f8057030e0ddc091911100de372c22a80c10532375413b857510620f843544277816e36fc7c5889a824709dc1eb82771b9a02a414480b71b7e407c22e84551baa372c2f7806f07b615d40918e971b8d0a066e680a9051202dc6df827b1bda354480f805700da393c78391110aea1c8c34d82331b920ddc13b8caf0dde372c6ea85b30bde175213bcded1aa2373434d82331b920fd41404233806a0f94799412381520a2405b8dbf04f6407c05081870dce1042054cded1aa233dc68a80a91ba2112c6e640a98fe237246e68ded1aa202a414480b71b7e11241f28dcb051e29da05bc0b70a120a746ea82891b9a0a6c6e382951b8209dc80f8ded1aa2374c1f78233041236f46578284816f142414e8dd5051237342f7844d052a3704036829b1b8e09dc05b901f1bda3544050818707c208cc6de81b91ba617446e884510aea048c6dc817f1ec517466f68d5100ae02840c1901d0eee00b43a6880c846701b402b8033049206d402f86970d3a44e4344823322aa174c153833f0ba21dda142c1b9051237b46a88509017e02dc0508dcb050a2f0c6e480530b630ddc01545099b9a0a2415181871ba61a2c06086b71bda35446e98289203e02840c3858d08b611546ea8dd11b96081c09185b10a11174e13c8f288b6306046dc446f806a0f943e942899b86374c81682890d16061c2bd846f1ba916be01986dc8513204c6ea868b1bda35440c385d31b7e0a2439285af018237047fc829100da391c6e3913d107a33dc6dc817f060e40242d8483d9bda35441f483f11b92373c3f89009114237422e9c83d102637543458187193e111c050845b07aa0f4c6e68dd1111e00b42e99064911f37b46a88dcd07de17ac8078f330d3a1a7c37d87390b5611c432d85350a6e13c46e7483da05a204c6ea81870e4a16bc6e08ff91c8e43ac34b8ded1aa23da46f68d5100be00d467b8dc91a2a0ddc1fa83d88e4b0a246f68d511ff2116c22a8dcd1ba2372c2f583ef1e361c940be8183036e36ec6e38dc1065a08f40d98dbc90271a2c0c3846e901b00ac1bb837f1b92372c1f18a1a8dcf0c1c74e46b79b8617c480f845d08aa37546e5820b037207046de87bd1b8114261f7805700de09fc223888f138634bc016837720c9114660d845b1b860f7c1bb8dc9006a0dfc6e584511b9e0fb43e985f11ba511463f8892f1b9229dc01a8dcb1ba6306c6e185f10fa50a3e80f8f18850b061c4de8dc10d2e1ccc34580c1193e0a746e18dd50bda114414242818142061c0918d148407) (ReplayFast.packedGroup 6 0x31cc13741f783ee0ee2843c23903952e7e5cf902883df07bc1dc4b658b8a2d922caca390b2a29025cfc239173d362675b812b1b11420e1d7844498c33184197507fa04209ba4c9c1531326144c31a88a29327054c28a4151804e00644c991a1046e054406045a78df6169a83ec31320ed1f962e083a3087a1f948394e0d801e0b220aac1551c1941e616385df845608a42ef829b06dd41de0868dff05fa2a561db83a50ea929ae54a833b14d5417683a81eb03ba417283ac2fb060204243aa505d8ece1d5417e4f6fa20e062448c835892d325a47b7483388a620ca0c7c2dd0d5a41740c78792a0bb0b743568bf9065d416e05d823f08613c2e16f8f0a88630d342184cc38b8629fc0f282bf2042330c13a48c1821a230474e90750949413e1d682df1f4141263cb822aa08f14645a94191832214c26e9c1ed1ba52c261c88b08a0831fa4006503f81620824280503b91061642818c0b3059940be1498228a05b0eac8a4502389be044a80fc55106ee45ba80ecd0311da15ba809c0e911d933062b78631094510462b784110aa615547d04b65877633045b2500f8ce63c1a76cc6731db119261d286488c0f181c2b2411b8902046a54cc8ed15320ff23e8c0af0fa140263228671090218da7fdc23904dd03562e080d49f43043c7d04ff98a62064428a4b1d963a1292452c8a50a853f7602991ac9f4b0afc6e74f73845e3dca7d0c10700553e2e63b82dd16260c4c3c98153034a28ba7b5c2dd16260c4c0f5879310923da607281129ecb0b741898cc894a329445764f6397b635460c490b5035134ae7398d508ff7043473987fa94a328342658d2a93ef193c57647fb9aa21292327ca0d0c9e2b743fd8aea8bab3d0c4fb8f430baa29427a1ca6106762832710d05304852ace5598dca9c3f2b6400a4d5f898a20f25e9cbd304d9357681484a481eb03d41de802a90db0ac443644298852357421384251c3d35767d9842b1c411d363a68d5f084a10ac6ae44299c463eec2148fb49e5723dc0ba4877821a3a7425584a500a621da330c6550cc13ca685b8a649e4b0cec5ebcbd714c93c8683e840c973f081c5cf4f1d844e3c6c1114eb9844e3ae41114f1b81b201926bfcd7f0ddd3c6631a86ee9e171bac17f45b5858a16d2783ce41014d3bee3ea9085223a073420682a321253bbe5748abf05de3bbc5694ef3932e0ca2777c4671ff93b663238a549d9f191c81a4adb8b920254139499da00a3fec27d8f0a85df2b2c1778ada837b3b4c0de899c9d5f426c29f4eab830a05b40d3411980e2046401590291d530ea42514ea78b3a05cc088811501d21c523b3c1090ecd356e012823911ed1d363a68d5a8b4b15342d24e979d2e0bf2709ce1305fd38660868e189d3b043474b8c2e95eb171457a4e9b9d2e0bfa330c11f05a2198274bc6350949393e08684a89c9b2c8c2718eae9c3712dc6524e19985e384e31a84a8936b171c555472f821a12aa206c09508190d8e39783628ff326d475f47598eb21fe26ffc10d1bf712a431a82fc9bdb170c84045f38b9e17ca6f0c5470b2615822a7c0510a9d299e31d90d094bb07547fa4a5994ce29642338a5c94cf118c2348a669bbf0ec48a44c0f8c4e13946074ddd9fea3f8c2d98f7e9bb717ac2f88fa48a1b01cc28646c98d9226cc1c889a49bb32cb46a04dd587ee16f21e2c3c9078a374e2e28e089ba318ec31e8b369b9f170c3024dcd89c212aa6e5d02909512ac6338863709131224243802a8feb292c558833b15111cce3fa87331bc210ac76c4dc98b9211126e3c44d0bde11c26e2c0db06d60b326e1c18b0a8535ee6bd8d889b83116420d48d5819e0f8c792485980ea21623d3c06b0f4d234e46a88d29b7f3c746fd824b1e4d36f602c805b1d4d2ebe0218bae9b7712fc2658a209b7338640014d65a02617b47d04d6197222e5c2c98b869a27259c4b8859312c10356302844101aa351a4bdc5c71a2625ec4294d518c6a120c24287e9185d353e31486330b21351e2208efb08792ca62cb8547165134de2708819095626c6242811093230734427481190223932077c99101de26c24c8c4db09a2264263dc89521f6445a307c60f18f534be038826c9a27344c2b54d159dde23a407d89ba9a2731040fa857299bb076c0f3802a91ab337446a41c5838a0b9c3cc4cf787c2017a63ccc791c99239e47380fd01f626e2443c88713151e3e7ae878f1efd337619d88d0993f18a4310862f0c6a409a639c6330c5218bc31a90531bd62d342c84c1b8caa293a603d19f210d07f614381fc9587031c5614303889a0c0a194c55d0651029e2ae80a684ab138412a400582f600125f6c3ef1e85272e2e489ca967f116c0ad4b3196622cfa062c02f018916760b9859c8b6305b42d84be38ce225da426c63d10992f862268bec897b0b7425e47b780321eda5bdc6a908812de66ec8228964b034c779404d809a0de421b83c68103031c66e80809067060c4194af5876210f256cc5c315552b5e19d8a649593265c00a487390e6189c852476b8a32201c3b5877b098a14ea325c64b22492a9e3ec83fc95471704873413b831604ea53ac4d10a75299616c830e9437172455549c387122a8a4dec6570aa23824755916e932f172443c498f8c86377a4aac4770c7a25524a3c4e3199511460ef8450925f18ec84a46818b8e0aec881438d9026)) (q (ReplayFast.packedGroup 6 0xeaa397cedb1a1235aa1d5c1e30e5e23041898abf0756355c3eb4abf957e1cbc0f188c106260ef4569c0530f610ef6739810d07792afe0f188c106260c040818abf1aae315255fc72f0626427c0f18e9d0f61230639781e3157e2304189909f15bd2afe3fd83c2940f02fc12081ca8e5f078c397860b140a2942327ca050c9e3bba502cda7140a0f8c1f28db2940b36bc1f4901093b32ba455f846715a525260f181a309e11b7680690190b663e120f1c31303c510c636e86730c8e414c62884310ba11b7616e911520b617421dccedd07ca3b5a0f1c3b903c6035c7b94523a13a414431484a105f908862338a0683c70ee411081e305f60c04712862f05be043c84088d70a460ea48278e9f0b9516c621f90f88a470ee40f182fb0c5e4204180810f0c66088411582c70ade43da0f1c3b90442078c7128bdb058e421c3338229058e2f6c0ee864710263dbc16e852282731ccc46f8a6912822bf411781391d25148e40986f90c050d862148b1683c708841dc852300a638940f182211c4a0ee429180530b6207741b088d70b960de4840801106d6199a2d8c4a105fa3894317875513b22bbc84045238772088429184a31c4a421a291c22112920ee46fd810f09c607b40ee85b10142433429190f7210116c61dc89491bf6043c0f6849d044216c411486a9205a38fc84045b183ba1b7417b820d04120dbc0ce8f1106b2327c2d846dd847e090c05880bb017e1b724a4c2210772252417d86ad06020b7c0ff810f11ae0ddc4a482fb077218d42518a0509e143e62148a14a1ef1aa48164949877207ac0ee894910720ddc46b49498772252441c90870945130e26484c283c7078c1d688d6844308841dc494989e225241dc50e78992439a46bc75511ad43b67a9812b1d4513365808b1b168e13345b943b9a1da0ee41899003a2520c021dcd0ed07720c4c74f4da7a0063ff41f78da6940b0c5450250ef80a20f22876ccff062607941dc8bdb058e3dac114829b21e1240601483d688272d0c1c88b1687730ee42098b4512aa24021dccbdf0771439e8018db307ca4042871c027003a044a86dca3f0601435e16e800d222a01447b450d1816202ec0d450cf95a2146456a50cd845242d6409836ea16735441b750498b3616845be502d8b9644cc21f501385f212a420486270c620f6c6cac20f22dd362e8098d9507de0f8c6c54d959b2a0f947dc4fa3972e16845c34f739a7a0194087830093b312841dec3a913b10d8684384a3094a0ea408383bd06c13afe0d980f918cd35966b2901b1f4617bc8084a8195c22baa4a4c94909c62ae24b2d02d16e925268448f6491af3e8417e4867950225921dcc3b9096e2ae430543b99292235c18983b9129213bc79590491a923afc43385a11597047c51d486790ce288608f8a2090cf047c467886714750ee64a484ef06263cac5a3890301fa39e437583b91ed625c454482431ee529b608f8a4492930c54844909d0c520bec17e81eb0226009c1ed486781fa219a459ca6d045e2522433c3951166219a46bc8d712aa2b2a856c11f146541f6117894ea0ef118c58d502d8a322d826e5c0bf225906be17d82fd009e06ba0fbc3b503ee094c17c8dca897312e45a24f2b83aa3caa809cfc31b1e0fa47da4f65a0d60f72762cf650601184631e86e50ea60e542b086110dd93ace7628ebd0bde3aca7fdc86b1b8642b24c0cffb1301372e0f18dca9ff707d46e54cef8b8601d40388cef04e13f2e0598aa699bb0b8c11c83351dea1742620c029057e33742e18ffa93b30ef417e49c382160414620428581ee43ba09fce07108a04fa0f9c94503d2171c4ec826e83e30a140f8800d138607ca2f9c4690be53cae2ee8fca9c9f370c0d3497b82da1442296c5bf0a59237636a8ee08edf16fc46e876e90832104142897a9c3f34ac72743c183da0f026e8c121024a03b40a24dc78702128a1dec6350779054600f81509b8b39cc83e464f8cb6193a66bc6731c3d324e0678dc69837193460d4c738c4231ca0bec02102f92d6e1f08b5a98ab154c62a43c1878239cc66b4a2f9ce641da460ce73118125b624f90128c730a446e245538aa640b2290c6391ba10106020911284e719dc13a852104e5010600c815d0ce619c402080431e55174e31f896c89ef00cc2e9405b80b613da3d1c02f0f4502de02380b68dbb31dc517417d80361b72004c17d00112d6e1f78c9281a7034c5ad41f3908207ca2d2c6510b491f5e3eb9074a0930c4c2a881ed0e0215147b2c051147d3526207812105c20bf264fc2dd2166191c6a443b99eca0aec1898cc903ca191c1dc90b484430c4c41a810f1eca0aec1108deb20910f0673983c0857b172404682bc921f3bd4487483795b610341588244844333240f282210f2e019441b80b1193d431602883caa09307948248836a16b08ac6398bb7106d22962e088271149428e6ed881894c70e541c98a629f17024402a486f90de088a6a4c8791f1635242e550a183ba07ac17c8d5ca13f07ac02883008f7f18d43df83bca1373e843f48300877b0b7c7d083bd0ea9423659684ed1f91421e1898635090a120c1b04ddb876e0e947d090290f8135966ed8d64a0f7081c84343b98b920ee270ccb4514e62a6c734895099af043470c907b0951214e31982df05c2214c380426584ca335a1dcc3130c8e079415d8f651992) (ReplayFast.packedGroup 6 0x3b140e8825317be17743ff81d50c163fc23dbc36121c61a1c87790510f6d203e7ef8f7b0b663fc23dbca5107d61a1e343800b1bfa158657983dc8a8b24b451e85451736151c2b08b29072a298c507833b15211d563ff86cf83aa3ec2343c4ef06c30d8466488350c6a043c34387c309451a1e1b0883501ee3324170862f0c6a002c35984e309422bcc4e385410a223b3c2ce8bdf083a16c6214868711bd0d861b0800b20a22f7c1a88a510ffe13247d543618d66002c1a884e306c20bf4170812117be1ffc46843618d66138c0058107093a128420786e7138e150485d851104822f7c35485b1087e1b3c1b046cb965a35945cb46b3801606aa343ca69142a2bf43658a928c9702fc818455b8c8e2afc3cb80d901622ae22a2ca3d0b2e24b228dc63b224d0c563db8120815f02ec05782cc82b305644d7431399b245cc198423d8b26259a0d7c83f20c62c3c6698397167504e6584896480170c4c005910703120b1c11e8603053e0c540ee8dcf034620e41ac88531ed5002e189823d034a078c323800b0a8a20d418082fd107207ac31787550346025c48883a306fe10fa005c23d034608f432581dd1072214c0f28f6b03c6002c1fb823d0626192c005821b06de06241ac91531072372c0f281dd0d66214c0f681e30cde07ac08980e901ca009c85d82f7035e073432383f917be04e428a8eed0a2e146c3438dbb1696203c482451b968e292c4078902827303948398b95087e04e451084bf01ee146a005c64b047a077441c885303ca3dac32581eb047a077441c8853022603940f2831305ee002c1b786b303123c4414d82288017192c0f5823d03ba20e442981ed062628140f1866f0cb2044c3238bdf0ab617740ea800b09bd281611e81e310720ad40d2819d07a60302429c1e31bb6421c40c464b847a078c189864716261ab431a862f0c5218cc16f8e372146068c81180610c960c4c11546cf823e04e2325c313047a1ab471b81e30c8e2c4c319863505be428c314862f0346408c03082b5034a067406083d3140908f6189885303ca08f44248e250c960b1c8838b071ec5192e0f18313047a0bf4314909d10a6079471281eb0eaa21246a4864b1b960f4442386cf145e13b45968b551aca1b765ef8b968d9f192c189823d10923542325c313047a35240f182fd0c52427442981e51c4a07ac3aa884903da07743678a2f07a213b45aa82430bba192c05f82a104222a9a325c5dd165a13b410587f91aca290451c864b14951b3e189823d1a92078c17e8629213a0b8442981e51c4a07ac3aa86351092077486886dd07a2082c4e3813b094a144459687f90d9d2d5610d812c8dbb0c4c11e885303ca078c17e8629213a389431a84ed152a12a228dcb95163e2d2c28d8b86886314a436e423d90a607941898e25047a0b1c8838431002a2c1e0cf8dcb023a180a562cbdf15bd08f642981e50862005411e47dd975611fa11ec3130862214c0f28e2503ba1d9c3ee823d05ee191c5628ccb0cb20dbc6e588470cfe2a2a562c31310a607743ee823d03c60fe486648d78b9e2df23eec8530862079400a8853107210c43ee88d7090e06640b6847f88fe144246bc1e30862371418987ef10a62cb427681e50a522f7c4258adf0f163e12218c85303d610c408980e5047a0bdc0f283130f2642ca36ecadf1f8d1a1e44c8d64886320e442981dd0626078c843810721360e942518687020e20e442981dd0626426c0f19087047a0bdc0f284e50cb210c480483870276143a218c65905ee10c48594687820e20e442981dd06262b1211ec85303c608f441c87dd058a0ad40cc83cf018108f64298839160e1fa4072823d06d63e1a11ecb07062608f43f7906b07bd08f6429823d10722c1c3f4831303ba07ac46b82c5056a086c32384ed165a1a1c44c86dd01ca03a428a829516a91b7659684ed20e614a45ef8b9515be1b72584cb09175e164c8234baf8a322d5a584cb6f0b262da2583c853043620e417b81eb03c6191c0138113210e2c1c6658088960f214c0f580270226078c2728839210e191c17b821b01130f4453b83830cb2022431b485386261ab417d82df10a60b1c5ed82231ede204a56fcb770a322d8a429c1e310a6371418982fb15be191c180862f0c5218cc16f8839175e0f4484e84ed165a2f7c7954a018bba2802429c3131072078c56f806105f60c0451f8a950c6a214c2514a01a03642f40ea485383c60c4c17d8629213a20e456f83010c8e18bc31982df175e0f444298a0115df2f7c6b04a0183c60c4c17d8adf0c8e0c0431786290c660b7c41c8baf07a2427425b85dd217a280256fc3130456078c1898839056a2b7c83a83d114092b7e0f1831305f618a484e8adf1d8a13b41fe4adf86260ad450282fb05be0b8441c8ac583c60f4484d4abf9a7a019402183009573409c1364a0b8f620faa468cd7b1d6d1e263c48ac48cd32c2459a466796660e445834089802219a4333820d01111b3e4fa88d1145a1b3c5114a0183aa3f42110ca0b04422802502c2fb044e0b7c10549498942254a460c4fb1b590fae8738a0507e20f9c1f58da48fb719c43ed43b9877235ba327c3c30c9d1f5e7868f151d01148e01383c8875733fc80141e387560c4c0f18cff06010eae89481e2862b1ab41ac41e383c6068c0f187d7062a0eac27585231bfd1f5e4a483ab9572))) (q (q (ReplayFast.packedGroup 6 0x3dda110ca93142a25047348b16832302240ab800b17be28bc3ff9051213a12dc314883f05f9055e0a48157199229fc6398cc282af02240a483770052090c0058bdf06a237fc29690c914a21ffc5c38b2d09d23f547bd8395097105260c8800b0112055c110855302920e241de83a3056e134c20b8a81099a16842cb8b8e856f28f449683830b2e17520a4c19102ae02242a982210016104c2ad8149056e105e2378b84856f002c0c88157011200a420f855306a237fc22a8413083208842ad81490dca1d4c5ef81d50eb60e041e78425039a105c15b9050882f37746698b8a8293154c1a88ff50aca105c24385150a1e05241e785308acb04e42948ff28ab7002c1a885530ab62e142378fb08ab737fc014841f08aa002c1a8855b1502168c1ca8fd91eee165c2d088671711156e00584d386a23ec2209c0891bfe055c2a98221001628f44968ed10a8e18ec32884bf08ee3034209903c82b71b1c0ad44cd9502168c450861089732d0c83e8a7088df235c5c0441f83ca20da1c1c92d0c76316c51e422187a2055c6e9808900162f7c1a88dfd14a21ffc1bb8dff165a13a45cb8b870b423fba0d7c5ed172d055e014800b06a20ddc1c18701099a088420f815703ca109441c415780520ddc1c18701099a0884005808903221d6c1e7841f1bfe0e041a882430832055c5c28b69161a119c0d782b707fa241c7e985d71c5d06be6ee895f191d055e005835107060ddc3808029099a088404481910eb60f3c20f8dff048610645ef8381004e06bc0ab8425039a0adc335862905fa048407b846f0972181c1cb87d5211e134c2c98b1489a733445ba446f901e3b1c5c9859322550ade1fc82b70a62143c09c8fe11fce3fcc6cf8fd70bd611ba212c4d305f506be0058bdf1bfe1d6c1a88fd91fc63fd40ea86e50ea61094335862905f607340d7442587f2080c7f481cd084a2c3a20fc089001637fc76884bf083d134e314820307f219aa20fca3d0ca237fc7688477125a1d1c40b841381ee236a110c4cd07060ddc38080891bfe002c1a8875b00220e0401481910826088466481e509a508861a882430832156c540841f0cea3f6c7f58add0a2a1c743c48221026a2adc52c455b8ab615948248b848acb16842cb8b110fa62db42318fd28ab73f647fa8ddd0cce23842d144138016104a266c377011237fc005835107a22f7c2ad8a51165a13a4266455b87a219b2266c7ff099a3f9225cd0610aca34c42a384b916d5125676884bf092914860588b78883f0d44540841f1fd63f6c7c08acd15ba23842128a5b1269134e314855b0405107e2ea835115022b3456e8e0b1fb60e5c55d41578ffe1484269815683230224005819105b3467482e419181121d6c22e80290dc6107c0c89051213a18a432b82fd001e179c054902e832300a45a68a7f00162f7c1c083510ffe064416c441f80521b8c044841f08ba214c1e8904b04520fe4828485388ba0f74336c3771bfe13ac336441f81120ddc6ff83810eb6002c1a88bdf0bba1ffc1e88191083d1d6e03b837f20b9181e33a871d0eb50646287851508be064224ac92d1da228f423b85470c0e125241fc0f70e8d0cee53d8aa1067628d241ac0b1016617923e3cbdf15691ede1a887b71f2e38c41258f7a859b0a4c16647b786a2248c7ef8fe51c62109c4a1478188321f3c8988c0d0eb7386451144198c7610623a3cc0d1da1197600e802900ee2ac420e45b1914614c22d1cb491d922d1224cc0a114b9107e2748b2d0a522b7c7f64325925a1ffc768841f0b460e5424c875b0eba1d4c3e38c450cb9063e0c78325166d15165ef878a89a72f7c31d87d50f022e545a58aef10ca2c7a20fc7ff09a63b4220cc63d198a22cc59942038456080c11344138a8a17521c7cbdf17210b6656f85290f163df20abca7d14762dfc16c815686c33f547bd8413031e22cc192c391072a2c2a0c7c393072a2bda0abca7d064a258205acb0113b1022604480b505ba0d8435640b5831e1acc044866f016a0794762883521b601246e4806121c603dc664863500160d445ef87ff081e1edc57985411756144420c85b0816b02d4044815703da063c04486b3016a055c0058351062a2f7c3ff838f0f6e018c727438f97be12dc1c741578016191c18082fb1d8a436c07b86350c5e0b840248a5517be1bdc0ab85b0816b002c0448747039a07b405a852117be0e3c248841f1a4e0d121c7cb4b12aa241205ac52111a624b43ff84cb071e02d241ccbdf0d9f177436747b79b123eaa3a3c00b031e022486d80610dce4134115436183d621247b481e50f2502d684889550e2629bc54b8ad7143d02260c7836103ba07ac3598747016a138474b800b0112018c0d34747a052428a044c66f05ee37c404446879efe3e6c1258e328113191c7d0902901110d860c782fb06c21d1c3458a948a5f0afc53f8deb04450d860c784e10d65063e1d5818e83a3047c525418f831e4144359818f03a20b7442486ad03d633242718360831f074416e88490d5a07ac664818f06c3044c0728792831f074435681eb18ee0774814818f10923e841bb84a2831f063c27742b7817602bc5bc418f83a20b7435681dd1992002c1b0818f056e08a481f838c86c3074435681ed13ee074442484a11b1507460058df103a20bf4343852f02590746343836100160d443db8a0903da) (ReplayFast.packedGroup 6 0x40e00580f500460c5c04482dd17be2bb40ea85dd0142040c8038109140204940068e9103ca1e4c09bccd9024e3b9a092c4a105b104261f6901682072f7c0ea85dd07ca405a07ac0a900460c5c07a821f043a085c0818bdf02120bfc0d086290c66019400e916e82131e5c021810d00ca2eb435487b10c1613bc21f8d6515d22c6c3478b468207002c01180f5043a085c08182ff1a9e247c5d681a6820744a407ac023020604dc07a81e502120c2c00682ff0c5218cc63987c3003a023c6fa916e81eb04dc0818023062e002c32381090616096c6958bdf056e0d4452887ff0afa0af40ee81eb0432083c179891110960c2c1d48187028a049407a857d0aea1624354889f1f46099215ec57d0c8e0bfc3df8910856f096c084813707b202a212dc1030016008c18b825b17be1ffc1a88a5109de182c1c14109826e040c08681090f61096e5ef8023062e052630580a7170d04de01183170206387c1d541038016008c18b8bdf15da02a40a482b703ca040c09b84131d3504de0f2800b021e12841bb83c7057a393a081c149056e0794709802305ea103c5ef83170016191c1f5849d0d5204dc1a887ff002216243cc822502063e8c6ee8b9482070a8c354825b17663e8c081413782920adc0f28e1307d6127401182f50016191c3398799044a0ac4487825d2101040e1f584b70772074408f89fd026e040a15bc0a902922f7c011831700160c9415b83d906a21ffc2be83bd08272bcc5e743d9801619cc16e800d077a07745e78169817e055c0b442b780460c5c005864705f20bd40878107093e0ddc1b083510ffe0adc2be88831f421e6450383d686c30ddc00586470ce631dc1b0879911060f5c0e5823b20620892192c00b02920c942048af307ad0c960a4800b00460c5c5ef8aed0d520c941a8801120260fac32382f5021e12741ec43258292008c809800d02920c9424e810f00460be416e86730c8e0f663cc822521ee19ea1eac20704490f3e39181271aa505261e78023062e2f7c277800b00460c5c4fb814906a20e0c26a8b4a879f008c18b83cf001a07ac4fb84ef14150f3e01182d9062e0eae1d589f6877b191c25286270c6a42ac37743ab89de0faa1d3c91f02b10c5608f8a4e8153008c18b80a909e202842618a008153008c18b800b0152087c10e82170d660c546178e1f1ce6011c3e14315862a0bfc6a7891f15090c56021806509e62f7c5d686ca8153008c18b80a9062a1aca132cddd04c90e0e7f28d9d07de3fba1b0cc771f424102192c02318ee428416e87a10016191c19240a980460c5c005836106a229445ef8b870ffe2e5c2d080a886c3008c18b8b2d09e6193c0058647159206aa192c673094632c43138159017a3c6218ac4f10ff50c0612c85fc85fb2f7c3ff42fb9bd23dfa17bc06307f6393a170c3fb04050b7e5ef897317be2e545468ab51cd2293a044c5dd17be0d4404442d9a1c643ba15bcbdf11610996343878e8293234c76880fd0649040e50a888b13f102e653e822f12c102a62798b2d1fdd02263ff84988047191c04480230152451425e40a98016191c0118bdf06a202a405c8a550c4642743ff857d0436200205cc0a903da07940a48089062a212c0f5800b06a22f7c05c866f145e1ffc15b826502060bf48da82e111ee2344108821b05b2150c28587b71b7612444b4881485b30d443ff83f911a1040e01180b9015207ac15b81490cde1964044800b0c8e2f7c3ff81dd06a2040c17b82df0436181433b82d885bf15f416cca8b20ca26a215bc0b906c2022205cc149011202a40f681e5062a212c00580b920a24274313862905fa0adc2a0897a856f002c0a48089015207b40f281eb10960c5415b80b9101a427431482fd0206099482881610756073407b82d907860d442a088f70d523ebc7d68429074e2b041f483ef1fa502e61a88bdf01710ade05481ed03ca022418a884b00160d445ef8dfd01731ffc05c810d1bfe21dc35188d08153002c1a880890292191c0118bdf06020bec36086350c5e18a416f8e4114aa209484e8e210ffe02e41b08e0d04060adc054816d06fe1452054cbdf06a21ffc05c819b01510ade15b808881530f3c05485f486c30f4415b40b987862944277860b06c1008e01182dd1092022400585cd0291008e011814900160d445ef85dd017219bc3aa40b981120e0c82e80b900460f621c1c00b17be05241c1866f0ffe0d4401186ce87070e0c29c83831412002c1a88023011203dc08683ab077a332417d81cd05b215f449285cb0eb60ddc29543bd955e0e0a1d3cd991ace35cc6cd8d5901c200221c1c0230bba002c5ef83510ea90b66768892d0baa0e5424a426584ca026c483852080470524044800b00460b742e688488047022415b808900460bf40868cc905f6304c18a800b06a237f4323838107a22f8c30584ef0f321fe411040238112008c15bc68b20b9008e17081211bfa008c1e8840909de0eac0964023803a008c0a4808905ee0f441ea8f1d041230da110cbdf149d0526044814905ba332400a41918fa619a20abc0bf21e50526044800b05b205240ab81e50a5d055e0a48157056e0224517800b03220884828909d096e18a417e80f706a200a41218780856f0e9c296422186ee0224005814902ae2f7c51781910052090c3f2835108322e1c5468b4b0f9e44c411083970a8a)) (q (ReplayFast.packedGroup 6 0xb8e476844485bf188c5d342dd8546200216cc3af10d620646e68385217610fa0eec4e103b90b264218110857b151c0e9851a857321845e942b7894a2c7455e84a285170084620423b8ab208ea0f8c01b03e109962418ea884b7303c85241c5801607120dfc00b037d0466024811884a30a2c419423b85c641ea0fbc0491d4d07c60108450816f0e9405b41ed830a3d9a0f5c65f0acd07961cb8393159907766588ffa839f0ae41a5836e8397116461b41bd89021f7463a418f8c62270c25441878c8624320b8c2bb0cfd036606c827482d32b542328b02828b44540a286b08097012c8da415f8caa1a4c0e441598caa194452141518bda09420a4c61715ad051e3398a1a826f116c55340ad815a0192092c3b5198104260c782ee820f18ec3dc40b981722dfa04fc4bf166d02662f585b6811336e472b40238afe2002006ca390b3228da005c00b00460034044831705f90226005800d06a20224011809f0b86026204fcbdf001600340118317151a293c79482de813342042be821f0c09003600680890ce637b2006c2dd18ee0224006809903da1dba04cc089001a0054323809f05ba19cc011831718563c1c25b809904ee02a622f85428133022400686470ce60054011831718563c1c25b8c770c06150c6e1845b0afd003604f800b001a0b7413b80bf017a05a422c845f039600940928f0a801b022404c82c9001600340d584e11c9d00360118089015203e400640a98132027c16e80890046002c17c86eb071a05a4054409f8ce602243238e410112027c00a8c77020e0f4c48c8c36820f0224005809f00460c5c7298bdf026e0be40a884090291027e0448fa5013e022416e86730016042408385db0bb2243c5fc80a903562aac43584e10bf6057c65882f70449041e00582dd0212027c044802305921acc1e986031c9e086427080a881f3086430140a9801a0b7463b8f0b222a05147b4857f020d027e04482dd18ee19cc32380a9013e079415f85c304ea00343cb8049044a162c37c8585173e408a04fc00b05ba022405485db121e17645ef802301f20c5c5fc823f001a073c0148ed90836027c49483150e662c7a054c0890c8e451404cc08905ba31dc339800b0d521acc76c8099155616fc0a389af015205642e8802500322aca054c2c30a4a02a20a3c0bd1202051204cc00b05ba026437381ca828b02ec11f8ef4815315fc301409985ba003478590e302d20f5a044c023062e2f7c5cb800b00460c5c5ef80990ffe0d4404481ed015217740ea8d1b030e171c0ee40a9813202240118317001625140c340998152026404481ed1082051204cc08901520f040f58bdf03da008c18b814703aa2e445ca8b4b15da1cac0b88973013208b481b8d1903e105c62cd8bdf169618f42604147811207b41e082dd00460c5c0058dd304a625148d78015222a05a4418814709de17d2054cc77011207b40b8825b00162f7c0118317172a07dc5c8854d011207b40ea800d05ba2d2c785863d071a430c054822d013105c60f58023062e2f7c5ca8a4f04762bb40ea8b910b36153432981bd12e6026411681710b71096e1da841083ef02240f6800d05ba31dc011800b128a07dc08480a8847702240f6800d05ba374c129894500a2254c1d687a1093e0f5c059806506c107ae005802317be0c5c55a408980460c5c5ef8b970112002c5ef8023062e07540f583510ffe1774615838f0b263fd20f5c00b00460c5c04481eb013208b45ef81d515de2e545c88b87149e153464b865302e31e6c3c285808133079400682dd0016243c19a80b105620c241368171013107ae5ef8b97185618ec5ef8aef172a2e444b98ab520da268a0eeca8d156a293c0c9d0910cea1ca438e835c82a300340f581dd05ba31dc00587e911c6052c4df40f999b226bc0c983308113002c011831717be02243ff8a8d156a2f5c527408981f207940448c7705ba003411d815107a21d9a0a8c0f903ca0b7411d800d18ee02240a883d11f4108ee2ac907a82a302241e880f903ca003407b802305ba19cc0058bdf062e191c0a882130b1e161c3cc902308ea415402482750b921bdc4c98b4b135e10bc0d58e1b0a85054604483d3004603e40f2800d0476018403181130d86054211dc08901f2079416e800d18ee08ec323822504ba21e211dc3351dea3da4436810681f3002c0118317030e008c07c82f30112002c63b879303960f443f4814b0dcd072e5fc890e830f2f7c4b98a8d172e2ad4527878b0e4d041e030822481f3002c5ef8023062e041c615863b0ffe03e2083c107028b002c09bc2dd0de60032083c00b01120b74084800d0152041c27081aa81531bac88a8f6900c2089473780a9065d04961618158820f022400582dd0212049463b800d020e043c09b862711060f447d081cb047605141fb84a2828b41341124137910640241d3903a824b003416e86eb21ae44547b4806107f9042610486b5121d03e607c8a4e82071f5c3a681270e6503e6848871314ca2a3207ac4cb068902a63d58a9c8113008c18b800b01ea02845ef85dd0112075416e80a9001a3a4410e81e50f2604dc6db40a9801603d4011831701120b7407c85cd015103e6011831701ea02840058bdf0bba02240ea82dd1a96040c6db8797043e087410b8e3d1f4e00347a08f610626010c0d980f91dce01940fe87ab0931) (q (ReplayFast.packedGroup 6 0x38e06f8510817b093c13f85ed0101013e21d83c2808b0454089804f0d59005e07180430ab500160028f508013045408880e90945001600280170f2e0fe40058f5303ee39840948008802f001400b8e610b3a42ec2e48ca9195619ea00bcd85024e002636a8ea2800b00147a686d5001202f400b8d85179e43b200bc00903163d5436a8ea3000a3d3435184ad1ea5002636a8ea3000a3d340048f5321da04a46c28e6107ee44a2004c0051e9a005c36a8ea300b2380c064854d195232ac2b38d85024e398402880451e96058c0d3889b1d5605842a08ef10cf63d54070844b001227c47a78f4506f20a3412e91a10481058e2a680051e9a1b5475185671b0a049c73084a102c6068c2b24163802e1b547518ca90a9a00147a685671b0a049c73080451e96016470180c9195606a40b0816d0cf63bc407087f11eaa112c4f88f45051a0974228404585220dac1ab4017800a3d34114854d07ee1402009c0c90d56020a002c00507c63d5a002ce03085600ec1c48005002601140b180771e9e10fc1b9839b0016123400f80171036045c07f8e6082c70a8c6c28057085600ec0648ca706a608cc45386990d3e1a6c29a90d50e72218c190846d02c2091c2f491010c7205dc7a58283133240e2022c0051b0a380c39a8558802700146c28f491c06151421586a50ea20c8444a8303048e092c78985391eb10016701842b0076001400b804500863c4c7308f570abe07640b18f49112a2c8435280131335058e215803b06a6058c39d83f90742123c7a941d99eae157c215803b0a9a14041a981630db21cec782856d0741058e21580c90d4a1d44431846b02c2058c29a82891de100162a680651c0610ac01d80c91eae001410d8f130abe07647ac85eb09661d4439d877f074216b426b83f91ea507667ab868b0a9a019400283531c06086c78982cd1de2157c005805d085600ec6548ca7195624c47aa844d0db21cec78283a1002612340ec80ff07f2398444c8a98889b10ac06486a50ea2218c2358163212214dc35c813286a711342258f5912623d52166c68b0a9a06141a98447089a21b42bf85b5059a3d621a9c1851eae157c215803b01920d4c2aa88630a6a1a9488086d90e7605b478283a11cc215b600980ff03b10d4e0c2800b071215340b081a90a6a34dc2358de70ea2398439d80fd074100167ab800b1c0610ac01d8389019215347a482230be2001477881850ada11b43a790d510c602140b08247049606a47a28d370376379c64883531cc115b6224844b1e9e3c7c7aa40058be21a2c21580c90a9a15b446a830308e611b47a78f590a6a111c225811d1eaa3d2c14a90d1053205840028f448adb10ac01d80c90ea21d3c39d90d510c602140b08163048e092c7308f45022a06ec246855d0741159e1fd80471e3a086c2804565801604522adc00b022d156634f80c481db03b4090455588562fc443144b3889a12ca2a6c0d701b608a22a2c69b018914e65fe8f448a6330ec61c867a8a5f42242ee452da1120b0433185dd02e114ae0ba822d1801149600589b2895f1034151896e891312243a1802a85c7164422e8be683c3195c277413f83c200a4013801d027d078600581e903c2009404a864304e612ba0f0c0950b8e11046fc8f470a4a105470383bb03c241941718adb1ab605d2292c5c70c86385c5e545238ce643848584521846e178228dc63f212913ce169913e89e318fc33a871d109e07346aa8a11054608b452444d58c7a19d2265cbdf11cd130e25088ec89370f841e085bd07b6009c090872e879f04dc2a1430d89aa0c3400584f0861b130c1e7800b09361a2c10781fb099627744c689871376262c329863d0f5e0c32265d02109960e3431982e50e6d132e10281c3121d130e26a849b0996002c261825b09e327744f3859313ad13a625f89ba874b18ec1d244d584260374301449b8426126c0058c9113ba002c269859713ad134e005899e8937002c4f389dd0b36267a1a2c34513a90f2624d83c88997002c32d831b079f2f7c2654383879e02261c18088899b006c57d44cb8632130e00589e8897b2f7c2d544b997be1bec2d544b38bd611b2253cbdf1495127e27a85288933028473d44959e6e3e3c1278e2888df2a1c25944598aa2195c6ca4455845e21fc18f41f58c4e422c3138b230d8e18d4316864509ca1bba056c017015907860fa81e10055114600a8240885f175c74c8e2e885336346c984fb1ae11096005831a883f005442541bb8376002c0fc44198c5615b21fec1d307f9105e1a880108827074c52b44119afe0f5a204c63f1bed0ff6005898487db138414043eb8d8e20d478185e487b3006429143c7a0de129a1e0c3dd07b602cc52943bda18e39b21dcc84b10dd0ede012801903f10eae0d18b2c8753171c2aa81e10ae10e9e53b85bd08790c4e2cd8312874b18f431f89b2870b21142204383800636e41278e64847b03ec45c41ed847a25c209dc13b03d9042e085854f09510d8608583b709510d761ca89a0868b27942c989da816b0f0c27480b4864b24f40e9899e86270c4c2f9431788ee194442643138e82169205ac109165a02d47fe42ff83ca383a05ac0b516e641dc574428b851600aa17bc04f03f101c603a807104e1079e03a8d2e811f023c0f38061076e042c02a42f58c9227b2179c71513620a02177c415087d) (ReplayFast.packedGroup 6 0x332c06880d70956332c703830b0332030422883d30f2e2cb44448bdf008501ee01b804701ae01941d1800d0502085c10a8021040e08240058ccb00f601cc286802b01520a24596814d035d02a666581a30152132c05a8e7880f700dc02380d700ca0e8c0068281042e085401082070412002c665807b034606741b784cb01da0d6434585c9231e445203dc215042e002c6658037001a011c06b806505020e8c1088021040e0824073807b024a132c0ba843709122cb40d7cccb069d049601b800d008e035c0328281042e332c1cd40e794060624206834306b10346265839a806f00840068215042e002c1088ccb0412081c01b80d10346039c5ef812481cf0c2c0734125920e2cb473c8869080903460688021040e003410b800b199603b4265868b01cd03b66128c270cf503461088bdf042a085c005800d00420824103803719960dbc06b818913de172c12980470d6a150c032854b024a239c0e080b5877a03d201bc03701a2079c07381a303e6332c1b7819f03122f7c15c83d3016903460f38ccb176e2f7c1b7826d01ce035c0c48861099627bc73680a9035e39f201bc1e7199639ec01b80e7099500de66581a301ce4232010c00d042a085c1088ccb06b64084076801b004a08140108037048e0c24136868106de0344592818902420ae4223827901ca07b213cce6d1cce3944721806d04f205e402c90c1019e39da0f6ce7b1f9204a47614021842e008201bcbdf066a40840068215042e002c1088ccb06b607b477c803705020ff473d8e6d1cce396c1248d1287fb03942028f351f1a09247ba40378f2e028401b849883db0cd4810800d042a085c005821103f6332c1ad890703da00dc07280218042441a01bc0a51c4e3e347ba8037122609e407d879c804303b41028021042a035c0c480c108ba180a0f6cb91011239ec29c89611226194c0f69107067214da19ac0ed1e5e07c20e0ce790f761012076c215042e42d2021c405008503a611e891281cf12ac0238d5c816f062c82b404389ba39e2006c0e7008603dc10a821700160844665840f01ae44a40fb80b708ea03a44b6811702223304241816d033203b40158207040a0704060833504da1174301800d07572f7c4b9400d84da05644bc8723014a0a5c00683fd1722125418f82d30aee1f2a05bc2170086084405b8a3f008a06640d18ccb0756332c23f834f97be10c205bc211042a039c076821701ae103c66580b717be0dbc0c4829b13de03040548603062a3acc5cb40b7a252085410b80d70946084407380ed02da066405b82050382030419a8dcb06dd070e5ef897081db01ec45a81e7069d039e021800b0386039c08b811122521a2c17a40df81be03b431b44159abe10520f5c1eb223d0c4618f871b122d0b2e6c18d810bde35f2145c0b101660b2c8a141d18016279a0afc3db07ba00a481241318b26165c575412d9276165c4b040e581ee002c14b80ff01f62f7c5c880e5025a164c565412d81ee002c14b80fb01fe2f7c0e880e5814203942a28b9100160a5c4bc854d0ca61b541458b830a8e04b445482d107c22dcc0af860d16be148c54484c505a2213c82c87eb1dd61ae4389851f0a3a04c418784f70621057e2548c7508ea057c5af428b972203942c9855516ce13141458c7506f22d42145c4c500160a5c05083af160a0a2c72c45558142039436a812d9b9a13840d1842507ee04b22a6ca3b1722164c525400d801a167c08f8594801b047c006454591f623d2072cbdf167901160728bab02da0112083c63b0cea041c3878ca0892f03fc24b453997be24820dac279036a344229bc2d10f4a1c6a295c6050cde0e64273821f079d002600484aa88db154423645278eba1b82291c4810fbe315c3488c710029142e408871a879319c4291437b86f60f2226bc179159d056632681588477076c11d41f1804a07c2250cbdf13c907162c781c4828b18d40a2448d80c63f2a1d4c3a91301121e3118ad888db195c80f856e88d711ec3c3444d8c7e3bea220c63f12c5105633e8b2e880b244c07f894e87fb24ac39183a1823e27ca1bccb2b13bd0db60e4898485cb174c0b5408d811a2482159c549020d0a2e82c877a84bf195c591423989ce332a0c3c5bf0c0a061c10c821b06aa20920e3c36d0849061e2df818682ab00940aa4023804608e2046c3fd1475008e01186710b82420403e850b0cf6188419a40238b8208e401186710a1619ec323807c8047170411c841500ea38b404685270045023604682390b8238b463f8415038e16c211cc5c10ce219ec2e084410c3e101404685c1231a351a046c5c1051608e44c982bf04be09d4137808d10b2180212fc2390b8219c433d882513960a2c159825f08810ace15f862119de1704138832f011a28942ff423985161704338850b082a0acc33d8621057e228c198833519d2023411c42b38516105403b82e511460acc400428b86f2443c3fe850f090e3644049828a87372cb473c42398b8209c413a8341047227221bcc00b00f90d4e20780df09510d1620780df1ba10cb650b846714990c868a683bb1c3a063a04bc445012e43f421e431d8aa22f3c2b542cd812a14ac56d41f9805200740fc4297863a0d12141c85510b9097656b90b71cd1038e66c819501c507662768dd8834f02c41498cb482ef0cb414b41639ff214a2089ce41120d))))) (q (q (q (ReplayFast.packedGroup 6 0x342a01ec68b007903361ad8424807b036c0e3813117be069c1e980db038e19040988d0b17be069c22383e117220724002820d042a32345e0803d058e06b4680853517da033425881e2807b190c30d86410c8a19e4323829701ca2cc40768b59008a103c08a8bfb18da313c0b0817901c203140958697007a04f463c84d6839315ec22e8d0c834f187430c85b50afe03040d381c88263187c0c581851a0e1444098819b03a9071e32081c683c71904321864708e217a414b8e9516610766320864503b107563208ac48263190432286790c8e045409841c98c421904148828d05260cbc0c9c7ff03aa3472098c4cb01d9010669c8bd9006e1f341f28d24806f002c4cf8a51008209e401b86572112097c84584b7159a283407f847705b60b4408f86610a161c142848517011e1c4446c91050baa0c3a096c0f702590106528803721122a3c0058a5100822bac0c38add141a2b5413c872d0ec6256c0e4808e8083267c50682d1116e267c02088d9032604c456e8a0d089a0c920c9c99f15aa010446c813115ba2834168863f04f22b0423388b7039a0c940c98a6103ca14f428b8695219d04c650682d1006e09e41df8e0880831e0c506403795c604c452880370a5a0a2201bca8f0262078c13c82890ce60d447a18cfb0afa087402080368513294413c892483c7134c506878311b104c652881e3030e2bac098893d054a09e40058a0d133e18fc865842114c1078e56e863b09a60a2c49e4131951e078c4cf8a8f127a078c52882310c7e09e452886750e1e04c456e8a0d214e44743128c6a826304c415e427989a609e45478a510cee0a2456e8e1515d6263c49e8ae7054a283415c88d9053637cc53042b9854a3aea14dc28915ba19dc4c7801514a2465433e80f71c9a2b32144c289127a18fc145cc8314190a262e48a510cee35a41448aeb0c7e2b047028ad4851317245608a510512138c506867d15990a26573854914a219dc6b48a0d03ca19541448389094611d44ba428995d6294412f8a6715c5079656681e5092d09e613c8aeb14a2422418c8ae10bba283436a90b884f3078c1188a5084c71d8408f84b4813b027417b800284a322f407e89a0849b447460a89ea848b1b1c205423b8312100a118c319001908be31a89ae840b085c23641f38b8a232a0f6c2cf066d019e03382508247019c091405b80ce016a0f3c06717c1073e0338e008383019c42f41af80ce08c20d2c0670eed067603386828333019c85f415d8d8a0e4c1ae414d83a61f9c88e41399d2a2cba096c2cd0e2e3c8205ac97d0029023e0ae8b4f17be2d8c05a8ad1029a096c0968ccb153e28b400589c5110a14a40cc8b61033a255c08f8d5f1e4a13144758a79011e0d1417a8edf1dc208ec09c419d97be2d8c0968ccb153e02d4568814d04b62d4c00589c5145a0a9484c911e83332f7c5b1815d169e02d4568814d04b62d4c00589c5145a06744ab81d3109e29e466b8198833b2f7c5b1814d025a121c84541999abe23aa0aecbdf16c602d4568814d04b62d4c00589c5025a28b41cc8b571646393431380f709461c6c1c4870b0ea637842098b611f4a255a0a6cb2700163a544e2412d801627145168bdf16c602d456884e5104502d605a8bdf16c502d605a800b138a2c9c23b84c9145a0b4432a811f148e1d8c25a40b5816a04b454f40b5816a2d3c0058319211200345ab8b6106262d72096c0b5169e002c4e2835b025a2d845168d5f11d6335c7928a78825b002c4e2814d09c62d3c54f86410c7e28b47928d5f14f223ac564812d169d05362f4800b138a18fc26480b5169e28b40a6811f1abe2d944758b53068a168477040b584be1324516811f0169054607f8c1e829b2d3c5b0812d89921bc457f4125824a09341278cbe824b32141258c8881cf1adc17c8cb681b300d45df40b9823e129a055c0ab01720aec06c89e104d903667c18cca81734274314862301562fa415d81890c821e5c3378a030cf609ac0b7826304460a6c78840ab8fde0aec2ef4021939a1364010406d82a21152035c0f7081101a61b481aa80cf2f7c034806d0172019a034c0690c7e02aa034cc0900da1fdc035806902cd034627082f480db01b4457406f81fe2cba036c0d900ce01bc034806d0ce619c421c80e717ea034460140e7887220b43388673012a46440bb8245002202fc20e40d980d201b40338439190e456c5fa40678016019a068d0e5079102e60ae843880cf019c49240ab801620a2007cc31184217bc61e400d858e0034883834d01560b043018015035227bc007858d045102ae00681a5220e0d3416386030d1611740e7400d858e180c00682c70bb643c41b7400da0f20034163860306de361c03180d8801b039c1c78cff0f2e0b0406880e7058e0d6c6488223001a02ac5ef812d103e02e42cb8a5f045e2b92055cf8d1c4e3dd43f98ac30dfa435479a8bdf12c2225405589131276108c0b080fb072639ec4a48fb881cf1fbc3f682c7051623241b780d99b960472068c6b5077102d6271849a815319cc20b407ba2ea09d2021c02b231e2e3201bc79701b20192010c2eb1399003610b8021001a085406b836f0536062410a86030bb21a2c060400d8042003410a8217001608446658037041201ec12984ab0086068c0d284cb1cf2396c73a8e7b033a157c34583e701820f4c56e40438956) (ReplayFast.packedGroup 6 0x190c32080e51a71021600380130002049c32086450aea02740188c31018a13b45968d32806300f466786430c8a191c08a80e702c205cc12380871809001e0098007024e00dc0418041007a187430c86450cf2191c2f880310b220f4c0ec8225018a14c408a819b0109031632086450c8e10940d184ca8063020c00385ef0be2004c01e8001199e049c02082250c8a19e43238cb91a9a03ac34b80c500be302c01881930a6103ae13d805701da351422581230f4e069468b8c7d030203ac62e40eda1d619e40c58a2908be345c04285310062017c34e8689031609ec32186410c8a191c21284cb06b6067c1538859048e33541db81b722f207f462e4085807a190c32086450cf2191c08a80e702e60cac138829910e21092003c03d0002333c093808300821904009808506b60da42538195048e001c656827d055a1bfc34d80c500be00c407640078c86191c13d82ad0dfe1a6c89e8ba1018a017c0038031027a305c61483b7060e04846084195807a333c15786ff0d3644f4062805f000e00c4076813d18520c1c36a8c10827b19143238115081e05cc5f281fd17fd03b6322864717de064c60c4087805e33cc06240858c821094009c03d008208a2000c0850c8a190400080f517a100060938bcd00022f1c042808717521914323811500262f54320854109d9004e0b0844b02e62e94215803b0025021e09e8085810602145e64001979a020c00080858be22f62000c08301da014c0ca8ba5034e01045da827b179a033c09386430c8a0aa437e870321aa1ce404381db0002108c21382ab13922f22000c03d0cf206540938bcd0106033c0768ba500a6069c0208bb504f60aa437e90d50e061ce4043827113820214181844900022f745e485751ef1021e32086470942190c3228347129a25c42118087188e11ca0d3c643048e092c0dd8bb8832b2f640ca8bcd18ca2f2422480ed010601045da827b024e190c32285f11382108c1bb8e10832b03b43218647048e0edc5e680830c8a191c6818ba917b217c409ecbdf1a3d04c642c826e824f010401e822507c2190c322812702622b4c5e34131824e2f341f18bd8824f049c09e8d21026234e209ec3e10c861914020803d1fba1ec2093cb5b01db010407640cd8c8a190c1e186790199020e01e8ce7177a01046518ccf027a1a6486a869700ae00f40418c21024e31248858cdf050e048c0ca8cec810700f432186450c8e220408a8161034e2fdc01788630106338c21190c4834f1914323819382e6045209ec03d0c861914323823319c604f45d080c500be32245fb80311842336c0738881022a0254862413d807a08cc67186430c8a19e41f083c3019b30745bd409d808200f45e68cb319ce325466785af1915010604e803d0082339c0e480cd0492408466640cd807a02740208d390326083c33c907f0359010604e813d008240841238125019a069c321864101ca42ec60b41a7807a2f7c32086430c8e0a5c0e98b830be217ac67a829d0416009401e86430c82191432380e5073e3082066c03d19e2326c1248cd480830274810813d007a0334667809d0cf209bc0d68cf1193633540d383e1008232bc6a68d0f1a59069e01e809d0cf204f413781ad034e03320d6c6430c822f7c68941a7807a33c464d81a70bba35320c9c13d007a08aa09ec20f0372027401e86210c822874409838d219a2f7c0c940cd819a083c5e040cd813a2f645ef86410c8600f45de8bcd0be22e0c3238679176241fc182409d819a027409e858d1a7235340d68c9b041e342a0d6c5ef04fe190c32281a707c20f9469283c3183a108c63d8c0a834f00cc32086470bde128413f86430c8a28ac4d381d30d3e2e0c59a87390c9a3c8c649413d813a2f62066c09d007a33c204ec0cd007a02741078cda819b033401e809d177a339c1f7857519122fb425c869c819b00f404e8ce70bd6163467a409d813a17b42f8858d1a75027609e8575035a0f8404e827f019a083c25e803d199e1cf434f8ba10b1a3272066c09d04fe1634686409d8aea04f40d683e10c82081c32384a1007a333c32181c70392033411581a70efe1cf437f869f05523ccc062824700620272066c3e1007a333c32084bd0efe1bfc06682ac839332541078d00838f00cc4d38a2b0d3a074c2d341ad8c86191401b813107de34843d8858d078630740298d3b084630140d68c94827b190c3228bcd0be204f401b8131178e0f0c60e87b10b1a108c5d2805317ba2ec40d6c27f18f504f65e685f1035a2f7c5e88bcd0be2190c3208b831782083c1fa813c835b190432280f4834f15d40bcc3e1097904f65d8855f178d049601e812517ee2fac1248bf28213190432284ec81db089401ec03d0c82191409e8179006e03b4084845d2326069c5e34179821200f43e2801d1e3503b609e80ec821305e401e86430c8219e4084821f06020284685410997be05e401e8679074e04220bcc61d0c3205e42c84109827a00f432186410c8a04220bcc679007a04f432186410c8a08541068bdd17b22ec45ef817916f604261e18109178d05e65ef813d007a1aa45e486430c82307444b8bc71772157c2d98b7e827b00f433c86a902f204f45bd41798c86191401e83c302f1069e1f384ef17a105e601e80370c82191430584ef1a460fa46a0413d983a10f2098c3e907c62f32076cbd9043e)) (q (ReplayFast.packedGroup 6 0x47208cc3550ce20da44bb4113897600da088c0fb05c9043e07e882b097e448a01ec991007904360128ab28213279c526867d169103d67db8fb309f63bfa072cfdd044a0dec07240df9aea13ec6d140538786014c1ec85c90709000600080de81db000444740eb8002044a074c0010821039e000865c81cb00040df40e38002403a068c0011c81033e00081c4819b000452a40c580020df2060c001206902e600084de814b000471c409380024512046c00110f101a6000843480bf00041354049800219ea01ac0010c6d002643980088047195443a400997be002c02f80230b8a00d41d784a305020024318888c8047017c86f81590046023c03480350092029425b808d11de28cc3f1847b04c61c12046c05f0046023c65e83ff15e9017e011808f00d200d402480a512f20ebc02f85c9088a2b7c0468093096e0bca052c9cd118a1dac4c4405f80be029407480fb226e233a052c0cd0811025e4f482d31519012602485c905b101261f690830092138401a800b05e500d612a8321075e00d42548475095612dc0118ac517be306c5c3831508dd00d619083af021a008c56289790a5203dc1a98069011e0f845ef8b87012e3b0476a8035043a3a842af8ee4806b05842118d6d1daa00d482281731bc9025e1d090ad0faa18243b2836c80db00045644069800201a4564825500d3008c1d7806d09c20fb416c881904ca17246e48cdd090a01a408c406d97be43d42e2802315be2e1c31d808d096e01b4140408da1221dec29d8b7680db43d401183af0b92128c0a2800b099901a608784431f42337404b405f93aa28ec5b38d5f11e9008e65d84e1075e01b402f802301a1017e03680c121be0ebc63a8481019e017c08d83ff17be2e1c4b9800b0f5a031202fc3af18ea030486f806d019e017c4a5800b0591017e65d84b70fc20ebc63a806d019e32ec27080c121be06ac0aa800b0222012417780e500c2089410485e30d6a08ac01680e308460f8409d81a900d2030c02f872312e5017e1ad80b9023e023449080a51dee0b2c02f869d0d3e1a2439c80e71e4e12cc79640e7854e17c46df40e5819e32ec270806d075e31d443d913505de06ac16285b5056a0d2c0a98c0681a304ec0de40cf8ce2286a036c0010ce240d45ef8cbb09c22a8c00a83af18ea043406090df01ee2e5c54689e9170e25cc0368b94818332ec27080c0819b465404640c593c627543da8c3e8183120453b82c308b6058a036c549063e1c2c1b382d303a601b42fc40a185fe00da04fc4770c7a149c854409d8b3600da043c4db006d02160008ef280b30d84068404783a6041a020c3890726077401b403d825a12ba018c465006d005e1ca8036802700044cb400f8016275a003c0cf0a7d000600b80130c8219143238001022a0cac00383d3013a30dc5964007802612dc32280010c8e22043208b2d144e150a000c001002e00c401e86410c8a19e4300801301ea003c40e84b7165a150c6e180630c86116c060809d01ca35340038cf0802f005c01880010c3a186402c82170b21005e01b8013019a33f41f38d0a802700c401e86790bfe004c01880010c86187430c86410c8a01040238d41002e341461a82170b220392020c6410c8a13bc01880010c86187430c86410109004e01880010c86187430c8641010e010400980859a8202842c882171a090106018803d0cf217fc02080870316000406b86410c8e00c46a1803d19d635042f684a10d16017432183f708b6030404e80e51a0a04cc10e86b90d7e021430787c8813b00c430e8619126d021e02085410211020e0418132808301040238ce080b3033401b8031007a19e430086430c8219140508caf1a9a33c469c8d25087a17bc0c8404787f20002020c031007a19e4300861f1a8633ac62c85431a7e34cc13f845300b206042f780cf12ca143c35483e11e2e0702018c00100620874020800107f2011c0208bdf000200f432186410c8a19e43238087013a0fdc64d8d25091e26e459b81d3165a253c03185431b8604c204ecd41010f011c0208bdf00020fdc042809d007a19e430286410c8a123c0438b47191217c464a409d807a19e43028bdf19c634842f88d1e810f190c3208645091e157c59b4085807a19e430286430c8233ac0438c98808f01045ef8001007a190c3208679008e02146758c991a820fdc30280879a66348c2f8855f1705021600083f90081020e0a886b8808f12dc0208001007a190432286790c8e020c13a8047022a018c59684910336049442c8542808f19e401e808304ea190432280470921020e3208bdf0c8619140418085010e027460b855f013d027625b80410c8e07da043c4b7008219e432381f70a61021625b80410c8e07dc616408380020fdc0204047807a305c610824f000501065ef8031000200f432086450cf2191c06b821d225201943cb801b008e09d40208405100a0492020c679007a09d432186410a62305c6108c2d0006157c127896080631904322803109da312c68240318002190c3228d01006200dc68583e3188633f2018cd0b00020fe401e8cdb1a0217c434580130002186c32086791b86150c06b8859144a0dbc67c8c6117be1fd2000c001002700f44e740078bde34e2000c0130002049c04180410c8219143238007196602146188115006205840b98c950f463012042c085000e) (q (ReplayFast.packedGroup 6 0x7da003c13d00820514023803d000e054400580972086054c6158155079a417c42787490eae03dc02c87c11b9a18b41c48ad9025a1b742a4809911e504f60208145008e001c0a8800b208613840db815304d60c7c382871115ae0882003c1b70082054c0a28c2b007a05540c9863b0e5a1ca43bd813d067e0cf41b284c50a7e001c37889df08c204840e287ad033104f60db892f185504c60ec80d0820f076456c4047808e002417e800b208604f409881b7007a30ac0aa81bf020e13c402c413d82a6011e0059043185604f4021803d02c606fc023413d80860eaa098c19f0086010400580870262069c09e4087810e06da09ec03d1856070c0b88223037e06b201ec1bb0016410c01e8043027906ee005812d001200f461587c720860eac14481bb022100f60e281b700820ba46158153012e00f43c683aa836f00243e3419f8012098a043c00b027630ac31d8086822309a436e40878cea1cc43698ed302221282035c13b0756055403f8059067230ac31d8675031a1b4c1168167026a0c8c005815303da06da02cc3ab1856074c0e240098516002402c825f00d6002c82181510dba08ec0438c80823304840b6819f023202ec0ed413d84ea04ea02cc059001301ac00590430c7e0514004829a817702ec14a40598016016431f904280b305140908059001619d4821870f050a0a5a02cc059027901ae035813d80160a72035c059028a002c60d883b185604b42a48979054e410c0e9826f027a1c2c38287530d0a01ac3a242a785820eaa14ed04302a204ec6af8220853705540a882a7098a3baa05dc0bb212d09a6821844107550406080829c828b07140a2822084c71f1c17e851b038908d609a83ff03b500de04e80368467131c5974099880e0264216422f8bee094a106c1350a2e04620c8c49d02da0a0408d40f581ea095421440438016410c021863f0faa421414d813a811f053c04741458cfa05120b1c2e90322058c45d41f7856604b20d6c63b10ae1f520cbc1bf200105660c28ac6828f3c3c80a84fb2015049e6b18e8904663a32086cebd1f7e04ac8948d8e821736ac27d8db0820b01c437640418086005400590431856042c0e9810502aa04b440581450082041a085c0430755041602181268127053c1984059802a010e00590430126068c3e380430672146a021c043029e11ec021814f026a06b46158105065e0b3c60d8013025a18ec2a487870eda0162082c043029e04d40d68c2b045a04b42a4801305561e7c3b88059a0660552021c673035a30ac31d822f00860ccc198822d059e04b42a480c105561e6c60d846a8087024c0d18043032e08bc0ab820c8087024c0d18821035a30ac11a81590216051c082804300520164096810d037e0552086c093046a05640d18821021606b40a38105008600a402c800b045e0434894831b02ae05540fb840704c6130c07a410d8ce6024c11a81590346208408581ad028e0414021802900b2002c15481750f2e023402f826906ae0c6c3ba4105804a041402c810c82b319cc06083390126068c0d68c2b0c760ab40ac90951535056604981ad034630ac31d839702b10ab604981a3045e06b40ab842503ee03d42a7837707950aae4b581548553066c04942358126066c31a8093034626ba117c0930346066c11a822f03b508d600986f68127024c11a82a900da05540a882ab03b6023c22b8140855706b4615847502422c640a2423580da05440968155080e08d40e242a9829e04d40368155025a101c153815104be131428142a78dba119c0a8428185023eea152c14f03c50a760898c0c85371f8c1104297827a0bb2145c00b052e410c14b828b232a0882064c0c9018e39c214bc1a30472251c844831900160a2c08a82939cf60a4c2de8e748527091473b428b8346002c68a81a305150a466da88c11af10a2e4a3800b0513410c07d813a850f388c7c4824f1e610a067e084fb1e0109fe84483ad076a1b1c1eb427983be0f5213ac4f302a509be66b813d05d509ae07b81210949078627781e1213909960c58b9c84c73ef46c6812b1731097e28c815084af0f841ce41a587c206920cac3e1032900de1f9803684ab0f9401b424b87de00da124c38b006d09161f18036847b0fa401b423b88d200da119c3f1006d08c626480368447168401b420d89ea14ca0ffc4f5091507de27a841c83cb13d4857408f8a22023a0f1c513011d076e28a808e829f053c04741d98ce2023a0eacd35048902f601c80bc83930dac11d41c7801608c2006c00b0019039e1c380e6838b002c82141c19f263bf427d8f98837f0e4c01b408981121f5c4a141bd83fe467209ec2d305a204f20ddc1d31846216c1c4870b06820d9c03c82dd04ad052632a814882c7058c0e981708373118c01b41b7916e410a0acd09502b106b62e3808c83531a54047409797be025a0d3cbdf047906965ef85a8832b2f7c2d6419397be22b20c8cbdf142905c65ef894082c72f7c4d5415997be2a4a0aacbdf163d054e5ef8a8c82a32f7c5bb414597be2d2a09ecbdf13e504ee5ef890482632f7c489412d97be2e52093cbdf065245945c341258b2e00da091c4cf011d0486240808e823b31d4047411b8a1e023a08ccf67011d01c61c88036802301c433b82bb04de45a4206822306d21bdc00840718cee046410d8071043a0dbc0cf817108ba) (ReplayFast.packedGroup 6 0x10e0068042808b003406d81d4807700345d14037800a3fa410f87971a7a3e5471780bd1e7500be3e88098805b10ec0244005805a1aa4003802d0daa0014147810d005e138c2a080450502078a017c00d005a1b54002828f021a13ac0d586c7093a06440b6826503b500b60068007001600146c7866f0d8e1b5475e828f02563efc27288810fde0f7a002c00701ae001433786d51272019475e8e77003a04a47df84e303c20f6a002c00d03562ab475e800502e61e5c73b812907f23efa002c00d150a062c7e08aad1d7a035c7118005005a00ec0328fb507f612b47df4005801a388c54281891f5206ac0b0802f000a084410a8fc31e623e2414380bd04fa02047e285e90b1a0faa017c00720a200345568ebd150a06247d486c701ae34d42868f0101c200bc7b88f30805f0c1c02d83710a0d008611d8504801300340038aa10012061c5b4863b005e04945b786af001612dc5b88a35139a15241688021023e14244788cd714f609740a4895d08f6041a010cb2f002e0082017c0070012061c5b48037037e2c0c1c4802f146a0d4c08f8c5f11fd00de017800b139a00241188a35001a061c5b481eb023e257428485c311e22aac87a833b06a20d14629402f8012061c5b48b2f002e002c03c4021965e2734037811310f900260058009071200845b48b75044623cc5b84009801a2dd40108b6904462a844e6800912ba158c3b9400980422da40048e0716ea088c0b48197160500865ba8009005e273431f86e50cea1cfc387802107120eec0b48231006e021c5b740219122063c8b189cd05e2008407b83a9002900be00489cd16ea2cbc01780790712469409f85c512ba21745b7809d001a2dd4550863f0982173c5b84079965e273431f87d5211e044c6eb402f965e27345b48017092d00264e688f10012040405d4009801a23c45508009046203ec01780790e1a1af427f812e80f31f8c51a402f846200bc11d8078805f03ec29f8eaf1dd2331c3bd877d0ef209f40bd86cd0e0e1aec0b587e31a520bc417682d5063e200c09980c7005e0d2412786130c2a1c8438f91810db2067487490d5035e075c12483750286100444a40799abe2932004c111001200342b04009800e003408889dd0012279c12d89d70b2606ac003825b13ae139403c912107121a32088c0070cae2c8c008410b801a263203cc8f313c5002600681ab000e138c08580790011042e00384e31149002600480068177288c00589bb05a2345482f407f800e139c1cc848c80f3001c00684e707321234727406ba3261aa41eb801d070241a403f811a802306ac006c0070632001c0088ccb096e24fc03c806b11d2001c03c800b00d60a2c0068b2f0176045408880110c7e332c25b80fb1cf641ac86885e521a639f205dc007001a01ac0088ccb096e01e405d8a1f107a239205dc007038e293405d807900220a2c20a40bb800e071c035801101fe0a2c4788c63119902ae7468d630b7a08f474140998176127c0a783310c6a076a035c00701560d0c003806b013214ba07ac2d305a227d206fc01710f901ae06f81fb00f2004431f806b2122288c38982d1004501ae00884c7002201ac4fa40df800e1fbc04c8ccb000a03d40858b3f01bd042e003909d0c4e1fbc28b8a77023503d600387ef0346026424f80df09f201e400885190465037e7e68fc110a23f3a051c17d03e102660e380068023002c04c80111359026600580990146061c4eb40a38016279c00380f50c7a002c06f8239139a332c25b86f08133002c03c89bb000e332c25b8af0811705743644011800e01e466580a31df2074400580990022245400587b313ae002c4f1808b000e002c84489dc8023004406040998132037c08c83b1021504660058079136622fc087897e82234224003410b800e429c312914881333be404c40fd821e261a04cc00b00f202644db88c3021e260a04cc0f50132002c46380070fde002c03c811501fa39ec36a859314da390a07ac00b00f226ea06fc00700f2332c051c28b09d5014602883c481330c64003406f80de273204bc7910e7a43ac34f86a1014633da043c27f000d020e3f7800680f3001c8448079199613944a38f6480ff1aa41eb807b004e056203cc007063201e203dc07b00fe020c043823d021635da043cff709f63c22041c24b048a037a03fc07f049609146d4407f9b6208f47ff407b8522267412a814680f3001c03c909d0c4e12a466584e5128e44a408c849f000e1394354816d01ea064203cc0070632001c66584e50fde16f2035c007023e0b4466584b701fe016652386b9025d011e07f8082808705b40d54041898a12fc597403da0a2001a004c18720de0ada003c145000e002420c89b48013002c00487c70222061c003c03d185618ec020829b00820544003813b1856051431d80470756010c0a987cf0ed2201c0908059023a128c07b8de3041a059202cc145008e0eac0218153000e04ec0208151185618ec01e81550f9e1da44038121036e424c15186e90e961b442e1838900b201e4301807b169a09c202cc167046a10ca023c247000e30ac01e81b70c7601ac84a4041800e04ec615803d02aa011c0db863b028a077402081530dd2425436880870756016403f818d0646059a043cfa5000e04ec04383ab0086002c0a984f32085021e00380868083010c02c8c2b0712)))) (q (q (ReplayFast.packedGroup 6 0x1c1c38c804b09aa242a025c995062203fc493403f928a002c02280c30022044418e8677002a03a201ec001049604ca01cc9cd007219f402b4039939a18f401c895d16ea3b4c394870705b500e65188963123900a606c80b3165d00863548bcf002701ec0f140058daa00143128066800b002c01c8005007a02cc0e684b7002603dc2048c0d1375004e0098187005200e40f480050042452404185dd002202d404c841f009600fc0ab8185028a2de201fc0630436084415081110a19008600980390ad20082002c083000a004c01c81e9030e057c1ee80d70451001601e802909d6004c0c3879703e6001201cc013010600fc03e8c6f0ae6080c01c8eb880fb00fc0098029030e1714002403f8026061c014803d007e171c03386250ade0fec11580af028900fe0098083007a31bc17085728073082c0588eb0806704e44e6402185be019a009c013010600a4019400580120084002403382220f72009c033002600a401e800b016600e44e689d7130e26ec792811f022a03f44c58ec30a2e14644638593054a01f44f34039807a02cc01c8e95144500e6005803d01660e94014801300660b4420a867d11d22cbc59c8f250a8e019c539860d0c5200ec0494033810600f4005803301662d04522867d13b900ce009808300522914004800b13ba00f408f8f251abe13ac54188fd00ca3b040ae81a8802700fc04180290016047c626803d0066004c085803905a2151c306809f015602cc09080f28233042423389ad065a19f457c411588ee31a453a402982ca002c01e80030052045406c8d15052500a608c8167007a059406c802902d3050c1ee4029807a06840cd854102ca036403386270c521aa41ed83dd02be03cc0148027017e1404113807b03ca02341978267047d059e01e80d90782059601e800301b2078208cc03d000603640f085bc8077046401d40f38d52284c08d40f181e603c401a4163910e042a006c00d142d057628c80088147077c051412d8252005c096415b88b605661ef87d91b8d00360068a6a82af003469a40a9801a02a2003c9bd000d0556236800682a714ac0034151800e00340fa414988b2001a0a3c00d07d50516006889a815f00340574143801a055a09fc00d15e504f6006904c82771a9c003412d801a24b2095c00d124504a60068ed0824f2c8c003411d801a2a1208cc00d0f55044600686c6821b448400341078732001a080d0a5000d03ee006919c81c338ec00340db801a16ea06cc4e7000d032e84580068193199400340c38cae001a059c4e5000d02ae0068a9a813300341a84087801a0d5a033d09d000d017e006893280af00344fd403f801a27fa01cc00d154900ce0068aa880270034550400389c6001a000ce8d000e00fc000803907ee0fe41e380411d110006006803f1ac6000411e80c28003003401f800100061b1c5534003800e00040198e711ac60014332808707ea3a0c5e186970d3a44e487586fb0026000c731820f0156157c72e4003806639c46b18bc30d32435453b8e87001630cc0fd857b044a3a3c72281f9048e2eec02f8002802700cc738800b186606940bc855f0bd217b472e80991d1e398c22e8e451c8e03b40fc85211cd50006003800d006639c46b180cb00ae001461985750cae0f4402283f51d062f0c34b869d21d61bec0d281790abe17b472e8e8f041e160c731800104f6319c7238e49040206c473583071cfe16ec7458181089e3a1c6e08bfd00262d32022c6af000d00fe003804500720e6400282171cc6087472e81b31d1a29dc6ea8e871d06157c1b9803f00ce1b7c37a86d704ae075c2118f0d048e241a033c007008a00e41cc8005042e398c10e8e5d03663a340198e4b1d1e391422e902b1c9207f473f829f2286211a01cc005042e398c10e8e5d036600cc738827b1d1a1e5c00180c9049e246c7478039191615d412c40398072093c36f913d0dae1bfc0eb8223222d0116003800d006639c46b18057019601142738e8d047a3a0c2de83770fe2464c2ba87c51d16055c7478e7f0bda019a022c0b3000d00ce0038005043e00cc02280b3824e1abc1e74045800e003400280331c9a087c6b18e8d010e139c11e86a91d060ddc8c983c305ae02fc05985c11cbd00ce36a80050426398c10c8e5d00661a5c87581b31c9207f473f80db007500ce0068045000a087c6b182191cba00cc7468cf701b2030e74186c72325011600680050d16084c73182191cba030c022889b03561b1c69a803b0a1a39240c581611cfe395474583071eda1b7c874919709ad0266002820f01323972055c005041e397474681a50aea026618690210c1206d47354087800e358c0c38005010e39c40658e8d0cca026411e86a91d063a1c2de901f128a163410786b51d1e397473585ed0f7902660c380871ce215747468d6307ea3a0c5e1869d0df606940ca85750bda17747474087800e3a3400280870cae0264055821f1ac608f480f8e828157084c0024099810e001404bc0070432251412980d707ea0f443ca40878aba3a3400280870132358c10982191cc6397401981b30156035c8258e8f0af6025c0d240d7801a192a055c0050426398c10c8e5d036600cc12382b103ae1b6c39e81a50af637bc7474099843e0012043c005043e02aa040c007043a081203cc007042608642364065801a056a02dc14f0665) (ReplayFast.packedGroup 6 0x5d413081da8037000c0378041004d001600d8009000a000c01683391a2a058c4c389cd004f0de40134005930e000c00d8339001234540b18345003a279c08f800113ba00bc08680d90c523b841978005002a3a942bd8ee2805f02741e085bd1dba35bc12a8ed68037006c00ec00309d1006e4c3801b003a279c000802f0286072442380d90daa274406c86d5023e3ad42f68ee2805f006c00e80d9130e1b54417401d930e1b5400089cd005a00ec0a389e7021600bc00e811f1d9500be36a811f1d9900b600180408037261c36a800113ce277404e811f02d23b2a004c0090016006a015c0031375009e0498635005e023a00ec5ed0bd60072010c0030115006e0018759137500260019195144612fc88440038002000c29a800902221f62004c0030a6a0004088801b07b9000e00480030002056c2a14009801200040888158801302cc004401d86c614fa00dc0b30d1a0402009c0d901c2004c09b4017802e151c0898316803318fc3d7401580ea000441a8299028e02dc2a14005861a0012009c89d000900460648004801b087c0024007843a0012000c0c3008a0004008810d027e15040354001800a001c02280c30aea0054093810d004200747d280010f2e04ec10b821f043a09b417186310d5200143cb817520d2006c10f821d04da05dc00c8fa51c0e091c2a080270342066c36a81610236079411b8c37088e1174002821d043e085c3cb800b074a0034009802b048a38ac79c8fdb017a3e42015c0371fd5004e7ae8e331e7a3afc7cd400d801a004c03881bf1671004e0508b0c801b00348009005200e3e7c6de818303cd00360068b0d0e6605fc00980311f3a38d47af80331e7d004e0058b3513a619f451c400d8016088c0844001803a01140618015021a150401086d5096e1aa4009816d02de030c08686a9001a0a9470381270001003604c800d003f00b400f824504aa368200fcd9b047a3fa200ec005008a030c00a810d0a82008436a800b000e007c04c802b01520074074845d017e0904009816d009205bc006843f005a172c21780f912860bec122823d1b3500b67e98d9704963f62006c43f0206003200ec005005602a400a801f013200840cd80450daa1504061810d024e002c00385750f2e04ec10b821f043a41a421f801b00320074121916f0c62046c0f28bc5005a02240748447006a058c07f8128806b07047ad8e2b1e7200ce06381ce805b0264096842f1156250a015c01501860434354401f802a030c08686a90042011400a854101860434152802b003e41a403d402b800a00540468045018604342a08021004e001c0b6816f029610fc2e58919186e176444e860301f2084c02a903a804f01cc03b80ad0025008600a80c3021a049c00380211d5a0f0c060809500a609ca010c0c3002a049c003810d0786009c010802c804f009c0618015024e043400383d91d5a0114351819b216200ac35a823f051a0392015c0c3002a049c003810d07860f640cd90b1019a011403486a30daa150401580d7179d00ae1ec800b07863ab450c8725071212dc09a800b00560a94025402b83ca224c0428b38804f030c00a8127000e04340058725004e013c0ba4027809205d4010c04d0151005600a8045022213ac01380650056010c8948020805705442544027808a04445e7401fa22601ea00ac015003e00ec01385c301a20afc3ed4027808a005400f8007016612dc01e8025801602cc019401f803e030200ac015004a007c0664025800a011400580b300da04440a083d1003e001c1d28157096e030c09e85e3007242443f586b9004a06f4013859107ea0fe41078207019e00ac23a8f8b01ee3294097811f1445009e33a870f0f9e44c4318888301220ecc030843f0b0e3bb41128135039a009c07a800b02c64254085402780160bac0b183271315009628c8122803f00140888157015243641bf8808802b001408881570186005431780a921b2039c4044015802a009c00c801f004a002c003804501660e9408884b700760504471812321ba00fa00ac00b000e011405983a5022212dc01a86310aae005420d8141007e437408d403f801600a44e684c714f500d602283f5007e018402280070166030c01a4039801600e4014403d80160e9401e4035803a006c36a800b074a044400a841b05ce00d40a081ff03c6010c0b7805700a900fe022804900161b5400380b3074a030c08b91b5030a05bc0a2811d007e180c00a805101ba1bdc1128057839a002c08189ad0e120932028c00b018a0f2a01fc0070b9500f608c8eea800f011406185510016251400381070166377c0f7801102220c7433b80fb007a40748da803f030a047201fc00503de061c04b827907a200aa01ec0b901e246d2003c045007e1504003813f00d5001e0028045018600fc09380070cee020403c86d5128a154425b819b0342015c01e916f0292082435a825300a2021c02d838901a6017a01ec0050b8a020403c894500160074440809b236a053c01e825302aa0e2435a805f870611ec3768950807b00142e280810ad21aa4000c10315f2002c23c800101fe26b2000c00109261d7c35f8133007a095474240078506154c0034057807e030c09381a10daa00142e2867701462514121800b010201e406180ed0292094c028822f19ca04d4025c3830256017c1af87290e62)) (q (ReplayFast.packedGroup 4 0x47c02c400f800612fc59c400d8006288c74a80098006006c002818700122734077801d0056003c0068085135a06e429f88f90ef500360018005130e061c08583a520e2262a004c003000a061c00d8231001a02ec0088021003e0024128401f8006256405d4011801a008c002801b0d520352006c003000a061c00d8027104e170448488a5100202948338011001a058c04c857d003e03140e582d6804f000c00d8231000a061c01380e30a4a00244d24027800600140c3801b0786058c04c80010782007a011cfa50009007600180bb130e043c463401b8032000c08580050036273400789bb130e007407e8f2506f2231c4c58131014d006e002807f020e03640868fa50026054c45286290a86036c22f85fb1b8604dc42c8277000e241c0b188ab122900660c38004802b000c05d400988ee044c08240058016001400c80030012001407f8a23023e0b4468a8b49015618fc07b8ad7061e008c5398339003614d40468345004e11ec018832f005e041c0148b41002a00cc27e8ee6806711ec31f85790f5100be0018009000a03fc511811f169211f401780c300222d0404e88dc805f000c0048d15000a03fc51180ab15ae29cc168830f06722d2400d8345005d00c61a28629005f000c0868a23023e00040178b40804f024c02d814f0c6a) (q (ReplayFast.packedGroup 3 0xa000c00b001a002400084d1008d003602e800d096e00b40038045079d003600580108003002c000800c8007002c00480030cfa2912002c00b0009001e00580190002001c006c0050005001e004800516fa004c522400380062d02002c009001a0b440078007024a005c0018547000a053400e401381fe044c16880de800f004425f8003000a004425b80cb0c4615d4246800d0082047c7d2801302a622942a18dc312a217ec36a813710b2001c0758722802300340048011000600140078009001a0b4400a801b061e1c4c383911f003b3e944a8401b8006038c094400f8006003400c8009001e2ce4008c0ff05a2) (ReplayFast.packedGroup 0 0x1c0008003008a041c0124003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32463 : (runProg 6 (evenMask 217) (s32463,get4 s32463 0) p32463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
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
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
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
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h63 h64 h76 h80 h84 h91 h94 h99 h104 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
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
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s32463 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4215,(R (R Z7810 u104 104) u116 116),(R u1 Z3 1)⟩,⟨(R Z942 u20 20),(R Z5443 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1873,Z6068,Z1873,Z1873⟩,⟨(R (R Z2928 u104 104) u128 128),Z6959,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z268,(R Z4635 u117 117),Z268,Z268⟩,⟨(R u7 Z1141 7),Z5578,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),Z6292,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,Z7146,Z3319,Z3319⟩⟩,⟨⟨Z459,(R (R (R Z5053 u63 63) u117 117) u127 127),Z459,Z459⟩,⟨(R Z1340 u94 94),Z5736,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6550 u28 28) u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3550,(R (R Z7357 u28 28) u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5323 u91 91) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2634 u35 35),(R Z6801 u104 104),(R Z2634 u35 35),(R Z2634 u35 35)⟩,⟨Z3763,Z7659,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4288,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1017 84),(R Z5471 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1923 u117 117),Z6126,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2953 121),(R Z6995 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4715 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1177,(R (R Z5637 u63 63) u127 127),Z1177,Z1177⟩,⟨Z2177,Z6404,Z2177,Z2177⟩,⟨Z3372,Z7212,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z540 u67 67) u76 76) u91 91),(R Z5220 u91 91),(R (R (R Z540 u67 67) u76 76) u91 91),(R (R (R Z540 u67 67) u76 76) u91 91)⟩,⟨Z1459,Z5761,Z1459,Z1459⟩,⟨(R u43 Z2412 43),(R Z6610 u104 104),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3609,(R Z7510 u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u80 Z799 80),Z5363,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1738,Z5930,Z1738,Z1738⟩,⟨Z2678,(R Z6854 u116 116),Z2678,Z2678⟩,⟨Z3818,(R Z7723 u104 104),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4364 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1073 u117 117),(R Z5500 u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6172,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7041,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4948 u117 117),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1223,(R (R Z5662 u63 63) u127 127),Z1223,Z1223⟩,⟨(R u43 Z2247 43),Z6452,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3441,(R Z7254 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z623,Z5266,Z623,Z623⟩,⟨Z1558,(R (R Z5782 u63 63) u127 127),Z1558,Z1558⟩,⟨(R u80 Z2487 80),(R Z6694 u116 116),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3663,(R Z7566 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z849 65),Z5394,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1758,(R Z5990 u28 28),Z1758,Z1758⟩,⟨(R u126 Z2812 126),Z6889,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3859,(R (R Z7760 u28 28) u104 104),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4528,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1109,(R (R Z5531 u63 63) u127 127),Z1109,Z1109⟩,⟨Z2032,Z6232,Z2032,Z2032⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7097 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z5015,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5700,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2279,Z6500,Z2279,Z2279⟩,⟨Z3501,(R Z7288 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z652,Z5301,Z652,Z652⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5836 u63 63) u127 127),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R Z2581 u54 54),(R Z6738 u28 28),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3716,(R Z7632 u116 116),Z3716,Z3716⟩⟩,⟨⟨Z897,(R Z5413 u117 117),Z897,Z897⟩,⟨Z1818,Z6030,Z1818,Z1818⟩,⟨(R Z2874 u117 117),Z6911,(R Z2874 u117 117),(R Z2874 u117 117)⟩,⟨Z4056,Z7784,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4228,(R Z7833 u104 104),(R u1 Z7 1)⟩,⟨(R u84 Z950 84),(R (R Z5450 u91 91) u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1885,Z6092,Z1885,Z1885⟩,⟨(R u57 Z2936 57),(R Z6972 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z272,(R Z4659 u117 117),Z272,Z272⟩,⟨(R u7 Z1148 7),Z5584,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),Z6358,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3326,(R Z7163 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z483,Z5197,Z483,Z483⟩,⟨Z1359,Z5740,Z1359,Z1359⟩,⟨Z2334,(R Z6560 u28 28),Z2334,Z2334⟩,⟨Z3566,(R Z7372 u104 104),Z3566,Z3566⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z5338,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1712,(R Z5863 u117 117),Z1712,Z1712⟩,⟨(R u99 Z2656 99),(R Z6839 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩,⟨Z3782,(R (R Z7692 u28 28) u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4307,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5485 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1931,Z6134,Z1931,Z1931⟩,⟨(R u121 Z2957 121),(R Z7000 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4723,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1205 u20 20),(R (R Z5646 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2187 u110 110),(R Z6410 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3378,Z7227,Z3378,Z3378⟩⟩,⟨⟨(R u12 Z550 12),Z5227,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5770 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6656 u104 104),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3615,Z7518,Z3615,Z3615⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z5370,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1743,Z5958,Z1743,Z1743⟩,⟨(R Z2690 u20 20),Z6860,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z3826,(R (R Z7736 u28 28) u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4384,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1077,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z6190,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,(R Z7048 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),(R Z4956 u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1227 84),Z5669,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z6464,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3449,Z7262,Z3449,Z3449⟩⟩,⟨⟨Z629,Z5271,Z629,Z629⟩,⟨(R Z1579 u63 63),(R (R Z5787 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2512 57),Z6708,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3675,(R Z7578 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z856 65),Z5400,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1762,Z6006,Z1762,Z1762⟩,⟨(R u126 Z2818 126),Z6893,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3864,(R (R Z7764 u28 28) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4548,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,Z5540,Z1118,Z1118⟩,⟨Z2047,Z6248,Z2047,Z2047⟩,⟨(R (R Z3119 u116 116) u128 128),Z7109,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5020 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z5705,Z1288,Z1288⟩,⟨(R Z2289 u107 107),(R Z6516 u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3517,Z7308,Z3517,Z3517⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5306 u63 63) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u80 Z1638 80),(R (R Z5842 u63 63) u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2605,Z6756,Z2605,Z2605⟩,⟨Z3733,Z7639,Z3733,Z3733⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5417 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1834,Z6040,Z1834,Z1834⟩,⟨Z2878,Z6919,Z2878,Z2878⟩,⟨Z4080,(R (R Z7789 u104 104) u116 116),Z4080,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4248,(R (R Z7844 u104 104) u116 116),(R u1 Z16 1)⟩,⟨(R u84 Z999 84),(R Z5456 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1897,Z6102,Z1897,Z1897⟩,⟨(R u57 Z2945 57),Z6978,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z291,(R (R Z4672 u63 63) u127 127),Z291,Z291⟩,⟨(R u71 Z1163 71),Z5598,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2157 u46 46),Z6368,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3337,(R Z7172 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z487 u76 76),(R Z5204 u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1365 u28 28),Z5744,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2344 u110 110),Z6580,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3572,Z7489,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z746 71),Z5353,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1723,(R (R Z5868 u63 63) u127 127),Z1723,Z1723⟩,⟨(R Z2661 u116 116),(R Z6844 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3793,Z7697,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4316 u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1044,(R Z5491 u91 91),Z1044,Z1044⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6150 u104 104),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z7005,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4732 u63 63) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1209 84),Z5650,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u43 Z2208 43),Z6428,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3385,Z7235,Z3385,Z3385⟩⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),(R Z5243 u117 117),(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨(R Z1496 u94 94),Z5774,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6672,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3619,(R (R Z7526 u28 28) u104 104),Z3619,Z3619⟩⟩,⟨⟨Z811,Z5375,Z811,Z811⟩,⟨Z1750,Z5974,Z1750,Z1750⟩,⟨Z2732,(R Z6875 u104 104),Z2732,Z2732⟩,⟨Z3832,(R Z7740 u28 28),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4408 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5509,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R Z6196 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7058 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R (R Z5686 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u12 Z2255 12),Z6480,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3456,(R Z7267 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z637,(R (R Z5276 u63 63) u127 127),Z637,Z637⟩,⟨(R (R Z1601 u91 91) u127 127),Z5826,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u121 Z2535 121),Z6713,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3691,(R (R Z7592 u28 28) u104 104),Z3691,Z3691⟩⟩,⟨⟨Z881,(R Z5404 u117 117),Z881,Z881⟩,⟨(R u99 Z1794 99),Z6014,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨Z2828,Z6898,Z2828,Z2828⟩,⟨Z3874,(R (R Z7768 u28 28) u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4563,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),Z5549,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2055,Z6260,Z2055,Z2055⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7123 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5041 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5710,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6526 u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3527,(R Z7322 u28 28),Z3527,Z3527⟩⟩,⟨⟨Z683,Z5310,Z683,Z683⟩,⟨Z1659,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1659,Z1659⟩,⟨Z2611,(R Z6769 u28 28),Z2611,Z2611⟩,⟨Z3739,(R Z7646 u28 28),Z3739,Z3739⟩⟩,⟨⟨Z907,(R (R Z5427 u91 91) u117 117),Z907,Z907⟩,⟨Z1838,Z6052,Z1838,Z1838⟩,⟨Z2897,Z6923,Z2897,Z2897⟩,⟨(R Z4107 u117 117),Z7793,(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4260,Z7850,(R u65 Z21 65)⟩,⟨(R u84 Z1007 84),(R Z5465 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1919,Z6118,Z1919,Z1919⟩,⟨(R u121 Z2949 121),Z6988,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z295,(R (R Z4691 u63 63) u127 127),Z295,Z295⟩,⟨(R u71 Z1171 71),Z5615,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2162 u46 46),Z6386,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3352,Z7185,Z3352,Z3352⟩⟩,⟨⟨Z491,(R Z5210 u91 91),Z491,Z491⟩,⟨(R u84 Z1438 84),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u43 Z2402 43),(R Z6596 u116 116),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3591,Z7503,Z3591,Z3591⟩⟩,⟨⟨(R u80 Z787 80),(R Z5359 u117 117),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1732,Z5890,Z1732,Z1732⟩,⟨Z2671,Z6850,Z2671,Z2671⟩,⟨Z3801,Z7702,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4344 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,(R Z5496 u91 91),Z1054,Z1054⟩,⟨Z1960,(R Z6162 u116 116),Z1960,Z1960⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7025 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4935,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1217,Z5656,Z1217,Z1217⟩,⟨(R u43 Z2243 43),(R Z6442 u116 116),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3433,(R Z7249 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z609,(R Z5254 u117 117),Z609,Z609⟩,⟨Z1553,(R (R Z5778 u63 63) u127 127),Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6682 u104 104) u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3633,Z7531,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z840 65),Z5380,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1754,Z5982,Z1754,Z1754⟩,⟨(R (R Z2741 u54 54) u61 61),Z6884,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3840,(R (R Z7746 u28 28) u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4455 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,Z5521,Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z6218,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7084,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5001 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),Z5695,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,Z6492,Z2259,Z2259⟩,⟨Z3491,(R Z7278 u104 104),Z3491,Z3491⟩⟩,⟨⟨Z647,(R Z5294 u117 117),Z647,Z647⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5832 u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2548 121),Z6722,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3710,(R Z7596 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R Z888 u20 20),Z5409,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z6022 u116 116),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2857,Z6903,Z2857,Z2857⟩,⟨Z3878,(R Z7774 u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z247,Z4580,Z247,Z247⟩,⟨(R u7 Z1132 7),(R (R Z5565 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),Z6281,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),(R Z7133 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z446,(R Z5047 u117 117),Z446,Z446⟩,⟨Z1328,(R (R Z5716 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2308,(R Z6534 u28 28),Z2308,Z2308⟩,⟨Z3534,Z7337,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z716 7),(R Z5317 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1692 65),Z5854,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2617,(R Z6777 u116 116),Z2617,Z2617⟩,⟨Z3758,Z7654,Z3758,Z3758⟩⟩,⟨⟨Z915,(R Z5432 u91 91),Z915,Z915⟩,⟨(R u99 Z1853 99),Z6060,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R (R Z2904 u54 54) u64 64),Z6953,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨Z4116,Z7804,Z4116,Z4116⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4216,(R Z7813 u116 116),(R u1 Z4 1)⟩,⟨Z943,(R Z5444 u91 91),Z943,Z943⟩,⟨Z1874,Z6080,Z1874,Z1874⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6961 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z269,Z4644,Z269,Z269⟩,⟨(R u7 Z1143 7),(R (R Z5580 u63 63) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),Z6352,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3321,(R Z7147 u104 104),Z3321,Z3321⟩⟩,⟨⟨Z472,Z5054,Z472,Z472⟩,⟨Z1352,(R (R Z5737 u63 63) u127 127),Z1352,Z1352⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6552 u28 28) u104 104),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3551,(R Z7358 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z725 7),(R Z5324 u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5860,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u99 Z2651 99),Z6805,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3776,(R Z7676 u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4292,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z5472 u63 63) u91 91) u127 127),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1924,Z6128,Z1924,Z1924⟩,⟨(R u121 Z2954 121),(R (R Z6996 u28 28) u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4716 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,(R Z5639 u117 117),Z1182,Z1182⟩,⟨(R Z2183 u110 110),Z6406,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3373,(R Z7217 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z5221 u63 63) u91 91) u127 127),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1461,(R Z5764 u117 117),Z1461,Z1461⟩,⟨(R Z2425 u63 63),Z6614,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3610,Z7511,Z3610,Z3610⟩⟩,⟨⟨(R u80 Z800 80),Z5366,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1739,Z5942,Z1739,Z1739⟩,⟨Z2680,Z6857,Z2680,Z2680⟩,⟨Z3823,(R Z7728 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4367 u63 63) u91 91) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1074 u117 117),(R Z5501 u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1975 u110 110),Z6180,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7043 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z334,Z4949,Z334,Z334⟩,⟨Z1224,Z5664,Z1224,Z1224⟩,⟨(R u43 Z2248 43),(R Z6456 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3443,(R (R Z7255 u28 28) u116 116),Z3443,Z3443⟩⟩,⟨⟨Z625,(R (R Z5267 u63 63) u127 127),Z625,Z625⟩,⟨Z1564,(R Z5784 u117 117),Z1564,Z1564⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6698,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3665,Z7567,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z851 65),Z5395,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1759,(R Z5992 u28 28),Z1759,Z1759⟩,⟨(R u126 Z2813 126),Z6890,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3860,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4539 u117 117),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1112,Z5532,Z1112,Z1112⟩,⟨Z2041,Z6240,Z2041,Z2041⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7102 u104 104),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z5017 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z5701 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2280,Z6502,Z2280,Z2280⟩,⟨Z3503,Z7289,Z3503,Z3503⟩⟩,⟨⟨Z657,(R (R Z5302 u63 63) u127 127),Z657,Z657⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5837 u63 63) u127 127),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2582 u54 54),(R Z6743 u104 104),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3718,(R Z7633 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z899,(R (R (R Z5414 u63 63) u117 117) u127 127),Z899,Z899⟩,⟨Z1830,Z6032,Z1830,Z1830⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6912 u104 104),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4060,(R Z7785 u116 116),Z4060,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4239 u117 117),(R (R Z7835 u104 104) u116 116),(R u1 Z10 1)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5451 u91 91),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1888,(R Z6094 u116 116),Z1888,Z1888⟩,⟨(R u57 Z2939 57),Z6973,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z288,(R Z4660 u117 117),Z288,Z288⟩,⟨(R u7 Z1149 7),(R (R Z5585 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2131 u107 107),Z6360,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3331,(R Z7164 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z484,Z5198,Z484,Z484⟩,⟨Z1360,Z5741,Z1360,Z1360⟩,⟨Z2336,(R (R Z6562 u28 28) u116 116),Z2336,Z2336⟩,⟨Z3568,(R Z7375 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5339 u63 63) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1715,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1715,Z1715⟩,⟨Z2657,(R Z6840 u28 28),Z2657,Z2657⟩,⟨Z3783,(R Z7693 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4308,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5486 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1937,Z6136,Z1937,Z1937⟩,⟨(R u121 Z2958 121),Z7001,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4724,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1206,(R Z5647 u117 117),Z1206,Z1206⟩,⟨(R Z2188 u110 110),(R Z6412 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3380,(R Z7228 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u12 Z555 12),Z5233,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1485,Z5771,Z1485,Z1485⟩,⟨(R Z2449 u107 107),Z6664,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3616,(R Z7520 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z5371,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1744,Z5960,Z1744,Z1744⟩,⟨(R Z2691 u20 20),(R Z6869 u104 104),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3827,(R Z7737 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4392,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1079,(R Z5506 u91 91),Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6192,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3020 57),Z7054,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4960 u91 91),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1228,Z5670,Z1228,Z1228⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6472,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3451,(R Z7263 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z631,(R Z5273 u117 117),Z631,Z631⟩,⟨Z1581,(R (R Z5788 u63 63) u127 127),Z1581,Z1581⟩,⟨(R u57 Z2515 57),(R Z6709 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3677,(R Z7588 u28 28),Z3677,Z3677⟩⟩,⟨⟨Z859,Z5401,Z859,Z859⟩,⟨Z1763,Z6008,Z1763,Z1763⟩,⟨(R Z2821 u117 117),Z6895,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z3866,(R Z7765 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4551 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R (R Z5541 u63 63) u127 127),Z1121,Z1121⟩,⟨Z2052,Z6252,Z2052,Z2052⟩,⟨(R Z3120 u128 128),(R Z7113 u104 104),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5035 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5706 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6518,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3519,Z7309,Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5307 u117 117),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u80 Z1640 80),(R Z5843 u117 117),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2607 u116 116),Z6760,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3735,(R Z7641 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u84 Z904 84),(R Z5420 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1835,Z6046,Z1835,Z1835⟩,⟨Z2884,Z6920,Z2884,Z2884⟩,⟨Z4084,(R Z7790 u104 104),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4251 u63 63) u127 127),(R Z7845 u104 104),(R u1 Z17 1)⟩,⟨(R u84 Z1001 84),(R Z5459 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1898,Z6104,Z1898,Z1898⟩,⟨(R u57 Z2946 57),(R Z6980 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z292,(R Z4679 u117 117),Z292,Z292⟩,⟨(R u71 Z1165 71),Z5606,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2159 u46 46),Z6380,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3339,Z7176,Z3339,Z3339⟩⟩,⟨⟨(R Z488 u76 76),Z5206,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u84 Z1431 84),Z5745,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2345 u110 110),(R Z6584 u104 104),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3574,(R Z7491 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z748 71),Z5355,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1724,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1724,Z1724⟩,⟨Z2667,(R Z6845 u28 28),Z2667,Z2667⟩,⟨Z3795,Z7699,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4328 u91 91),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,(R Z5492 u91 91),Z1046,Z1046⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6152 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),(R Z7007 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4921,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1212,(R (R Z5651 u63 63) u127 127),Z1212,Z1212⟩,⟨(R u43 Z2212 43),(R Z6430 u104 104),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3386,(R Z7238 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R (R Z5246 u63 63) u127 127),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨(R Z1497 u94 94),(R Z5775 u117 117),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6674 u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3620,(R Z7527 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u1 Z814 1),Z5376,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1751,Z5976,Z1751,Z1751⟩,⟨Z2735,(R Z6879 u116 116),Z2735,Z2735⟩,⟨Z3833,(R Z7742 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4412,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5513,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6200,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z7062,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4978 u63 63) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1242 57),Z5691,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,Z6484,Z2256,Z2256⟩,⟨Z3458,Z7268,Z3458,Z3458⟩⟩,⟨⟨Z641,Z5285,Z641,Z641⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R Z5827 u63 63) u127 127),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u121 Z2541 121),Z6717,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3696,(R Z7593 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z882,Z5405,Z882,Z882⟩,⟨(R u99 Z1797 99),Z6016,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R Z2847 u63 63),(R Z6899 u116 116),(R Z2847 u63 63),(R Z2847 u63 63)⟩,⟨Z3875,(R Z7771 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4564,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5550 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2056,Z6272,Z2056,Z2056⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7128 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z5043 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1316,(R Z5713 u117 117),Z1316,Z1316⟩,⟨(R Z2294 u76 76),(R Z6528 u116 116),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3530,Z7332,Z3530,Z3530⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z5312 u63 63) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u1 Z1666 1),Z5850,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2612 u116 116),Z6770,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3741,(R Z7648 u28 28),Z3741,Z3741⟩⟩,⟨⟨Z908,(R Z5429 u91 91),Z908,Z908⟩,⟨(R Z1839 u35 35),Z6054,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R (R Z2899 u54 54) u64 64),Z6926,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨(R Z4108 u117 117),Z7795,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4272,(R Z7851 u116 116),(R u65 Z22 65)⟩,⟨(R u84 Z1008 84),(R Z5466 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1920 u117 117),Z6120,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2950 121),(R Z6990 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z296,(R (R Z4707 u63 63) u127 127),Z296,Z296⟩,⟨(R u71 Z1172 71),(R (R Z5616 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2164,(R Z6394 u116 116),Z2164,Z2164⟩,⟨Z3353,Z7203,Z3353,Z3353⟩⟩,⟨⟨(R Z492 u76 76),(R Z5214 u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5750,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2405,Z6597,Z2405,Z2405⟩,⟨Z3593,Z7506,Z3593,Z3593⟩⟩,⟨⟨(R u80 Z788 80),Z5360,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1734,Z5902,Z1734,Z1734⟩,⟨Z2672,(R Z6851 u104 104),Z2672,Z2672⟩,⟨Z3805,(R Z7703 u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4356 u91 91) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1060,(R Z5497 u91 91),Z1060,Z1060⟩,⟨Z1969,(R Z6164 u116 116),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7026,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4936 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1219 84),(R Z5659 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 Z2244 43),(R Z6444 u116 116),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3434,(R Z7251 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z615,Z5256,Z615,Z615⟩,⟨Z1554,(R Z5779 u117 117),Z1554,Z1554⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z6686 u104 104),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3635,(R Z7534 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5381 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z5984,Z1755,Z1755⟩,⟨(R (R Z2743 u54 54) u61 61),Z6885,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3841,(R (R Z7754 u28 28) u104 104),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4499 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,Z5524,Z1105,Z1105⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6224,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z3071,(R Z7085 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5006,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1251 57),Z5696,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u12 Z2260 12),(R Z6494 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3496,(R Z7283 u104 104),Z3496,Z3496⟩⟩,⟨⟨Z649,Z5296,Z649,Z649⟩,⟨Z1606,(R Z5833 u117 117),Z1606,Z1606⟩,⟨(R Z2556 u117 117),Z6723,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3712,Z7597,Z3712,Z3712⟩⟩,⟨⟨(R u84 Z891 84),Z5410,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R u99 (R Z1815 u67 67) 99) u107 107),(R Z6024 u116 116),(R (R u99 (R Z1815 u67 67) 99) u107 107),(R (R u99 (R Z1815 u67 67) 99) u107 107)⟩,⟨Z2858,Z6905,Z2858,Z2858⟩,⟨Z3879,Z7775,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z262,Z4584,Z262,Z262⟩,⟨(R u7 Z1135 7),(R (R Z5571 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6284,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R Z7135 u28 28) u116 116),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨(R u12 Z452 12),Z5049,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1336 u94 94),(R Z5728 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2310,(R Z6536 u28 28),Z2310,Z2310⟩,⟨Z3545,(R Z7343 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z719 7),(R Z5319 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1694 65),Z5855,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2620,Z6794,Z2620,Z2620⟩,⟨Z3759,Z7656,Z3759,Z3759⟩⟩,⟨⟨Z917,(R Z5436 u91 91),Z917,Z917⟩,⟨Z1859,(R Z6062 u28 28),Z1859,Z1859⟩,⟨Z2908,(R Z6954 u104 104),Z2908,Z2908⟩,⟨Z4192,(R Z7806 u116 116),Z4192,Z4192⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4223,(R Z7815 u116 116),(R u1 Z5 1)⟩,⟨(R u84 Z944 84),(R Z5446 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1876,(R Z6082 u104 104),Z1876,Z1876⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6965,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z270,(R (R Z4648 u63 63) u127 127),Z270,Z270⟩,⟨(R u7 Z1145 7),(R Z5581 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),Z6354,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3323,(R Z7150 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z473,(R (R Z5056 u63 63) u127 127),Z473,Z473⟩,⟨Z1353,Z5738,Z1353,Z1353⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6554 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3563,(R Z7359 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5325 u91 91),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1703 65),(R (R Z5861 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,(R Z6808 u28 28),Z2652,Z2652⟩,⟨Z3778,Z7682,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4300 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5482 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1925,(R Z6130 u28 28),Z1925,Z1925⟩,⟨(R u121 Z2955 121),(R Z6997 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1197,(R (R Z5642 u63 63) u127 127),Z1197,Z1197⟩,⟨(R Z2185 u110 110),Z6408,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3375,Z7223,Z3375,Z3375⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z5224,(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5766,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2429,(R Z6622 u116 116),Z2429,Z2429⟩,⟨Z3613,Z7513,Z3613,Z3613⟩⟩,⟨⟨(R u80 Z804 80),Z5367,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1740,Z5954,Z1740,Z1740⟩,⟨Z2683,(R Z6858 u104 104),Z2683,Z2683⟩,⟨Z3824,Z7729,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4368 u63 63) u91 91) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1075 u117 117),(R (R (R Z5502 u63 63) u91 91) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6184,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7044,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4950,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1225 84),Z5665,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6457,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3446,(R Z7256 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z626,Z5269,Z626,Z626⟩,⟨Z1565,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1565,Z1565⟩,⟨Z2507,(R Z6702 u116 116),Z2507,Z2507⟩,⟨Z3670,(R Z7568 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5396 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1760,Z5996,Z1760,Z1760⟩,⟨(R u126 Z2815 126),(R Z6891 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3861,(R (R Z7762 u28 28) u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4540 u117 117),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1114,Z5534,Z1114,Z1114⟩,⟨Z2042,Z6244,Z2042,Z2042⟩,⟨Z3107,Z7107,Z3107,Z3107⟩⟩,⟨⟨(R u65 Z418 65),Z5018,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5703 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2282,Z6512,Z2282,Z2282⟩,⟨Z3505,(R Z7290 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5304,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5839 u117 117),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u54 54),(R Z6754 u28 28),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3719,Z7634,Z3719,Z3719⟩⟩,⟨⟨(R u84 Z901 84),Z5415,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1831,Z6034,Z1831,Z1831⟩,⟨(R Z2876 u127 127),Z6914,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4064 u91 91),(R Z7787 u104 104),(R Z4064 u91 91),(R Z4064 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4240 u117 117),Z7837,(R u1 Z13 1)⟩,⟨(R u84 Z997 84),(R (R (R Z5453 u63 63) u91 91) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1893,(R Z6096 u116 116),Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z6974,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z289,Z4664,Z289,Z289⟩,⟨(R u71 Z1158 71),(R (R Z5586 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,(R Z6362 u28 28),Z2136,Z2136⟩,⟨Z3333,(R (R Z7165 u104 104) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z485,Z5200,Z485,Z485⟩,⟨(R Z1363 u28 28),(R (R Z5742 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2339,(R Z6566 u28 28),Z2339,Z2339⟩,⟨Z3569,(R Z7383 u104 104),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5351 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1718,Z5866,Z1718,Z1718⟩,⟨(R u99 Z2658 99),(R Z6842 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3784,(R (R Z7695 u28 28) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4309 u63 63) u127 127),Z35,Z35⟩,⟨Z1023,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1023,Z1023⟩,⟨(R (R Z1945 u46 46) u54 54),Z6138,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2959 121),Z7003,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4729 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1207 u20 20),(R Z5648 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u43 Z2196 43),Z6414,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3382,Z7232,Z3382,Z3382⟩⟩,⟨⟨(R u12 Z561 12),(R (R Z5234 u63 63) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1487,Z5772,Z1487,Z1487⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6666 u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3617,Z7521,Z3617,Z3617⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5372 u63 63) u127 127),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1746,Z5964,Z1746,Z1746⟩,⟨(R Z2692 u20 20),(R Z6872 u116 116),(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3829,(R Z7738 u28 28),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4396,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1082,(R (R (R Z5507 u63 63) u91 91) u127 127),Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R Z6193 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7056,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4963 u91 91),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1232,(R (R Z5671 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2253,(R Z6474 u104 104),Z2253,Z2253⟩,⟨Z3452,Z7264,Z3452,Z3452⟩⟩,⟨⟨Z632,Z5274,Z632,Z632⟩,⟨Z1582,Z5821,Z1582,Z1582⟩,⟨(R u57 Z2518 57),(R Z6710 u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3689,(R Z7589 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z864,(R (R Z5402 u63 63) u127 127),Z864,Z864⟩,⟨Z1764,(R Z6010 u104 104),Z1764,Z1764⟩,⟨Z2825,(R Z6896 u104 104),Z2825,Z2825⟩,⟨Z3868,(R (R Z7766 u28 28) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4552 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),Z5545,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2053,(R Z6254 u28 28),Z2053,Z2053⟩,⟨(R Z3121 u116 116),(R Z7118 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),(R Z5038 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5707 u63 63) u127 127),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6522,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3521,(R Z7310 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u80 Z679 80),(R Z5308 u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1649 80),Z5844,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R Z2608 u116 116),Z6761,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3737,Z7642,Z3737,Z3737⟩⟩,⟨⟨(R u84 Z905 84),(R Z5423 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1836,Z6048,Z1836,Z1836⟩,⟨Z2885,Z6921,Z2885,Z2885⟩,⟨Z4092,Z7791,Z4092,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4252 u63 63) u127 127),(R (R Z7846 u104 104) u116 116),(R u1 Z18 1)⟩,⟨(R u84 Z1002 84),(R Z5462 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1899,Z6108,Z1899,Z1899⟩,⟨(R u57 Z2947 57),Z6981,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z293,Z4683,Z293,Z293⟩,⟨(R u71 Z1167 71),(R (R Z5607 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2160,(R Z6382 u104 104),Z2160,Z2160⟩,⟨Z3341,(R Z7178 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z5207 u63 63) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1433,(R (R Z5746 u63 63) u127 127),Z1433,Z1433⟩,⟨(R Z2346 u110 110),Z6592,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3579,Z7501,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z749 71),Z5356,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1726,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1726,Z1726⟩,⟨Z2668,(R (R Z6846 u28 28) u116 116),Z2668,Z2668⟩,⟨Z3799,(R Z7700 u104 104),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4332 u91 91),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1049,Z1049⟩,⟨Z1956,Z6154,Z1956,Z1956⟩,⟨(R u121 Z2963 121),(R Z7011 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4927,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1213 84),(R (R Z5652 u63 63) u127 127),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u43 (R Z2213 u35 35) 43),(R Z6432 u104 104),(R u43 (R Z2213 u35 35) 43),(R u43 (R Z2213 u35 35) 43)⟩,⟨Z3388,Z7244,Z3388,Z3388⟩⟩,⟨⟨Z599,Z5247,Z599,Z599⟩,⟨(R Z1498 u94 94),Z5776,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2454,(R Z6677 u104 104),Z2454,Z2454⟩,⟨Z3621,(R (R Z7529 u28 28) u116 116),Z3621,Z3621⟩⟩,⟨⟨(R u1 Z817 1),(R Z5378 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,Z5978,Z1752,Z1752⟩,⟨Z2738,(R Z6881 u116 116),Z2738,Z2738⟩,⟨Z3835,(R (R Z7743 u28 28) u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z87,Z4416,Z87,Z87⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5517 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6212,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z7063 u104 104),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4990 u63 63) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1244 57),(R (R Z5692 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u12 Z2257 12),(R Z6486 u116 116),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3488,Z7269,Z3488,Z3488⟩⟩,⟨⟨Z644,Z5290,Z644,Z644⟩,⟨(R Z1603 u127 127),Z5830,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2542 121),Z6719,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3707,(R Z7594 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R Z885 u20 20),Z5406,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u99 Z1803 99),Z6018,(R u99 Z1803 99),(R u99 Z1803 99)⟩,⟨(R Z2849 u63 63),Z6900,(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨Z3876,Z7772,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4575 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),(R Z5562 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2083,(R Z6276 u104 104),Z2083,Z2083⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z7129 u28 28),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z436,Z5045,Z436,Z436⟩,⟨Z1317,Z5714,Z1317,Z1317⟩,⟨Z2295,Z6530,Z2295,Z2295⟩,⟨Z3531,(R Z7333 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5315 u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1680 u35 35),(R (R Z5851 u63 63) u127 127),(R Z1680 u35 35),(R Z1680 u35 35)⟩,⟨Z2613,Z6771,Z2613,Z2613⟩,⟨Z3754,(R (R Z7650 u28 28) u116 116),Z3754,Z3754⟩⟩,⟨⟨Z909,(R (R (R Z5430 u63 63) u91 91) u127 127),Z909,Z909⟩,⟨(R u99 Z1846 99),Z6056,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6947,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨Z4112,(R Z7796 u116 116),Z4112,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4276,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1010 84),(R (R Z5469 u91 91) u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1921 u117 117),Z6122,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2951 121),(R Z6992 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z297,(R Z4711 u117 117),Z297,Z297⟩,⟨(R u71 Z1174 71),(R Z5628 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2166,Z6398,Z2166,Z2166⟩,⟨Z3357,Z7204,Z3357,Z3357⟩⟩,⟨⟨Z493,(R Z5215 u91 91),Z493,Z493⟩,⟨Z1447,(R (R Z5751 u63 63) u127 127),Z1447,Z1447⟩,⟨(R u43 Z2406 43),Z6598,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3596,(R Z7507 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u80 Z794 80),Z5361,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1735,Z5906,Z1735,Z1735⟩,⟨Z2674,Z6852,Z2674,Z2674⟩,⟨Z3806,(R Z7707 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4359 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1070,(R (R (R Z5498 u63 63) u91 91) u127 127),Z1070,Z1070⟩,⟨(R (R Z1971 u104 104) u110 110),Z6166,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7036 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4941,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1220 84),Z5660,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u43 Z2245 43),Z6448,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3437,(R (R Z7252 u28 28) u104 104),Z3437,Z3437⟩⟩,⟨⟨Z620,(R (R Z5257 u63 63) u127 127),Z620,Z620⟩,⟨Z1555,Z5780,Z1555,Z1555⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z6688 u104 104),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3641,(R Z7537 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u65 Z845 65),Z5390,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,Z5986,Z1756,Z1756⟩,⟨(R (R Z2744 u54 54) u61 61),Z6887,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3854,(R Z7755 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z141,Z4504,Z141,Z141⟩,⟨Z1106,Z5529,Z1106,Z1106⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z6226 u116 116),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R Z3092 u64 64),(R Z7090 u104 104),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z387,(R Z5008 u117 117),Z387,Z387⟩,⟨(R u121 Z1268 121),(R (R Z5697 u63 63) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u12 Z2261 12),(R Z6496 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3498,(R (R Z7285 u104 104) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z650,(R (R Z5297 u63 63) u127 127),Z650,Z650⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5834 u63 63) u117 117) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2560,Z6725,Z2560,Z2560⟩,⟨Z3713,(R Z7603 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R u84 Z892 84),(R (R Z5411 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u107 107),Z6026,(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R u99 (R Z1816 u67 67) 99) u107 107)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6906,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z3881,(R Z7782 u104 104),Z3881,Z3881⟩⟩⟩,⟨⟨⟨Z265,(R (R Z4588 u63 63) u127 127),Z265,Z265⟩,⟨(R u7 Z1137 7),Z5575,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2100 57),(R Z6286 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3317,(R Z7136 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z453 12),(R (R Z5050 u63 63) u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1337 u94 94),Z5730,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2313,(R Z6538 u28 28),Z2313,Z2313⟩,⟨Z3546,Z7344,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z720 7),(R Z5320 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1695 65),(R (R Z5856 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2626,Z6795,Z2626,Z2626⟩,⟨Z3760,Z7657,Z3760,Z3760⟩⟩,⟨⟨(R Z938 u20 20),(R Z5441 u91 91),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6064 u28 28),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6955,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,⟨(R Z4196 u91 91),(R Z7808 u104 104),(R Z4196 u91 91),(R Z4196 u91 91)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4224,(R Z7817 u116 116),(R u1 Z6 1)⟩,⟨(R u84 Z947 84),(R Z5447 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1879,(R Z6084 u104 104),Z1879,Z1879⟩,⟨(R u57 Z2935 57),Z6971,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z271,Z4652,Z271,Z271⟩,⟨(R u7 Z1146 7),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),Z6356,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3325,(R Z7158 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z476,(R Z5193 u91 91),Z476,Z476⟩,⟨Z1358,(R Z5739 u117 117),Z1358,Z1358⟩,⟨Z2332,(R Z6558 u28 28),Z2332,Z2332⟩,⟨Z3564,Z7367,Z3564,Z3564⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5326 u63 63) u91 91) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1704 65),(R (R Z5862 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u99 Z2655 99),Z6818,(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3780,(R Z7688 u28 28),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4304,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5483 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1928,(R Z6132 u28 28),Z1928,Z1928⟩,⟨(R u121 Z2956 121),(R (R Z6999 u28 28) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1203 u20 20),(R Z5643 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2186,(R Z6409 u28 28),Z2186,Z2186⟩,⟨Z3376,(R Z7225 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u12 Z548 12),Z5225,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5767 u63 63) u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2431,Z6628,Z2431,Z2431⟩,⟨Z3614,(R Z7517 u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5369 u117 117),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1741,Z5956,Z1741,Z1741⟩,⟨(R Z2689 u20 20),Z6859,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3825,(R Z7732 u116 116),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4380,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1076,(R (R Z5504 u91 91) u117 117),Z1076,Z1076⟩,⟨Z1977,Z6188,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7047,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4951 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1226 84),(R Z5668 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2250 43),Z6460,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3447,Z7261,Z3447,Z3447⟩⟩,⟨⟨Z628,Z5270,Z628,Z628⟩,⟨(R Z1578 u63 63),Z5786,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2509 57),(R Z6704 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3674,Z7572,Z3674,Z3674⟩⟩,⟨⟨(R u65 Z854 65),(R Z5399 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1761,Z5998,Z1761,Z1761⟩,⟨(R u126 Z2816 126),Z6892,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3863,(R Z7763 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z194,Z4544,Z194,Z194⟩,⟨Z1115,Z5539,Z1115,Z1115⟩,⟨Z2044,Z6245,Z2044,Z2044⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7108 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z5019,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1282 u91 91),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2285,(R Z6514 u104 104),Z2285,Z2285⟩,⟨Z3506,(R Z7292 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5305,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1637,Z5841,Z1637,Z1637⟩,⟨(R Z2586 u54 54),Z6755,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3722,Z7637,Z3722,Z3722⟩⟩,⟨⟨(R u84 Z902 84),(R (R Z5416 u63 63) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1832,Z6036,Z1832,Z1832⟩,⟨(R (R Z2877 u117 117) u127 127),Z6918,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4068,(R Z7788 u104 104),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4243,(R Z7843 u104 104),(R u1 Z15 1)⟩,⟨(R u84 Z998 84),(R Z5454 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1895,Z6100,Z1895,Z1895⟩,⟨(R u57 Z2941 57),Z6976,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z290,Z4668,Z290,Z290⟩,⟨(R u71 Z1161 71),(R (R Z5597 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,(R Z6364 u28 28),Z2151,Z2151⟩,⟨Z3335,(R Z7166 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z486,Z5202,Z486,Z486⟩,⟨(R Z1364 u28 28),(R Z5743 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2342 u110 110),(R Z6568 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3570,(R (R Z7390 u104 104) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z745 71),Z5352,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1720,(R (R Z5867 u63 63) u127 127),Z1720,Z1720⟩,⟨(R u99 Z2659 99),(R (R Z6843 u28 28) u104 104),(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3787,(R Z7696 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4311 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,(R (R Z5490 u91 91) u117 117),Z1032,Z1032⟩,⟨(R Z1946 u46 46),Z6148,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u121 Z2960 121),(R Z7004 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4731 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1208 u20 20),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u43 Z2202 43),Z6416,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3384,Z7234,Z3384,Z3384⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),Z5239,(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨(R Z1495 u94 94),(R (R Z5773 u63 63) u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2451 u127 127),(R Z6668 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3618,(R Z7525 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z5374,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1749,Z5968,Z1749,Z1749⟩,⟨Z2731,(R Z6874 u104 104),Z2731,Z2731⟩,⟨Z3830,(R (R Z7739 u28 28) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4400,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1088,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1992 7),(R Z6194 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3022 57),Z7057,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4964 u91 91),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,Z5680,Z1235,Z1235⟩,⟨Z2254,(R Z6476 u104 104),Z2254,Z2254⟩,⟨Z3454,Z7266,Z3454,Z3454⟩⟩,⟨⟨Z635,Z5275,Z635,Z635⟩,⟨(R Z1600 u91 91),(R (R Z5822 u63 63) u127 127),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u57 Z2524 57),(R Z6712 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3690,(R Z7591 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z869,Z5403,Z869,Z869⟩,⟨(R u99 Z1792 99),(R Z6012 u104 104),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨Z2826,Z6897,Z2826,Z2826⟩,⟨Z3873,(R Z7767 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4561,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),Z5548,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2054,(R Z6256 u28 28),Z2054,Z2054⟩,⟨(R (R Z3123 u116 116) u128 128),Z7119,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z5040,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1312 u28 28),Z5709,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6524,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3524,Z7320,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5846 u63 63) u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2610 u116 116),(R Z6762 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3738,(R Z7643 u28 28),Z3738,Z3738⟩⟩,⟨⟨(R u84 Z906 84),(R Z5424 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1837,Z6050,Z1837,Z1837⟩,⟨Z2888,(R Z6922 u28 28),Z2888,Z2888⟩,⟨Z4100,(R Z7792 u116 116),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4256 u91 91),(R (R Z7848 u104 104) u116 116),(R u65 Z20 65)⟩,⟨(R u84 Z1004 84),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1902,Z6114,Z1902,Z1902⟩,⟨(R (R u57 Z2948 57) u61 61),Z6983,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z294,Z4684,Z294,Z294⟩,⟨(R u71 Z1169 71),Z5614,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2161 u46 46),(R Z6384 u104 104),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3351,Z7179,Z3351,Z3351⟩⟩,⟨⟨(R Z490 u76 76),(R Z5208 u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u84 Z1435 84),(R Z5748 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2401,(R Z6594 u116 116),Z2401,Z2401⟩,⟨Z3589,(R Z7502 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z751 71),Z5357,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1729,(R (R Z5872 u63 63) u127 127),Z1729,Z1729⟩,⟨Z2669,Z6848,Z2669,Z2669⟩,⟨Z3800,Z7701,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4340 u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1051,(R Z5494 u91 91),Z1051,Z1051⟩,⟨Z1957,Z6160,Z1957,Z1957⟩,⟨(R u121 Z2964 121),Z7012,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4933 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1215 84),Z5655,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2242,Z6440,Z2242,Z2242⟩,⟨Z3390,(R Z7248 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z606,Z5251,Z606,Z606⟩,⟨Z1499,Z5777,Z1499,Z1499⟩,⟨Z2459,(R Z6680 u104 104),Z2459,Z2459⟩,⟨Z3632,(R Z7530 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R u1 Z823 1),Z5379,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,Z5980,Z1753,Z1753⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6883 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3837,(R Z7745 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4420 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5520 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u71 Z2018 71),(R Z6216 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),Z7083,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5000,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u57 Z1245 57),Z5693,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u12 Z2258 12),(R Z6488 u116 116),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3489,(R Z7270 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z646,(R (R Z5291 u63 63) u127 127),Z646,Z646⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5831 u63 63) u127 127),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u121 Z2547 121),Z6720,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,(R (R Z7595 u28 28) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z5407 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u107 107),Z6020,(R (R u99 (R Z1813 u67 67) 99) u107 107),(R (R u99 (R Z1813 u67 67) 99) u107 107)⟩,⟨(R Z2850 u63 63),Z6901,(R Z2850 u63 63),(R Z2850 u63 63)⟩,⟨Z3877,Z7773,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4576 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z5563,Z1129,Z1129⟩,⟨(R u57 (R u43 Z2086 43) 57),Z6280,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u126 Z3197 126),(R (R Z7132 u28 28) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z440,(R (R Z5046 u63 63) u127 127),Z440,Z440⟩,⟨Z1322,Z5715,Z1322,Z1322⟩,⟨Z2306,Z6532,Z2306,Z2306⟩,⟨Z3533,Z7334,Z3533,Z3533⟩⟩,⟨⟨Z705,(R Z5316 u91 91),Z705,Z705⟩,⟨(R u99 (R u65 Z1689 65) 99),(R (R Z5852 u63 63) u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2614,(R Z6774 u104 104),Z2614,Z2614⟩,⟨Z3756,Z7652,Z3756,Z3756⟩⟩,⟨⟨Z910,(R Z5431 u91 91),Z910,Z910⟩,⟨(R u99 Z1848 99),Z6058,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6950,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4115,(R Z7803 u104 104),Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4284,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1013 84),(R Z5470 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1922 u117 117),Z6124,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2952 121),(R Z6993 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z298,(R Z4712 u117 117),Z298,Z298⟩,⟨(R u71 Z1175 71),(R (R Z5631 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2171,Z6400,Z2171,Z2171⟩,⟨Z3359,(R Z7205 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),(R (R Z5218 u91 91) u117 117),(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1458,(R (R Z5752 u63 63) u127 127),Z1458,Z1458⟩,⟨(R u43 Z2408 43),Z6600,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3608,Z7508,Z3608,Z3608⟩⟩,⟨⟨(R u80 Z798 80),(R (R Z5362 u63 63) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1736,Z5918,Z1736,Z1736⟩,⟨Z2677,Z6853,Z2677,Z2677⟩,⟨Z3808,(R Z7710 u116 116),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4360 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1072 u117 117),(R (R Z5499 u91 91) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6168,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7037,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4946,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1221 84),Z5661,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z6450,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z3439,(R Z7253 u28 28),Z3439,Z3439⟩⟩,⟨⟨Z621,(R Z5264 u117 117),Z621,Z621⟩,⟨Z1556,Z5781,Z1556,Z1556⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6690,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3656,(R Z7541 u104 104),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z847 65),(R Z5393 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,Z5988,Z1757,Z1757⟩,⟨(R u126 Z2809 126),Z6888,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3858,(R (R Z7759 u28 28) u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4524,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1108,Z5530,Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z6228 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7095,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z5010,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),Z5699,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u12 Z2262 12),Z6498,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3500,Z7287,Z3500,Z3500⟩⟩,⟨⟨Z651,(R Z5299 u117 117),Z651,Z651⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5835,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2576,(R Z6726 u104 104),Z2576,Z2576⟩,⟨Z3715,(R Z7607 u104 104),Z3715,Z3715⟩⟩,⟨⟨(R u84 Z894 84),(R Z5412 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u107 107),Z6028,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R u99 (R Z1817 u67 67) 99) u107 107)⟩,⟨(R (R Z2873 u117 117) u127 127),Z6909,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z3966,Z7783,Z3966,Z3966⟩⟩⟩,⟨⟨⟨Z267,Z4624,Z267,Z267⟩,⟨(R u7 Z1139 7),(R (R Z5576 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2102 57),(R Z6288 u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3318,(R Z7140 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z456 12),(R Z5052 u117 117),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1339 u94 94),(R (R Z5731 u63 63) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6548 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3547,(R Z7354 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z722 7),(R Z5321 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5858 u117 117),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2631,(R Z6796 u28 28),Z2631,Z2631⟩,⟨Z3762,(R Z7658 u116 116),Z3762,Z3762⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5442 u63 63) u91 91) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,Z6066,Z1871,Z1871⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6957 u116 116),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,⟨Z4200,(R Z7809 u104 104),Z4200,Z4200⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32463 ok32463)
