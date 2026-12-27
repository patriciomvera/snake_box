import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s28763 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16644104312) (lf 90117) (lf 90117)) (node (lf 12416589989) (lf 123158187999296) (lf 12416589989) (lf 12416589989)) (node (lf 8043708269824413548682) (lf 1130512370872401982) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007251) (lf 7969885243834116915238) (lf 2007251) (lf 2007251))) (node (node (lf 42334217805837) (lf 15704719466) (lf 42334217805837) (lf 42334217805837)) (node (lf 132504104607919) (lf 16643981398) (lf 132504104607919) (lf 132504104607919)) (node (lf 134154714497220) (lf 7969732104954111623176) (lf 134154714497220) (lf 134154714497220)) (lf 3178761)) (node (node (lf 100615582834835) (lf 9150449846254446313516) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 1130534357481406472) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 972854491231813644) (lf 1843297) (lf 1843297)) (lf 3211601)) (node (node (lf 14966841503) (lf 8633913996089433210934) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 138001997414432) (lf 15235326147) (lf 15235326147)) (node (lf 61030076801099) (lf 7969885235038023893014) (lf 61030076801099) (lf 61030076801099)) (lf 954862086109429812))) (node (node (node (lf 1204363) (lf 11543969836) (lf 1204363) (lf 1204363)) (node (lf 90068884532267570048622602) (lf 8634085144969901506636) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062962225558880396) (lf 1130534363252768862) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007221) (lf 7305793455477668479024) (lf 2007221) (lf 2007221))) (node (node (lf 7527046286980976582794) (lf 100066027552796) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3959873587) (lf 9150639026026098540640) (lf 3959873587) (lf 3959873587)) (node (lf 8120901719) (lf 7231916385199915925512) (lf 8120901719) (lf 8120901719)) (lf 3293455)) (node (node (lf 50031738724379) (lf 119858310889516) (lf 50031738724379) (lf 50031738724379)) (node (lf 34088820293658) (lf 137998775795732) (lf 34088820293658) (lf 34088820293658)) (node (lf 7181459523) (lf 8191246158425383026700) (lf 7181459523) (lf 7181459523)) (lf 9060401163)) (node (node (lf 11208532131) (lf 123157516910646) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 1103500666968145956) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906726061) (lf 999900282681540634) (lf 15906726061) (lf 15906726061)) (lf 1053944576715079738))) (node (node (node (lf 4630814725) (lf 12886147136) (lf 4630814725) (lf 4630814725)) (node (lf 129753983254668) (lf 1117009263874195540) (lf 129753983254668) (lf 129753983254668)) (node (lf 14966972615) (lf 101164196724744) (lf 14966972615) (lf 14966972615)) (node (lf 16712130777) (lf 1071965575314260038) (lf 16712130777) (lf 16712130777))) (node (node (lf 1695879) (lf 1008892084881113116) (lf 1695879) (lf 1695879)) (node (lf 134152768102578) (lf 136354877866086) (lf 134152768102578) (lf 134152768102578)) (node (lf 52232909905947) (lf 7305793433487435923464) (lf 52232909905947) (lf 52232909905947)) (lf 3211553)) (node (node (lf 8043618172539944263818) (lf 105565196386356) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405487) (lf 1130493676490096662) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789637) (lf 101166075904020) (lf 15369789637) (lf 15369789637)) (lf 123155503964256)) (node (node (lf 12148121765) (lf 8412670162993851039802) (lf 12148121765) (lf 12148121765)) (node (lf 113263053914246) (lf 1130534359494672422) (lf 113263053914246) (lf 113263053914246)) (node (lf 13503521126143398363182) (lf 130854232637472) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 119856096297046))) (node (node (node (lf 1630343) (lf 1245270) (lf 1630343) (lf 1630343)) (node (lf 12819226791) (lf 128657088397396) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 828747002958528520) (lf 14698586323) (lf 14698586323)) (node (lf 17249018081) (lf 8191327254005001420868) (lf 17249018081) (lf 17249018081))) (node (node (lf 14161207443) (lf 131951865233436) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 137997836435464) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034775) (lf 891789696731086860) (lf 53332690034775) (lf 53332690034775)) (lf 3178801)) (node (node (lf 1302559) (lf 9150566944242804670516) (lf 1302559) (lf 1302559)) (node (lf 4362469408) (lf 1130500273828397082) (lf 4362469408) (lf 4362469408)) (node (lf 16577781959) (lf 999907975236206612) (lf 16577781959) (lf 16577781959)) (lf 819749699509993516)) (node (node (lf 88859811120685952352403462) (lf 9150639005135377612858) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979639883) (lf 1130514568956166192) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192107185) (lf 999900283352629284) (lf 132507192107185) (lf 132507192107185)) (lf 15033491552)))) (node (node (node (node (lf 286739) (lf 954848893110747164) (lf 286739) (lf 286739)) (node (lf 1515685) (lf 128655746220096) (lf 1515685) (lf 1515685)) (node (lf 8634058124478159274122) (lf 1103490773510832196) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2023635) (lf 972874282441244714) (lf 2023635) (lf 2023635))) (node (node (lf 95117487743109) (lf 6641602571436743295004) (lf 95117487743109) (lf 95117487743109)) (node (lf 106114751766673) (lf 8634112174264247173210) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106488855) (lf 7010510420318724866056) (lf 48934106488855) (lf 48934106488855)) (lf 3293449)) (node (node (lf 819738705199775878) (lf 112161729380396) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115288703129) (lf 1130493675819008012) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332622901280) (lf 7305658327697637818380) (lf 53332622901280) (lf 53332622901280)) (lf 3318163)) (node (node (lf 53330676293661) (lf 918834385313693750) (lf 53330676293661) (lf 53330676293661)) (node (lf 14161633475) (lf 1103473179177041956) (lf 14161633475) (lf 14161633475)) (node (lf 60480320979018) (lf 792718200034033690) (lf 60480320979018) (lf 60480320979018)) (lf 1080962874132037643))) (node (node (node (lf 1597587) (lf 12080840756) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 8634103159368411021388) (lf 26941055131661) (lf 26941055131661)) (node (lf 647239) (lf 630578716770140168) (lf 647239) (lf 647239)) (node (lf 8121147447) (lf 909831590682116158) (lf 8121147447) (lf 8121147447))) (node (node (lf 647199) (lf 102265050841116) (lf 647199) (lf 647199)) (node (lf 12148170899) (lf 136354475212896) (lf 12148170899) (lf 12148170899)) (node (lf 8120967257) (lf 855785093397463048) (lf 8120967257) (lf 8120967257)) (lf 3277077)) (node (node (lf 85232590831888008332066826) (lf 8634103141776224976940) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 137451705688218) (lf 137999849668628) (lf 137451705688218) (lf 137451705688218)) (node (lf 15369789603) (lf 84665214124052) (lf 15369789603) (lf 15369789603)) (lf 85772108619804)) (node (node (lf 1017911383462019235) (lf 9150611981338590085174) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1026937276964839618) (lf 1130534359360454692) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906676941) (lf 8191246166121964421146) (lf 15906676941) (lf 15906676941)) (lf 1026926277217255488))) (node (node (node (lf 11074117765) (lf 1080976070956417100) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 119860995244116) (lf 3288719399) (lf 3288719399)) (node (lf 794703) (lf 999873890375335944) (lf 794703) (lf 794703)) (node (lf 16711884985) (lf 1071975470918910040) (lf 16711884985) (lf 16711884985))) (node (node (lf 7600842271574581133446) (lf 9150566931048665137180) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638307680295) (lf 1103458883646619656) (lf 34638307680295) (lf 34638307680295)) (node (lf 51683154083866) (lf 8191246156226359771144) (lf 51683154083866) (lf 51683154083866)) (lf 3195173)) (node (node (lf 18143888236565) (lf 8412634130898297126964) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309487) (lf 134702523662358) (lf 105015911309487) (lf 105015911309487)) (node (lf 9003074083391570215076) (lf 101166881308692) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 136349643497592)) (node (node (lf 15369412773) (lf 12482953274) (lf 15369412773) (lf 15369412773)) (node (lf 1035941177349128326) (lf 138001863180330) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132507192090799) (lf 972885277557686304) (lf 132507192090799) (lf 132507192090799)) (lf 136348502523990))) (node (node (node (lf 10268778629) (lf 14630977626) (lf 10268778629) (lf 10268778629)) (node (lf 1450033) (lf 14630469718) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 738665108095631368) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 8191327255104513048646) (lf 17248821441) (lf 17248821441))) (node (node (lf 29139004465171) (lf 8412526040109193527340) (lf 29139004465171) (lf 29139004465171)) (node (lf 9076653869361651925158) (lf 138001058430984) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909938719) (lf 1071933684510261260) (lf 52232909938719) (lf 52232909938719)) (lf 3309873)) (node (node (lf 6375612447) (lf 9150593965840568942644) (lf 6375612447) (lf 6375612447)) (node (lf 106115624272048) (lf 1130512368456482842) (lf 106115624272048) (lf 106115624272048)) (node (lf 9076870067985174806694) (lf 7305649325995941199894) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 981879286095626284)) (node (node (lf 15503646887) (lf 7822338327135587500096) (lf 15503646887) (lf 15503646887)) (node (lf 99740291233317385855918090) (lf 138001461477438) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 17248952497) (lf 101166210170918) (lf 17248952497) (lf 17248952497)) (lf 1117018060974129252)))) (node (node (node (node (lf 1106053) (lf 1080949682677350428) (lf 1106053) (lf 1106053)) (node (lf 1450121) (lf 8634031101774372962380) (lf 1450121) (lf 1450121)) (node (lf 5167947789) (lf 1103492972668338246) (lf 5167947789) (lf 5167947789)) (node (lf 2056371) (lf 972881979022753834) (lf 2056371) (lf 2056371))) (node (node (lf 112711552868493) (lf 8633850931400998748188) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174817457) (lf 128657491050586) (lf 16174817457) (lf 16174817457)) (node (lf 65426780905495) (lf 7969741112153366380552) (lf 65426780905495) (lf 65426780905495)) (lf 3244301)) (node (node (lf 119309428007063) (lf 8855392013067104190508) (lf 119309428007063) (lf 119309428007063)) (node (lf 136901614280857) (lf 1130500272888872972) (lf 136901614280857) (lf 136901614280857)) (node (lf 140752589668568) (lf 828759097855049740) (lf 140752589668568) (lf 140752589668568)) (lf 3285391)) (node (node (lf 1297089473536073758) (lf 116560447045686) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 55530505150531) (lf 134702523777060) (lf 55530505150531) (lf 55530505150531)) (node (lf 9224444023324234498250) (lf 972862187813208090) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 918834388870463542))) (node (node (node (lf 872488965) (lf 954865385785163834) (lf 872488965) (lf 872488965)) (node (lf 24741830492172) (lf 8855491109851092566092) (lf 24741830492172) (lf 24741830492172)) (node (lf 6375989323) (lf 7231754255613330292744) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 891820490707484740) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 7822338307344378200092) (lf 1302673) (lf 1302673)) (node (lf 12550824099) (lf 9150639028225121796196) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930329) (lf 972878683709308936) (lf 136904298930329) (lf 136904298930329)) (lf 3277079)) (node (node (lf 120407194837147) (lf 126455380754476) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738356244535) (lf 134703462531092) (lf 35738356244535) (lf 35738356244535)) (node (lf 15772442819) (lf 891797393312530452) (lf 15772442819) (lf 15772442819)) (lf 98966248153140)) (node (node (lf 55528894275589) (lf 128655075131446) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670172895966150788) (lf 138001058676774) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1957999) (lf 891803990382395424) (lf 1957999) (lf 1957999)) (lf 981896878281670732))) (node (node (node (lf 1105927) (lf 1035944472729141332) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 8634103163766457532500) (lf 4228243499) (lf 4228243499)) (node (lf 7584096333) (lf 6493929528659879837704) (lf 7584096333) (lf 7584096333)) (node (lf 2056379) (lf 8781532989073698357310) (lf 2056379) (lf 2056379))) (node (node (lf 96766755176584) (lf 8486529180390187106332) (lf 96766755176584) (lf 96766755176584)) (node (lf 65424633159703) (lf 1130488177992351752) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245001371) (lf 693631310173995020) (lf 122610245001371) (lf 122610245001371)) (lf 3227943)) (node (node (lf 17594132414484) (lf 112162266251316) (lf 17594132414484) (lf 17594132414484)) (node (lf 864796144299262110) (lf 1130512368188047382) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 65428391780423) (lf 108863999754260) (lf 65428391780423) (lf 65428391780423)) (lf 810733703893778460)) (node (node (lf 125906229436549) (lf 119859250413626) (lf 125906229436549) (lf 125906229436549)) (node (lf 581641) (lf 138003608223786) (lf 581641) (lf 581641)) (node (lf 1080995317913796782) (lf 828753601907441700) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 1008926169741606923))) (node (node (node (lf 221195) (lf 1035953268822163556) (lf 221195) (lf 221195)) (node (lf 11216124835161333678124) (lf 1053967664244621398) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 48933972254741) (lf 882780298318970888) (lf 48933972254741) (lf 48933972254741)) (lf 3219847)) (node (node (lf 46732801187861) (lf 7084369473998944649260) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653868811560468630) (lf 1103490769484300296) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195727) (lf 828747003226963980) (lf 123710025195727) (lf 123710025195727)) (lf 3350935)) (node (node (lf 4228112407) (lf 125356405981236) (lf 4228112407) (lf 4228112407)) (node (lf 140750441873584) (lf 137999715434528) (lf 140750441873584) (lf 140750441873584)) (node (lf 16712081639) (lf 882806692101259286) (lf 16712081639) (lf 16712081639)) (lf 1116987274648551468)) (node (node (lf 11208532105) (lf 8634031095177303195712) (lf 11208532105) (lf 11208532105)) (node (lf 129206509478091) (lf 138002266783818) (lf 129206509478091) (lf 129206509478091)) (node (lf 974899) (lf 891813892429758502) (lf 974899) (lf 974899)) (lf 1053968763756265479)))) (node (node (node (node (lf 1597573) (lf 837764098891923500) (lf 1597573) (lf 1597573)) (node (lf 58827831877675) (lf 13690912844) (lf 58827831877675) (lf 58827831877675)) (node (lf 130305886822541) (lf 1130534361642156102) (lf 130305886822541) (lf 130305886822541)) (node (lf 9224480056518695862450) (lf 891813893100847152) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 112711552966797) (lf 8633886960198017777692) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 8855464099248444571744) (lf 3691421747) (lf 3691421747)) (node (lf 5973401685) (lf 882780298319052808) (lf 5973401685) (lf 5973401685)) (lf 3162383)) (node (node (lf 118759605084310) (lf 1008900880974135340) (lf 118759605084310) (lf 118759605084310)) (node (lf 1531963) (lf 1103490769752735756) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 909828289194442764) (lf 6913040483) (lf 6913040483)) (lf 3187075)) (node (node (lf 2885984291) (lf 12214517814) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 1130511269615927332) (lf 55531042086981) (lf 55531042086981)) (node (lf 1126030764498763978) (lf 7305703371390492999706) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 1008906381418037302))) (node (node (node (lf 2483134469) (lf 1116994972370796602) (lf 2483134469) (lf 2483134469)) (node (lf 130303739076749) (lf 131955086458956) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449862223) (lf 693629111150739464) (lf 7449862223) (lf 7449862223)) (node (lf 8121139288) (lf 1071964475802632260) (lf 8121139288) (lf 8121139288))) (node (node (lf 1433739) (lf 8412670146501176623132) (lf 1433739) (lf 1433739)) (node (lf 3557179428) (lf 8855491124144743727206) (lf 3557179428) (lf 3557179428)) (node (lf 136354476007576) (lf 7305766411889671651336) (lf 136354476007576) (lf 136354476007576)) (lf 3195163)) (node (node (lf 120409073901723) (lf 136350985551916) (lf 120409073901723) (lf 120409073901723)) (node (lf 11732417495893935505438) (lf 138004682096660) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6778798148) (lf 104457765650452) (lf 6778798148) (lf 6778798148)) (lf 116558434197588)) (node (node (lf 12148056227) (lf 8633941019886220738618) (lf 12148056227) (lf 12148056227)) (node (lf 6912794691) (lf 1130512369261789222) (lf 6912794691) (lf 6912794691)) (node (lf 62129856897103) (lf 107764488110112) (lf 62129856897103) (lf 62129856897103)) (lf 116554004594699))) (node (node (node (lf 581639) (lf 123155503644758) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 8634112170965712289876) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 7969669054559328321544) (lf 5839167571) (lf 5839167571)) (node (lf 2105581) (lf 8191327250706466537534) (lf 2105581) (lf 2105581))) (node (node (lf 3422724115) (lf 8634112140179386712092) (lf 3422724115) (lf 3422724115)) (node (lf 135802505339063) (lf 1130493675550572552) (lf 135802505339063) (lf 135802505339063)) (node (lf 1126021967331803290) (lf 792710503452540940) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3162411)) (node (node (lf 10537353356) (lf 116560312827956) (lf 10537353356) (lf 10537353356)) (node (lf 35738356162593) (lf 137999044313114) (lf 35738356162593) (lf 35738356162593)) (node (lf 531485236082262054) (lf 999903577189629972) (lf 531485236082262054) (lf 531485236082262054)) (lf 1116978478823964700)) (node (node (lf 10846928735012479320070) (lf 8634112156672061128762) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 729097) (lf 1130507971886301232) (lf 729097) (lf 729097)) (node (lf 1974385) (lf 7969786163542802956324) (lf 1974385) (lf 1974385)) (lf 1080987063388209159))) (node (node (node (lf 1269899) (lf 1053968766843306086) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 1117021358502264918) (lf 106114751783085) (lf 106114751783085)) (node (lf 48384216432660) (lf 999873890375434248) (lf 48384216432660) (lf 48384216432660)) (lf 3293443)) (node (node (lf 10256632915856606773254) (lf 7084387488397454164012) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136901614297269) (lf 1103500665089097736) (lf 136901614297269) (lf 136901614297269)) (node (lf 123160269373598) (lf 76968632778764) (lf 123160269373598) (lf 123160269373598)) (lf 3162443)) (node (node (lf 12819095707) (lf 131953475846196) (lf 12819095707) (lf 12819095707)) (node (lf 3615931174303144902723) (lf 16443179040) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 2040037) (lf 999900282413105174) (lf 2040037) (lf 2040037)) (lf 11543863340)) (node (node (lf 1450151) (lf 12885606464) (lf 1450151) (lf 1450151)) (node (lf 120410416439491) (lf 134706147819630) (lf 120410416439491) (lf 120410416439491)) (node (lf 64877763379250) (lf 1071957877524906022) (lf 64877763379250) (lf 64877763379250)) (lf 1117021359777448042))))) (node (node (node (node (node (lf 155653) (lf 16643981323) (lf 155653) (lf 155653)) (node (lf 11879620745) (lf 9150611986836148224064) (lf 11879620745) (lf 11879620745)) (node (lf 8634004080183119200394) (lf 1130514569895690302) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2007219) (lf 8191246172719034187814) (lf 2007219) (lf 2007219))) (node (node (lf 9887652997285959254020) (lf 1117024659184746608) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12953460909) (lf 123159932829786) (lf 12953460909) (lf 12953460909)) (node (lf 134154915848388) (lf 747672307753074696) (lf 134154915848388) (lf 134154915848388)) (lf 3211529)) (node (node (lf 100615985504407) (lf 8265060173910305767468) (lf 100615985504407) (lf 100615985504407)) (node (lf 16711622839) (lf 1130488178260787212) (lf 16711622839) (lf 16711622839)) (node (lf 6510338137) (lf 828752500785184780) (lf 6510338137) (lf 6510338137)) (lf 3244369)) (node (node (lf 999903581552459926) (lf 102266795671606) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13624729795) (lf 138002265882656) (lf 13624729795) (lf 13624729795)) (node (lf 61030076801067) (lf 8191246163922941165590) (lf 61030076801067) (lf 61030076801067)) (lf 1008905281637974068))) (node (node (node (lf 1335435) (lf 1026919681288339508) (lf 1335435) (lf 1335435)) (node (lf 90068884532267569981440010) (lf 9150593979034708475980) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 129756131000460) (lf 630578715964833800) (lf 129756131000460) (lf 129756131000460)) (node (lf 2023543) (lf 7969885249331675054128) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980775231620) (lf 7527109337371195686940) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282405043) (lf 128657893703776) (lf 12282405043) (lf 12282405043)) (node (lf 6510288981) (lf 7453277314084833198088) (lf 6510288981) (lf 6510288981)) (lf 3326223)) (node (node (lf 50031738740763) (lf 8634085127377715462188) (lf 50031738740763) (lf 50031738740763)) (node (lf 32438948806682) (lf 137999044263956) (lf 32438948806682) (lf 32438948806682)) (node (lf 15504023779) (lf 101165136265236) (lf 15504023779) (lf 15504023779)) (lf 123154362793995)) (node (node (lf 12013838499) (lf 8486529194683838267446) (lf 12013838499) (lf 12013838499)) (node (lf 117111747289221) (lf 1103503965503078436) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177957) (lf 8191210137324945391642) (lf 16175177957) (lf 16175177957)) (lf 1116994971498381370))) (node (node (node (lf 9463472261) (lf 954875281389813836) (lf 9463472261) (lf 9463472261)) (node (lf 1062946280693858444) (lf 14227783764) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040714439) (lf 882780298318872584) (lf 16040714439) (lf 16040714439)) (node (lf 16712130745) (lf 972888582535184458) (lf 16712130745) (lf 16712130745))) (node (node (lf 1433759) (lf 1026906483659030556) (lf 1433759) (lf 1433759)) (node (lf 134152566751396) (lf 131957099724906) (lf 134152566751396) (lf 134152566751396)) (node (lf 52232909840411) (lf 7969876220142187741192) (lf 52232909840411) (lf 52232909840411)) (lf 3244321)) (node (node (lf 8043618171440365453450) (lf 7822338320538517733428) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405471) (lf 1130494776001740822) (lf 106115691405471) (lf 106115691405471)) (node (lf 15906676933) (lf 891802890870751252) (lf 15906676933) (lf 15906676933)) (lf 125354527252580)) (node (node (lf 11611185285) (lf 9150539925943575281722) (lf 11611185285) (lf 11611185285)) (node (lf 1035941177349128326) (lf 138000520839210) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13503516619794991923246) (lf 972881979022753824) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 123154362794070))) (node (node (node (lf 1122313) (lf 1026940572009267290) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 131955623329876) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 7231817306008113594376) (lf 14295916739) (lf 14295916739)) (node (lf 17249018049) (lf 7969903275824812474438) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013756563) (lf 136349911810076) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 1103478674856214536) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034767) (lf 909804095509004300) (lf 53332690034767) (lf 53332690034767)) (lf 3211569)) (node (node (lf 2214846491) (lf 119858847760436) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 138001058578458) (lf 106115691389105) (lf 106115691389105)) (node (lf 16577781927) (lf 999917870841004052) (lf 16577781927) (lf 16577781927)) (lf 837764098019508268)) (node (node (lf 11745419427) (lf 128655343566906) (lf 11745419427) (lf 11745419427)) (node (lf 58829979607107) (lf 1130525564072607792) (lf 58829979607107) (lf 58829979607107)) (node (lf 17248952559) (lf 1071957877390688292) (lf 17248952559) (lf 17248952559)) (lf 15033171979)))) (node (node (node (node (lf 548883) (lf 1026906487148806172) (lf 548883) (lf 548883)) (node (lf 1351817) (lf 131954281152576) (lf 1351817) (lf 1351817)) (node (lf 1679437) (lf 1130512371275055172) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 108863999754282) (lf 2023603) (lf 2023603))) (node (node (lf 112709673787525) (lf 7527046286976412385308) (lf 112709673787525) (lf 112709673787525)) (node (lf 132504104607917) (lf 126458467762266) (lf 132504104607917) (lf 132504104607917)) (node (lf 47834326425623) (lf 7231871349203642138632) (lf 47834326425623) (lf 47834326425623)) (lf 3326217)) (node (node (lf 819742003801809030) (lf 8043735273822407524396) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 136902151184565) (lf 1103473177566429196) (lf 136902151184565) (lf 136902151184565)) (node (lf 141302345490649) (lf 101164465340428) (lf 141302345490649) (lf 141302345490649)) (lf 3342687)) (node (node (lf 1297071879269629980) (lf 112162400469046) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 15235375299) (lf 1130494776941264932) (lf 15235375299) (lf 15235375299)) (node (lf 60480320978986) (lf 101165404782618) (lf 60480320978986) (lf 60480320978986)) (lf 12080701492))) (node (node (node (lf 1597603) (lf 864791194214334518) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 9150611993433217990732) (lf 24741897609229) (lf 24741897609229)) (node (lf 778319) (lf 6124949611188743929864) (lf 778319) (lf 778319)) (node (lf 7986798679) (lf 972881985465417790) (lf 7986798679) (lf 7986798679))) (node (node (lf 9961593105864873558022) (lf 8043645193033766928412) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 12550856883) (lf 8634112179761805312100) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930389) (lf 882806691161735176) (lf 136904298930389) (lf 136904298930389)) (lf 3162391)) (node (node (lf 85232590957989897477251082) (lf 9150611975841031946284) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 137451504287898) (lf 16844668948) (lf 137451504287898) (lf 137451504287898)) (node (lf 15772475619) (lf 792718200033984532) (lf 15772475619) (lf 15772475619)) (lf 85772107743243)) (node (node (lf 1351717) (lf 125356540198966) (lf 1351717) (lf 1351717)) (node (lf 954875284410613892) (lf 137999849701414) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906676909) (lf 101166075904032) (lf 15906676909) (lf 15906676909)) (lf 1053947873035026439))) (node (node (node (lf 13221601413) (lf 116558433796180) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 8634085149367948017748) (lf 4228259887) (lf 4228259887)) (node (lf 925775) (lf 675614713043927048) (lf 925775) (lf 925775)) (node (lf 9445854497302812229816) (lf 1071978769453793374) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 9731940489) (lf 119857237147676) (lf 9731940489) (lf 9731940489)) (node (lf 30239992635415) (lf 137997836255240) (lf 30239992635415) (lf 30239992635415)) (node (lf 51683154018330) (lf 8191264170624869285896) (lf 51683154018330) (lf 51683154018330)) (lf 3227941)) (node (node (lf 18143888236557) (lf 8633995059783214399540) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911309471) (lf 138001058545686) (lf 105015911309471) (lf 105015911309471)) (node (lf 1892455) (lf 891809487940616212) (lf 1892455) (lf 1892455)) (lf 136349643530360)) (node (node (lf 15369281669) (lf 8265123232001670463546) (lf 15369281669) (lf 15369281669)) (node (lf 581701) (lf 138001997414442) (lf 581701) (lf 581701)) (node (lf 131407411994831) (lf 999906875724562464) (lf 131407411994831) (lf 131407411994831)) (lf 1106006))) (node (node (node (lf 10268844169) (lf 1080987066072694880) (lf 10268844169) (lf 10268844169)) (node (lf 62126769446959) (lf 1026943867054456918) (lf 62126769446959) (lf 62126769446959)) (node (lf 981901281160872082) (lf 747672307484590088) (lf 981901281160872082) (lf 981901281160872082)) (lf 1157561459784024256)) (node (node (lf 46732801122323) (lf 8633886968994110799916) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925142) (lf 1103486371437723656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105784551419033653416149022) (lf 7305586270103599759372) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244351)) (node (node (lf 2080595991) (lf 123157382692916) (lf 2080595991) (lf 2080595991)) (node (lf 1153027620231119024) (lf 1130514567479771162) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16175128805) (lf 828753600967917590) (lf 16175128805) (lf 16175128805)) (lf 1053936877918584843)) (node (node (lf 8486322024707295297670) (lf 8265060184905422045248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385788735498) (lf 134703329247300) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1153054011731837104) (lf 828759099599880230) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 1117018061242564708)))) (node (node (node (node (lf 1138821) (lf 1116978479696379932) (lf 1138821) (lf 1138821)) (node (lf 1515657) (lf 9150539935839179931724) (lf 1515657) (lf 1515657)) (node (lf 42336164282380) (lf 1130514570432561222) (lf 42336164282380) (lf 42336164282380)) (node (lf 1859795) (lf 1071961172301299754) (lf 1859795) (lf 1859795))) (node (node (lf 95118293049477) (lf 9150359765465805717532) (lf 95118293049477) (lf 95118293049477)) (node (lf 132504104607889) (lf 131956025983066) (lf 132504104607889) (lf 132504104607889)) (node (lf 4353854988144777773126) (lf 8191102041038283653128) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3260685)) (node (node (lf 119309428007049) (lf 9150539918246993887276) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526425) (lf 134702523580428) (lf 12953526425) (lf 12953526425)) (node (lf 17181712606) (lf 7969786150348663422988) (lf 17181712606) (lf 17181712606)) (lf 3309935)) (node (node (lf 1297089473536073756) (lf 981884780365398070) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 5704884293) (lf 138001058660388) (lf 5704884293) (lf 5704884293)) (node (lf 1126030764565946594) (lf 828753601236353050) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 954863185889493046))) (node (node (node (lf 1409359877) (lf 102264782635066) (lf 1409359877) (lf 1409359877)) (node (lf 26391299260428) (lf 9150639015030982262860) (lf 26391299260428) (lf 26391299260428)) (node (lf 7449731147) (lf 7305541231908302716936) (lf 7449731147) (lf 7449731147)) (node (lf 16577781943) (lf 909834889216999492) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433745) (lf 8633995046589074866204) (lf 1433745) (lf 1433745)) (node (lf 12550824083) (lf 128658162139236) (lf 12550824083) (lf 12550824083)) (node (lf 136354476007636) (lf 999900281473581064) (lf 136354476007636) (lf 136354476007636)) (lf 3293463)) (node (node (lf 102814874558611) (lf 9150638997438796218412) (lf 102814874558611) (lf 102814874558611)) (node (lf 35738356244527) (lf 138001997414420) (lf 35738356244527) (lf 35738356244527)) (node (lf 15772442787) (lf 972862187813158932) (lf 15772442787) (lf 15772442787)) (lf 98966248185908)) (node (node (lf 10773132750418740527108) (lf 131953610063926) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1026937276964839556) (lf 1130507971215212582) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 62129856929895) (lf 108856349114400) (lf 62129856929895) (lf 62129856929895)) (lf 1008918475777507404))) (node (node (node (lf 73735) (lf 1053958871238656084) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 8855464092651374805076) (lf 7449468971) (lf 7449468971)) (node (lf 925793) (lf 828744803935240200) (lf 925793) (lf 925793)) (node (lf 2105595) (lf 7969885257028256448574) (lf 2105595) (lf 2105595))) (node (node (lf 1204243) (lf 8634103132980131954716) (lf 1204243) (lf 1204243)) (node (lf 531458844581576726) (lf 134699301470216) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 120410684874907) (lf 76967961591820) (lf 120410684874907) (lf 120410684874907)) (lf 3260711)) (node (node (lf 17594132414476) (lf 8486457135990288580660) (lf 17594132414476) (lf 17594132414476)) (node (lf 864796144030826654) (lf 1130514567211335702) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 65428391780391) (lf 118759604551700) (lf 65428391780391) (lf 65428391780391)) (lf 819740903416971292)) (node (node (lf 8412526040113556504708) (lf 123157785346106) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973270537) (lf 138004682096682) (lf 5973270537) (lf 5973270537)) (node (lf 1080995317913600174) (lf 101166075953188) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 1053962168901124186))) (node (node (node (lf 352267) (lf 1080989265095950436) (lf 352267) (lf 352267)) (node (lf 1369155862660497452) (lf 1117018059967332438) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 48384216547396) (lf 891787497707929608) (lf 48384216547396) (lf 48384216547396)) (lf 3227907)) (node (node (lf 10182836931262867980292) (lf 8043600165833586163756) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 106115288719541) (lf 1130512367248523272) (lf 106115288719541) (lf 106115288719541)) (node (lf 123710025195679) (lf 7010456379322219577356) (lf 123710025195679) (lf 123710025195679)) (lf 3162439)) (node (node (lf 6375596055) (lf 126455917625396) (lf 6375596055) (lf 6375596055)) (node (lf 1597507) (lf 137999849668640) (lf 1597507) (lf 1597507)) (node (lf 1974503) (lf 891813891356016662) (lf 1974503) (lf 1974503)) (lf 1116987274916986924)) (node (node (lf 1368229) (lf 9150539929242110165056) (lf 1368229) (lf 1368229)) (node (lf 120410282221763) (lf 134704671424600) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 909828290939273254) (lf 811091) (lf 811091)) (lf 15435874315)))) (node (node (node (node (lf 1204359) (lf 954857689203769388) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 9150566957436944203852) (lf 58827831894059) (lf 58827831894059)) (node (lf 129756131049668) (lf 1130525565817438282) (lf 129756131049668) (lf 129756131049668)) (node (lf 2040053) (lf 972878686393663536) (lf 2040053) (lf 2040053))) (node (node (lf 6346382602072256233604) (lf 9150395794262824747036) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3959857203) (lf 9150612004428334268512) (lf 3959857203) (lf 3959857203)) (node (lf 66526426882133) (lf 891787497708011528) (lf 66526426882133) (lf 66526426882133)) (lf 3211535)) (node (node (lf 972878684850667656) (lf 1053936877918928940) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 34638576050203) (lf 1130512367516958732) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181475939) (lf 972878683977744396) (lf 7181475939) (lf 7181475939)) (lf 3219847)) (node (node (lf 2886000675) (lf 8634058111277509328950) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289283) (lf 1103490771363348516) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177963) (lf 855785094605422618) (lf 16175177963) (lf 16175177963)) (lf 1053942377691824182))) (node (node (node (lf 4630618117) (lf 12483493946) (lf 4630618117) (lf 4630618117)) (node (lf 96768634421388) (lf 136353133035596) (lf 96768634421388) (lf 96768634421388)) (node (lf 13893198023) (lf 74768938336264) (lf 13893198023) (lf 13893198023)) (node (lf 991350) (lf 909835988728627270) (lf 991350) (lf 991350))) (node (node (lf 1695883) (lf 8634031075386093895708) (lf 1695883) (lf 1695883)) (node (lf 3557179412) (lf 9150639029324633423974) (lf 3557179412) (lf 3557179412)) (node (lf 1117015867454554264) (lf 7969849198544423469064) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3244315)) (node (node (lf 120409073868947) (lf 9150404814656219037748) (lf 120409073868947) (lf 120409073868947)) (node (lf 11732417495893667069982) (lf 1130488178931875862) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6778798116) (lf 108856349032468) (lf 6778798116) (lf 6778798116)) (lf 116558433779723)) (node (node (lf 15369281699) (lf 105565599039546) (lf 15369281699) (lf 15369281699)) (node (lf 5839118407) (lf 1130514568285077542) (lf 5839118407) (lf 5839118407)) (node (lf 62129856897071) (lf 108863999754272) (lf 62129856897071) (lf 62129856897071)) (lf 116557561380948))) (node (node (node (lf 1122439) (lf 125354526933078) (lf 1122439) (lf 1122439)) (node (lf 11879702695) (lf 8855473099850629562452) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 8191029983444245594120) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 8781623061066245931070) (lf 2007277) (lf 2007277))) (node (node (lf 1812127763) (lf 9150638988642703196188) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 1103473177297993736) (lf 105015642841255) (lf 105015642841255)) (node (lf 1126020317460381850) (lf 101164465160204) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3195179)) (node (node (lf 1286298) (lf 1053941275965440052) (lf 1286298) (lf 1286298)) (node (lf 4362584112) (lf 1130493676758532122) (lf 4362584112) (lf 4362584112)) (node (lf 15504007367) (lf 891820483057057812) (lf 15504007367) (lf 15504007367)) (lf 10470088732)) (node (node (lf 10847144907794593103878) (lf 8855473085556978401338) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1663051) (lf 1103489672657010736) (lf 1663051) (lf 1663051)) (node (lf 7584210993) (lf 882806693040783396) (lf 7584210993) (lf 7584210993)) (lf 1080987064931844192))) (node (node (node (lf 1663115) (lf 1117019161626607718) (lf 1663115) (lf 1663115)) (node (lf 132503030849709) (lf 15704342614) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530437) (lf 1071931485487104008) (lf 119311307530437) (lf 119311307530437)) (lf 3318163)) (node (node (lf 10256777031044682629126) (lf 8043618180232095678508) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526455) (lf 1103503963624030216) (lf 12953526455) (lf 12953526455)) (node (lf 1008928926708908190) (lf 101164465258508) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195211)) (node (node (lf 14966579355) (lf 136351522422836) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 16845832224) (lf 13356277955) (lf 13356277955)) (node (lf 2040049) (lf 1071957876451164182) (lf 2040049) (lf 2040049)) (lf 819754097556504628)) (node (node (lf 12416508041) (lf 8265123235300205346880) (lf 12416508041) (lf 12416508041)) (node (lf 129206509461699) (lf 138004682702958) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023669) (lf 7231979452087373643814) (lf 2023669) (lf 2023669)) (lf 1117024658043895920))))) (node (node (node (node (node (lf 286725) (lf 16644137080) (lf 286725) (lf 286725)) (node (lf 1450149) (lf 125357211287616) (lf 1450149) (lf 1450149)) (node (lf 8634058124478226456714) (lf 1130525565012131902) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 2056439) (lf 101166881308714) (lf 2056439) (lf 2056439))) (node (node (lf 9887797112474035109892) (lf 16107372656) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11879686289) (lf 8634103167064992415834) (lf 11879686289) (lf 11879686289)) (node (lf 52232775721031) (lf 6494001586253917896712) (lf 52232775721031) (lf 52232775721031)) (lf 3227913)) (node (node (lf 6715326495144419672198) (lf 8633995055385167888428) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 136901614297241) (lf 137998104789004) (lf 136901614297241) (lf 136901614297241)) (node (lf 6510338081) (lf 7969732107153134878732) (lf 6510338081) (lf 6510338081)) (lf 3342673)) (node (node (lf 35736342749213) (lf 105565330604086) (lf 35736342749213) (lf 35736342749213)) (node (lf 14161600707) (lf 138003608223776) (lf 14161600707) (lf 14161600707)) (node (lf 61030076604459) (lf 738675003700281370) (lf 61030076604459) (lf 61030076604459)) (lf 1026919677798285323))) (node (node (node (lf 1597579) (lf 1035926880543096884) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 123158993305676) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 5534653800828964536328) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 882809992917844030) (lf 8121147495) (lf 8121147495))) (node (node (lf 385035) (lf 8043618171436002656284) (lf 385035) (lf 385035)) (node (lf 12550840499) (lf 9150666047623862812768) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769429) (lf 7969786148149640167432) (lf 66526963769429) (lf 66526963769429)) (lf 3195157)) (node (node (lf 50031738707987) (lf 9150593961442522431532) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015911276699) (lf 16844587028) (lf 105015911276699) (lf 105015911276699)) (node (lf 15772459235) (lf 891795194289242132) (lf 15772459235) (lf 15772459235)) (lf 126452897726475)) (node (node (lf 15235063971) (lf 8634103147273783115830) (lf 15235063971) (lf 15235063971)) (node (lf 125907840311429) (lf 1130525563267301412) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177933) (lf 7305793443383040573466) (lf 16175177933) (lf 16175177933)) (lf 12483387450))) (node (node (node (lf 11074084997) (lf 1008918476918358092) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 8486484175180238897236) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 891787497707831304) (lf 16040845519) (lf 16040845519)) (node (lf 17249018073) (lf 1071967774337515594) (lf 17249018073) (lf 17249018073))) (node (node (lf 1695903) (lf 1053928081825906716) (lf 1695903) (lf 1695903)) (node (lf 134152768102564) (lf 136355146301546) (lf 134152768102564) (lf 134152768102564)) (node (lf 50033349713947) (lf 8191237149027105013768) (lf 50033349713947) (lf 50033349713947)) (lf 3277089)) (node (node (lf 8043618172539877081226) (lf 918833285802065972) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372719) (lf 137998775959574) (lf 106115691372719) (lf 106115691372719)) (node (lf 15906676901) (lf 101166210138132) (lf 15906676901) (lf 15906676901)) (lf 128653062135914)) (node (node (lf 15369347237) (lf 116560715481146) (lf 15369347237) (lf 15369347237)) (node (lf 126457193447558) (lf 16845832234) (lf 126457193447558) (lf 126457193447558)) (node (lf 132507192090855) (lf 999903577189629984) (lf 132507192090855) (lf 132507192090855)) (lf 123151745466379))) (node (node (node (lf 145136138895364) (lf 1035947771264024666) (lf 145136138895364) (lf 145136138895364)) (node (lf 16040583343) (lf 136353669906516) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 7305604282303086018568) (lf 14295916691) (lf 14295916691)) (node (lf 17248952545) (lf 8191264204709729747014) (lf 17248952545) (lf 17248952545))) (node (node (lf 14161240211) (lf 7527082324569524437036) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 1130500272620437512) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034719) (lf 972854491231715340) (lf 53332690034719) (lf 53332690034719)) (lf 3244337)) (node (node (lf 2214846487) (lf 8412724202890844700724) (lf 2214846487) (lf 2214846487)) (node (lf 141300197744825) (lf 1130507970409906202) (lf 141300197744825) (lf 141300197744825)) (node (lf 15503777959) (lf 7305604289999667413014) (lf 15503777959) (lf 15503777959)) (lf 918828887084204043)) (node (node (lf 12282290339) (lf 131953878499386) (lf 12282290339) (lf 12282290339)) (node (lf 99739700883462732043010058) (lf 1130534360165761072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194289) (lf 7231979450987862016036) (lf 16175194289) (lf 16175194289)) (lf 1053967664244621323)))) (node (node (node (node (lf 548899) (lf 1035913686403563548) (lf 548899) (lf 548899)) (node (lf 12416589961) (lf 136352327729216) (lf 12416589961) (lf 12416589961)) (node (lf 5167996997) (lf 1130525565414785092) (lf 5167996997) (lf 5167996997)) (node (lf 2056419) (lf 118759604551722) (lf 2056419) (lf 2056419))) (node (node (lf 95118293082253) (lf 7822194192156302082076) (lf 95118293082253) (lf 95118293082253)) (node (lf 132503030833297) (lf 8855491117547673960538) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641372183) (lf 7305658325498614562824) (lf 52232641372183) (lf 52232641372183)) (lf 3178765)) (node (node (lf 819742003734659206) (lf 8412670155297269645356) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12416622745) (lf 1130494775330652172) (lf 12416622745) (lf 12416622745)) (node (lf 140752589668568) (lf 891789696731267084) (lf 140752589668568) (lf 140752589668568)) (lf 3211631)) (node (node (lf 1297089471455674396) (lf 8412670160794827784246) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 8338874188302428700867) (lf 137999715483684) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 58830449360938) (lf 855768595756744730) (lf 58830449360938) (lf 58830449360938)) (lf 12080021515))) (node (node (node (lf 7158066364012550996100) (lf 12215058486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 125358016593996) (lf 26941055082509) (lf 26941055082509)) (node (lf 909391) (lf 6493884492663606050824) (lf 909391) (lf 909391)) (node (lf 7986798647) (lf 999903583229689918) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187979) (lf 9150449837458353291292) (lf 1187979) (lf 1187979)) (node (lf 12282388643) (lf 8855473108646722584676) (lf 12282388643) (lf 12282388643)) (node (lf 123709622493337) (lf 891813890416492552) (lf 123709622493337) (lf 123709622493337)) (lf 3211543)) (node (node (lf 85232590957989897410068490) (lf 125355869110316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1126004372998078618) (lf 138000520839188) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007363) (lf 101165404733460) (lf 15504007363) (lf 15504007363)) (lf 85772108652572)) (node (node (lf 55528894275619) (lf 126456051843126) (lf 55528894275619) (lf 55528894275619)) (node (lf 1026932878448541828) (lf 1130500274633703462) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906480301) (lf 891802890870751264) (lf 15906480301) (lf 15906480301)) (lf 12885426187))) (node (node (node (lf 13221798021) (lf 1008922874964869204) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 9150593983432754987092) (lf 7449485359) (lf 7449485359)) (node (lf 794701) (lf 6051207670890045292552) (lf 794701) (lf 794701)) (node (lf 2056427) (lf 7305793463174249873470) (lf 2056427) (lf 2056427))) (node (node (lf 11879456909) (lf 8634085118581622439964) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 1103464381204840456) (lf 34638307581975) (lf 34638307581975)) (node (lf 50033282596890) (lf 8191327221019652587528) (lf 50033282596890) (lf 50033282596890)) (lf 3162407)) (node (node (lf 15944730714125) (lf 8855355988668131672116) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299327662) (lf 1130507970141470742) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 61029808365639) (lf 104465953177620) (lf 61029808365639) (lf 61029808365639)) (lf 1245319)) (node (node (lf 99517413499013) (lf 8634058113476532584506) (lf 99517413499013) (lf 99517413499013)) (node (lf 4765294601) (lf 138002265882666) (lf 4765294601) (lf 4765294601)) (node (lf 131407411994799) (lf 972886377069330464) (lf 131407411994799) (lf 131407411994799)) (lf 704523))) (node (node (node (lf 684626317392527492) (lf 1117015863091724384) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 62126769446957) (lf 1053965465221333078) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 792708304429383688) (lf 1744981) (lf 1744981)) (lf 3187075)) (node (node (lf 29139004465157) (lf 9150395803058917769260) (lf 29139004465157) (lf 29139004465157)) (node (lf 9076626847213796245654) (lf 1130507969201946632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12913153249393756454942) (lf 6051225687487578062860) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3277119)) (node (node (lf 4228112411) (lf 8634103146174271488052) (lf 4228112411) (lf 4228112411)) (node (lf 140750441922744) (lf 1130525562596212762) (lf 140750441922744) (lf 140750441922744)) (node (lf 16711999717) (lf 7305658333195195957270) (lf 16711999717) (lf 16711999717)) (lf 1053936880133685292)) (node (node (lf 11879637157) (lf 9150503900445091135552) (lf 11879637157) (lf 11879637157)) (node (lf 113813212455107) (lf 134703463465030) (lf 113813212455107) (lf 113813212455107)) (node (lf 974947) (lf 855785095410728998) (lf 974947) (lf 974947)) (lf 15301640203)))) (node (node (node (node (lf 1204357) (lf 10470227996) (lf 1204357) (lf 1204357)) (node (lf 828759099600830600) (lf 116561923440716) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713566560397) (lf 1103500669249847366) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 909835981346619434) (lf 1859763) (lf 1859763))) (node (node (lf 112710479093893) (lf 94568469331996) (lf 112710479093893) (lf 112710479093893)) (node (lf 8855301943827497320592) (lf 136354072559706) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1777753) (lf 8781397851398063046664) (lf 1777753) (lf 1777753)) (lf 3293453)) (node (node (lf 101165338640520) (lf 116559775957036) (lf 101165338640520) (lf 101165338640520)) (node (lf 16711688377) (lf 138001058463756) (lf 16711688377) (lf 16711688377)) (node (lf 17181712600) (lf 882806691430170636) (lf 17181712600) (lf 17181712600)) (lf 3342703)) (node (node (lf 1335331) (lf 1008906378532274230) (lf 1335331) (lf 1335331)) (node (lf 6778626117) (lf 1130507971080994852) (lf 6778626117) (lf 6778626117)) (node (lf 1126030764565946570) (lf 7305658335394219212826) (lf 1126030764565946570) (lf 1126030764565946570)) (lf 100064886964278))) (node (node (node (lf 2483101701) (lf 1008908581313708090) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 128656551526476) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 8190984947447971807240) (lf 6375989319) (lf 6375989319)) (node (lf 136356019617974) (lf 972885284000301124) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1695889) (lf 9150503880653881835548) (lf 1695889) (lf 1695889)) (node (lf 6863008549520194945170) (lf 131956697071716) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123159866671256) (lf 1071957875511640072) (lf 123159866671256) (lf 123159866671256)) (lf 3326231)) (node (node (lf 120407060603027) (lf 128654404042796) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244511) (lf 138002265882644) (lf 35738356244511) (lf 35738356244511)) (node (lf 8634112179769926238370) (lf 2818834452) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 102264783069242)) (node (node (lf 10773348923200854310916) (lf 136351656640566) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1630279) (lf 1103489671985922086) (lf 1630279) (lf 1630279)) (node (lf 62129856929871) (lf 101166881308704) (lf 62129856929871) (lf 62129856929871)) (lf 1053954470104891403))) (node (node (node (lf 188423) (lf 1117009266021957716) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 9150611997831264501844) (lf 4228243495) (lf 4228243495)) (node (lf 1513271053890732108) (lf 7231799291609604079624) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 2056429) (lf 8781541996272953114686) (lf 2056429) (lf 2056429))) (node (node (lf 1543675923) (lf 9150611967044938924060) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 137997836353544) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126021967331868874) (lf 747674506507747340) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3309863)) (node (node (lf 15944663597068) (lf 8634031088580233429044) (lf 15944663597068) (lf 15944663597068)) (node (lf 860289795624386718) (lf 1130525562327777302) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029808136231) (lf 122058139484180) (lf 61029808136231) (lf 61029808136231)) (lf 954848891969896476)) (node (node (lf 1368103) (lf 9150611983537613340730) (lf 1368103) (lf 1368103)) (node (lf 729157) (lf 134702523875376) (lf 729157) (lf 729157)) (node (lf 1080995317645164718) (lf 972867685371428900) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 14630469643))) (node (node (node (lf 614411) (lf 1117018062114979940) (lf 614411) (lf 614411)) (node (lf 1369155863667154990) (lf 15301640278) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 48384216547348) (lf 909801896485847048) (lf 48384216547348) (lf 48384216547348)) (lf 3252619)) (node (node (lf 10182981046450943836164) (lf 9150404810258172526636) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12416639157) (lf 1103492968507588616) (lf 12416639157) (lf 12416639157)) (node (lf 123160269373646) (lf 7305604284502109274124) (lf 123160269373646) (lf 123160269373646)) (lf 3227975)) (node (node (lf 6375858207) (lf 9150639001836842729524) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 16844668960) (lf 5033730115) (lf 5033730115)) (node (lf 2040039) (lf 909828289865531414) (lf 2040039) (lf 2040039)) (lf 11543085063)) (node (node (lf 12416589991) (lf 116561118134336) (lf 12416589991) (lf 12416589991)) (node (lf 129206375243971) (lf 134705074077790) (lf 129206375243971) (lf 129206375243971)) (node (lf 811059) (lf 972878685722574886) (lf 811059) (lf 811059)) (lf 1080992560946429959)))) (node (node (node (node (lf 1335431) (lf 94568201240620) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 119860458373196) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713499443340) (lf 1130534361910591562) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007269) (lf 999900284157935664) (lf 2007269) (lf 2007269))) (node (node (lf 7526974222789667537028) (lf 98966515908636) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557187619) (lf 125359358771296) (lf 3557187619) (lf 3557187619)) (node (lf 6510288983) (lf 999873890375516168) (lf 6510288983) (lf 6510288983)) (lf 3244303)) (node (node (lf 118759605084296) (lf 11543429164) (lf 118759605084296) (lf 118759605084296)) (node (lf 32439015923739) (lf 1130525561656688652) (lf 32439015923739) (lf 32439015923739)) (node (lf 6778806339) (lf 7231979437793722482700) (lf 6778806339) (lf 6778806339)) (lf 10201653259)) (node (node (lf 3422871587) (lf 119858981978166) (lf 3422871587) (lf 3422871587)) (node (lf 125907840311491) (lf 1130512369127571492) (lf 125907840311491) (lf 125907840311491)) (node (lf 15906726117) (lf 882806692369694746) (lf 15906726117) (lf 15906726117)) (lf 918836587893719098))) (node (node (node (lf 2483200005) (lf 954868684320047168) (lf 2483200005) (lf 2483200005)) (node (lf 129754184655012) (lf 1008922871206690900) (lf 129754184655012) (lf 129754184655012)) (node (lf 14966972619) (lf 747672307484491784) (lf 14966972619) (lf 14966972619)) (node (lf 8121139288) (lf 972886383511928902) (lf 8121139288) (lf 8121139288))) (node (node (lf 1302663) (lf 9150539909450900865052) (lf 1302663) (lf 1302663)) (node (lf 3557064724) (lf 128658296356966) (lf 3557064724) (lf 3557064724)) (node (lf 1794139) (lf 8191210127429340741640) (lf 1794139) (lf 1794139)) (lf 3293467)) (node (node (lf 6862900449933387776138) (lf 100067638165556) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11732412989545260630046) (lf 137998775877654) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 55531914428452) (lf 118753161642004) (lf 55531914428452) (lf 55531914428452)) (lf 10201653334)) (node (node (lf 125905692565667) (lf 7822338323837052616762) (lf 125905692565667) (lf 125905692565667)) (node (lf 6912925767) (lf 1130525563401519142) (lf 6912925767) (lf 6912925767)) (node (lf 61030076833871) (lf 118759604551712) (lf 61030076833871) (lf 61030076833871)) (lf 1008922873824018516))) (node (node (node (lf 1237127) (lf 126454038577238) (lf 1237127) (lf 1237127)) (node (lf 12819243183) (lf 126458065109076) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 8781325793804024987656) (lf 6107619411) (lf 6107619411)) (node (lf 140754267570412) (lf 7969885260326791331908) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 10403111059) (lf 128653330300956) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 1130494775062216712) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956382669815962) (lf 855760899175251980) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3244331)) (node (node (lf 10537353356) (lf 1116991671688151092) (lf 10537353356) (lf 10537353356)) (node (lf 4362584096) (lf 1130494776270176282) (lf 4362584096) (lf 4362584096)) (node (lf 16040911047) (lf 909835981346619412) (lf 16040911047) (lf 16040911047)) (lf 10469212171)) (node (node (lf 10847144912192639614982) (lf 126456320278586) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 58829979623499) (lf 1103490772168654896) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584202800) (lf 891813892295540772) (lf 7584202800) (lf 7584202800)) (lf 1117015861950873696))) (node (node (node (lf 1155085) (lf 15436284006) (lf 1155085) (lf 1155085)) (node (lf 12953460911) (lf 1117024657037197398) (lf 12953460911) (lf 12953460911)) (node (lf 1098997070630109380) (lf 828752500516749320) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3326211)) (node (node (lf 10256777044239291965446) (lf 9150422824656682041388) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115288719513) (lf 1130525561388253192) (lf 106115288719513) (lf 106115288719513)) (node (lf 123160269275294) (lf 855760899175350284) (lf 123160269275294) (lf 123160269275294)) (lf 3342667)) (node (node (lf 12819095703) (lf 7084387493895012302902) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 138001460477984) (lf 13624713411) (lf 13624713411)) (node (lf 136355549855972) (lf 7305793441184017317910) (lf 136355549855972) (lf 136355549855972)) (lf 864790093561856052)) (node (node (lf 1515687) (lf 8634058116775067467840) (lf 1515687) (lf 1515687)) (node (lf 129207314800843) (lf 1130511271360757822) (lf 129207314800843) (lf 129207314800843)) (node (lf 2056437) (lf 7305793449980110340134) (lf 2056437) (lf 2056437)) (lf 16107044875))))) (node (node (node (node (node (lf 548869) (lf 774704908015599644) (lf 548869) (lf 548869)) (node (lf 12416491657) (lf 126456722931776) (lf 12416491657) (lf 12416491657)) (node (lf 8634058123378647646346) (lf 1130534361105285182) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2023651) (lf 891809487940616234) (lf 2023651) (lf 2023651))) (node (node (lf 9887797121270128132100) (lf 16644243576) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16174686381) (lf 125358956118106) (lf 16174686381) (lf 16174686381)) (node (lf 52232775720983) (lf 828753600028393480) (lf 52232775720983) (lf 52232775720983)) (lf 3260681)) (node (node (lf 711652314142883974) (lf 8855355984270085161004) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12953526453) (lf 1103472078054785036) (lf 12953526453) (lf 12953526453)) (node (lf 6510288929) (lf 828753600296828940) (lf 6510288929) (lf 6510288929)) (lf 3277151)) (node (node (lf 53330676293663) (lf 7822338321638029361206) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235342531) (lf 138004682096672) (lf 15235342531) (lf 15235342531)) (node (lf 58830516477995) (lf 84665214173210) (lf 58830516477995) (lf 58830516477995)) (lf 1053941275965161483))) (node (node (node (lf 1335443) (lf 1116991673835913268) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 8486529206778466173004) (lf 26941055131685) (lf 26941055131685)) (node (lf 647243) (lf 5682227753418909384712) (lf 647243) (lf 647243)) (node (lf 8121147479) (lf 891817192172601406) (lf 8121147479) (lf 8121147479))) (node (node (lf 385055) (lf 9150422815860589019164) (lf 385055) (lf 385055)) (node (lf 12148170915) (lf 131956428636256) (lf 12148170915) (lf 12148170915)) (node (lf 8120901717) (lf 8191147077034557440008) (lf 8120901717) (lf 8120901717)) (lf 3227925)) (node (node (lf 85231410240267290920763402) (lf 123156845821996) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 137451705688242) (lf 137999715434516) (lf 137451705688242) (lf 137451705688242)) (node (lf 15369789635) (lf 738675003700232212) (lf 15369789635) (lf 15369789635)) (lf 1105931)) (node (node (lf 12013854883) (lf 8855464076158700388406) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 1103512761596231716) (lf 125908377182341) (lf 125908377182341)) (node (lf 16175177901) (lf 7453376403172240179226) (lf 16175177901) (lf 16175177901)) (lf 954868683179196480))) (node (node (node (lf 13221568645) (lf 1026932875427872844) (lf 13221568645) (lf 13221568645)) (node (lf 3288719403) (lf 8855419056655101018196) (lf 3288719403) (lf 3288719403)) (node (lf 1071978770998051014) (lf 909801896485748744) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 17249018041) (lf 999917876880851032) (lf 17249018041) (lf 17249018041))) (node (node (lf 1695919) (lf 10469687324) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 136355548954736) (lf 1499191) (lf 1499191)) (node (lf 51683154083914) (lf 7969885227341442498568) (lf 51683154083914) (lf 51683154083914)) (lf 3326241)) (node (node (lf 1286173) (lf 8265060178308352278580) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 1130500273559961622) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369543845) (lf 891803990382395412) (lf 15369543845) (lf 15369543845)) (lf 131951596986480)) (node (node (lf 12148056197) (lf 1008908577555529786) (lf 12148056197) (lf 12148056197)) (node (lf 126457663250566) (lf 138001460477994) (lf 126457663250566) (lf 126457663250566)) (node (lf 132507192090831) (lf 891820483057057824) (lf 132507192090831) (lf 132507192090831)) (lf 131950455947350))) (node (node (node (lf 9731907717) (lf 1117012564556841050) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176731410598) (lf 1117012562409111638) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14698569923) (lf 8191047997842755108872) (lf 14698569923) (lf 14698569923)) (node (lf 17248952513) (lf 8781560015069509140550) (lf 17248952513) (lf 17248952513))) (node (node (lf 945853788618670227) (lf 7822230229749414133804) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 7010591510958326464662) (lf 134702523547656) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232909938767) (lf 999876089398591500) (lf 52232909938767) (lf 52232909938767)) (lf 3260721)) (node (node (lf 4228128799) (lf 8634085131775761973300) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744817) (lf 1130511268944838682) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143297191) (lf 891795194289324054) (lf 131407143297191) (lf 131407143297191)) (lf 94567328825388)) (node (node (lf 12282355879) (lf 136351925076026) (lf 12282355879) (lf 12282355879)) (node (lf 99740291179273090748661770) (lf 134702926594110) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 141303419363505) (lf 7969885242734605287460) (lf 141303419363505) (lf 141303419363505)) (lf 1080989262411497483)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1053928084913078300) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1515697) (lf 8486457149184428113996) (lf 1515697) (lf 1515697)) (node (lf 5167996941) (lf 1130534361507938372) (lf 5167996941) (lf 5167996941)) (node (lf 2056403) (lf 882809985133166634) (lf 2056403) (lf 2056403))) (node (node (lf 112710479126669) (lf 8412490002516081475612) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953460881) (lf 9150639022727563657306) (lf 12953460881) (lf 12953460881)) (node (lf 65427317907479) (lf 7453232278088559411208) (lf 65427317907479) (lf 65427317907479)) (lf 3195149)) (node (node (lf 119307280507017) (lf 8634031084182186917932) (lf 119307280507017) (lf 119307280507017)) (node (lf 16711622837) (lf 137998104870924) (lf 16711622837) (lf 16711622837)) (node (lf 15101313240) (lf 972854491231895564) (lf 15101313240) (lf 15101313240)) (lf 3244399)) (node (node (lf 10625756967207516225564) (lf 8634031089679745056822) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1613893) (lf 1130500274499485732) (lf 1613893) (lf 1613893)) (node (lf 131407546245347) (lf 891797393312579610) (lf 131407546245347) (lf 131407546245347)) (lf 837769595577647158))) (node (node (node (lf 1089541) (lf 918836588766134330) (lf 1089541) (lf 1089541)) (node (lf 26391299309580) (lf 126457528238156) (lf 26391299309580) (lf 26391299309580)) (node (lf 5302214727) (lf 828739306377019400) (lf 5302214727) (lf 5302214727)) (node (lf 7986667575) (lf 1071961177267748926) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187975) (lf 105563585773596) (lf 1187975) (lf 1187975)) (node (lf 12282388627) (lf 126459138850916) (lf 12282388627) (lf 12282388627)) (node (lf 136903762026649) (lf 909828288926007304) (lf 136903762026649) (lf 136903762026649)) (lf 3227927)) (node (node (lf 102815008792731) (lf 8634112148975479734316) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 138001460477972) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 855768595756695572) (lf 15504007331) (lf 15504007331)) (lf 94568201674796)) (node (node (lf 55528894341157) (lf 9150639002936354357302) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276495052932) (lf 134702523793446) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8855504637150434525356) (lf 101166210138144) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 112159246434380))) (node (node (node (lf 882795696314450053) (lf 1026937273474383956) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 3154468903) (lf 123159530176596) (lf 3154468903) (lf 3154468903)) (node (lf 925773) (lf 6124994647185017716744) (lf 925773) (lf 925773)) (node (lf 2056411) (lf 7969876249829001691198) (lf 2056411) (lf 2056411))) (node (node (lf 11879456905) (lf 123155772080156) (lf 11879456905) (lf 11879456905)) (node (lf 65425170161703) (lf 1130485978969063432) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610245066907) (lf 8781650052977196253192) (lf 122610245066907) (lf 122610245066907)) (lf 3211559)) (node (node (lf 18143888187405) (lf 9150503893848021368884) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299327646) (lf 1130511268676403222) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 61029808365607) (lf 107764488110100) (lf 61029808365607) (lf 61029808365607)) (lf 1245323)) (node (node (lf 125905692565637) (lf 8855419042361449857082) (lf 125905692565637) (lf 125905692565637)) (node (lf 729159) (lf 138003205521450) (lf 729159) (lf 729159)) (node (lf 1080995317913796814) (lf 999907975236206624) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 1138774))) (node (node (node (lf 106507) (lf 15033630816) (lf 106507) (lf 106507)) (node (lf 1369129474381430828) (lf 15033172054) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 46734814781461) (lf 101164196823048) (lf 46734814781461) (lf 46734814781461)) (lf 3195139)) (node (node (lf 46731190509573) (lf 98967589650476) (lf 46731190509573) (lf 46731190509573)) (node (lf 9076653869361651826838) (lf 1103489669972656136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12913153249393488019486) (lf 693631311247785996) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3309887)) (node (node (lf 6375596059) (lf 9150611980239078457396) (lf 6375596059) (lf 6375596059)) (node (lf 140750441922736) (lf 1130534358689366042) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892581) (lf 7305703369191469744150) (lf 1892581) (lf 1892581)) (lf 1080958476085461003)) (node (node (lf 12416508069) (lf 8412670166292385923136) (lf 12416508069) (lf 12416508069)) (node (lf 120410416455883) (lf 138001998348358) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 882806693175001126) (lf 974931) (lf 974931)) (lf 15301959780)))) (node (node (node (node (lf 1335429) (lf 810742501127651372) (lf 1335429) (lf 1335429)) (node (lf 58827026571307) (lf 1117004865827684428) (lf 58827026571307) (lf 58827026571307)) (node (lf 130305886871693) (lf 1130525565549002822) (lf 130305886871693) (lf 130305886871693)) (node (lf 1728691) (lf 1071965570347876394) (lf 1728691) (lf 1728691))) (node (node (lf 112711552835717) (lf 7527082315773431414812) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466419) (lf 8634103170363527299168) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 101164196904968) (lf 53332287348821) (lf 53332287348821)) (lf 3326221)) (node (node (lf 118757524684936) (lf 981879282807259180) (lf 118757524684936) (lf 118757524684936)) (node (lf 16711622809) (lf 1130507969470382092) (lf 16711622809) (lf 16711622809)) (node (lf 1859683) (lf 891813890684928012) (lf 1859683) (lf 1859683)) (lf 3252619)) (node (node (lf 2617548835) (lf 1026920777310191670) (lf 2617548835) (lf 2617548835)) (node (lf 6778691653) (lf 1103489671851704356) (lf 6778691653) (lf 6778691653)) (node (lf 1126029664987136202) (lf 101165404864538) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 981884783653765174))) (node (node (node (lf 1409392645) (lf 1080966175351767098) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577741) (lf 9150666036628746534988) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731143) (lf 675614712372822024) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 999906881764573252) (lf 2039929) (lf 2039929))) (node (node (lf 1302667) (lf 112160655638556) (lf 1302667) (lf 1302667)) (node (lf 1482805) (lf 136354743648356) (lf 1482805) (lf 1482805)) (node (lf 136354006204568) (lf 7231979435594699227144) (lf 136354006204568) (lf 136354006204568)) (lf 3162395)) (node (node (lf 120409073885339) (lf 131952938975276) (lf 120409073885339) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 138003608223764) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 12348293140) (lf 1876069) (lf 1876069)) (lf 112160387686476)) (node (node (lf 11611185315) (lf 8043645209526441345082) (lf 11611185315) (lf 11611185315)) (node (lf 5839052867) (lf 1103490771497566246) (lf 5839052867) (lf 5839052867)) (node (lf 62129856929839) (lf 891809487940616224) (lf 62129856929839) (lf 62129856929839)) (lf 13690830859))) (node (node (node (lf 319495) (lf 14228324436) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 125358553464916) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 7305586267904576503816) (lf 1728595) (lf 1728595)) (node (lf 2105589) (lf 7969903271426765963326) (lf 2105589) (lf 2105589))) (node (node (lf 1812111379) (lf 125354795368476) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 1103472077786349576) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126021967331868826) (lf 76968632680460) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3326247)) (node (node (lf 17594132365324) (lf 8855392017465150701620) (lf 17594132365324) (lf 17594132365324)) (node (lf 1581121) (lf 1130534358420930582) (lf 1581121) (lf 1581121)) (node (lf 531485236082262086) (lf 130854232637460) (lf 531485236082262086) (lf 531485236082262086)) (lf 1008892087498440732)) (node (node (lf 30239724199971) (lf 125356808634426) (lf 30239724199971) (lf 30239724199971)) (node (lf 565257) (lf 138001058758704) (lf 565257) (lf 565257)) (node (lf 1076488969238724782) (lf 828759099465662500) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 1035951068658057312))) (node (node (node (lf 1155211) (lf 15302066276) (lf 1155211) (lf 1155211)) (node (lf 11879702701) (lf 15435874390) (lf 11879702701) (lf 11879702701)) (node (lf 46734747664404) (lf 972852292208558088) (lf 46734747664404) (lf 46734747664404)) (lf 3285391)) (node (node (lf 1237015) (lf 100067101294636) (lf 1237015) (lf 1237015)) (node (lf 101717107974297) (lf 1130514566271811592) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008928926708908190) (lf 7969687071156861091852) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3342663)) (node (node (lf 10671579287) (lf 128654940913716) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 138000520839200) (lf 5033746499) (lf 5033746499)) (node (lf 1974501) (lf 972878684648833046) (lf 1974501) (lf 1974501)) (lf 11543085067)) (node (node (lf 11879637129) (lf 1008911876090413120) (lf 11879637129) (lf 11879637129)) (node (lf 129207314784459) (lf 138003608961118) (lf 129207314784459) (lf 129207314784459)) (node (lf 679987) (lf 999900283486847014) (lf 679987) (lf 679987)) (lf 1080992560946429963)))) (node (node (node (node (lf 1597575) (lf 1116987275789402156) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 8412724216084984234060) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 129756131049612) (lf 1130525566756962392) (lf 129756131049612) (lf 129756131049612)) (node (lf 2007253) (lf 1071957878195994672) (lf 2007253) (lf 2007253))) (node (node (lf 7527046280383705464964) (lf 8043600157037493141532) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3557187603) (lf 126458870415456) (lf 3557187603) (lf 3557187603)) (node (lf 66526963769431) (lf 828759097586614280) (lf 66526963769431) (lf 66526963769431)) (lf 3260687)) (node (node (lf 1269787) (lf 8634058105779951190060) (lf 1269787) (lf 1269787)) (node (lf 34088820293674) (lf 1130534357749841932) (lf 34088820293674) (lf 34088820293674)) (node (lf 7181492323) (lf 8191210129628363997196) (lf 7181492323) (lf 7181492323)) (lf 112159246352395)) (node (node (lf 6644097059) (lf 8855446061760190873654) (lf 6644097059) (lf 6644097059)) (node (lf 125908377182403) (lf 1130514568150859812) (lf 125908377182403) (lf 125908377182403)) (node (lf 15906726093) (lf 891813891624452122) (lf 15906726093) (lf 15906726093)) (lf 981886982677020730))) (node (node (node (lf 4630683653) (lf 1080969473886650432) (lf 4630683653) (lf 4630683653)) (node (lf 129754184654988) (lf 1053958868151484500) (lf 129754184654988) (lf 129754184654988)) (node (lf 16040714443) (lf 792708304429285384) (lf 16040714443) (lf 16040714443)) (node (lf 991320) (lf 999907981276201030) (lf 991320) (lf 991320))) (node (node (lf 1433735) (lf 116558702215196) (lf 1433735) (lf 1433735)) (node (lf 1098979476296319140) (lf 131956831289446) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 52232909905995) (lf 8781505937789120135176) (lf 52232909905995) (lf 52232909905995)) (lf 3178785)) (node (node (lf 8043492070650799079562) (lf 9150449850652492824628) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405495) (lf 1103472078725873686) (lf 106115691405495) (lf 106115691405495)) (node (lf 6778552356) (lf 122052099178516) (lf 6778552356) (lf 6778552356)) (lf 119856968712203)) (node (node (lf 125906229436579) (lf 8043699252721969889338) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768159698950) (lf 1103512761730449446) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 110620845065368920025317422) (lf 122058139484192) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1053958870097805396))) (node (node (node (lf 1368199) (lf 136349643374678) (lf 1368199) (lf 1368199)) (node (lf 16040468655) (lf 9150639019429028773972) (lf 16040468655) (lf 16040468655)) (node (lf 5839151171) (lf 693629111553441800) (lf 5839151171) (lf 5839151171)) (node (lf 17249018097) (lf 8191246189211708604484) (lf 17249018097) (lf 17249018097))) (node (node (lf 12013723795) (lf 9150666010240467468316) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 134699301552136) (lf 100617327796375) (lf 100617327796375)) (node (lf 1826911) (lf 882782497342128140) (lf 1826911) (lf 1826911)) (lf 3309867)) (node (node (lf 1286284) (lf 12080300084) (lf 1286284) (lf 1286284)) (node (lf 35738289045536) (lf 137999044395034) (lf 35738289045536) (lf 35738289045536)) (node (lf 16040911015) (lf 972886377069330452) (lf 16040911015) (lf 16040911015)) (lf 10470121500)) (node (node (lf 10847144912193109417990) (lf 8855491099955487916090) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 58829174300739) (lf 1130512369932877872) (lf 58829174300739) (lf 58829174300739)) (node (lf 16175194349) (lf 972878685588357156) (lf 16175194349) (lf 16175194349)) (lf 15033171975))) (node (node (node (lf 42333143932933) (lf 1117021360649863274) (lf 42333143932933) (lf 42333143932933)) (node (lf 16174686383) (lf 16107044950) (lf 16174686383) (lf 16174686383)) (node (lf 134154915848402) (lf 7231862342004387381256) (lf 134154915848402) (lf 134154915848402)) (lf 3350935)) (node (node (lf 84023517546408279781031942) (lf 102266124582956) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184567) (lf 1103512759717183496) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610177917086) (lf 891789696731185164) (lf 122610177917086) (lf 122610177917086)) (lf 3178833)) (node (node (lf 14966579351) (lf 8043618185729653817398) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 134703462531104) (lf 14161584323) (lf 14161584323)) (node (lf 1925227) (lf 7453376400973216923670) (lf 1925227) (lf 1925227)) (lf 918833285130780683)) (node (node (lf 1368201) (lf 119859653066816) (lf 1368201) (lf 1368201)) (node (lf 129207314768067) (lf 1103490773108179006) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007267) (lf 7969876236634862157862) (lf 2007267) (lf 2007267)) (lf 16643981319))))))
set_option maxRecDepth 524288 in
private def p28763 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c643554f1b83da05840c0817d02f23b2403982531e522d045ad8b71174a10e478d8b2782922c9a794c1ed1d92094c039817d030205847948b4717c610e47988f3315c93c6e02a8f1a9e6707ec5eb4f3180aa00d4797c0651dd702ac77586809e5307b4764817d0302058411381fd04a601cc79486e10cda1a645a58bf700aa10e40554f2984a6176c1394ec983fa2f125ccc6530ca202c476b434f97322b641e68b9c83db19541a78ec9047a07b477f8bfa9e1b152c1df4eff8ca20d8c16a834c83db3bfc7648ba91782065c02b81ed00ee3ca43288f2f17ca09745e98073049e3c341aa8351058e0d8c0ec86d10e2e3b7434e80c9084a02aa786cbd3049e01cc02b86510302308477080ab0d3a19d43688ef9058e3c341a64f2f9d920d3c32a826904793bd612480570ca202ac778869d06ae19d41a686d1058e0762764c1ed069e0894328823517a62f9403982471dea05840c0817d18422d5c770805501561a7433a86d11d922f047788ef906ae0b1c1a64ec99dea05840f6834f17a601cc11a8be5048e06046108ee102fa2d5c02a80ab0d3219b4370822504de19441ab8ec906993bd60f6834f046a194c3288ef504c23bf61aa835105aa0dc277acb8703da0d3c11a8be51e5e2c045e98bc100ae091c03982250ca23bf477a834d06ae3ba2789c16b01f13bd60f6834f046a2f945e9819b048e0b1c7898ef49e5f081c5fd4f2b8e321b32784c6530ca20d54784835083db2c7c1a78f2b170e01bc32a8bd304823cbc0c0817d02f230845ab8b6f029601547708efd1e3202ac12781ed17813cbe1a78f2b04ba194478683509e5b1c6c35c4f2b8caa08fa794c34f0caa194405880b306a20a2411f834f0ca202c4059835105122f941ab8edb016a02b411286530c9e193404880cb080a2e1c1b88b01183a3bf416a805300ea2f041248ee89e4f10f427f4f258e361a6a1a7c34f17f53c8e35f818c9e33036c02a8f189db3194c3288ed89e4319441a880c906ae109478fc18b01563bac35f4f1d8ca2193c0a0c07902813c5e1aa825d06e13b76308860500ba017c1768edc869f2f4c328834f17ca0d8c1a682c705ae0b545ab8bc100aa066c1278201041a07645d48b010d9a00d478ac66d0d0201921a7cbd3069e089c5d48229163e012403b82471e2a19443278b871dfa081c5808f17028e026c0588edb02820b1c16b82d516de2d5c5e080db1e23066c7884f1780a63bf412380731e2e06040be817918422d5c5b78ee11e37036c0558f198d321a6c34e866d0ce219d435f86b90d5e063409484e101f53c5e12380730ca20d541a882d506ae19dc5e04f15869e2f4c0398651016602e4122826104ba2f045f2822704522ea458f80490136051c78a834d06ae2e1c33bcefd00ae062c35f86c50cda19dc34c86e70156112c13a4f1597a60d3c12e8be5044e2ea41308bc10336091416382d716ae081c5808b871e27015c0ec86cd0cda1a0477e8f1100060192788c05701f23c3e0ec8f0b8d623c1e38886d29dcf03e403287798d561c6434047758d821a9638d86a4869f193c4908eff17a601cc328864d0eea1de447f893504363c1c1a783571e16031c12e8be51dce2e1a1a7c651069a0d3c3288f0706a209841a686110c0a0bb418088209e0f193c326818102fa05e46108b5716de130c60e8e9f1e0e3062785cf0b1e1b0d8c5fd4f0b86ae2f4c32888ff0c9a24d410d87751dfe01cc5f28f0b030230847708ef09e17194432983551e130bec1b84f07891a2472746c07b1d193c1633d86d49e07146c2c44f018daa02ac33d86a09de719443278ef29dff2e1c77ec1610ca2193c0b1816516de2d5c77dc0791de53be60cd81d89def13fc6104ef5869e2d5a779c0dd02893bc61378eef81563bb63708eeb8e321a62774c64f0c9a09bc370866d0d3202ac21384291dbd3b9e328864f04de1b84373866d0cee1a6436280ab1dc2308427d8501031e051c771814116dd3b9610283709dc7052459c4ee18c9e193421a84311dbf306474f8c1c9dbb194405e80bf06a93b6e32880b101660d5276cc0b3019e3b5e1b883509dab125431c4e9d83923a72769c6510c9e3b4603c81449d9f110427f4ecd8c4a18ea765c4a112393b2616a8bfa869f0b5c5fd434d869e030c1a64ec78ca2193413285d71d8b03141a84ec3851e0dc2760c6250c713af63108ebc8c7b127c31e4ebf88b211d275ec2a305813aee0c083511d73031c27e4eb78c62186c33182ff0c9506960d2802c9d6b186c152831105813ace0c4835c9d630c3430f82a505813abe3248514865319441944ead9d561862140c293050203222efc5df0cb93aae01380290a69023e047815c9d5318342ff865c9d4f16a41d0841a9d4b167c1fb841a9d471264750c45908e53a7e03d843b0706102274ec621060e0afa74dc2731d331b3438c86e0865719441954e9780c20f0274ac7110d613a4e15282be9d2302ec060802c834b068c0d286189d1f018421d83c09d1b10f42044e8b888a0322744c42708a93a1e326865113c53a1612f85d49d072bdc2618afc89f319a432e44f589f2031427a4e8187ba131a73fc5ad0cb939f61ee84cc9cf703940ad4e7981ca04fa73bc6290c7939d62318465005939ce31e85f1057139c61508331063d39be270845d098d27de25084a913ed39b625084a9132939ae22784531445) (q (ReplayFast.packedGroup 6 0xd522a7cbc50c9a193c74f8f611796155443c454d863a15345f886e90a9a07b47798bb10c0a1834326864f1d3e15a41268bef0aaa3d7477e454d80e60c7411081ed1de60934374864f0c9a15345dd8b4316e63a7c138843717711536779820900e60c7411081ed049a193c326854d044e2d045cf8f691d3e05945ce84371de90c760f68eef0b0a0c74387854f086601d4779824d1dea05942a682271ed13dbe3268a089ed308245b8454d8336015c2a64f618ca20c4c180834c9deb066c02b824d0ca2193477a80ab044e1a7433a86d11df20b1c165834d060e0ae44bb4eef863a1c3c0f6843300ea3bcc1268b751dde084c5704eef82ca3cc41048b8c9613082411e49df82ca05ac5ac431d8e1e07b41108ef3168a1954326858504122d0411e831c8dc71b8c139470f8dd208847ab468f844e2c222a7c6e90a9e2ec22dec03300c9153e0f686e91de62eac2c286550c9a082411e8b8b063b089c49a427182ca084c1048add1e622e2a110c70f02fa3d4c0f68ef3049a1ba432a86530c9e193478d8f69063a153c1388bbb1d3e3d6c5dc8437044216cc2f585bc8ce31c6c34745bd8ca2193c54989e50432048c2a9ceef04e5088677981ed0bb607b4374864d0c9e3a7c5dc84371eb63bcc12686550ca6154c13986e10cda08842f58a8c8aa7089c5c58209176109c60f686e902fa3d4c387831d0a9e3da478d81ed0336015c779824d0ca2154c2de821f0db21b6c33686710dc21b3c77c82c7069a0d5c2ed82708b7b07b42de85b31de6195432986510c9e17ac54989e502463bd22a9c1ed1de6093432a86530ca217ac21685db0aa608644f245538336015c328864f0c9a2a344ef8f71024619b405586e10d3a09d433a83570da20d342a8c2c71df1153e327864d16ba2dac2aa8e9f16d10c767b4817d1ea63c6c77986e903da1954329864d0b0a0c745ae854f044e2d6c10485510bd62b0a2a8c6530c9a09b41b88a088a9f066c02b824d0a9b194410f86d90db619b433886e10d9e3be4163834d06ae09ba18ec1ed1ed205f438786e90a9e16147b08bbd1eda2ee42a8854d0b0a0c72110c6990db2088409180aa8a9f07b47b485850e1e154c2a7831d9ede13142fc831d1d0d3dc634c86d90156048c1114f6f8c9e19345484f618c9e19347b04f6982fa3d4c78d870f03da3bcc12686e90ca2193c3268bab16be015c2aa8bcb1d3e3db45e68bd1086605bc26180ab0d321a6c34e866d0ce219d437086fb0da23da40ec82c7069a0d5c13a85b315213da6326864f0aaa2f2c74f8bcd08661954329800d07d616cc2f58a929db7012404d470f82fa3d4c0f68ef3049a1ba4327864d1ed23a7c7b6870f17562f445af8bcd087201d402b817d1eda2f44328816f1db602ac778869d06ae19d41a686d1058e077a76dc17d1eda2f44261816f00ea015c055822500ea015c328869b0d3a19c433a86b90df61b440ef81db058e00240068edb06aa04a41f280b9028e102c04080a1161d3bf6039805703363d6410f86cf0feb1c6c36d470f83da1ba47798f6902fa176c38747f19dfa1b42387cf6d1ea609347b784330b0a16fc38786750da21fc45de80571eb11fc6327864d0fea15cc3f88f7115111fd6327864d0fea2a347b8cf5909862d727b7c0731eda19343278e9f1ea609345b58bbb1836015c7ac843902de3c027b6c4411ea13dae1ca853e9ebb19347ae821915793da632a86e90c0a18342b481ed1de6194c2f585db157d3d9e0b1814b015602147b2c6990e321a327b1c22d04e53d7e03b804301353d7632889dc8cff02ac33f86a295731a7405549db8ca2193455c89db043209ca7adc05700b22ee27acc19b03b53d5e32986510c2218141768f4f86e20d327a6c377091a0efa779c1ed1eae1ba45d682571de605840be817916c201c47a64ef39e9e1ba45d681ed1eb62f0c7ae80c71ebe3bcc7ac4f5f8336095c02b864f0c9a3d4c5b08f5f03b615545ef8e9f17c216147a88be31ec3130c5484f5f9ea62d847ab825700ae1b4433a869d015605bc7a88be29ebb1ba45d681ed1e9e2f0c0cd80771eb63d5c12b80570ca2193c32686110c1a18141a8835505f60b1c76e8b9905da07640648f530da22d8433a869d015605bc5f18441087a15a45ef8be10aaa16144ec812315113d6e0398bc29eb33d5c12b8f4d97ae08241098f4c9de701dc7794f4f83da3d5c3748bad04ae015c3288b1100de2f0c7a78f5b1eb202ac1aa80b91de72ddc0b1816516c23bcc5a34f5b833601bc12b80570c9e193434d869d0ce219d436d86d103b615545ef8e9f17c2161410f822b171e08245eb4f4f8dd22eb45e1819b162207b47ab825700ae0b1c0ec86d10cea1a747a78f5980de05840554f4f975a2f0c0cd825700ae0b1c0ec86d10cea1a74588806f1eae3d3c0554f578c9e193421984371eab2f8474f8bde9e9f3d3c7a98b6102c62dda7a9c0791de53d4632784fe9e9f2d1c0b28b769e9b2e3c5728f31168d3d2e74f8c169e931abc07c4f4796d23a7c5b54f4581b63a527a1c065000603e27a0c58517e13cfe041826f1e7b1a3c371c71b0dc53cee79b80aa9d2b3a540554f398e2e1aba79bc6af1dfb1c5c34e4e958d3e3a5407c46e983e63bf233dc67b0dd13cd679a8b6d02e62cea79ac16b02de2d5278dc07100e62d7a77ec2610ca6194478d8efc9e672e4c1138bc49e53) (ReplayFast.packedGroup 6 0x3f7c2a58f4d1fc2159c5ce81ef17dd3f865d481ef17f53f7e06280c3017a19340f585d703422ea27eec0751fb205e40b080c5018619347ee85d700ea014c2a58f4d0ace30047ed8bca9fbb301c5e98fdb84a23cc27ecc1d5023e153c7a98b43168a2d3c5a985851f9e2d5a5a7c0c5016e193c3268e9f08122d441be83cd169d3f3e06280c30c9a2c862af85d683ab05ec0bc8f5302c2014c59081d5169a2d5412a8fcd1f9e02ac34e87170da23be45a241d5964205840ea8fd784aa3b9a7eacef916e93b9e0298f430e121b540ec8009000a3b9a7a1c0530d121acc7a14fc988723b823f8c7f103bd07565908f5302f2184430281d505e205ec029864f1f0e2df460280650d0e1c447e4899c9fa7193c4ce4fd197063a7c5c04fc98d8a1ac40b080b700a6193c32880f901fa034c2708143028e06327e3c161016e014c327865101f2062c0698fc896433f1c5904f159e2a1a62590cf5302f62d547e68179169a09540b080531f9e02ac34c87190d0216f45904fcf80e62d127e6c64f0c9a10c421a8b531d3e2d427e3c17900a60b347c380650d021c6434c86ab1f8e3f2e1278bc69f93051c0a14fc782f205ec602816100a6193c3268b2f01aa03ec2468c011d3e300c03a843101553f165ec82cd168d3e26328825d1f113f0e74389b89e4b003c0558f250cdd1b7e38486de9f830b5c7634fbd9f7a2dba7dfc05d02fe041a7dec31b17a51bde37886f68a9b1934212854d17823eee12f8fb98bca174a7b2cf6501553ede34d80aa9f6b2f0c18d8bd8962b051c0a5823516293ece777818a9f632b643484faf81b603e27d6c45d09c213227d5c65102f23ea612e83509f4f01cc10e4fa59ea604527d1c05302ca062c07c8f390d853e3624a85109db71c14378869690a71b7c3848694846b01dc06682351db519fe33f8704901f214c078880e9daf1c2433c4ec78ca20d8c1a646a18d4202aa3b6cb651ea62d32371cf5316c517f614d82ba8a9f17f47c6854f1dae3d4c7638bd9169a01545be81650dc6030c062817b180a2f1c3268073048e1db460385d30bae17642a585531dfa10d45d9856718011db621c8fa48dc73d4c7638b4d16fa059402a8bd90eda193c3268651028a00a45e386e31f46301c7d28425086610246014fa5848e01cc055869b17d21c6c36d81fd043e066c5d94fa396fa2d34329864d1f0611142218c050a263004282848d14d93e862b985d68dc72f645e3824700e619340638fa104c62ecc77e819b0a96087c2e786db0bb21b8a7d0c2671f3f07f45f44f9797d2084c5764f9583de2fa2763cf530ca63b1c7ca836f1f353e5630886050caa0bc417581ef047a3e5a763c6110c0a19547cb8e8705e23b1c1754e8786ae3e547434f9b8c9a19447cd4f9d85360c8a76bc54f1f1a194c1b78ed69f373e544dc476d8caa193403b823f0ed93b5e76b8b589f33015c77c8b5e9daf3e345b0854f16ca19341ac8a088a9f3e342a78ed716c13b1e0f7823c8a9f3e1430886051ea63e2c0bc854f1d8e0bb27c6c5fd1f193e4e1b18b629f1b3e347c286110c0a1934328893505060d341a8817d041e07e41764f8d9d0e18443028f9316ca3e5c1418f95041e3e327cbc64d12693e563268f95066228227cac64d13613e4e1078f530c9a3e4c14189349f27193450486110c0a0bac743864d17d20cc44d845fd8bfa3a1a7c8cbe903de07d45ca822717b13e2e3288f851f1305e41aa45fd8bfa0cbc7c5832305422d7c7a98f889f1b07e41744f8b9f163e341048b629f1b2d6c1138b61041e2d8a7c5c32f0c9a3e2c1988a091f1a194c7c7c20f06dd3e36329836c9f173d4c1978f898c22181432689b105d607f417845fd8bfa1844326832105420a6c4d8897705ea0b027a9c1771ea53e1e0198b2e9f0b09947bfc25d04413dde14d83209e9f2d7c2c28b6a9db302c476c4e839d062b4276bcf7704d2194c3288f4f1eee3dfc134822104ca184430286530ca20bb40be8ed69f0719347bc4f81848e09245d54f7f84d23b1e110865306e219441a681e91d8d0c7621a843106393df6328817d05ae0d527bdc0cb1ebd0bf632882fc9eef3dec7bb42fd86aa0bf41a84f7b84ca19342a780c51ef3175c2b985d28a9f19442a74f7784d208827bacb8302ca2d4a7b9c29b0571277e4ef8b3b02c62cf27b8c16116ea058c0b28b5f1ea62d12779c21f01563c9436d46d98e321b62347cef30d1e2c3a7b4c64f0c9a2f3474f8bca9ebb1fc477c4f578e2e1b4277ac0f916893bce116822917193bbe3618ad98e2e1a1233ac64f0c9a2bdc74f8af28cdb015c2de454d8c9e19342198437063b2eec74f8bb884e301540558f3701fd08862a686e9063a2eec0f68ef304423d5c5d580730c9a193c74f8bb9086e2d0c126827116e5153611086e91eae08242a6454f86a20bec1aa454d80ae153418e81ed1de60934327864d0426153c74f8b9f15ee065c01a8ad90cea09cc2d9866c8ceb015c37286750d0a019256cc2271799153e109854f173a0f4456c466d83b63c54366454f83da3d842a686550ca6153c2d985eb1109153e77981970dd21814306856900ae07b412681db0d9a19b4340854f15e6276e01a806490f30df4211454f8d9a19b437083d103da3bcc12686550ca617ac2ed89db15c115362a6831d0dd207b4327864d0c1a18145e68e9f0ad2153c5d5470f818a))) (q (q (ReplayFast.packedGroup 6 0x16e6001802f16aa075459d864f0c9a2d3c5a983398986077e2c28a9083bb19347dc402f800605fc0c08b4d167a00bc5a58359041e2d1a017c00302fe2d0c07b81d5167601c40c08b4d04aa058406280c300a6193c326802f03b6152c2eb8b570aaa2d4474f8b53086602ac34d871b0db62d1418d8585044503de0cd8b44805f05fc00181d516762d0c0c08b4d04aa058436887170dd62d1418d833880070584029800303ba00bc07b8255059a16e47ea86d10e2e2dd4375833681ff03fc0ef45b984aa07540b08f990da21c5c375833a81ef03dc0018b7c8b63031432680c31f710d3e12480c5018619342eb85d30a9617640ed80ff9d3209d207bc0030b722e1401781dd03aa2d6407f834f018a030c029864d16f60d8c5bb80f7170e175c2e9854b0bb209d437287170da23d645ba40f78b620882017c00303aa03dc2dc802f16b116e60c08b7c805f000c07b8b8506ae077407f8fcb1fb2036c0388161018a030c05e80530c9e193421580ab0d361a7438d87170cde1ae437d86d103b6152c2eb8c070aaa300474f8c03098604a40a3802f06e60f0a017c0b1016e014c00783e5005e00c4205809d162d03fe0ee80030ca20d3416380ff069f093c5ba40ff80a6036c07f8b83086201c40b0834e81ff0584327864d1d3e2e0424680ff16ea1ac41278f071df103de0ee800301ee07543088605065e0b341788fd31d0e2d6416682550b7119de0cd831b044a08722dcc0710b722e040b0805308520d3a2dcc07102c2014c327864d1d3e2e0c1f0834f81561a7438b86d11fa907760018b728307193c3288fd306622742002c64f13fd000e1a78183000600140ee82c71d8e2ec20eec34f0306000c0c08bbd03aa2d740b080531f5e1aac38c86bf162900160c1834f00060314061864d0442175c2ae8f488007060402989db03ba1b0c36287170e221a1435786d10d3e1b9c032816100a6000c07d80c5017a014c0028bc317c6093c7ac848d0a960f1c5ef400580620014000802f02c2031406180530c9a092459182750156076c0a385d90b72174c33b41dd93b606040b080530322062c0a381dd0d561ac438c87110d021b8434f86d300ca00bc000800500622c8c2828be29647058406280b1018602dc326824904de09d405581db044a17642dc809b0ba62c7a0eec16103160644329865103ba0b1c1a689db06e206040ea8053166e2db45c580fb01aa2c8a59bc18102c2036c0a480fb166e2e2e32784e11ec221a24edc1dd058e06040b08ec717ee276c5c983c10d0a1c5c3618b158a0a06424edc1d516c601c40b08053162a2f1478c824f0a9b10ac05543c180a6276a0c1c3c102c2060c7eb818303aa0d3c5ae80db0a9a3e8a19bc31b066d060e07b81d503063f1c5ae8bb30a9a07545ae816116520c6c5d54b2981b601c45c58126869f19441ab834f058e0d347e38b289fb3066c5e34fc7859a0f0606280bd07a20f5c6008bfd06f60f025c5c64f0d721c6c360818d0a0213d2594c3570ca20d3c163834d03aa2ecc198815b03aa2d7432888a90a9b0524594434f83aa0584029834f03ba2d740388faf0d561ac438c87110d021a7c2a680ab1f8e276c5c54fc780a601940188b0d046a3e045d6454d863a2ef40c08bb306b215345d646bb84923b9a1a7c34f03bb014c0b086bb1f5e1aac38c86810d621c443698161018a030c029864d1dce01941278257000a07742a585d717a51aee0ea81611dce093c5af434f83aa051c07b816100a6193c3268b5d00e2036c7d786b10d5e1c4438b869f0d76049c094834f17763a7c7a4c3d117710d3e03881610c2218142618bbd03020bc45d98e8706660f8405541d582f607541a78fdb17790d3e7ec817b1f8e159c379834e8acf194c039807516ea3da424685130a0a1f121a7cfc7069e3f640bd817902c2014c7f18bc70ace02ac34e8f150e2e000c7a4456796ea031406186530c9a09645e985d70ace144c5e58505091a29ba7f1c34f1fb205e40b080531fc6000c7c380f904a23cea7f3c0531e5d3f96128824717b13f8e7e38fd9023e153c0bd817902c2031406180530ca619343288f1501560944129821b16fa301c2eb85670a2630047efc505091a271a78ac0531e293f1e1a78fd902f605e40b08053180a2e145e8807304a23f7c05586990d3a1c6438b86bf0d5e3f1c1ac8bf703ea2f8a7efc17b0c9e19347ef8c1b1d3e10a460b434f9fb207540bd817902c2031405b864f0c9a0d3c5de8c0517a22fdc039825103de2e947988fdf1fc3306c74f8c0d8812305c1be83cd18193f7e06280c30c9a10bc2198c1718423f762b385d6869f07541a78fdb9756075437a831d02f22ecc0b0805300e6094479746f580662ca218ec64f0c9a0c721a7c34f0de710e47e78ee0869f1bd401a834f0de61c643408f4d80a60192786c25917a51bd61a786f50e2e1a740bc816100a63f6c0f78f4d172a01cc7864fdb869e1bd438b869d02f205845e281f300e62e540298f0d84a202aa5cec35904e90d3e5ce8f0d03e6031405b80630c9e19345cf8e9f08120df41a74f4d978a07bc5c64f0d9fb2014c0bc82c7173a3c347a68ec89e1b031406180bd016e193c3268c031d3e1024600802b06e6123478681ea9e9b01cc7ec81611fb52e767ec811f0a9e05e40b08075173a16145e38259178a07bc7988b8c973b0b1c7ec80531fba) (ReplayFast.packedGroup 6 0x130c60e86530caa194418d829304b61312149c4c305263072167c4c3024a30742608fc902de01c400180530ca22f3412980ab0d361a7434f871b0e2e1c4436d86af0da21bb4167833d18060d541638eec867b0c6c19e44c58bd62f842ed89e4867b194c328851313a62e0a167c253000619445dd82cf18060d5416384c4859f2eec0cd825302de01c418d8223067a160c16744c580a63be2149c16f04a6276a092c64f0c9a0a4c092807b1d3e10fc60641258526306c262812500e2014c2138edd048a098c1328bbd180a2f440cd816d01561a6c34e871b0e2e1b6c36882231df2161c1674edd9dba3e0a74cc2751d323be2780c36317ed3bb61708faf1d913b76149844311ff0f4460b429391fe099478c88ff04c6091406380b90982130c0b7812500e2193c32682931dba3a7c204837d07a20f5c6054edd80a62eec215819b01561aac34d869d0e361c5c36d86d10446076428f82ce91ff23fc7c1455f800619441aa82c717c2157c1238f1117752e6614083631db923fe0928b990986110c21f8c131e0223fa1a7c229069d2e6614982511e1a130c0b7807100a6193421580ab0d3a1c5c3688b990bae152c1e88c1304e23d645dd4b998986110c1e88c128527130c1e88f68824b048409282931dda3c1c1328b9918093c1e5aa80030ca22e64602835506a20b1c1ab8fa317093bb67768f0704ca3c661e88b8a9e0f3c1c786c43f1f053c1e77684c30526049409080030ca23b24601826506aa0d4416383571f462e0a149c293173230141328f7d17ed2e6618d8bd08527194402e8eed07a22e2c132800306a23df4261864d1e0201ec21f80c90ba60a4c5cc4f01980609947be8bf09ddb0c6c774c3d116b53b8e18d89d09dc33bfc5e246a38d4602aa76fc31b0c9a19442c289e29d932d542618b52974b2e941288253180209c46034ba5978e2f2c13885b4969b16d45a64b8d8c9e193476f4b8b8c9e19346008c051d3e130c6014b5b9ed2130c5e84b4d978e094c6034b2996ea0524595402f80a603ea001c00303f200ba47fc64f0ca227444e484c3091a2d4a379c54f1e9e2dba1f5c58507d51a16198818a8b6b094478642718c9a3f720f7c2510636002c006812d07c6088a017c02f000607f45eb402f80063f3c01741d5863626ea017c1d5000600bc3748b7d16ea2d6418d802f000619543288b7b03de2dc411e822711fd03de2468270805f000c06280c30c9a00bc2e986e901ee0d647cf40f7805e000c062864d0186174c374865306de03dc342833903aa3c6c0b080531dd2075478d816100a63bc432685b514111a161368f6f04da19444dd800304323b2207bc6530006031432680c3005e174c374836f01ee282c1ac8f91178d03de00180c50c9a030c01785d30dd20ce4329836f14160d64603842d03aa3c6c0b080530aa500be00180f7005e1ba419c85d90d0a1bca593c14b06b222ba342c053006a019434287170dca09cc5ce8227178d1bce00181d502c21bcc0bf8b4d16822e545ad8b27171a0c6c5944b4d83e6000a47cc69901551bce5d281ef17ed0d3e1ac831b11f103de00186f30bb207540018f1b02c2014c01786e9067202ac07b86990e321b845ce8f9486733f941258bc681ef02ac2a986990e321b845ce8bc7044e2e52017cfcf000707540b080c50186014c326802f01ee05f419c85d30bb22d340018b5d16e62ecc5de831d00e202ac34c87190dc20d3c5ce8bac869f16c419c4003867200bc029800317162e142d88be306b20d3c0cd8bd097172d3406280c30c9a0ce42eb854b03aa05840298b8b1d0e3c6c5af819b0d553a1e327864d086210d47a34b8b969a0314061864d0672175c2a5816100a6193c0388b8b181e1aac21884351fa1303e0cd8b74971701c40018b4d018a193406183390ba617640b080530b62303c5c580ab06b23bb413a4c0f818a030c32685d7086210d45c98359069e066c7b44b938aba2f7a5c5c0c50c9a030c19c85d70b6215745a7c3d117bd000e5a680c50186193419c85d70a9603dc0be802f00060584029876d1fb23014038842b0d552d3607b817d169a09547e54b4d81ee05f45d9825117550ce607b817d06722c8e591825704b22eca591cbc104aa301a19cc0f702fa00bc19c8b87180e30845e981d516de01c40b080531dc202ac34d871b0d72031405b864f0c9a0c6c771812b0986307474f840918320df41e68c0e867303dc0be802f03aa193c3268339177a30145b68bd106362c8c2198437166f3d2c60d4b2397a2066c0ea8b6d00e2058406280b700a6193c32680ab0d361c6c36d82230b0a3f8219cc1d5018a02dc327864d0672153c7a78e9f08122da41be83cd16cd0ce619c8b7508720584029807101560ce4591869f0e221c1c59b84c317992cde0b0850509d92c8e06280b70c9e19341ed840906fa2f241e68f688673193c32680f702fa10e40b0805300e202ac34f87110dda0ce474f8b2307a22e02591c02f01ee194c289864d0c9e05f421c816100a601c4055869f0e221bb419c8e9f0ca22c5418d89d38a0a274a58ac3d118010ce60b0864f0c9a276c19c8c0293b7193c32686510636274419e89e3098613042c18bbb059f0b3c16485f88b7316144e640f780062d14001802f16aa3f345a180f703aa2cec0388161018a030c029864d049e16e45ab85d70dd7152c355cf0103b5)) (q (ReplayFast.packedGroup 6 0x12404f809b0816051c1f4821902550f0e092864f0ca23b8c1e884ed0ed22f2c030855d07ae0f0c1bd8bc88ed3049403880530c9a031c22284431dda2ee4600825501561a6434e87190e2e1b8436887690a9617442ec827503060b1c77c8bca8ed32ee40298f59179513b60ee812509d913162ed84c48b73300c2c28a8c89db193c3288fb513a113163278a9287d73e04138c24f175904a60948bce83bb000c1f581dd084a10a42168427171a098c1388c1283bb0fac12d800303ba05b477341df89fe3bb20eec1dd1dc20fac001825b0ca20d5417082c706a23bfc19784c5024a193c3268b4b067a3c242e98b9905161f4c10c876883bb13141f5800307a2077459081df180a3db460041df824a000c32784ff0c9e19343288c1717a2308474f831b0b72306a0eec07100a613141f5825b07a22e9405581250c9e19340ee81df0d3e1c44383812509d91ec620787b083bb0fac12d81dd098b0fac12d80030ca2131419783551dfe3b9c16382e107a23c440f68b4b80e2014c5e2825301561a7438b86af1f5e2d2a788c44317dd3b8677083ea9e13193c32889d083bf2f1c600833d1d3e077c60144ed8c9e19444e884ed063614145ba4c0b98163002776c16d02de3012262c4c5178a2fa40928ee98c9e194477144c583ea0fae00183eb084a10a47a88f0687d73ba41f580031ea21312774cee907d6194412e800306a20d8c2628f6d17dd131678486530a263bb42624f0980060974328835106c62dea776c1250c9e14145414ee987d6000c12e865106a20d8c774816316f53ba677483eb03da194412e800306a20d8c5d8800307d609743288355058e01c402982570aaa1fc63f880aa9dd30fac221865104ba000c1a8836307a22fba33bc24f1df1179632685e487d719dc1f580030c9e13fc2208b1496371c6c37d46778cee1094214842d084e2ff45c6467787d6000c327867709fd1bae03d84048cef05b41f5812500e2014c2208445087a2c8c055869b0e361bec33b8bb917762f041bb8ee88cef01c40b6805301561a6c38d86fb0db610f4220812507a2301c609867707d216145e543eb824a01c4029864f0c9a0f4458d8f071dda30145d98c0102de018474f8c0317fa2c8c19e80ab0d361c6c37d86eb07d53c1e327864d0856109c59b4eed82da2c6c1e8812500e2014c5fe8b2301561a7c38887071dda3c1c327807102da014c05581250ca23c44771869f0e221c1c34d871b0df605b409280711e113c46030807102da014c375c373001a1bac1e14f0d88a22a4a780c28d01912c6e1e881250c9e193458d8c011d3e110c601833d03be2f1a1f5c3eb178d2c6e21283d1024a01c4029864f0ca205b458d8b2301561a6c34f871b0e221bec3838f011dc63c265e884ed089a0f947b44f0187a2014c0928b1b084a01c40b68b2301563c0434f87110e0e3c2434e87170da203041b9800d078a152c0ed4f0982da1094783cbbd09da14145b94f01824a3bb632786511817274418d8bca963705b42128071087e110c6098bb904aa02ac34d871b0d721b6c37d867707ca07bc5e5467784aa02d405d8071081610342078c0b1636012c5e58677013d3ba61f58baa965309545d545e58a9617942e84129818218443028129021a041c08882e8825305b403880d3025a04a418d8b2897270cf413280031e11160e0558f3701f503fe00180530c9a1944132835106aa174c2eb8357058e17642a5855d172603fc5dc4125824a193c001858309fd3b9e08f865102c6277c5be82e106a93b76327864d181b01ec20445838b060494220844507a230041108003018e19442c1812508820f446064c1d859a26062c289809703017c12d80c88b07193c09280031e4e2e02138c07b0c9e1934204837d003e101432a825b0b060322131c26304e126e61ac89b897fb19347dd4b8197020494001864f07a2307476f8bfc983b0f4409280030c9e301c27f4b218c9a2c8260cc0530dd5301e220844518312c861318b2097032e040924bfd9d9e304a5c0c0030c9e0f447678bca969f0b3477349d3849609545d648ff8c9e000c13fc44509fd049613f81250c9a193c74f88fe859f15544ec412584fe306c1678c05024a09fc11084c58006194412e8f0106a10b3e092827f18423b7c5e842938c5e17e213fcee9024a0a4c13f82cf098a1ba478c44c5824a3f24774829304fe0b3c19e84c50c9a193c74f86530ca2274a262c07102de094c090825b00a602ac34c87190d7e19343278e9f09890b3e18d81f9059e1934328864f1d3e194c32a85eb13ca176c5a742cf83fa2fea13fc12505263ba4167827f00f6193c32680c708120df47bf8b8b079a2ff213fc64f0c9a3a7c197831b04ce181430685690c9a194426089dd13c616cc13f89e4859f04947e48ee9059e0cf4326864f05263a7c3298651180e274e1e88b810a26274a603c07102de094c02980ab0242301a606cc0106a20d8c5f74c078d321c6435f84c580060f442628505170113163288c0106a20d5c0c78b80859f04941498ee906360b3c328864d13c618143278e9f0c1a15a44ee85b313ca194c32a84c50bd5276e1be8583819a108a262c64d0c9e3a7c1e8820f17dd0b3e326864f1d3e0b3a260c20f17f50cf60f68c06859f0f4460c4293824a130c7e4816f00e2014c167824501561a7c38886ed179a0a4c7c28c028527) (ReplayFast.packedGroup 6 0x174c5cc828b0ec515465ac8b3b0ca61944222844316da144c7ef8b68880b04ac07f80030ca209841aa82d506a2194c2028371098b193c3288079000605140698f1d028e04ac130835505c20b1c1a8835700be014c3b48a89016a10940398f2101562c940198f14880b04ac07f800307d71944130835505aa04945b141df9f563e241b182ec81ff04ac001864f0c22181432880ff048a0d441aa8357058e077c03c8f531e3a0514176814701a60d8c1f58a8883bf19440958003048a0d440928b5d04923e4c5b040ff830604ac1108405084a193c32881df00f2000c0a280d31e3a051c0958f530306193413285d706a20d541ab82c7151203fc217855f16a5101609581df1f0a193c3288079000605140698f1d028e3d4c095805306a20d541ab82c7151201cc05586990d3a1c6438b86bf0d5e062c07c8b3c83bf060c095832f024a2dac5ae81df08662e4a0efc12516d601d4095800300a61944055869d166e2d7c38b82650da215441aa41838256049400186110c0a194412e835106aa0d8c37182ec8257193c326812b0da60494095876d080a3e1c2a7807503062ecc5e383390b0a0cf40ef8fe702e63014164c4451641077e212842f04c630020c1c12502561db40c1816516f9060e202812b17b2193c0018b2f0cda1a0438c8699049201d402980ab084a10c40c1412b880a0494001864f0592161c19c86f50d6219343278e9f00f60f6c092800300a6194c32a865107a22e340958b691ed2051403980290812101c212843d081602ac2f581df0d32176c262871914fe1bfc27084548deb10fc59045878c9e0b2409280030b0e1ac679384ec8b0f10144e9864d0c9e0b2474f812507a22da45dc8f530b0d16f624689988b6b19343278e9f024a000c21f8edd00520df47698b67079a2da2164c1250a9e0b2459b8f53139e0b2432780030b6a014c2de8b35179a00cc0398f15015610947e484ff183516f6164864f000616d402980750b7a02ac212843108663bda2dec1250a9e014c34c87190d021ac42c285bd16551ac634c87190d02014c2de8b38897f25fc5ab431d97c22f0c2c28be485931ac459086b111fe1ac4001864f09fe10144e9805305922eac37a8bbd00e60c7479742c9880a1ac41e882c900f23d4c001864f0ca2051400d802913a612fc2c383c91366066c03980530a9630647ac84310daa2d5438482cd1e85161e5a78b50897f2d3c5a242c993a60494001864f16d62d7427f812516be066c2a7858700ea2d84029864f0c9a19442768b6d1d0e1aac0558c190d3a173c38b85d90da2154c77c82190c5a0b244e884bf0bf126ce5a78b5291ff0494001864f09fe13b2358c405024a014c2128445088613b419c83d118262ccc03a80331e5d0ce67f28339178516e622183d116d11016092854f0c9e19342dc8405067a1ac42c286d398063a7c58a46b1978e10162dc80030c9e195432688ff0d62096c3b48b3700f6101420489db17011ac647f81250006193c326865107a21ac403d8e9f08122da401481448d630f442dc8b2311fe000c32786110c0a2cdc7a9876905e213fc327865100f2000c0a280d31ea604942a7805309da2c0c5a68f6917762d4c0cd82cd130603e410c86b111ee1c4413d86d3136616cc0f04b4d8c9e194403c8003028a034c7a981250a9e014c03a84330b0a2eac5468b4496070494276864f0ca201e4001814501a63d4c0298bd318422c0c0398fc91e752d2e34f80aa8ed3193c3288768966f04943794a89968a3e8c5ba48ff83f204941e88a8909da16e459188fe951304942a78003180e3db421e8bcb0b0a304a47fc4250176000c029864f0c9a19445448f53028a034c47f83db1d3e3da45dc8b5100e62a361668e9491ff1094092854f00a62a3403980ab0d3a1c5c3578b030b0a2eec47f8b529607014c5ab88ff17812a362128053179a2eac5a28075059a02ac79b8ef4951304942a7864f0c9a2da45b78e9f1e9d273e0b88b5716a625fe2c28b4491ff0b3407c47d397a615545d546fb8c9e195403c807700f62c0c20f87b116d516e612f81250006193c32885b916ca01e478e814500361bec2218b148ed301e478e814500361bee37d80c88b732ff4092844509da110c21285b904a201cc02980ab0d321c6434083d100a616f459940f7859a03da37dc0cd02bd16e65fe844307a22f2a276c17102ea2d547a98b6c87872ecc19e864f0c1a1814326856918021554544427180a63a620f7c359136d060e27f8c04800b060c00241df8c9e193459b4125824a10a421684271e0e23fc5c641dd86360b344bf412b8c9e19347aa412583ba04ac11081dd0ca6195409585eb024a13b4262812b169a01c4029812507a2077432986550bd613b40f7816d01561a6c38d86fb0db61ae408f864f0ca2077a0f7c64f0c9a0cf46008bc70bb63a7c2dc41df971a2f4c7de81ef139e113c1f2412b87a2000c328812b04ca0d540ef8b2105aa3c420efc1dd03be09c47c080fe84e3000c328826506aa0b1c0388053088a110c5dc8c17049205bc0558f5d1795077e5ef844304c603fc1388bc282570f44092864f0ca204ac5908443181504ae1e884ed0006193c3b481df07a213b43b4812500e2014c327864d078630045d98e9f0492300c5e380ab03361a6c60c871b0bae173c35c86fb017202cc2ec8553044a08a41138b17172a)))) (q (q (q (ReplayFast.packedGroup 6 0x32422085eb1eb6088418d82710d361c6c36d821d03363b7c5e0421d843a088c113858504162ea2110cbd316ea0d642ed8a0a843703dc094865306de0d3c32a8651047e057410d833d01ee04a4329836f069e057410d819b00ae274c0b6807104421c6c34d827084430c6c03886db1dbe08741148b1e84372dd45938b0e83df000c326865116022b8456a8585063626e2095c0f70ca60dbc10d81ef03ba274c110812a869f1934328831d1f6a278a094c129018a19340618f78867b2dcc1a78b0c8437194c07b836f043504a607b812905ab2f3418d8be10ca60dbc5c183590ca226ea0f7c6550ca208fc0ae81ef06360b5419e84c3170a0d3c58e433d8c9e19444db88fb06b208a458242d58c9e19445bb8b1117c6052c26188a483df193c5e18b0f16ea2f440a58359098622aa0eec0030c9e19445708ae515aa3a0c18d81ee82570c6c0958bbc825304a45d5831b01ee2eb432786530ca20dbc5b98359136e130c13f8bbc825303dc09489d30c9e194c1b781dd04fe088602b816d00e2086c18d819b04e21a6c38d86db043a08941104271884e02aa110c0cb02b63d7a10dc6530a26193c5e18b7517a20d64261850513f5077632980f706de193c32a841f02ba09fc32a823f0c9e194c328851303ba0c6c11084c3114a26fc4e589b711f602040c48b0483bb194c2898bc3161e2dd45e8840f06b214144f5412980062b8418d864f04fe086a07bc0f7025216c4379412983ba04a40018af7041a2fc2094c6110c0a0b54178827102510b5607b817f04220b3e0018e831dd22b82138c5b101ed08863288b1d170a052c20788a28437194c28980030c9e19447418afd15aa14144e541dd800604b2094c2110251060e18d89808253000c570831b0251049622e8e80824711642fc40ff9eca021a07bc60d0c0a193432880f701fe1bcc0b68eed18062ecc5e3833d1eda16142b48c010786155409189d881ff03fc5b2821b09d903fe10d8eec81ef000c07f80f70de6049409686110c0a0bc4328831b03062eec5a982cd1305060e308860505e20c6c1088129800619343288add159e3074580412581ee1bcc308860501fe0bc43278bc717562d141668125076a3b3c3278b5b133904963068605179615a43e989ac81ef184430280ff05e2000c32a825f01ee153c5b28b6b15a22d7459d805b019e0b340928443019201dc0c186fa824b2d7459d82cd04362da42de8b6c81ef03fc09480f700c20ed42218f6d04be184430282f10c9e19540ee80cf019201dc20f812518062e2c3d88b16824b193c326865106361e3c3cf87a10f3a3b241ee82cd177503de0928f1b0436077407b820d17d103de10d8bfd063610947ad8f091d92088406d8bbb182603dc60d4221884a130c7648bbd01b62a320eec6110c0a0bc4001864f0ca22b745678aed1d060772094c25f0c22181417880030c9e19543268ae1178e2f345d58b4500b6033c16681290886032403b879b0f2e060e20f83dd0f2104a65a2864f04362f2c5e8848d0986264a07fc12901fe060c379421784fa03220c1c2110006193c30686050c9a194456e8aed15ee2c0418d8585139a3a0c7b68569059e2bca07fcbfd024a03fa095c4c31e1104a60018ae1041a2f12092c12504a2093c5d9412596522f1a07fc4431eb611142128f1b000602ac07f8129024a04ac568820d16c504ae2228003025604b61088aec82570b1c00180051d0608345f884c317ed049621284431eb602ac34e87170da204947cc8b5c824b10942218f5b01561a7438b86d1088a1844302812505d23be45d98bbb177a130c0024125884a110c7ad80ab0d3a1c5c368869b0e361ae42228003024a0c6c095820d03b22b72095c009033604b45dd84c3177904a6329820f06d90496001820d15d903fe34f87110e0e1a6c38d86b9084a2f1c5e68b5f17962f445ba84c30a0a13ac242812880071944001812b01fe0494130835106aa0d5c16382e10306085c4ef8405087a1da210bc217030704ac09280030ca209841aa82d506a2194c1b8818302560494001865104c20d5417082c706a20d5c3b48551080a11140f6418382560494001865104c20d5417080ff1e6a0b2459b41258256000c327864d0ca20fac03d8125028a00a420480c7087a0d441aa8357058e1012092c12516be060c0928b6116ba0fac095822101fe029c09580030c9a1944132843f06a20d542e98357058e176413843eb87d6060c09584c50441157e38886a88aa303fc092854f1ee216147ba44c58256000c327865104ca0d441aa8357058e09fc202c64f0ca201e4001814501a63c740a38f5301fe10147d181731709101659e816916a90fae0c1812516ba2d8409280ff014e04ac001864d0ca22cdc5af826506a20d541ab82c704e217642dc85d2843711145fe40ff825603fc10d83eb0dea1ba21f5c12b01fe086c001865104c20d5417082c706a20d5c03d864f07d63c740a284c50ed2051c069843f1512094c0f643eb800604ac1f5821b81fe060c10bc12b0b6a088207fc12b01fe000c328826106aa0b8416a83510ca610141b8864f0ca2154403c8003028a034c78e814702560d54163835106ae04942a780630ca61da47d28a8902be094c10d821703da206422280990516144c417883708a220d22a8c6510256000c1a881250a9e193459b8b5f048e086c10b8b610aa2) (ReplayFast.packedGroup 6 0x1b8e1328e8a8dbb110418e46db8a4a120236ac5930d211b4e2cd84808da33bbc0c646cd86f61b2e2208e968d93104404246c5816602c41a842398472197235dc37b1d2d1ae632484b68d6f164479146b184ca1752357c18109ed1aae1ab83528d5305f408546a786f6077a34fc5a104791a762cf865c8d37151c1d7469995b23d32347c163029200cc032467d86f60eba33cc38106fe186233bcf4d0ef2131233ac26506a519ce14c82b88b2b06cc2ca86dc8cdf0924302c039045a1812177cf5709a90b9e173860b05dd192e112840b013d18160378f3e81ff01bc07f45e580ae1aaa2dec0570fe116e60b28f308b6b19a4757456789be159a2d8c24b173907d60b281f4805f0594017459982ca1aea2cbc24f1df9049e038812683b3015c0ec408780de021a10fc073043d020e037808287cf01d41f343bf80b20efa0f0c05703c103ee02a80fa81fb015407e40f980aa03e21f2c07507c90fa603a83e8810b01bc042422380e6088a26cc71709b1165638b86ca8b271c5c35345918e3223e22c3c7190df1154637887148a9b1bc438545498de21c12276c7090e25137638886c489af1c6c26b44db8e361b22007c67d001d1366339800e89af19bc007406580a6019226ac0570ced131606d80551e25100603d8400814701dc051409f80ee027a161c6210585100e03d8402880f01ec20344bf8c9a164a0f5c05f03d511fe30f847e8907193c26b44818c9a165a23ec64f09b1102632784da880b193c26a410580ba0412086c05d021901b602d806c813b01dc04e409b80ee026a050c0770141041e02e810687d718742a443e18c3e120a1e4c61f08f90f1e30f8480878b19342ca43c38c9a16621b1c64d0b210b0631082c0858b188416242bf8c420afa1a7c61b0c950cb6328832c864f1944193433d80f239e209fc079027d04f603c813c828701e40a143398c9e137219bc06107890c7603083c681570f6c05542f1800619d216ac6211d250b3e1c18e8e8593000c57e427180062bda131c00315e5096e0018ae08443000c567421d80062b2a10dc00315d901967d98064841b14c4016410980ba0422085c05d0215081e2d6823c83f716b420d41ef8a9a10ac28286990e321afc37f819104da11520efc0610791077605a84fc8307168411f412d8e121bba095cdf3059a35d2055c0050c2218140558f5303bd02ae00280ab1d8e07ba07bc6f10df902ae10881d5041a0b1c05580050ca209741b18351030209a419780030c9e1934741835b13f9034e38c86b6815700147e089df041a000c56e8ae1049e16140c18b00800b034c5f880d317d203dc09680d303aa01d408f86110c0a3d4c175854f0ca60dac00283e1015607c419c812b06722f5c5bd817100aa0d647998ef0825701d47a98b3d168e08841ac812a815703dc069812d03aa082c055414580de08b401c808281a703dc09680d300062bdc0fd8bbb040e2e7c0cb8c0313a63d4c5a98055059a076436687190dc2184430282f117c2047c2a786530ca20dbc5c1835912fa09bc10c8bcc81a7084c10e40ab8ca60dbc7a981dd0c221814178821d00ea047c2a789d3000a0f841f183dd0442034c05880ab16e62dc41668c0f1faa1b543848679164a035410d40ab82e2274c7a981dd028a096c1ac80ab1de21a6411287191ebe1afc0a3818a828b05141ac868f1de105165888b8f178608ac01c80fe81a73d4c0ee89d3044201e43278651028a034c1318b7316e22c941668197007a0764133c00f1dae1b52131cf1d028e05c44e98f5303ba096c1ac8f1e84b707745d68b2d171e3f140cb8f0f03e908867a98b3d168e2d040b383591de2089c5a2421d8006194c5768ae504960dbc10e412b8c9a01643d58b51025612fa10ec0751ea6000c5728acf15aa01540b883591596035410e817b15fa10c405586990d3a1c6438b86bf0d5e064407c80fb058e1384002421d80063d4c567805500ea193c78e814703161b14388869f0156109421884ff15f907d606a80f8825b000c09681f503ee2ba210dc03d001d07be10881d580062ba2096c003025a03dc10881d483bb015402b8b4283ab047c2a78f5300062b7457b8ad5159e09540b382cd03062c042c28ae0830701d402b8003084e02ac34e87170da2060c0f0819b15c1060e12f85e481ef000c07b818315a207ec5b1418f853617e20c1c1831f3e03da0c1c65303060dbc328818f17c22e0c5e6835903a9063e07b81830ca60dbc0ff800315ca077416481ee830703dc001821b01ee000c0c7818301ee07dc0018b011dbe2b820c1c0f704b619340c184451f71060e07b80030306086e0fb8aec831f07dc57b418381ee07dc167412b8886098a07bc0f716c6000c1098ad081ef03dc0018f96825311042b440f7825203dc4e986110c0a194c1b7821b02562eec5f08b8300ae0d640c78c1b02fe0bc41338b528257086c07b8129025605fc308860505e2194c1b789d30c9a194410e822116e62dd45c38b3d059a060a110c00502da01c41ac8f9b07c212fc02a80ab0d3e1c4437682210b0a2eac133c2cd130908860b68bc117a60b3419b421d8c9a194418e8fb51f85086e07b821b05a9063e5c1816d00e2193c3288fc9015627fc4dd869902421c6435f8505031d076e02b81da8437194c07b836f0252274c0b680710caa099c1a7812b03de016c10d80770196)) (q (ReplayFast.packedGroup 6 0x2f265e08c3b1846052c61c4bc1978230a40a68c5e9783053c0a48c26975306bc29f4b8f803e00442d2854307591b5604286d501e92e2e5c78649171612bc5d44b8b80c2016c00f8011178232b45c58bba9783016c00f801107a20f2c5e04bc7977632b23a9c2990ea52f0e02e8114975315ec5d44bc1971632aa5dec061177a0f441eb8d5a977b018402d8c450796310a5ddc3d107ae38c25dcc01f0022150c1d74bb38b5619725c7cb8f175b2e64030805b199a2eae1e88e6897531d042298746971f2e7c18b8b99079e2e3a5d2c06100be016c1e783d919192e7e3a0849d0e792e76030805d00b6333462d848919912e6606080bd09f92e5602e805b18b60b3465e4b939c7e15547254b8f80c238fa5c6c0d50b0527ee4fd82be971715e41d74b87849217925c2c6130c2e06a25c1c2ab06592e060bb8b7d821e041a5bdc25703b52dde02180cb00d92dd600c801f004a00ac73a83c883bf3a440ef4b738886077a5b8c0b50166175a5b7c41506fa10025b6c05502e61a820f0c24f03c12dae070810c904701d40cd85e48e730bec1b647319046202c078884e8e531ca439c80f10e612da609084c896cf194432e4b6587c2118c1d64b618c620c0c1a74b59872e2d5e28d853885ef0bdc75e4b3b872a14e247dc53b0f8317b431d47bb8c9a07b413285d08f4b146429c479b85520b0a3ccc5b30a3e16223cbc5ad013208fa3cac04b01451be603d86f88f2738e465a83cd1c811d9e18d80770506070411d463d83820b1218dc7a50c7a0c6c40247538c5a147c2fc472f845a342a1aac07b00f211f218dc663063602e405b835506d918f618d8b610e5e18f45a387430ea61e643b387930f2a1e4631388fa8ecf19a430f8b590f2e048403b80791b2e33c410c80810f361a743c84761873214e23afc5a30cb918f603b807902ba18f43af474587ba39ba31ec7450c7a1e4c5ac879702423eb43ca463d8e8a18f473b849f0f7518f65ac86290ec2048431e476196b218a43b0863d8c7a1f023b0cfad0f9d1d2e24083c30b3617523a2c4a51cee129431c86270f291cce69b8d2d0296336a397c7610c5218e4250876686370c543a5831b0e661d14189872e8ef716945b14745850601dc11d81ab060e18ec3148f730ef51d0e314863a8e6b0a6415d431b86361cce189873486372d1c18d44338866170427686a086370c4c396831300260c1c112807b00ee008c03c8b5704320c6c5b28b670e8a1ccc36d81d30e8606bc676431b96ae02e405b807706360d5459d4b67845208ac0a78d89040236125b2c07700f23344114822b1a5608046934b6380f601dc20f4b5796ae2d8c0a5814d1a692d8e5ab807719ae052467c4b61817202dc03d835500092d7e252899296bb0f742c44b5980f601e45ac4b5b81e20aea5acc46108111d2e189874a864708641914b5780ee01e46778d87029e34a25a6c2a116992d5628d853a96a701dc03c8b3d96762cf2169c62905a52cee59d8d39029a33f259ecb3d1b192d46310865c969b04841904b4780ee01e40ae4b43894a39da5a0c4a508b611d259ecd2f029e33ca59dc1490296337259cc14d1a011de63bc80f8966f012c04f431f84320c7a59ac073048e1a82599c43306ee15541df4b2f80ea10c42c84b2d84aa05d455c4b2b9656140c2838dca965739842828dc896530f5c71a4b2788860c72592c04500d92c8e22d84c89643146c29e4b1f84da0d6a58ec031081e021234cc6990d212c5e7d88082962b167c25f458380aa160a588c22903363e9a587c19904563e9a586c52d0c661862582c2890b5a024411f421f848e0664113821e84eb176c13a4b0382ee03740864a8988762a22580c63105f20d3a57ec32f064d08de11b80cd013d2bde19f8af385560c9a576c25d06a92ba62228e8495cb116424b847495c3146429d4add85060dc256ac30f05810c4618882c095a30c241604acf8cc61972565c59b0cb92a3622285d495130e0c0ef4a0b8c9e19724ffc65f0cb927f60378073076706bc11843a9875200641d949fb8c2a0faa4f5c46108fd278e1c7841293bf0a9419549db88c20f1a4ecc2a50585274e04c815e93a30c2416249cf87420f1a4e6c1c90589272e332865c937f0e841f549bb893611d24dcc3f7080926de333829106e126ce333865c932711d42f7c5ef0c71260e1c78538930314a4293802c92ff1184202497d84f63c02117c26d045d23fe078815491f7126c31c48f986260dc2455c6270c71229630f865c914701d4039883490f301c403788378312054a41ac51b0b1920be22d84cc903301d42198590811f023c064807702b91fc6025809c8fa71bac43c8c0c8f6300dc02a87ab03ea3ca434647ab829e020a3d0c04301391e7e0bb80dd0279133e267833c8de3020c378818c8f3b05c416680f88447093c0cd866d0d023cac36c84d504460b2c16683208db7167436d478f827a0504072840484cf099c0ed476d82fa041a106c53304191da625e84f68ec712f427f471b870e0e1430c412b825638a238cc2a3057d1c5e21684291c8a38ec2ae81de8e2b10ac2c847138b3e1202388c5190a791c2e1a8870986a61c1e155832a8e0b169c12043438686032237ec1810dc51bee2ea85d30df314ac24046f58b8e0322379c18d010a1bc633886c08ddf19e41d746ed888a1ac2172c2e505ba1862374c44103bd) (ReplayFast.packedGroup 6 0x1cc127819b0b063e9c2248319031a04f40a48c64891f053c042448780e6066c26b42d180b6017424a81170e7900fe02d806100ba315c656803f198e121c25083d519923304168806100b62bc413180c1017a19745f88bb885a3017402d8647022e1d2201fc03f092a016c0308b9f195a1ae42558bf6807f12545cf84ad007e016c0308b9f00ba315c25884950a1633242478639100100fe0ce805b00c22e7c6398af104c602bc00885130cba137c5dc8cc1007e051c0a78c33013a16b404d403f833a00fc02d806100ba315c0b28b9f0a02035402f8c8d00a2063436185931e7203d40fa845905a2124a4e5c5a5139530760a786f28dab00dc36a4bbd8c260f1a5cfc05b00c232b45cf831700b6018402e8c57177a31cc60e8505091e308631c87dc983b018402d805d18ae2ef45c582c911561f725dec487093a12845c587dc973f016c0308b9f198e12e45c58c730a0a1d020cec19d17793066030805b18e20f2c6394c17879630c25f4c3cb19412e561078c6c8f8f196428946d180ba016c1e58c5489df0f2c645421d8da23d320f7c22d010d067610e801f002213bc1d581ef033a017402d87c7095a0f4461b8c1718751f1e0f783d10f8d1f2631f87c88f8f08745ca8649097213bc02d81ef033a137c02e8c37091a1f1c597c6650a251f1e3d7844f0f8d1cde12485550e4a17922dcc05d00b605a40b98c4a89df06740f78435172a017402d83d1186e12342dc805b0e6e13ba33fc67f08a91cde03780751846105462344ef80b62fa402e8c3702e6014427786a28b73141461d41ef972a08740ce806103de141469d41ef80c2016c6228c210c92017469281730856017c6a38051003e00440f78c1915721a8c7ab85490b720eb420584550bb215f42a5820903b6065c6a145b98a8e350c2dc8d3a83df018402d8c45184210ac02e8d25003e004469d81ef075a1cdc2a387230b72350a0f7c06100ba349402d8c45184205cc26f8051081607bc67084151aba101459784610d02157c1e08d4283df018402e8d2500b63114610817308560144037803101fe07bc60e4c27832e0762610c05f00c2351c1248c1d841e352a60cc0c100c201bc03a8ce116de35725f1c2191ce12e56030805b16db31041e88d5089df1534277421d833a137c02f805d00b62f8c605821d172a10d460e8ca518b23244124848d0e4208245b68c811e0a065c0ec82c7059a32ec60c8c0f0a1930761e78b9580c2016c26f805d198e315c28184870a1e1f0a10ecc0b07a20f640308b9509be01747118d8108560924104821d0a1e373428287230b71303e05f80bd0cd20d4a5f1c19d00c2017402d820f17c6018402e805b183a38f46b98487181d307602e805b07a635dc2468c0f82361cf2605c06118160f446074c1b87ae302260cc05d00b631dc62c8c178a0a12343e14c13835e0af2607c3d91c79302e030805b195a0f3c6584be3995a314c658811b17c5301e2d3865c980b017c02d8249048e320a138c01f0022187c30e83ae815702ac1384c03892a22aa600c3d11b752ff61e88dc697ef22ac3a44bd7998e0f5c72e4ba58be20aea5cac06100be2e94700421d87b2379a0cecbd7033a018402d8c451aa20f646af8649043a1d1e3ee88ab0f8508760ce806100b631141ec8d5f177a2cc46b0821d0a162fdc0308d5f1aa219245ca473780c2016c62283d91abe2ef400f801107560eb42568737089e15dc3a3419d87a206725fbc4ad17c12fc64f584fe97cb15bc1d7419d80b6312402d805f187a017461b8c41018230ec5de84290f960ef42458491033a2fa45f2806f00ea01c46118c47187213445b74be980b6017c61e8249041e30fa0cec05b00be067461e4be582ca17920cec19f033a17e25f1c4890e792f865dc865c97bf1f0c3ee8bd9892218e25ebc50105912f4e0388f66975b199c5b347718c7e1dc23fdc0311e5d1a6e254863e8abf007c008869a85930b24030805d0abe2e646c1455f8592030405e80610abe13f46b0455f9716113416487fb175a12cc23683d7017a02bc030801b002200cc06a8b991b9e397c23d86d51a42157c0a38149013a36a420a8405027d157e02f80611c0600cc07a855f0d0e19b236ac14f0da92f3e5e78d8f029a33fa5e7c14f029233d25d6c3d917592e5631f874890470fdc1b147fb8592016c0308b9919911c7e26884fa8b7f16b404c84228593114c5c583cf059218fc3fd44f7832e2e1a164c3cb07a20f3c224844d08a62e2c06080bd00ba016c02882c90cce178c2f484f70b7e208c27e8ccd198a316c65384b308f610146248c7901aa059438f8b95199e093474a4b95817e02f4163835317291c7e02d806f0e3e105461a4823897a017c02e805b00a2324c6278c95190a13441268c8f00ea0ddc1f280f70d46059463545bf88a611241e783d107960b242f184f71716030405e805b09fa3334662848308f612ca27bc0c1017a017c02e805b00a2007c27d8c93198a316c66782570aaa208c633807102d61a8c2a885bf0afe303427b482380b6017c06080bd09f6324c667855504ae017462d801b027e057c63c8b6f02ca13de665882319390b261e583d11716030405e805b059233145e789db09ed2f3e02d83cb07a20f3c2598cc297970ddc1f24b8f88b611ca164c01f00220b242bb83ae85932e3c45280c1017a016c32784fb0591))) (q (q (ReplayFast.packedGroup 6 0x142c5f0400f833a0024127826304460f7c00d80d500b6014416484ad001e31d4169807506ee157c10783bd18d231b401e81970492099a007c3df04c60b24256819d0012093c111801b177212c428082fd04e2125402d87c9077a1234248848b001e0294077807506f2332a077c165085203540288e9505962e1c0cf85f8814b0674004824f0446006c0b2842901aa0144052807507763a540c882cd06b5029602d820f1945003e004819d01aa098c24a824f07be0b24258801f002212b41d587c9076e05942808051014a092412b845f0d6a1b1c0fa818d03ae003c07780ed061a1e0222fc0090816140421485490bba1152169c01f00220eac205842901aa030405f805b00a231d403a83770abe31a401e8197001e1bdc07b8b33077e0f9c63d854b0afe175a164c009033a093c111801b0852035402d82d318ea01d422f82c902e612342c182491729117e131824f0012192424a8bde85a700240c287c3091a12441318495030a2e2c610401b87be098c00f801100360eac1d684ad00120b4c3d987af091a0b22169c44d089e1f0c3ed83bd0ad61f5a00dc2d307be105413182230012016c00f8011003601bc61481850e4612b41d78721077a15bc392401b87be10542058223049e00240ce80bd00b6006c2438c6d185210a422f817302d631e462f84d102be04fa22fc03700b6017c635824900a203fc116845e890f0f7c20a840b0446067406a8009017a017c02d8051003605942438c2b185a10a40c2824908920eec246818d186a051c5e084d1027d121e0b2819d006e061460e445f841231a2224c1650b050bf605f80bd05fa00121efc0090852016c11182d300122fa460c8449182e0f7c1248165033a02f40578051003600441e5818508be06340a381490136318c112813d063232640cd8fa70dbe2cd222fc16501aa016c02883bb00e63262224c00904460f7c02d82d317d2092460c8165033a0354028806f029e0eec0c2818c87771b0c35f8f390b220eec07d43df80be016c27743798a161972131c00907a2098a168c14f029233da131c263001212243e542638012017402d811704c60eec39e426380b6067402e81170e3a31dc02f8c91049e002413182c7059a32ec0b2805f00b6324406a80c1017a01441078ca504922d2c2c184dd091a2e7427e80bf017a140416842638e3a059406a805104c63a52169c20f049d098e02f805b192209241078ca4849f088c02d80090852067402e8c5301aa017c64380bf017a014408a8c6f0e3a05940c2824f1e721e740fa80fb19520b1c1db826316961374168c6ab0321098e38e805b00ba314c06a805f190e014412481d7193e136401e820518f9093e02d805d18a6059402f8c8700a22ae41278c9684470f44004421d82e6123407d4083845a020a0c9c17301f1036624a863e81530824161402f84da0d82004c061001236ec017820f1b6d00fe23683aa805f0674030800900be36c401f80bd003619b412486810db200bc0a380a919fe2f3c09e8db306322c42054c19d007e0024030802f028e01746b380d500be36c433686811e521e74344867b049202bc008809b044a0d74137402f80c201746b380d500be36c4336868309b61a9401980f508da017c0308db1003e00441eb8bfd0abe0ebc6d68537032e06d41138db28013067401f803300c2017c02e802f0446087405380a902ca059c6b98d6d1ade0f5c1ec81850cda35f46c086810d061a1c34586491e561a9426d84dd0a92064c131846d01ea002406c81d905a61f74256874884c70174030805f1ada007c008855f07560ebc6b4840b0a6e065c22a826d0369087601f819d0066061410e4223805e00fc0ce803300c201740c2820f09d635ca0c2c501100100be0ce814f028e00fc03080af00be0174028801107ae00bc6b98d6d19d635f404e809b082a08941078d7f1ade1d0403a84270cda1a0434485910cf60614137402f828e067401f83d7029e0184057805f002200bc6f88d091bfa027404d8419041e2c22017c165033a03540a3803f07ae15340a4814f0066018402882631a2e083c3a0866d0d021a0c794802f1a1a01cc11184870b22117c1ef852106f1098e05e801b027e00fc030805b04c60674057805d0022027404d85ad089208d410782c518162fb408a82d117761974394850b082a11ec202444988921d040578011013a026c2d680bd003604fc0b283d700c2016c131841509a2306c7108e5f0cba1664282842b169e0b1c35c8e4d181e1c8a224c741015e004404e809b0b5a0f64030805b04c6106c138865d173e1ae42158449085a109c2258e651cce398c28585e30fb52e7e03980751c291d060308249049e381a35cc16500660144797454d8292051c03080af00be01740288011179e36546cf8d651b4a02740b284151b4e083c03a84271b3219b41248eea89d7059410e42d180ba016c08a88010e8100fe030805b033a00fc1688cc718e61ae4280805b00c2017462b816501aa03ec79c86c30d6a15345788263017a02bc00d8011031a051c0a781491866319404e809b027e16b425e865d0a16332421584ea8d73016c030805d18ae067401f8c7302ca035407d8f390d8620040c68147029e1ae461948018a0a0b2235cc05b00c202bc008809b044a326c02d806100ba315c0b280d501f63ce436186ad0fea017c64680bd0036) (ReplayFast.packedGroup 6 0xeec44fc2870f7f06ac11e47bd83560ae23d5c66516cd1e9e21f85ea8f4311a409d84828f3b06ac29f46af8d5e11da3b5cab114e21e74469474188b21c7e1cc84728e13157c0d1c57703451aae0e2823c84e30df438f4239827e1c220d1cb2f03460f6c11c8271149d09ee22e85f884e31eac52442398472068c0628c0d06fa19443c383db04e209ec3b586510f0e1cf421186ab00fa1d040bc832b052e1d1c28d87a108b639bc2fc8b1115011e864ce8e7715291d0639e8329023e1d043b54757893623023a0c6ab11fe20bc44f8e77119109ee13d873d85560d2c193427b8ca21e1c3a0427183460f6c13842398ca21e1c0d182390eae0ca419582ab06a609ec11e81ab0e7a29845aa8a568e7b1cf45aa87468eaf19443c381a3047204fc1598327065e0f6c74f82710eae1d94143823d035615cc5aa87a08ecb0a1c11e81ab16aa2812138c76512d508e63288667051608f411f82710472303430180290eab0cac368c3270d7305e409f41a380f60fcc1f7854d027604e40d1800912fa2cb40de823c8347153409c813b023e0fbc1f9807b13662cbc35c81a30f7a2ca20d1c07b0da2068c3d3875516662ce20d1c07b12fa2cb411e81a303560c9c1978b5511723acc4f746d18f7e2ca235cc54d165e047c59a8b3900fa105436886ab0d712ce6143823e8d7319443c384b30d712cd603d83ef0a9a04e409d83f316512cce03e8836965b25f40168b2b812e08fa594c97d047a08fc04b81b7005926ce1f786511366180c19383410e4f3e843934b178ad215f2588c62913311f9e0c487e6961303141a94acf871e0f1a4ffca9d14ea39bc54349fd827e031460649bb87460f1a47dc4a9094229b246ec49f1ced1f2e54883db0f951a963528974918b15ec55b40c19d8225ca00fc01f0181020e30d808291471994286488d823e20ba445c787158920061c78b568183030460647f782423e723f6c17701ba04fa3f3c4e10a111f9624d88c48fbb129431f47db974a18ea3ebce6f14fd1f2e5518e6f14f51f263248c6e8f87116c008477191ba29843b88a7a8f6b36d42828e1c8f6703c440a47af850e17aa3b5c76b149d1eae7378a428f432a7454388d714ea2abc2708189077a373a3b5ca83155229bc3b588ce8ecb258c737895e8eaf1d5c548845b0ec91dae22d876a8f3b11643b54789965232c23c3c61b13fd09c621f827088bf117c08d47858c362b3a3c0c5b314b9155e1de85568eff0e5c751477181e22b923b7c0f116bd1dae07889ba8ecb1d9407888dc8ecb29ec4dd8ac48eaf292c45d8eb313e11d2607887348e8f2adc54e8b4313551d06530873d958a2a8c5a189b08e6f0e94394c1cf07d51c9e14582708e4b0e942114723892e29e2390c0f105791c7e0e283ea8e3b0e5c59046b980ba016c08b87290d7105460c481508dc703c423c46df90aa127c42546d18f061d5c47f87bc8d7334f42828d628d6b11d4357c5f705751aae24a85030a0e2cac2388d3e8d4b163428d896e8d1739dc49e468982fe0432343c3950f4919b602b8b2c86f301dc1bc41ef807207ba2e8c0370f55099e2138266844705ec111448f806e123a2e7c0dd1701148618389cc83eb01540fa44cf8c9e19440a180290c9a05040628c0d02f20012248c2a5064d12260bd84ce87670274025849084630ecc2cd85210b3a1f9c24485a10ede06bc11845b98092074a118c06f00e608c43b745998dd6100c230837d078d160e09b847c8abf04dc2a6c48309b3185c19544918032276c20343b38a421224037807309221fdc2a685a307661f92248c4890a42124403a80730ae61fcc28f858c892312442af840b0b5e01d4039858d0a3e13622afc5ab0b4e228c3f3454d8fee169c3b545218a421222297c1af11f51486227849089df04dc1654491892216a43db44918fda27f427785a10b5a1242277c7650b3e13ba285c2ab05d113be451876a8923228c3da448989221222275c4ab069d1246248844f0f1113662b787f289131dfc2d4859f091112462cd85a309131e1c4518784890f185c176445f823a042a1efc4450d5d07860cd81e087770e6459042d185a22ce46c843b7872a28ba127c031049d0de602d80cb0dc50d8e78580fc85fb032c3d042d39116223c1cc888c8597118424142c98c3219e4297802c84e3199c2f5426786ea10341f242638aba2dca127cb171e99088e21e871e8443167c29883f506c5075e3328c06833f00cc7a6419d82fa0d4a0c2c5cf018e1742077c04b01350296023806c80230a642fc400f8aaa2dea004c011001e00241e8805d00b60f3c62c40838cc21972008c05d00b6003c004801107a2312a008c011092a093c0c286490e8d01460a780828023125402e805b001e093c004801f002201441118649041e31440528543075a10642d68209184a31341168770814b0174007805b0446093c110800900a209c41078c5100be313c1048c4d032e1974214805b00ba017c62786650a16316c2dc80a50a961c9c5c340a580b6017402f8c4f018202fc2ea873718b901461e886d0801f003c131824f00a219243a44051801e098c24a800917b21cf201ec0371839006e36781d8801f00240ce824f04c6088c1ef801b08520bf402f805b001e323c03a803d041e321201ec05b00be31ac0b280d5007a30142c1403d80b6017c13880c1017a123464984fd095a)) (q (ReplayFast.packedGroup 6 0x12942bb8ab312ee24d45628891154511de5488477156512962bb815702de2acc4458a9108ef2b145518a3508b6129438f416f8af605ba0d1c9310d0e24220b7c57702ae05bc0d1850b0cca143424a84768d7b224c16988d488ef15cc23b876b156d1a2e16989008b831d5c46b450b82de19940ab850d092a25c44b184ed88b6138e1cb8472834705bc332815709c61ebc21f87d30132068a272c04d075d138e33286eb050e1e9a263c11f065511de1ed84770c7218943148727135911de7608a8a82df15dc0b744758726128c5c7419983d2142a075c4a508b63c0c41a82531d8211d4263882f01d6138c27285c1024e3cb4386416f833211dc0ab83db0d1622640b78ab7127206bc339882f114626d20b7c45b0bb20c644598f03106a1f6c12980eb098e20bc21c816f024e1af42768ecd0b8122ce54e84a50c7218a441789ab1147047c383489995062a545438921112312940d78e728d17258c4bd868b0e4f0aac393480f8dd6031c06283db101e223e417811f0e160ca2446cab71272165451d480f943a2a1c2ca89208b1b1634477419982ae203c0cc888b8e12068a0ccc3db0dd610940cc8ab7117228ea0ccc5d90632066454e8a251506116c38f849b14dd06664448225094a20d478182531d82170438687f51f4e06647394889950e28b422d8e8109c229d2407c47702ae22744b8896312f625ac22d84a50e3e2544384c2870f2d11de2bb870908ee25dc0788ab3182624d223bc57702ae051c0d1870915222acc4bb8a3508b603c41cc84768fd303c43f48735182626ac543888d0f7d1fa64908b41124d1c262bb870916b223123b5c2d312711c2648287088e4f2234195470996b21c2211cc13f04711c262bb8970847308e419441578e12055c2d285a30b4e19642af87270ed6284445d890f010229440d7823304d2153408f8155101e2cbc525883711f227c23b5c7270e12055c2d18a5705a6169c48a472792b21c260ab85a50b46169c1ed855f0e121c9c469889911221dac45947278b4a168c2d387e90e4e03c460980f1117d1fa64b680f114e22b945978a968e130f6c3f488890b2a055c2d1855f11ae222438487e9010223fc08f854c9113055c2af88890b4a22da444c7090fd2055c2d285a301e2259a3f4c1570fd22ccc2d285a712111fa62d185a712591c26384855f02ae169c1ed83190b46169444488e900fe23923b7c63105fe0ba2384c3db02ae16942d1858d92a216544b841578aee1c240ab89590fca29820abc57702ad0dbe269861882af0dbc328888b06de055c384858d0abe22743abc2d3112916363288787156d0dbe0ab836f0cca1d5a1b7c55f0c7e126c25288c0850304dc0ad41578e1223ac0ab8281111e0dbc0d7872086df15ec499428181e21dbc4c984950936228c53641578e12055c47580f112360a041b78c1301e21cd447b436f850203c439a89aa850303c41ed828115ee0dbc609857b12010dbe155858d0af624e2140c0f107de194403d89291292252c3df833f0f0e04e43f4828106dd252e2bd8a0292930aac1ed89490b1b03c415e82bb0bea1634115822711fe0d6c08f832f065925262bd892a9253199432f8a9b15ca29ca48dc8eb120b03c43ed48eb91d625da345c96b094a1a2a475cb5912e118b6316863a8e2306bc388488f8af62ac20abc15714c215dc0ab8709111d236602480a2911f25643f2c91514ae0b4e0d78b5482af157c3848157113a0b4c45988910ed615dc469476b835e0e643b588db0a7a14642b888d88ed714f42f987e508e50b4e2bb87090abe055c16983db116e165446b42d3911e0b4c5ab4761835e19ca2cac399106a104c11583ba82af15dc38481570ec20f6c3b580f107b622fc2ca857b146522fe4828929073211dc22c891a8ed718dc0788147117e23ac040841307321daa475cc13145122fe078890512520e6423c849b12351d861ed894b0b2a23aa0abc5770ec21c244a488bf01e226cc4b38081166623fc0ab811f0906144c22b84750a0e15ec54d49b381e21994333865f0a9a047c47f808113da05445114949917e0f6c4a480f112ce020420983990a261dbc54e4967982628b24a4c6650a9a047c47f808101e21dbc15e81af143d22fe4968b3312111d862bb8709117e146c3b08950917f0f6c4a488e90b2b02041c9841280ff20d41cc8f0304a6104c1dd808100fe06642ca8b0e8f7f0aac19f832c8a1718cc285472791d625b44a583990102104a391c04901391c262bd855f0e4622fc384855f0e461c9c4ac89f5165e259a1b0c18906be0d8414b82690f7e0ae24b3c967052e0ae40d5823d04d20d840c48a4e92cf0d7c5274947850e08f23abcf8d0c7d1c8e59787090abe1c9c3ab87228e4f199c14587a7047a08fc024809d01661c9a3abc2870d550d7e0c4832b064e047c197883706be01f4134823e8e471c242af83db0e461d5c54b88cd1442259c1cc88c981e21aba3abc757153623245114757928e1d5c31f4947928e03c415e82bb03560a5c120832b00fa047c47f494792ca23244a347238e12157c4d987dd156225d451988db01e20e64391847893671c242af83db0fba26cc46a88c9116926ce4d98a03119227b24d9c189166a03c40a88157023e01f4194823f065e26ca59ac96f129e23261cc841311922c82599c51b0ec126ce134835e919306ac03e82409173) (ReplayFast.packedGroup 6 0x1dc00f878b0d3615bc31a40af9cf611aa03fc0810b5201fc20d40818a8a0e841cf83a701020a9416181bf015d02062a283a10ca203042d180810ad503062a283a7073e03041528b47058606fc3d5c0090f1503060408545074203042b5c96b08a61eaa060c08112d61f5c2b580c08faf12a424e895c8f97147c2d9858a8f5f10f427e47ab889a25322a2c57907c212e42bb87af078e184c30b815b0f560f8424a80810a8a0b0c31f897a8f571874328865d07d619ac0af804915ee027c58180cb0f5604523d7c577080e19ac3d784b907c10306060897a8f5f16a41e3815b0c2626fc1058af71606082408a47ab86ca0c9a3d4c09f02bd1e9e03c83288ecb1df43b2478b8ed600b43c1c13306551df62508858815f2d1c0af815b166e04cc057802c8eeb140c2838dc48ee3370c2828e588ed70ac4159802c8ecb18e43a9c6270c522652277c0f50eea0632040c08108c213bc09b84090d7b10f43a884fc8d37187432882b10a521862040c7530d36194404086bd143a2a542d18f0c8d7b1d9435e876b14320f745408a7f0f3215b453b476b9f5a047c0ad47658ca2168c51d8ac507ba39bc540408181023a9a3adc0551e891d5e24a83e08ea72a8c54180810ca213ec55485a3154e3a9c51283dd0f321d4a2d1c5a30f0d13ee2ca8a6e8103020421e822309f61d460c0832881030adc04044078c3a16a45b340818eae13bc040808707b61d9404380810eae1d4427783db080e39bc54a88dd1339101e277808707b629fc3cc84070b520e843ad83eb035619cc2b789ac8ea313bc1ed87510ecb15b43b28799151639bc53b47658fae2a4a3a8caf70ea11d5e04380810eae2bdc1ed87650ada2a9c3cc8a9e8ecb2aa43a189a08eb7184c4e7475789de15e43a847538ada2a7a3a8c61d0ca219ac32e85a9080d1d1e25783e088e311c431f470d865e2e0a040caa30e1a02043b8472784da1772386c55f0f951ae60d78ae08593194401682b1059102063e5846101020f1c1c78ab3175224d2040c0870f9613bc23083db0d72020435ec6bd08a228d235ec44d14611ae623089ce8d17247c54287611335036606c83e08b2b189c31d4087965e15ec04341538b4e2d9a043c08702a62a8a040ca21119a0204491449f8ec226ba1b0cba91265054e34d8ac4810f15ec59780870d1616540a98969010e25841ed8e6f12b9054e0a9870900fe165404383610c2e115c1ed84c7099a2a521d9c1af12710d862bb8ab70a3624e40d7836082a701fc2ca8087093e1dac1d98153078d165604385950d1701fc203c40706fa0e241e345958b2a01fc043851b0d161a964c183c68d170f6c22b86170656047c26685e98c7617063138a688767185c23283b30d720caa2cac07f093e169430f87aa893f021c1ed857713fd104e312862714ed0ece30b846308ca27f419641538b4a105459c40ed8c2a0c9a043c07f0c3e0f6c23084ef010e2eb42d385a501da054c44d894f010223b20a9c0ed00fe021c0a9861f175a169c49c415380fe021c07682d302a50d86567853c82a7187c5d685a50b4621d451589eb095a113454d40ed80fe13bc0a980ed113908e628d8b3a82a7021c03f80ed0c3e2eb42d185a709de1702076c08700fe118430f8bad0b4a168c2d383db02a62bdc28d8b3b01d9054e5168081125903b63a1898a810f15dc03f84ef04721184241836102a6127c1d986bd0d160f6c2308483165e102c08f8319010e24940d784610825021e781883504a620dc0a880ed078e0e3c59081af161e214c04343b380fe13bc11c846109060d840a986bd00fe1184597823906c20f6c1d989250102288a24fc361156d054e08f83db11da2cbc44d896f127e25a4352818902a608ac209cacf16410d8603f846101b211fa040c081159e104a11cc23907de0fcc03f8461090604e43d084ef093e0d842d3861f16ce16542f485a70b1918b61558349064d16562d3807b0f522ca21b0c5a70c3e0fbc1f987ab08c2120c09c87a109de01ec2ca83610b4e1d6c59445958b4e01ec3f0859515390d862d38360893f0fbc1f985a700f6127c3be8b28893f0fbc1f985a700f6127c3a88b28893f169c30f83ef0f5601ec24f878312ca16564be858d847a142e0d58b54893f0fbc1f9807b0b4e1e2c59682b106bd08e62d3807f0c3e1eac11c8aa90767113451d4239847201fc1d9849f0b4e261414c889f0571127e2d3807f0c3e1eac2778ecd093e15cc54f449f86c2228473b849f118d0ece1d985a70ec90ece2d384ef0765129631982c887670aac193832f06b609a411f83b3016a166211cc07f09de187c2d387ab047111de02683c68473169c4bd8941113a25ac1af82ab0ae624f4316897280ff15ec03f41578c36194415586310c3101fe03f815714c9068e1a9832682af01fc0ab416f88ba29020abc5731d9a297203fc16f0cb2144c03f40eb87322e3a03fc16f0b4a168c03f8571094a055c0b7807f0b4a169c2d183db0b1a1bac2b880c5018e0f6c075823908b6223c57b81a30b2a262c3a98a2e81d7222454e407f82ae05bc2d285a308ee055c0b785a70b4616942ec83db0b1a1bac06380c5080e00a403f8319101e2bdc3a382390a1603ac446450b924e165451242399242165450e407f8632051c11c807f0fd2223203fc95100fe25c20b7c57b02dd12965598a350d0e2af20b7cb2f02de))))) (q (q (q (ReplayFast.packedGroup 6 0x2a424a87e90152030445180a9092a0a04060849b05560b4c440897507c20e3c1b042d385f20bdc43f40c181520a0424f80c105a63b2a24fc0a9092a0a0424f888112710b4e169850a893f127c1408867116e02a224fc0c10501126e054849b0f861d94562449b81520a0424f88b3098e245424d891c9173165452148b381520a044598939116f125444048b3850202a43e18867093f0bdc425849e8f8702a424a88810501127e24a801f093e0bdc443449f8cc22c02140c0a9093e0a043e188a3894229ea3e1c4950ea320041f0450b8942257a140c49f0ea2142c14089350a36245447788f7124218a43e1450b8ea2127c054850b098f129c263484b8942129c425489f83560e3c29f4765894e128451f449f8ea2227c3b2849e913f02a424a801f0ca2227c041489990aa126442f475181521254152801f0a1e1d44195813709fe031c1a984908fd3007c3d7c6690a290ece581815a815318fc05440eb826e1022054c7e9158a03ac3f480a90f5e25ec1d98898913f196428a48898bb619fa440c01f0cc22d823f4c01f0cc21ebc28a47e5816602c41a947af81d6007c25580a9158a007c2558764893f127c499476590ce24e2345c37b066d02a615280a889f70c1c4db44ed84ba0d4a075c63f01d5048e44682be81d703ac09182ab054a2222091c76502460aac15284fb0f5e1f94276868a8fcb1f9400f47af854a138c4ad4123803e0aac15287af0fca13b428d89630fd2245c09188f28fd306bc38e47e58ca2020c30b81370bee10222abc5b30aad1ebe15284c71229116e76d845481d71ebc3b28a650502116c0758a3a8ecb007c328876501051ebe3d787e48ea304bc3a847e595022994271c45909c51f86185836c8f5f007c3f288810fc21eba3f2c661096214523f0cb59003e1f9444f89588f5f1ebc3f084ed14c11f863d784ed0ca21e1c531832b023e24544fa8a4308ba13343f081ab035e256418782be8f5f19443c387af15222d643f4890a913f19841858ee5057d224605a84fe8fd3291c2c585751489116e3f48a668023146c008416f88b605ba2c5c5b30b1513ee4aa898f0ec2243a00fc01f112213ea44dc39b078d224600f84a9112122664478b20912318fc00f488992f6222449c488f871e0f82446c1b9038e00b2285c9b10ec225da263c2d312b1007e263801f0a162ada445c313136d22263b089b48a17131c49c84c7158a131c285886785a625ea42cc5a5084520de15283070581030615280c08a17131c562850b13b1127e24f89748b172d542ee82270b15154e2ed824d0aa51fa63a08a1a8fbb16945b342f985f20b02263c4c70fba007c54e44c78fba2a8c3ee84c715ee219c41b84c785021f7442c87e905562a0c5378a2508ba0f7426347e98fba1fa443348598fba1fa41408867055619443c38a011506249c537885908ba131e26384cc90cf249c4d0876112d521664b58aa7035e1f82429c09502bd0a4e14c829282470a643178122906f0a9418582c0906b0acc195480f872e28523f4c2a515a91f861ed826d046601f4590838f08391f763ee801f0502056c08f8a751f5a2a1a3eec7dd02b6047c14087e11d6a1fa44b18fad12bd1fa63f48fad05a629ea3f4c2d315211f760ad811f05021f723f0c91d1f5a24823eec8691f5a21823dfc4af08fd17e628d85f88f0f16943c347af826e0caa2fbc41702b9132626485f705711eae0d7878b857217d429d458b8a36162a3b2c57b0b5d11d625184ec88d716bc32e401f8502007a1d2c7af081102a605482c086cb038408440c185ea0b02040c30d0581007e2bc801f054a3a742bc80c101020e9452783a50af20d921d2c0810eca15e41d28a1d152a0e4c254846a874b15e423a83a514751d962268a148e9b126442c4725893a212a34dc5b30e4d17be32c83708b470c4c08e446b8bde11ca1b2c3651551007e00f846b010229940ad811f0b46286c1c98ea314cd168e4178a3b07ba2b122b1c45b1cf911ae04086df0c7d0e963ee836595060d942538b8e86cb0e4c51242c9873a0faa05fc5a9012a1c9200fc5a9003e02042af81370ea213f402f83ef0812115c1c786df0c7e11cc532405f87de106a00fcb470182007c1d2839d080e017c1b280bf0c160c9a05fc081017e1eaa02fc01f0eca18742d480c1175a020425987bf00bd02fe013846b0d3502be3b5832680bf02042a38541168e0e941ce815b015e04cc3a6805f0c16158c0d485a280bf187434d82c91d22017c03080bf0ba615a23a6c6350d36168e3a6878a8a8b15142d147bf82b62c0c08c476595ee030236fc5a3094612a453245a38b46129c55445a3947a128452640c1880e15dc335407f80f20caa00fc4f5010201fc06085a30a8a13d403f80c1003e101c33585a90a4e0fac10481f30ade168c01487bf02b6047c3b286258c72188e31486251359007e2d184f500fe0304040801f0a8b128c36f401f8b52108c03b809509ea01fc00f878b0ed60cac08f80810a8a1a6c31180c10b4618e43b2c8671f5a217a2d1c4f500fe0304203866b0b52168c014852707d608240f987bf0eca2aa23dfc7bf067e04bc3ebc10705cd168e2d4842300ee025400f856b0f15007e00f841a8ad714a40dd83ea8a8b185c3c1846a8183020425985a90182149c1f5820904160472060c4070cd602042d480af083616a42118af7012a) (q (ReplayFast.packedGroup 6 0x2e560c084fc96bf16842404b4f805a2d0e2998b3587ee1c4a3b2c5ad0ec9281e30a860705d127760a785d2935b06142ea843f090110ee20a8b3683372d3c670819b087611045af8ce688772d3c67089ad1686308a0cdc9ad1846066c1eb8cde83372d3c670837b169e338474b8a07169e338459a89dd19aa10ec6718075066e152c0cd4b8b8aba2c9a2efc5e30bbd27ce12389f2970714941f54b8186f6098a5bdc2cd03b12dc62418c0c96bf05a46694b4387ae2d0a5aec01900d92d3e1e889ad18452d2e1c283c696871aec66f4b4182fa043259cc42706ea0f9a59accd9041e336a459c0df116528860b3824b0b21281e2148427085a33846718ce90aba2a224f9c22704e5066e12485e50336335a4eec1fd19b526b61098cda8c9710b42ed84550c9609ca399c3cb07a2330a14fc5a7050e0a7a006c00d0e6524fe50389dd066226b2420c9ab140a0cc44eb454d905a1534420481793e622b4078893e89bb137442b48079036201c07888169393044457343b18096187430f837d0761074e0e982408f67012c510469386fa0eba342c32b02f20c9a26ec7b310511316071813c824f26444e2833113e9036e4e48999066227e2069c0db0d221a343498f3901a613742628685024d005e00b802b075d2cce28f8b5c945f01ec36948f78b5223da168c2d1145d23de1d084208e0b01dc38241d38026008c14381d2816f02ec05b807b00f223da37cc5a10df1277e0128e968ecf277c3b346fb8df60f12383c0790e0d28a65e78a28965b01ec03c860908111d2e05d80b900f61d2a48dc0bb1235277e03c89de856b00ac01482b496530e845de8432964300a423389ff881227fc2024b0f84ba0cac0bc80c89603149401482b3129a1b6c195843f0276100256ac07b0db51ca62d583a70e512b3e34f8241019a027215dc529037a10ca14fc1c1047903a614f80e905752a5e0b48064950b18742ff85fb0c3615f40fc856894e710fc3584a7187a22e6a536c3d11829299e2fa82b88f831f0429c4a4d83f20daa525c21106e1291e0cb8a458492076a520c169007928fe0488242947b082457343b1882a0ec2518c61b0c3e1b7a510c61d0c3e19f250fc827035e21d2263c4c710dd24a604682428b1b09a42c6490585d20bb40be88b7020d24061d083c88b070fdc2c1460582f62402252c86709490a7614e82ba8ba70d641258604803b00ac011801d002e02ba277c0d502ca13ba021c04312511476469837d00090dbe328836f06550e4622285d2836b14ac482400d9462287c5104007845a003400386cf0ce2136c0f781b50a3a0e4429c4a3585ea1c62518c14f14411a8e0b386a2945328a46704a2f99ca34cc0a58d3c945334ec0a58d30944333ec0a48cf0943f05346c545d384ca174a373c4dd0dcd04fe25e813e943708a4123826e93e300544f84a03805200542cf859d075927fe0bd813c93fb05fc08549f180520eb24dfc02b00520ad433c49b380e6091c1138ef08eeb168404145158cc214523b8c7750ee123a606e88e89363042c08480b113430054036499d908221bc0c488149337196411e49958b4e08f24c9c3f70811263e02681d2931719342cf8784930b07244ba498387fe1012179c2f31d7925d6179871892df193c5a8496d809a235202ec05d0652037401649699bea0b34715496786660d6a4b2c52b1299258608f8f7686030c04173495b82423eb208dc3130235255630a860705d9254664385551959253e076894d8b4212fa028c03700a109d61268274920b166c48247378cd2144a38bc5ad0e6d10ce2d489be86f306041bc43058c621984182894c862301d421941a5884e1c5a07dc16501f5011602281a4851322041884279851209e4064494d89620d3a4a5c4ad08fd25260258158927b030c06285d2884301dc03d8420926b01e403d840892630404176470b80f202dc05c870b0f4d24a6065809e924b2a0424c8a64924714a40dd81e5055a06a2175c6150c0e0baa48fc1e50351246e05b84fc8f370e9c3cd4917855e3b42463c8c71419243e01681330651242e5b885ea92130e8421149058b8a12fa397ce050e5e374a46ac07b11a924060c0832c86830d047048d13045637621a0c341044e08b468743419a0a08a46ea4135826a0d0247bc4fd08f923ce12f84be91d7377c68d822d1c3523a60bb81068d9300ec36448e5854a0b0246ec17701ba041246ac37d005903ee06a80fa91a73b740024389871210020d0c3c707c2182430b84651cea12b40d088cd85da1db41744891816222422ebc2650bad228e4518938918f279c19889b4918b300463741318262120a460c881058122fe31988670c3122ee34481148efb12a43be48b785da22ce070861891472b1410c89e691030a9c154802c8f370e7c3cd4867855a0abc01647e989ea1f0c27e479b8f360b0c153802c8f8704c40ad47658132107a392ce2b1c360d646de454d866220ea285c4a30e49131e434849f89c2218224dc44d14710d8631882af05d10d0e046815c868311a42414281882618ea138c5250b4212fc1408271026e1534194826503021c2a140c5250b4212fc240807b0c3a0b4c140827184e2168404c82410a8e108a138c5250b42120425f843f04e2100217cc34106850a0614081370a9a0ca45cc86fc85a7168432684f885030234144823e8183215c24c88608153) (ReplayFast.packedGroup 6 0x66619f82fb033131561898c2091770aa40af81d71396010c45d8b2e915f2d1c4574c518b4e251a627c09902b922be457847e989b0c1c31e405b82b6016c08c45cb8b9617340644bdf895a2f7a625c38f0ead09de13b8285019109e6097827898933124207840d1a29312671984111a31311e1238de8988b0eb4621c04b02bd1c6e474815a8767082c1d942b5856a1c6a61fcb7702bd289e0bc815a842f0a3c10b40098012289a234c00908d122be00488ae8dcf00243734a1980122862252c00909492cae0048b2a97d300245f44bdf80122f7a37ac0090de925b6004896c961f002458748bf801222fa4c0c0091301085e0048216815f00240574279801209e2144c0090511230600488c0921f002448748d5801223520d0c00903410be600482f891030024440479b80121e6a433c00910cd2236004888c8ed700243b5497d801225f2047c009011d1bf600486fc81930024064402d801200b261ec0091ce930ee106894c98730c4c25b45dd81e23afa120c5ad013209022c6c58d0bb911c623887da969f1b7c31c49b987462d3a4c9c009132604ec4dc83f70b362fa41e286fd186f022c20f40ed81da2d7a376c59f07ee2cd41e2852b0dd930d64dc8613166930ce22284fc93070024234898300592d3e00483ad132604ec5a7420d80120832091c009024530c60468182985b168432e48b387360f222abc8b3020d147e28f8556985708dc0af4c29860e309610282c498470c245ce4413882618e260ccc19058130863348370983b36ac2828de0978731bc2828cb295a312f420042c38586185c1e34159813e05624ecc09913b125a64b48d7695370f1c30b82c0931314641cb85388ea70cac19486150556060433a894c8c53118419e40458626187c56889d11842185c308860b055218a44468045178518a656886171136307425784ad0c521d4c54d844d14551d4e60e84af13a22b4430b889b03563dac51d462986262b4430b889b183a12b475e8c230c4e18a43a9844d1311308e76a8c1c98430c2475e8766983b2b4460cc61708fd24662508918980707cc58b4b7b85fa07ec7bd4227844e340a3adc0710eb52c463138b10944f39d41e3446988d2119c01641ed83da0012507cb5f087e25321b1c3bd145105c60b882cd06c62dea192c179064a1312454ca0f072e289a12ac25511512fde043897e9773239475e834c96a714c41ff83c2943302ec1fe847d08121bf430983c2933319a41b540bd898a038c05e8b211101247e10582c4801f39246ef8e3d001e37d2457c61708c6119444682c2915705ec21e8ed300523b72450c41f01de106a41fc533123d209e0358214886724043098432902707bc79e8f628a47148c5cd4811887e10023accb530eb119f602685470cf91b9e0db81c3005909be13786e70321095612a88ae8e8b215440980f1104d095619888a0827b1314756813c84a309541288de88d4b065c0038b7a8b8321ac41f81891021050e06f8b4081c7038c0a14493892a0ed2131c51b0d49018616782630c2a0f0c03043b591562c4431c40618b8212b425783b5180629bc74b80bb0c2e018476a86291332219c4dd844d14310ed65628bb900c23a5c05d8a8108ba12541da84e10926185c317886713761d12317c62f13691d163a28a3a8b833a5c167844112fe12bc54a85c11da9129608084a4867705d419d4bd797ee30625bdc25516f52c861f98b20815314dc0544bcb885e2f2a59cc40d1671181e2ff8606979f19345e7496f8b5a25ba5a5c30d0c791dd62d2841a851719343ba41778516265202dc1771df5011602d8044916f0abc45b4553885a154a44cc4ad0f5d069621281a49097212c44c47f386f62d2a325c2cf083d061e02a81710d41003e00781871a35003e0cb800f07a232c400382758422386a0c3c197001e1b5c2aa83cb1c6a012c3f98f570dca152412b843707a22f5c6588e1b019609d432585e5030e36f23f9c55500de01d43f98d1b1c8615bc1e58e351837012c1be841507592f5e1e8821119610cee12c833a86cf0d9c32e473389a23a32243c609090d183630683cf0e6518365eb83d507b23302303c6070c2a18345e045ed8c7217b459d45bb84d616ec2ee4c19980e007a595c5ad16561daa3afc61d0ebd305e255847e981f041c182810c96d72dac23f4c0b8a4610ca603c5ad16cd2ece30e8bb28d5716ac14186aa909b0ea41d787fb8096107a26dcac1158e16cc56241b380de014c3fd4007832e015c116803900de1b3c003867109b6135c0a280e903651d363348b508a17142c3a6884c980b01cc7794261842a09840f54c0182f20d4a5fec2bf0c160d3a5fbc59f16cd2e0e2ce8b8297e32cd4309899297d3083436945e782ca06322f0c5e70bc219723f0c6630fc108a603e82290e5d00c60188039007631fa38dc71b1d2d2096406885101e220925f0c309057d1f2e10c87ca97bf0c3423f861708c611940914bd9960209c43aa4bcf8b421e125e0c71b066d2ee655484af10dd2eb63328aca96df26746de44f38902090421f8b6e826313cc09848238b3e208a5d2c30d05892e7e2d082409597193456545c58b8a259237ac5c90de928d60e08a3493b316b412141cd839a276248bc2ab122d2e76334836c949b14ac292857c8edf198c526876e83db19341c881ec973716ac1f54b998b2603d21d9c3b30229))) (q (q (ReplayFast.packedGroup 6 0x193402284b90e9a0b1450181b9040a25b413043fb87f621ac227884482470b1428f80c1039218e43b381230792030402289bd09711f861678a328e1f26b464342a383d20a8a31cc57d03e60a8a18dc2c509f60c6c40d82a6863718e418d43fb889a114c42443b58efa214218dc35706362822060c307058a082c060436b80f60fd422f42618bde1202060c0c10c42098416ac66715950986183826105890a9e0e4857c84c307241308c29121a15f2130c307058a03042b781c704c214ac1d483af06fa1c4a130c2610aea12dc060860d059e14ac3874261860e27ec4ba8be1054e0984333836a84c327ec4ba8be1054e0c1c16a83b50cc615d413042d5818227444fd8be10c2a0aa415387e115860fec2be82d50c1a0b3c387c55d07850b564fd830705aa0fec4ba84b30e1e308a3f0cb8311aa1b6a387c66915d90fee4fd89d1060e0b545f082a712ea1d9c44082a90c2a185c06085750af21f843878a8f15860e341fd86b095870ea446a8712951f088451bc3a910a928ce59383c293f708141da8205121927861ec83d5191527067358a37089a2a924d6c3d11be1268e4d684be932f261474289ad0a623a424c2c4bf078a01ec106490d861621721b5c2910ae60982184c30906d60db2060c4fb0181236e64883d71bfd21ce36f87888e333744683822b1bd11c3e387831c859b38b46bc82cd1bed189652f8393146503060608307058903061ab82b70182072431246eb91b627845a68a8e8c4b0b5c4d1411b88461baa060c0c10c6e046c42582d70c722614312411b82360c24060863710e61c6431c82110c4631545a748738416046a1dac309184212cc08e42e98b520e744fd411b81820c241748719076a046c24a8996876b0c2438c86370dbe0ed2174c1c901820b5e31b86390af90a8e151863305d20a8c31982d686d70b040a1811484c309841b5485d8cc60dc218dc0c110360c1c18d4831964a0b12290c6691d850c6e4188669149620c433481d516a2313418d8855059e217420e85210b5d217603b8123078d0c6e2a188e51d7a16bc18d846490ab2c3c5e3446587361192418c04510622146436849d10bd20de091847e90630c1c02284b9064a152c02288311c7a0f446588b77041607fc1088d1b1bbe37d470d8833832e001c5224831859e15747218e490b0a383240ec5a91149206e185851f8cc630941b842358c2a0e32060c23501820c1c28f84b7064a15bc3e5c7cb10a9147e28f88728f972d6443b451f8aea15e462688371036147c3e5481b906e206a3e5c85d103a1f2c419451f96b2147a10cc9c10432243240dc8310aea313442887cb103521ce531857916b221ca11acac31776308c1848c21046a238a62fc21912252eee1848c210cd20c142588bfd0406046a561cac3177615bc5328bdf96b22ada5ddc30909661b7c1924ac39586233c561845311c12b0e1848ac2961f2eec1e58caa8e1f031c3874ac38cc61f8411a837095470f5c6dc49a3941225da192c4db134508d61628325046a003253cc77f14f128265048ac515862c3c2298aa2970b0e5c2f9c4730be614e25b2c30b0cc60d3c588c60b05812c3e179830b0cc60dc41b6820505aa2bb657681810a251f263e48c768a3f21cc28f8870959f12b42b5492996520e8415d81cf0011074e2d3807703a608fa382c70512fa24a40644a5991ee0aec62f89008ad716a447b83a1120215ac62f499580560a1c373899494a3057c04989d3129612b45b2446588ca0b0244fc89f058928460d58b28934f16fc46a8764934b29643438a109347061472449978c7218920acc10b160602c40ac41bf839206fa44dc6dd0a251e6e4d389a3134a147c4cb44658c2e1192040c2f7010118be313862e837f1e6c5a381be82870b740a1476f88c6226a279c4f3097d0bfe17f876e82db01dc58740d382da034a114c26904511c560b48714946b1684567405d8f4e0172057c7a7015d147e315851e82a719940a94045860e273402249bd840a30823cdcb470f35068e34281a290870e5c1ca88428c7318e451a82c28c7315bc31c48fb872e0e544de489f913e2a6a31cc639054618cc17a81e905ae0ba231cca5116222e1447d80450c712e1675886398c72129e25084a7148523ee58886390942129c47d87cf17be290a528c63f13ef128443049c7970a00b248cc1c7058923ee4fb8e6d094212a447d891917c6271a4e2c41902bd223644682c488cb26ec440445f861a2302091c3070c2e1194231812285872c4431d41d194c227144fa8be3122906fe16183c703a206fa0bec30d11c9046e1868c2308be05f408d49d1838e27424f7c28318a905e60bc86748c0b04cc016447d827227bc23e86170c0927be09c8408931b27044c68a51121a2f8c4f74c85827620d2192c3250581320e16281c711813006152849118020caa63acc75047906fe0df8c3c912322442894ba583922e9245dc17b09f9020618686210102184445d4a2d872628b2640c38d10cd31e62328c7898ff11a42024c7b8506308263cc1cb037600b263ac723047d31c60ee88a098db005404f42d785ae0bb2635cc3d0c31077605881dc98d3187c32784610c31319e0908e7c98cb0d241a580c885af0a8c16b82c098c711fc62fcc3d07460f8262ec4fd02f6102262dc179019131660c080c898af0cfc1b64931855e24c2278c4f10e6d) (ReplayFast.packedGroup 6 0x24fa091c4b30dbe13d418d8e5881c718d43968a548147048c2bd85770246038c022834d017a246431080a30ef6272c24985a508be193c00282c307da1f4c4638f7b0435028e02280bd1232038c10c82a10752028c1a682e9058606e446386351a3a166431a82bf1bca0a5c1fc8e0f04562d6449942e981c6048c3108bac854315cc09141b98586231c1504123817a011448c812309260b0c0dc857903920ba446382bf08be0a5c3fc87a3063e1dca0dcc0bd01c6048c2498219008a06e417984b1102a06ac1db879b140a2acc4eb8be312590bce02282c309b624e45638727141906e62ba8045017a048c0dc82c301c6231c150821905860b140d58b5514f2297a0dcc91906d614ac3894123939a02f40718919024617b433084b1102a0d3c0dc86250cc218845058b2d05e616ba312c045108226ac46b89d7169a2a1a2f6c123156e1d0c4d5459983560cc65aa853f072e2692179c2f308bd048e09185ed01c6166440a81ab0661188e3ce82c48bdb02f407184b10b33048c2be4219895a3062091c123183215d416281ab04320e5c29f421993221d0c5324123817a038c25884ad092a0b140d581230c6a14fa071c2190af608642bc80e3038f2ad42298a9c81c7071c07182190aea0b140d583b795c229745ac8abc83a307444c841c7817a124c0e343318a7e2b841db41c7866208642bc80e3075201142f682c5038e230405d8e970b3117b610c83310af2038c1d480450a620b142ba87e10b330d34312433181c608642bc8045108215d419844938eb20b12150c9d513522ac4150849285e700a41ff846913fd086616281c7039206e40d5804501c6188c46385ed04320bcc31c8b2100422302179c2f3156e1c745324219858a17b43118045118e038c0e4834d0752166436f8e4f043238422f6c6230bda0b140e380bd0fd60dac3698531100a23023f5c623008a231c07185ed058a071c0e481ab069a206c28b8531118214ec3f546238bda15cc31180e3169d206e0e483a90ae61b4c5448625841604622f6c045058a072407181c703720b0c40d8ac71cd60b044638297055217b41fc42198c4a18d4396821890370b0c16280bd13821d660e3836b0b3e1c4c2988b6311811cb61c98397145518d61ca8397142517b631c8bdf05e5166607184b28927275418f892a87f31cb448941238bda2e1450a40e3808a0d3405e82c50582185c15481230f7e231c3ac888d0ede0fe446c80e3063613d46d18d591a3e053447143f98ede206c4ff83f90b31048e2498c18820b082c15f40bd923e2394022834d0c6a02f408282c10c16048c41bc661069d048e0228123017a0d3442582c3118e38aa2c2ce571c22161472d472d94be0c7c4e140bd8c7a02f22d1c2c3118d02f6022849502460d340828621058a0b040d581b90392071c30882a9005a20dc330857b0aea15342d1872d017a0e3c041853f08322cf4405472d8cc21cb22d1c61711b221cc2d185af141521ce0718877167a20265c288088d3b193434e486d90820cc649f85190a721a1c1cb88fb130e0cc44f4486b918e136c7174837824612da40ac66117f9048e0918c188e9f32ec1e88e528247041424a84ab058a2a6c0d581c9071e18fc091472d91362152082c74f020918d603b80790a9a2cf439641058c7a239431a8837058a0b040e382a9008a0d3410281f3020a142c415410591ba0414058809b102920de31a84b4902b0d342a68b3d102918d64728837008a18d42bd82c1052e0b0c2a6881f10720c7c43f426184c232ea428c83116ee033c11d4635858a071c31a86eb058118d631a88498af60fea3e5c20b0c191d9e5b98a89078918d616281c70c6a011425d854507f6230429888e517721b4c1ff87668c6b193441b857b058a071c0dc88c10a6230f431087cb054a18642b986348f9720dc2bd82c50372071c4608c3d008a206c3e54845954631ba41bc2c5038e20dc460482b8e4a25a441548378ede0fea40dc0290b451f2e1a683b509721d9e2a684f5098e3962375c6150a3a220231ccb21016e00b22d1c3ff13fd0da627a8368882713d420983688a3f14c44c28e910ba914761fa871289f710f41e243c38a620f0a232c5b3155d0e961d2848286d3391c18dcaa9152a1384540430b8b3e268a08dc64f0caa1934002851d02350c261fa86da860f01dc03d841c85e71bac4d742a393c2236a130c3d71c9d046608c823787ae098208cccb707a23932060c029075d011611b804504222432022c307046e01146108203058901160228307046e030417982c50582080c154836902be2d0408c8b76846f030415182370636198c184830b08ca12d44de830b058911965a3846515350c6e06082370cc60c2c160861116a22464615890c846f0a8c0608621060e01145a3866918422e7418484b715363af40af815b12323e2427c8465046d0116259804509710a8e5b282a285af2d1c23242a386360c1c28f8639060e0c6c27d857d05461d9c641838106fa1d9c41b85a31036167c16b87cb10fd206e3d785a309020b5c441845310d918e60608307063613fc28fc547058913fe45783a886370c6c18383e10cd221ca18dc3e10612212c183878881830c1c06042d589fe2cba130c3cb19710306310831b05aa0302091c53f10e9030616280c10636048c28f8261039218e43b388368e9b14fc43b4261949a)) (q (ReplayFast.packedGroup 6 0x2863ca80a113b60a9a166c24d11110b1646a8c7e8583031c76242bf8ade0a02151c4a905450a56230829518d10aa6636815e854f19a444842a3894229ba150c59d0c9a187427c429f889e289214ac4c5074909be125835904dd0a2606d83bd127d098651a804b173d09562d38704847b0f6c36d4237901621c41b1885a815b02b4036417d83ce268a02dc17d1d7a016a11ac6f5097d07260e48a2e843300b41ff8be883a3209c06441c98c2624d20e0c77d0c7d05f617a817c826304c406441bf8c0e1f820dcc0c703d505f602d830d061e0b0c4434159812e00b2095c693083d02062998080820b3afc42d40a384aa036c1b1893e81030ecc4c2405b808a028c082805b01020a941958c01025e04dc06382d481030414051862100b62eb416281c1010215ec16182c102b60a5c08f883910fe0c8c40f405b91ca028c0be81c9037e0414051862103a215e4330805b08ce282c095863d058216bc1f989c5046904ae0ac86dd0809016e0e88105014604ac258805a825704140e8857900520724022834d037e028c084863d058a0b040af81ab0c2e184460b808303e616bc0dc8417083208d418e86dd018a3b444168d9b02560b34261886315c221920e8c1bf0392061402282c3069a21aa0e4c2c1014606fc30a874b1906006430b8105058a07240e886eb07fe086460b87e107520d02110cb1b0d8108660df82a7058907460e082a902be1bac0ad809f01623b420dfc8e50582028c2ba8295037e320c1618804837f15d41548045069a04240df837b0aca2a6c42584b712d2071e16189b4837f15bc02282c504160b140d5834d0a9a08dc3a64123818e2c22082c8e5014605f4091857b0ae615dc1618105071e046655b87a51581041609182210b4a0a7c022810503a20b0c0e385770af615cc1a68a9b156e06fc532839708360e0c7268119043215540ff8dfa837f39447098397037d0886091810503a20b0c2bb857b0ae608841d4889f156d08861618a9b156e18d43d2821996ae2aea0e8c0190052166c4c241c7808a15ec2d141238432048c1ce81c702460e3c31141bf94be317c4e14123814608640828221024606fc2bc81c704c201141a68e250146041410c8221153608f4022839703a1098609180450586231c2bc8261071e0ba2130c0450586231c2bc884102462a6c1798126847b07041204123843215bc022810504420b0c1a68575118e048c0ac837b15361b7c2598ab70b0a393c1cb8a5e824701140518105043208841618575118e0d3409182d706fa2b1c36f84b30b0a114c55041238aea14b400c802500562a6c11e838d08d2048a11ec57507e6048a10cc0a3020a0a2415f831f037e086411e8b4b0af221da11ec04501460a241bd8a9b020a0afc18f81bf0af208645a5886d03822144112826117fa196411e81f906f60d3415082a3017a0e5c5ac8e0f0f4a165a130c86d092a0d341508b8501790866144837b057e0c7c10c8045069a028c08281bf0af22a6c43682c50356082c1988a9d131a128c1304219814604141448159057e011418f81bf0af216bc1a6800504310c7e1c387e0857f15d416189c0851301141a682bf000a0a2408280a30c420c7c0df857906d613fc322863d08d508d630b823486d7028c0828289063e06fc54d857906d506fe02282c3069a231c2be84db037e2e9425d85451cb50c7e296831f03e60b1215fc2bf0af215d41be8a9b06d701141a6886d123e046215fc37d0716028c0828289008a0b0c463834d057e136c72a83cb1ca10a26082828907850c7e58885688513247c1be8289063e15d454d8045069a21b408c431f81460df414481050afa0df429882bf953615bc15f8c0305890afe30582bf09660daa082c0a3020a05f65a38c82820b04140be84430aea0c720bec10506f62a6c1c28159008a0d3416188c702fa048a144c1c91705056603d838319050416022834d02b20414002831f0b4a0a2218fc10502b2028c18f83810aea06121c0c57907f2246416b83af07021c4a1fcc59f0842320c1fac5310a390c7e022834d020a00140ac86210cd61a745a8893d063e10640518105168e320c0ae802906fe05f4768431f81460b0430b8615168e0e34641410582b2041431082c10c22177a144c5e316a10416051807b19060fd416183f30052061449e82890aea01141a688c70cd604145a842899da217da082c611020a086a0acc31f0af605620bec4050812111445d4159863e15e40ac80a302fa246416086170c2a1efc1d4838d168e0a220bec63d063e15d41db80a302fa0fb659b815e82fb0c7c2ba83b7106205f430643b7816602d42ea43b3830a08342c780b90a3d0d0630b861506810dae27f87ca86830e343a58c82863f028c18f829587660b1212fc25f05290c7e05184b9115e151448f8045069a168c3a74159863e05640518b4b0af601ec6418019087e15d42ea80b30f510c7e162807b19060df43e5807b19060df454d84b282b3056414f81c1087e0c7c0c28e850d3d0c7e2ba815900f6320c1be81c1153612ec428860c82b3028c03d8c8300320c7c0ac837d153601141a6850b008a18345bb821103fe082c3928969068223c218fc07b19060df40beca9b096902f6531878114c1028e051817d0179028e31e80a285e70e5c174c8410f4a24fa150ccbf07ae394210cc64516a106e642081271312) (ReplayFast.packedGroup 6 0x3617d8095029607842bc86ab0ade15dc0d0813111c600340dd81cb0a8e0022006c2fb0ade15dc0d080a1042a187408383c70a860d9c17388e90019052e0ff814a83c315e425c830f0aee27020a5c0950af2052c425863f0af2212c25b81e903ce0bec2bb83250a4a16744d1414b83d20a0417d809502961aac0f481e1136e06820f0c09502961aac0f281f903c20b6c171861d03e62ca4050804f0a820e9c635404f809e00220f0c2fb012a26640a5c1e90af20bec25c83b513d6104a0a0c007184d04a650f881e820f18241db41058502136a070cd7719620b1c6a9819f01aa1de204ac14105f6052c31981050cd207a41a381e1042e02544aa8513088a04a204ac10502820d1c04a81e1020e038411b847f109618fc443423782820d1c08382fb020a19a456e80e111d2025425b861f078e0d9c0ad838f13e21064006889511ae2ea444e414b820a02540a541e185f630820a5c2fb027a30820a0c1050cd21ce209ec2910af9041604a83b509720bec0828b771a3604f42a581e91bea0bec1ab82c71c1a07847ab86e5143609d2082c095076a12e417d8105027b26dc2be413589ba354a082c2fb1c1a0bec0f48df519620b1c26a8f2b0d02067c6a9409585f6198c56e82950c62186c2ba8433068e0bec09a809504fa0aa41ab810516ee084410581ff098a04f426e8d491a8a34b46a0819b1a6e052c337410585520bec09a8095052a18c430d857508660d1c13e8eb7092a0fe428e84c5027a08dc082831d066e02d400c809b001a05044054237931e0ea4345821506ce106411b800d1011041617d857b0aea061413e8eb7092a1e4c05e84dd0282041214ac57b05f604d404a827d0aea10cc1a28bcf037e0a545bb821103fe17bc4d1895511d200340a08731118623441de8d5082830bec13e857b02810a5609a82fb06c215d40df827d146d050626e82e4826b0bec31885750cc63adc30d84b508660d141a3851d098a05044528ec3019214c409a82ad15ba0bec31882ed055e15ec75b84b507f2147c2d74135868e3adc25a82fb0c62262c2d0852d026a08520a0c2fb0a3a18c4219834705523adc25a829502820d5c2788211098d14c605283c6898f13d42638cb31b7e36843478d548a3b07e4278c2fb10b910ce17d84f08707184c3948c3c85ff1b745448337070a1012169ca890d16106a13ec63105fd06863348c57173a15e416981a0812b1ebc13e8095096d06861c184db0f762072098c5790ade2bdc3b783370262136c0c28a811582228c1de8e1682630e845c181cb03410256098809484fb1474169827c861f0c3c2198c79120105f6318834f0cb205f423f452d8c620fe42dc815e89e3198c1b644eb91ae25c40788a568977235420f43a591e6265a1a4c45712950cfe48980f111250bfe33084ea854f2e1441e423585560a1c2d38183064e0cac046834b05fe08d2142c2ab064e0cac1a482ff054e0a1461842ff8a6204cc10686e701262e7a04ac4f1012904c63348add0c9a262c09842e59d6e12ac24a857500b60b945c282ff18262452172ceb7092a2e1475b84ab092a15d430d805b067e0b9448a81af09250d8630d833f8cd21a7217fc97712ae254c2c588e685cb14fc29d851909750ab62ab8eab020d0aa6155833f05fd0a561d28294826b0fe40ad81f911d20bb448b81351886276a0dbc2ad036d02ae1b087d6812b19a457b86310aea186c6108b9d1d8613f414181f90422085c0af82a9012a1cdc21e8441015613e4262841905ca255464082ec85cb186c6078eab05c913c633484f0874b184c4aa88e90749147e3b789bb1d2109f633489b718422e7427e8c570506057c10b83830e6e0e44220857d0cd218cc0f485690c263aa420c83c6826319a46108ec309fa315c13e81f90552131409844f1984213f427882168a3b12ac75b42d385a619a462b831f070505f62bd864d0c2605f426244fd868e0db209ac1350f8613f422289db16a60eb21c1c66918422e74761827d068e0e0c15444ff90c21dfc42b44c58c62186c1dbc6130c2e24121cac395101d097e1db825e897714dc1ca88a88047008c01641b7836e20fa254cb570a7e1e944bb81af125d12861f883c489272e144ac43418c9a0d02238c097001111ae3268c2c88d3084410589d888bf004c01283af08410fe601382ad03ca23321e1c28703050ece02383ae871b00e43794127824e389a1c5c183040a2e7a186c38d0c260e2a09ac13506190e7678b836c84f309e40c1438d87ee03aa1c5c3f71046160c23e8c32870f12dc3d7438388c204c2154c15b05523b420b6c69f173e0fd403b80970ed602bc091816c85d30fd4326894f064e0ca42f082e8870326e475242f587ee2d7c076861305e90dae1938a0f160a0be21b1c9650b9a068a198c2bf14e9036615f80d90b2a29d206cc33100b603643e0836306d61f6c0788a1486d7250c3c8894486c7225c23888b0868314ac45f40d98f820e3c06c87c1073222e2198c7c1189618fa191c8470726213a011c02313290c7e30f869c861f118c459413d899e04f2186c35513050bd64c986ed186905ae0b5875a85e702d450c42e980f22caa0b6c0cd02d90b5e5ab87a5157904c65a384f102610b5651a8261002a00644ed82d50c2a1d5216acb5f141e1002169c61f05a509e60768329129e10fc13c42a78b42253434285cb1345)))) (q (q (q (ReplayFast.packedGroup 6 0x37ba030c0611a8a00e40528daf021e35ac06a8165034a37cc207803d0daa1404236857b096506966a28061007202940878d6b01aa36bc023803706fa15dc14783af0d2211b45cc4061990e0f5c6f785d9175e2ec438782cf06f637cc0d28b1d081e1a5c2a484550a021a2c2b0855b0ae20dec25984b908f6018430c42db891a091c4748d6a84df35ac06a821c83df351401c89dd06b209bc6838191044a10ec0f786be848f121424682471be905862b7868a80db01b41bd82cf1be605843458e9708820b6c17183a9057e15b451d42e38f8e192a16dc37b00962f920b0c40b081e0eac0258d0680db37bc16d82e505c605840628def0a02351401c82cf1d2e37cc00c8075084e10340368daf021e00f46b58d0700aa2dec0a385e70d6e1b043638b1b0a922ce422a857f0b6e176449e8df885cb0b6c6f78daf05c60b3c1728d6b0b9e043c15742e59bde37cc206842700ea14046a2803900aa059401e8d0700ee2dec0a385e70d6e1b043638245163615240648b3908aa110c2db8df885c70f5c64342db9bde0f546fa42c98aea1b7215ac40b07510abe01c89a11a8a00e46c98149164a2ddc6e88d07042237ac2e9876d1bd907be6f98075144101466fb85051b5d00e605a80391bea0f541e78def0d7637c201cc039171600e405a8df900a21aec6f7405180a237dc21683d7190e033c0658deb1a0e36bc2ed841103de141422d4051885a00e405a80b10d9a0b3c6f78df31d2e0f5c03a840d0052321c06780cb16fa36bc6f58d071ad607bc126805502ca3d9201cc70f1be2033c065805908520f2c6f58d071b5e37bc03780510ce200e46fc824d1f6e0ab60b18165043f364c2e78d6a8073033c6f58059085236bc0658d0700de01443468a211bda1a5c2a485870db2011c15a821f1bee00e46f9837717960f9c25e857f07be0e4428085d91d1100e60678deb1b5e032c683837d1bd200e41574247821e35aa10fcdaf02d20ab201cc0390db201bc05a8247043e2f4c38a857f1b2637dc2688c0c856b02d4205840f1be60df420183ad1bd215fc2a3821f1ba1014602381ef081e37cc1be80511a8907be0f782af84163742156c42900b20ab2028c28f00a2151c6e842ad8196341c0378daf019e37ac1058dd1045a0ab434685d11a890ab66238590851f0eb4205848f1a89078e09b81e285130c3400f423d84e20a2210cc32f015d078e3a9855e834f0a943c1418b827608620bfc2fb15b905f611e84cc81cf184c30a80e68297078c0d381a280cb11ec1d740018626000410281f9042221144628dab18de052c6d7400184220a3c00082af00ca11044ef817e80cb0c4c147885505060fb41898291150a000442a81d5138a0d9a000c313028e0d5c164842508821114156805302fa059c0c580650d7e00042c88259056905f615682c908820c4c0be42ad862632a4164844106ae0c4c1568445028e059c0c586bf01c232d4657881904ae09640fc8c8885930c4c5ce87e8856b32d41e88e40855f2d1c37e417f8626110410b817f02290ab603d843d042e05ec0ad42a9897a13d20e8c21703a10a5619f88ec817f02fc14a42a789621eba14ac5a913020b2448742898a4a1c5c30e82f5129a2d7c18480af0ed629cc195836b0d0a0d8c19e834084c316ac2928271170613cc59a826084eb2bf458f40ad802602b20c9c0d50325090e2aa8437170d08de02c8075085e2ae210dc249184d07a665781e19966130c63041db865618545af41cb8c060caa0e0c5b30b1906860d781a083770ad474b41a180b624ea0bec3d11c4d055e25389248297065c5c08dc104ae1a2c2a581db02833cac34083c0800b19441a6800507b6086c14482f0818300540604135863a0cdc05a8b5c825318c441b41078fe60cda070c05300b232b2055c1c1009d02861248140812b21f41de8860809f013c00680a1012a15d41da83691aa627ac3a28c3f0aea0ed41b4863307f215cc6a98cb1006615d44f58745028e2fcc6fa82c7138219ac2058e7f015616e468d80850d220bbc70640ab8252377a04ac0a1009e02ac1da809506d102ae31884c5069e196423f850b1aa602ac5bb82110416057c4758243100d02ae23f850b01c2142c09a40a1897215d4050804f001a12e425a84c50c620fe430d83c7008e01b432280b101561b141558157119a19e429a869d13e10286006804f097212d4050863107f2131430d83c70e360b9c4aa82ed144e055c45b815b1d763ea448b897f12da0852050c00d009e12e4262814b0c0e0c740ab80c7018a0d44055404f809e18dc25c877d03fe038431b84b90efa00345b7404f809e15ec1da84b906d207a404ac2ff1c7a21ec1de885e809f02541fd800d03f207cc4ec804f096a142c5b7404f83e607fc0f280a108e2013a050c1e90ede15f4318861b03ca0e8c61e802d08fe0284083414b933a231204ac00d03fe07e404a84b50a16386c0a580e18e3635dc07081651b79052e6a98dbd0b821cc4403826d054d025604a83fb03ca30f40f4857d03fe0e8c30f86310c2e2f0442a4095812a0fea098c7a51019041e1578eac8143191418f409583ca07a42be86310c3e1dbc04a85350c3226ec433409583d215f418f864502f9003604a82bf012a02842bc838705f6025430e814b020e028400685210a6102862bc82fb09720ed42b7857713820da419285251669) (ReplayFast.packedGroup 6 0x298a053c46d0af2029c3318a4b023904e62ca82bf094e125453d875114e904667bb81490bf903ee013802118c60302027c6310c6e0c0c2bc804f0ca60d3a07ac1ab04a9018656a806080cb0dfc03240f391ee24a2075c0c1158500d601a8fe6810314ac040407f80fe181419540d798ca2bca030c06104c1035606a88f4816f23b448982950d5d024613f85ea8117149c1f5405f80b6035c02f82ab0656022c2688086811702dc3ba405f8122017c3328289016e1694075808b1142024433280eb00be016c1448665010e0064399865f0cce0b0c55480f3065e0ca2079c2c311c63acc506408b81162162075c05b016e1694075841a816f017c0488665016e03cc1cd846107420e041d182890b4a016c5fb80eb18e103ce06b85a501e61fec07980910cca02dc02f8c850aee0a242d288a1075e02d4015846700da0b12079c05b012215dc32f838f07e6021c399832b05560b0c2b9811881d702443328087016e0fdc1f783f30e662e543b5832c8123024406bc5a507ee07245f88b43078a062c09c8c370de902462b9809100be169420f80d711422d9c30080ea81af033448540d5834226a2048c5a50c9e2d4404384d103961f7202fc5a50c9e017c32e875f12de0354143860303a6169411f832701221bf42f5405f81e6199406b80d500be026407a848900d9017e143805e815f2834554818911c5017e07985a500be031c33280d7012e03d423e86670c9e1e1c103820b01f60d4c58180af073608240f986df0966045c41540fb8b4a193c3c38665016e03cc07a820700be151c02d820b02761b9c104839b0966047405540f589b21022079c0d50b4a193c26881cb0cba0a1c07983f300f61b9c4cd40f381aa134441a40d586aa03543d08355080a119c06b80970045035e2d2841e81ab0bd402d808681a7172c4b240a789fe21da042c4d3067901862928b5f037a073c58083ff0059014608f870c807f024c11f403d92a232d201bc0371b5d00e622285d6806f351401c803d02d201442828d07010a37bc01b840b0fe2051c0c686c31e7200fc6f8806104dd00fe0288d07010a37bc01b840b00960dec0b083ac806f014468380851bde00f428284df006e015402980591ad6321c6f88b77021e143c1088b811bd637e42ed87d90ae61a2a01bc03d0a0a00dc6f9843102d201d46a280a70e2a2ae47db86b70cfe1afc79c87f5028e05240c88d9301a637c4030870f1ad600fc5c640d380a2341c0428def009600dc01e84df06f603546b580d31bf21aec2ed80c506b608643c740d58072014468380851bde012c04d822500ee03743cf802d063206547d38de8814f02146f780a71ad601845c080d71bf101860288d071be21c3c1e7806116ed029e01e850502d2029c06b8df901a63ce4361819104a20d6a069cd4501aa02146f780d30079035e1298de8814f351406a80851bde00f428280371be610c40b48075059a37e405384550e063ce4069c21d170237c2053cd4501aa02146f7803d0a0a05a4135819117021b0c6f88f39043902160288d07007a141401b8df3086205a403a840d07ae321c5bb83d5079637d46f8810f042235ac6f58055059a2e2c6fc403f807a0b6c2468247007d01860878df4807b00f46fb8df507aa0f3c6f786cd1be100f66fb80371be601d46a2803d1be2016421780510e1e0f2c68382ad1bde2ddc108820b021e37ac6e88d6b01aa01846f683791bf209342ed8449077a0c42030c0371be601d40f784530b622884370403d8d9a110474b8385007a1b742ba806080db317427a406188823a5c1c286cd078e12ca01fc2af1ad500de01b8def0796034a01bcd45007e00dc683403f807e012c01c841500c20df405283ab183612b4257856f0aee0a044e0406181e637d201bc0371b5d01466a28037829e00da01ec3c700d900de0308051006e351401e80d71b2603546b58c87009a01e45d78bb10e1e0f641bd867d1bea0cdc4748b0308f61292030c20b006f02146e88d45007a035c6c9807901aa35ac0288037007208440528deb021e08b40a28df51b5e1a5428386f113ba19ec05381691bda09cc6fb86fd00c10216042824f190d021603e8718807b00f46fa808501e70f3c069c2cf1be1021601e8df500a2351401b8df3081e021434886970b26152407a83d9190e0f3c2518df11d1208445c08deb00c3176c6fc403d9a8a00dc01e8c8700c237cc34c8b1c80c300f401fc2cf0e1d00f624a8051071e351401c8047014a36bc0878d6b00c237c421480f31be60df40698165006e00f4277840b007d034e03d85010a0a37dc21e82231b26113402a8d45006e00e40428bd301a6091462c8dec81e700dc20780850daa1a4479c80fb091611ca030c0511b5e00e4052810f1ad605946a286cd1bee0b3c2828df3081e00f2028c0511a8a00dc03e8def07ae1b2464386910d1a164c79c858707960f546f88df500c22e2c16780f501e637e46f9841d08da11bc59c806d0b020fec0878daf1ad607d414980fa80c3351406a80d7043d01460288df500c20f546f7406180a237d42ec8d45006e01841bd81a51be6103c21380850d2e152422a85730a061ba46fb41a5859e01860288df5079e37c2028c5d91a8a00dc0308df1059e37cc2078427010a1a3434b85870a9211540d286cd00a1069628082cf1be637bc13384bd09ea0142030c0610796)) (q (ReplayFast.packedGroup 6 0xbb416180e317d5053e029803904b6187432b861b0cb617ac2be821303fe082c2a5805304b62e445fc8b4917ea2f5401b824d087205cc0ce41418072096c5bb8b9117aa00dc4198b128223014c12d86570cb617ac01c85fb0c3607fc11f40d18072084c5f9405380a60246109803880a7014c0488b8b17d9024630d861f079e12cc5f9405384b62f5402980390c3a186c2be81ff0416152c2ae803717222fb41248833032e10a41e78b13039e2fcc5bb810f16f205945a440538cae014c5f6855d1135014e12d803917aa1764280861d0c3e196c02c842907962fac1d48047075e102c5978b7906fa115420f86ff06f208bc5f3403980720f6401c811104b6195c32d85eb079e0f545788b8115dd00e6029809115e200e41e58aee8073014c57c81410c3a187c0608039159a27247df403980a6096c57181110cae196c068814f076217ac51e81b315ae2bd4213825b15c6050408885d90bfe196c56f848113e600e433d818715d5053e0298ac90c3a187c1d4840b04b62b8c08885d90cb6107c1be84e515ae06cc40940d18ae60442029c0530123044412d86570cb62e2c2f540538c3a186c30f8053012218fc07140918c3a187c1d481fc80a7014c1eb81fc80a70f4460a861f0c3612cc088825b0cae196c2f5861f0c3a117c0a08b7f00a630441be83b109ca034458c8b3114e21bf40a7826680a705045bf85010222096c32b865b17ba187430f840b00a617641ed84271d12213438086ff06e62c6c11783e517fe12f40c0809082830504088825b0cae196c2f58b8b048e29b432b861b0c3e0862123c1410cae186c30f8af90433144c25941fd98120f4457741b3849209bc56d41418cae12542868a30822309fc0fe825b0c3a17ec30d861f02822b6c12481b315de0ea42058219042a2b5c2be81970a96291441986cf0dae3d5c7828ac916361bdc3d983b115e208fc57a8429079e0ddc11b8bcb07ce0efc57c84e90afe2bec25b839102222bac0c38acc8433050451e41b3828228f40a083cb15e2187430d857d0aba2bfc216854b07aa2be413f81fd15b6096c10a8ad704c2091c10c414184fe07f430e861f07ae0f440a08bb5176e0ea43d9867d1702102c5858b89177e09342ed881282830f441eb814104122fac30f867d17d9050613f824907b20f5c0fe825b0c3a186c10a857d028229c45cb8ba10f662e043668261160e2e9c5d18b3f085a05cc0d941418a96050452342738c3e18741d4865b04e509fe12d8ae304b60f5c5ed861d0c3e196c1e883a917ba09ce3d9864a848f2b340b28ad283fb07f430e861b0af907f6137856503fa091a137c1fd15cd099e12d8bdd17fe2dfc2e98b1884c3186c30f8111096d096e12d82610cb60b3c133864b0f66106a133c61d0c3e0ea410783d717d50986107824684b7083c1088ae684ab102c2474251956616cc55a424f95561194556424787a22fb2006c05b0019090e3288082812702340498af3055631941958a0f0266083205fc15f02b601f409982330356007405f422785620caa03ac72f00ea089c6884001800223e20cec197039d01760ce805c836f0a3451f4139965212ca06cc0d90585022e1cf808a81b318fc253805b0c76189c4af8243123a0afc3e7863f027212544fb82a314a203640db8c62848718ec313852f066107d62d48908803707d400d423f8bfe187458b406f80de090a01ac06f006908c603786b6830f01bc0c3422f80de2882115c06f1fcd08a603786a2843f01bc792421d80de154a10cc06f09ed081e037866c83eb01bc26b41ef80de3eda0edc06f1571074e03786a0839f01bc2f241cb80de16f208ac115110d046e05a8ed9023505f6090817c8393048c5ca41bd8c9221520d2c4ab014d06862f48a95037a17a454a886903420694524838f0e8d06f62bc8a868373223c3d241a5834a1f0454a41a58aea1e9454541a183422a543c88a68834315ec02d81a5152a11b44b181a10a5e24843e0839913a628720d2c1a500b6258a0d2ca93072e14fc0d7892108a62a0c1458b591521068652488cb12c603c43ed8a9480eb1cbc114822b1bad01ce533853c80df01bc31d86270f9901c613081ab05720a5c079806180c22f62037c07300ea01c43d688790fc60adc401806f039206f203ac06f0eb901ce02d878c80df200c03881a100ea1eb43bb806f00e615ec11787fc80eb01d40af408181022d7a015c08d012602640f1812f02661a7c069802b01020e9203ac0750cbe02643f187b708a21ff203ac61b00ea069432e40759e363d4c03a8073168a2f342b388ab17a10686330807500e6068478d8bcd1156144a0d0c05b037901c60d0880300e206e20e4c4cf1e3506e60d08803014e12c4255873a80e3029c258804500e21cac61f81b9037b08c404141b980e6096a038c07100de23fc41441a18372068440181bd00ea39bc3e641bd8e7e1f5405384af00e201d44178e6f0f7106e60d087d10f8a11740388075099906860d08802834b016c11841a180b608c43278784832b05e460d896d173d05e62d080ed03b605e41e240b980f602e405d86fa831322d44f68189144500ae01585a10a6612fc40884808323386471383591b75062e3178a8082c3122423f40a7862a029a0a4c3370d162dd207dc0fb13e1051619b831d005606e2053c6630af6029c1a786090f5e11fc527811d88a6) (ReplayFast.packedGroup 6 0x36422b8281055e125c38f404981320ac4024808d0511034e15f818b04f5023616283dd1cde0afa043c08705e604bc07a852b01a6283c0468277030503d609b8099058a0a241468125057d0266627811f03320ac47d682be810f021c09b8099189e0b1204cc087026e069c0118328810f07041448049810e01240118327129e0ca414b85c70b9204bc07a82e4810f021c0d382c4807f00fc61d40878b42194404c822f010e1e5c335822702a10706184821701b208e416285ad010e070416442398afe085c1ee82390afe03641848519020a162210bc1cd0aee09c414489d30ade0a8c18441cd826e056a0d3c2c908a20ac2043c0d10cbe008c00e8087034e07344d3408781a2197c01182610eca021c1118c4e833304dc627413d89323afa06ac06701aa0bec0e3805b00ce085c12840d59842016c033825100ce0a0c09e81130e6a044c2fe82bd0ade036406a8c1303320ab2133c735038d085e0898734827b04f40338291042e099c150810484cf099c10782110a8632d41eb8e3884cf13040c3421795d21cda09ec067027907b6421832280cf15e4033413598820f346a840678aea0c5408980671a9e0f2c1eb8d51026a3102033c1a5062a044c2ba83a90d1635441e88c41042202942f780668227003416a8113054e016c26e41138226003402d815f84a203c4149411385aa0aba006c6690a260bdc0ad811f0cd205ec00681131f1e2e72006c66900022d1c17d8c21042e10f4006854f03da3d045e241138cd200040ad8f8b030e0c34334800102fe057c18a80a71d86044c5bb809f166e099a17bc66905220dc416a87af0b6a30e217ac0d905c71eac12842d59132069418642a3820a2ccc162428f850211fa146c2b109c20afa13cc28104dd08f625e8ed08343120c0d0423588120682104c339034107961f781a083c70fdc0d041b787fe068209bc137034106d623381a08313193c0d040d38df2034a0bcc59f0941046e38382348197032c08d414b83ca052a0a8c7a704f104ee56a823c81af0abc049c749038d01460a880511d65024617b830c80ef252c186405f80b60942024c023092100e66dd86491b99008e02f802302a6016c04881fb0595008e0a985a700721c1c1a582ab0656047c0118183051a25f437a83c507b60ff40d082f90995008e0a9805f01ae00e4155832b0e0e024c16a816d0092077403b897f02760ffc011407780be035c01c870701260b5417e82ab04120caa01cc05f01ae02442d381230fca0f0c03b816d03c605e401c840082db1c8c16a40398ca200a400c80391309035e04881b50612035c0d5857715c203620a0c07f012e10540a0405f8b4e251c02f816d0aee06d418480d90a3206ac17f853c82db054c04881ab00b6017c19782890aee05b40c4811f026e0684157856305890626195829705c905b606c818907760a3a02fc70900bd055619782ab06560d6c08f82a305ea055202fc05f0aee036202fc05f0342054c0488311051206d4171830881af169c0db80d702d90b8e19785190a6e14e41cb82e3149d0c460a9832f01222d64147c28f149d0b8e06c8475051f27d4759828e831306241ae82e284131fb41048114861f2d5c14442e585720942048c091136d039e073820c83f70ac42bb828901b208e40fd83570622146c172849d061d0c4626f8bf705f10b9659d82e4861f1424226818883f715dc14480d900be13d4043880103f508e64e985770512036411c82c481b3036455b411581b20452186c0d9110d062e06c818a831303640c440d581b2035205bc0d9016d02be06c80ae8613036456042ff81b218d217cc0d906350bd606c881682df03640b742f381b22012178c0d90ffd0bbe06c8a7c85d303644ae42e581b2285a171c0d913d90b6e06c88de859b036455242cb81b22832164c0d9158d0b1606c8a3a858703644f342bf81b22a02158c0d915510abe06c8a64855b036447e42a381b222b214ac0d9114d0a4e06c88e2851f036445e40a981b202a42038ab685130364562428581b224e2128c0d912f5093e128824e850311840d0427f8ca20aac0a74235846a0a120fec64d029e283c5af838903fa2d7a0c0c64d0302096a0a0c4210011035e2d687070b8a035c0a083f50ece0fc42e3844684e70fd4373426f880a0682135c2cb0341058e19a835d02c60c82095c26b12cd044e0538655054e044c61f812a82ff19a40bf82c313de31ec18a888683c704dc0f1832906860bcc17c412b8cc204ac28941bd9c6e38cc2618d9c82570b240de406796ee019c095842284cf006436581bc826304c440540398072177a0ddc0390375098601c82e884b700e41a04255807211aa123c039178108fe01c869c82a700e40a941d78072075a117c03917ad089e01c8366843300e42f041fd80720dba0e7c039137d06ce01c8e7e833b00e43774187807213e20c0c039161905de01c865c829f00e430c41418b421c1c57980d70dfa13ea030c2ab00c1044e01c89c509f10446338825481c719541698bee80230d2400840d18072301a048c20902ed01fe29980270562089c59a86d080a72ef42938529074e01fa01cc09100720f3c1ea8bed04e62faa01cc05304b6195c32d85eb01a200e430e861b0afa084c0ff820b0a9605040878bf281a30344088814f007218742fd86030c36187c32d86cd059e106c25b811303fe))) (q (q (ReplayFast.packedGroup 6 0x1144ac407381aa12d2022c009062a00243318add0012011405384af104101b64b5899f0ec22a62022c0730012029c257806d071e011441483a1175221da039c009014e12bc0d2884880e315e4004406d8012029c03682110c922172036c0090aea029c324810710a9017e2ba805e80c31b7442a405f866e2152028c49f10dd012600b8854807f15d4004402d8af6002200ec0090956003628a8009805a0ac401f8049003a0184006800905260b0c18684ad14b20b1401f800d00ee115c1408c6702fa0a22024c01d007e274c024402d8a0200fc00e800d089a0b1447b82bb070624040e28138803b016c040801d005901262bb8048803b007401f800d0502273a00ec01d005b00b4024401d805a0074142402d8aee00fa00ec02d00a20034177801d05b600fc2b584950fce0b34567830c80a300fc00683a100a206ac6058b8306121a6c144405184da00fc006823300fa07d2016c03f0aee0b0c12882c9005a00fc0068a111ee500fe01f80d900a215cc18486870589014e167827880a300fc024c085058900fe0298049057e0a4c030800900a200fc158895b058500fe006805101b200fc036828880a3017c028804900a601840048081044a01cc14982bf08ba01c45b482c280e305d406c878b035a117427382f1058604843fb833300e213341f18c0480e701840048081052601cc1614051801a0a0403b40498092017a01fc03f00a211140bc4085889e0b22040c061059501de03b800c80ff092c11b407382320d72038c333066a03643c581ad036203a410f406d8502098a030c00d05aa026415884530591014e06c828500b60b8a028c28103c601b401fc1e304f100ae0618eb8801b017c0068293056e00fa006c02b001a01841648099005501062518b84805700ac149805b007f0abc15f825102ae1772015c03f005a00aa01fc05b04a2010414d89d30056051c16582f1050a058c017812b007d01264e980d9009206bc14240499ee6010600e82c2807f114c2258230805700ac164401d80920072015c02b007e0abc1588577094617cc06c403f855e00ac02d803f1d460ba201fc57701b200fc7b981ab035e3144142403f8aee03640158041011a014401f82ac80a315dc06c866504aa0c3a01fc577007d0106015805b119201cc14a81af001202da01fcba901b100ae1578577072e0362011c1bd07ae07a200dc7c9079e31ca008c1e907a238fc6cf84c31c75002600881530036008c1658009092207ea004c05b056200fc165800905260144048802a8037004401187a70012253c19382b30036010405882730b4e0a1c63a4041929e171c3d386f512fa014c0c1401b8ca2086434f40118022006c0c18b9f0402004400d8183173e080c08a801100362e7c02082ab0656002406e81c300e1006e008804115e61684004807d00363af403f8097011205b463a826902a901fe00480110082006c155832b0c5a168405c807101ca03740c089a312aa04540fb81f10d3d01c6155832b0c5a1cf42d080b9041a02044d180850301006e00885a101720104038802905560cac07280150036168405c825b0af901c6004807100fe0fd40ac407180120aac57982d90b4207f41068089041e31d2020c0090022010402d825101ae0a4a029c32705660ca404380ec8083168405c80410c2a0acc240807106520e2c02980878162022409f81b70ed501c602086150b4212043f2838b00a716840a0816c808316840d183270d0a02cc276826518ea060c0a083c4802301040c5801080830aac029401180820b2414481c700b6006c06c8251061a0044030c4530561014e020800905961cf419583270c520cbc1ae8077015d010602d801b01b2002412882af00560e5c357401b80be006c236857700e1006e00482930aee014c1448061055e0b2416380f116b61c8446480e9053a17d42f881ab00820e3c29182cb05e20c2408287990ab216ec1ba801a80c30adc01fc03f055d014e15b8577027601840294071855e016c128800905260b2c17985ab056e014c155892307060d7c03b82b080a700fc004825105260abc0e38299057e01c414482670ce606ac079830d058a014c069845d07ba145c73e8b9b029a278a029c65105022ecc4a5866a807f00241288093052500ae0af82ae803f0f64656401d8ca2007c0c381cd003a0abc0ad811f0055007e00f8b47011a00fc16582c904da0d6c19780bf005b113c162401f8aee023200ec15b0ca20024046801d0356022c5a3805307d60e9c59481cd0266021c00f8187005a1dac0a581a880a71854029401d80b61944054818702b6047c0e6828d099225ac00e82e8815302342bb803f04a20b2c1648673038e0aac13a409991160c32046c05b05ea00fa043c985090210fc56840498cb200242cf80a8807f0024142402b851a2c8a00ec11f1f5a04da004c04902fe056c097813300120074144811b0b421c2c2768675007d00760ad8137057e117408f8e7d13a60b12004c15b026e021c024817f011a056c099870b0ca2075c10b80d9064e007430b82970556062c2fc82890056065423b8008811b0c9c0ad813702de0a94128815b052e04dc08f808d05120ae473e81ab04820b12046c049054a094414b815b02fe19440eb87bd00571684385802b173d021e22e82be809301240438099058a0ac415f808d046a1af40d0408d842e) (ReplayFast.packedGroup 6 0x1408480290216031474b8083002a009c061800700ba037c35488d306ca02a40a78097160600040388eab003e030450188a48107001c04b8005021200a4354810b018a234c00a80b1013602742d688a5010612d2037c00500de001a03ec337063a00a4062810c80df043c4d8400580e2001201dc057079635cc6dd8d171c3237740b28411007609241168813089603fa022c07d005d0016003800514ea12544308093170a290a002c005005e001c0228093005a114c4424045800a0114046800500de00bc57280f1005a114c22c862b000e125455a88e10a32063c3a089e5012e08bc51c408d800e125402d89711052024c2494089811a0e5c044408d800e12547508089949e114c52d406f807e001c24a8aaf10fa024c52e84e314ed01b64818453120d001601f8007017e024402d800509ba01b46a68d2301b20c746a88d3702ca0224105821103fe00b46a08d49006e1ac40cb806f1aad02260368d4d01b20c745b6406d80b6001c0488005017e1374691806d188201cc02d8007017e024400284dd1a462db4036cb770336082c10881ff1a8235243528036800b00fc0038059000a024403680710752016c05f80a9138a20a407980d51076073c1d78961129101b601f806d0166226a036c85500b3001c05f8c3e803f38941e58e26801f00ac5464007800e01c401f802d00b6007c006868b01ea003c1e783d90a0e32b410881ff1c3200dc02b8059032203a471f816900da03643588e4080db176c036821c80b30234052400f807e007c34580f5000e01c40168e3d00b210a40888211041607fc70d8ddf001e00dc0cb80fb01121ac471587251c1a059c4d94089818a111406c810d1c8e38ac6bb848d02e1007e01f801f1c6a36f41e58e3d0dba391c287804f8a0a00ba00fc03f07aa0f3c718831d0dba143c0894007807e0374003801f07aa0f3c71881130639007e003803f00e200b406786591c6a0f2c71e8149063a2a2422186070902022c7244007807e007c0ff8037014e013c498806904160844038802d019e194c32c82c70d1603d404483cf1c36377c007821b030a001c05c820d1a36306c240408980ae037405382c71c323774124821b1eae001c68b8c1b1c76109c0ed816702d205947138e3f1ae60b74044401f82320444345801f1c79013e06e803f00b6013c05d80ad020d011e0238b77097504663c483d507b232aa08ac393089a293a089c3cf1c62110471b8503005d04461e783d11961041e0838cb107ae0f4471a86a71c79041e1ea83d9079e32ac3538cac80370414051801b01ad04163a783d9079e32e207acdbd079e36ea01cc0b30a21002600483d907a200e2051c0a319920f3c66640a387b22eaa00dc4e1005d002600d800880030004051405d80020172079c243001103b600082c081d300040e4404f809e0022072c27d00110016000800481bb04a400440db8002097a06cc0010245035e00080da81ab00042a640d385160022041c0830011033e5b08008819b000475d40bf8962002205bc647001102ce3308008815f190c00440a98c820022053c6310011029600089f8813f00041a640998c92002204bc6450011024e2578008812312ac004408f862e0022046c49d005d022e127839701790226154828f0339021e20c8176810b002401985791e9a0ea40888682810307fc01b407d88a6126a029c6cd00a500be004857b00b601f40178071153a2a9c4b5829f071e14fc0d581af0482249a017c001154e01c454e8a0112d61f7c0408927035e1c9c136802f06b6096422582290aa214ec28c851b0b850206553807d0b7e0a7a03ec96b119e01f403380f10d6a1264537407d8002280403e80090aea2a7c2bc8009095e06e454e407d80fa00242ba887c80fb152c04a8001133a152c083807d0eae02040048001092a02b4052804f016602c4067835304260642040c3d918e501f601c83bd14fe114c53740398072002203bc0011281019e02280671486002402d89591322215c2bc831714ae15d452e83bd0ec2245403b8687142901de00480010cc203442d682d3069a049a033c009008a0c1442b40458012293c2bd811c80630c0c004400180120c540338077072e00c4022800100b601c42758ae514e901de004866315ba011448a807d007e011452e86b900ed019e004866315ba00b4022803f00ee019c0408a5b122201c435c8a528103114c018407d8af2295a033c031001201dc05384950dc600242bc80010082235a018c0090af200240338045149e00c40538495027a11e41cb8a6a80e71a2c1eb8d4e80bf376c1eb8c7c8063044c0008077008a293c07888ce8047355436e8b6c80331ae443b40018012198c1b882050012198c1b882830012198c1b88211001215e4004866300fa0004011857506e200640a3804506ae0ea442a8a891892017c1eb8d151b7238dc0188a9680bf32cc63e8c6f178630bc0b4838c80330024066809f166e006402f4023801201cc004866306da289c0048663054e08bc1ce80090cc600041b882a7045e214c31884fd040a07e4108893103aa1e140408085047a057420c84170045021605d81e504de06d44e340818012198c1b881f9040a13f41b6825d011e01e40e8407d80e6002203bc07700b601c44b8406780ce0022039c04500e6029a033c2a700cd01de004805b10520a9c4b5804100b6)) (q (ReplayFast.packedGroup 6 0x4600e802e8003084c000400f816e0002005c0af0001002604c8000800f06ec00d4005811e0002001c031000300b40048001000e000c03880e5000a02fc0f684950be621da002c05b000e000c05f800101ca00fc038800900160044002800e80231cc44c48824801f31040398b6c800b016c0038003017e00040728b770422082c0ff803709ba0012005c00300b2000c00480b300160e5c11f8071007e061412783d71969002e0058071007e016c0078abf156a24dc3888978801f002c0018071007e001c05f800f01b62e2c008887d00322082008c05b00ee25cc477895f04da0ef470c400f800600fc00380bf0022003c71c868b012a3902008c009000e12545c7859f03c60f12007c071007e0052005c003016600440058469001d002e001803f01a6061400480710026002c00ac2d7049d00460048001000601c40728007017e016c26e80110752353c009c39714590046000800301ca001c05f805b09ba002405383f900e200fc2d682d30022353c060804716d9004602d8007017e00040728071072e1cc409a8b770422082c0ff8005006d003e0ea81b28017000407280b317f638e40d983a88013000400180e500b625640048001000602cc038803f01ca290c52b8a5d077a034c0c280bd17f639040d9868b072a38e2004c00100060394038803f14ae245435c8a5c800700fc001400580020b1c6a4819b01423502001c001058e001c0028093005a004c038800907a2000c34583a91ae6102c00a8e41001e061471f80110afe10ac0b98f4d04561a041228f290b0e175407c843f00160f9c71d4015800a004c031800900061a2c00a84df002e00cc0114017800a004c000800700e20024001868b002a0aa421680930752102c1e88d7307ae00b41638f4d0cee1a046cf8587044638ec1f4857f16ae093a00ac42d07a235cc71f8173002208ac1298e0a8023018c0198b6c80070f5c00080630006029c42a8d71063a2e2c12386dd084a38e41558e3701da05cc1808e2503e6096401a805e8013004c00180630002029c1eb800910aa353c18e82470dba067c21282df028638dc56c8037040e3892004c013000e00141e880010202040c03180710006024c053868b075200245b6840b033e02143408d170b0e012c20a83af00ca067471d83730556109c1f282a90021004e0168007000a024c00982a90dba003c0c48015087a005c6568061195e025c03883a908162f2c07b8697188231bc2478087185d005e0098005000e0004053810f002e007c0664017800e001408780210001005600081dd123600ac0648b95020605ec18081ff00020b1c65a8ca918a63184216825902d5004e000802d000e00140498015030a2c9c2bf8025196601c40138c41002600a42ea8e8510aa079c10a8017140e01340754029996631bc0b48cad086a001c049805b087e21545e18caf075225ac5278377081603c41f382210319004e00381850c9a2c9c0498001014e050c42a83a9033a102c0258012804f001c5938001195a10d4038802d030a15fc04982c718a605cc24680fd14ee1ab479c83b91636009c5398caf10aa0ad41f34027800200b4654830103ce07e42ea8c9f087e01fc65740258002029c0168005000e043c0ff8955090e0b9c13f80ed0d61005600a820b002a00146598cb500e207cc1028c9f004a000401b824900ae029c4988cb5196610e40ea82c7020631bc0b481ef03962c6c01e82cf0d160cdc1238caf19560dcc155840d07ca08f40f0401580020b1c00a821118fa32cc65a81f9087200dc02b819704ae07647ab8c6f02d2076a00ac001000e00141638015196a387c7258de3021e35ec6ab81930d663c1410d8080802b01c400080a7058e00540ea8cb3042a327c21c824d004a0b7c1708c6f048e32a40b480e106b2074c096833a804b00b400380050126314c0128cab011606fc42a402582e60154126843900020b1c3458cad091a03f479c81da802b0054012822500020b1c0ff803704ae00bc60e87b5184e114c74d4025800a001c0878071000200b4049805b008607fc4aa8b15049e022c254401580ea005200fc2ab03fe0bb200ac005000e043c038802d012608ec00a801e804307fc180401f8752007c08a806c802b016c11d8005000e043c0388001005a005406381e7063a00dc4aa8b15007612a41274015800a01ac0038069021e00040168093002a0c1c00f808b0616167c1e282eb01ce0fc462d401f80020b1c6b88d4f1a2a1ec46dc4015800a00b4003809307660fd4127802f008202f2009c00900260f446598bc3148230ba009ce3f1a2e14145204011802a08f41374005800e12d401480270a6e0004053805b07f20014055801f00f2004c010802500f602b40ef80108053183c0ea80cb0a61009e0388aaf0002016c53a87ef077a00b405580e30089007e00384b50002016c0c4826b00f202aa002c00100b60aa448d8189015500060168007000201c401f80bf0126001453b8089155d00160028071000e0004049803f00fa01bc42a80c1021a031406186890baa002400f8037017e013c5c9401f807e00140038001028a024c0378071003e0434061804903d5007e038800700020514049806f01822152000c0051606056c00281090052042c0628e9701be1aa4469800706ca02a40a789fd160601bc000852b16e2005600882088003) (ReplayFast.packedGroup 3 0xfc002887d00022624038800510ed00060338009051e000c05880b500021d8c01c400180120a3c05a80b10ed20004004803f0292028c00280508007002423f846307c201c4001800f000e002c1178c44800f001c005c0090019001e004828f007e05240028001000e058402880a2800f0014004800107c20e3c01f8149005a01c4001800f07f603440778131179228a41e982d08007000c004801300221404003809f00160aa43b8400b813e014c0008104800f0a3c000801101ae127427085010552307c005805b013e035408b8b6b018a001a009c0110a02027c1e4828100020aa43b880d7093a138466683d71cc1))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28763 : (runProg 6 (evenMask 217) (s28763,get4 s28763 0) p28763).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h8 h12 h28 h30 h36 h40 h46 h54 h58 h61 h63 h64 h74 h80 h84 h85 h94 h104 h107 h110 h116 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u52 := (R u116 Z2666 116)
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
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s28763 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4730 u63 63) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1007 84),(R (R Z5637 u63 63) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1919,Z6576,Z1919,Z1919⟩,⟨(R u121 Z2952 121),Z7614,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z267,(R (R (R Z4900 u12 12) u63 63) u127 127),Z267,Z267⟩,⟨Z1217,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1217,Z1217⟩,⟨(R (R Z2187 u74 74) u110 110),Z6802,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3351⟩,⟨⟨Z522,Z5245,Z522,Z522⟩,⟨(R u84 Z1428 84),Z6028,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2454,(R Z6942 u80 80),Z2454,Z2454⟩,Z3690⟩,⟨⟨(R u71 Z751 71),Z5427,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z6324 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2731,Z7274,Z2731,Z2731⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4783 u12 12) u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1047,Z5734,Z1047,Z1047⟩,⟨(R Z1975 u110 110),Z6708,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7705,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z297,(R (R Z4965 u63 63) u127 127),Z297,Z297⟩,⟨(R u57 Z1248 57),Z5848,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u36 Z2250 36),Z6831,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3388⟩,⟨⟨Z609,(R (R Z5291 u63 63) u127 127),Z609,Z609⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6104 u74 74),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2524 57),Z7019,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R Z5493 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,Z6386,Z1755,Z1755⟩,⟨(R u126 Z2807 126),(R Z7359 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4408⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4837 u12 12) u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1127 u85 85) u94 94),(R Z5759 u107 107),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u71 Z2021 71),(R (R Z6738 u28 28) u74 74),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u116 Z3105 116),(R Z7753 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z5022 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5868 u63 63) u127 127),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2308,Z6856,Z2308,Z2308⟩,Z3470⟩,⟨⟨Z649,(R (R Z5351 u63 63) u127 127),Z649,Z649⟩,⟨Z1581,Z6180,Z1581,Z1581⟩,⟨(R u116 Z2589 116),(R (R Z7085 u28 28) u74 74),(R u116 Z2589 116),(R u116 Z2589 116)⟩,(R Z4022 u12 12)⟩,⟨⟨(R u84 Z901 84),Z5545,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6448,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2850 u63 63),(R (R Z7452 u28 28) u80 80),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4592 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R Z4875 u12 12) u63 63) u107 107) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5785 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R Z6769 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3302 126),Z7812,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5055 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R Z5984 u85 85),Z1384,Z1384⟩,⟨Z2402,(R Z6894 u74 74),Z2402,Z2402⟩,Z3545⟩,⟨⟨Z705,Z5395,Z705,Z705⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6252,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2647 116),(R Z7155 u74 74),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4196⟩,⟨⟨Z943,Z5582,Z943,Z943⟩,⟨Z1885,Z6512,Z1885,Z1885⟩,⟨Z2908,(R Z7528 u28 28),Z2908,Z2908⟩,(R (R Z4670 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4741 u12 12),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5649 u63 63) u127 127),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1923,Z6602,Z1923,Z1923⟩,⟨(R u121 Z2956 121),(R Z7639 u85 85),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z285,Z4921,Z285,Z285⟩,⟨Z1222,Z5828,Z1222,Z1222⟩,⟨Z2198,Z6809,Z2198,Z2198⟩,Z3357⟩,⟨⟨(R Z543 u107 107),(R (R Z5267 u63 63) u127 127),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1432,Z6048,Z1432,Z1432⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6964,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3756⟩,⟨⟨Z774,(R Z5455 u107 107),Z774,Z774⟩,⟨(R u65 Z1703 65),Z6350,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7296 u80 80),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4303⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4798 u12 12) u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z5739,Z1079,Z1079⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z6716 u80 80),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z3022 57),(R Z7735 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4978 u63 63) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1271 121),(R (R Z5852 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2259 36),(R Z6839 u28 28),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3417⟩,⟨⟨Z621,Z5299,Z621,Z621⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z6120 u74 74),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u121 Z2542 121),(R (R Z7056 u74 74) u85 85),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z3974 u12 12)⟩,⟨⟨(R Z859 u85 85),Z5497,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨(R Z1759 u100 100),Z6400,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2815 126),Z7380,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4446⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4856 u12 12),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R (R Z5767 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z6745 u74 74),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u116 Z3117 116),(R Z7765 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u71 Z333 71),Z5034,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1352,Z5954,Z1352,Z1352⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6866,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3489⟩,⟨⟨Z653,Z5367,Z653,Z653⟩,⟨Z1590,(R Z6194 u28 28),Z1590,Z1590⟩,⟨Z2611,(R (R Z7118 u28 28) u74 74),Z2611,Z2611⟩,(R Z4042 u12 12)⟩,⟨⟨(R u84 Z905 84),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1817 u107 107),(R Z6464 u85 85),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2855,(R Z7464 u80 80),Z2855,Z2855⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R (R Z4882 u12 12) u63 63) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1182,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1182,Z1182⟩,⟨(R u121 Z2128 121),(R Z6779 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),Z7827,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z446,Z5202,Z446,Z446⟩,⟨Z1389,(R Z5992 u28 28),Z1389,Z1389⟩,⟨Z2414,(R Z6900 u74 74),Z2414,Z2414⟩,Z3550⟩,⟨⟨(R u7 Z714 7),Z5401,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1653 u80 80) u94 94),Z6268,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2665,Z7208,Z2665,Z2665⟩,Z4224⟩,⟨⟨(R u84 Z952 84),Z5598,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1895,(R Z6536 u28 28),Z1895,Z1895⟩,⟨(R u116 Z2922 116),(R (R Z7568 u28 28) u85 85),(R u116 Z2922 116),(R u116 Z2922 116)⟩,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4748 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5713,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u40 Z1937 40),Z6630,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2960 121),(R Z7656 u85 85),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z289,Z4933,Z289,Z289⟩,⟨(R u84 Z1226 84),(R (R Z5834 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2209,Z6814,Z2209,Z2209⟩,Z3375⟩,⟨⟨Z582,Z5274,Z582,Z582⟩,⟨Z1436,Z6060,Z1436,Z1436⟩,⟨(R (R Z2503 u80 80) u110 110),(R Z6982 u28 28),(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3823⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R (R Z5472 u63 63) u127 127),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1718,(R Z6362 u28 28),Z1718,Z1718⟩,⟨Z2766,(R Z7303 u80 80),Z2766,Z2766⟩,Z4328⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4816 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5747,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),Z6723,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),(R Z7741 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),Z5002,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1279 121),Z5858,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2287,(R Z6844 u28 28),Z2287,Z2287⟩,Z3427⟩,⟨⟨Z629,(R (R Z5306 u63 63) u127 127),Z629,Z629⟩,⟨Z1554,(R Z6142 u74 74),Z1554,Z1554⟩,⟨(R u121 Z2550 121),(R Z7061 u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩,(R Z3986 u12 12)⟩,⟨⟨Z884,(R (R Z5505 u63 63) u127 127),Z884,Z884⟩,⟨Z1763,(R Z6412 u28 28),Z1763,Z1763⟩,⟨Z2825,(R Z7416 u80 80),Z2825,Z2825⟩,Z4524⟩⟩,⟨⟨⟨Z88,(R Z4863 u12 12),Z88,Z88⟩,⟨(R u7 Z1143 7),Z5775,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2044 40),Z6753,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7775,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5042,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1361,Z5968,Z1361,Z1361⟩,⟨Z2336,(R Z6885 u74 74),Z2336,Z2336⟩,Z3501⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5372 u63 63) u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1603 u127 127),Z6208,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2630,(R (R Z7130 u28 28) u74 74),Z2630,Z2630⟩,Z4058⟩,⟨⟨Z910,(R (R Z5565 u63 63) u127 127),Z910,Z910⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z6484 u85 85),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R Z2873 u127 127),(R Z7491 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z4623⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4889 u12 12),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1204 u20 20),(R Z5803 u107 107),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2151,(R Z6785 u80 80),Z2151,Z2151⟩,Z3320⟩,⟨⟨Z459,Z5209,Z459,Z459⟩,⟨Z1393,Z6002,Z1393,Z1393⟩,⟨Z2429,(R Z6922 u28 28),Z2429,Z2429⟩,Z3613⟩,⟨⟨(R u7 Z722 7),(R (R Z5407 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z6296 u80 80),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u116 Z2697 116),(R Z7249 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z4246⟩,⟨⟨(R u84 Z999 84),Z5613,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1900,(R Z6548 u28 28),Z1900,Z1900⟩,⟨(R u57 Z2941 57),(R Z7590 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4693⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4770 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1032,(R (R (R Z5724 u63 63) u107 107) u127 127),Z1032,Z1032⟩,⟨Z1969,Z6652,Z1969,Z1969⟩,⟨(R u121 Z2964 121),(R Z7690 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z293,Z4948,Z293,Z293⟩,⟨(R u57 Z1239 57),Z5840,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2244 36),(R Z6821 u85 85),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3382⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R Z5278 u107 107),(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨Z1447,Z6074,Z1447,Z1447⟩,⟨(R u57 Z2509 57),(R Z6995 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3866⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,Z6372,Z1729,Z1729⟩,⟨(R Z2771 u85 85),Z7346,(R Z2771 u85 85),(R Z2771 u85 85)⟩,Z4344⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4824 u12 12),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1121,(R (R Z5751 u63 63) u127 127),Z1121,Z1121⟩,⟨(R u7 Z1997 7),(R Z6732 u74 74),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7747 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z325 71),Z5015,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5863,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2293 u100 100) u107 107),Z6849,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,Z3443⟩,⟨⟨Z641,(R (R Z5312 u63 63) u127 127),Z641,Z641⟩,⟨(R Z1577 u63 63),(R Z6168 u74 74),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z7073 u74 74) u80 80),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4010 u12 12)⟩,⟨⟨(R u84 Z892 84),Z5517,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1768 36),Z6424,(R u36 Z1768 36),(R u36 Z1768 36)⟩,⟨Z2831,(R (R Z7445 u28 28) u80 80),Z2831,Z2831⟩,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4869 u12 12) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),Z5779,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z6760,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3201 126),Z7791,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z395 1),Z5047,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1374,Z5976,Z1374,Z1374⟩,⟨(R Z2345 u110 110),(R Z6890 u74 74),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3517⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R (R Z5381 u63 63) u127 127),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,⟨Z1614,(R Z6236 u80 80),Z1614,Z1614⟩,⟨(R (R Z2635 u52 52) u179 179),(R Z7142 u74 74),(R (R Z2635 u52 52) u179 179),(R (R Z2635 u52 52) u179 179)⟩,Z4116⟩,⟨⟨(R Z938 u20 20),Z5577,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 (R u36 Z1836 36) 40),Z6500,(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨Z2878,Z7518,Z2878,Z2878⟩,Z4661⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4894 u12 12),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1210,(R Z5812 u107 107),Z1210,Z1210⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6790 u80 80),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3325⟩,⟨⟨(R Z514 u12 12),Z5222,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1424,Z6014,Z1424,Z1424⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6934 u80 80) u85 85),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3661⟩,⟨⟨(R u71 Z745 71),(R (R Z5416 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1680 u161 161),(R (R Z6310 u28 28) u80 80),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z7254 u28 28),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1908,(R Z6566 u28 28),Z1908,Z1908⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7596 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4731 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1008 84),Z5641,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1920,Z6580,Z1920,Z1920⟩,⟨(R u121 Z2953 121),Z7615,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4901 u12 12),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u84 Z1219 84),(R (R Z5822 u63 63) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6806 u85 85),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3352⟩,⟨⟨Z525,Z5261,Z525,Z525⟩,⟨(R u84 Z1429 84),Z6040,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u40 Z2459 40),(R Z6949 u28 28),(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3691⟩,⟨⟨(R Z754 u80 80),(R (R Z5430 u63 63) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1698 65),(R Z6328 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2732,Z7275,Z2732,Z2732⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4793 u12 12),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1049,Z5736,Z1049,Z1049⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6713 u74 74),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3018,Z7714,Z3018,Z3018⟩⟩,⟨⟨Z298,Z4968,Z298,Z298⟩,⟨(R u121 Z1265 121),(R (R Z5849 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u36 Z2253 36),Z6833,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3390⟩,⟨⟨Z615,Z5294,Z615,Z615⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6108 u74 74),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2535 121),(R (R Z7043 u28 28) u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3947⟩,⟨⟨(R u65 Z845 65),Z5494,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1756,Z6390,Z1756,Z1756⟩,⟨(R u126 Z2809 126),Z7367,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4416⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4849 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1128 u94 94),(R (R (R Z5760 u63 63) u107 107) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2022 71),(R Z6740 u74 74),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u116 Z3106 116),(R Z7755 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5023 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5870 u63 63) u127 127),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2310,Z6859,Z2310,Z2310⟩,Z3471⟩,⟨⟨Z650,Z5363,Z650,Z650⟩,⟨Z1582,Z6184,Z1582,Z1582⟩,⟨(R u116 Z2598 116),(R Z7088 u74 74),(R u116 Z2598 116),(R u116 Z2598 116)⟩,(R Z4028 u12 12)⟩,⟨⟨(R u84 Z902 84),Z5549,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1814 u100 100),(R Z6452 u85 85),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2851 u63 63),(R Z7457 u80 80),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z4877 u12 12),Z141,Z141⟩,⟨(R u71 Z1174 71),(R (R Z5787 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),Z6771,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3303 126),Z7819,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5056 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,Z5986,Z1385,Z1385⟩,⟨Z2403,(R Z6895 u74 74),Z2403,Z2403⟩,Z3546⟩,⟨⟨(R u7 Z707 7),(R (R Z5396 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R Z6256 u28 28),Z1637,Z1637⟩,⟨(R u116 Z2648 116),(R Z7167 u74 74),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z4200⟩,⟨⟨(R u84 Z944 84),(R (R Z5583 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1888,Z6524,Z1888,Z1888⟩,⟨(R u116 Z2909 116),(R Z7530 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4745 u12 12),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5651 u63 63) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1924,Z6604,Z1924,Z1924⟩,⟨(R u121 Z2957 121),(R (R Z7645 u28 28) u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z286,Z4926,Z286,Z286⟩,⟨Z1223,(R (R Z5831 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2204,Z6810,Z2204,Z2204⟩,Z3359⟩,⟨⟨(R Z544 u107 107),Z5269,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1433,Z6050,Z1433,Z1433⟩,⟨Z2486,(R (R Z6972 u28 28) u85 85),Z2486,Z2486⟩,Z3757⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R (R Z5463 u63 63) u127 127),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R u65 Z1704 65),Z6352,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7297 u28 28) u80 80),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4800 u12 12),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,Z5741,Z1082,Z1082⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6718,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z3032 57),(R Z7737 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4983,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R u121 Z1274 121),Z5853,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2280,(R Z6840 u28 28),Z2280,Z2280⟩,Z3422⟩,⟨⟨Z623,Z5301,Z623,Z623⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R Z6124 u74 74) u85 85),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u121 Z2544 121),(R Z7057 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,(R Z3975 u12 12)⟩,⟨⟨Z864,(R (R Z5498 u63 63) u127 127),Z864,Z864⟩,⟨(R Z1760 u100 100),(R Z6404 u85 85),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2816 126),(R (R Z7401 u28 28) u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4453⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4859 u12 12) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),Z5770,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 (R u36 Z2036 36) 40),(R Z6749 u80 80),(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z3120,(R Z7767 u28 28),Z3120,Z3120⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5035 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1355,(R Z5960 u74 74),Z1355,Z1355⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6871,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3491⟩,⟨⟨Z654,Z5369,Z654,Z654⟩,⟨Z1591,(R Z6196 u28 28),Z1591,Z1591⟩,⟨Z2613,(R Z7121 u74 74),Z2613,Z2613⟩,(R Z4044 u12 12)⟩,⟨⟨(R u84 Z906 84),Z5559,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z6468 u85 85),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨Z2863,(R Z7465 u80 80),Z2863,Z2863⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4886 u12 12),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1191,(R Z5796 u107 107),Z1191,Z1191⟩,⟨(R Z2131 u107 107),(R Z6780 u80 80),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R Z3315 u127 127)⟩,⟨⟨Z450,Z5204,Z450,Z450⟩,⟨Z1390,Z5994,Z1390,Z1390⟩,⟨Z2423,Z6910,Z2423,Z2423⟩,Z3609⟩,⟨⟨(R u7 Z716 7),(R (R Z5402 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1654 u94 94),Z6272,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2693 116),(R Z7217 u28 28),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4239⟩,⟨⟨Z969,Z5601,Z969,Z969⟩,⟨Z1897,(R Z6538 u28 28),Z1897,Z1897⟩,⟨(R Z2928 u104 104),(R Z7578 u28 28),(R Z2928 u104 104),(R Z2928 u104 104)⟩,Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4749 u12 12),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5715,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6632,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2961 121),(R Z7659 u85 85),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z290,Z4935,Z290,Z290⟩,⟨Z1228,(R (R Z5836 u63 63) u127 127),Z1228,Z1228⟩,⟨(R Z2210 u171 171),Z6815,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3376⟩,⟨⟨Z592,Z5275,Z592,Z592⟩,⟨(R u84 Z1437 84),(R Z6062 u28 28),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u110 110),Z6988,(R (R (R Z2504 u80 80) u104 104) u110 110),(R (R (R Z2504 u80 80) u104 104) u110 110)⟩,Z3824⟩,⟨⟨(R (R Z784 u8 8) u12 12),(R Z5473 u107 107),(R (R Z784 u8 8) u12 12),(R (R Z784 u8 8) u12 12)⟩,⟨(R u36 Z1723 36),(R Z6364 u28 28),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2767 u85 85),(R Z7322 u28 28),(R Z2767 u85 85),(R Z2767 u85 85)⟩,Z4332⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4817 u12 12) u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5748,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1993 7),Z6724,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3059 121),(R Z7742 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z321 71),Z5008,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1280 121),(R (R Z5859 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6845 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3428⟩,⟨⟨Z631,Z5308,Z631,Z631⟩,⟨Z1555,(R Z6144 u74 74),Z1555,Z1555⟩,⟨(R u121 Z2551 121),(R Z7064 u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩,(R Z3988 u12 12)⟩,⟨⟨(R Z885 u20 20),(R (R Z5507 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1764 u100 100),Z6416,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2826,(R (R Z7427 u80 80) u85 85),Z2826,Z2826⟩,Z4526⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4864 u12 12),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),Z5776,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 (R u36 Z2047 36) 40),(R Z6754 u28 28),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u126 Z3195 126),Z7778,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z387,Z5043,Z387,Z387⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z5970 u80 80),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2339,(R (R Z6886 u74 74) u80 80),Z2339,Z2339⟩,Z3503⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5377,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1604 u127 127),Z6212,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2631,(R (R Z7133 u28 28) u74 74),Z2631,Z2631⟩,Z4064⟩,⟨⟨Z915,(R (R Z5571 u63 63) u127 127),Z915,Z915⟩,⟨(R u36 Z1827 36),(R Z6492 u85 85),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R Z2875 u127 127),(R (R Z7502 u28 28) u85 85),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z4636⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4891 u12 12),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1205 u8 8) u20 20),(R Z5805 u107 107),(R (R Z1205 u8 8) u20 20),(R (R Z1205 u8 8) u20 20)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6786 u80 80),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3321⟩,⟨⟨(R Z461 u12 12),Z5214,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1421,Z6004,Z1421,Z1421⟩,⟨Z2431,Z6923,Z2431,Z2431⟩,Z3642⟩,⟨⟨(R u7 Z723 7),(R (R Z5411 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1659,(R Z6300 u80 80),Z1659,Z1659⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7250 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4248⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5615,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1902,(R Z6554 u28 28),Z1902,Z1902⟩,⟨(R u57 Z2945 57),(R Z7591 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4774 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,Z5730,Z1038,Z1038⟩,⟨(R (R Z1971 u104 104) u110 110),Z6664,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7693 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z294,Z4950,Z294,Z294⟩,⟨(R u57 Z1242 57),Z5841,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2245,(R Z6822 u85 85),Z2245,Z2245⟩,Z3384⟩,⟨⟨(R Z597 u80 80),(R Z5281 u107 107),(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1461,Z6076,Z1461,Z1461⟩,⟨(R u57 Z2512 57),(R Z6997 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3868⟩,⟨⟨(R u1 Z823 1),Z5484,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1743,Z6374,Z1743,Z1743⟩,⟨(R u126 Z2800 126),(R Z7353 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z4356⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4825 u12 12) u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1123 u85 85) u94 94),(R (R Z5752 u63 63) u127 127),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u71 Z2016 71),(R (R Z6733 u74 74) u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7748 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z326 71),Z5017,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5864,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2294 u100 100),Z6852,(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3445⟩,⟨⟨Z644,Z5325,Z644,Z644⟩,⟨(R Z1578 u63 63),Z6172,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z7075 u74 74) u80 80),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4011 u12 12)⟩,⟨⟨(R u84 Z894 84),(R (R Z5520 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1770 36),Z6428,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2832,(R (R Z7446 u28 28) u80 80),Z2832,Z2832⟩,(R Z4556 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4870 u12 12) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),Z5780,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z6761,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),Z7793,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z398 1),Z5052,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,Z5978,Z1378,Z1378⟩,⟨(R Z2346 u110 110),(R (R Z6891 u28 28) u74 74),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3519⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R Z5386 u107 107),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6240,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2642 116),(R Z7145 u74 74),(R u116 Z2642 116),(R u116 Z2642 116)⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R Z940 u20 20),Z5578,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1871,Z6502,Z1871,Z1871⟩,⟨(R u40 Z2888 40),(R Z7523 u28 28),(R u40 Z2888 40),(R u40 Z2888 40)⟩,Z4662⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4896 u12 12),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1212,(R (R (R Z5813 u63 63) u107 107) u127 127),Z1212,Z1212⟩,⟨Z2164,(R Z6792 u80 80),Z2164,Z2164⟩,Z3326⟩,⟨⟨(R Z515 u12 12),Z5227,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 Z1425 84),Z6018,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2451 u127 127),(R (R Z6936 u28 28) u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3663⟩,⟨⟨(R u71 Z746 71),(R (R Z5417 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R (R Z6312 u28 28) u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z7256 u28 28),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z4256⟩,⟨⟨(R u84 Z1004 84),Z5625,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1909,(R Z6568 u28 28),Z1909,Z1909⟩,⟨(R u121 Z2949 121),Z7597,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4732 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5642 u63 63) u127 127),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1921,Z6592,Z1921,Z1921⟩,⟨(R u121 Z2954 121),(R (R Z7633 u28 28) u85 85),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z269 u8 8),(R (R (R Z4902 u12 12) u63 63) u127 127),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u84 Z1220 84),Z5824,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2194,Z6807,Z2194,Z2194⟩,Z3353⟩,⟨⟨Z540,Z5264,Z540,Z540⟩,⟨Z1430,(R Z6044 u80 80),Z1430,Z1430⟩,⟨(R u40 Z2463 40),Z6955,(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3696⟩,⟨⟨Z761,(R (R Z5442 u63 63) u127 127),Z761,Z761⟩,⟨(R u65 Z1700 65),(R Z6340 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2735,(R Z7293 u80 80),Z2735,Z2735⟩,Z4291⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4794 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R (R Z5737 u63 63) u127 127),Z1076,Z1076⟩,⟨Z1977,Z6714,Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R Z7733 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4971,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1268 121),Z5850,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2254,Z6835,Z2254,Z2254⟩,Z3413⟩,⟨⟨Z618,Z5296,Z618,Z618⟩,⟨Z1485,(R (R Z6112 u74 74) u80 80),Z1485,Z1485⟩,⟨(R u121 Z2538 121),(R Z7046 u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3955⟩,⟨⟨(R u65 Z847 65),Z5495,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1757,Z6392,Z1757,Z1757⟩,⟨(R u126 Z2812 126),Z7370,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4852 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,Z5763,Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R Z6741 u74 74),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 Z3114 116),(R Z7758 u28 28),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5025 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5871 u63 63) u127 127),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2313,Z6860,Z2313,Z2313⟩,Z3472⟩,⟨⟨Z651,(R Z5364 u107 107),Z651,Z651⟩,⟨Z1584,(R Z6188 u85 85),Z1584,Z1584⟩,⟨(R u116 Z2599 116),(R (R Z7097 u28 28) u74 74),(R u116 Z2599 116),(R u116 Z2599 116)⟩,(R Z4036 u12 12)⟩,⟨⟨(R u84 Z903 84),(R (R Z5550 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z6456 u28 28) u85 85),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2852,(R Z7458 u80 80),Z2852,Z2852⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R Z4878 u12 12),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u71 Z1175 71),(R (R Z5788 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),Z6772,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3304 126),Z7820,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z431 65),Z5197,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,Z5988,Z1386,Z1386⟩,⟨Z2405,(R Z6897 u74 74),Z2405,Z2405⟩,Z3547⟩,⟨⟨(R u7 Z710 7),Z5397,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1639,Z6260,Z1639,Z1639⟩,⟨(R u116 Z2649 116),Z7181,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4211⟩,⟨⟨(R u84 Z945 84),(R (R Z5585 u63 63) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1893,Z6532,Z1893,Z1893⟩,⟨(R u116 Z2911 116),Z7531,(R u116 Z2911 116),(R u116 Z2911 116)⟩,Z4679⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4746 u12 12),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1013 84),(R (R Z5652 u63 63) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u40 Z1925 40),Z6620,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2958 121),(R (R Z7648 u28 28) u85 85),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z287,Z4927,Z287,Z287⟩,⟨Z1224,Z5832,Z1224,Z1224⟩,⟨Z2207,Z6811,Z2207,Z2207⟩,Z3372⟩,⟨⟨(R Z545 u107 107),Z5271,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1434 84),Z6052,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6975 u85 85),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3820⟩,⟨⟨(R (R Z780 u8 8) u12 12),Z5467,(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1706,(R Z6356 u85 85),Z1706,Z1706⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7298 u80 80),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4812 u12 12) u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,(R (R Z5742 u63 63) u127 127),Z1088,Z1088⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6720,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z3033 57),(R Z7738 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4989,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1276 121),Z5854,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2281,(R Z6841 u28 28),Z2281,Z2281⟩,Z3424⟩,⟨⟨Z625,(R (R Z5302 u63 63) u127 127),Z625,Z625⟩,⟨(R Z1499 u85 85),(R Z6128 u74 74),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2547 121),(R (R Z7058 u28 28) u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z3976 u12 12)⟩,⟨⟨Z873,(R (R Z5502 u63 63) u127 127),Z873,Z873⟩,⟨(R Z1761 u100 100),Z6408,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2818 126),(R Z7404 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4861 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),Z5772,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 (R u36 Z2041 36) 40),Z6750,(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7769,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z5038,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,Z5962,Z1358,Z1358⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6878,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3498⟩,⟨⟨Z657,Z5370,Z657,Z657⟩,⟨(R Z1601 u127 127),Z6200,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2625,(R (R Z7128 u28 28) u74 74),Z2625,Z2625⟩,(R (R (R Z4046 u12 12) u63 63) u127 127)⟩,⟨⟨Z907,Z5562,Z907,Z907⟩,⟨(R u36 Z1822 36),(R Z6472 u85 85),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2864,(R Z7470 u80 80),Z2864,Z2864⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4887 u12 12),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1197,(R Z5798 u107 107),Z1197,Z1197⟩,⟨Z2136,(R Z6782 u80 80),Z2136,Z2136⟩,Z3318⟩,⟨⟨Z457,Z5206,Z457,Z457⟩,⟨Z1391,Z5996,Z1391,Z1391⟩,⟨(R Z2425 u63 63),Z6918,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3610⟩,⟨⟨(R u7 Z719 7),Z5404,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6284,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u116 Z2694 116),Z7220,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4240⟩,⟨⟨(R u84 Z997 84),Z5606,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1898,(R Z6542 u28 28),Z1898,Z1898⟩,⟨(R u57 Z2939 57),(R Z7588 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4691 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4750 u12 12) u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1017 84),(R (R Z5716 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1957,Z6638,Z1957,Z1957⟩,⟨(R u121 Z2962 121),(R Z7667 u85 85),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z291,(R (R Z4936 u63 63) u127 127),Z291,Z291⟩,⟨Z1232,(R (R Z5837 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2242,Z6817,Z2242,Z2242⟩,Z3378⟩,⟨⟨(R (R Z593 u74 74) u80 80),(R (R Z5276 u63 63) u127 127),(R (R Z593 u74 74) u80 80),(R (R Z593 u74 74) u80 80)⟩,⟨(R u84 Z1438 84),(R Z6064 u28 28),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u110 110),(R Z6993 u28 28),(R (R (R Z2506 u80 80) u104 104) u110 110),(R (R (R Z2506 u80 80) u104 104) u110 110)⟩,Z3825⟩,⟨⟨Z811,(R Z5474 u107 107),Z811,Z811⟩,⟨(R u36 Z1724 36),Z6368,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2769 u85 85),Z7325,(R Z2769 u85 85),(R Z2769 u85 85)⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4819 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R (R Z5749 u63 63) u127 127),Z1114,Z1114⟩,⟨(R u7 Z1995 7),Z6728,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7744 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z5010,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1282,(R (R Z5861 u63 63) u127 127),Z1282,Z1282⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z6847 u28 28),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,Z3430⟩,⟨⟨Z632,(R (R Z5309 u63 63) u127 127),Z632,Z632⟩,⟨Z1556,(R Z6148 u74 74),Z1556,Z1556⟩,⟨Z2556,(R (R (R Z7070 u74 74) u80 80) u85 85),Z2556,Z2556⟩,(R Z3996 u12 12)⟩,⟨⟨(R Z887 u20 20),(R (R Z5508 u63 63) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1765,Z6418,Z1765,Z1765⟩,⟨Z2828,(R (R Z7434 u28 28) u80 80),Z2828,Z2828⟩,Z4539⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4866 u12 12),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z5777,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 (R Z2054 u8 8) 40),Z6756,(R u40 (R Z2054 u8 8) 40),(R u40 (R Z2054 u8 8) 40)⟩,⟨(R u126 Z3197 126),Z7781,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z389 1),Z5045,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R Z5972 u80 80),Z1372,Z1372⟩,⟨(R Z2342 u110 110),(R Z6888 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3505⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5378,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1605 u127 127),Z6224,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2632,(R (R Z7134 u28 28) u74 74),Z2632,Z2632⟩,Z4082⟩,⟨⟨Z917,Z5575,Z917,Z917⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z6494 u28 28),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R Z2876 u127 127),(R Z7508 u85 85),(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4647 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4892 u12 12),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1207 u8 8) u20 20),(R (R (R Z5806 u63 63) u107 107) u127 127),(R (R Z1207 u8 8) u20 20),(R (R Z1207 u8 8) u20 20)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6787 u80 80),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3322⟩,⟨⟨(R Z462 u12 12),Z5220,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u84 Z1422 84),Z6006,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6925,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3645⟩,⟨⟨(R u7 Z725 7),Z5413,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R (R Z6304 u80 80) u85 85),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7251 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨(R u84 Z1001 84),(R (R Z5616 u63 63) u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1903,(R Z6558 u28 28),Z1903,Z1903⟩,⟨(R u57 Z2946 57),(R Z7593 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4709⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4775 u12 12) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,(R (R Z5731 u63 63) u127 127),Z1044,Z1044⟩,⟨(R (R Z1972 u104 104) u110 110),Z6672,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7694 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z295,(R (R Z4951 u63 63) u127 127),Z295,Z295⟩,⟨(R u57 Z1244 57),(R (R Z5842 u63 63) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u36 Z2247 36),(R Z6826 u85 85),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3385⟩,⟨⟨(R (R Z598 u74 74) u80 80),(R (R (R Z5284 u63 63) u107 107) u127 127),(R (R Z598 u74 74) u80 80),(R (R Z598 u74 74) u80 80)⟩,⟨Z1464,Z6092,Z1464,Z1464⟩,⟨(R u57 Z2515 57),Z7001,(R u57 Z2515 57),(R u57 Z2515 57)⟩,(R Z3895 u12 12)⟩,⟨⟨(R u1 Z825 1),(R (R Z5487 u63 63) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1744,Z6376,Z1744,Z1744⟩,⟨(R u126 Z2803 126),(R Z7354 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z4380⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4828 u12 12),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1124 u85 85) u94 94),(R Z5754 u107 107),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u71 Z2018 71),(R Z6735 u74 74),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7750 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z327 71),Z5019,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5865 u63 63) u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2295,Z6853,Z2295,Z2295⟩,Z3447⟩,⟨⟨Z646,(R (R Z5326 u63 63) u127 127),Z646,Z646⟩,⟨(R Z1579 u63 63),(R Z6176 u80 80),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7078 u74 74) u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4014 u12 12) u107 107)⟩,⟨⟨Z897,Z5532,Z897,Z897⟩,⟨(R u36 Z1773 36),Z6440,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2837,(R (R Z7449 u28 28) u80 80),Z2837,Z2837⟩,Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4871 u12 12) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5782 u63 63) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z6763,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7799,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5053 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,Z5980,Z1379,Z1379⟩,⟨Z2347,(R Z6892 u74 74),Z2347,Z2347⟩,Z3521⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R Z5388 u107 107),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6244,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2645 116),(R Z7152 u74 74),(R u116 Z2645 116),(R u116 Z2645 116)⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R Z941 u20 20),(R (R Z5580 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1879,Z6506,Z1879,Z1879⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7524 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,Z4666⟩⟩,⟨⟨⟨Z247,(R (R (R Z4897 u12 12) u63 63) u127 127),Z247,Z247⟩,⟨(R u84 Z1213 84),(R Z5814 u107 107),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2183 u110 110),(R Z6796 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3327⟩,⟨⟨(R Z518 u12 12),Z5233,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1426,Z6020,Z1426,Z1426⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6937 u80 80),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3670⟩,⟨⟨(R u71 Z748 71),Z5418,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R Z6316 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7265,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z4262⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z5628,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1911,Z6572,Z1911,Z1911⟩,⟨(R u121 Z2950 121),Z7605,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4727 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4734 u12 12),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z1010 84),(R (R Z5646 u63 63) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1922,Z6600,Z1922,Z1922⟩,⟨(R u121 Z2955 121),(R Z7636 u85 85),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z270 u8 8),(R (R (R Z4903 u12 12) u63 63) u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u84 Z1221 84),(R (R Z5827 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2196,(R Z6808 u28 28),Z2196,Z2196⟩,Z3355⟩,⟨⟨(R Z541 u107 107),Z5265,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u84 Z1431 84),Z6046,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u40 Z2472 40),(R Z6961 u28 28),(R u40 Z2472 40),(R u40 Z2472 40)⟩,Z3754⟩,⟨⟨Z768,Z5454,Z768,Z768⟩,⟨(R u65 Z1701 65),(R Z6348 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2738,(R (R Z7295 u80 80) u85 85),Z2738,Z2738⟩,Z4299⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4797 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,Z5738,Z1077,Z1077⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6715,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z3021 57),(R Z7734 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4977,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1270 121),(R (R Z5851 u63 63) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u36 Z2256 36),Z6836,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3415⟩,⟨⟨Z620,(R (R Z5297 u63 63) u127 127),Z620,Z620⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z6116 u74 74),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u121 Z2541 121),(R Z7054 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R Z3971 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),Z5496,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z6398,Z1758,Z1758⟩,⟨(R u126 Z2813 126),Z7377,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4430⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4853 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1132 7),Z5765,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2024 u104 104),(R Z6742 u74 74),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u116 Z3115 116),(R Z7763 u28 28),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,(R (R Z5872 u63 63) u127 127),Z1341,Z1341⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6865,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3475⟩,⟨⟨Z652,Z5366,Z652,Z652⟩,⟨Z1585,Z6192,Z1585,Z1585⟩,⟨(R u116 Z2602 116),(R Z7100 u74 74),(R u116 Z2602 116),(R u116 Z2602 116)⟩,(R Z4038 u12 12)⟩,⟨⟨(R u84 Z904 84),(R Z5552 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6460 u85 85),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2854,(R Z7461 u80 80),Z2854,Z2854⟩,(R Z4610 u107 107)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4881 u12 12),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1177 u85 85),(R Z5794 u107 107),(R Z1177 u85 85),(R Z1177 u85 85)⟩,⟨(R u121 Z2126 121),Z6776,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3305 126),Z7822,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z436 u74 74),Z5198,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1388,(R Z5990 u28 28),Z1388,Z1388⟩,⟨Z2412,(R Z6898 u74 74),Z2412,Z2412⟩,Z3548⟩,⟨⟨(R u7 Z713 7),Z5399,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1641,Z6264,Z1641,Z1641⟩,⟨Z2658,(R Z7195 u80 80),Z2658,Z2658⟩,(R Z4220 u107 107)⟩,⟨⟨(R u84 Z948 84),(R (R Z5586 u63 63) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1894,(R Z6534 u28 28),Z1894,Z1894⟩,⟨Z2913,Z7548,Z2913,Z2913⟩,Z4683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4747 u12 12),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5712,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u40 Z1928 40),Z6628,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2959 121),(R Z7652 u85 85),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z288,Z4931,Z288,Z288⟩,⟨(R u84 Z1225 84),Z5833,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2208,Z6812,Z2208,Z2208⟩,Z3373⟩,⟨⟨Z581,Z5273,Z581,Z581⟩,⟨(R u84 Z1435 84),(R Z6056 u85 85),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u110 110),(R Z6978 u85 85),(R (R (R Z2502 u80 80) u104 104) u110 110),(R (R (R Z2502 u80 80) u104 104) u110 110)⟩,Z3821⟩,⟨⟨(R Z782 u8 8),Z5469,(R Z782 u8 8),(R Z782 u8 8)⟩,⟨Z1712,Z6360,Z1712,Z1712⟩,⟨Z2746,(R Z7300 u80 80),Z2746,Z2746⟩,Z4316⟩⟩,⟨⟨⟨Z35,(R Z4815 u12 12),Z35,Z35⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5746 u63 63) u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),(R Z6721 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3034 57),(R Z7740 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4990 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1277 121),(R (R Z5856 u63 63) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2284,(R Z6842 u28 28),Z2284,Z2284⟩,Z3425⟩,⟨⟨Z628,Z5303,Z628,Z628⟩,⟨Z1553,(R Z6136 u74 74),Z1553,Z1553⟩,⟨(R u121 Z2548 121),(R Z7059 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z3984 u12 12)⟩,⟨⟨Z882,Z5504,Z882,Z882⟩,⟨(R Z1762 u100 100),(R Z6410 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2821,(R (R Z7413 u28 28) u80 80),Z2821,Z2821⟩,(R Z4518 u107 107)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4862 u12 12),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u7 Z1141 7),(R (R Z5773 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 (R u36 Z2042 36) 40),Z6751,(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7772,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5041 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1359,Z5964,Z1359,Z1359⟩,⟨Z2334,Z6882,Z2334,Z2334⟩,Z3500⟩,⟨⟨Z663,Z5371,Z663,Z663⟩,⟨(R Z1602 u127 127),Z6204,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2626,(R (R Z7129 u28 28) u74 74),Z2626,Z2626⟩,(R (R (R Z4048 u12 12) u63 63) u127 127)⟩,⟨⟨Z909,Z5563,Z909,Z909⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z6480 u85 85),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R Z2872 u127 127),(R Z7471 u80 80),(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R (R (R Z4620 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4888 u12 12) u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1203 u8 8) u20 20),(R (R (R Z5801 u63 63) u107 107) u127 127),(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,⟨Z2145,(R (R Z6783 u28 28) u80 80),Z2145,Z2145⟩,Z3319⟩,⟨⟨Z458,(R (R Z5207 u63 63) u127 127),Z458,Z458⟩,⟨Z1392,Z5998,Z1392,Z1392⟩,⟨(R Z2426 u63 63),(R Z6920 u85 85),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3611⟩,⟨⟨(R u7 Z720 7),Z5406,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1656 u80 80) u94 94),Z6292,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7241,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4243⟩,⟨⟨(R u84 Z998 84),Z5611,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1899,(R Z6544 u28 28),Z1899,Z1899⟩,⟨(R u57 Z2940 57),(R Z7589 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4692 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4768 u12 12),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,(R Z5723 u107 107),Z1027,Z1027⟩,⟨Z1960,Z6644,Z1960,Z1960⟩,⟨(R u121 Z2963 121),(R Z7672 u85 85),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z292,Z4941,Z292,Z292⟩,⟨Z1235,Z5839,Z1235,Z1235⟩,⟨Z2243,(R (R Z6819 u28 28) u85 85),Z2243,Z2243⟩,Z3380⟩,⟨⟨(R (R Z594 u74 74) u80 80),(R Z5277 u107 107),(R (R Z594 u74 74) u80 80),(R (R Z594 u74 74) u80 80)⟩,⟨(R u84 Z1440 84),Z6068,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2507,(R Z6994 u28 28),Z2507,Z2507⟩,Z3854⟩,⟨⟨(R u1 Z814 1),(R Z5475 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1726 36),Z6370,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2770 u85 85),(R (R Z7333 u28 28) u85 85),(R Z2770 u85 85),(R Z2770 u85 85)⟩,Z4340⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4823 u12 12),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1118,Z5750,Z1118,Z1118⟩,⟨(R u7 Z1996 7),(R Z6731 u74 74),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,(R Z7745 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5011 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1288,(R (R Z5862 u63 63) u127 127),Z1288,Z1288⟩,⟨(R (R Z2292 u100 100) u107 107),Z6848,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3441⟩,⟨⟨Z635,(R (R Z5311 u63 63) u127 127),Z635,Z635⟩,⟨Z1574,(R Z6160 u74 74),Z1574,Z1574⟩,⟨Z2560,(R (R (R Z7072 u28 28) u74 74) u80 80),Z2560,Z2560⟩,(R Z4006 u12 12)⟩,⟨⟨(R u84 Z891 84),Z5513,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1767 36),Z6422,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2829,(R Z7437 u80 80),Z2829,Z2829⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4867 u12 12) u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5778 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6757,Z2083,Z2083⟩,⟨(R u126 Z3200 126),Z7783,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5046 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,Z5974,Z1373,Z1373⟩,⟨(R Z2344 u110 110),(R (R Z6889 u74 74) u85 85),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3506⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5379,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1606,Z6232,Z1606,Z1606⟩,⟨(R (R Z2634 u52 52) u179 179),(R (R Z7136 u28 28) u74 74),(R (R Z2634 u52 52) u179 179),(R (R Z2634 u52 52) u179 179)⟩,Z4094⟩,⟨⟨Z928,(R (R Z5576 u63 63) u127 127),Z928,Z928⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z6496 u28 28),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R Z2877 u127 127),(R Z7512 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4893 u12 12) u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1209 84),(R (R (R Z5810 u63 63) u107 107) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6789 u80 80),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3324⟩,⟨⟨Z493,(R (R Z5221 u63 63) u127 127),Z493,Z493⟩,⟨Z1423,Z6008,Z1423,Z1423⟩,⟨(R Z2449 u107 107),Z6928,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3651⟩,⟨⟨(R u71 Z742 71),(R (R Z5414 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),(R Z6308 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7253 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u84 Z1002 84),(R Z5618 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1905,(R Z6560 u28 28),Z1905,Z1905⟩,⟨(R u57 Z2947 57),(R Z7594 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4711⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4782 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,Z5732,Z1046,Z1046⟩,⟨(R (R Z1974 u104 104) u110 110),Z6692,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7696 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z296,Z4958,Z296,Z296⟩,⟨(R u57 Z1245 57),(R (R Z5846 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2248,(R Z6829 u28 28),Z2248,Z2248⟩,Z3386⟩,⟨⟨Z599,Z5288,Z599,Z599⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6100,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),Z7006,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3931⟩,⟨⟨(R u1 Z827 1),Z5491,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1746,Z6380,Z1746,Z1746⟩,⟨(R u126 Z2806 126),(R Z7355 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z4392⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4835 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1126 u85 85) u94 94),(R Z5757 u107 107),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u71 Z2019 71),(R Z6737 u74 74),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7751 u28 28),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5020 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1336 u94 94),(R (R Z5867 u63 63) u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2306,Z6855,Z2306,Z2306⟩,Z3469⟩,⟨⟨Z647,Z5350,Z647,Z647⟩,⟨Z1580,Z6178,Z1580,Z1580⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z7079 u74 74) u80 80),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,(R Z4019 u12 12)⟩,⟨⟨Z899,Z5534,Z899,Z899⟩,⟨Z1791,Z6446,Z1791,Z1791⟩,⟨Z2848,(R (R Z7450 u28 28) u80 80),Z2848,Z2848⟩,Z4574⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4874 u12 12) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),Z5784,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2097 57),(R Z6764 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3301 126),Z7800,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z427 65),Z5054,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,(R Z5982 u85 85),Z1381,Z1381⟩,⟨Z2401,(R Z6893 u74 74),Z2401,Z2401⟩,Z3524⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R Z5389 u63 63) u107 107) u127 127),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6248 u85 85),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u116 Z2646 116),(R Z7154 u74 74),(R u116 Z2646 116),(R u116 Z2646 116)⟩,(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R Z942 u20 20),Z5581,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1883,Z6508,Z1883,Z1883⟩,⟨(R u116 Z2905 116),(R Z7527 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R (R Z4669 u63 63) u127 127)⟩⟩,⟨⟨⟨Z265,(R Z4899 u12 12),Z265,Z265⟩,⟨(R u84 Z1215 84),(R (R (R Z5815 u63 63) u107 107) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2185 u74 74) u110 110),Z6798,(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3328⟩,⟨⟨Z519,(R (R Z5234 u63 63) u127 127),Z519,Z519⟩,⟨Z1427,Z6026,Z1427,Z1427⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6939 u80 80),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3689⟩,⟨⟨(R u71 Z749 71),Z5423,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z6322 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2719,Z7272,Z2719,Z2719⟩,Z4271⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5631 u63 63) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1914,Z6574,Z1914,Z1914⟩,⟨(R u121 Z2951 121),Z7608,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4729 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28763 ok28763)
