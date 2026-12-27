import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s37286 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342687) (lf 127556101013566) (lf 57349)) (node (lf 123708011454621) (lf 1117019159478976523) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369543813) (lf 8634058116775067467840) (lf 15369543813) (lf 15369543813)) (node (lf 135805726941351) (lf 7674566187574735667212) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1138699) (lf 837755296490422283) (lf 1138699) (lf 1138699)) (node (lf 15772016811) (lf 8412697168098940895260) (lf 15772016811) (lf 15772016811)) (node (lf 42336231399437) (lf 1117015860944044118) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007715) (lf 747678907909849108) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 1035927978913873974) (lf 1204243) (lf 1204243)) (node (lf 12282388627) (lf 1026940568519524392) (lf 12282388627) (lf 12282388627)) (node (lf 52232641372183) (lf 5682272789415183171592) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 882787996242837526) (lf 3383707) (lf 3383707))) (node (node (lf 8043618171440365453450) (lf 9060401228) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356244535) (lf 864793388137316410) (lf 35738356244535) (lf 35738356244535)) (node (lf 12986944728738600517712) (lf 1044931879700398088) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 8191102056431446442020) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1597575) (lf 3457383) (lf 7674737351848366751806) (lf 1597575)) (node (lf 11476967587) (lf 7084369465202851627036) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 981894675970048072) (lf 1646665) (lf 1646665)) (node (lf 136355080093896) (lf 127555697999884) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10537279629) (lf 1116978477548142603) (lf 10537279629) (lf 10537279629)) (node (lf 12684927117) (lf 100060658843688) (lf 12684927117) (lf 12684927117)) (node (lf 7449731143) (lf 9150639022727563657306) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 936830092259754004) (lf 8121147479) (lf 8121147479))) (node (node (lf 1946329107) (lf 102263641784378) (lf 1946329107) (lf 1946329107)) (node (lf 101717107957927) (lf 837769591349788726) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987498056) (lf 5903651732698609958920) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3211543) (lf 7453250302382673575962) (lf 3211543) (lf 3211543))) (node (node (lf 86322065875085) (lf 136348770959436) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325103) (lf 1008908577555447866) (lf 12819325103) (lf 12819325103)) (node (lf 6913024067) (lf 1044942874816839688) (lf 6913024067) (lf 6913024067)) (node (lf 3408193) (lf 891802892078989348) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2483200005) (lf 3506545) (lf 1071965570348023878) (lf 2483200005)) (node (lf 15369281669) (lf 8633913981795782049820) (lf 15369281669) (lf 15369281669)) (node (lf 110514274869385) (lf 9150611991234194735176) (lf 110514274869385) (lf 110514274869385)) (node (lf 1071986469458690250) (lf 6124994653782087483412) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1302667) (lf 5771689995) (lf 1302667) (lf 1302667)) (node (lf 4228243495) (lf 1053944574500093992) (lf 4228243495) (lf 4228243495)) (node (lf 6510223433) (lf 936831194120192022) (lf 6510223433) (lf 6510223433)) (node (lf 136905775456441) (lf 8781370837496880168982) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 100066162565254) (lf 1116994971229945914) (lf 100066162565254) (lf 100066162565254)) (node (lf 9076653868811560468630) (lf 900819986804178998) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122060489244826) (lf 7674566185375712411656) (lf 122060489244826) (lf 122060489244826)) (node (lf 3490077) (lf 7674593220167616217120) (lf 3490077) (lf 3490077))) (node (node (lf 4228112411) (lf 1008926169741606923) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 8486511182484352008250) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603336999258325028) (lf 5903624713299868942348) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457353) (lf 891813892429758502) (lf 3457353) (lf 3457353)))) (node (node (node (lf 581639) (lf 3375485) (lf 581639) (lf 581639)) (node (lf 8486322024707295297670) (lf 8486403079600620503068) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 1053965465221333068) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943823) (lf 828750302298767380) (lf 16040943823) (lf 16040943823))) (node (node (lf 3288473609) (lf 837769590141796363) (lf 3288473609) (lf 3288473609)) (node (lf 3288719401) (lf 1053952271081603112) (lf 3288719401) (lf 3288719401)) (node (lf 1728707) (lf 5534689829625983565832) (lf 1728707) (lf 1728707)) (node (lf 16510730430) (lf 7305703369191469744150) (lf 16510730430) (lf 16510730430))) (node (node (lf 50031738724379) (lf 1026926274868150283) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 1053942375477067830) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913148743045081579550) (lf 7231871349203642138632) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3457321) (lf 127555698163744) (lf 3457321) (lf 3457321))) (node (node (lf 4362346527) (lf 1035951066443415563) (lf 4362346527) (lf 4362346527)) (node (lf 14161600707) (lf 9150485886046581620800) (lf 14161600707) (lf 14161600707)) (node (lf 61029808136231) (lf 828744804203675660) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359063) (lf 1071984265803972646) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 286731) (lf 3490145) (lf 108863999901766) (lf 286731)) (node (lf 1008911880453079196) (lf 819740897712603164) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 56629748359235) (lf 8634085138372831739968) (lf 56629748359235) (lf 56629748359235)) (node (lf 8781695141208057757862) (lf 1044925282898968588) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 614411) (lf 85767007469579) (lf 614411) (lf 614411)) (node (lf 129205167022243) (lf 8412724189696705167388) (lf 129205167022243) (lf 129205167022243)) (node (lf 12249052440094493458444) (lf 1053968763756265558) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 811059) (lf 7674638249566820237332) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 1053942377691824182) (lf 10134659219) (lf 10134659219)) (node (lf 20669939748) (lf 1026943867054456872) (lf 20669939748) (lf 20669939748)) (node (lf 103367511405016791359471638) (lf 6272568599774962565128) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178765) (lf 909809594007109654) (lf 3178765) (lf 3178765))) (node (node (lf 18143888236557) (lf 123151745384455) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893935570974) (lf 8412580091001303466042) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 12986944727638820388896) (lf 909828288926007304) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359035) (lf 7305703376888051138596) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3457387) (lf 7674737355146901635140) (lf 1335443)) (node (lf 12013854883) (lf 8264961085922410414108) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 1053952271081717832) (lf 48933703852103) (lf 48933703852103)) (node (lf 58830516477995) (lf 7674737324360576057356) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 385041) (lf 100059182333963) (lf 385041) (lf 385041)) (node (lf 1062946280492531852) (lf 1026920777309929512) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14966989007) (lf 9150621011627589025888) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 127553281654804) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 981886979388424203) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 8412553067204515938358) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 7305604282303086018568) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408153) (lf 101165405241370) (lf 3408153) (lf 3408153))) (node (node (lf 103914654638221) (lf 123154362794070) (lf 103914654638221) (lf 103914654638221)) (node (lf 7084410014100092207262) (lf 1116994970222952506) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789635) (lf 1044943974328483848) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 999889283538681892) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074084997) (lf 3424627) (lf 127557308186704) (lf 11074084997)) (node (lf 56628540137507) (lf 864776896133988380) (lf 56628540137507) (lf 56628540137507)) (node (lf 114912455598217) (lf 123151745466444) (lf 114912455598217) (lf 114912455598217)) (node (lf 1071985919098699946) (lf 7010438369321756573716) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1433735) (lf 125353386082344) (lf 1433735) (lf 1433735)) (node (lf 11879702695) (lf 105558888153128) (lf 11879702695) (lf 11879702695)) (node (lf 123159329751240) (lf 101165808181280) (lf 123159329751240) (lf 123159329751240)) (node (lf 1007723) (lf 738672808166719510) (lf 1007723) (lf 1007723))) (node (node (lf 5972877333) (lf 900825487650652224) (lf 5972877333) (lf 5972877333)) (node (lf 136352328261814) (lf 8486403093894271664182) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321755) (lf 6125057697579801018376) (lf 6510321755) (lf 6510321755)) (node (lf 3277089) (lf 7453250305681208459296) (lf 3277089) (lf 3277089))) (node (node (lf 6375858207) (lf 1035947770123173978) (lf 6375858207) (lf 6375858207)) (node (lf 869299194036617376) (lf 8634103149472806371386) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 125909316706469) (lf 6493920523659648335884) (lf 125909316706469) (lf 125909316706469)) (node (lf 3260747) (lf 999900283486847014) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1630343) (lf 3473789) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 981870486714155036) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410416439491) (lf 1117018059967332428) (lf 120410416439491) (lf 120410416439491)) (node (lf 1076488969238724782) (lf 720657310145576980) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5436219409) (lf 900819990092513334) (lf 5436219409) (lf 5436219409)) (node (lf 4362477585) (lf 123151745384488) (lf 4362477585) (lf 4362477585)) (node (lf 14161584277) (lf 6124985639985762959368) (lf 14161584277) (lf 14161584277)) (node (lf 3162371) (lf 8781442895090918227990) (lf 3162371) (lf 3162371))) (node (node (lf 85232590957989897410068490) (lf 1116998269764829248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844221098) (lf 8634058111277509328950) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 15101321423) (lf 747672310840082440) (lf 15101321423) (lf 15101321423)) (node (lf 3244331) (lf 891800693055733792) (lf 3244331) (lf 3244331))) (node (node (lf 6509830173) (lf 1117015860944044043) (lf 6509830173) (lf 6509830173)) (node (lf 8338874188302428700867) (lf 1026926274868248640) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407277777123) (lf 1044917586317459468) (lf 131407277777123) (lf 131407277777123)) (node (lf 3490135) (lf 127554758049834) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391845) (lf 127556906319946) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 85767007567900) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 9150620994035402981440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136904835916005) (lf 1044926382410612748) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1663115) (lf 981870486713761803) (lf 1663115) (lf 1663115)) (node (lf 15906250923) (lf 8486529180390187106332) (lf 15906250923) (lf 15906250923)) (node (lf 5436465227) (lf 8486511200076538052698) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 127555698065428) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 864793392096739386) (lf 10403111059) (lf 10403111059)) (node (lf 1499191) (lf 1035953265466703912) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 7231799291609604079624) (lf 6510288983) (lf 6510288983)) (node (lf 3293453) (lf 999881586957287446) (lf 3293453) (lf 3293453))) (node (node (lf 18143888187405) (lf 125353386082380) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405495) (lf 8043681238323460374586) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101313184) (lf 127555697967112) (lf 15101313184) (lf 15101313184)) (node (lf 3506491) (lf 8191147092427720228900) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1089541) (lf 3285391) (lf 936856480538820676) (lf 1089541)) (node (lf 8338730055520019054755) (lf 9150404801462079504412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 8486484168583169130568) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355992207350703931434) (lf 1044946173620207628) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 385055) (lf 105562176487464) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 864793387331960872) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 9150639029324633423974) (lf 16040714443) (lf 16040714443)) (node (lf 2023655) (lf 6125039690877872898070) (lf 2023655) (lf 2023655))) (node (node (lf 5838659603) (lf 1026922978682372154) (lf 5838659603) (lf 5838659603)) (node (lf 105015642841239) (lf 864791189114060854) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357895706) (lf 6051252706886319079432) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244315) (lf 127553684307994) (lf 3244315) (lf 3244315))) (node (node (lf 846763051944411276) (lf 126452897726550) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926223028256) (lf 1035930175722405946) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007331) (lf 8191291192222633558024) (lf 15504007331) (lf 15504007331)) (node (lf 3227973) (lf 828759099599880230) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221601413) (lf 3408249) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 8486367050803601473564) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 936859236700815496) (lf 136347495612492) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1957999) (lf 8191029990041315360788) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 126453166161960) (lf 1695919) (lf 1695919)) (node (lf 12819226795) (lf 1053947873035026472) (lf 12819226795) (lf 12819226795)) (node (lf 123159329702032) (lf 114361558327376) (lf 123159329702032) (lf 123159329702032)) (node (lf 25502367836) (lf 7305658333195195957270) (lf 25502367836) (lf 25502367836))) (node (node (lf 2214764553) (lf 105562176667712) (lf 2214764553) (lf 2214764553)) (node (lf 1531963) (lf 981884780365316150) (lf 1531963) (lf 1531963)) (node (lf 6510321693) (lf 7305649318299359805448) (lf 6510321693) (lf 6510321693)) (node (lf 3162407) (lf 792721501253402656) (lf 3162407) (lf 3162407))) (node (node (lf 14966595743) (lf 1117012562409111559) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 9150639005135377612858) (lf 5033746499) (lf 5033746499)) (node (lf 130307497435301) (lf 7305577262904345001996) (lf 130307497435301) (lf 130307497435301)) (node (lf 3440973) (lf 882796792335859750) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4899086345) (lf 9060401163) (lf 4899086345) (lf 4899086345)) (node (lf 1333091880732491784) (lf 1053928081825824796) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1053955576127045770) (lf 1008926169741606998) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 202317522141232) (lf 7010501419716539875348) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 14026940557) (lf 100061329932299) (lf 14026940557) (lf 14026940557)) (node (lf 105564995960976) (lf 136347495530536) (lf 105564995960976) (lf 105564995960976)) (node (lf 14094467220) (lf 7010429355525432049672) (lf 14094467220) (lf 14094467220)) (node (lf 3260675) (lf 909828289865531414) (lf 3260675) (lf 3260675))) (node (node (lf 102814874558611) (lf 1008916276754251848) (lf 102814874558611) (lf 102814874558611)) (node (lf 855786745484361882) (lf 8634085132875273601078) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1008928926708908190) (lf 828755799051681800) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211569) (lf 999887084515426336) (lf 3211569) (lf 3211569))) (node (node (lf 6509830161) (lf 1053967664244621323) (lf 6509830161) (lf 6509830161)) (node (lf 11953832472922519257092) (lf 1008911876090413120) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777095) (lf 6493947545257412608012) (lf 131407277777095) (lf 131407277777095)) (node (lf 3391835) (lf 909823887658270768) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3539301) (lf 122058139484248) (lf 1335429)) (node (lf 2886000675) (lf 1026906483658653724) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 1008916274136842312) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 792710506137124876) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9887580933094851559428) (lf 1035913683047514123) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12685025445) (lf 9150638988642703196188) (lf 12685025445) (lf 12685025445)) (node (lf 5302214727) (lf 8634103167064992415834) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 7674737328758622568468) (lf 1728691) (lf 1728691))) (node (node (lf 14161240211) (lf 102259682131975) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 1117019159478976552) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 675614716802023432) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244303) (lf 720660608680460314) (lf 3244303) (lf 3244303))) (node (node (lf 10478164980977407000588) (lf 128649974611979) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 8633977048683239768122) (lf 12953575583) (lf 12953575583)) (node (lf 6913040483) (lf 7305793433487435923464) (lf 6913040483) (lf 6913040483)) (node (lf 3277119) (lf 1071957877390688292) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630585349) (lf 3408241) (lf 8191291226307494019142) (lf 4630585349)) (node (lf 6778331173) (lf 8043618171436002656284) (lf 6778331173) (lf 6778331173)) (node (lf 12101460473106039095304) (lf 8486511190180933402696) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 131407411962059) (lf 1071933684510818316) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1187975) (lf 9060319272) (lf 1187975) (lf 1187975)) (node (lf 7449485359) (lf 981886979388424232) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 936830094608564244) (lf 1712209) (lf 1712209)) (node (lf 206716307161176) (lf 7674566193072293806102) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84023517546408279781031942) (lf 1035930175722176523) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 8412580088802280210486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245066907) (lf 828750301493461000) (lf 122610245066907) (lf 122610245066907)) (node (lf 3375389) (lf 738678305724858400) (lf 3375389) (lf 3375389))) (node (node (lf 2214846487) (lf 128649974693899) (lf 2214846487) (lf 2214846487)) (node (lf 106115691323553) (lf 8486484160886587736122) (lf 106115691323553) (lf 106115691323553)) (node (lf 1876069) (lf 1071931485487562760) (lf 1876069) (lf 1876069)) (node (lf 3260743) (lf 792724799788285990) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1105927) (lf 3506553) (lf 1105927) (lf 1105927)) (node (lf 819750800901554310) (lf 900805693153017884) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1044949476249731208) (lf 1053962166686400588) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 61030076833871) (lf 8191048004439824875540) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214731789) (lf 136347495235591) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 981894675969933352) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 6124949611188743929864) (lf 5839151123) (lf 5839151123)) (node (lf 16577847487) (lf 1044926383081701398) (lf 16577847487) (lf 16577847487))) (node (node (lf 1261056276323024916) (lf 981890277923356683) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 11585104751532957909018) (lf 981884780365398070) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690001999) (lf 8191093033839028895752) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309863) (lf 909828290536620064) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 1026943867054456839) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 8265042170506912530496) (lf 13624713411) (lf 13624713411)) (node (lf 1062975421309026468) (lf 8191020978444014092300) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178833) (lf 936839987864404006) (lf 3178833) (lf 3178833)))) (node (node (node (lf 900799099506311300) (lf 85764591550475) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994520702000933650442) (lf 1035913683047989276) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 44535388921925) (lf 1117012562409111638) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007735) (lf 6494001592850987663380) (lf 1007735) (lf 1007735))) (node (node (lf 11879587985) (lf 1008906381149601846) (lf 11879587985) (lf 11879587985)) (node (lf 417811) (lf 126450683002920) (lf 417811) (lf 417811)) (node (lf 52232775720983) (lf 666607517547266056) (lf 52232775720983) (lf 52232775720983)) (node (lf 3449251) (lf 127555698081814) (lf 3449251) (lf 3449251))) (node (node (lf 120409073868947) (lf 1117002666804314119) (lf 120409073868947) (lf 120409073868947)) (node (lf 1581245) (lf 9150611981338590085174) (lf 1581245) (lf 1581245)) (node (lf 53332689952801) (lf 7453277314084833198088) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424565) (lf 7305658340891777351716) (lf 3424565) (lf 3424565))) (node (node (lf 123705863954589) (lf 1053968763756265483) (lf 123705863954589) (lf 123705863954589)) (node (lf 15369543875) (lf 1116998268757917760) (lf 15369543875) (lf 15369543875)) (node (lf 131407143526599) (lf 693631314334793740) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539291) (lf 127555160703024) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 155653) (lf 3375457) (lf 909834889216999492) (lf 155653)) (node (lf 123708011454609) (lf 1117019160754192486) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026930679425286276) (lf 9150566950839874437184) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407143297191) (lf 720652912099065868) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 106507) (lf 837755301926486044) (lf 106507) (lf 106507)) (node (lf 12550758563) (lf 8486484144393913319452) (lf 12550758563) (lf 12550758563)) (node (lf 51132727140421) (lf 1035953265466703958) (lf 51132727140421) (lf 51132727140421)) (node (lf 1007699) (lf 828755799856988180) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 1035927976698888203) (lf 1543675923) (lf 1543675923)) (node (lf 12550824099) (lf 1035947767908483112) (lf 12550824099) (lf 12550824099)) (node (lf 65426780905495) (lf 5903633718300100444168) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178761) (lf 7674737329858134196246) (lf 3178761) (lf 3178761))) (node (node (lf 8043618172539877081226) (lf 9328836684) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356211743) (lf 864793388808405050) (lf 35738356211743) (lf 35738356211743)) (node (lf 12986944728738600517664) (lf 8781442887394336833544) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3408183) (lf 1044926384021225508) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204363) (lf 3359083) (lf 891817185730150462) (lf 1204363)) (node (lf 12013838499) (lf 7379517370382741323804) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 1008916274136924232) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355080077512) (lf 7453340366678639755276) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 10537246853) (lf 1116978478823964700) (lf 10537246853) (lf 10537246853)) (node (lf 15906152589) (lf 100061329932328) (lf 15906152589) (lf 15906152589)) (node (lf 7449862223) (lf 8486529217773582450784) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 8191291198819703324692) (lf 8121147447) (lf 8121147447))) (node (node (lf 237589) (lf 102260353220619) (lf 237589) (lf 237589)) (node (lf 101717107957911) (lf 837769592020877366) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 6125012661583527231496) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 7674611231267590848538) (lf 3227927) (lf 3227927))) (node (node (lf 103914386186389) (lf 119852807929863) (lf 103914386186389) (lf 103914386186389)) (node (lf 12819325087) (lf 1026922976333365306) (lf 12819325087) (lf 12819325087)) (node (lf 7181459523) (lf 7674737322161552801800) (lf 7181459523) (lf 7181459523)) (node (lf 3440961) (lf 1044943976207532068) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4630814725) (lf 3539313) (lf 936859779073704010) (lf 4630814725)) (node (lf 125355399856260) (lf 9150422815860589019164) (lf 125355399856260) (lf 125355399856260)) (node (lf 128107132035271) (lf 9150620998433449492552) (lf 128107132035271) (lf 128107132035271)) (node (lf 1071986469458690218) (lf 6272568606372032331796) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1433739) (lf 119855827861544) (lf 1433739) (lf 1433739)) (node (lf 7449468967) (lf 1116994970222805032) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 82471627194390) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712122600) (lf 6125057705276382412822) (lf 16712122600) (lf 16712122600))) (node (node (lf 819742003734659206) (lf 1116994970222805003) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184567) (lf 8043681236124437119030) (lf 136902151184567) (lf 136902151184567)) (node (lf 122060489179290) (lf 720650713075810312) (lf 122060489179290) (lf 122060489179290)) (node (lf 3522845) (lf 747685504979615776) (lf 3522845) (lf 3522845))) (node (node (lf 6375596059) (lf 1008926172627337306) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305118384) (lf 8634085135074296856634) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 195719848296484) (lf 6051198665889813790732) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490121) (lf 909828290939273254) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1122439) (lf 3391869) (lf 1122439) (lf 1122439)) (node (lf 26940786663461) (lf 8633977032190565351452) (lf 26940786663461) (lf 26940786663461)) (node (lf 99739700883462732043010058) (lf 1117015860944044108) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943791) (lf 7231844334202947633172) (lf 16040943791) (lf 16040943791))) (node (node (lf 5435957257) (lf 837769595577647158) (lf 5435957257) (lf 5435957257)) (node (lf 4362477615) (lf 1117002666804314152) (lf 4362477615) (lf 4362477615)) (node (lf 1728659) (lf 5682263782215928414216) (lf 1728659) (lf 1728659)) (node (lf 16510599358) (lf 7674638250666331865110) (lf 16510599358) (lf 16510599358))) (node (node (lf 50031738740763) (lf 1035933476472012864) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276699) (lf 1116992771199778870) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025195727) (lf 7305658325498614562824) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522857) (lf 7674728328156437577760) (lf 3522857) (lf 3522857))) (node (node (lf 6509830175) (lf 1053965467167572064) (lf 6509830175) (lf 6509830175)) (node (lf 15235342531) (lf 105558888251456) (lf 15235342531) (lf 15235342531)) (node (lf 65427854647335) (lf 7453160222693544607756) (lf 65427854647335) (lf 65427854647335)) (node (lf 3408215) (lf 127555698245674) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 548875) (lf 3514795) (lf 999907981276201030) (lf 548875)) (node (lf 8265006124671624773776) (lf 837755296490520604) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 56630687899719) (lf 9150593972437638709312) (lf 56630687899719) (lf 56630687899719)) (node (lf 9076843046387410583718) (lf 828753600296828940) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1155211) (lf 85770967367708) (lf 1155211) (lf 1155211)) (node (lf 8633913991695749628042) (lf 8486511165991677591580) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12249052438445024641036) (lf 1117019159478976598) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 679987) (lf 792714904183635988) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 1116992772206690358) (lf 10403094675) (lf 10403094675)) (node (lf 20669939732) (lf 1035951066443415592) (lf 20669939732) (lf 20669939732)) (node (lf 103367511432038389123694614) (lf 6493929528659879837704) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3195149) (lf 936831191771381782) (lf 3195149) (lf 3195149))) (node (node (lf 51129505521691) (lf 123154362794060) (lf 51129505521691) (lf 51129505521691)) (node (lf 11732417495893935505438) (lf 9150449853951027707962) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123710025113761) (lf 936849886690279432) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391803) (lf 7453277329477995986980) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3506539) (lf 891820484265033796) (lf 1597587)) (node (lf 15235080355) (lf 8412535038512355262492) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 1117002666804428872) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355992209000575549514) (lf 891789697939456012) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 647185) (lf 102263641554984) (lf 647185) (lf 647185)) (node (lf 1062952877965000844) (lf 1035927976698888232) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 16040730831) (lf 9150639026026098540640) (lf 16040730831) (lf 16040730831)) (node (lf 2040055) (lf 828747003898052630) (lf 2040055) (lf 2040055))) (node (node (lf 85771907383428) (lf 981886982677020730) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802102669479) (lf 8633913996089433210934) (lf 135802102669479) (lf 135802102669479)) (node (lf 50033349713947) (lf 7453178234893030866952) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490073) (lf 127555698114586) (lf 3490073) (lf 3490073))) (node (node (lf 720662262378037388) (lf 123151745466379) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1581121) (lf 981886979388653626) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 7674755336560062316552) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 127554355396644) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221568645) (lf 3506547) (lf 127558247759960) (lf 13221568645)) (node (lf 56628540203047) (lf 8043645193033766928412) (lf 56628540203047) (lf 56628540203047)) (node (lf 128106595131529) (lf 125351037157452) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726117) (lf 7453160227091591118868) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695879) (lf 125351036780555) (lf 1695879) (lf 1695879)) (node (lf 12819243183) (lf 981890277923356712) (lf 12819243183) (lf 12819243183)) (node (lf 114912791167120) (lf 936836691678330912) (lf 114912791167120) (lf 114912791167120)) (node (lf 1007707) (lf 1044925283570057238) (lf 1007707) (lf 1007707))) (node (node (lf 2214780937) (lf 900825483422728203) (lf 2214780937) (lf 2214780937)) (node (lf 16644513974) (lf 8633977046484216512566) (lf 16644513974) (lf 16644513974)) (node (lf 6241869901) (lf 6493992579054663139336) (lf 6241869901) (lf 6241869901)) (node (lf 3178789) (lf 7231916398394055458848) (lf 3178789) (lf 3178789))) (node (node (lf 10805829787) (lf 1035947767908483083) (lf 10805829787) (lf 10805829787)) (node (lf 869298094524989600) (lf 9150611983537613340730) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 130307766132933) (lf 828743704692031500) (lf 130307766132933) (lf 130307766132933)) (node (lf 3342667) (lf 127555698212902) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1122313) (lf 3506557) (lf 1122313) (lf 1122313)) (node (lf 1333091880732508196) (lf 1008892084881031196) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 129207314800843) (lf 1053968763756265548) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449747505) (lf 1044923084412551188) (lf 7449747505) (lf 7449747505))) (node (node (lf 9731940489) (lf 900819990360948790) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681310224) (lf 125351037075496) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1720516) (lf 6272559592575707807752) (lf 1720516) (lf 1720516)) (node (lf 3187075) (lf 855785094336987158) (lf 3187075) (lf 3187075))) (node (node (lf 87421711769747) (lf 1116998268757737483) (lf 87421711769747) (lf 87421711769747)) (node (lf 855787295844221082) (lf 9150566945342316298294) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321375) (lf 8191102041038283653128) (lf 15101321375) (lf 15101321375)) (node (lf 3260715) (lf 7674755349754201849888) (lf 3260715) (lf 3260715))) (node (node (lf 53328528777233) (lf 1117015862219309152) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613893) (lf 1053947873035124800) (lf 1613893) (lf 1613893)) (node (lf 128108608643271) (lf 6051225687487578062860) (lf 128108608643271) (lf 128108608643271)) (node (lf 3539287) (lf 127555698294832) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1106053) (lf 3424613) (lf 114361558040656) (lf 1106053)) (node (lf 2617548835) (lf 85767678656540) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 9150639008433912496192) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608659657) (lf 828755799320117260) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1155085) (lf 1008892084880637963) (lf 1155085) (lf 1155085)) (node (lf 12684976293) (lf 8634103132980131954716) (lf 12684976293) (lf 12684976293)) (node (lf 5436465223) (lf 8634085152666482901082) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 855765298966937620) (lf 2023603) (lf 2023603))) (node (node (lf 12013723795) (lf 864793387331960843) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1053967664244621352) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 7305586267904576503816) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326221) (lf 127553415872534) (lf 3326221) (lf 3326221))) (node (node (lf 51129505521685) (lf 125351037075467) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953575611) (lf 8265042167208377647162) (lf 12953575611) (lf 12953575611)) (node (lf 123709957996704) (lf 7305766411889671651336) (lf 123709957996704) (lf 123709957996704)) (node (lf 3522875) (lf 1044931881579446308) (lf 3522875) (lf 3522875)))) (node (node (node (lf 872488965) (lf 3309935) (lf 1044949475913236548) (lf 872488965)) (node (lf 1351717) (lf 7084387479601361141788) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 8634058121173113978952) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407546245323) (lf 8781559983183671934988) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 647215) (lf 105557411561483) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 900822184887795752) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 675614719150833672) (lf 14966972615) (lf 14966972615)) (node (lf 2023607) (lf 6493974572352735019030) (lf 2023607) (lf 2023607))) (node (node (lf 3691241495) (lf 1026922976333217803) (lf 3691241495) (lf 3691241495)) (node (lf 105015642742935) (lf 864791189785149494) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584816600607743361050) (lf 6125039683181291503624) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277083) (lf 6125057710773940551712) (lf 3277083) (lf 3277083))) (node (node (lf 846764701413179532) (lf 126450683002891) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 175926222913568) (lf 1116994970223034426) (lf 175926222913568) (lf 175926222913568)) (node (lf 15772442819) (lf 1044949471886704648) (lf 15772442819) (lf 15772442819)) (node (lf 3162439) (lf 7305703377987562766374) (lf 3162439) (lf 3162439)))) (node (node (node (lf 11074183301) (lf 3424633) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 8633941003393546321948) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8560226109437932765320) (lf 1008926169741606988) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960551) (lf 1044917586854330388) (lf 7449960551) (lf 7449960551))) (node (node (lf 7600842271574581133446) (lf 128651921014824) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452267) (lf 1116998268757737512) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 936856482887630916) (lf 1728595) (lf 1728595)) (node (lf 1941693) (lf 7674593214670058078230) (lf 1941693) (lf 1941693))) (node (node (lf 5972959253) (lf 105558888153099) (lf 5972959253) (lf 5972959253)) (node (lf 34638576050203) (lf 1008906378532192310) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241755165) (lf 7453223270889304653832) (lf 6241755165) (lf 6241755165)) (node (lf 3211559) (lf 1044931881311010848) (lf 3211559) (lf 3211559))) (node (node (lf 10671579287) (lf 1117012563415990362) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 900825483691229248) (lf 6644359235) (lf 6644359235)) (node (lf 1062977070778040516) (lf 7453151215494289850380) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3457357) (lf 7674737338654227218470) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4899282953) (lf 136348502523915) (lf 4899282953) (lf 4899282953)) (node (lf 1400875) (lf 1116978477548535836) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212746) (lf 1026940568519524438) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 202317522141232) (lf 7305649324896429572116) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10805715081) (lf 981884783385329718) (lf 10805715081) (lf 10805715081)) (node (lf 1466419) (lf 119852807929896) (lf 1466419) (lf 1466419)) (node (lf 1605780) (lf 7305577260705321746440) (lf 1605780) (lf 1605780)) (node (lf 3293443) (lf 936849887629803542) (lf 3293443) (lf 3293443))) (node (node (lf 120407060603027) (lf 1026930675263766600) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953559227) (lf 9150593966940080570422) (lf 12953559227) (lf 12953559227)) (node (lf 1843297) (lf 765686709349597192) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 127554086961184) (lf 3260721) (lf 3260721))) (node (node (lf 6510092321) (lf 1117018060974129252) (lf 6510092321) (lf 6510092321)) (node (lf 97926681079912863791333380) (lf 1026926274868330560) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407277777063) (lf 7231817308207136849932) (lf 131407277777063) (lf 131407277777063)) (node (lf 3440987) (lf 936845485422542896) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3359079) (lf 15570763864) (lf 1597573)) (node (lf 3422871587) (lf 1035913683047612444) (lf 3422871587) (lf 3422871587)) (node (lf 1035937878814244998) (lf 1026930672914759752) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136355080093924) (lf 882806691430170636) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000833945388945089052676) (lf 1035913685531148316) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879620749) (lf 837769590141796392) (lf 11879620749) (lf 11879620749)) (node (lf 6375989323) (lf 9150612001129799385178) (lf 6375989323) (lf 6375989323)) (node (lf 135255098540210) (lf 891794095985967124) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7748434236364146507923) (lf 102263641702458) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 1117021358502264872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510288969) (lf 8191029983444245594120) (lf 6510288969) (lf 6510288969)) (node (lf 3260687) (lf 828753601236353050) (lf 3260687) (lf 3260687))) (node (node (lf 10478164982626875768844) (lf 128652189450316) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 105015911309487) (lf 9150485882748046737466) (lf 105015911309487) (lf 105015911309487)) (node (lf 7181475939) (lf 7674728314962298044424) (lf 7181475939) (lf 7181475939)) (node (lf 3309887) (lf 855774095059959844) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1409392645) (lf 3441009) (lf 1044949476047454278) (lf 1409392645)) (node (lf 6778298373) (lf 8264979100320919928860) (lf 6778298373) (lf 6778298373)) (node (lf 12101460473106039078920) (lf 8634085142770878251080) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131407411962027) (lf 5682272796012252938260) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1302673) (lf 5100601355) (lf 1302673) (lf 1302673)) (node (lf 3154468903) (lf 1008908577555300392) (lf 3154468903) (lf 3154468903)) (node (lf 6510223439) (lf 720658412006014998) (lf 6510223439) (lf 6510223439)) (node (lf 25233924214) (lf 720658409657204758) (lf 25233924214) (lf 25233924214))) (node (node (lf 819742003734659206) (lf 1053944576446644282) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 8633941017687197483062) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245001371) (lf 7231844327605877866504) (lf 122610245001371) (lf 122610245001371)) (node (lf 3391773) (lf 1044925284241145888) (lf 3391773) (lf 3391773))) (node (node (lf 4228128799) (lf 136347495612423) (lf 4228128799) (lf 4228128799)) (node (lf 106115557171377) (lf 8634058113476532584506) (lf 106115557171377) (lf 106115557171377)) (node (lf 55531981545509) (lf 8781650052977196253192) (lf 55531981545509) (lf 55531981545509)) (node (lf 3293511) (lf 1044931881713664038) (lf 3293511) (lf 3293511)))) (node (node (node (lf 73735) (lf 3539321) (lf 73735) (lf 73735)) (node (lf 1035923583015338118) (lf 8043681221830785957916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1663051) (lf 1117012562409111628) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 6051252713483388846100) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 3288473613) (lf 136348502523944) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 1008916274136809512) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 7453115184498247565320) (lf 6107586627) (lf 6107586627)) (node (lf 16577716415) (lf 828755799991205910) (lf 16577716415) (lf 16577716415))) (node (node (lf 1261056276323024904) (lf 1008911878707740736) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 11585104751532957843482) (lf 1008906378532274230) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 53332690001951) (lf 1044925282630533128) (lf 53332690001951) (lf 53332690001951)) (node (lf 3326247) (lf 936849888300892192) (lf 3326247) (lf 3326247))) (node (node (lf 14966579351) (lf 1026943869403299936) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 8412616123096857378880) (lf 14161584323) (lf 14161584323)) (node (lf 1062977070777794724) (lf 1044916486805815308) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3211601) (lf 999890383050309670) (lf 3211601) (lf 3211601)))) (node (node (node (lf 900799099506311300) (lf 85771235426332) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994736874783047434250) (lf 1053928081825906716) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 51132727140427) (lf 1026943867054456918) (lf 51132727140427) (lf 51132727140427)) (node (lf 974947) (lf 828753600833699860) (lf 974947) (lf 974947))) (node (node (lf 14027071633) (lf 1008906378532012043) (lf 14027071633) (lf 14027071633)) (node (lf 3959873587) (lf 128649974693928) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 8191020976244990836744) (lf 48934106488855) (lf 48934106488855)) (node (lf 3482023) (lf 1071957876451164182) (lf 3482023) (lf 3482023))) (node (node (lf 6862900449933387776138) (lf 1117002667811340360) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559197) (lf 9150620988537844842550) (lf 12953559197) (lf 12953559197)) (node (lf 53332555800609) (lf 7674638242969750470664) (lf 53332555800609) (lf 53332555800609)) (node (lf 3473717) (lf 7453232293481722200100) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454623) (lf 1053968765970890854) (lf 123708011454623) (lf 123708011454623)) (node (lf 15369576645) (lf 8265123235300205346880) (lf 15369576645) (lf 15369576645)) (node (lf 131407143526567) (lf 8781343810401557757964) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162463) (lf 1071953475720118320) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 286725) (lf 3408225) (lf 127556503666756) (lf 286725)) (node (lf 864779649745649808) (lf 1117021358502264843) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1630279) (lf 8412724209487914467392) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394310) (lf 828752500785184780) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 221195) (lf 864776894657298443) (lf 221195) (lf 221195)) (node (lf 15771984035) (lf 8634058096983858167836) (lf 15771984035) (lf 15771984035)) (node (lf 44535388872717) (lf 1053967664244621398) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007667) (lf 7453250299084138692628) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 1035927979182309430) (lf 1812111379) (lf 1812111379)) (node (lf 12550824083) (lf 1053962166686400552) (lf 12550824083) (lf 12550824083)) (node (lf 103367511432038939215151174) (lf 6051207670890045292552) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211529) (lf 891795195497594902) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 119855827861580) (lf 1286173) (lf 1286173)) (node (lf 34638576148511) (lf 8043645209526441345082) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600452128) (lf 882806691161735176) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3424567) (lf 828755800930730020) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335435) (lf 3391851) (lf 936853182003937342) (lf 1335435)) (node (lf 15235063971) (lf 819740899860201500) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 1026930672914841672) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925227) (lf 882782498684698636) (lf 1925227) (lf 1925227))) (node (node (lf 702640716170477700) (lf 100059182333959) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 846773498378748044) (lf 981884780365135912) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 14027448523) (lf 8634103170363527299168) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 1044949472692011028) (lf 7986798679) (lf 7986798679))) (node (node (lf 172037) (lf 102263910219834) (lf 172037) (lf 172037)) (node (lf 105015777091751) (lf 8043618185729653817398) (lf 105015777091751) (lf 105015777091751)) (node (lf 52233044189211) (lf 6493947543058389352456) (lf 52233044189211) (lf 52233044189211)) (node (lf 3277079) (lf 909828290133966874) (lf 3277079) (lf 3277079))) (node (node (lf 88521223348365) (lf 119855827861590) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819292335) (lf 1035930175722324026) (lf 12819292335) (lf 12819292335)) (node (lf 15504023779) (lf 891787498916200456) (lf 15504023779) (lf 15504023779)) (node (lf 3473729) (lf 936838888352776228) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9463472261) (lf 3359091) (lf 127556905533514) (lf 9463472261)) (node (lf 1368103) (lf 7379562406379015110684) (lf 1368103) (lf 1368103)) (node (lf 128106595147913) (lf 9150639012831959007304) (lf 128106595147913) (lf 128106595147913)) (node (lf 1071986469458493610) (lf 6493929535256949604372) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1695883) (lf 119856096297000) (lf 1695883) (lf 1695883)) (node (lf 7449600047) (lf 900825483422728232) (lf 7449600047) (lf 7449600047)) (node (lf 123709085573321) (lf 1071939182941552662) (lf 123709085573321) (lf 123709085573321)) (node (lf 136905708339384) (lf 6493992586751244533782) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 2214780949) (lf 1116994971498381370) (lf 2214780949) (lf 2214780949)) (node (lf 12886417590) (lf 8265042165009354391606) (lf 12886417590) (lf 12886417590)) (node (lf 120410617757850) (lf 1044923083607244808) (lf 120410617757850) (lf 120410617757850)) (node (lf 3178785) (lf 1044926383752790048) (lf 3178785) (lf 3178785))) (node (node (lf 4228112407) (lf 1026940568519524363) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305118368) (lf 9150593969139103825978) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108474425541) (lf 6124985642184786214924) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195211) (lf 936849888703545382) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1237127) (lf 3416479) (lf 1237127) (lf 1237127)) (node (lf 22542605918217) (lf 9150485866255372320796) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291179273090748661770) (lf 1035953265466703948) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911055) (lf 7305631310497920057364) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 864791193073483830) (lf 3288604689) (lf 3288604689)) (node (lf 35737416572945) (lf 5771984936) (lf 35737416572945) (lf 35737416572945)) (node (lf 14698569923) (lf 5903624711100845686792) (lf 14698569923) (lf 14698569923)) (node (lf 15973728446) (lf 792716003695263766) (lf 15973728446) (lf 15973728446))) (node (node (lf 85231410240267290920763402) (lf 1053947874981527616) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 8265123229802647207990) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321435) (lf 7453232278088559411208) (lf 15101321435) (lf 15101321435)) (node (lf 3162411) (lf 882793493800976416) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293663) (lf 1053965465221333003) (lf 53330676293663) (lf 53330676293663)) (node (lf 14161633475) (lf 981890277923455040) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 7674521151578461880332) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424599) (lf 891806190613872682) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 286739) (lf 3539297) (lf 127556637884486) (lf 286739)) (node (lf 1008911880453079184) (lf 864776894657396764) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 56630687883331) (lf 8634103152771341254720) (lf 56630687883331) (lf 56630687883331)) (node (lf 9076870068535266164902) (lf 7453232280287582666764) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1269899) (lf 85767678558219) (lf 1269899) (lf 1269899)) (node (lf 11879669925) (lf 8634085118581622439964) (lf 11879669925) (lf 11879669925)) (node (lf 12249052440094493409292) (lf 1117021358502264918) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 13651140118577370775602) (lf 936849887495585812) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 12013707411) (lf 1116992771199516683) (lf 12013707411) (lf 12013707411)) (node (lf 169328146415636) (lf 1053965465221333032) (lf 169328146415636) (lf 169328146415636)) (node (lf 53332287348809) (lf 828744803935240200) (lf 53332287348809) (lf 53332287348809)) (node (lf 3244301) (lf 8191291199919214952470) (lf 3244301) (lf 3244301))) (node (node (lf 15944730714125) (lf 123151745384459) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732417495893667069982) (lf 900822185156345914) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15101313232) (lf 101164197281800) (lf 15101313232) (lf 15101313232)) (node (lf 3440955) (lf 7674638258362913259556) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3539307) (lf 1044943978355015748) (lf 1597603)) (node (lf 12013887651) (lf 8486322014807327686684) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 8265123239698251857992) (lf 48933166964745) (lf 48933166964745)) (node (lf 13355992209000575549482) (lf 7674755338759085572108) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 385035) (lf 102258474024971) (lf 385035) (lf 385035)) (node (lf 1062952877562298508) (lf 1053942375476805672) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 13893198023) (lf 9150621013826612281444) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 693636811892932630) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 1008908580172857402) (lf 1237015) (lf 1237015)) (node (lf 135802102669463) (lf 9150422830154240180278) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825608357357961290) (lf 7674539163777948139528) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3162395) (lf 891797394520850458) (lf 3162395) (lf 3162395))) (node (node (lf 846764701413228692) (lf 125353386082390) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 35738356162593) (lf 1008908577555529786) (lf 35738356162593) (lf 35738356162593)) (node (lf 15772475619) (lf 909801897425715208) (lf 15772475619) (lf 15772475619)) (node (lf 3178821) (lf 1071946878650351652) (lf 3178821) (lf 3178821)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 8265006121918684200988) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 128107132035209) (lf 126450683002956) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941739) (lf 7674521155976508391444) (lf 1941739) (lf 1941739))) (node (node (lf 1433759) (lf 125353654517800) (lf 1433759) (lf 1433759)) (node (lf 16040468655) (lf 1008911876090232872) (lf 16040468655) (lf 16040468655)) (node (lf 123159329751184) (lf 87969185333280) (lf 123159329751184) (lf 123159329751184)) (node (lf 1007675) (lf 6494001593950499291158) (lf 1007675) (lf 1007675))) (node (node (lf 5972959255) (lf 900825487919087680) (lf 5972959255) (lf 5972959255)) (node (lf 136352328261814) (lf 9150485880549023481910) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869853) (lf 828752500516749320) (lf 6241869853) (lf 6241869853)) (node (lf 3195173) (lf 7305703374689027883040) (lf 3195173) (lf 3195173))) (node (node (lf 10805829783) (lf 1053962166686400523) (lf 10805829783) (lf 10805829783)) (node (lf 4765294659) (lf 8634112156672061128762) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132901) (lf 7010429357724455305228) (lf 130307766132901) (lf 130307766132901)) (node (lf 3375437) (lf 1071957877524906022) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4899020805) (lf 3539325) (lf 4899020805) (lf 4899020805)) (node (lf 1333088032240467976) (lf 1026906483658948636) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 129207314768067) (lf 1117019159478976588) (lf 129207314768067) (lf 129207314768067)) (node (lf 24696963152) (lf 6125057704176870785044) (lf 24696963152) (lf 24696963152))) (node (node (lf 10805715085) (lf 100064618446902) (lf 10805715085) (lf 10805715085)) (node (lf 12953460911) (lf 126450682921000) (lf 12953460911) (lf 12953460911)) (node (lf 1720468) (lf 6493920521460625080328) (lf 1720468) (lf 1720468)) (node (lf 3195139) (lf 882806692101259286) (lf 3195139) (lf 3195139))) (node (node (lf 102815008792731) (lf 109960223178824) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844155546) (lf 8412724203990356328502) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14967070927) (lf 1044926382142177288) (lf 14967070927) (lf 14967070927)) (node (lf 3309867) (lf 909815091565248544) (lf 3309867) (lf 3309867))) (node (node (lf 53330676293661) (lf 1035953265466703883) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505150531) (lf 1116998268757835840) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608643239) (lf 6125012663782550487052) (lf 128108608643239) (lf 128108608643239)) (node (lf 3178841) (lf 7674737344151785357360) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1138821) (lf 3457381) (lf 127557308973136) (lf 1138821)) (node (lf 2885984291) (lf 981870486713860124) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 109956934762568) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835915977) (lf 7453250294686092181516) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42333143965709) (lf 1026906486007955484) (lf 42333143965709) (lf 42333143965709)) (node (lf 15906201765) (lf 9150611967044938924060) (lf 15906201765) (lf 15906201765)) (node (lf 6376005711) (lf 9150593986731289870426) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 7674728321559367811092) (lf 1859795) (lf 1859795))) (node (node (lf 14161207443) (lf 900822189115768890) (lf 14161207443) (lf 14161207443)) (node (lf 11437260579116744491030) (lf 1117018059967332392) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 5973401673) (lf 7453160220494521352200) (lf 5973401673) (lf 5973401673)) (node (lf 3162383) (lf 1071939182068957206) (lf 3162383) (lf 3162383))) (node (node (lf 10478164982626875818004) (lf 126450682920971) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12953575607) (lf 8412616119798322495546) (lf 12953575607) (lf 12953575607)) (node (lf 15101198496) (lf 7674701293364533772296) (lf 15101198496) (lf 15101198496)) (node (lf 3162431) (lf 909828290805055524) (lf 3162431) (lf 3162431)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 127556502880324) (lf 1409359877)) (node (lf 2751766563) (lf 7379535384781250838556) (lf 2751766563) (lf 2751766563)) (node (lf 48933703852041) (lf 9150566955237920948296) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407546245291) (lf 936825694213242892) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 81605370723245044590002182) (lf 109960223064104) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 102259682132008) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 666609718919331852) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 828750302432985110) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838725143) (lf 1026922978950807610) (lf 5838725143) (lf 5838725143)) (node (lf 135802505322647) (lf 8043645207327418089526) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825607806998102042) (lf 6272613635771236352008) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293467) (lf 6493992592248802672672) (lf 3293467) (lf 3293467))) (node (node (lf 1302559) (lf 126453166162006) (lf 1302559) (lf 1302559)) (node (lf 106115691389105) (lf 8265123232001670463546) (lf 106115691389105) (lf 106115691389105)) (node (lf 15772442787) (lf 999873890375893000) (lf 15772442787) (lf 15772442787)) (node (lf 3211591) (lf 7453277330577507614758) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13221666949) (lf 3449251) (lf 13221666949) (lf 13221666949)) (node (lf 100617059360931) (lf 9150449837458353291292) (lf 100617059360931) (lf 100617059360931)) (node (lf 1044945627757707400) (lf 1026940568519524428) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7449960527) (lf 6125012668180596998164) (lf 7449960527) (lf 7449960527))) (node (node (lf 1187857) (lf 128649974317067) (lf 1187857) (lf 1187857)) (node (lf 12819226791) (lf 109956263641128) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 5460866824533992112136) (lf 6107619411) (lf 6107619411)) (node (lf 1933500) (lf 747680007421476886) (lf 1933500) (lf 1933500))) (node (node (lf 5972860937) (lf 105562445103168) (lf 5972860937) (lf 5972860937)) (node (lf 32439015923739) (lf 1026920777310109750) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 7674584199774221926408) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 882806692772347936) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 1117012562409111563) (lf 12819095707) (lf 12819095707)) (node (lf 6644392003) (lf 900825484362317888) (lf 6644392003) (lf 6644392003)) (node (lf 1062977070778040484) (lf 7674512144379207122956) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3490125) (lf 891803991590617126) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760605864921497911300) (lf 85764591550471) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 58827831894059) (lf 981870486714236956) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173196812426) (lf 1035947767908483158) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 202317522141232) (lf 7674584206371291693076) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 11879456905) (lf 981884780365135883) (lf 11879456905) (lf 11879456905)) (node (lf 450611) (lf 123151745466408) (lf 450611) (lf 450611)) (node (lf 48934106587207) (lf 7453151213295266594824) (lf 48934106587207) (lf 48934106587207)) (node (lf 3318163) (lf 101165136805910) (lf 3318163) (lf 3318163))) (node (node (lf 120409073885339) (lf 1026930675532202056) (lf 120409073885339) (lf 120409073885339)) (node (lf 1548475) (lf 8486529194683838267446) (lf 1548475) (lf 1548475)) (node (lf 53332690018385) (lf 828759097586614280) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375413) (lf 1071944679627096096) (lf 3375413) (lf 3375413))) (node (node (lf 87046201075363972919820304) (lf 1117018059967332363) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13490495683) (lf 1035933474257289280) (lf 13490495683) (lf 13490495683)) (node (lf 135805324288199) (lf 7305604284502109274124) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473755) (lf 8191291214212866113584) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204359) (lf 3408231) (lf 127558248497246) (lf 1204359)) (node (lf 6644097059) (lf 1053928081825529884) (lf 6644097059) (lf 6644097059)) (node (lf 1035941177416278150) (lf 1053952271081635912) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 128108541542600) (lf 909828289194442764) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 9887797105876965343236) (lf 1053928081825431563) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15906250917) (lf 864791188308672552) (lf 15906250917) (lf 15906250917)) (node (lf 7449731147) (lf 8634112174264247173210) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 7674755343157132083220) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 102259682131979) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503480342) (lf 7084387493895012302902) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120967257) (lf 1044917586049024008) (lf 8120967257) (lf 8120967257)) (node (lf 3293455) (lf 828755800259641370) (lf 3293455) (lf 3293455))) (node (node (lf 88521223397525) (lf 136348502523980) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911309471) (lf 102260353368122) (lf 105015911309471) (lf 105015911309471)) (node (lf 6778806339) (lf 882780299661443080) (lf 6778806339) (lf 6778806339)) (node (lf 3350935) (lf 882795692824231972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483134469) (lf 3457393) (lf 999907975236354118) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 8412553052910864777244) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912455614661) (lf 9150593976835685220424) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411765419) (lf 5903633724897170210836) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433745) (lf 9328754728) (lf 1433745) (lf 1433745)) (node (lf 4228243499) (lf 1026922976333217832) (lf 4228243499) (lf 4228243499)) (node (lf 5436448841) (lf 101165137092630) (lf 5436448841) (lf 5436448841)) (node (lf 206716307161176) (lf 8191075027137100775446) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 86871553228934) (lf 1053944574500093963) (lf 86871553228934) (lf 86871553228934)) (node (lf 9076626847213796245654) (lf 9150449851752004452406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120410684874907) (lf 7305631303900850290696) (lf 120410684874907) (lf 120410684874907)) (node (lf 3440925) (lf 6494001599448057430048) (lf 3440925) (lf 3440925))) (node (node (lf 6375612447) (lf 136348502523990) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171361) (lf 9150566947541339553850) (lf 106115557171361) (lf 106115557171361)) (node (lf 195719848542276) (lf 5534689831825006821388) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342663) (lf 855785095410728998) (lf 3342663) (lf 3342663)))) (node (node (node (lf 188423) (lf 3187075) (lf 188423) (lf 188423)) (node (lf 1035927981061849222) (lf 8265042150715703230492) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829174317131) (lf 1026943867054456908) (lf 58829174317131) (lf 58829174317131)) (node (lf 13503516619794991923246) (lf 6125039689778361270292) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5435957261) (lf 136348770959400) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 1026930672914726952) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 630578720528236552) (lf 6107586579) (lf 6107586579)) (node (lf 16040845503) (lf 765694405930991638) (lf 16040845503) (lf 16040845503))) (node (node (lf 1261056276323008520) (lf 1008911876090232843) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 11585104749883086422042) (lf 1026920777310191670) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 105784551419033653416149022) (lf 6494001586253917896712) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408169) (lf 101165807894560) (lf 3408169) (lf 3408169))) (node (node (lf 14966841503) (lf 1026943867054456843) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 8486403099391829803072) (lf 15235326147) (lf 15235326147)) (node (lf 1892455) (lf 8781316788803793485836) (lf 1892455) (lf 1892455)) (node (lf 3244369) (lf 127554489614374) (lf 3244369) (lf 3244369)))) (node (node (node (lf 109960357789828) (lf 819740903148535836) (lf 109960357789828) (lf 109960357789828)) (node (lf 90068884532267569981440010) (lf 1116978477548617756) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 1035951066443415638) (lf 44535388921869) (lf 44535388921869)) (node (lf 974931) (lf 7231871355800711905300) (lf 974931) (lf 974931))) (node (node (lf 14027202705) (lf 1026920779659116598) (lf 14027202705) (lf 14027202705)) (node (lf 12550856883) (lf 136347495612456) (lf 12550856883) (lf 12550856883)) (node (lf 52232641470535) (lf 1044916486537379848) (lf 52232641470535) (lf 52232641470535)) (node (lf 3514795) (lf 855766398478565398) (lf 3514795) (lf 3514795))) (node (node (lf 8043492070650799079562) (lf 1117002666804314123) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548445) (lf 9150639002936354357302) (lf 1548445) (lf 1548445)) (node (lf 53332555735073) (lf 792708307113869320) (lf 53332555735073) (lf 53332555735073)) (node (lf 3506485) (lf 7674593222366639472676) (lf 3506485) (lf 3506485))) (node (node (lf 106113677893777) (lf 1117019159478976519) (lf 106113677893777) (lf 106113677893777)) (node (lf 13490495621) (lf 8412697187890150195264) (lf 13490495621) (lf 13490495621)) (node (lf 127008828350631) (lf 6493974566855176880140) (lf 127008828350631) (lf 127008828350631)) (node (lf 3277151) (lf 891817192172601406) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 548869) (lf 3440993) (lf 936857586492899398) (lf 548869)) (node (lf 1008894837821505680) (lf 1117021359777448042) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 47833655337027) (lf 8486511185782886891584) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266394278) (lf 7453223273088327909388) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 352267) (lf 900805696709787676) (lf 352267) (lf 352267)) (node (lf 15772115115) (lf 9150566931048665137180) (lf 15772115115) (lf 15772115115)) (node (lf 12249052440094493458500) (lf 1117018059967332438) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 811091) (lf 765693306419363860) (lf 811091) (lf 811091))) (node (node (lf 1812127763) (lf 1053942377423388726) (lf 1812127763) (lf 1812127763)) (node (lf 837769598262853778) (lf 1117012562409111592) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 103367511432038939215151126) (lf 6124994647185017716744) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227913) (lf 7674755344256643710998) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236565) (lf 119856096297036) (lf 18143888236565) (lf 18143888236565)) (node (lf 96111964126363120197550110) (lf 8265006138411358617658) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12986944728738332016672) (lf 891813890416492552) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3522871) (lf 828759099465662500) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597579) (lf 3441003) (lf 127556100227134) (lf 1597579)) (node (lf 11476983971) (lf 8043600157037493141532) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 1035937872303800392) (lf 40136939708425) (lf 40136939708425)) (node (lf 61030076604459) (lf 7453376395475658784780) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 253969) (lf 100064618266664) (lf 253969) (lf 253969)) (node (lf 1062952877965000868) (lf 1008906378532012072) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14027448519) (lf 9150612004428334268512) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 8781587009179482718228) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 981886982408585274) (lf 10537312403) (lf 10537312403)) (node (lf 105015777091735) (lf 8264979114614571089974) (lf 105015777091735) (lf 105015777091735)) (node (lf 51133398212635) (lf 828747002958528520) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326231) (lf 936849887898239002) (lf 3326231) (lf 3326231))) (node (node (lf 103914654638229) (lf 119856096297046) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819292319) (lf 1053944574500241466) (lf 12819292319) (lf 12819292319)) (node (lf 15772459235) (lf 8191246156226359771144) (lf 15772459235) (lf 15772459235)) (node (lf 3506497) (lf 1044949473765752868) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10000343173) (lf 3391859) (lf 999913472794493008) (lf 10000343173)) (node (lf 56628540153895) (lf 864776895462899740) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035269) (lf 119852807929932) (lf 128107132035269) (lf 128107132035269)) (node (lf 1062978719843958954) (lf 828744804740546580) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1302663) (lf 123154362794024) (lf 1302663) (lf 1302663)) (node (lf 11879702699) (lf 105558217064488) (lf 11879702699) (lf 11879702699)) (node (lf 123709085524113) (lf 765696607303057434) (lf 123709085524113) (lf 123709085524113)) (node (lf 16712122552) (lf 7674584207470803320854) (lf 16712122552) (lf 16712122552))) (node (node (lf 1543675913) (lf 900825483422728199) (lf 1543675913) (lf 1543675913)) (node (lf 136352328261814) (lf 8412616117599299239990) (lf 136352328261814) (lf 136352328261814)) (node (lf 999919527894007962) (lf 8781370829800298774536) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211553) (lf 828755800662294560) (lf 3211553) (lf 3211553))) (node (node (lf 6375596055) (lf 1026940571136852058) (lf 6375596055) (lf 6375596055)) (node (lf 869299194305052832) (lf 8486529196882861523002) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 128108474425509) (lf 6272559594774731063308) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244363) (lf 101166210547750) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1368199) (lf 3441021) (lf 1368199) (lf 1368199)) (node (lf 26940786663433) (lf 85767678951452) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 1053967664244621388) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 7674566191972782178324) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 864791188308672523) (lf 5436088337) (lf 5436088337)) (node (lf 4362477609) (lf 119852807847976) (lf 4362477609) (lf 4362477609)) (node (lf 14698569875) (lf 6051198663690790535176) (lf 14698569875) (lf 14698569875)) (node (lf 135255903944894) (lf 8191147084731138834454) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 85232590831888008332066826) (lf 1053947873035026443) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 8412697182392592056374) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025195679) (lf 7674593206973476683784) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 7674737335355692335136) (lf 3195179) (lf 3195179))) (node (node (lf 4362346525) (lf 1117015861950873696) (lf 4362346525) (lf 4362346525)) (node (lf 15235375299) (lf 1008911876090331200) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 675616915825278988) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3473751) (lf 909820589123387434) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 548899) (lf 3375461) (lf 111063023157322) (lf 548899)) (node (lf 1008911880453062800) (lf 900805692213231644) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 56630687948871) (lf 9150611986836148224064) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076870067985174806694) (lf 747674509863337996) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1400971) (lf 85771235803164) (lf 1400971) (lf 1400971)) (node (lf 11879669901) (lf 9150593952646429409308) (lf 11879669901) (lf 11879669901)) (node (lf 1695823) (lf 8412724223781565628506) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 101165002588180) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 1116992772475125814) (lf 14161191059) (lf 14161191059)) (node (lf 20669825044) (lf 1117015860944044072) (lf 20669825044) (lf 20669825044)) (node (lf 66526963769431) (lf 7010438362724686807048) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 1044949472826228758) (lf 3260685) (lf 3260685))) (node (node (lf 51129237069845) (lf 123154631229516) (lf 51129237069845) (lf 51129237069845)) (node (lf 11732412989545260630046) (lf 900822185827434554) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123709957996704) (lf 999900281473581064) (lf 123709957996704) (lf 123709957996704)) (node (lf 3473723) (lf 792723700276658212) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3260783) (lf 909834882774548548) (lf 7158066364012550996100)) (node (lf 15235113123) (lf 8633895967397272535068) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 8412697192288196706376) (lf 48933703852101) (lf 48933703852101)) (node (lf 13355992209000575352874) (lf 909804096448970764) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 385031) (lf 102263909990440) (lf 385031) (lf 385031)) (node (lf 1062952877964951692) (lf 1116992771199516712) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14966972619) (lf 9150639028225121796196) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 6051252714582900473878) (lf 16712130743) (lf 16712130743))) (node (node (lf 3691175955) (lf 1008908580441292858) (lf 3691175955) (lf 3691175955)) (node (lf 105015642841255) (lf 7379562420672666271798) (lf 105015642841255) (lf 105015642841255)) (node (lf 104576584825608357357961242) (lf 693629115311538184) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3195163) (lf 936833390794637338) (lf 3195163) (lf 3195163))) (node (node (lf 846764701413228684) (lf 125353654517846) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175926223028272) (lf 1026922976333447226) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007363) (lf 936823495189987336) (lf 15504007363) (lf 15504007363)) (node (lf 3195205) (lf 828755801064947750) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074117765) (lf 3375481) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 8412580074508629049372) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044949476249747652) (lf 128649974693964) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941733) (lf 675621313871790100) (lf 1941733) (lf 1941733))) (node (node (lf 1695903) (lf 126452897726504) (lf 1695903) (lf 1695903)) (node (lf 11745452199) (lf 1026926274868150312) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322158224) (lf 101166881923120) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007709) (lf 828753600967917590) (lf 1007709) (lf 1007709))) (node (node (lf 5972877321) (lf 105562176585792) (lf 5972877321) (lf 5972877321)) (node (lf 16644571321) (lf 100061330112566) (lf 16644571321) (lf 16644571321)) (node (lf 6510321741) (lf 7231862342004387381256) (lf 6510321741) (lf 6510321741)) (node (lf 3227941) (lf 7674638256163890004000) (lf 3227941) (lf 3227941))) (node (node (lf 12819112095) (lf 1053962168901124186) (lf 12819112095) (lf 12819112095)) (node (lf 5033730115) (lf 9150620990736868098106) (lf 5033730115) (lf 5033730115)) (node (lf 128108474179749) (lf 7231790286609372577804) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391821) (lf 7305793449980110340134) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2751602697) (lf 3383707) (lf 2751602697) (lf 2751602697)) (node (lf 1333091880732508168) (lf 1035913683047907356) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 981897982089117834) (lf 1117021358502264908) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 24696963120) (lf 6493992585651732906004) (lf 24696963120) (lf 24696963120))) (node (node (lf 11879456909) (lf 100064618528822) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 128649974612008) (lf 12953460881) (lf 12953460881)) (node (lf 14094467220) (lf 828743704423596040) (lf 14094467220) (lf 14094467220)) (node (lf 3227907) (lf 891813891356016662) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 109960491614280) (lf 120407194837147) (lf 120407194837147)) (node (lf 846779546229620890) (lf 8486511180285328752694) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14967070879) (lf 6494019600652427411464) (lf 14967070879) (lf 14967070879)) (node (lf 3178801) (lf 936836689329520672) (lf 3178801) (lf 3178801))) (node (node (lf 4362346513) (lf 1035953267949748324) (lf 4362346513) (lf 4362346513)) (node (lf 55530505183301) (lf 981890277923536960) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726957799) (lf 6272586616372495335436) (lf 135805726957799) (lf 135805726957799)) (node (lf 3359067) (lf 891809489148756016) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3506533) (lf 1071971072872398928) (lf 1204357)) (node (lf 6644080675) (lf 1008892084880736284) (lf 6644080675) (lf 6644080675)) (node (lf 927851487757353094) (lf 981894675969966152) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 136904835899593) (lf 7453277316283856453644) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 42333143932933) (lf 1026906486276390940) (lf 42333143932933) (lf 42333143932933)) (node (lf 15906201741) (lf 9150620974244193681436) (lf 15906201741) (lf 15906201741)) (node (lf 7449747535) (lf 8486529214475047567450) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 882786896731209748) (lf 1859763) (lf 1859763))) (node (node (lf 12013756563) (lf 900822189384204346) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 1053968763756265512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120901719) (lf 7674521149379438624776) (lf 8120901719) (lf 8120901719)) (node (lf 3211535) (lf 828750302701420570) (lf 3211535) (lf 3211535))) (node (node (lf 10478164982626875817996) (lf 128651921014860) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953575599) (lf 8486403096093294919738) (lf 12953575599) (lf 12953575599)) (node (lf 1859683) (lf 855758701897170952) (lf 1859683) (lf 1859683)) (node (lf 3244351) (lf 127555698196516) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483101701) (lf 3375473) (lf 936857580050448454) (lf 2483101701)) (node (lf 6778298403) (lf 837755297698627612) (lf 6778298403) (lf 6778298403)) (node (lf 12101460473106039095364) (lf 8412724213885960978504) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 130307900137643) (lf 127552744783884) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1187979) (lf 109960491499560) (lf 1187979) (lf 1187979)) (node (lf 4228259887) (lf 102260353220648) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 693631316683603980) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 7305631311597431685142) (lf 2039929) (lf 2039929))) (node (node (lf 5838921751) (lf 1035930177937129530) (lf 5838921751) (lf 5838921751)) (node (lf 7010591510958326464662) (lf 8265006136212335362102) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610245066955) (lf 6493974564656153624584) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326235) (lf 7674584212968361459744) (lf 3326235) (lf 3326235))) (node (node (lf 2214846491) (lf 128651921014870) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389089) (lf 8412697184591615311930) (lf 106115691389089) (lf 106115691389089)) (node (lf 8634112179769926238370) (lf 127552476348424) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227975) (lf 7674638259462424887334) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13221798021) (lf 3473785) (lf 13221798021) (lf 13221798021)) (node (lf 127005875298467) (lf 900805692481929244) (lf 127005875298467) (lf 127005875298467)) (node (lf 1044949476249747592) (lf 1035947767908483148) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449960495) (lf 693635712381304852) (lf 7449960495) (lf 7449960495))) (node (node (lf 1140957193) (lf 128652189450280) (lf 1140957193) (lf 1140957193)) (node (lf 16040452263) (lf 109956934729768) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 5534653800828964536328) (lf 5839151171) (lf 5839151171)) (node (lf 16577847519) (lf 8191102048734865047574) (lf 16577847519) (lf 16577847519))) (node (node (lf 5972959241) (lf 981890280943468608) (lf 5972959241) (lf 5972959241)) (node (lf 11585104751532957909034) (lf 1116992771199696950) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690034775) (lf 738665111585325064) (lf 53332690034775) (lf 53332690034775)) (node (lf 3260711) (lf 891813892027105312) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 1117012563684425818) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 8043681241621995257920) (lf 13356277955) (lf 13356277955)) (node (lf 1044961022799544484) (lf 666609716570521612) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3539277) (lf 909818390100131878) (lf 3539277) (lf 3539277)))) (node (node (node (lf 79174032212100) (lf 85770966990876) (lf 79174032212100) (lf 79174032212100)) (node (lf 58827831861283) (lf 1026906483659030556) (lf 58827831861283) (lf 58827831861283)) (node (lf 8634058124478159274122) (lf 1053962166686400598) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 24696717360) (lf 738671708655091732) (lf 24696717360) (lf 24696717360))) (node (node (lf 14026940553) (lf 981884783653765174) (lf 14026940553) (lf 14026940553)) (node (lf 483379) (lf 125351037157416) (lf 483379) (lf 483379)) (node (lf 52232775721031) (lf 7674512142180183867400) (lf 52232775721031) (lf 52232775721031)) (node (lf 3350935) (lf 999900282413105174) (lf 3350935) (lf 3350935))) (node (node (lf 120409073901723) (lf 1035937874518523976) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 8634103147273783115830) (lf 12685107357) (lf 12685107357)) (node (lf 53332690018337) (lf 7305703361494888349704) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391797) (lf 828753601907441700) (lf 3391797) (lf 3391797))) (node (node (lf 106113677910173) (lf 1117018061242564708) (lf 106113677910173) (lf 106113677910173)) (node (lf 125907571876035) (lf 1053947873035206720) (lf 125907571876035) (lf 125907571876035)) (node (lf 128108608413863) (lf 7453178237092054122508) (lf 128108608413863) (lf 128108608413863)) (node (lf 3490139) (lf 999895880608448560) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1335431) (lf 3424615) (lf 130857454469230) (lf 1335431)) (node (lf 11208532131) (lf 1116978477548240924) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 1117002666804346952) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117020816129425608) (lf 101164465717260) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9887797112474236461066) (lf 1116978478555529244) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 15906250893) (lf 900819985864507432) (lf 15906250893) (lf 15906250893)) (node (lf 6375989319) (lf 9150621008329054142554) (lf 6375989319) (lf 6375989319)) (node (lf 8121147495) (lf 909808494495481876) (lf 8121147495) (lf 8121147495))) (node (node (lf 172051) (lf 102263910137914) (lf 172051) (lf 172051)) (node (lf 105015777091763) (lf 7379535399074901999670) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120901705) (lf 8781325793804024987656) (lf 8120901705) (lf 8120901705)) (node (lf 3326223) (lf 7231889373497756303386) (lf 3326223) (lf 3326223))) (node (node (lf 88521223397517) (lf 136347495530507) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325111) (lf 981886979388571706) (lf 12819325111) (lf 12819325111)) (node (lf 7181492323) (lf 8191237149027105013768) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 7674737337554715590692) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630618117) (lf 3482023) (lf 127556637098054) (lf 4630618117)) (node (lf 15369281699) (lf 8486340029205837201436) (lf 15369281699) (lf 15369281699)) (node (lf 128106595147973) (lf 8634103157169387765832) (lf 128106595147973) (lf 128106595147973)) (node (lf 129207851638955) (lf 6051207677487115059220) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695889) (lf 9060401192) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 1035930175722176552) (lf 7449468971) (lf 7449468971)) (node (lf 6510223437) (lf 855766400827375638) (lf 6510223437) (lf 6510223437)) (node (lf 25233924184) (lf 1044923084546768918) (lf 25233924184) (lf 25233924184))) (node (node (lf 100065692762246) (lf 1053944576715079738) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653869361651826838) (lf 900819986133090358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122060489244874) (lf 7453205256490795139080) (lf 122060489244874) (lf 122060489244874)) (node (lf 3473693) (lf 828753601639006240) (lf 3473693) (lf 3473693))) (node (node (lf 2080595991) (lf 136347495612427) (lf 2080595991) (lf 2080595991)) (node (lf 106115557105825) (lf 8412724206189379584058) (lf 106115557105825) (lf 106115557105825)) (node (lf 195719848542244) (lf 5682263784414951669772) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424585) (lf 882806693175001126) (lf 3424585) (lf 3424585)))) (node (node (node (lf 319495) (lf 3219847) (lf 319495) (lf 319495)) (node (lf 1035927981531652230) (lf 8412616103305648078876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 50032947060803) (lf 1035951066443415628) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040943847) (lf 6493974571253223391252) (lf 16040943847) (lf 16040943847))) (node (node (lf 2214731785) (lf 837769595309211702) (lf 2214731785) (lf 2214731785)) (node (lf 35737416622121) (lf 1035937872303685672) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794259) (lf 1044912088490803208) (lf 1794259) (lf 1794259)) (node (lf 16510730462) (lf 7231916392896497319958) (lf 16510730462) (lf 16510730462))) (node (node (lf 1269787) (lf 1026926277217255488) (lf 1269787) (lf 1269787)) (node (lf 94905178124557991190806554) (lf 1035927976699150390) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12913153249393756454942) (lf 828753600028393480) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3424553) (lf 999900283084193824) (lf 3424553) (lf 3424553))) (node (node (lf 1318945) (lf 1035951068658057312) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 8633977051981774651456) (lf 13624729795) (lf 13624729795)) (node (lf 56631493189671) (lf 6493929530858903093260) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342673) (lf 1071947978161979430) (lf 3342673) (lf 3342673)))) (node (node (node (lf 109960827576454) (lf 819740903416971292) (lf 109960827576454) (lf 109960827576454)) (node (lf 12550791339) (lf 8265123215508996046876) (lf 12550791339) (lf 12550791339)) (node (lf 51132458688581) (lf 1053965465221333078) (lf 51132458688581) (lf 51132458688581)) (node (lf 974899) (lf 7674593213570546450452) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252833928) (lf 1026920779927552054) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388643) (lf 1008926169741606952) (lf 12282388643) (lf 12282388643)) (node (lf 65427317907527) (lf 8781316786604770230280) (lf 65427317907527) (lf 65427317907527)) (node (lf 3547567) (lf 7674728322658879438870) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539944263818) (lf 1117002668079775816) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1564735) (lf 7379562422871689527354) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 8191147077034557440008) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522869) (lf 747687704002871332) (lf 3522869) (lf 3522869))) (node (node (lf 123705863938193) (lf 1117019160485757030) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571875973) (lf 8486484164185122619456) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941383) (lf 7453205258689818394636) (lf 135805726941383) (lf 135805726941383)) (node (lf 3318163) (lf 936853188446388286) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p37286 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc28dec23920c946ee0e680d2a29b453413e51b980c6012403d471b8966183a05ac71b016946de024908ea36b111403d51b381fa464625480d2a21300448c8870c8def1bdc04e413b8276005c88451b181e206ca27fc4ff09fa41a28d7d11f0e0546b602d80890dea46528d5c8430f561ea41d951a987a2463a128c2510169444615d9110a34f154c83451a581fa468a3e2c85f0f89468e04782c701a511ce04884728e2b016c05a871510ba1c0c03a80050f65468607c820688ef024423b519f80ce0b24069519d8862130a8cdc0330139466605f82f0a32b124402d83d12329465e02d91958856104a38cc7190169464e37b80988e331c6438380748e3f1c7c05a5191909a1bba8c7c62708cd444e38a80b48f67444c12747ad8f6621743d683f0908f2194423868ca31b014c095512b87560bc2128d12b04a11e6641887988e471c8c398511b802202d488d86ec8edb1ffc3b65121811e44828c5c109231104fe032813ea31301940ed813ca30707040429182a30b019408491848f6321343d85187821245428c2c1cd02791ef63ce87bca3070e1c0b2879b0ffe1cd237bc6f701691c5e38b80b4a23b0d4c05a911d02c946068b783b2a2ff087c894427986a609e28bec54909aa155c2975177819a45da8bdc08704f11e2e432878aa2f320c43b5517781760bc28bac0f905e145ce3ef879d0e25105e03484a707ae105a388c76d0ffe1c428b8c2c905e145be42987a2a2db1db400887ff0de545ae1648258a2d31aec8b3c6d110a221944314761907e1d828b2c0bb018e01da8b1c065021204fa8b0c4d10b051fc643287f08f3f18442ea47898f1221bc3cf915f85ce0eba429c85510a51c7638e80b4a2bb0514185515b85ee0c2a380c7010f11456610083c6a2af0bdc184515585ee0d643c4886f109e1aea8a9c4ab01a5454603281d9064e04ea8a2c2f72289453e13d914d816a446c3b3476590ba1d928a5c2190bc2094a8a4c087016a44ac8885147909a1d52383c84d0e0d451618490e306b1450e4378788a2830c2489fd0f90d7501e602380788e17217c38550698d1a1b448348844a22f1a3488b880ea26f021c02f8219226e09ec3a9912d90be1d9a895d12d0ea91d6610083ca8ea3017c89b46f78e2a217438446f58f7a02d437b871e8dd71d443ac86eb0dea1c0c3dd912aa27b1c6405a512ba25601d289dc0b508261c643dbc84d0f6d44e63ac87ff0f7544de10c824ea26b0124845513381320bac385913190be1dc203bc04700ed44be04884a501a51c8e4268722a25b213438c512b800e104a894c2d500ce0c9412c512790621cca892c44b09d5446688c8750a24721743a8472f90be1cba890c2210515447e42e87b2a23b1cbc88dc85f0e2d05fe046817ea2332174381511790de211284cc0912131445637a8758904b219441251138eb202d437a871c830702340c15111843209320c1c1110305443e17580b50ede217438a510d80ce0b5410f825880fb018c03e483d8cde1bee37d883ca21701a41eb841aa0f3012c83c486190c21b42884c0f300ed441e04681828f0f12cc2c646ff8dfe1e1a871d0e30f114416114822b0d35440e09b8d18a203185436150ff8aa207a42c150fd8d3e1ae287dc161032943e6428877790ca1dda37cc8530df21e8c1d750f785ba0eba87ac6a508161412879c4df09d9439e368858521ce218a878c6af06861b1a37ec8090dfa1e9c1d850efa13a00ba380c7010f3d43b60f983b0a1d71e7c3c0c86f0f0143a61739074a1cf219440250e583da0ec23bcc77907621be43d150e390de1dd2870c30b213f1b4484f8778a1bf04dc18c50dd85ea091c18b484990921a323f7c7ef10de1ce286dc6ab0dc11cae37e872aa1b301cc28a8d18a1af1fdc4058790a1ab21bc3f750d38fde21bc42750d1840216523f0c86f0fc1433e39e90cd90aa1de2865c029005616da864c6a90a2204dc28341ef85d207bc1d946e987e200443d6885d0dd1431e35c90c58b0213464298855100d132626480bf09a1430e111822106dd43061c9836aa17f018c07a8076a17b0434095507b87be41ea85dc091095a0f7c23b50b9821204aa85bc12b0052090a85ac37506dd42ce05d80bf0ae142c60ed85708f2b21743ca50af86f21b52856c0bf019e081a855c4291b5142a6034841680f3018c07980788f731ee4392c8310e49429e20c85f58bd617d434d50a5818a032c01750a38b8642863688813213f2154433509d8446089434d509b80d212b420b5099895e11da84bc0690d861ab420f5095896e034a849c4a9212307442b8508f81e6423603180768ff721743fd420f8172031c1054209841e02ec104508b80c6113403d50898d561b1a843c58b0952133a842c2f1019a082a841c06301ea01ea840c063089601ea83fc0f907820bc283ec6ab0d62186283dc091095a11ba83bc09107b241da83cc06301ee112403c5077894a11ba83ac6d1075e218c43287a08d7b1a8c28e86bca0e70df436a507186f61b52837c54b0d961184836c52d20d71b443f7906990de2182833c6cb08c218ba832c6bb0b7e418e428881190ca2042830c6cb0a961184299505f898a131c069505d8d42145c35e505b823205f282cc6a30d79415e27084e3005d415611382cf04c1414e2a486cb0aae135429650518a9e121a827c4bd0982318a826c40b086d) (ReplayFast.packedGroup 6 0x12c433486390d360d8c49c86cd06b64a0e3c986d0a5030214044853309aa26ca93fc37f076149e61438642905720ac93c855120e6226293cc82b24f224e493ec3750da949ee36886790d7149e63668085010e218417b914306b949de1b986d4a4eb0a1c1b45273a22649c2937c93924db0bdc1ae482ba4da20ac937899524e302240419264a4df1f4c93789ed0c9627e4364884aa4df499c32689f8a4cf0224043925a905749b4044808310561f54933526d8a9e2652935c853104d49a68b386b8a4cf2654932c4bf0911498e36d836aa4c30214041925f83da065a92ed17d0fe6214c35c525b8b3618c292cc4b10cd1495e3e9873ea4ab022c07680d28e8f1d1c04c525380a20292928c0530485480e07d9202a49f1c2c3da51af882646bc03a524d8b5a1902925ce330bc2389a924c0450149491e2558668a48b14e482d524381ea42060259080a483042c0e5819d02f548fe06e803f090a02728f7c64b23dd48f60bd817f023214fa91dc4f9027148e60ec813ca39f16d48e745ff8a4615c22fcc5f90bfe1a6a74fc4df0a89392e725814702aa3c22725ce4b029e3a7a91bc6b30dbd0f8e1f183e10d35447604382bd2239453604382bd06a6453291ac2cb076a48a2919c5dd08350efe1df86d4a4630344266522f90621fcc296522da11e073400b813ca457073409e522981fa0bc2900c0f92401489e24a87aaa44b162c1065223805204aa910c3bb0da9487e1888140a43b43ac1d7521b8cc21b7a90cc0f52295485e8a88017211948562d385d2a427076416583b5064e0ea2908c549108946ee03291baa41f0334102520d81fa132a905c3b924130b2c8ba520781f2132a902c52302d1480e2c5820aa4030ee417851ff853e1b528fec1dd075147ee16581dd236542560ee9094a3f316b432351f78afe130a8fac3cd082147460ec806523a11d1e3858746866b148c8494331866a0cc434d51f38966107a84ac2d9212947c6259841ca3df169c32351ed87ae47ae25990a8a33700cc06b919aa3d30bdc1ab51e7890a026a845c0f72115479625390a8a3c70c243bb87a1075d47862f8841ea3bf03b410242a185460a8436a51dd87ae42a28edc02d0805474e8e983a8a3b30f5c20f51d7a23244428eac0492119474e16c86dea39b09343f4c31106890aa6253841e854b0aa436982a48d1b1fa434651b5864e46b60ec8140a3531934155519d807a08548cdc0990e2209ea1eec6d10f520ec21edc3dd07b61a6a8cbc1c30f55463e18b87810ee94556079914b808e42328a2c8671012160289cc2b504c644ca89bc10922ca04f2899c0db007a429a889c7d510cd42de084813c867f01340d291cc866f0cdc349833ea15744e420950a7810644ca37bc0830ded1ece02f87b284a3017c12850858d464552828c069214d21be24c91ac8dd701843754279810e09e2436c0e3233921ae044918e90d302248d4486580c2452a431c053216d217e07c908490bb01a48da48558926465a426c0832335212615d9136907f1b348a24835886a42aa03ac05b00e918be364862e8c631b24318462d8d9218b2315c6c90c5514d636585348a631b2c298452d8d9614b20b2c08502c9093602f824c813b020c04e427b810e09ea0b3c08502cd05a6042816888270184209409981060262232c08908c910460308410882b018420a425380be094a127c05f049d04e602e813888c70224231409b8106026a04fc083013d20ce25f905084fb021c13e44678112119a1abc6cd06ad14ce36585328a5f1b2c297435f8d9a0d7a1aec6cd06b90d6e366835a86b31b341ac407780ca01da418c8551091207e42a881e8fcb21543f247bf90aa1efa3c2c8550f091d7e42a875e90272154409480b90ca218a3e7c8650f9d1cee432873a8ddf2134377474f909a1d3a3d5c85d22251ea63d587a88f271eac3c9477f8f561dfa3b1c7ab0ec51d0e3d587429013202c40447f790161fda3f4c80b0fd11f5640587d48f87202c3e1474190161d02414c83f1051208641f88208fa720fc3e947c1907e1f0240ac83f10291bce43786f2904721bc411481b90de206a3cec79d106920063ce88008fbf1e743ef47ff8ffe20ca3fec8310ff91d2641887488ddb217c37647af90be1eba3a6c85f0e991b4643686d090cf21ac368486390c61b42425c8690da1211643386d08d1b212c34646f3908a1a32008c6f300211bc637880108ddf1bbc00846ed8dda0042888c05f222145ae033916aa2fb1b2c8be51018d5a440285ec0532179421e07d908688df0244237425980ce0962238c09108e111d6048847484c3019c130425d80ce097212dc06704b5097e033825e8517023c145441980d210620a1c065028501fe031807e827b019409e407b80c601ea82dc08d20b505f6046817c82f702340bd4181811a060220dc06908351076034841ca1370f7c84d50838092420a89ac0f7226941560339054a3a30b648a94cf599ea063466d51cf8b6600ba8e6c0ed014b022c05251cb839a05060328140a2630adc07283ad05d504ee03281cd02751d9e8988766a127162c84951c9808a03ac8464733810a1cca20fc069083d1cce0b4873304f945e61ba836c8e6745e439951c781f6132a3cdc7ff0f351d563aa884d0f2d1f2e3ce87caa17f012485f51c58e121cb642e872ca387020c06d803d0131470615691bf81de)) (q (ReplayFast.packedGroup 6 0x20ca468c6530b3e18aa457c3f707fe00ba322c091011e47e2062c87f2112030c338837910fe0314048808b011e191430d91ef0c9e19a415682330186009412c88af1406243c46e8a07048e194c7e648af920a4c7c35d464586f221fc048808b011e24d445788d123de193432388cd05560ab4322859705ba08cc328866f121216fa468c8d1018a030c46b86690ca6407a457c90506f221fc06280c30122023c4578fe320221aec428881111c619a44fd8627203d238e048808b011e47bc326864713de0ab42cb82330b7d22be061802504b20de443f80c511c622bc47f8668915f030c012825911c622bc80f48ff915e0244045808f23de193447f82ab055a0b74119866f255e2426409883a915f024404786510ca622bc48449358186009412c887f1406243c46e88e3848e3f2a457c64d0c8919c61bc887f0122022c04788e3054a0ab416e864d0c9e22bc48f893f126a166c11c85bf1f2a38147c2881108fa189c41c867091c7238c9ab8091011e4d6c49a91ef127e1b249a98e4312894d7e08e830ca6bb1aac362535b802a00942dc8242a6b30fec22a5357a6b224bc49288830a9a4d5a9acc54926af4c9c49553558aaa16129a9c87f21114d4630985d2a69f0dfc370534d897a19b29a5c59920d14d26048808d0a854d1e15d87aaa68b4b342c153438d9a45a29a0d13f22b54cfe2b886e4a67b21443bb915aa6770c2c99cc77f10b61ae299bc6510dc14cd6045808f05560a943279310a66716fc998c8150ef54cbe17a812306154cb617a830aa657022c04681b0924b0dec045808d12494ca617a9140920b1a8c34f8904a647427c8ab531f90a243663bb91569c871a8c8b4487f90fe0d2a71dc091011a15942a14925840206ba43fc87f06f61b5400a80252646193c12148f788c218aa44dc59b0b7d223e230852c90ff4c7c47b81230046005409580c3004a096405b908d10fe21ec447813721b2221c94a9101112e090c44d8239048e3b0a47bc023002a04ac98f808f011a23dc43f888305f60c2c3ba8781111e0bec99548f791ee008c00a812b0186009412c80b7211a4c7c045808d1c8622bc49281371c82338471d826707823912721c8f70046005409590f3265123de0118015025602dc846931f0116023c04688e31c860bdc185877d0e824cb42a688f6a65b4cbc996814b19f123de87988f6a65f0534996d0f3032a058447b4e439c8638ec1db8e48a6571aa409b8e43063138ee71d8dbd031238f2994d31f0186009412c82fb011e023418587752652390c09b8313134e058472a4e439c860d4c71d532985f61e048a1835902c2269c86fc6a921bd4c9e048808d1d3d4c96045808d035d4c8e1bd808b011e023415283c1035d4c8632790aea63f03040118142a63b155429745e98bd21a6a98dc84b0df619b298cc83d10954c5e42588150b794c56414862ca6270aac06180b705e14c4600a802504854c3e946862ca61b0c64983d3070d754c2e366880aa6131a8c18c86b9260f1bfc42d530585ee4382981c81110161a042df4e03831a380a980c2cf044e096a97fc2c925f14bf633d86870a0908be116822f0d354bee04382b30e394be610f825aa5ef02ec26652f581fa133220ac5e108294bce2bb857f1b614bc60ea836502f54bbe07c92ed839e034a975c0f925d3074406952e7896a1072972c1cf05960ee41d452e3a0c61aea970d26b0c594b7e33792dd8df6215a96dc5990b3e2dda96ccdd7029e36f296bc3450d8d0c7607d80ed1ba90c5618a867f06394b5623e809aa5a714a423152d1886a10c4780471181321c448bd52cf837e041c0b252cd9012219a965c08f05a2034a964c2d504b14b1e08b9106a58b015c2e78242a587015c01752c1842a45ea95fc5af257b1ad434d476785660bac3b3917aa5770acc10a827aa573034405f825b003201ea95bc1d30222050a95ac1d506ca0b441d452b3a19a1e8a958c39105fa0da2957c5990b7d4ab640d880ea557042c0bd52a989be13aa953c0f109994a9632786d4a547204c41352a190961bec33b529f85ea1dfc184529d8a92160a94dc6890b794a6626f84f0a52f05d40d8529587f613ca949c84b105218c23c6c78d219a456a948c28721694a3e2aa8540a517169c320528584020f12940c74110cd49be4028580a4c30fac2754a0182ea15023d7c7af0fb527864f0830a93f316ac2d4802e93db154493049e18cfe1ae24e5c4df0a7d26ce0ba899589be150249cc6910a7d0d6e1ad87f90f261fd4414899513f2499c4f6864f127126561ad87f90f26193449cc6d5010a021c1ba926e92070224043862e913345bc1d8482b83fe07e4069435b905627844d98085010e4a0494289cb132a154c44c84df0a8205d449c835b250220ac4f089b312064a144e5899509be14fc2a988990f1a214c1be8a010daa18cc36f4a018d3a1aac35d8a00a50b152c4ca49b3810a02242aa8565139626cc26a8534920727e44ca882b13c20214043854b0aa6272c44c856509be14fc2a0817512724a141adc35b06ba0dfc17d86e30d66240a942c82b13c21e3c4149267251e27b2940d281139620ac4f08565250a1a743558a010d7621443e7928b13294a3e2c6859109d6129407d83fb09954a36414884aa5170224041928989124a1e25c858ca50b20ac4f0856509be150429f8085010e1b8c36f837f05b2) (q (ReplayFast.packedGroup 6 0x23f29fac0631dce2034034806700ca0084009842121121aac36193f521e24fe468c8da51ad2108c6ce93ad1f52100a9fcd0f100d2019c032842b27e23c147ea83b7204601cc9fbc313114d4fd606380b9041a4fc406380b9041a018c6a180c9278213044ad82f127e70b9c6be53f180d201942158f05273f052c7b44ee7901a3b9c81cc8c7097e22e27facff51a0e05346994ff580ce01940a781571d613b9e773880d097201a40318ff51fb6115c36090889feb43c43618fdb1fea4e7a773c80d0972031c05c806900c6004c00f820d1fb6115c9f8861704863b9c81c53f1897201a403184570c2e276c25f89909dcf08e405c80c905e201940318ee71a96053c7624ee780d2019403182671a0a3b9c6a851e385ea478a9f7c7770f424fb617383b29f5318444bb84c11f513b0e27d8ec2a7d708e44af4ee789f63b9a9f4c06900ce018c6b18f799ef209a47d953e780d2019c0318429086a358a9f2c4df0ae13ede03380631ace3df41348fb6a7c708e47c649778c22185c4bb53e184c609946be4f8da55e3af699883089aff0f341f8480d818e35fc05c820d00ca018c4068f8d27c24f8c0a68d171d7a34729f1d3e10d56018c6a08ebd0d854f86032814f02ae3ae475e8ebe9f1b3e349f08f6f1d7a3dca9f0c06502963c2c75e8f129f1b018c6d78ebd1b6d20366bf9089068a031c05c820d0d5603240318013003e090c81c8f8d27b220346d78d432782098c9148d7c901b019c0328265118e22c49e085871d76201440681470eee1ea418583b105e64f7e1bf8340a7b3019403193d59d92355c0a58f389f1b031c05c820d2072004c00f824327b24f547c653dd99ce052468253db84ce05547374f8d8196032405c806305e213347c682671aa94f664638511117d4f56132826327a94f5e685814919d94f5606580c90172018c17884cd1af540e6009801f04864f4c6a490390a22231c11c89daa7a7019c03280631ad24f4676a814b1e8535fe355908900ce01940318013003e0d0c3618d7f273e35a47ec8ed51d7a090c7bf814b1e860f047dc826927593af606580b91d794f3e033806500c64f3c68381551c814f3e0338063029e05246744d4980ce01940318d48a79b1b2c88b539f9fb6185c81c8013003e090c03380650a2223e446389db026e08e476150398026007c121806700ca018c45f89ad047235266a4814f1d8535fe35586c321120d0c6bf8fdb1feb18549e693c89fb73f6c4d4851b12d93f6e288851512e13ea647c824713bd35fe8448343019602e403280630026007c6bf8d191b5e4eb4355939f0d8635f41318d5704863af630b84ce9aff42246bf80651e160d0c9d682671fe60f040a58f6e9aff35fc06580c70ae21aac36184df09d6111c9d14d7fa112019c0328013003e35fc68d8ebd1e223f6c7fa8343275a09948258fa90486185c81c4ff59d7a01947888d7f1a36031c05c820d02963dc275ecd7f1fea4f3c68d8065018e02e410681571d794f3e03380651fea3b5c6bf8d1b21120d0c9e686ad0d86185481c53cd8a223fde47c89df048e231a7facd7f029e346e034806500c636d468d84fb1b4d35fe032806700c635fc7ed8d6b029e3b5a773c2e712a135fe45f90890d561b8c6bf8ee7019202e4133826505e21aac3618013003e3fd47c893a30c2e090a773c065076a22fc1338ff7029e3b9a6bfc6ab0d861b8c84480631b624e8c91a86151afe22fc4d882e7048e25441a188eea073019403480cb0172133c8238f0d207210b49e5c4fb12d94f264d888ef048e22fa9e3cd8d029a34329e1ce61278633bc0328063278b051468653c380ca39840318d389cc339840a581511c8d398673081471d694f0646381f3116136061318d80a77f05d40d653bd92e207cc4a453bba19a201a9dcc13712d94ede14c93aea76b032405c82f0a7670e4c1b983c6a763019c032839f05fa0d029d7c29d0da94eb645f8137114d3e1e13382651f0d4eae45a897791d2091c4bb53a980d2019c9d3c5a50c154e96009801f04851f9e3e087e6a747032c05c84cea743019c0328395066d4e7e06592f4a73b0ad43d946eb8dd6093a9cdd0eb07614e6634a869904614e5e145939585fa4e4e1ba836aa723074c09e538f879a1094208536f8586093a022c04526dd4e3600d8021004e00b49c5d05709dd1f1e23183f10f621f1a20cc4b508314e262d68648a70f3d4c1338f44a70b033c05f820ca7070f6423747358d661b82388c539220d0036882825880070d4c39a81650006003438847358e6a449c3b6870f04f2001404c538186ee1b529bfc52902d11c461598710a6fb06fc0838138a6f701740e3871ca6f30edc1de8368a6ef0f9c34d5375803204aa9b9c2bb04a54dc6291818506a205840bf8d2ca6df03ac03d536d83e64dae44c86bea6d30df40d781b30216441a9b3c4b10c720f9c23853659056164a9b1c84b105218aa9b0c8290fe94ac61b992b09ce739cc73b84fb1c7d4d6e42888110b794d5e2cd859f18c94d4e35886de855311541548458a6a3011c03e529b8d5e187436151f98b3616f28acc6b3072a1b8a889c3ef0b79381670288150b7e19ec34486bb21f20c32702c77b10ae0c344fdc67f0d7527be26f858b0a82490487949358da64562482c29323dd23fe2d29350891b212c3e9848c91c7433440988dda5360c2a419c54f2226) (ReplayFast.packedGroup 6 0x4bc0319419028e05246c65419a7ce01940318d0d085a3bd29f3c12f27ce051c034842100ca3c1421a940f1e05502e8168431207506a60d486d4a80b09947c453ff8322036404d53fd8292344a9f3c12f00c601a40328d13029236929cfc3eb25314e7634884eca6731a542785207a81e345a7f6c5a50ba53f6e42b86be99ff33a42f08cfe9d47084c12648718efe0c3a267c6a10d7104be267855500ce0194031801f240e3a8c99c93fd025e3fb424f92f31fb635f46d78d191ad203a415a84230a023674438940526f6355c88a821304c609341898d970b1a031c05c93f928153f6e2aa84210b1a3f6a7f6c06900c615540328da31b4a344c2ba84f90b1a26a2097c06900ca04bc9f3939d086a3c0c7f684f927fd4e76034941727ce1554032801f206e3fbc782843120565014a0c858d28464e7a097c06700ca007c24f92fd084e10b421590311fb23c2c7f99405038e140407082671f4a21c40368213273a1024097541d8d7643e687c830aa7ff099c45f53e5a7ca16429fec06927fe4ff4216940d88563a829ffc06900c6503467952078842481ca07933980d24ce49ff842d283710ac80953ffa0124fc621a9006a5e7018c97e93ff085236ca903c4cf0aaa1084903859125e54bf621692fca5e710849d192f327e23f6ca05c06500c6350c6d78d190af2500628089a8a7e30194215842d28023dba979c421274601a49798fdb27e240da979c55500d201940318d3d1b4a4bcc68984f913514ffe0318db6a5fb10ac82452078196031c05c83c1041a481c2c64cfb84321eca267ccfb2816133c97e93fea82b4cc42e153ff9d4610b4213842b084200840099049235e40c2267ccfb099e502c03480651d464ffc21a814f1e054ffe034941708420084009903708624ffc815475185761d42a05c4cf19f6108403480631d4650546d28da31b5210bca058d98a82b018c2108021002650546d78db708464ffc6ce541580c6108421484251b66366ca05c02100264ffe2ca93e5235f46bc36a53e5803a004c0d3812aa67301a40318d871b1a10a46c5513fa27e4cb297ec01d00260df4095503d8c9a11c26cfc17505fa0daa4c5c6b32761161e97e85e48a074ce48ad44cfa07a161c40689e700d2019c281842b085a133c9f289df27fe26a435086b910a2215c40886fb28161ac430786510cd9140e81e8587101a279c0328063283a34646cf89a90a061ae41f588570f8210ec25e898aa7cb102c4d444cf884e10ac21080cb0172133c818503da82a032c0638069283a40f49f284eaa82b161c67d806900c6007ca0a84b927ce5074a0d5423818e02e40348207041a06140d283ab227238aaa0ac58719f6032c05c8421099e5052a10c67f061550762c3880d283a279aa0fc8510eee4cb2a0ac06900ce018c00f8fd3282a368aa0ec5131351506e6d29415a82e5014a0a9418a7cf01a40338fd527ce3f4aa0ccfa1086a3e7aa0bd03b086a40fa67dccfb00d2018c6798ea327fb3a6421a8e9a9d471084a074cfb99f610b47548cfb0b0e108475193a3084e10ac74a941727fa39d2a0bc0671cfe505613288c69d47108467d842d08563a8c75080650b16393c0a58e689d473a8ca07c0cb0172132a67dc06319f61084a078fdb19f1503e031806519c2503c672814d19f1504e10e821b0de5504635c86f3109d503e2c5940d99f210a467b540b87d6165c2e285bd13b5161e2b98586a7f7091c46d4587901a4fec2c354078ef61d8413645878982161c21080cb0172018c2678daea80716942ea4d819b0235b26dac89f03da25a26cfc0cb018e018c27584df0ae236d42128d9e9eab193c311412f856a016438e9115025e09322c3c4c10842500c2168f550d7e216440494070b0d50262cc85bca80f032c05c8065099e50060a58f0a9eab500c216842728023d542608421101a032c05c8067003e133c7ec9031280a3e9413288daa80b173c9285403901a4fec260842128054ffe21080cb017210b49ff5403819602e40349404a8035004a015405899e40daa01c80d27f601a481f5401885a130421080cb01724ffe26790489eab130421080cb01723d542678ea48c1b1ddc18746098c1a1a3c3044f558982108406580b900d23d542678e989eab13042108427085a4e8c74a8f55101a188a862c0c7017208327aac0671cfe20342e78e7504ca236c45c86bf0a9e4312776ceed02963d529fec5cf27494fee28c850d13794fe61db820ca7eb0f4423153c390a24efe3bb8308a77b08e48ab533da67a1afa9dcc18919c546be2e584028267031c05c820d026540e63bc915a800b003c00291ae9f530ddc9df413380ca018c9e1412f826604bc88d46c58d5e0d0c3624ee7a54a090a406c80d12ef1aac361480da0724ef487893f51dce2034033806527f223a44bb8fa927723b529fcc61712ef40e49de89771dce019c009801f2112090c9ec93d31efe0f041348fb8a7b3099413393d907823e3a81cd03910194ef69de93c1868a42229dec97727ea3b9c40686af20721b0c06380b9041a0324009801f27a6099413393d90486185c9de82f11ea125de9fa8ee70192031c05c806700c6004c00f8d6921121aac3618977041a350c9de861705e235f41218d5704c64f024bbc06500c6346487893ad21e2019c0318d6900ca3464009801f12ee090c6ab82631afa0ed46cb83130472)))) (q (q (ReplayFast.packedGroup 6 0x12b42385463a8c61b8aa69c1cb039e0db2a68d0b506d207540be54cfa14216fa9e1c2f527854d8e364859b26c55336356860ea997456c18582f5165153262878c76a98f524c35c54c58122415c27584ed07b2049c01754c383d24b32a60c1e9149d13462c184d10d7152fe085812aa97b49042c85479870251e24bdc12f12f552ee0978948a86b1a84a1a54b9805200ac14580d108ed529606680cf294949be3f8926ea96f06c4a5ac11d061552c601094b0a303460435c54b38d461aeaa58c0cb08ed52be35885a50c1d438e87191e8a95b1b3498254ab89620b4ca5254a98d62183aa53c611274d5296145802d08ed511634f944511a1527e179949ea9470ceca50c1d3022205f2a33c39328cd5086405884510a24334a1086baa93f057c9c954978c221694a4b549d8b324c5a7f6c6111fd9526e41c866ca933166ca2a54978d5a1812a4ac7750611524e3068850a9234acc1d94803a1aa200aa47c01b0485523611c8e04a917007c064828aa9130bbc15754878b12521626886bea907102c2f254819062209c31850e58f424392a3fc0c9005d51f62058e9aa8f71dfc185541fa83e4162a3cc89920b151de12085d8a8eb1a241855473a19a0c2aa38c1cb01a551be119830ea8db0b1c178546b83da0652a34c227059e0a2aa33c6e50dc61ac43755461817a02ec145802902f5517e35586e2a5271b24949545d8d160c2a949c59b252551268b386bea86b143c934543383da4b32001c2b700054db628e936ca23b070488e514d83824532853c0db214d421636690848deb127c37a543181e601fa437c0e310dd502e34b9392a7ff12e4a0553918c9a50c29bfc03d01394bbe0e1937ea477071c91d4415894210528f3c0dd23cd4a2e16592ee84f30af413c486b893a21aa434c49910d1219615f8864845308a4a245289892250d2943c2c92865495e0eb9424a48b00ec9ff5217859a41fa901c111272143060e892029f1703d490b485d81ea2172426c0d7109935e61b990c09aa7192c945471183ae1c423d7c5ed0f5d32de0eb924493cb154c4c649b988e611c426f83d909e100162f08004917705d42a1489d82ea150434c836e8faf0214043926c8f9b12dc16980d28c5f18bc6a982671f1518be13182651af112263e6864d09121f4c3eb87430c5e22ec44e862f196e212a45dc0850106048c0cc47d1897e1602244c62f010a02242aa89b9091214c44e687d11175122631788bb010a022404187f50ff21f4c3a192710912279425c859503be0804a2e49b98c9a26e2663c11d09e126e666389b90c5e22ec44e92870d9627342b29256a50f18bc45d80850112020c368884b0e861f4c0cb89ed0912077c4f284b90b29331e31785551176021404480830c9a32dc42588610fa64354245853107d64aa44e64cb78c9a021404180870d961b344e6893d02ea331c14b8cb68fa349c43e849b98c5e19344b347d18aca27923e6c7d113721f3431788bb0112020c94387d328cd4a1e9388489250e27924dcc64d0c5e22ec44e89671372495e4f2927124ae27b24dcc8bb010a0224041858d0b2212e40ef848924ae065a3e6c9b30c9a18bc3e689e51176022404189cd0d96212c3e992888f9b18bc45d92710f9a435432680891372414c4e647d18c5e517c4f288bb24e21f4c3e8881328c1519ea32864d12795196366884aa8c3212c3409460a8c71a4c1b454618c5e1934a2d945511a9517e31788bb010a0224041858d0b2212e40ef820109121f5c3a1864d28bb065c44e545b8c9e19344f849e58c9a27924eec8530d75264e10085928c5f22ec04480871326499c31788d10c6219441ad868726a6193c2aa86c9109641bc3e989c524e215944ee54598c221b0a946c21f04b1264e364928c9177193c4c9864d1332499c2cd88271026515445d545785fa0ce2a2ac2390b7d514e27594518d221b0aa27c3950e695136164825e84db09b495788110eb9512e014801704855126190825ca88f087c12e5445a4d61ae2a21c5a70c961752a20c67725ba1afa9b9c0e1000946be34c833c8dd712c4169863d0cd1001600286ea9e3308649b94e03a35e380c78c540b8856502aa0bc6b50b4a181297ec0f505e120d697e8db3106a36da97ed2fd282d50fe484866e8e230464388543d84260b04126524981d64922a1dc1d7255543ee2a690faa8731a6c1ed94378b6200baa1ac3cf08f2118aa02c5f108313de67bc8267280950ce2f9825ea46f48dc1d45431850e0a9a3d7c68f0d2a4414164825a87131b341c447ad8e9a1d4a1f8c42f090a00fc24983cd07e21eb49c743f1885e121401f80dd0a220fc43d784c2a85f021408381bf22351bd6042806109ee070c37a938ea85b42bc102540f80fe01f405f801b21514d6e34f859926b61aea9f3c0c701720674103506985ea41a29b7c4cd08a1481e2f0936e825f04bc9f38421240e10b4032842b281e3c2a903c06500c6108468c8429240d50ae38580988e9f1c343a7823ca853150423b54278aca164a966d2cd0b11509629d817ca5f745ec3b692faa35f06440c38df8825f04bc0a3812f029246baa11c3b30b1220243d351af825e46bca0cc11d09e54bce3488699068146be9f38421025e506403181451a86503c97980210026508c1de91aea84710849f38063025e05146a1940f25e6031c05c8021002608141be91aea833) (ReplayFast.packedGroup 6 0x152c619566b8b36444ab34c1750a89599e6368461193d18163118604accb16342ca856910553e661f495a89f0b3e147cc86271f29598e2cd862aacc3152c1ee565f826e3bd2ab4c54b2ad147168e292ceacbb159450054838ca6520aa4dc8112935579eaf38860acb7445c957565986ee0e8c0b6836aab2b0e84aca8368acaf145c63d565583be024c0d95653826e32f2b28c2f321c14d8631593610a61593e2a58c60ab171b242a5958aac9b152c08e90e0aaa7554c2df54378b5e50dab25c17506d555f61f5957cac8f0474b235649ac4a45f27edcfdb0b7d54aea9584f0ab9b1554ae6564787d613cab22c1f3026e3ad292ec50f24b9590e35086a316b1590686a8530ac7f45cc2614fdb902a3f6ab1dd63b0d7d4bee15992faa8231a8ca08563d84e61944316563ba0c6226ab1cc1f31a86051c75d516f876245bc82e5637abce1dd2b1ad58101a51f8e18587e30a0d58ce0398270ac6305b4b16543f85ce50fc44d55f1903220443d48839075e57c4337562f95d2152c57f562da8be583c2b8562b868a4d72b14c813255d589e17a86a9106158960af81acac4712fc9665621828e3b92b0fc59b0c59587611c961ca1431b248505601ac0219dab0ed4ef2662226a75ecebd1135586e42290cd10260c2434485bea35746ac33b556390160dfc41c956321b5586636586c91931585e07981b2a62b212c2cd9314a56743b4959830aac2b1ddc39456138b3e1a9c3299611848e179ab07d0db096e517ab06c4af0ae1582e9b0862a9d3f05d474f481788c2121a3e1c8170f8610eaaaec4d50aae55748be560987c6107ab03c4bd090d54063509500ac0b185c4bb560389825102b00c6fb0f494976350925cabff1944afec55529e557ee06882d3267d57e61739440abef12dc2b855f5822a04faaf9c6b10dc157c632895ef86fe436aaabd55720a557b696e8676abd712bc23955e9894a11caaf3d0d50a5d579636586c918b1578e4048840abc31554aefc37f28bd577602881b0abb713542ab90c8abb3118483085310d0e1554315865129e5575e25f8672a9c30bcca7055d5864a0da2ae9c46111a157462f38837903620daae7c4af08e1573632886deab970b5c12c55c985ea4382ae3c2150dde1da48bd45d78b4a175aae2c5550dc51bc617a831882cb07cc1d94105820a059489386f0ab871b2c3648c92a57b169495e55c18d0a0c22970d2e10d7556fe17a86a3062d54062cf86532a0156f6ad48368a4df152493755bb827a0cda937d17d0aae49baadcc4732a0f12bca8354f7897e53daadbc59f0ca618b29bcd379036556d61bb959d06d6073c0d655b386d60db404795a8ab630234047836cab5f12dc84855ad816e03041069324ab57145c28f8c22ab530c0c182802eab4f152c93455a58b5608c23e8c54f0fa1568e35c95a18d461a8459954dba9b65632acfc393078956760d681b101da0832acdc6cb0d923282accc6cb0d922da293dc85b24f5565e2a7854916a1565616986e0ab271a843518b5aab2303442b8558f85ea1a8ca0e558d87261b8aac5c86121aa4182ac4c4bf0a9e4512ac3c3d908e156162ab926f20a5560e08e9472a9ef146ca7b545da8ba14baac0c1fd078d55fe269868b2ae9543e1c882fd2a1d55f626984eaaaf7182c3039579896a42a2abbc11d267555d6a5a84f0aae72d942a58b52aae3057c299556f85fa0e7c1b5556d84e655ae17e839f06d155a63519268aacf202cab2c7a10765558e328866eaac300bc1819438aabf15442a78a708fc71ddc3f1555d8fe6556e3f290c8aab30f6423a55578fca1fcaa83c4b129e5519e1b994672a0d51cea3986790d0a4ceaaaad06510a24efe34493beaaa719fc75e5551a9261afaaa7c54f0a923162aa6c73d0e864334368954b8d0a0c2aaa4d331255d51ae2a8946aaa8f143c28c8c28aa8b153c2a48c54aa87550c2a5854918c5550e64a854f18b555061a583c4aa7f1ad42d8869aaa7b326c2a48ca6aa7754ec64a854d151d54ee2a48551150d54e68298c86aa6f01cc0ae553596da15245b35533aa662f9c2a58bfaaa6715242a78be4aa6331742a58c8eaa5f152450a552d8d2e0da2a95c3eb25c554a683186b8aa4f137c27590f307b2549602a84029517153c5455473a4d2211433f9472998f0fac6635523a6660c3aa90c2fd07360da2a8fd51d14e6153c547551d8aa61544631551baa324cb2a8ad5150a9e15445365519823a43ca523ca4717ce154c5264a478a9e154452355178aa6285aa8acc5d0aa62a22a89c05700a613c2a88c2fd0d5e1a6aa87c13d06811be637c86baaa1b0bf41b852e3a5c647e28f1c23923c5428685091f8aa17096430755098efe5422a08c2f52821542633f8308a8eb51d431555078726518a8b5c01922d5540620585132a0154160bb83a30a821a443715501aa021ae2a81c81b109d540642b88210bc953fe0ef927ea9fb166434f9064a9f70bd435386f2a1ef0dfc87b54f9a6620c3aa7bc1f3259953d629e869aa7874f0c82c54f38d561b7aa78c69f0d7553be17a8308913b0ddc44e537787ca4dda438c8710da14a7e94f86d0a9db0dcc17e839106d553ae3488540809f013c05254e985ea5382a73c1ed07b95396252858ca9c703c405254e184660c22a6fc4e702f21502a6ec239255d536e3498d78a9b3129423854d7873e1acc37154d587be)) (q (ReplayFast.packedGroup 6 0x142444549b78aae04dc47949818d3a1acc35c88510f1615541bd8cbf130223bc2ab88f29303155434e86b910a21e2c1bd8cbf104a04dc4d285491da22484a6d839328c6276c37282730c6a19444db906713013b4634e86cd24d1249e4908557124d32fe35986b10d22280429f85410daa057c31986e506fe32fc662813711bd331617b8358997f23bc84289208a131474b75438993ce1a7435886b3071223bc17a93c9260e0c6a1c4c6b10aaa231c2ab83891dd227221c4c8c70aae156c4f3850f0aaa0eac34e806500c63b4435c884f10b21e043f088090a12102c1c482f506364c242ef82470496504436686cf19664cec1c580350f2e1c1c03a815101c616221c4c69d0a1e1acc35c884f0fc2142442887770756019c03288f3200e3b5434e80650bc2177c1c486f30db233121c4c06500c6177c3798cbf19660c241c482650eaa50f2803c6b30d221a1417b88df140221f42a894348c67032c06486330cd13b4646385570aaa13f4774806900ca019c76886b311e63ffe12388c29dd31a4406580210a7e150481e89da9d97109c81949e78d56278e4f186b30695278e359890b0d6227fc46380cb017201a40338065133a133425f90071f8a3bcc18985e11ffe1b6480b49db818e007493b86d506f605ea4d4c147028a35124b8c6cd05ee1bca47cc7770d9a0bdcabf86f2918f23e4463495b85f60e0418b492d80d2019c03286b52da21a5c1a048f992b604bc4b88ecb13ce49d44d4861313b608e477489e30b36226c8de88190d461dfc47c9157131624b2774c95b0cbe3ba293ac6b112b53e8e1ba927493533b2c4f3895b00d2019c30593a90b5a276c4d489e29d9704bc4b8895b00d20194009801f101a277c30a89db048608e476594011f453fde16e823304c64fa24efc5a500d2019cb49495b92b6279c4ef812f12e258144ed85990472515440c877f22ae24b44c594ef11f1256e4ef8ee90ca21a7c35d88570df63fdc4ad95fd85ce19ba7fbcee91fc3032c0648fb3acee19a2774d5fd1dd21adc7d989df0d3e1aec42b88211fc2194c4f196771dd13f86a278ff713be019c7f085e70c36167c4f1864b215d4ce632793390bb149e686282872a59431632692789f6704bc4b8806700d2182430989db1dd252a4a27859711f21a8c8de4ee980ce01a477494af295216b44f189db0c1204bc4b8861513ce26a60978971019602e4034806313521a8426692e307d61142774c95b0172032417889df1f6643144f3869f0d76216c3d48ee8ae230fec9544fb39f6657f64f390c5abfa20327d9c0b901920bc4033895b05ce01a47d980651d9a431427d89a8a18b256c4ef869f0d76216c3d480b901920bc417380671f723ba6173806900ca018c7748d771dc243140a58f4c9dd3019403185e11dd2360c0a583b2ae1f0fec47f570d8c065a9aa55c63d29554e461ba9390a6ff036c9bf52718a9e49c2b65c64f2d954f6e13293daae171ab4a2c57098bc242ac9035491a922456ab83c2ef05da034ab82c54b10895c0e1c982ef078d16be2d790a8ae031aac36f82d928bd5bfe1bc83c6adfb1ac433386e0abdb57b435d56fb82c214bab7cc5690b215bde23c8f6eadeb153440556f3a1f65bc6867915aaddf1b84169959506da045c0be56ed84065b9244cc8990d755bae091933aadd30f0cb73c2cd25d55b961cc839701a524d61cb86e1059a24d2acfc3732b3d5b8e0f685510b053a3e74796e19b1a051c77a56df851a0db2a44c0a129115b76025807cadb702340488544adb316a41fc85d28007036c001547f818651fab6bc5170a3e25ba300c6010d355b561bd820103655b4e2aa8590ada31ad430555b5ab5256d2b67c54f28695b3626f84e3220d56d6ada802ead9716ac11f85d4ad93072c88353c58602441a7eec02f02e256ca7d5cfab1b6e09947ee432d865a1a6a730ce611a724f1467756c788c22b42ac2c5492b095b161fc938cad875b0c5da854b17415b0e2a4854f173d5b06046808f06dd5af604896bcad0707741b5417382e65a0a8f3c03f23cd5afe0ea91069fe33f5c6d682671fe15af61ec802ead775ae47348cf90296393ab5cd6b71a32054475d56b7828a051c6a156b585a20a2a1f2c3e508dd48e619e923906713e6634c86971f315ace16a825a82d73dcc6db814b1e25046e0b581ad039a046a852c4e702e64294b58d5cf0a89429629f854108e205cc852416f82de1502adac12702e256d2b4cc12f1a9a22d2a7bd6991d253e1e35a96a30d3535d62a794f69a9b35d46a68f871eed56ae28e95aaad5f0cf4b56c1150d355a8e17f96ac9aeb5a8c6ba56ad860200bab55cd1d0a0236a2b54c12f11695a9e16b825aad4b3fa481383531e615a3eb47959cad4709a41318d5ead4336447f5969f84ce3f2ab4ed057005e049c276569b8d320ce2b4cd6991df9413625e904cad33051c6cb4d759f623e1c6ba5697860e0f6ab4ac10d021e1a6ab49c6110d5a182ab48c30106715a3e0e881acad1b075c0d7568b85ee0bd459347798ef2455a8a6c21922995a2625e92a0ad0f2c3c1238ca8ad0b02840d753699056034c0509368929304bc4a482e711695a0e2738540ab770d3cadd5681898212fc60b567f85ce4c62b3ec64d20e559ee1be956aacf305b41b656778c9a42bab3ac4e508e159ce34c84eaace35054184566f97aa04dc597566d983a) (q (ReplayFast.packedGroup 6 0xbec1ac53a9a3464ac41a553a383ae05ea9b9c1db02814dbe04380851bdd38a624b84a11c511d9e10a8766a60f00ac20152b3805a00acb4b529d83be49d683c8594a4c70124121864f0ba547de32686d48f3f16943cf42cf844e0b3c12c5191a51a012405e908ca2e3278c12f8115019a050a842c0f522e1419eace81cd035940f625683df083d405e21491f6a0170f64ae745818946125c2c049018c962402803c4a30cb93ffe02e805f06353ff62b285409fc30b5c12f4f718ac6539429f4f578a9a5bea788cf110cf6554a788d5550d753bae2ab929c87cf1a542a0854507ce573a774c4af08dd3b4625e83ef0cda24242de4dbba0ae13aa6dac5532891369e02b96bc9a371554aef83b0997f1b34a6149ff8bc240324f9c2b526e5279e0cf81cb02f6007492a471980b61c624f1d10504b9276e047808b05492726114841f2c1200b4195825c935b127c9c74991892613ec9c7498581ee018c0ee9190926303cc2ca4921811e0b3c069490789320f4420849018b4e190a107c4bf21cd04ce463820f026626f428e86bf10a21ddc4808907023a2482483c20f026626f44808907069d24868ad892113160d2a483c20f026626f448080cb018e0d2c8ac90f30ae12406463851d0d7e21443bb806500c65b848ad89211316507c4774577872a0d2a099c8c70266083c097896d101a15dc2aa86e300ca018c009801f2112581448389ad117e090c11c93d491fb052c76445778aaa1b7c328857512ee581430a89ad117e26c42cc949b28a9083e09988c700d2019410782f511fa20344bb90890aaa1b8c4838577120e203446389010af204dc1bf880d0d5201a4033806500c63c1468c8ed519860c6478584fd0f064e8c91a88470c2a3b942ef8267119d241e06380b927f123f6463820f0a2204dc107831100ca0d2c77a48ed86fe5712107c8c7018e02e41078555101a23b4106806500c61444b5c88fd131614444838969128207cc8ad877d133a20242a78582920f144482e89c910b2202448881f3120e160a47ec34911ca07cc7ae48ed841e155440680c7019615c446388fd1216144447648fd901a262c099806700ca0e541a08699025e23f4498891491fb231c4c2897b11b623f49544985918e14444c8493180ce01944c5839512820d04455905d05e6214440887772aea0fac1fd89310472170a47ec6cd07f626744f9854f04724c8a476d05d10b22024476420f841e23f409989852b1a456446f4985918e14442ab80c701720194031801d00260834b5d812b120207cc48889b312ad2406034806513b523f64638511130a04cc06380b900d2019403188fd12020834b5c89c912d207cc4edcebb0a023da24e4c6a10a052406032806322b21b8c48583b70d425ae428148fd85ee04bc4bb945f06fe27244ed90f111d2229cb02861511fa4f8c48049db92ee0bdca5d96050c2a22c44af93eb1f1a258a4e4c2f7118e031c05c806500c60eac959820d2c71264635095190a05083e09988c7018e02e40328511041e346c788814b1ee208341db86e292770fec32788fe926f16b4862492786220d2a2bbc4f909ee15dc75b431782ea1a641b5420f80d2019477b901909f6402a099c6ab0266249c4f14133862e04cc49d820f101a26443598936932f1a4c348817514020ddc93149379216231c06380b900ca24da4c8c133041e20344de420f8266083c35589bc926f08341a49644841f1aac09986b3062e1ac44ff8691068e242c463855713a6155406480c700d2019c03289911dde3f041898937075228046da820f1ead264603380650a024fec767498580d2019480485011de924ee355896882670c5c49d86b70d3a1acc472834905ea55dc099493b8d661a7446386b910b61ea435b8317018e02e4033806500c607cc876820d07660d2469c8f3f1d6a099c9fb493780d2019477585011ff9246e2a7880a8497092c2f3488b82ea0ddc1b5464988b619021c4c63d08e10c5e85783170db6231c34e89e7124e1ae442c88090712031c06585710c92193436988c70d261a4406580c700420074238854502f60da414883c703be4f9c2c1854f111523b63e888ec8c930dec36a86d70d3a1ae442c880910a21a4431985452cd2057c32487d11235241e2a7891a8c931e2c3bb868f0d9a456c936880b023a09cc2a7864911171a74348864f132e54ac4c846338196008481e43178d3a279c46386b1124e1ae4428878b07121a4444583170a7e15044ed845b02be18cc372837f198a24dca22864d127523ce37586e48a0b05848be43178d3a1ac435986b910b22024427878110a232fc1bf86d9130a16042c180e711e60c5c36587f10f161a7434788ef11be135482982f723d2211c22d862904e6192448343178d961f843c087f10f161ddc02c82f5062e0c644e489b1126e1354829917d22b6455c8f4850528260f4424c8041057650ba4e4c14b00d2018c6d385e11b7523ce47989c905ea3ffc18b49858a92153c4c24cbf8dca1ac47f04981819603243268668924f1ac4463850f124e26c2445c6b106e60e4ca3186e50196032493b86350cd10e2646389e711160e22493c12f12da032c05c806900c64dbc097896d07d60fec9ad89ac9117147435985550d3a2604493888b026e21f48038508911723bc44589b785ea1422493c6b30d3a1a4c063801d02fa35e449382f7136e) (ReplayFast.packedGroup 6 0x38a42f083cd2156490c6e780f5010e0b0c02f85e110ca12841e68311027637046e58f8b1b9a01fc210844d08265a4c6ea52cf842a45ec898c78d19891dce89883ad03761dca391d37d0e464b3a2f4c5ef0bd15e4e21f9404af130df405081b29ddb3bb46ce842b20613bb621184271b5d3ad63648eec9a733d7469c814f1d6938f60a7815502ae38f2684c3752f1133ae67581491a115e4636690e0af1f006405282a49ddb1b2c3668bba9b0b3bb46c2570d896a5c34301802d083d5e3625a841ea5ff4c0497f82aca8471544a11578b9f2e3f2c1328d90af1342d40ea8368a70f4e1c6a2578784664e42bc2d78503e607a45065785959a079c50b4117822e05eabc1c42b08463682bc0c04b00f55dfe07a807e887b10f42e9531d89aa4c7272bc54f2c4524fe36686c9127d380e25f858893870244047808d06e21a642a248d79c06395a466c8d72ea623324c7c12328e5113e20f844e930f270c4c78549130d270e2a5854f13855df635b834eaef70d3c19d57798aaa4562b05c557228914b6230960b0a595dde94682a4aeeb0dccb6046458c9a1912792c1611e494e26048808f2711539e2a894e6aee700cc8534e5f83ce048c72f577189aa14babb7c5510d9a07b4ab3576d85fa5b02bb5c37d26494ee69dc8ce4a8671544a195769816e00548465767811e02341cf950cad271ef4b495765811e0234bb15179811e02348bc576386e60db2a03c2f105490c36a03830caec300b40158306aebf1b2426a84612c4e209c315575d8d925d6e2a9880aa8f747e497188190cfe51eabacc2ad055e522c8d157578a8a4e8c29f5529aa5247e2147c375051e0b2c1b781d501a558d61be9634aeab153c2a98a3aac9f169c0158287060a43148f790b5096205e4237554faa9e593c6495753811e02448f754778c9e1004a3b5751850e0dd49c8974f855a5d3607780a486cf0d9c34d574b8d9249a2ba4c55110155d1e07991b8ae8b09142f35063a0c64ababa1c4b10a7d086e109821b06114ca63519328ae831a24184573f847220fab9ec5c310321dfcae090a2ac6b5c1cb1a549b81e2526ab9dc2010b215ce614392b0a22f445c2de5737856a093ab9ac4552e6a494a44cc6a311315cd607880eb08ad5cce35a8340a6c311842a59360ae631934b97c5ad0c8558463539610ae5b3f2c77c831320014b862cf865325c15cae0e881cb29b55ba61c9960f28be436c1b996e8ae53206c3ba56e9add2567ab93c6c90b3641a2b92c6cd20e95c8eb4a802ead5f0ce419e81d92d5e04f2b90c393078550ee2a2943b0a7d5c6e34d860f220a5c6ab8fc28321695c76328944e9f3f35542168f9ea3b700648ed571b85aa0cbc12c56e784723c42b41c65f289d3eee32785d49f2712dcb734f8383ae5a0a6c0c6b10cbe181a6adcf831b02356a7c1cf8304ce09947c94f839f0609a47dd571980b601740308d12ae2f06fc0db8d02ae2b15e40fa57138da606baadec02d004a007c00c83772b795c2610f9250a3f753cc8fd90daadf71a842ab90c6adc30154275488f89aa223aa7ad4f506dd495e326828706da0da434b811724ae191a2cec0db001e001c3a9870b0e9a02649bf823d0aa616741f69316ad7b042c0878540ad371a44b4d400589420012b4bc0d700e95a4e0dd80e70e3d571633484b70dc5504e169828a92b71a9c123895aa7f7129c20e52f19f2e3fac1318fcaa53b5b94371520d8b1a03ec2c84e559caa37128c5c01b00f5395e6eb8e57031239a23b2c4a10ec9395672a81891cb91d961e684252e111d1e21283cd043217b62509708801b077c1d5857301b24a749fd874709d216548c593c70eca049c1bd86d525e223f490683b52c8a470c89c96970e1e09a43a481f50372347468384470b96187419282d5001a1ab42f6520d81b24a743a3918b27f61d9409381df06f61b542c892f111fa00f42ca84a9075615cc1e3920d088e504c04c870f0e9207d40dd81b91a1d504e0a59692a5e3077c0498e5906f64bc414e83c6a5e3077cae28590a583099c76a4765a53a1d1c8c593fb075615cc857864f0eca218c47e477383ea1d243b9476581b200f404c87090e1e1d943a481f5036a02c40dd81b70372504c08592ab06a24b0497881571dba0d9477e52f19a1e4bc468453c7a78e055c0a58ef4ad27055c7895645ac8a055c0a58ee4ac8b5a4c68548fdac8a055c47e569781b2470c899870f01621d240fa5693829a35f2b22cd57029a3412195c25f04b60cac8825639a82a0c32013c0270805577e05e84caab8b075c2b28393220d55deb4a812aaaeb4274928518b83be1d1c8c585909cb30dec0d74747a53a077c3a381530b22554cb5d4e51895e4e0a3a3d29d2aea55dc3a381b7037a39449018e588e8f036494e93fb2aea00cc1d585730e8d55de0a5955302ae393aabac1df0b22554c67c9555829a3382aa9c1db2a5713b4271813ca9cb089c2f9825a8e8f1d1c0fa4e51837a06e472854c38d6e188aa4dc4a5099517b61a5861f06420cac2f6869aa88b100c015812aa7f7077c9fd8591030a4a74a2281d7021615940be544580aa511220bc43d082d51160c4818502560424a09d41302ae053468054139a5e052c75653fba7f613b2a00c0bb019e132a9fdc1df253a06440c481850b2232dc67181571cad4fe62529586a7ef077c2ca53e982f64c1e00b9306a7cf))))) (q (q (q (ReplayFast.packedGroup 6 0x104c25e84648bf3123c015801708ce0f441e78dd11b9e100c21f8dda83d7123c0808029096a12dc2588dd11bb2374c29492ef07a21cc2055c0b31b8a017c0888dbf010a044c056810100520dfc0e080ab0f7217e4893882f091e12d425b84b10e3e37446ec8dd30f9614a497783d106a607ac233482f8156045408980af005602ac43487b9022236fc04280ad038202cc6e2805f022604543a8871d0eda0dfc014882f0e6e371c10c8278905f017c31286d70d3618ec417486981561ee40888dbf010a02b40e080b31b8a017c0158113022a1d4438f87cb0bf2449c1bf8101005237644348dd30a524bbc1a98dc70e6e18946e1c46707a21f22434cdbf2852017c312863d105f45346e347518ea2376424f87c9af1a37423a8d78d1ba221a424c8dd28bf302ac3dc81111b7e07040598dc500be021408a8113015a02d43a88493092237446e985f920791d460158113022a02ac0888dbf0382021405680b31b8a017c3dc80b50046007437a848f01a620bc6ec875706fe00a46ea91b301ee372466a82670f92374424c8dd310d217743a88dc70c7a1cda434c6690c721b5c34d482f892a127c6e887c98bf25e7c20c47b9803a008c37a80d52f32034c2558dd4815704446df81c106fe02cc6e28113015a040400e802300521bd46ee87b901aa5e640698dd5094e12a42528dd11bb2374c2f08529015620bc3e4900710d207ae31287371b8d02aebcc8dd5095237642528dd30a5202ac89387fd02ce157c0c2857303d642b46e047b99bba1ee40888dbf010a02b40e080b31b8a017c84c871f0f961c743ff91150056370c6ec8f190bc237446ed903d08365ed46e9843f1baa14a49448dce9e330dfc0598dc50226044405680290dea401c31287371b8e487c78c4dc3a13200ac8f98dd126e602cc6e285e100be04446df8085015a070438e911506223c6412982511b8e084c7c597ab1b854266250849d2f451ee63588ddd022236fc0e0837f0166371402f8085022a044c0568101005600a434d85ad0e6e371c10c83530f7209f43138dd3210202d489381690a46426437350818056123c23847b9810a02b4080876b225a449c38b8169094212742918dd12176374a39bd393051502ceb4980b28e63119c1a8979c8ddf1bd40a040b380520962056c0ad056200a412c80ad01663774162937c8c0304e43dc8906816702b41588029210102c62fd8600815f17a46ed40ad9b8a0b046e682b51b921bd401182b1015a5e6c66a801d251637040ab8dd6815b37141618ddd0962374c25a8dd107a212dc6ec801d234a375415d8dc7056a37241608dcd016602c405780ad05620404014866105160a341a883651b8636fc109852925de1cc439b86ef100200dc2af8cd50af25eba8d2c2c31bba1bd425591a4af6f1b6431d869aaf6b110c8f257b3859a034c17884b722b15ec637a813ca7f3055c6e0432d8602045419653b78be240f28a9c44d01fa01fa424c2cd22a51d1e1e68cd51b8a1d1c13293b71b851d1e3288dc50bba372c83f82c72e62371c42487470c4e373c9fc8dd2a48703dc03f46f5a486370437a8dcd03b24bfe97f8dbc8deb490c6e092ff1b7a076c37a8dd8a4870f34921579981c6039cbcc57af879a37028fac42323e95eb6210807eaf570a346e457a9845e0a2abd3c5ad0c7a181a902c28b08ee0d4490257a181ca0384bcccdc1079a33529bed37d1b99490e9218cd4a71f0f346e092ff829a375a840d7a104b51bd66eb80bb019a490c66a83cd1b8242340a680191b7a372c37a8dc50652096237acdd7248633541e68dc1029a36f40e98dbf01760b046ed815719aa42046e7807f088a11346e88dd501ce1bd2921cdd725b2055c0e68dc0a42f0f84278471981c61c62904d08d19a946ee07c91baa33f12441e78464a10f0b5c25a8668879b376cbd48dd1233e37741e692168f770de42f9928725fe43c4327861a879b375c1e6849f092637646ea844d210d0f3607990811b9e48246e2919f1bba490cbcc938f079a1eec6de911502760c448db97a71b855ea62229430af4f084c1268263242f372c90b8dc8af4b108426556ad82265ab2199c333256d446688c8074af47374c81e8dd0af4317cc6ed579f9baa110c6ed579d8c4a0a2abcdc06301ea034aa72c42d1bad469615a82bb1b9246946e352c387b64b0aa17c11102794b3e22596dca4870ac415982b50572371c6e294e51bb926463358dc88f6b0ed46e543cda412371415a80f300c242046eb8dcf079a372c8db908f00fe370c018844d0426098c6ea849301d22644a1787b50f7636fc8969115049a0c441898dcd259e0edc95a8dc6a413467c6ee82d70be6096c00c908ea33f19448cf8dbd24125e6c6e45209a486373c25097991bae4e3c3dd9115217e370c90482c92f3d48266e282c30bc2084c1298dcb06260f049048dccaf3703cc03f844d2f35467e079919f1baa113403f519f9bba03cc0e6979d1b92423c00a919f01a25e7e8ba83c11b95467e031919f234637144328dc6af3b19ac6ee579b8cd63752bccd799245a36f2bccc4fb1bad5e5e0718074af2b10a46eb56938652372a8b5d16b00f54df61928dcaa1570f441e78dd11b9e1104bc04cfb810e33ea7c5c26304ce376c6e18cd50cd644d46ea4e2981d20b0c133842b000906d60da814090cb376cbbf84212486373c222844d1ba2) (ReplayFast.packedGroup 6 0x194c33644fd8c9e1762256c11d0a05119e32682870c8d0ce634b868f0671119624a81c90f55104e16c92ec879b0dec1e3435581ce489a18ec21f258502b601c84312f2d008e0568022858f441412d427d80964232128c445280a006c03e40ad879a370405692fe83d717cc98041b5888a17dc95c841c82d3113492140b38b4e1762011ccd500461bd409e92d8815f0f5cbc940ad80465ec2055c0fd1091029e31e941280df02fc8544023804636f49c792d919a9008e015806f1bba029c3e480ab00de377416b8dc500460b4c6e38017017a0b346e480ad22220c4437740ad84ce4822011c0ab00de377416b8dc500be04446df82d91b9a0b4c6e3835304320b346e497a10046034404280ad020200ac3a99147225a1cbc89e827d02d2126431280b2814f01bc6ee8115022602ba037c023015604446df8085022a044c05680a71b920b1c1648dc71b8a06d4037886519aa376c0f585f51ba107ae6e2805f09421c5cbcc80df1baa37043a38dd680df06d43a980ab014e37241648dc500be04446df82c71b8e08640118085015a426438b81eb1ba2481c432806f19a907ae05580d10056107a0dac1111b7e02ac0538dc9059637341638dc706a60b246e28219004603440568101005644b4397827d02d2189431380b38a4611dc6e940a7814e37146e583290ddd029e7c5802b014e125c2508dd51ba25ed46ed40a7af42005c0538cd50cd6376c8458dd4814f008c0888dbf010a02b405580d100561bd40538dd10bc2487c12840a7883e42a42ee84210e29008e05580d1017a04446df8115022602b4015801d0046029c0e181b7038237646e08dcd212a0f3494582d51bba33546e48dc504ce11946e894e5000902ae011801d0dea06d406980ab1b820c741aa8ddd23762642055c0ab1ba2119c6e983551bba02cc01581eb092e42648408dd50b5a5ed46c041eb822236fc0db841308ce374c1aa8ddd03d6008c00e86f5036a034c06a80b31b8a017c04280ad020200ac01480b50e3a449c3ff8cfb0cba371c3129204882702ac6e884671ba6177481e40ab86aa37740f58023003a1bd40da80d301aa02ac6e680b31b8a04446df80ad0bc21284209446786aa37740f58023003a1bd40da80d301aa02ac6e680b31b8a04446df80ad093a119c6e885e1082712b46e081b7082512b606a83cd063a5e540028cd488cf06d408a81130056119620f86b10d3617ac6ed4413810a094418891ac86ab07ac011801d0dea06d406980d5015637340598dc500be04446df8085022a044c0568101005600a436c86dd0d3637640e183551ba6126c29480b50e3e449c3e592ef06a2104c1458dc719f6177433444138c4a16b46e141eb804600740da80ab1b9a02cc6e28115022600ac6ed81eb1ba241442228cd51bae099c6e4928b27f107ae011801d0dea06d406980d5015637340598dc500be04446df8085015a040401581eb1bba17847c584a11b925e6c94580fd19aa37046ea81b71b9602d438e886f2426449c3ff8dd306a205a4291865d0c4a11da0f5c1b51bb602ac6e681eb1b8e044c08a85e92f6e19a20f5c02b0222044c08a81b50046007437a80d3016637146ed85e90ea203540558dcd00be36fc04280ad02021b6434d86dd1bb2070c05a871f224e1ff43e581eb1ba60d5631c942883d7070c65a83d10a524bbc233846302ce0d54314855309fe15820dac0ab1b9a02cc6e2805f022236fc0428113015a040400b8023196a02fc24781eb036a371c23284ad1ba217e46ee91d1096e12c46ea8dd91ba6070c294979507a202d489e871f224e1edc3e592ef02ce104c483846306aa177c2f184fc8bf33e2c6e48dcb216a484a256c465016637140f581b51b8e086424780bf0156373402f81111b7e02140568101096612b425a8dd91ba637740e185290c4e1c7c39987cb06a221ac8558cd504ce372c9098dc888cb02cc6e281eb036a371c0888dbf022a17e46e884b3095a12d46ec85471ba637740e185290c4e119458245f98bf237540598dc503d606d46e38219091e017c0888dbf010a02b40808cb50e62377425b84b11bb2374c0e185292f2a0f4405a913d0e3e1ecc89387b70f96177c2f192ef02ce241c231835509fb13f48d347318432123c0888dbf015a005c90385e10eb633ec3de81c3082637641e884af1ba517e60f581b51b8e123c05f80ab1b9a02cc6e281111b7e02b401184a723a212a46e88ddd1bb217840e18cfa83d702ac6e680b31b8a04446df81152f321ee46ea8ddd094e12a42528dd11bb2151c6e985e10a5207ac2fc8cd501c2037c6e48dc11bae13dc3a38c748bf336fcbcc8dd5094a374c2548dd90a52129c6ee83cd1b8203946e485f922a618222fccdc52f3237542538dd10bc22c0a0f5cf8b1b9248d46e541b5815637340f58dcb064e06d20f5c48f017e02ac6e680b31b8a017c0888dbf010a02b400b80b50e3a44f438f9127222a1edc3e581eb1bba1cc425684a51ba237542f08413001e481c7c58dc90f6a0bc2209c48f017e104c42a85f88e6304446df8085015a123c0598dc500be02d4893871f0f9607ac6ee913d0f6e02fc08080170052374c232828b06a24bbc6ec84b3095237446ea85e107a2465420985f999aa108403d44659ba637742478085015a017c38f87cb227a1edc3128d530bf214a46ec84b3095237446ea85e107a2)) (q (ReplayFast.packedGroup 6 0x4b34873850d0aae2994b888a86af7b0df41bc921d94aa07cc547495b870248744ad561583d2048c8ad96152a6f146ca9b51e385ce478a69ccd3925dd5eee25f8676af73153461657b18cbe4932013c015004d5ebe0918a44a807184ca0150ed900a1e840f997af21d90d5e32f873506ae5cc2bd7c8ed0b050706152809303815eae2d3869aaf471304a1957a1824628d2b9fc4b108dd39260b0973e99e333c40a78e48af3f38f40a995548f0f129c3c3579d85ce287abcdc1e71c7a339221ec443087958de0b0963722b5197632e82d51b31501622194049ba703846e94003831a000abccc42100e951762a681950e7a1ce486690d528b95bc62a6816102465bc40ca5795a41a08142c856d383be5b4abc9c15d00e62c1a4f0c3b10f421e8c3bb885313c15c960a29308ae431b341c083dcae072e842a88a36addf0e049f356eb8d164382735ce6b13523afab5bc69706795a5e17b8ebd84723af2b49c2a52602356ab38c379069d597e14582a4ac874c1c2785461a8c20a92b12c37d28ee55da604d4f91812079c54655fb948a07cc52e5367a6ce14fa947c15f251d576634986992f5156162a890e0ab030fac47c556788c25612a44c3eb09e1104e07d8412a4af0dd492b53f586f65602447c54b111d48960e89224a14b00a4852525f86f6522290bc0cd242d07062a8925e80070704001449989324fd28cfc479233d47d607a8076a10f124c8fa418b8ae6062a301c603210d45ae07a916a9b0316b46c0536f80665a5a953c4a5254d26b627b89ac9243019c49052158c9648520e9c08326dd060e0e98182aa7f0e84b7755058a9657627eec3771fb949960e8813ca14b005c8525217872e57ea8d7c1492d6d43be2a79264a05715bca82502985fe54fa776c3d7242d368e07692528e2b14ec38a4d9b80a643ba3fdc12b00aa4aa22afc55f0ff61d126ccc691235d18a63148eed085a10a42128d9a8c5318a46cc8433085e368a6ccd029086a3662314c629205555960948127286d548e16a825ea9f307a40f98a52a9cb212c405881510a21aec33d867f0b7a331c87054858a3a521487f54e39022153c88986811015508e0f694229c07153c70154d187024dd2a51c2e72acd52460af8994a8531a64348958d0a7235e29fcc137105d4f7e1b99702a78b21848a193e6a2c3458426747c3a2260fbc3e1538f88b2476422b46f783c61bda9bec25704614dd617d90dea5ff04f4084811509d94bde359956f05fa0e7ca5152ef8a9a0584af352ed8ca24b7e96f86baa5d30474b1252d98b325842209c4ab08254b4e28b965ea5870e9439a46298c5240da95cc56529e54a1630886c4a4734834265858ca44f08942e392508b3b4d6c1f594f110a223e4427412184c6084c02f803d01061d4c2ce870b0dda470c9bf82f90aa60484870521f8ada486a909c65f241f193492652098d6648e2903c5ad0b620a2a902c1a7077a08228a7c087229d474e07c820ca3a304dc0ac51a78726197c86d51a5a9f24aba19ec33b067a0b5416351959e7e3b3c0a58d5ea2a70b54130514d85ce3faa888c1232b91391e72386e2a1f70e4c723958ca177153c25f92a0a16b1d743d0826b075e09149ef50aba542202c2bf95648167192c05950998472586a1abc37f06ad42561b99720a117194433593550dcd420641d881f2c21414637d877a9f17143c2674f6b8a2e25b279ec7330b6e432c9ba4f3585ee59c2799c5f31fc13c6635885690cca1b7a747c69f2281161e35287e11036161a723c3c507863e4c3704e0187c642a26eec2d523f9376e05e920e9bb31ac43714dd7a3a61b8a6ead07b1ba211426e9c3530ecd3746252846e8e330b0413287188937126c9694dcf819e4bda6e6c1af009a06b2105c0b70182082a6e5c8450d0216f26e4c375050e593cb3e94d09b8f4a0487d4dc5821605f26e1c04d29c537067b584811c0136fe02680a482b3048c0ac9615265936f611c95229a7319f49344cfb897a46aa677c56702dd212611c8849061d335666a8cef1a6e099479e4cef84d2098c6994cd59e6a34c41338f32996b0d9438849a7809201f24d2c64d050e0dd41564991897e19b2435cb050b362c02434c3932c1d1d4634090648e8f079c091949086af09cc1ab418f8d4231c40c5c7470d421a8c33f869d0dbe1b845ac89a5134e15a42b5837f074a0e7c1ca8bab17de1d4417383af0f421e2c1ac972526d229d40c5818f292121960f3936a90ab0df40d64849a6621702417c6bf02b21cac42c47ffa0023f8c1a98f2a8f6b01cc6c847478d421d1c3ad87b518e11f2e09190e08f6b590c32886670cca1ed435089a5134e30843e586dd074e483406947cb8d3a1b8c2b586a1134a269c82f8c770b2a20ac53a87ff188e1a8433c867b0aa64c6c42588290c9e18ac3e58c728fff1a8463b86792e1e31cc62385530ffb4c6c9b187cb88f242823dac6a10f6a31da3e4d707078d1ee61ba83688f6b194428f86a10cf219ec35f944910a2215c41286fb0c5619b423d8c468f6712f498d475b8d421a7c63a47518d422bca3a3c6a10d3e197c63a47338056006c0954731812212bc974471583ae583237ac2fd27891bbe74786ef1c8e055468646ef829e0524677465d8d221a6419d463d86f64a12314ceed08623692313c6af0bf3480c19d431d80ce0c722f1d3c71a71158617a96ea89ff) (q (ReplayFast.packedGroup 6 0x235c46f9645270d237e06380b901ae081246bc86f00ce018c06480b905e24e946ad48b186ee367a439c52308dd127e034806700c635ac24f8d6290df22c40978873119e21bc46d88b58c2a22d2458c97710de236a43bc06500c638f4681814919c921ceb5488b9062a032405c82f110e62324063806500c60074009801f048622c446993912cfa05ec1028877014a04ac091979b11ad22c603480630d92194cbf188390cda12e422883eb293a11ec951487390de04bc43988b50c2e236a439d6a900d2018c9ac486faefa0082406c06700c609a41318d688e33186c6ad43d38d3e0f4a27bc8110eee5d04a2a44a18b361aec97188512b02213a1e9c65325bd08363659704834f143c8b040d786fa4a92010c021062a031c05c806500c6178c3778205023a06940ce81852b1e019403186ef023a4f1c06b835113165ffc47785171dea387c7949181298e47148e140d780ce007406b915b0616237c179920881af019c032877f0eee216c3d0905d076223bc1bf833680430c5484480c70172019c03280630bc61bbc9e3820d040a06744de802112160cdc6cc898b06fe3ff44a0899d13a61b34b304021818e02e403280630bc60814377819d034a069c08e908910e62034210831500d2019c0108013003e0bd499686a9026e1dd465e8eef1a1a3b3c77a8de10f0213d427b80d70066437c3798ef706fe0b041c0838307a6177c91284a1128211447798efb06da0fec249886f0712090c38c8f94901b203440dc06500c6178a406d08912f604bc18a81df101a23a47b5905910b61ea49e183b304660b742f0480d80ca019c19b837f025e45bc4b645e180ce018cb4c4315a9760c5406480b900ce018c009801f0bc225a49ae861711620bc41218d4c8bc317844b18315019202e4033806311620bc4a788d4d10a208cc3bb9157122253bc4c588e48bc3178418a80c90172019c03188b105e25a822f0c0c90172004c00f861311620bc4121831500ce018c6a6431591620d3c4a894bb062a2034b02895f2202258c06480b905e21a942f0856512ae1b2c26a859928aa203c37994fb05ee253a2f0d4bb2c0a019c0318013003e090c9f58f911ab2099c7c04315a9760c544b486ab11621784bfa895e8bc317844b185990b72155418a896929e619449f59455101e206440d877f2c22455c4a7c8e5131624422f0d4bb062a44044b443158aaa0c544b188c712ca17843289352918f01a4033882f8b5a182e32f94a88bc30c544b194bb0bc2184c4af88b10b362544033806500c61a8483292df04d2098c7fb85011a0d178618a89630d6201a4033806500c618249d3860b0ca2257c2cb89510d425aac83292df04d222c218ac5550d3e1aec4278781105e254428b86510dbe1acc47286e506fe25440348065026e0c542f08f04905f254428b85dd0192032cc0286690d3e1aec42b86fb10421554a5d894f118e20bc28085e50b32257c32586d527ca4a52417d4bb00ca3c4c2c8858d03be111ca0c882eb00b1adc2aa86df0d660d324a7c991129d600e1348d68ad0b07f4b4255dd80aa5772c00c4df20b543ee1b983932b6243eabffc6a10d4623babfec56d13293b2eb728e469b5336a46d98ecb20755e0e34f86a315554ffe16895d89b534ffcbc18da8aff7130425f8b8caff34c04a2b57f7848a0c6abfac6170d8520deb0988370cdd5f6632997d90cd95fceb4a84e91b3517562d5821f0ba95fc623e884ca54747e49519662a8e30234a3857ef9c4206447b0406f87ae110403757eda06a40fc21190488bfb17f44d34df7810602246fb57eb8d3614de29b84af07c945ce248847d098645cc04e5263810e020c0448e14a27741043358fee89430184250913aa49f139c272802ea3231a848b445fd8092423405e92f92fd6087c2fe85f30bf6498a2fed191036a17f28c8d1910092423405e92f9043e493c12145fd8092423405e92f92fd6087c2fe9262a5ab00ec0c692d4afd7012410f83fb04855fa62ca81d10b195f9e2a5859f0ca614b2209c6e30b22104c2c657e58d96152ca4e563d8da60e7cab5963d0dc15f8e3648811104a202c8fc847f11a14b8634f92e0afc3119c25890c4af0f0b74bc355178a9e545abefc51726795c5e10c82bb04f53486b8b8d2103723402beec64d0b6a0a143214f75829e3dd27a1c14f1e85505e1ba82872351493e3099416871312c41c45087a10e493c91f47cd811e1f328cbc085232d045e0ea8363022d5f6e25584ca8b83166411c85c0afb311e4315531fa63e1ae2bebc3932fab0dcc1b4526ba1fa49acadb57d3a3120d0276cc05d00be3b62b91c063008e5c8abe8cc1b0aa6297abe7d01f13fe3f2a30fc61f20355f3632686429f271b847c986e2a27b021c159913caf9756ac2888c3caf8f0e4c1e6579d850e2402940d46b0aa24a02b88d5ab1856146c6405549847255249de564d8e6626e252ac23322ad290e52a837d14e60dd452182f70d9a4aa4279964d150d29561be8a732e220dd452186cd06f229541f58a1f2f3a5f2454a83fb14ca12f433b92a11086152c3d48a872f8e0ebabe4c2391e695f1e1c097c71461444e2cc9112af8f0dfcbe2c6b30aca1b8abe1c3eb2afd5f061d296fcaf7f380430757bd8d4a4d2ab88c37d06ea290c366951f2e222a54368877f277a287ab88c37d14e6547cbde8a8f06ea290c3668a7d097e) (ReplayFast.packedGroup 6 0x15540978343101a21bc22384eb2552134c03480cb119e22e446197e72cee234a034c06900c605340a784fb1a79032e0998013003a008400f85e108aa04ac05c820106f61b5403280630196098c13289811a160ed486d40cb8f7a019403188fd1d5d02e609980210026007400f8455025618cc1008595019602e430a84ca862b00840998013003a007c2f0845502560804319812f06861ef4032806327a6203418a8615116a23a49ec9102862b008400f85e1068604bc0998013003a1154095820127a62034b9d85550b2a18cc032886f0c2e111c27584d3062a229c46793ad11920bd435485990a0e330c34643158c6604cc00f8021002600742f08455025608041bd86d50d821ef418a837f10ed11562f0812f0042007c1a1845512da203488093cf10f9115631985e1025e008400f83431036115443e8615116a127c474487d8042178403280632d760edc00f83bd0c661b0443e481b826613cc00f85e10c661b0401093cf103621bc2238595077a0edc43ec6d510ef2604370486f825e008400f83432755206e9e7812f0042007c1a187bd00ca018c4ef8615116a23a44b98965026e08e4682480d803e25b488093c88c6725dc00f45e1a112007a063c59f2905007e09985e1023a031c46d801f0042019c032863303be0f041dc8337114e22fc3acc51727f118ce06388db003e0b742ca84b92882145c45f45e180ca018c37780c711b6007c01083c100ca018c45f85172d751156010806500c61bbc1e096ba803f00840328063003a004c00f86ef0bc62034095401f8bc2007c06388db069601a4031845507d60fec464935b119e21bc496401f803e04cc010837b077e0804250c34b072a0f1a00fc01f018e0074009812b2d52115e22384f2803f1784034806308ae0084990801e81930fec059401f9036031c3ac88a70026007c12180c7119200841bc80cb0192019c032801f0c361ad49d888ab10de5ccc34c9159118e0f1c2aa88d30516128415382a50cfa18cc4f388b90a8a41bc461486f872a008240dc7590bc2031c034806308a20fec031806908a20fac35186bb10a2204446491f911a619344a04759818e236a2f0c0c72d510efe1bd8758818f031c4bd802110de031c033806306961ef42f0978b1eaa0efc40d486f825e031c010896d20ba21443bb898b122a455c11c932112e5203610081328e331f44ae68990818f031c09946019ace35541318d7a893f04dc30043158042019c032849f062a4f4224fc02100c6365c6ab83b5101a35f218ac26504ce3e6c1da8f8e818f00848578021062a1c643de8379093e031c033806500c6193c43783c105220a7c9588877035e5b342758595088e23bc0068fab029a37a243bc89f2dce2252437c021062a1ef44378201072a0f32437c64f00ce018c6ad861b0d6a193401080c70172007400980a5054a543ca4547bd80420de4009801f1dcd1c664378315862a127c43e802104020194031834b0bc5127e43b834b10ee008446b849f002600740c2812b00ca018c09187190f7a38fc67383c10296396a38cc013030a02e40528021003a0614063806700ca018c4a0864d11be05ec95882fd07220a44b99871891bf004c010801d030a04ac01180c900ce018c00f94ed0516237c1524941a15e008246fc3c111bd127e009801d030a127a46fce5504ca4ee246bc013003a0614095801f252a090a43bc18500ca018c00e801302561bba437d3a100411f8e36591688f7b019c0318e6d19ce099c73747279cf233b41328e6e8e4718bc7bd8fb504d2359218ac92706291806032806312a2346224fc12b25290c56010801300ca018c377801d062a178a20ac13705ea1f8a18ac20102550b9632586d48043252401042dfac423a2a010c02110de018c16f8d57101a4ed46be42df85be21bc13393b512810b7e010886f0192019c9e98f7f22ea20347dc402190de032443b894922ea00844a0826704d23522010c0c910ee21bc4a4917500ce019403180211a16016668382631a090086064887710de031c4a4895722ea02e410281a5033a0614099831500d2019c0318059004235746b18d2319b2352417282df010a06fc8e187090f56124c24f858b1f6d0086064887710de031c4a4895722ea02e4102819d030a237c46b802100d2018c4b482631aee349427d84150622091c1a686151361105608381bf00c601a46bb886f025e04e439186010e421c9c1a8862f225a1cbc3de8167082a148c6c194b129561894b8b8d6e92d3032443b886f129245d418a806305ce352a4abc86f0192019403193cf12ca45d44ab826327b925960aa814f04ca38fa4b1c155029e39124abc06500c64f5a4a4c01f11be004c12188d71292008243bc8df11ae00840328063003e258c4ab979f10ed258e9da886f00ce0194031895f99aa59140ab814d11fa098c6834957a4a2252630b834e91bf4ed4437812f062a01a4032806311be25241738d0b279635da4a4c86f00c6237c9f9831491bf21bc00e801f11be25440a3894912823a2c8c680d724a12546033806525823b9246fc86f062a0b9c0a7815702aa019400f89411c8a3acc46f9250929f34dc759814f1ea1250643780671282053c7c782651f71250603380651d8a24461328ecc92174e7436148ef80ce018c472cf3b1a8a09947a248d780ce018c43780c901720bc418a806505ce)))) (q (q (ReplayFast.packedGroup 6 0x4cad44965802656ca4abc0132ac1254600994c49293004ca1c48af802622ba4a0c013234524b600992ea922b004c965490980264a2a477c01324a920ae009882a91d3004c8d940d38026034a46fc01320bd00be009802e91b7004c82b48d7904a2072469d0e72bfe4c6a467c1ed27d9232617397ba918f079c1d948c38d525c9a31bc5650c6d1a0e34190c4917f155c8b048bb83e6380a45cc0132cc922d62b28ffd2cea150a455d09b0c1d229e0f381232071227e2cc86a52cb5227691e8542912b004c067940126c921f6484899090ef0b9c56d45fd8aca17f491c86911ee121be00986b11e324a7240fc15f03be215240dc2390b320bd4a7d9494901b0a2ca0982d10dc1201e84c8ab28fcb0b9c57147df88c24a8a3e4c69107ca14dc90d47bd81e2132a3ddc2872a5a119a389c01306ee05d474f846d2b650c5e1bb83172cd11bf6a2a82e72be118de45d93810c6e227231ac377252d07ae02889a482e707ac0b990f28c671a0c34d445583da380a0b9c01303d6137c0b984eb00aa11541bb817513663a7ca6283d9060618ca22ac1eb09be13ac02a81730e261ebc35584550c6a1bf400984df09d64c9c1ec95a92f56549a31ac2090d9230a461d86350a2233323d7c6ab0bf91c4e0f584df08aa05cc38985652cba40acbca471380261c4c0f5932709be05cc275805507b256a43d7837702ea26cc31994c48f5f004c0f5932709be13ac02a81730e260f64ad4849f08aa1b241048ccd2bf618d4a9385a70d361acc8b18cc303ce59ba389c1eb09be05ccb3486fd8a8a05e43fd46838026473a31ad4f9187518ce00995b306de1b6c11745fd8026159471d84130b05178632f89368b07159436f45078c9a49f2268c3a10cc61b820f5c1eb0d961b243268c3283d707ac36a446585ce2b6222ac45508ca1594268446588ca134636586c9186611540b983932cfa495a232d67708c9127ebe5971088cb004c22a856f0ada15540b983932eca0dcc36786c90cf230ec2328c452a8e13440ef87c888cb004c3648c2902e60e4cbb296e90a220d0c3648c291696050409b8cc288ab05cc1c986e506e6518c36486cb24ee18d461982e5a8ce272a0b9c6cd0d962e440b98b930aca0b940ef8590858b197c9a941738d9a1b245cc8b8d2ff605cc1628b9b08aa11942878b8e88ab1b942aa849e858b1b34a2f90db0aaa19445c785110a0e1f420b9c6cd171e144436682c516fe0e5458f81730aaa2e3c5c6868308aa1f4224fc6cd171e1b3c33c8b9b0a1e431a232c6510cbe2e5c87e8333a5ba26420b9c6cd2ff615cc26486cd058a2dfc1ca8b1f07320b943658b9103d228d40b98143198204dc5c742e58d9a0b145bf82e517360ccca2f849f17261324bfd8465076e3342283d5e31321119636684c908c9127e00986cd058a2dfc1999159163e245c3658b910d922e641728b9b0d56487c94e945f04062e3c8d6813719751196bfd8cca86671b343658b91171e15945c98555058a2dfc36786830666513c58f97fb0b0a1156aad880686671b343658b91171e15945c98555058a2dfc3648b9905ca2e6c36786830cf21a04328865f0dba2e5c2888583100e1f9440f90c90a0e2c7c09683432e8a0cda172c6cd05ca1a1433c97a128390b9636682c516fe1b245cc837b06660b945ca43338d9a19e434091bd15650c562b28590858b0b1419986cd17260c545cd86ab0d9e43b42888b8e86671b2c3668b910d0a1ddca8c830a862b1b2c3668b910d0a19e41628b930a3a546499d42c580261b341628b9b0d962e442b286c91732245c36786850cf2137c4e58b8f08b611ac28b905d171a49ec99d88510f520474bd087cf09e20fac24384b926ca164c33181df24fe1b92162c0130d961b345c88565122e1aac20992b883d71b343658375172104ce37e8588825f004c44e8a010506493a065d6c9036502e630e897680d31b2c8364067864a0b3a032c36502fd018e01f923f090a1c343d88063084635fa031d03f00c63c1491f87130fbe1c3c3a4870901ba121404180651faa019c0348fef017247d407a8e9b245a3da40de819122565c5205cc49509720fac31484c30af202e47b4406980ca3f5402f80631e0a48fc38480dd092a020c15a919708ca3cb4811811122a24022033c05f0562119481182cb05b244ea032c069059201a424a80631e0a48fc09785791ed203e438987df0e12037424283eb0126020c06580670f560bc403287bb20460b14820412f8f5e48fc38987df01ba121425c83eb09861084314908522d617f487884fd0c45019e25c855500ce3da42c785791311019e02d8da500ce04ea065c1c303923cb4199902280d3018c7828fef00d219ac82040699e66019e194900880c748fc38987df0e1203742428495010601740e380630f56019c7ea903f00d23fbc15c82b3208207ac7f24069890a037491f870d0e0e1c4c3ef80630e12071c041849500ba1eac158806901ea02e47b485792f5a130a05cd07f201101a6158849509720fac3148da5098602b42bc82e11ed2402483f8fee80cf0ac416082b520463fbc1f58065892a12e49008f690af2130c210977f0c51018e2809086804303e4a36401f8d724b749a6401dad5a04f2009c0210266019c0328063003a004c22a812b04020c547fa80b9062a04cc0108013003a007c2f08455025618cc10085952e76) (ReplayFast.packedGroup 6 0x251c6de8ad8928f152c6de8ad4918705cc6108c15185241bc2a596ea900f1aac0b9884510c2433441188071866166c996963d1685201e0b988670fee1354297815f2ade4f023e8c56b0ad21aac1bb932b09da1a64aca879d81a620acbc445bb82e6306c6128c2f187e152c835888e8b03155c87341f182ea3a7cbfe85071371078e62085171849071603d81c517b6252c4a38be10b762f645e9851d0d7e216440488570df62144408854f097e264470187d10cee160415c81e303e2443c38f823929321e74a7e90068b770ddc36a855917aa19345eb8bd30d42145c5ef854b2e95071603d8377100e230c0e2956b050e01ec1bb956b04e60e7c458849f02e638eca248f110d7e27ccaa788510b762094318847f1832152460b41c5900e01ec24f81c51b77549c74f41c5900e0d2403d88c306ee05cc71d94491e221afc11988510eee36ec351932d023a071477789a50bc24e44022861905ba364477c814b23013bbe35f88510eee05ccaa789f30b363b9e1f5957f282136eeacb8b4491870ddc0b98c41186e14740f988c3168e0bf41cf964b185e1524a2448c39b764162403c07b06ee1b5432688070d660bf41cf956f24065dea403c07b0ab21e141a48807130a230c2a58c1f1c3f145c60a48c38ab2230c3c24985986a145c61048c382e62114866880b10720ddc46186910d32138cb609595027e22e425c866d0ca21b7c370858b130a178a461c17309da539408e932d1699201e0b988072cda166c461854b183e2cfc60a84d52821230e2cd8173186a062c5a186bf2a52504442883eb0eee55fa403c173289230ac6228c35169a1354461478582e631046128c1b185e1a8428b95a68ab3137cb2e407b8f0a201c70f8bd9128e252c5bf807b02e641cc3268bd317be2f542a784bf0a22202c42292cd228a20e440981e303e215542ac97bb293253cc887865104ea4c52403c07b0f0a387c40382f720e619347778ee71dea144460a4ef582e6153c25f90e102a6234a777c7851c3e201c17b90730c9a3af67738eef15aa3af460e4eef82e630c2773cc3b1d7a2b6a765c173168a30c459f480782e62e4c4038e478a9e2e3270fc07b12ea15ac2b490890f5e4f0494d97c106fa25b4bb5907f266925d6a79858d241a5f6a3c2c07b17b61e1440fcc3703e605cc61285111cae306a3c2c9750f5e309420985690ad61e1494d97c112d91e165ca8b4707024dd43c187850eee1e2c3d194cb023a207a20ac6a90829104e355841329e50ea61c081f327364dd2158d5dd080501ee1d4807b0562127c38884df06fa5a3c08e8e1e856301ec0b984ed023a0ac45cd8c3d05ee43842a78c1e856301ec24f82b10d6613b4094811d09d6100c1ed82f31c8d0ac603d8349056239e6276812909d639be95984029cab15249a24ddd8a925bea618c1f31cad0ea603d849f07521acc6ee807b1862047470f95271395387e0b98e1f1c7530c687984f31c760fac36f8c310cbe27ca6eec07b188230dc28e807b1bb9391e87c86be9c8b1ddc1854e3b82e62f8460f8c3d2a8607ccb114e1fa8924cf4b614c3182e651249ad8c390a9230c26eecc4117b630dc35f81f31b7721644048e03183527fe17b8f8c93e705cc35f944910a220448fc8c3b0a9230ca44ac05108050ea603d8349093e0b56311901a856341f424f901a8463470415341c5a56e419a071d7611c0101ee118811d112a0ea416a856b024e01ec39a80e305ae56ea071c2d50462047444a85650ad615a44b6407b8462047444a83a905aa15942b58127220e04f409485690692188c8008ef91e5601740e28107010a0614839864d12da57ac05e82b1202201ec2658d91202a038c24887ab223a1c247f197f1052e388244ac91712fe5f7c4b743a985aa15ac2b4856507520e944b643a985aa08c4094811d0ad60d246ee83a9017a0b2c03d86232d422acc57197df15ad08c616a89f30ad615942b4837d112a4cac27686910dc20b5c169823093e70b542b585650ad227cc1d2889493e70b542b58ddd0752030c1688230916f1a5434c97be84630df427686950d321384b6681b10542028c118897a912b0df4995896c85ab0b546ec86e30dca186497386b30692400480e900d112a3be40a09163256e07e442a4895acde14045c7838116810b561be88950c460d3c6dd935105aa1acc1d28de1016e253445b82f122990b566c8901d1bae0ea435886d901a20b54165841d203e3f2cb508feb201a128c4ff89f29b774cac6dd8de98d66378620986de9b774cac6dd48958182033444a4dbba35a0d246dd93530dbe1864348901d203e3be427891db2216454c8068fcb0a0227fc6134dbb8db20b6444a8dd6903f331440f83b09b4f0e4cac695f70dc1367e34997d69b375cec6cc85950ad2577a6ccd73b117215ac47442e58aca0b92009c0132fe5360e009938a8f9b004c3e64d6f802651c26b2c0131d95357600990fa8827004c2094d598026366a6a6c0131f25352e00995649a93004c723473180261cc269ec013286d34de009912e9a4b004c6d340ab802602aa691c0132f650a3e009828e99db004cb1a4cd980263e1a4fcc01313f1330600993a8997b004c94e49df802647ea4e9c0131b7526f600997069363004cb72499d80265bb24c5c0131fb926260098f989303004cada497b80265a724b9c0132d4525b6009936892d3)) (q (ReplayFast.packedGroup 6 0x18c52281732f5e0bdc232915b0eea435443b958517b121de5bf894d11e6104c5ea8bd70aaa1e1626a8f5688cb5ebc522817317c21194757942088cb23cc5ea8c1510a24172086cdc70f0a25dc355806302e6395494d8b951dea387423284df21e64aa43fd83eb021a5a542f4859721b616f41bf95f129ce21da232cde908c939569e087849c3b05cc5598b931caa0b9c8558f2c9b8f018c3c288f31d7a3874232854d1d962b62232d30b0f42079c6e384650765371e0b981e70246371a75ec6ab146a297c44384130ad64bfc9e08a0f05ce08e49de97c90eee0facb3990b49c3b05cc70e8ab303ce528a6f4c5512f71308e1bf86e28fcb236c276478580c61e146118b9b187a1f945324c239bd2018c3c28ebd1e1239542a8854d184630b435090f3023a4d02784c173289245a4422880b0cf619f434e86a1102620142de8b8f18460facbb781ed29ce4aa41bf8c2121164bbc2ba931a9d7b297452c850f1e1137a6031878512ff310461b851d1d791e1647980630f0a3db44bf854d186a5b9c56c497f8ae605cc422886110a6450c7b98b9b12fe30ac61a816109aa4bbcb7785551bd22d327b9c17310c2450ca7891690cfa19fc350818f171e309c0b092ef06b215541bf8dd89edb23cc7b5c17314ca296452d86a11eaa45a23c2c8f30f093d96532851d14b925f63118f7292f3048ca1048f389be43cc7fe856529791e6e87985650e3b5af43fd44bb8a9a154c60b41ef83ce05cc42283dd219a0dfc86d945f0ca2495c1ba8c3b262a09ccab5932f168907261a8817328922114433880b12fa25e461e90cd10121e840f3943321fe539c0f783b30976072415b871d0f364cbc1c748658aa615341ba8c1f182e21942b289cb06fe376447994629eab152c52b4f39afa249a2796c1ed0aa24d14af083dc9e1305cc5328efb9a7651226cdc17310ce202c6cd880910720dfc86d945f0ca2155433796e310ed3bd651a8a452bf6283c777d3ef27792e565ca8bdb14be2b74765c2e70e8d1f963f2976e9d7b05cc6208a5f186e3ace2a894489d5f15445ec4e79944615445a24e55946a15445c94e3b944615345a14e1d946a15345c84d3b9a76154c70dc5511831366e0b9880b0f420ec483a82e72f0934fe25f931a9a7729742a78a56982b05cc52296f517ad01ee05f80cf0409018e03d837b0daa018c69d8c1510d22cfa60ac07b182a018a69dcdbb1a2130561bd86d51b763054688c393040207f40fb8d11033a536c6bc97630d2634c63e686e09a2313b43488da6967f5f1c1c99765167e396461fc16d137930c60fe81f721221f340ba9762983b1accb1e4c15ab3e5f1c148956b06952cfe1c9829f052e5f1c0cf976295c307f40fb83b72c1e261eb7e80d2929743cc27684e30195251e47e85bb8b763ce40a78eae8b7723f469843b987723532031c0630d5601ec4a38127130e43c473c84df0b76252c72c45bb80f6018c35585bb0992251c8788e7909d2458c9a880b906f6261c99286d5053e30542aa85370c9a0a8c5708b3f186230740a7814d1a7e34ec23c8d40983b30740a58d9d1b5e11e46d64c1d9eca5bdc7b64b3f98362cfcb0e8c1c986330c461f8d111a2e11e468a4c3f82ae3acc1348eae98633c2c78084791e112b8656a8adb15ae14445704c158d5653cc33280a119792b860b9958915b527ce2cc8dbc930f018c355807b040207dc87890891cf20edc26f962c92eb25d423e84791c3525d680184851c39252e38896bf28bd251e03d837b0561207e2b586690dc9187eb5f91070bfb15ac37140cb819606c2158d0f309da13cc27184e108060ac402880ca80c717f426489470252018c34886b320fa458c24f84eb20923c4c8ed8951208a187c71b847d182a04dc59f461f867e01147b9814b1b6d018e03184df128e17f424f95270a8a188c9a8819d240605aa031c947024e04742fe84c900f6207c34a84e109d2127c4a5897500c63964b5f87110dc5018e0fe80630c0b1b8cad786e080c70edc4d8806309661b74302861e80c71b7cabc866500c525d64bf898728e5018e30c9035209238dc031904a929701ec1bd86d5067e0a7c2bbc3cd0aee0f2a40fc5fd00f6207c73c9159289e12dc848857103ae396240fc08b103e13aa4a3d39d21e613cc03d837b2656207c0d881b3260e5b2240fc3eb00f60dec36a864d008a028c151829f08064acc1ed8395289e352432886230642356c56e8ad515c21f7c56c4807a20e39622fec07b0b772494100837b1b3617f4b9d83c7077f15a42b5839712d907161a583be80f701ec0e285bb0992201c5ec8bd3097e230c5ec8bd52702207cb37851122c63c2a461c37705fa0e7cb2c964b2c59207e5ec851103e2251c5eb815f24dd201e2dd807b038a207c6dd8173100e306460a8c170aae07cc2888e54900f4e0440388c31295201e0b98c2d2d02153c40348c38c9a0ddc0b9820d0a96433443090d51046230c0af956f128e04749968b450a222d024a5d3810c9a1aac4a5897502ea137c1f3869b05e63af24bac173186230b24a5c64d06ee05cc106854b219a218486a88231186057cab78947023a4cb476548c3aa0a230c614494786ee06c4ace81ad052e534a461d50522fa30ea403c1f311a516ee0e2807b0b7625d23e8d32b01a620ac8d888b88b7715543d7938106ee19342dd87d1023a230c403966d0b36) (q (ReplayFast.packedGroup 6 0x57ca83fc0410f020bd47ff86c920fd1eb63d6823c9dcf293c0f98a8894f71afc428877710221b242cd8ee723f1294e0918a7b14a653445205151824628aa87dd005201a108c80a48b78d2222da7fed54f23f2371eaa2953094e343ec5384d9b9b3611c406792ab1b8d045e34c81171ff91826a098608a27720ac0d64d9f819e367a6b2c6651ac944be274869aa2570fac8fc511d8a921544540510f945615345b345a389b2168a881ce4316d943fe87d8a850a9629c287dc54d0aa6316287cd44922d21474ac94a8daabe2a342a98c60a19323cc75a50c7908a45a4409867b0d421a8c2de8b5ca16b0e4c4694e5984025b540858e58a1570bd486f5087a0ca4b4a842cc5d2ad2323a83fc11f0b4541b628e9656a0cf0e84b7e45a38f0204dc86f831b04260b0412787530dda168c26b86f2a0cb04fc8b184e309d93dc695484df1ee23dcc1fa84709ed71a8c5514f659ed6154c7b249878406261a82fc3931bb1412e822904b1421415e2a48a6aa097152c50a50458aa641062a68ae6a07f2db42a88a2aa07328642a98aeaa00f2d542a98a2aa0071534ae450018a2e2d727fbc10b0ff521be26284c7136221bc2b596fd11bd3fd635086a316b93f961fe8fdd80a613ca0ecc1db03b21b8a7dbc6a30d3e2dd27dac13718f53ea636686c915813e4634f8f909f37545c574855114213e6628b8bac951b557c5464f9597d2154c5274f9395de154c50e4a8b8aa62a2a7c8c6a10d462d7a7c3c54b0a9e3242700ce01054d3ce63478f38855703b41554f8188c243ba7b9cd9b21e5045e2b281169edb0d2c31e4117822e1b8a7b5ca810a9629b27b2c54d18a93d5e06695909eab193cb658c370ba53ce634a856526ce160a796d78d23e61b7a723d3011c8d3c2634f8c4c9deb1accbe991589d7b26f410196fe9d5f16949d383d72af539e65068ab102c22b2a72ac1db0681392635988d30dc20b5c1a04c3787f230da19ecc4d0a964aa463a43398d1e1a5c34a833d021204f406681d90671391e12d82c9054d38ee05e9230986f16942008c369c3b15342a98c569c3702fc9c743398b56096c19c4e01809e0aaa2edc9a72dba176a5f0c2c9065517f635983a70bf922c65f088b09bd30fd44bd4a358d9a28d26e3c995095e366a6cfd29927d226526cdc4df2875352e34a853e9883137c34d4c3b82c2562a61bc8db19b130be1d280d287370e6c1ce80d28c0f1a546a584ec8bf30bf42fc93928b5f182430384b30b5d308eb7084ec9843480ca0544a7894e380260dc8df117130560858180968f3c64be0882b168d2f86a7f8fa897b7456425b944e821b15240864b998a9a58da5cac2fd073e535c1a0856b240604f41b88029272d2d1e45c8591168715ac46f4b1f8ac614fc4c9846908d6536256ec2fd06ee55bc1cf8a63a4060d0252fc39f1161297625b8cec8ccf199c33280d294af143c57b4a358d922f22511c9730d3526161ba9278897712ec7aa8a5a92ff0d2c80d497d8f0256fa4a0ce47172523ae10083cc915722ac92648e9ac9a573a45fc79b15ad221e17e81d727251676a50834083df15bca2f81d51329072682d817d1b8a590a086c50f117d02e62cc869f0b39018e03181c9021a07bc05c8d3a8f3707a428891d0821b1e6c0868173222104360318a5f02e6426450740b9821a07243cd83112112018c3d780b91e3221dc43f84130ad6221c475894106fe5bf406982030b2a23a4b7f494185f625043c190df15ae392461049418eee4cba43bc3932eca21da475cb8f15660bd4997961d0eea2e643c0865f2bde437a443cf190d561ebc4438a59141e0bd43548137047221dc51a97c922ae58741f5877514c613ac3c0865f2fee22da43bc4130ad61aac1b983932a7e034c10189410b291e6e08681c900c61e6c69d87af21e238ea3cdc79b021a0724031887721e205cc5a281e902461b443a1819502be23ac58f96511af123ae0918173260921de8788a228f3704340e480630f5e02e48788b43153e2d1c51188eb168208e4209812309aa15546de830f0b361dd45a590d5234e14bc0b08b1e839321dc0e4810d00c625f44bf85531c3621dc031810d039225f44bf8553183e15343cd86a3130a15824bfc17314ca1a8c17a86bb10a21ddc857864d14c6166c97197c3108d25f643b81c9021a018c69d897d22b2159425d8a652dce283a4bece791c7625e617288f292830dcc1e380fd11d225046cf953e90ef07240b988770da21dfc4bc8123061e08e4571497982e625e2469d5c50dc121de031817314ca202c428905d14b1078e40788232c3d072603181e2821b018c08681c910ee2f6c0b99099158921de52285510a9a2f6443b8bd683df297c2a8854d186e1ebc61741c992fa018c69d8063021a07244be897f02e6234c36887a91b36079c0f783b30a220b9c56b48d394ba57ec69d817311a612fc52b497f94be30dc0f38add05ce46ac25f8c1a92fb07244bb9089021a1aac1a2861d05fa0e7ca6b87350ad621962f992ff06810726031810d10ca25f44bf81c90aa2153461e8c2d02464aa41f5850728f630ea0e4c49f039125f610495fb1eca25f2432c063021a21dc5ca886502e6211443390cd0e82079c09183dd061606541bf949e972b018c7b54877a0561594bca48658a9a04344c2886483c705cc62081e3184a1a8479c44658d66308a086c10d16fe) (ReplayFast.packedGroup 6 0x32fa62bd0811321299e623854d14cd2fae7c38c570a92317a537ce1d14dd2dd6bf491de96b32d642a9854b14712d665cf854d146d2cee350818b0a9a152c53348b58bfa1acc56885650b0622742588471116a00ac0bd4ad1873e5f12567c6b30b0529ee26f815d07b21512535c54d0a9629aa529ca170a9a2bfa3e3d2bf1a7a336224ed25b2c3e0f3c24e87c6945f1a7c3508bf4945328a42a68b649133226499c4a2d87d61232510d5972ae525f61bf908a91971aec459c85110a620446e548af811e022c98948998482360a423c08f01160ab23dac97d109d0afe933966324b60afcae347698d26504c8d886e08eb3323c2a68a888cb7153c53f4659adc64a3ca3545db89aa53ea0c3c3812dde061c44c443b8d92166c2de957d0de50ebe364859b222d0b5645784fc82bb137cb58899482b7056c0ae82d50a2e2d8216ac15b0a3e145c0ae86a30d6e30a483286bb10a21ddc1a4932d023a052427986ef08963be20aec15b02ba145c28f82d50d922d041fd9295169e4aa408e8b590a96508216ac15b02ba145c3649001169e0b542a58b5921e64aa408e83eb28f50b568639647284105760ad851f0a2e057435186bb10a21ddc16a83af265e29621d7c65b25290b5635186bb10a21ddc32c92e307d648020aec37d254a056c28b86a30d7621443bb885305ea4cb40ae811d189643cc1068c7282bb1aec42886c90b364b8cabe884682b7056c16a8aad16761afc42d87a910b21cac4288777075e28bc0f3815d118d0ebe06b815b05aa2ab4b738b7685ab0b540ad83af0d461ae4427878110a21ddc529932c875f0b540ad83750d461ae44288777265e53bc50e8239254a474216ac6b70d461ae416a88510eee216c3d4843b069a1da41d7443b8d461ae4428877705aa4cb408e884f0f02214c0ad83af1196092c1c08bc918ce08340f88c98875f1a8c35c88510eee056c996811d10a62bbc10690f316090b560ad8ad10d461ae442b87c110a21ddc1d7932d29de0474119933907d60fec5f582d517bd0ebe56886a30d7221443bb8c0d049708e4a77415d82460574187415b8876092c0ad86bf10b61ea442c872b0f6a176c35f885b0f52215c37d82e707a619bc1d7875914591ed635f885114125d7455045db83ce231c091955102bb09a40ae443b8496056c51086bf10a25d74598424b81ae10ec0ad85db0d7e215c37d824b16ba0b9c35083d30cde1be45ba87598ca2454a2f3c1f327d9176e35f885110221b2455491f907d65124550854b25522a9221dc15b0876035c59c443b953a092e2cd82391fb5056e0ad843b04961adc1a688b30c9e1a8c35c885b0f52213c3c088570df6208442887770bce0b9cb0988c70cde19442ed91531195176e3108a610bb61ed22f3c64f0eb1092e21d815b0d461ae4427878110ae208442887770d6e0d342f3961314f6169449d947700fa4cbc52282f500e6292409b90df1a1a4adc125813f0282349c6b881131a120d4c5194a7ba65e2942459c3fb1165232e35194ef0df2098cadf4769a9de4cb49f68233023a05140a881df252a4ce442a96dd159d10ee06b815a85ab01cc25e843a82b729ec0ad82d50d461ae442d87a910ae1bec41088510eee1da41739613118e19bc8fd86510d624d3c37c4769a65e28620adc15b0ed229ec35186b910b61ea4428877710a6232c7ae82e72bf20ecc1d784b903be0e04a138ba3041a2eda7aecabd05f60e04a3c972522b5232e35b834d06ee232c17a932d27da04740ef915d02a206cc0d691c9159f4adc68648cb95d608342ac8b0091671a8c35c88510eee48023b4ca7b05ab1adc1a6908717e5056e0ad86a30d920b5439bd51522d10b5635b834d2dce082439b415b8d6e0d340ad82d48afb01fc02293512c2d13fe2be93ec82b7056c27f86a30d72216c3d488510eee1b2417383b3075e07cc1c096e7177e4214996811d03e1056e27f842114f61a8c35c88cb15ee056c82b44ff89fe1a8c35c885110221da43648a7b17e65b3ca4c8be88ed3526460244ff8d461ae4428881110ae1bec412884f11662b3c2cd889b23f208ec56397d909fd1d663bb927d265e282ca688a128e6f5e147ae45e7a65e28322d1c129024e27e227fc59b0f021a8c36482f5282246f47ff85a3159111ee3298990881f234423d84fe849704fc0a092b7235a044c01480cd0e6d09266ed88ee83c30284069415b826e4164427878129a2216439588570df62084351859f0496103c970865307a613fc2f382e900be092497d917b03c21da43ac815b0e0e00d4bcb4385870a4dd2900c4f30cb704749964659a65e29da207c59f0cb2103c2f2424b8b3e196c125507f91b60a0c9cc505790a21ddc42794ef20fe4cb208dc13f0282044c08d4a69a0ae29a28fdca7b152147d662595db18a947469978a929dcf3b9c0f394c11809473e20d888787c213aa1cec39d110d04be9a4812ea38b0de4b4251c181ba4b523a8c6790ea137762878ddca02f039c80b516b81ce45aa08bc693022d01960ea80648f770dd43dd51b381f64892852c02b214937de0428df6a3630d849ff51a78d9a4bba8d1c6c9261d189e1a18626997f154465f428f81160a3a8c0c0cd2a7d1586351856086ab06f41aa477381ca1dca296c54b0a5945be3269750800b0b0c00250178926405a8b5c1bd2e2945863669322818f1a94063515386fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x115642b86fb10a22094604845514de0fec54695832531115642c880910a6196c1068c9318021154542401fa61e26742fe88b518423ad4a248b3b003e2d64256929498431acc17e839f1c92308400e4c0994de3bec10484c9151a3024a2484bd199529a6af286bf289229a44284a6f8d9229bca24539d87ce480c9ce4a7182f229ea534ca7114d14e761a7939ca7531acc1ba839f2ff255aa9d3c4d512e14e9629b86408f931f2432053a19ef2358c6a845a38d2a168c278539d8d2a5ada9cdd15917b64b4c2b84d9b9ee643cc95483d91b3535762768c23297d33065ed86b329da05b46608d5ca71f005c09480caa6fb416494c4e5985fe4df219bd69123120cda403c2011cb2201a70fc51f1c3d4e2e1ca944f17b617f475e92aaa70f0e543598d4887ff0ffc1fb898aa6d32c3425f8aeea6cf48dc8b44289851226029b2c6b706954d76223858ca67313f42d19338a6b3153c8b445d787f6175a9a7c64f20e14d0678c865f0d625ec42c193828baf184c2eb533781ea0aba4cec64f215e2672991d299160941663998d9a8cb7214c10688510d925d7432d880a9867299c28984ba94b7296c2898a749517214c428820d2eba30cc2898c7694e3579482c880a94df103c545401f8d72214c93484bb003e29c4537950114cd007e2a9820d003e2a0c3298a84a62b12ac25b858ca62715ac06941eb83d645ba77dc1731df54c362a9848a933b056c98994431fa22672305c5a7261a182a4eec67913b94c4e0ad930fa88602cc35b923ca613116c9844231a6020954118530d8be241ec6a953098ca2354a2cec59d27254c1617383d2a5df4c04aea52ebaeaa5c0a6d4cda908a7114c03152dd990e326c657888f18d14b56047808b016e030ca035087a10e4d42969c6b3019a0e9c46952d1874a3922965d7532555197632e825aa5830e9c61742db874a0b6a6e5cdcb00c538ee71d9228a3f71acc8fd8340a4eb012c8479274a57f12ac25486e49aef0a444754d639ef2358c1318d76a5730e841b448ab8b5a22aa959cc691936118465745f58b5a197c6c085f5295126762d3864b0d62197c4ce88aa83c7078c44d4d099a1205f2955c6630cc2034a951c2cf1da94a76b678af6a52f51341e6528fa51e2f02346c6a90d191c6640288390e314a3e5608bc2a46f48dcb17528b845e203293fc3972df90bee35182fb2619235e23088d6a4f7116c8f743ed87da2a1c2a58a7287db154c2a68c5a857f0fb415f4f998a3a3e6293cd33713213dae3508f6a933b24046a98613059e5e9a437c86f1339496e2cd859f1621235e46888d72c252b06a5995032c2511ee55d8ac1157e11ec55a525985da0f0492ac8df0b291a3634695daa49f493c5b186a516f5493e35386a919154936325825d1fa2175291fd443016648f61fd8620a473147428b8af4a46f15242a78ae6a23b329c54a81ed181d421e8aa90872119207e06680cf0732207a63fc51718fd1d6688e8758a463166c37942c58d6219342d682c52fd65ec2916ca950aa2329a912d6291089317e28d8c5ea43f5c0433446198c32018a90eca970aa631b290dd43b08e2573c06792ab0a81367e6cf93072ead480636586cd17090cee359833b23f746243714dc3867e370c2ca51df8d9a1b245e8505787fa4a6271cd3730dc538ae0bf81d503ae1b8a0b7c56f02dd38a68b7804d134938666df8dc3017e415a707ce391c32337471a8e2b1c52383a8e8c0cf246d45ee1f59408a2bb1a8434f8c82a18f19eca67489daf8a17f42b28acf074a496444e508b8d961b3428b8baaa0470bec1c093089b43408c90e4c45988a307c2308c348c1351a43044cef99de034a130c0d104c126a66d089a919f936366c68cdca10f131c2ca5085888e1652840d7e9040a16523c3c7870839367eaac900b1b3e26e2827d01b1ec2053477c503382ea1394236854487d31a641f4502dafda413c81984292059413e217842520754096ba782a69fb7413c7ed502383d2079c6054d97a04a365c2159022a0b315342a88c5288d315b42345057883e1142824c6cb0d9a2ef27fcc6cb0d9a2eda754c5170a3a3122735c2a5055e1934bd446198c3234f26c6cd8d1c69394e2ca859101fa12a42654e37a7aa09949e84da19cd605440a58e5280073fe47988fe9204e3aa40018e3699cf339c1318ce8886310c46d08433085e36ca6d0cda1086a40ca787d0091b663a940a38f0ea013130425e8ae8a0033c2c9688d189fdf35f47f9842b1fdd0ce62d28338886340d482484311b6d3ffe25a86de9fb7307c25f8c3c935326a468e4d8d886a10ac7154d839b0636327e8c2cf1e6624026c3c0570805127e24f95ab1b0d3ee67e3814f1d9d35866b184251ac13e3e80a9005090a3882211cfd51fa2108c7ec4d8da012506c6c64f7f9efe4f846ab82671f1d3dfe7dc98031efd151e6ab8fa508563e8216fc54704ce0b7a2a3ce81028e3b52234c4690a8d3f4e7e98d670852358a7e9c42d086a3f4a7aecf5d1ad13e1e6b48fd508563f627aecfd1084e3f52103c0bd019a081a6e5d0a90c5100d601a80330045361e28d85151901360e6c18d8b0852361a6c1c42d27e134f66c89015085640321f4c69707d134368f892e729e51f0e25e87c2930f03ec266425784ae5aba437cf1910de1654bf483b7130d32fe1668668933b1ac478c886f1a9226742ca4c5f8982) (ReplayFast.packedGroup 6 0x348a0a1c0c5072a0e745ed9159289e0f349fa81f70f9a050c93f88ef0549050e12b839d018a0e549fa9159289e0f340fb87cd17b623ac35b861b13b6034c16b82a50146067c0d291c91ab64244a27839527ea2f6c1e681f701a60b5c95588eb099a45648528ef523121a644b98f0f0a8a0f7c1ec8452818b095c1ce837b12720e4c0dc92e50d6e03140a183b505de1b7436c839906f606141d585232cee4d244ce80ab1aca123c30d901d1ec240540de85790abe45aa0dcc939018a0e741bd86b7266a06e433288df136106e612b839d06f61adc99a8939018a1b7436c83930732186c7f08397037232f495584ab1d6a264c9b2847a872f1b741cb96770cd2160e25889ca818b0e741bd8939072603142c192e5028526761c9839906f626c4046808b2e265d620a1d073053e050c0d74807900e0a7c838458384ae0e7449c8393018a06e41bf837b0d6e4cd44d88f710b063c649a995eb09660d2c58f8245059e267435086a31ed63fd45b082391f092c7e30394a8933b1aec4278781133a56fc510499d9d6a43e22c1c0c512720e4c12b839d1ee23ad435b861b2a4607141a5847ba5e23c220dcc37b03fa497c0509713028706cc08596be818b24e41c9839904ae0e741bd86b72cee42940a1847b05de4b9406293530ada4c944d840c5a5ca0ed40c2861b2a46031476c8f611f2e3f2c80f8ef9137a41c416181b9091e0a4414f8fe31c42021c01e80d9232511ee1ce893907260e5c1bd933508f61ac49a9856d1362471405087111cd511ee12b839d06f61adc99a893907320e5c1c985832cee0dfc30d95231f22237c4d897fd02be267435d885110ae1e2c37d8cc508f526761a592f091bf0dec0fe834b0795160eb3b8201124a160ca1385650d22237c29f8cef163e11c4a4d82ef005a597a49cc39d06f61adc54582ed1f2626747b689391f523764332834b21220f127d4c6b7073a2a2c1768f93133a194416e95c50d3a4b7a49cc9391bb219942b7932719d924e633495c5096212dc49c499d9f261adc1ce8a8b05da1b8434e899d1f52409475a9367204a095c1ce86b715160bb47d486e10d62513430d82ef06f641cc14f938f06964234bc55025873a1adc54586e10d265f5414890709f531b8434886e50ade15b4b6d8cec933b24944ce4f93873a3dc632690709e1348dcbc19168916755148b4467da9d61b7a1cec3791166513c328839d0cfa3e6c7238f93109645a437d867b0d3e3dc432f931b1e124da27b8cb0b13222bb2723d159289e1acc1ca83792e724ac417e94ed04fe32dcae28c3f8162196a33ec257073a22cc8ac8555289e2f6c1ca85fd2f8a30fc7238b771d6a3dc433e86a10316284c8d38ab6873b5b9c1ce4f09a89e19445ed9159072a0de498c91a305ba09cc1e382a503a2081c4774e4786f219349c5808f002a40921cec8b3289e194412b8c3f2a2a0e74723867920da5122632cca313223192723c6bb22d2215c36686fb177e26445d1439d97b64564a2786b3072a0de4b9c976725620bf4a76839d137a09fc3e68cb7078e571407985e90162356a61fd1590aaa2f6ca2783950bfa5f147b28b771ff245a433e86a103162ebc8d38a7696ef5d9c9588ebd0f9922ce1bc8c3f16ee3e6c72388b31e123e4e8fb8fa891673e6c1bc83931df622cc55686c91e133dac8b448b39f361a8c35d86a3227e390c459811d0d961b241f593229c8f3e6c12b8aa91c861b343648abd19962c4a5bbcc3f2dce2dda6cfc23926512dde12b951516ee59dc51a8ff522d12dde1bc83931df60e4ca8a8b770d9245a4721880b0d3a2db45aa883924f12dde5498ca516ee1a8c4db4c3f84ae3c247238d9f2cee3ea461f8f6b1ee31aec8b48851109e2d647c9859b2b024b8a6cfc6b70726367cbb2899d05ba3dac9764e47a0722aa472386a326862af2784d6e704ae391c7fa9677146a45a461f8f64933b0de437285690ad626f44ce4e478d6e367c16e8e470ca23fd496f4efb850e495ca314e4787265d944c295f30dca207c2b489bc9c5313542964d9f869642526bbc65f2be533be4928b1f19dd332e143916f03d638a400b801b253231fc34b8d09252131fe23397e108dd30fe26f8f7120b2367c9be4c3384722ad2610d381072235dc9584c098d7e21644048e0297d7147463f4b3b850e1eecbb18985096230fa3a8c751218e45a2546d12b15dd2a2e1bd899d86960f0a16cc2d9078d13f600c825c84af4c8400f92d50b4a13f44ce86b728ee0fe44b986b50b4a0d3c12b8c3694df40a461b4a69a64e137c66c4a6387f210049938973214a27e46204a5ba1661f3200fc0d7003d22d699384df159e5f142b288b50a7e0e94258882a916b2b3cbe29427074a491a32ed1852312164232dc2fd14c60daa324d4012fd108c61188e46895b03748b94455a69a581c3288648803f007c22a95ab07f64aa4987801f08aa196c99084ad148e2a345f593051f35196e36586c92992570a256c6d122d21ea4350869f145e29e463e88cf15f1115600f930f2642267435b85fd116a3084845845507f64a54275810f025642dc1a786992412006432e445588aa30cc8b486a11e11115622a86bb0cfa1a8434f818b14f22ec461d8c8888ab214c545820d14b5007e98793210d7e007c2568d9b08a912b600f86bf261e4c844ce86b7095a115622a8a68895b0bf4359939d1881)) (q (ReplayFast.packedGroup 6 0xdd41c984531df525d6948869708cd0f861ba8b2d06f20d1c521837d169a426c9fd841d22160f8420d80bf019e2dac00d8b5702fe058405289751e4d2d365bd8b4d16c6102c1bc83470c4240327bcc23322c1038e07190a89e9f584cb94932c9e9b476c9624f4b81b644f2770cec526513b7e8ab8ec58466095a436c49108f221b2761c363258d358e04393469a0b04fc0a0801701764232488c9111d8634141318d6309f6341a682cd5109f63412761cf7904d2099c7614e3d839e0744a2f4dfd82aa4f6c681c14f1c813396b5d8e3d19ca46bc0a98d0299cb38f4aaa8ce49bbf3f541318fa09a17342c7708ee31bbe0fc476f4d0b829a37f21f1c3e31e5924467c484fb1d8a24446854e8788a2163425996089bfb3d3c6fe8f4b07e23d324afc95f1efd3656afa84ec9b27364c2148d949ae73a1c6b981471db946660aa8435029e39328c9c65f1155343e068919899e353dc67881550292343a498c07f02d224c28c5d1d3019a45d28b9c2cf289a0a92237d37708dd45be553813715e945ae8e4933700fd44fe07b893085970b2c86d4f899ac63e22895d1b31bc143f60a48cd69fc3548c7f090daa1f3107420d80bf231543de776841aa19f1acc1ca833722b1431e27484508e3712dc38d5095a4064614b89508b8b56380427545b1850616c282cc5551bc1415e90f94f2a0835accb5390daa0534c04b5983689ed73dac1e245ab8c9e16ac11f85d89c031a54a3b88da85570aac70045818d9616022c3c6510b0d0f868f8903d08360f8429f50258d5e1b1a80fc6cb0aae5622296c59f0a59401e1bd93869f534c6c33686810cf257427cac183216e06b27c9c15f1f230dd4ab74f85a19e066a401d17d10063baa7b5d1a107853ce634c82ff0602308c2768c0902553bb63998eec867700a417f833a9e1f05846624f09803a432c09e462785fa0e4431394ec88eb4ddc23a4ef597b615c48ac4ed99952153c6364ebd8252415a72ccc231811381617e8fa29bd30bf439b83752b2a0e7c46945f98d660e7c2fc4d99853a045a6b2d20728d25b426a5c2832b793326051938e998319447684c2f8722515a604cde913a52cee3bb878b14792ce635b837b2a8129761bd83932cb25654ac68a5d0dc12b4625984b50dc92a4e2b6866526a5114e59d9416838b061c1bd86b7018a08cc0e284530542252c08e8e0488a70dec1c98a8b051a5f5ca31836d0d26075c0ba8da6838b03140c386b720e20a740e24315862a0bb422943bf805a523a18ac201124a5cec47583152f8e0efa529d2ab130928f68ad92e9198928a60ba87130252577494c49b7888e13aa4ced06321f923b62cc899c8fc71664a7d456186fe35da147ca290aa20a3a284ca530aa254ba147c549144d061e08b82331e21045e12b828f030e14243598a6d022e31740628be903da5454625850f034e23b49b5450984ae061c1478a6d16aa1584625428f830e095c08b951515a21a848b486850d920a3c652850915250a3e12b8187018a045ca8a828f0fc62b4435091690d9a1b2c2b18a3d167226dc6474b3984ae061c08b95152a3223a251ecc2f14792b4612b8187018a045ca8a828f0fc629dc2b18c7b03da4fb457b47e397e63014a1a86cd0d922e24606873785fa0e7c7d1428f830e095c08b8b39051e1f8c39b86cb191e2a044dbc1ed18111cde12b81871fea1cda3f1c28f04ae03140c381172a2a1adc3f1834904123b9c66447e3908a5b3c866951b16d90a3e12b81871fea045c63d8a77136e2d7208bc117030e095c1478ad11ec90a3e12b8187022e1f8c1474ad18d662c7a3f1c12311d10a3e53b86a122d21b2c3668a8115a228f208bc1170246330208bc257030e1f8c08b8f6509be330408e84ec822f061c12b8a2b1fea03140ad8d4b147a061c12b8e430d962a0408b828e9a970bd43668381101657241ee8783028a0c623f1cb39018a095c0c38bf30d423e543598b1f0fc62ff23e4c6950f912ce612b80c5030e2fcc5278561167125f698d880512f933060c382572b1e401c4744c2f85fa348a4eec5fd0d664aac36f87350ad230ba2b1c7a10f4627744054187830e5b9c7cd8adc88d70bf435985fd163e0e7c39a83750b3a4e4c8c095c520b602c20c3ccc1030e5b9c50886b3163e410456e428f934a45bc9488fa327220a3c00b81d502fa5f842b1846b1a95348e7d190f7272133be36586c918ed30262878c089983061cb738add0aa6152c7cd86b3163e2852618cb5925d62c7e79c811718812a76291907a830f5b9c54e8aa10d46031456386bb10a21e2c508815b227e332c0c38ab4953b03140ad8a9d15ba154c5048ccb14160e04509813705f52b76465964711d12a76062815b153a031450685531c861b346658ab09197232c33d8679262d29ae17e8c40933b5f0ca7d4993a5322ed222ac5970c9a115249cd24924a611422b0c5170ac123a6a1086790d0a50723b4c4ed18465114275422d845a1da22d8c5b11cb111a6272846891bf15245354877896e30c23b7c86910ed1c7625788e88af31b2c917455f816e3af2158c37d056111ee3598adc88a724946cc439d8d9a5272147c0ef051d06e638e90f282871dbc3ca8386818b0e741bd80c522b2050c839829f037207dcb4641b9873a0314a278143059a1adc1778cc122b206e41cb8bdb0ae10e5e5ed89250bfa25b20dcc56f264e) (q (ReplayFast.packedGroup 6 0xeb454b87f385ee30aa1d6c1c118da0eb476c854b116a327a1d6c31718220df436686d10efe1e4c1d687f307b90eb636681c1196231b443090d50d660dfc1d68a3d18521b8a1d6cc6d0d9a0c5c608930b10721acc65484bf055b0dfc37186e10aaa194487383ad0ce50706b3e8a9703820dfc18b88a71821070639a81c12cfa0bdc3668a97055a3c14501926d02be058464f946521c21f4c08e818d09be4a642a283eb08b64c346364a038d9a4a0a156c317182247a4156878b21ca32a20e0c31718221b340e0967d152e0ab4a738ca8855b1accbe286e31916327c2aa84d50a9a0584774852e838309cc328864d14060d4c78281c106fa4584783823319520ab405089dc9e0f0df48b0930b046620e41538c6d05ba575a0e0cf05062e304435986cd152e3c1c654916110ce5dbc119874105ba0702783ca97147a1b8c64f8c8b0aaa13548d34f05acfa2a5c2a8854d1952327c51ec31718220dfc1c097c516f51fce0ef8a3c8ba71dfc51e4317862e2a5c2e98b7b0fe648748884e9d8f76495ca3347f3862e3c143f98bcf06f21b2477d8cb0862f3c143f98bcf06f2174c18b80bd01a209fc176836d11d605d463684cd1952327c25f8f55033a067c95b91a9054a32c423984611e0e46dc74e81471b553d5618b82ed0fe65f1c5e74a53851a2a2a18bcf050fe62f3c18b80cf02da4e4cbb18693050e19a43704317862e3c142e98b7b05ea1fcc5e78a0319da02fc5298cb111a61b24349869d132e5f5c64f8c8b04e61354a40859b01ae32b218bcf050fe62f3c22d87bb062e599c6584f058fe60e4c5e747f3a6421fca774d0d719893abe119923e8fe759dc65687f3193e31b42e98b7b1d5e083276fc4d52c4d1fce6568cb106a223cc76c9465102a1fca757d0cd04962c626c9c55102464cbc0f48f848fe7526458c45d38ba61fcc65696771962166c6de8b188fe7035c6c945d38fe632a4a8c8c9f191614442ab85d29d37155c2a48867268a1fdc0ef96488ba731b42e98bcf0d9a56223f9c11d0fe63a6c8798c9e9d37364c1bd8201035a057c64584d52ef214bc6cbc54b18d91fce08e8d9306f60804b6a85d3179e1fcc3fc90cd0f2628f41bf91ff078d364e2e98bcf185f0bdc90e8a9718571b343e54c298aaa327c4478c8a984f09cc93d85328ba71acc95883912602174a401c511100525be6cb896f1b2530967ec8ff304ce36ba5eac5f305ae4be2488c9111efd2e3e29d8ee896830c4409b8b411e0a34148e591631b4a3da40a88e9a9683108487c910b08364fec015813f20012b5e0f485510b11296600c922292df10d42169020926f3f4c7c345d38ba630ba463c6d12a1245a2455d0e322b507aeb3e81eb0165210e2d286110d5a55ec94680d105ae42a4a4b47b58686401a2e9c3730dd9038e0718bd50ba64c846124789824607a4b794721acfa3bea071c0e315ad064e0ad956d25c1038e2e98c250c9e1c8461480e3184e194c0b982e70cde20e442190730eee202c3d48a5927da064c93e915b171d1c863908ad705ce1e2441e87a48f13174c612864b15ae41cc17388c714b11c8632885d3184a5e745c785d3184a240413980e3184e2b5c390837f21b630ac31094f12886214411990d88e431e248f446ed85fa4bbc32d45d38b72018a071c06301c619442e986ed0c2230ac3da88391076209442986bb0cf6197c614862d04e61c845c783752ad51c8637686111856038c3288ad70c9e1c8476f47b581c619443378ad705ce4c845ea47218ef61bec33782e7215e2f52376c5d30b4a25bc7aa45d39682174c3088c2b296621443bb94e90ba6184412b8c2a8ba7193c5a085a501c63eec2e996cb04664ca461586ad2b963aba071c0e30e421ac4376472181c619340318ad7126e2e3cbee86b511560914390823322ae1dec3b0968304d60b9c5ea472181c625bc61b80b28ddb1934b9882cf1155038e3768bd5289e1bb45ea872100c61ac4a5786df0dc212cc1c980e28e432d0412280630d625c2c3708c2b06fe1ed4a5946ed80c65c2c3768c2b12de1c6e700823f04ad1bb69a9806307565c2c615815b257a1bb419795f28ddb018c2d286b129521c6c85483d709d5151e34d842b85063802203c39f0dc100962a38f9f086a10a46a84021a36625dc30a91d3004208246ed807b22ea50c48e384f30d221b1c27190810b1a018c8c48cb7068a0c440129199080e051c782842b1e15101ea068e9a804b43f40128daf0273345c0a48cf6804b5c6406a8025010a47147f78d1919f2369408381bf031a00ec24987210272101c37687170cd60adc6dc86dd1b2d1bb601d818d010a1c2c37691c3238208442a38d251b591c86a158720a38b10a49fe8cf2a1fb008c87e8cdc804b34bc2148d28804313cc4bb86152366009434c91c51a1e008448487b9056147164bb8615236613848e28402a3a7138434c8691094e42a4259858d270947168d989770c2a015c34882b106fa0a940d8836524061b1c1a292f30be6436a8d9c69128b100963489459002b0054012824325a946be78c85fd2f82034a1a4c31f0691468e72890770b1946862b284df21e623cca6f8a010ff544f6120823f005d3f561a286af069d3e86076804e9d470ad41318ea28243084c09082632e6d3e263088fba9e4f07140ad4d279b1e14a46934d45993e2dac1238b06969b05340a78d4488a7) (ReplayFast.packedGroup 6 0x11147e383f11f81003e00080391abe003c7678145229639ea007c00f1cf6054c7e3400f8072357c0008076800f1214b1f91e680033f1c0038f3f00021a5c34980bb029a0074767400780021a5c34980bb01e6357c00e8fb8800300046af8fc71f72055473d80bb216d000645a8fc500023f0407a8fb10cd63f341288fca800303ac705808301e63cfc07a8fb11f8e000445a8fc501aa012c7df800708fa3f0c1ec8e51171e148c78d8189036e003c0b38101020e4624767400f892601842bf91270e5a02d43a282e303e9001e45a8fc5092603cc79f80eb1c163f1c0008a030176405c3ee87db0f6e1f1438592451cf6003c003841109f623ca007c0eb1c1603cc79f92451cf6035405d809b001e06140c485231b8a3c6a025c0f31e7e03ac7058a03116a3f14242803f202e1f743d88d7e801f035405d92450136126448a4001916a3f147e480010aea3f1a000cfc900023f0402e8e0b00963cfc079800f08823f0a007c0f31abe01d445a8fc5092a280c06a800f09861f6c385884c801f03e47d8808300c222d47e284951406035405f80bb090a078c7df8faf07b24e0c15984710c4a003c896876d0e2e4dec0e18ecf285e3c6a007c2b300c209ec95d8211001e3ddc69284e700ca3d2c0e181c71e36044476740658f6e104428084ed230a3b3a025c0750106018445a8fc5092a280c06a80bf037a01941aa87170fb202bc89684c31abe11f424280f51f863efc7d8804b1f96112c4fe406580ea22d47e28495140602bc6af80f51f620adc1598fbd1f5e01943ee87db0f6e1f14385806f1f860f4423e89070936118c2808f1b0a463b3c1b2818280df22d47e280d503c64dfc7bb8221014e0d94037809e83c712141c483d91f7d019650188b51f8a0354261847d1f9601947e140af80d6077c2ea40759f9a01d47d880f501f22272056c523270501d645a866b1f8901961c486eb0bde4dda02ec0ed1e7e03ac6af803982ae3f1a000cfc9000200e47e183df00ba357c07a8fb105720acc7e683891f5d017601c8fc300ba3ec407c8f3f00ca054473d406f83123c6a032c06b0176019201cc8b51f8a125405d80750fba1f6c38387b10f8a1c2c01c8fb101de03e407a8e0b1e7e11f4922863680cb42dc8ca4039940622d47e282b705720acc7de8fcd1f5e00e470580651f7e02bc056806f1abd019694491e70a4614a40c280651e3502b6b4f936e807303ac6af8fcb1f9a280c45a8fc5015e3efc01c8479015a0f3c8cf83f304d2078a03aca03116a3f1406a84c308fa11e47058fbf01de3ec415c8702800322d47e28fc90002382c07580ef01da357c7d880750cd601747e68fcb1f8602bc4368fbe80eb357c02d88b51f8a125406a87d9232e1c4c8ca405d916a3f143358fcd276e3f2a000c8b51f8a3f2424a8a0301aa020c0008ecf00ba071c3d5871f0fb22004261847d1f8641ec291855d09f23f1a000c8b51f8a3f2424a80d5017e02f405b80011e7e03cc8dd8d5f1f62016c03a91970e27480c78d47039f9a02bc7e540758066280c45a8fc501aa1c0c3ec8075098619acb4f84851f9a02bc7df44419abe00cc45a8fc5140612b2000c083116a3f147e48495140611041aa80010e2612b47e1471380b6357c84d84451f95110650188b51f8a03543ec84c3090a11f47df8fc321363f1c2208712940722d47e280bf08423f1c21784291f7e47747e049159cf624547e149fd87b20e2423884031f5e18942e792bb1eed24560c281891e36042ca1248f3a16e3b3a2eac0bb0ba922d607d80f7113b02ec6af8f3f0bab46540a885d48e27055c6af4637a32a175685b8e7a8b031754ae545658d5653cc8fe86e08ab31accbe9945e87075b9c55d4317922a34c20e0d2cb0cd104ce0ad8c1316fa0e045e8410583822f3c1ba8105152e04cc64f86cb0a9a1b548fb92a5191631b46588cad041a218426a859b1046589c60e8b7a842f09fc3344133862e30440828a9703822f3c90e90f32552468408e8ca92a9a51ac0af850714f504160e08bcf020a141c6584105820a32a4636813307d6085a099c105195231b409983831962085e364821710650e0e09981051db231b444e8cad195207045e78377050e0e0c4ba8175193e2c64297c6cb21310e0e25f845b1066334c95384a525ea46a2099c89d195a0c5c0828ca903822f3c6088c6d1db212fc1f78c43191607cc28885811cae04cc64f86c906fe3af43898cb0842f07045e7845b08c23a7c64f41058ab2159464f86cb03822f3c1bb8c8b09aa365c082956f29ae057c2aa95e6820b15642b28c9f1b2e0dfc64584d503822f3c1bb8b7b249e04141b481c1179e0a1c06b8cb12e4e32b2082c559062e30445bd838306fe493c2b28c9f191613540e0818513fa0d6c34986e30aaa365c17a86cb20d21b4443090e100d20f543bf90d5061214bc10b8041020915961bf81c1179e222c34c965c8ab30c5c60881c1179e0ddc2ac88b5193e05d431b83dd03be37342b2812e8c6f07045e786c90c6e32c245ac6cb062e30442ac907505ce2c6244ec1c1179e174e1bb92a48ab331b40e08bcf0a96156464f41c1862e30441a881c116f60e04617837d0ba632a463683ad0a9623cc64f45d38ae60c5c6088c2f03822dec1c08ed906fa0eb6366886107ba1b448a181df0ba507061a881c1075a2a5c45a85510a9a32a444e8c9e916b)))) (q (q (ReplayFast.packedGroup 6 0x285450887170fce13ac279869528ee00e23f3c87b07d61aac6f0897714261554308851509aa286c82687e721e9205e8d0904b102e22f442686ad0d861b1c18a83451bc215ac2b497c1088359f44b684410be61d7a426d1a1102e412c45e884d2111205e8d0904b0a9623148448817109b0c541a2884301ae4a6a421c6ab1bc215ac97f85691e721c7c41bc0bd074a2774724481792ee23148808611062a1c5cb3e8b01278221ac6608440900329ec95447dd824628223edd6050e2d1bc635186f08c275d4c3094249839609220c1c6a503051606799858080bf017c6b147c5a88e45ca3dfc3fb21151ed61be8cc88f630ddc514461f8a96205a1ecd1a10c3d044e08983d88f5f16947c441d583aa3b0a144c08f05111a36365868c8edf01ac71b465d821219721cbc979072d1db602390868ebf1acc5ca475d840221da172c2e50edd182e3058d808e8b153c433472d8b5622622afc0bb0abd1c7e41592548e2f0ab431bc0d700c5142ebbf93f500fd0ab650786eb0a162b6c15690f10e2d0ab6507850b158a2b6c2a886eb0d5605cc56a84bf29ce202c41c82ac8a171bac8448063141e1bac38f8343153e18dc9978adf0a161dd238fcac5141e1bac3d78ad9068a048c0f396f31566535c2aa8f9328b9142e37587af15b21f843c086a705ea05cc07184d5026e437ca7d831b06fe177ca2f85550a151c5e45f8a9e8dd72b8c375823304ae018a375cae302e61bac46341c785fa071c6e446eb95aa153c2a58ad923422b6a31bc6110c5e16947dd462f8c22210c32796d88c57512c0be44ddad0e2dca26dc59f11ed128e1db95231a6635a40a9814d19d2461c68343f786ea4a9213bc6ab1bd109d61fb88fe812f0dec9fa83c703a2199a04ac46102c25bcc898915b03761dec3ba877d105243548a1874120c214c493681990d0e136c26e827504ee025c04a862b0946446a1b3ccb706cd184e0e381ea85032aec1c18613177e18dc1408bc48c272aec1c1862f178a17943098bc0848b2aec12286eb177d091612287132c0a2f12389c3830c5d1c0e55d86eb8706091431b8bc52202159232dc2392c7118de1c18d9f164d10e61198116870709141c18bc508720474b028bbf21e62aec5da96c30a5d10e61c18bc508722e841c18bc5048a58145df8abb04720b9c6de860d061e1a0441c877b213219dc40a84830b8510e68788b86880b36f4340909886730d3c19c438395762eb482e885110a620441c1811d080a2efca2a8239277d101612283fb0872264a1c1cbad20ba21443bb8abb291a2efca378256848b0e0c1228bc51d8a2e4c55d8245178a196c2028bc10d3e1ae442b87612c660e0c3278abb215e0b9c5c34405848a2f1432d86bf10a21ddc1228bc50cb61afc1228bc50706169412b8233080a1ad4429830905e631045da8439841a2e82202c245178a196c1c18b270d461ae442887770c6d09161c18245170e43c455d86132e162f02122c24515762c9c1d583830bca2f0412382e717262e8425e867710761d7c039826e848b2aec1738b930cb60e0c3578bad00e62e8425e867710761d7c3df826f08720914202840b294e2f0232dc65b172509c611c82e704e213dc3ae465b8a2a2eb21c1c383178a2e4c5df8ba107de24bc32d86eb0f6a2e1c55d82390b8620643b1807305ce09c2375cb93177e2e845938abb0d070fbc11c94150495196e51d8b93177e2e841f78abb0472170c40c877f0bab048c187438387062efa140c2810ba918dea7482568c5f3b845934613964e091c2ee8613178a0d2c947924d0001184e2ee960517262f045938bad081614545a045658baa2aea140c5e5177e2c9c5c382810ca2436c1bf91e2850317945df8b8705022f0c11c943e8503197c32685ad0c860a042b245e58c2258aa2eacbc12d164f8a2d0d071053e23aa06ecff721e5001e06e80068493067c12445838ada160a2cecc9b0aff08e45834575ab922dca2aed5572bb513e60918a8e8937116c0af897489331b2ca2444958822056a231c3fb08c512162598ffe88f342241db945e822b54441cf82fd25e604542ac44638c2648521d9c6d125421ea425c93f7076511062fe94f321b62b3c2b483a5073e25b2208c34f0bf1103696c92ad28110ffe1238fa887e70fec94a805300710f7e8e591ad078d0b8e35594d7073e0bf4bb38e490ad21cd4ae29203017a0b4c17143d9864604fa1e8d15906950f3e7048e1104ca337a1cdc2fd0b390e2660f8b8d1c3e1a8498f435584be4c04a8642e38736543215cc62f1ef50ace10181fb24fe3c64069427ba35a38e208dd1632bea046a128d0651bcd078e3de81ae838f169c233823f0482593c236802e8387013408581a1025506f61238000836f014cabb41898d2a17242784183881a16842f24111907a5192087c9a722d5040617390992be21a04a2a40eb873e196a057c2331f19029e1ff88fe813f08e484c86851f19026e32982e7106d01de7a18d3280eb10fc885406faf1a5d84b044065997e2a2a02ed1d726dd012e9558682801f12dc0694001801e3cfc02e800f1e7e00048aa8e7a807304ac08784ea800300047e290792831000600091c90002003c79f8039067e39ea01cc04b1abd000601c8fbf001e3cfc000827d00bb01746af40398072357c0078f3f00bb012c73d91851f71012e0aa8fc68073382c7e5800100fe) (ReplayFast.packedGroup 6 0x1600282330da641cc1bc820906ea432401e81cd09e613b41f586910d32138427184730b1a420443b9189016e0c7489e847725e60dfc2b38f3516b2428a2b3cf650ace2af48748b888acf3d948b0447789da138c2c6918906f20d14377447386f208242c59795018244aa0e6c0050da641cc1bc8209039a162cbca94010da641cc23941cd8da641cc002805300720de403d803d10ee0734239c3f310c5073636990730e6611dc1ba8c1506f242a4a9285c92c4a3f54359815b11ed00f6369907306ea366a002c6d320e60de46ed807b04120dd445e8005264e26542b3892d11de0a94879828b00521fea002c03d000a23cc369907306f2376c1048375210200e407c80192cbd00f600288f30da641cc1bc8ddb04120dd42c580392f2a00641458472800b23cc369907306f2376c10480050b165e540e681cf20f20dd4369907306f200f4a348473a2ee0a9201ed229054a0a2c00c8029025613b401e869125e64b5a012d49d0209001647983750da641cc1bc807b1bb622f4104857308e621dc01283fd0b1a420406a80f9054a51a41458029231204ac002803d869e1bba002c3fb0842045c1f591010cd24764290904b0e460e7419e8123004639cc01e84ad1d4e3a6473f800519ed0cf67258cf51a5500961bc86d320e621dc479837500f6376c45e820908e6045c8ee88f72ce20cf484089770d5603e409882a509da51a4012805980b23dfa47bc3752112290c6c188f690ef21dc10448f7988a2e6c7928c3491e71b4c83980ed1b7e494c27948bd9ade279c07c9460916b07fc276932b0d3220ac8d792d0867b07348c2952a857f0cf436488b5057e22f483682570466231a45ec8bd0e37147c38d48bd867a1b2415f88bd117f10e446348bd917a0cf436488b5057e0c540ad85fd22d246448ae89af117d0cf645a851f067a1c6c45ec25701ae0fca45ac2bf15b917e6359976705fa17e452e834e913b1acc1ba956f073e55aca6b81d714b61b8219ec51719090afe44e91a1067a3c9c15f854b113a22d470f85171306313c2cd88bd07d64d6c5a38c4c917f5f0460d48bd89e604746de8ae48e37145c071433d857e152c70f82bf0a96227445a871b04ae0fec94a8233023a4ca4187877f10b61aec350869f169e260c5a3833c8e370afc2a5851718950afe38d889d031622f497186bb10a2204444d804307d6213c21d859b104a145c62389a311f20be423f82be917b145c63b471b913a22d438d851718e51c6e0c586bb10a21ddc12b82330e364a5408e830e8e375b5c12b871b09d6308c1fc85cf2d9625ea38dd6d70e3522d645e88b5117e43fc35086bb10a2204421c889a917f22d445f88bd2dce284a45ec8b5117a22fc53a854b14cd22fe2a9854d188d22f645a85130d42045c25d8f6504664a5408e94930d7522d68d0889d913a43cc954811d07d656ac5f583fb28f641b244ec51d0a2e31c42a58ea89133456c122468d812628b2295d55d0aba14ac346435390da22641a9826702aa340a1a9cceb06a634a427d8d00913335cc16f83531a5d21b643693d71af921b64b182de8fdb0b9c52747278c7619a21ceca1914160e7450d472395ca2bcc57c97e515ed14867bf93a1122214843f6911f120e1c8a02cc7271bfa21b40a480588e4f1c9c673826904ce39b243bc0f3210121b66fe93d690d717c48f594f285970b3416541459a163d4477281451d1501de03b8eb0909b351c7ba8ec08fcf3cec7a282631ea514be55a8ae907522a82207cb530fce09141bb852f16de4abc4078811104620e48fb8b71013a5664207961a8a5f1f9c12285b9220236ec5b28a210a5e2a9a3f3cb5306a23cd43f383ef16de44045a247e793fe09123d6c2f5231e4cb2124c249033e01ea3b8c54f10c11c2ea8384708cbb12fc85d86792bd918be86694e889a316641258239266500e601c84f288bf433442989fb06110d56317879e840b1abc1bb94d7073e1344a888115196e0d5206dd32100c502760ba880080db153c84c40258d221b0c27084df0d3200940368717040a0eac87883c103f60ef4832905b0daa0dac43f865d0b1a47ac314896f09d2368c2e5845f08063fbc6c68031056e036c17587710e16027425e81479b5e3c2c0a38ea08cbb1a442c58de08c1f483c307946904b24a34bc74205868a192426f807b07ca474c6ed86910d861a6497f97950dc20d0486085f30c52410498091db23de19a2012c717004a13ac27986910eda1b1c10283b7039e474cbca90c10c51081601284f3007213ac34886c70d861a542ca859109521b7432e8345064a081232ec591004a165436e84a909d61a4436184f30072006434a90f12592081645b94770c39009635586c7236a1b0c09884ed0d2a43cc36396dd00da1c5c6728da3076e482c0e783450042474cbca820506220c9486080b70dba045422f8fef1c1e0094200861c804b24dc27088db080608442dc85cf004a3a8c01e87ac88bf14548cc91c515e64dc455b413180aa1ccc09595250b8a5a52036d1a1142a21d443c8a110e2e12f43f387691432284c34884e109c6145436189310c3a01b48ed952508060144098858d1b5e3a848c481471e1504c634a8691082e500497f8ce50042471c87880d1262a542a036c51507de13cc8188d9d1b8619744318dd100e201b47128f011f3a40bc04c8131046e117c88447e7a342)) (q (ReplayFast.packedGroup 6 0x400a081d67715f502de28d84c115ad01462a595c8808343c405b80410d5a1b0c02896770c2a038c081859b2c3a09bc6de410396c21a0c627405180a2010435686c30c2202dc8788a7716ba4cbc3bd87d30d5a1b0c308861501c659dc6428c4b21e613cc25e8c7307d6187a028c0410d5a1b0c30881030c2a02dc0284103816e010435686c30c22218c30a93510e66038c0bd8073020505ee05b92a900821ab436190f10c2208e453b8b5d18e64cbc365854d213d040e6ab8d4f084a10bc6a891e51aa901463999524808301448789089016e09e402082330336091c081944b027e511c431826d19ca0c341e0817a84db014487880b704f20104119819b048e040ca25813f288e218c6748d031d01040e119806b2cee040c0cdc26f234a2d72081c24704da29dc64281231e9d014613c8041016e218c8788a7916be320c09182f509e60fac32d4041a11243c40288b5f0206047405b8a79265a1df43a0877b102a09e46418239189a154c4da8a5904ba1ccc02082df0b8616fc1f5859725520abc47e8dd50b76066c1e0848105710abe8a59723017e03dc360844e80a3040c08e827921e201444f98b5c80a3040c08e86a7048e01448aa921906f20f1c1bf87ac80a3091c84490f1016e040c52c825d05be0abc03b83c100a10abe47e83131ad20534683405180a20de484480b70206047413c82af2d2619343608f3d2d2a04ac3fd8c2319de134c40d8f4f19090c4e035826906263dfc1e0876e8627053c0ab8eb107823b32081d0f1211202dc028827905be040c1db8313077a102453b8b5d265e1dec410856688130f7c2688a2487bf16640918dbc862729e45af8c83024608e471f8e7106261f147364103a1e2422405b827905be0f7c53c8c83024608e408143dfa1e2422405b805104f20b7c1ef826f0246134453b43df820608e43e28b5d048e3974740814d1c810b7e8da937328bd09e6b02804080a3010405b90f1239209e4028825d04be006405e80a484f3185c36197350d1e193c7dd843d1c36013a028d1c9016e43c40288863289604fc7d08ce480b301646724051816e43c4028837905bd01468e480b704f2368c028974d12bd09e684491c9008202dc13c83df00b30f0402c43df84f2339216fc13f07be005cba642798e663862130d0550452548cbea417b82aa0b7a081ce5b1cee053471f40ed8836442c9c6404181c6103c05b90f100e60984137824700825b7403f90f91a0a490c05e80f304be108c0a981491d61010608e80e3211243c4251830d20aa08a412e944704be03b4bea8029042202f406680d102f604fc6789719084e369468c8d731aae34bc2048103010e01048b68278884f04740718149238a132c68b430d9ad2054c0a48d332396341a137c123144909860718073081e02dc84490f104de0c3423b87330836296412e8261048e28945ad851b03d2109c6a1872907821ddca378f7e84c3038c1308d6d0d8204c223bc07319f233f428d86c116b6091c674825f22e2081c672430d81c65dfcb6e804500fe4d444d390f91a0a490c05e80f304be0514186824704c62d6c28d8e76861b39fc740842f1cf909be0718073081e02dc878826f144a091c17a830d04724c8453b426f81c609bcb6e90f9248624c4816426f84de43c4b3b8b610b3e0c3c3bd8815113611da2cfd0f1047211de9908b5c84df43c4844906501c601cc207824705ea4cbc186877b046608e43b0882104de0b7423b83bd0acf59dc9529613190911de8788fe112bd109e0f49536881f038c8788b5f189a1a0c9908c8283c75b749a884f2821f16b42f8907b0c8102de05b840f211225dc36086170c2a320c11c8315189a31f42a79161176241c443483932b1a2cfc3ae90da816f25dc84486c106f602dc10090d12df2394c0f18427079a042c1c983d8816f103c1bd810f0c221324071837b21e215f408d807308ee31ec62483ef097a36bc68b8149016e2d6a23bc51b098236ba087c4c901c6313430e8c7d00e612f428d8daf0c9e043a207c5dd081e25dc9a7861c886320d4885843088e7548c94b4427a1a21ef4b6a441dab6221fa207c9770c2e41c4878864d083a2d745a792db16c208e4a2a83150ca621f4207441d8c9a13446428c4b062a167c3298c5718f506b61bd90f1040243440d68169256e339218ecfdf1ff6098c1338fad236e36e2130cf5d1ac210cc2168fce81db106c20e802d04c102de17a865a80f7548ca2683c280f302dc03c83790da641cc104807b039a03b44bb86ab28be162c0988628816f0de43699073041243cc27991a306f21b4c839807b039a03b42768ddb1c7a23bc010942d01f6242c00286950c82191c14980b70c39073677690a881db001436981cd2f620de4839807b238e03b4ba38905069e1862076c1cd084e1944369907306f208248d0837503be045c52183ed20920c7423986d3000a5ec491f40b7800a0de436990730412163484086d7016e03b407c82a5050a18ecb128e0109d911ce3d98062884f0de43699073041246840028d530f921da218ecc5b2de22ea20e6c3790da641cc10481cd0122001418e8621084e4d0405944278da641cc149823f0b9e2404700872d217a17a218ec6d320e60de403d8209000a48548d09382839b0de4369907304120dd43119431069e018c6c8900d1a7a109c21689ef20ee40d201ec9091a99) (q (ReplayFast.packedGroup 6 0x194c0928ba3081a2c8209acb2b10362f22092d7e7164a58745db411fa1e242240769101002213cc93a8fe100b1040e23c8ce481db472c9b9859081bf0b3ca2682a681b31aac1f1409d896647cc30a909680b747248aa91652d9a06ba008d0f10082004428a871722020274b02805b01b20bd406f96770206048c996877b0eea20540768b1116062c5c36584d5246103b602080110a2a1c5cb0291012cee047c5808b1324b603b208fc0410022145438b910121e20274b3b82f50b3203b421d8b048207412c17a8a191436284450a8a1d0b321354230975f2bfe15e2076c6cb0bb5037e06f90f281b3016cb3b80d901ba200206cd0f1154a01040088511154e016c5048aa10aa61f7445288a90249004602d804121e2004406c811d01be411407684d3215e59dc2448103023e22945528aa1024b2ab404a82e51535047e09b84152da60562076c05b01b203b4b0291010e662964b3b8c230b6e04ac35596948207004406c80df023a01048788103154a2a8455386cb03d2395a081c2f50f364cb457f877509aa1e0420a95e121bd03b602d93210ed103668788d950022016c02090f101da04dc06c8e4f020606346f38da309e5040e09b8ead0396600427640ed8022010487881231c9e04d4081910101da339473491c903d2008c8b7800d09e503b684490f115560104008812301da2aa48798aa50756077c1db83c12de63a4c7458a9b056e09841c38e810f2e451ca1e91a4820743c484480410022048c0768aa91542393c09a90f3154a0eac38b83ef1d2e5b746728cf903be0edc1e080712de633c474582b702860baa076d70b2c0a2aac38b80ed28f903667278ebb19ca06448e482508023016c06c8a17008243c45048011023a037c50a84d50aae105206fc05b0e661fec26f92a92cee29c490d40d980b6036450a81b901ba137c2a296770e390366008811d00b621ec8788a090082135420a855508250046844805b21e2282417a80410d5243cc50a84d501b2049408f8011142e4194279890b07d649d467283bd0daa172c50c83af0c9a2872008c1370d5221e443a95db0a5615743f583d50dfe437c18d82c1043a004488a824f0bba16642ef8a1916821f6a06cca09026e4194727405b8082016c28a87170a2243c4b029101013a036427690f309e6134c1f59451035a2c245538b0b15fe16642de82f527990366020805b0a220dec08e80d92392455490c876d035e0f1c0af837f22624ecc12240d9823a0364878804106f6046c02d85150e2e440428880df15562c2c17a8201102e07d487040dfa1e24224020837b0252047402d85150e2e440404e96050a22037c1db81f703fa08040ce841d161230242cc802d12ca15948ad877512e2134c26a84eb15fe29ec95590da81bf037c06c90f100820dec08d812900b6145438b9101013a5814288932508e63024016831503ea040c26984d509ea2bfc0cd903d23e614fa081c103161107d665d81571965040e17a8599025204740819261222d066e75b81571a25040e17a859909a653ec44f87750466456c83f824481cb34740ab8ebe81bf010402d851121e209f206cc04100b61444878831522dd016e06b805a813b1a943548aaa80b743c483280d900b60bd457580410d5209e40818cc32cee2bbc2cd80df07d63c4c04e92cf2d710276577859b0b7a445c40c84d50efe2b9c8ad809d1569037e17a804125522b9c295831515d1016e878906501b209e4081837b030a422402090f107563aec02d837f076a3b94072819b1d92037c83882971dba1d9c9ba81a996761e0a0cdc3ab21e2422413c83b51dca066c0c2910d23aa3b5468c9071056a0a8c0d4419b9dca061405e80a11bce037c764928d1daa0ad4853803f00663c0468c92cf1e25037e6f38ee5046644e495182a480b7040c1e682791d760614177819b05363b2402d826f1a3241c406f829f0522379c76e8099042a1d3a02dc103079a0bbc137827902060f3414d8ec905de066c75d8efd0376330c0c283ab1a32016c06f9071053e0a446f38edd0106026415e919d0e1a1c2438787070f561d249b7845d03ea0fbc419429b853a41c20cdc031211a346401b80331d920a6c6f340d984f2040c1bd90f1155241940cd83cd01b208ec9d78ec8833743c40cd8aa081b309e408190f106f6419475d818507560f3477e81bb0daa0a7c1488de71dba036404c82bd0e121e541c6419b833609f618a8aa684f30c548788041026e2a84081916f03360f341778103008204dc8788aa122de066c25f8279199a395a13cc14b04de36bc95f84cc84df09f4136d14b09e5066e2a790f10d560e4c54d930b0e31040e844804121e20eac0ef83b70782472c1008103026e45bc5509677155a1b2472b4103830a3bf477282b702063b248db8d19033606a6bb98de683370a8c0d44103856e06148998de7239206940cf81a9052e34647568dd31ae5010602090f115460bd40cd826d2202581457c8af70d4e2b9408185990c4a194c13784ed09d604741f594090fbe2064579877f013a456c55b426f8d92134c26f883115e6209c26d426d80821c5c0cd837b20e209b49528af684db0104136864d15f509b60208ae507de066c8fc88110d560c5457a851b0e31066e990804121e22a8c5098123265a1dec40a8af7033647e4081419b808243c4551812307d64aa4579817b8d96) (ReplayFast.packedGroup 6 0x46e0c381c51e4e06dc42887f1109e07240dc820b02362cd2105d25d0936414a08dc1870d6e07141bb8f27069a046c14383510f0207240dc95a10c4a072c09b8edb05ea1bc418d837f057a5c5c3dd876b0e2a1e6477b855b071507d60c381c90372071435b96cf0d9a2c741be834d0236594a0e4c1c5037256847938bf117c6153c2838b830d9a147493441b9837207220e5c37706da0dbc1bf82f321bd06de1bb95ad036d07260e481f5041609145918f9903961af2105c1f503921b341058b5b0a9e1474a24420b8d9a0724351935903ea5b9c57a41f583ea082c28b81372045082e36686a10a2e0bdc934933b2a3228820fac1c9048a3e2c28781cb90b2202445d41c9839231245a78b9d07024db20e4d6e70a5d06e62838f2681df0a1c326837727222694691884705ba03bc05183050df2012c1bf9678836f3af48198175051225a41b741ad832a1fbcbb8419b9ef2045a0c8c0e5048505ae1eb952481cb00b432685b502d5023e04780e483031934121822502d70a140724159805e25a4b8f4147ad8205640174143aa26090a09fc407251504d611c8fa6820756b410540e58c865cfc32340cb805e56b4095406f95a6287c0f68b0e80b705ac5a680e480b35704a244041a2ae1c4a008c3e912e5003e0e8800e801b003406592a9211200441db805903ee58b2008c135019613ac34886c309c2003400891010992078c081401180de016406584eb09e604a41bd932513a643c42399399050601bc02c80cb09d613cc094837b264a274c8788473273241c427086910082046c008805b05223cb44884135a69e0162065c05912ee032c2e59070819743c4065813522023f8209ad0f10196476c09a40cba1120164065970b2202009c57090f12112010400680cb22020164b85813f1b7625dc36080270c0e4c1c1bd81430d32308c4ab83d727024b3c03780110236244414f9713076a58c20a1d12f07b622540d9413f80b2032cb859101004e181c84489770d8243c498391db060e44bc15840cba11225dc96786c100de0164878804106f6046c008807512220ed4b3b82ed11a501be02c837b00de032c27585d10da9032e03780590d221b0c2e6907080df01641bd944b077e4c4403784eb09e61a4434c907105420a740658a5d00b5032e27586910d860034065861d0992040e031886b0c51032e275869122023cb402c84eb0d220dec83886992552032c1e3971314ba5afa065c4512552424c23c406fa1124c441df944b00b20dec02b82430442088c11289770d82310400982a126f2032a02cc06f00b2269c024960510c600e427692cf28a10166037908900b206e40068011008243c4081805702861b042e7886328960efc1218403027e0de4110821f220210fc22386d52cee0a740ac818119ca21b41db820719e257141a982450a22051c335831c82b3088c1108d092185050e037810328a213b443185d1215d040ea29806f21121b040a185c7036e43c402c84ef2bea040a0a1c06f10c613ca076c445281d01be02c80110082422487889770d56517ca79958d04f60ed4799806f12224b3c844805928be0ed402090f10d5609ec008897729e63cccac6806f122203762798047007101be24285f100dd016684490f126e6003400880dd0d22138426f86c301da0eec1da92212c5a583c86d8dcf250e4a94b3b829d197e44040f18dcb09d20162076c00d01ba137c7ab86910d8613848788143251a09640768a5909e5050e00680dd09be3d5c84486910d8642cc27084e321e24dcc0a1918d23aa13cc1bc92a52cee3d3488088d3076e33920a1c041013a43c49b9801101da09b4488409d813a47aa09acfe124fe0962076c04121e24dcc00892cf01da24447f0970b220249fc8ed825881db10fc8f540dd984613b409584eb0d561b0c098969522025814b3b90ca814b32dc6ae400d862a03b406e800d014a32dc092cdc509d9003618a908901da03740068591077a07ec95281c881db0c54844800d21e203b42c68995241a16441db83c1077a4a943b486910d2a1a6427086c3094e0dac6e8861d09960344255860e81db422407683bd254a43c4006908901da0c543b486910d860edc1de841d05661872076c315001a43c42ca96f91ca6132c05e80f10abe4c8436e87690d221b0c30e88b7059e5dda052c649001b02942ca96f92c0a003498884c706f242bc14e89b1078d00360ac8125014a0104878908901da4404008800d210a050c48883bb076a107409a4143a1e20644279400d82b2050c09280a50b2a131c02090f1211203b488080110d860aa434884ed0322244400683b50b4236fa0c8c47314b20972006c8e5001a0f3a0acc0a50b2a1db40b4890a82870fd427983150e6504d60528591211215ac92c4125814a165409a8417110d0296b028125014904d68808134824b080484483c121e20104076910100221db43998a5910c609744888d5b013a5ed42c640a5a11243c40769101014a047c0928135813a107c262858c824b0044844801b077e423c02c411f84be03444e440a58406080484483c121e2010407691010022047c8e4804f014a13f4488411facee43c484483bd076e07ec10083c1008203b488080110f8a13b4279890b21e6047c269869930020fac8d1927526ba4b141b58cf10aaa08841a98125174a2f3451f8bb908c20cf2092ceb5026a))))) (q (q (q (ReplayFast.packedGroup 6 0x67c004808103420bf439b967b12ce064c141926706b6258470092bc8393002435d86a112a5067e00488e70d46056c35d88510f16141c0d041998012065e15f86be823315340e44009801202240cc819702322244449888d0a92414c24487f90f261f5c93e88808233065c0cc81cb010604644e0895913da1ce48a187d7125222746c988f48233072c0cb80890a9a122408c895d12a6414c3fc879324fa068208cc54d0912072c0cb8119010a02240cf89ab09aa14cc3fc87930fae49f4140419f8a9a021404489ed03da1ce43a090d50f4e346c29841978102046435581971bc215540cc8009033e074c1ba92a523ee43fc7b292670b36209c40994552095074e440854d1251067e004808501121f5c12c8791023a1fdc27684d30a6a048c448419782321aac0cc800901020214044848924fa37842aa81970ff214c4448819f1251065e244927d0012072c3a1879303421f5c0428083032e22020ccc1d30012072c0cc81dd12260dd40ea41dd83ba06640fa89ed0e7a4334a8d4199a34207d40ee808501064cbc3be8741024627940cc41f583a6046400491a10d5607d412288fb06ea55bcab5839f05fa1cdca6b81790a720d9c13f813f0ab217ec46941f582321aac0ee81d303961544244927d1246244c4f6873b03df144487641dd83a6002444091a106ea224c0eac6d504a212220e9d51904b1067e091825882330024450811903a615440cf41d38232022404181d30e7e1f4c8d0899f21de27a20e9c1cb12d6002445080850106065a0cfd1a113d1046600488a1039625ac042808313aa153408c819783ce065a08cc0091142153404280890e7243540fa40098232468400489d5033e1fd441481d32cfa28120e9c009030a290c93392a513e9067e0048085011226fc26a8260823300244f4811913aa1524365906b010a45f44df411980120464486819f14be250a0cfc009049e27a208cc00913d204642a7899e8233002408c8a050d9249cc4cf4119801204642838942823300240e5896b010a1b341c093e7133e450c3b840098396002408c412f8d5e1bb208cc0890106021c097819f04da07740e98e151bee517ca7997012d7e075401481192f6e0a2a0e9d50703ba067c09781ef03a61aaca2f81d508dd07be0ee826d033e52aca7941dd84da067c09780850106021c0f781d703ba37dc6f794ab21b507be0cf826d025e58343558df7220e4b1c38880290d3615c40418089010e385406884b70966481c0f7835a84db067c136967d2b7109b60978083033e02240438e151bee0d94b1841efa496096c706419f825e0df40cf81750a0e37dc0d793852b0e4aa20cfc12f06fa137c04180870d5607bc8fb928b03a6498c38a870b0dc6375c9bb831f1c2504be1be80850112021c0cf812f04da1b548fb829709123c84953950714f63c8c4dc8f1f023a120c12c891c84db067c1be80850112021c83991f7052e56e4790412f8102067c13680a101460df48159381025e0a5c2b6826f86da0e84069426d81020df405180a104ba021404480872b723c8414b907284bb4a44143830506da0e8c02541a18fae244a0cfc19f03420df4b3e86d5052e097427990f32ab1097604480871e923f9c244857b21e626342a589c08013072c0428089010e0df436a8009052e097479081a1033e3a147a481531fcd0976b3e826d2cfa097429b900b09d509762c8833f21e50026b3e800924c6002e8d095b8801302042098083011209746fb837d2cfa1b5414a8e070522385c2b9818503ae002c71180091c4e09bc3b98dff03fe162c3e68e2d0cd638ca137c0890106098c1348e0d19b606d471840099bee075c04180891c5e15cc0c280091c1a51a40b8826f1bfe5be42ca8773124209a407b8cda84df37dc0448083033a499401181491bc500262b981850112020c13180090ee637fa005ccb505a24ad41b286af1cd500266fb81d700160024044808303fe162c3e68e2d1c6610a42f6425d86fa59f436a829505220024042808329aa09746f881af1bd637d40fc81ff04de51a46f6826304f21f348058df91bf61d946f94279acfa1634af494d909ca1502137c1ff03f209fc3988d370b190976b3e825d02ea09b6af595e90b190976b3e825d0a7a14eca5e84ec84bb5294a5c9106839700340e590ae83eb07d429941cb839622842448553133d072e0e596771409072e0e5934f13ea499c41687930fae0e4c4a141cb8396021404491a113aa26fc26a825d12861f5c3c887f704c314cc2a5899e84bb020412e890d04bf1acc17e8a5c84bb072c493863c83eb13544df41cb83ea072c00689d50112097482989be84bb072c0fa800d13aa152424487f90f261f5c93b894284b31e343eb42518aa2153c44441cb83ea00340e58943049f1f5c3c787d324e2267a0e5c373072650a40e588a102ea265c500816f06da1b843e6875d27bd072e2a881ca843b17ccb5341f5801a27a20e5c4890da907264ac91a112b906e60c3967d1e4d06de34a84e309be13840728c7f0f6a00ba08dc1c90a2e07140dc8f27030e568c4288777023654cc0db81cb0a9e546444c41cb823607140dc953316625464a0f411b838a06e4ad1885103962f9c08d930b1701072e0e281b92b46213c3c088510fe20724793818703ea2cdc09b86f126160dfc12287bb0f620a1c22d8bfb03961354ab841f583ea) (ReplayFast.packedGroup 6 0x2c1c12596130612326c08282330bad03de0cf8b6b05ea09b2012c1ef186a03dc130802484db0de44eb87bf193621bc08293e3160d098618a83ec804b59dcacd94ad023a0de44eb87bf09e6326c43783eb004903de0f796772b363254aa18c5b097e0bdc870826105ee59dcacd90e1023a0d441bc84f30d1a252a044c39301123a7204fc1ef186a027c07b426b8eee021a04fc09f13ae1efc0c0c3bf1fca060204fcb070c9a032464d809f04da1b5204fc09f213204142f0904881ef07bc61a8ca104d6326c13c8c03160e0b9ca1f961d2932194c40c87a90ec61dfc9f6915f037603da13cc1ef186a09ac2ce426d86fa0fb2135c9d70f7d09860918a8684b32c141e98b0284a70b9c32e42058b4e0812128c6ab0dc60cec820833683df09440f78253001a2f5a129c25103de094c156825103de05cc1298c170976212c37d82e711920ecc616425384a218dc0f7d089001a4404b02825904a60d140068acb22021aac13b8ab904c248dc57f930b03dd098646291011086205c3f98a1484a70b9c5ff8bfd27c60bdc17a825284b34224006910104b209dc1a2425984b200345658ab90d9a2b9c85d8aff102e0eca12cc00d2202581412c8c9717fe08e408095f111363274b3e8e1d1505096600691012c0a09645fe826116ce256c04d8bb70a0e3262130d605001a2ff44e3910104ee2edc7fc8ecb1502210c10d4259a7c6537417b82f52be2094e5c28277166909460719605220231cc0068c750b322fbc37e8af28437323c85d8c5481ef09ac8ab821b05820e3c3aa825281e71304030c1f3235500c62109118800f503c03f80f31ec203d47f580f7202a03540228e21201a0184249807d26a25b740188e91200a3e3c87d97ef0e2e001c17086f6849f08e465742499f760b5431041f599422a645e88785191907766348c87193614143fb874483ab0bb4177866901a615bc37241c98ada5d0c37241a78d661aac1a5407b8d561acc1a5807a821b194c58d407ba642043435886b300f60f14355861b23965cb2086c10d23421ac4359807b00021aac34981a7111607240e281d516ba2ca436696cf16a907260828b79155e552459641a7821a1ac4359807b00020f0c1e286ab034e2de455782390daa186c14e8f96834f468407c81df0d661ac40e281d516ba40fc0d385550dca26542c182cd1add043635886b300f60f14355810d0402472c990861b2e5a07240e28b5d221e28ac28b898e839304145bc8aaf07be28c2086c6b10d6601ec00083c305ba1aac34e810d0aaa1b9432892df039107566518b09048e2db20e4c1051a8a13742ab81c8821b0f1435886b300f604320e4cb63037a2bf2086c6b30d6207540e2810d26420724641410d8d6607540e2810d26421ac40e48c96821b1acc0ea81c503be1ac408693210392328a0eac6ab0d62041499081c98d561ac430d81c9203a2b4484841d38d561ac4347864f0bb248f47dd41c98d561ac430d901d0dae5f3a0d0d27f1526034a0cfc5fd289e0e548ac8bdb16ed06668d08ca682a30b749d94119897e02cc1f5883326124c6a044c39306f6114c1439463130a02841b681d72555020e41c88c8810321340a681571a3d002604180090102214408c86bb0d3e0d6c32f86a10f4257cc1bf915f11810206044878b0fae00243bb80830102054418494ef05e6238478881c90b4e095ca3b823f11b61acc34d41518f161f5c04480090466095c0e48239115902262838082810f07ac119830905e602163098dc8810706644288151033e266400481190756056c04280890106021c408878b0f9e06841f5935b0b7a122c1ad85970d12152c35a835d139a29ac49e41a18fe213ac0cf8999010a022426984df139a152c299419f82a20024933882710a6065a0a8c15106b60664428878b0012021c0cf92e10341067e0a8835b0012021c970945b24f905460cc8851104a1fc43c5800902320eac0ad86b3010a0224043815113e2072417e839f1206194431881d30dce1a1c0cf89c482a3002408c83ab02b602040ea815105fa4af421582fd2cf60dc465b8dd882a3002408c83ab02b61adc0ee92bd069e002408c83ab02b65a6ca34815083bb002408c83ab02b61adc18081dd28d2576406695ba83bb002408c83ab0d6e0d3c0a8c1190756021404180871e3a384c12481c31e8e3a0c8e481511ae107562d2800902320eac0ad86b30d6e02140418087073e0e940ea92bd2f520cc41a48e131e3a09240e191c91cc1075600481190756056c1d283a7073e002408c83ab0d6e021404382572d9a44841a78f1c83a706644288825001204641d5815b0d66022404384df18824af42cb863113e1072e364880a833f155429a4119801204640cf86a30d4223c20cfc009033e1aea08cc009033e04640cb96830d761a7c1ad41c98fae24ca0cfc851023200240cf81c50392516c85741c9904a022404386250d9218c4adb89030d0e1a241ad8651001207143f8878b010a022404386b126a61b842aa837f072614d41af89291266468406b8245057e3acc440419f823221440cf878b104a499c0e496770341072600497392dce23520d0c7d71279067e4289321104a1e2c3eb89332e7227c4b8e8902823304640cf81a08233072c442800912ce1b244a982bf23223acc08c419f8e6e067a0d0c1c910a21e2c0d041cb83922144412878b06fa)) (q (ReplayFast.packedGroup 6 0x1ad417e869b2ece380411f85b084f3062c428877704ae08cc8ab827904fa5d4c49f891f11060afc6da427d84ae08fc119818b10a21ddc13e427992760df412b823f031621443bb823322ae215c37d827904fb38042d286b5186e09d434d4279922e247c99a84bd05ba19da13ac69905e64d7c278418b8d761afc13a82bf0d4219fc34e827903165a0c6bb837f073e09ec5f98baf15ee457c380835684f735dc78c91a10cbe354c305832f08dd062e13a86bb22ba09e48d0818b0d3e1a8412b823308be083462642798d761afc34f86a104f2147463e427984ea1afc83686bf057e118cad542758d7e0afc13a85e12dce1afc15f82750cbe4e242d686bb0d4219fc33c867b156e5f74be6827304f20c2c08e9647262e1f9487987b5209509e63ba914322a647a213ac6bb0d3e1a84138d6e715f109b639b8b8284c3090412b425f8a32580a04ac8c70cf21a148a040098012025212cc0090dd1094e004911a816b002405a424baff6091211dd47f04b5086eb22894e83ff15a418b41d38a9e34fa0d9c54d228643540b08c2724d906ae84c82392b81037ea2380de81df153c422862f023102ae2d580b32d6902962fe834480330064055806d001a271c35591771a1e00f40528594815701b4006801917fa2c04173802918e61aac210851500e635f4a18804526a201f472f8017150206cc0d5837707b1029605589de80335c2c00693c100322ffc58182e701ae09dc541874717710066014800d278200645658af30a2a102c06b8277142a2ae409188a722b60dfc3ba945f21b615542c34019805242242108d0d001a4f0400c8bef05ce035c13b8a750e8e2eaa00cc02900e61aac210851508163694022807f134e5b7403e977f017a02cc00c88d3014a44a43af40a58d562034152409786860e54128406da11200341a2806d005216e42108343012e4a6c46286ab1bc21b0c07780a5142a3e440918ab9102e52b2077d7c11e3217f42204097959600a457f889d15721b346ba8ae680db00a42dc86ab084208e4039827100da1b0c498800d17de14546ab809717c901b604f802900e616e421080ef113a01b2077c6ab0d8a0d0c8ac8395289e18742f9833680db09c45fd920100da2f9204fc00d2781025e7a683ef1b390196b9593b2805307bc04f80650052025c07782570466074c0b98c2d182e153c46341d38c9e0dd412b88af048208fc0e9967d02b61acc1cf956b131609fc13a825b01d5074e12b82332652074c5a88b65166a094c55241d386ea0d3c97b419ba6020e6a077c065012e07bc077817317ae30b43758c1705ce42ea077c257046603bc35d885110ae1ddc37d915705022e1455c88c9173d03be49d875a812f062c1fb809701ae095c119818b01de0546ba987be81df1aec428877722ae28e45dd975d173d025e5c882f70d7621443bb8ec5061100a60f7809f00ca018c04b80ef0052046e1ba91f7030e17e40ad402981de061c1be91f702b617f4014932524aa3e5479c80f7235e20da014c37d23ee056c15f818b03be07fc014811d230a140c08d892b06fe3ce48d78e4880530df48fb815b09e64cac1f58029235e4d6c5dc411b8a0627845c240f7817a02fc4b640ef83162ff407b86cf1ff2586439b8b672652158c11980ef022d03de4e380f7176e00a47b2819a80530df43da967d057e30240ad933d00521acc2fe811d07b204f46f088550ad222d207bc375138e062c07b91f702b503de1ba85fd2ad6535c8b4827f0ad21c7c7b2409780ca03dc5fe8c8f02363154aa281512c32086ca2482e7012d054639b8b670cba5e1c994411b991e3fe463996cf18a903de03181ef00ca046c07b815103a61cdc47488cb07d604744958187036e13c20e9c1d31d6a0afca2441d38822046a0a8c063023603dcb618737057e054435f885110223ff20a8cf110476046c0a882bf0d7e214441296c30a9e0dd4ab58273093a553a0a8c065031e0a0435d83750e6e55ac4288f111926570c1398825101608ec2cd92e30c6211fc24e40f7adce2bfcb7386cd012e48dca2440978a1e2bca032c065012e4c840a880f722ae1dfc42d86bb031e147435f4151976e1c0c0e28ab9047214744ce963b17725a0c5dd409780ca59dc04b9321031605445db859b237a2ae20a8c18b05ee1aec4288777061203de11980c4812f4c8464c96e7160901960f7839322f20224032819f038a036c7b680970f7e326204bc18b057e1ae442881c50f7e2a04bae8c5480cb07bc06d839322f202241bc8065012e1a4cbeb80a701ee42b49d940f78d66071435882dd051a074c12c8c9716ce2b0464c40a78d265f5c90b86b1072619a43728f83267d025e032839322f2563437084b7014e26f404b81d72ec5029e1c986052765025e146811680cb0e4c8bc8379014e563437084b700ca49fc04b8ced03ae5b7c0624065ab1a0e4c37084b722f2097c0448064814f0e4c8bc825f038a02246a586930d1e1ac4beb8d79057e09cc0b880a7193249ac64b40a794a60b5204fc1ef13ae30d404f8025177a0e4c1258d4b014e1a4472c40a781ee0e4cb3b824b1a96325465089d72b1a1b842aa8651096e316caa184bf02a2204413083b9197e2c1c59f9499014e326a130c9d70726097c5454151900a20e42c281df02a219ca125c0f7192a59dc650959b150e54ecba486d1103a1dfc44e8b6b05ea) (q (ReplayFast.packedGroup 6 0x76e0eb8ee100062cba0ebc0630c9e075c8398a6483af076c17b817303ae1f2a0edcb9b07ee018a0ebc54d0aa230d48d08c3c82333de408c41718d4e457c87590dc82db4cbc9dd80b680970ddc04580a1014609740b8816d0095075651a880a83a31cdc2fe91a101ee27720e4cd531ca24e0c8e886e4824b000c0ad40a78d1e1a4c05340c5801e567a053cfa30db24312007c3932eca0dcc05391a10402080c062958d0dc2460400740c5814e0804b9586910d2635e48d08124814f029c06283932b1a1d7437040a7ae560e4c1b98f6b040e42b4b3b800d014e50a403d86e111a60d2c0e2c2fd187d029e1c98373014e18120d0d0090e2d05de99a80d2818b265c68840b1823a52b2049c4c91fb6127c8094003a642000a027c7332d89000e001837b012607dc1cc83c5009e4d92049c0c50162024c0d086050162031404981d1267e1944027817703420afc0ef81c50d3a1ac435c885110ae213c42c88250df61f844048c650392323c62e84db1949074602780c5012605dc0d082bf03be0714058817f0d621afc428884f10b220943f088090392323c62e8ca52ba6328a0e4ce0323ea2d520d0c093009e2ce4001417f8dc612dc37041779ee2000a049c0031ee20e4c1bf8003009e031415f86bf10a207141bd80b101263fd43bb8ff91296047445988988127031402781c50162024c0bb885120da1afa0bbc7cf02ee4c2ca9a95451f6a0bea0bbc245176e2f247c08ba2818b0c54001406587323db2027c00317b60e54027892511d617f44de404f800645641ca86b306f602c477a8605018a075c15081ae800759dc001804f038a02c43ac82bf02ed013e00181a101624e6a001c1a100ca02c435b881f02fe07243598bdb072a513c4698cbf057e186c16980bd022e013c43180028393019405881c88343019405881a1072a07260e28f651fea07520d0c1a1022d05de0588177084200a436581c51fea49a20d0cdd90342074415f81db0d620194058828d038a3d940e4428d86f20f1c15f86e1217e218c4d482330d7e21443bb8bd5048e0bcc18441a18d621b841bc828d0342199a146d3352622366442341a18d621b843328dd90162157c2b84065872602c40d086b103fa369c370889d00ca19440e28ff505ba4b7a0d0c37307263bec058828c82ef05dc05881a106f20e4c77d828d852a1a4c6bc97d7022e0a34032862a852b460485a4177816205dca2781c51eca06847db81d59ff245a20bbc1a1298605dc08b81d52e8e0efc20c8d871b51075625591c682ef0de415181a103aa19a425a82952986018c08b8177210620d20eac1d50cc2045c0bb9311137905de14a837900c602c41e383950dba07147b28ff90b1e05da0eac29506f20a8c0d094c3016202ec067866925ce045c07291b903aa090a14ac379052a0a8e16682d8852b12ac0d08fb283933fe4a2441a183423c6493f86b1298602c41bc81fd052a07140e48f6526a61b842aa85af05460acc0ae83cb22fe045a151c1c51ff2191433889c7112e0afc69c429586f20e542fe855f01a64cd46cc90ae839302c40e28f65039107f678c927f0726417cbb2855f26250726058865f038a586445f415d937a0bbc0ae41a1816206840e2875903920e4c0e280b11ff205dc03141c980c61ac40d081c501621d64370865f2c3205da0d0c6b12986018c05883ab072a4564a2796830aaa06847238e2b03fa180cb99822d0a3e07220fec0b12986391c0d091592d060e5493f83ab00c6147c2aa86b11c5635940e4c311204e3c4c79896a51fd2041c1c182bd290a460a0d0d15917b602c48584177a8921464881415d8ad632f2058c1a102ee02c4990811728960efc9d1967702b906861bd93271ee205dc2b7856d2642468435b89bd039207f44d880d3034201ec54592c305ae186c85280c5099a5f4c8db83bf2f1a25cc0eac0571b5107261bd857682ef59dca4880b1264245640e28a3523420a8c348869d0d620afc35c885102ee54549344177904a1e2c9a481770a7e116c14a8cc506fe07240ea89b924820f32151c0b122b2071499091a10dc61b7c1bf86510546160c9a4837f038a02c499091a1136207f4bc4811d226209145948ba30d460ccc35d42a3aa2a28d436887931c86331459441778a8219f42a184e5096211c2075c56f02ee536a058c393138650a41b986b700f60a8c370834b05fa1bb405880ea854701ec6a4429f9fa21884358919285371adc4bf4295978e23445e44271a2ae0a02123c6b3074e3954371406f80de041426e8247167a07b451841018202320c138810504ae08cc14a932916bd0a560808c8304e2041412b8233052a2fd462689b50316117c42887a30eee0c3c8ab811d1762071c644975d041a29e44588c7484e30404641827101ae29e2138cc4d0aa60404641960501c60a545fa864f15f20b9cb4486cd24fa2ec2080c10104e20412080caf9020231f48d08c750d960a6c84c410182022be414f82a317620dd4097c39f025d0a8e14a8bf503e63bba14fc29517ea07cc57c823902024ea41288bb106fe1de2080c29517ea0a7c63e81b9020a31342a78100853f468463a829b0d96426457c429b8a96313214ac00d2642320c14a81052642320c0e2818b10a21ddc408915711362ec4b9c8c88852b08e457c410182022be2148c6cb24210a26a2a9331035509e613c827d8b4a) (ReplayFast.packedGroup 6 0x66012800d031e018c00c80e317f6146c03680191596063c031807317fe2fbc20581e31b4a36dc20d8075110d038e00c8acb031e018c039806d17fe078c5f7851508161e1c6d2406d8032009403680e317f9051e35786c281e70fe4200897280db01b401240718472097200cc02500da00641d58029a782009200cc019028e009464781ef18aa22747fc8d7480330064012c20700e2009412b816d06fa193c45780f302b600a421081f70b92168a103c07102da03cc0ad818b10a22044014820717fa3004b358be4840f01c4014802502da03cc0ad818b10a220441038c99139e3164a7191131926094464e420780e203cc012802902da056c0c588571042081c4e38c73018e325c1288c8f04be0b9c58042518bfa46bc20880f6840f01c4014816d01e6056c0c5885110225b9cb358ae683b7192c83940f38c9a03ca0c7c421005105c6831818a82db000c038c147193615fc62d8147193600a41f7973d18f2316c0a38c9b00520fbc012807106ee1b543268ca10b3647e4768880f0ca2194c3c08823020a3074af98b6b06fe42aa038c02518f205b45b586a906fa2ef417b8c5b028e326c4e880290daa0fbc3268ca1075e166c8fc851509ae136476887c3101e3cd432b865500e200dc3c08237070a094a0b6d543028e326c62d89d7004a00a40e885fd194203dc2cd91af1da2194c08241478c9e03ce8398024815f0d2c062409ba0a2455a043c4bd00c501fe1ba8146804b00a4012809b010e048c03f8c0303ce02bc64d80f307da316c1f78025180652b467d90a1177a0b749c88ca081e7021c0918233061e1df4395809b00fe009460181e718f21454bc940af813601fc043812307da52b41fb8bbc80ff021c091851f00fe15cc0c78439298d021e50a807f015e15cc04d8a87031e147c35c8851010e09e41028a80815f026c2108025150643dc53a840b0c420d3c806408783b6021a04dc01900fd021e0cb818716cd01fe043807f004a026c5c280250052317c525409b80fe021c04d80870052285417380f2813715440f6809b005213040b880af02da508c2c482e7100a072c55c8b01160a1b3408c8ae682db13042868af303da154446782e70f4a1e9c37d88090cea57fc2c240af898207b42a89049040e4b3204dc06d03da154401484c1030e2ef4b90809b0d662daa04dc1ed23561544366930b12fa0f72043c02517f601fc1408a7f1d962bfa03fc0af010e01fc57f809b00da323a04dc02517f605b4a77823303d61ebc649809b192105b60128bfb0ef61ddc37d87a122be0dfc86d81ef0ca24d34629407f80fe021c0b68028810f01fc44e8025166a0a3c5b28aa5119e1e843bb81cb040a2da40438b66815f01fc44e802504a202bc1468b3516ca2dac46781870f4209ac5b3428d832e0944057802500fe300c64a88cf0f421ddc102808719350946012807f113a056cacd8c03192a00a4bd182078a1a31e2057c07f113a00940578c03032e2cd2057c029015e0a3c5b28b6b03da05c62608519290d02be01482f502e2065c64d8c9503da13048d582dd0bc24e44057810482e33b84583407f913a289c03f8197150d01fe44e8a27142a01fc0128a4b00da2a04b858a8302e20dfc1ba872080ff00945258a15144e2a1404d8a8300da1794540402580fe000c0124205847213da03fd0f10409009601289d7040a2f6c1ca80290abe10848d7807f099618842184025992a081c5de8a87004a5854583420786f2081417e839129da3814a509159289e1acc7248cb7038908160148003001a4c8464d8b6b18b61a0c58341db9dc2289a0cbc439265105e617e808507ce05e44fc840106724a620b9c37505fa1acc2a3956a81b70b3cb974097896a4782031c19700c6036c9e0406380c640940cb4063832e0d0c38b809702e6076c5ee8063040a09445cb41db80c6065c071c6af28b1025e0b981db01c6065c103809717b9076e10380e303b6065c03192850f3e18442d28fed129a015cb6c945119b1081e0cb80632e16038c0cb820702e609dc5cb425d85ce13dc84c87a1107213fc33b4207840e08cc0b981db032e018c3cf871704a33b2c06b8a60840f1c5c8ab87770f42179c0cb80e302e630e40ed80631fda1e7c2d2840107f208cc60c8a69185a152c8b0838323665442071c19700c65c2c071825102e6076c5ee8b491872081c1d49381172d094612880e303b641c41034251832e018c0ed8354840f05cc5a48c390f362982102c6ab073e0b8c12882050dd905ce06d828d04ba065c03185dd04ee2dfc0b98bd92342035c01480e3148a13540918b992da65bca0b9c0db04ba0a340cb85dd04ee2f4c06d828d16fe018c10381730232074c3298bde851b065c38b82e7040e05ccab1907484c3169c07296250fc9097606d93c1032d081e03180d7032e1aac69d8b1f0975076e327806283af095c120823f0c9e07dc2d48980832f018c0eb81db032e049435985fd2342062c12b802901c60afc13c885110a608cc10695510eee0c2408e82f303120074724839f0711065e031864f03b6065c0eb825701c60afc11986a1263e49f44a0419783b6075c0b98197040e2d2c8b3818a840f05cc7214197839621440cb41db80c6075c0ed864b0b4e5d4c0fbc2610d66095c13c823f0c42236cb6c8a2283b7075c12b81db0c961b541d5864b05321c5c1a3829f2299)))) (q (q (ReplayFast.packedGroup 6 0xfac00680a50466468400c80632202064423a858d00264bfc1508569007a00d40be807f000a00cc09c807907d600ec436826702aa39fa01dd04b2e7a458455e4033a08638d47978ea1184a149c0c6839c800b002c844897700ce01e42e7931100ae090c1118221077e018c11286ab00260a8401a85950b1a15a401e800d2342064423a9101043e0014019403586fa22e495c894a806715cc0198035068a376c18886691c1e12b47f38ff100ba3f5a019ccdd19f200ec6d6400580ce01e4005805712ee173c84483bf0b2a090c10f822104460894a25931107d6003405291a10d56064423a858d00264bfc15085550ad200140c2817d030a15cc19e80ab2102124401180d508fa12b426180330fb2338c6758ce919c206fc02f400580ce4bfc00582a100c6468484481910d56090c111847522024274269821f2622003411980190ae60d14002883704ee1f440558669013e008c05180b7006a12b472540b799fe33ca055c1550292335c68a803b807612b2051cf351521027e51f8a372fce290203cc62908a2018a033c00b12ee46dc89a85948017002c03380fd01f21652033c00b05960034178400b8d56276c00582a500ce37842b581fe80cf44fc03c84c70016276c20989772112003405f80bb017a0a948d0834500ce09dc4b68079098e25dc00582a513b602f405d80bf2112104c006834500ce187413b80fb0d56028c86d95c50e4e02cc00e809e814718748da80ab013f04c467240678d56027c16280a30dba019c45b813e81471aac43290da813f468417f831f0dea35dc9cb4079a112003405f80bd13b6002c15288b9068a01e404f864f0c9a028c8808063039a18a2051c9770d5609dc30e822d1d0d027e4ed80bd1172002c03c9089001a0d1415286ab013e028c79c8e868147018c3c38628813f44040318f1912ee468435586290be2043c2f585f721b622dc8d8869a8017276c0069089082615ac2b480e5017a027c8e4800a813f46bc1a2400b93b6104c2b4856b01ca02dc355809f2cfa002c05180d712ee4224006861d01e2110c008cf0900220d12078c0b701ae276c355809f12ee1874844800d1d0e3ce41a2409f816e0df44ed86ab082615ac2b480e5017a0c5c844800d013e54841a2409f816e028cb3e80d713b61aac209856b0ad2039405e897701e21874784809f1e7220da078c6ab220246bc73740e591de034c0788594816f276c2098569001a02dc07897a501c90046008883681cb104c2b5800d016e03c4355912b12ee472484480630c2e0d1488089dd1b863c2467240b796ea165203cc09f0bfa0034bca85550b2a376c0ef86ab234225dc03c8063220209dc2b991a3016e4bfc152930100c610fc30b92cf001a1adc0ef806313b60fac00c86cb07fa3ce4002852106820394825837f0fca0e741ee811d003e39e40d640b780c625dc30b91a123461aac04f910104ee38ac00682a5260210fc96785fd07d6006436586b70ae639ac8fb84e911a63c24290881706fe0e741ee833d2d8e2b1a03cc09f0bfa46843558079073e3e441ba827721b6416c0e24079813e108435585fd0b1a15a41528317017a47744bb908900f2481c00e80b70cbe17cc36e822d068102de86d8325299901e64bb809f259e1aac2fe858d0ad20a9418b80ff013e10842c685690d5617f418b80bd00f20a2c8ed8005254901e64bb84210b1a00348d091f70c3a072436e807880e70f6ca92401f97c6007c05b8bf100e60404880812e820302dc5f880630202152c105410180e62fcc1f780b717e2094c40590a110ce4c5c41c8bf70faa115205bc54f00e62fcc05b868105122b2205bc07317e64264564407397c601cc5fb801f12aa581403184bd016e2fc4b8581010ca6468420980190aaa136c296882709a61a2c86694b509d902de00f86c90a9e4c6c329970b020101ce03981db149101ce039880502e2007c35594430c2e018c059864b12aa02dc5f891a10daa1004130417197c6154c119812302e221c2039c0732cfa2922039c07317e2094cbad8be280e72f8c2a7930b10162e0c36586130031007e5fc801f040e2fca00fc25f00e6062c428877704f2007c1199157170628bca63811d031225540b94073840e01cc5f942078d6e081a039c06d02b61adc325825715920d34599970f00e60402103cbf9040e056c5fb818b10a2204412e889a840f081c5fc412f825e2b2212fc2bf040f59f410341718d9a1b245c1850717ed04be5f98239020204bc5fc8e8f05ea05c4599412f82022fcc11c825304be047427984ed07d6134c34885c110361b1c40c8b330efe455c5c1812314920ddc097425f97e608e45f991a50201094e365820a840f081c129425d84722b22129ca4917e6094c08b82330ea1082e8d08018840f292410586bf10a2081c129c55317c5082e28f825707e6018a103cee10246072c599933d04da2fda0f7ca95223a5bcc5e5418f8a921ddc44c416d9f16434c10540e396f2329c643879b1529036e80c8d8f02ae3d7a03ac12314f901cea2381bc80db1adc38d806d024a192c2d3807500e6090411f80db2aee0a6c31085ef2f9a0a4c36a40dbaea61f9203ac06d03b60492039c25700db06e4014c00302b6018c0148b5d0a26133c42887770c9a59f493e9151299500a600181972cfa056a012c64b0b02036a00cc025003200a2012c00d0049) (q (ReplayFast.packedGroup 6 0xce0528095014615cc019975303d6184cb3e823300321424365816d038e4a7c5514033814a02541ba80a30ae61adc058806d05fa5db413e80332052000c359839f03ae00d41cd40b1812a029405185730d6e02c49b48afb000604946ee8035003102c604a80a50c9e0dd4051970f057e1afc42880b10a9e072a058c09515da000c0c940a58172028c0218aeb0a9e02540529473023a07c424c8018814b028c0218a56812b010c04a8abd0d9a028c94e8aea812b028c2b98257046648e435f88510eee455c55a854f0129028e05880a5022e08cc051818b10a21ddc2ea40b1814a028c0c58853142e02c450840b98086045c81c80b784660252052c0a30316214c02180a501ae2bac058c20d0415029600180431612028c0c588510eee095c11985d304e1028e00180a30086056c31288cd0f7e01b2051c15b00862aa4b3e81968087010c0dc818b10a6028c26f80a4811f137c27086950c9a023c0db40a38372062c42887771022028c08e84eb07d62372052c20d0031028e0518f11057e062c4288811008613c41f591f90b7a19ec340823924d2153c2a5820b1619028e051967d022d028e0c58851102208cc93085c28087000c0c381b900861a64179967d031621443bb8811040a0c2c08e8a8d09e101fe66391f88087062c42887771022214c1be80a50086028cad6807f036e1acc34d85970b6616d42de83eb09e204a409380ca80ff2e9c63086b3052200648ad84df1882047403f40a380860df405286b71e2208cc05180b1174e02e48d0825118d502c6021837d1e2208cc0e880a39336193442340438316214440880a50b3647e4058818b10a2204444d91f900860fac2cd86c910ae20843bb884f014a08dcabf80b712322e7448f91a10d42027c37991af05f22e940638653014502de0c588510eee213c35b88f922b602e4350811d189a260c94c82508163062c42881cb07d602dc427885101621a8447c40b787d64aa4b6140b190a21ddc4298b9d1892456c148811d01574a6400c40a58d6e046a051c18304b1027e05d80f680ff165ca4485bc80f714fc00c4067932a0062032c6a1274d003e6438065152a048c03d922d001e52b45e5400f80fe006403d8ca70a2201949168067152a048c0078c0f03ce5534051868509be0c2c9dd865880ff019403d8ca700ce2a54091800f181e079c0f78f93100501ee0338065152a048c0078c0f03ce468400c96f30d9615340518bca80cf019454a812316f2038c8d0817b0031019603380190d96003c6078065194e54f40f9880b100a321c2888eea80cb019c00c8185014a003e4fb837900ca0e4c03f80eb001e01ec9d9407f80ca01fca9e89f7011232bc3648ca710c24354058801880cb027c653806501562a5204fcbcb016e019c04f8a94816f2f2c00c80b7152a15cca9e86cd10c243542828c86816f00645e586cd18d21d143fb8f7101634acca9c40ab824631a42a98185015652b47238bca81572de417a812318d2154c1a580c52f222f2a051c3dd2a9a0dfc0ca815f2729019e63480671796028c0cc4067936602c41d183a100ce32bc36489f714be2de405581988163019c65786c913ee0ddc52f8b7902ea0664445836d0d3209fc500816f015715b406980a10c6a0474ae4854f18d1029654a80ab014a13b2055cc690a96047436595c901622de42088bca814b1b2c63480a50a9641aa032c07f075602ac5bc82f504020dec2b98bcb033201944038c8711d61aa409b837f03520c62055cc0f06f6308436a86b3126a0e5a052c9f70d2206dc26f905925b9028e2a784df016213b204fcc6906a2061404f80a308b63dca051c6cd0a9e20cc1f580b12531027e36681dc80ff27dc8d0819f03fa00645bc810518d2022465788d7162901ee4de807b02fd019e4fb85e100961cdc22981050f8a2de41a381bd1629017e02589a480bb189402e8c8718f6312c0c5854f03aa214202ec6c90c4a01746348c5d17460afc99e9435023a43ccaa2405d8d92189402e8383194e0bdc15f86a124d25074a8c8dc680bb1b2431284bf0a9e0174ab380192d9e45145e58555295a272c08e845b25320fac419405d857e2f2ca568867023a1fdc87992dd0aae006202bc053097e3e440af926f0032297c72396cf223a395a029c39f1f220dd4359827721b6517c44e8539038900f60018410807705cc2e497670d6605cc1cf85a3073500d6bb3817902e500ce327837505fa08fc14195a5256208c2008c3d7087e21aa005c2e72c02457a002c00b211225dc019801129e6436c00293110d5645fc91a8569077e00d401d8b43001a0b4416d834480773f74121909d116e187201ac4471b0d00ce00580d712ee173c120803880230014005897700660044b8596050b9e4a94149803523de14dc27540358956577c3344011800a25dc0058651097200447a684f3023a08cc01d4011806615ac005908912ee00141df9405262200348d086ab22022d0c2238dd10cc600d40298010807719b43068838806b001422b89768067164400284ab001638f42c580fb2e02104c988970b03810016002800b12ee00cc1df809d012e53ca019d70b2c0a3432002c067001625dc00686ab00f2015c2e79311077e090c84e82250b2a001421080130542008430e400580ce01e4005805712ee173c84483bf0b2a1aac121821f0442088c112944b2622) (ReplayFast.packedGroup 6 0x1a5434884f307fa071410181fb003a423437741c589da138c27985910b2a11248c48e6083830edc006873506950336a2f960f11a603342ff41bb87ea13220d2c11d027b00a427640818102213478a814b1b71001e00390791b22406c0d884172019001e80a901b034a001c6c840db837600a427184e1038204f4223844d09e607140e485e32406462406d8d270a523c5c0ab8f28839306748c283350392349c0a790190a523ca20e4ceab0a523bda0e2d00f1b12055c0a78f59230a3bc209ec1bb005213840e0813d202107062528872827b04f40dd84e300520704901904e83833cac294901d2312413a09ec1c1038a06ec271813c838f12a42ff413d827a3a4477c8149203507160dd84e10052067479581c5098a162c439901d0a5240420ddc4ed136e06ec8c28ef909d6406c224814f1b2107160e284a9130d07167958067203a14a480884a5130d070606781f9130d06ee4db84ed024e06ec9019189216e019c06080cf203a3cac294901110e600b472c41bba09e44942f141b98a92152c062407b805201ea031c43700c506de2148062836310b403141ad8866018a0d4c42500c5069621a80628337102c03141998a46441a00cc5410031065e2a28018832b11b400c41938ade00620bac175003106462728018831b139c00c418b8d6a09ea0c4c61510d5061e00288c2804b009492641838d963a6a0c0d77514b905f636693c482f707b410741798d261b82099c6c90c9e4d4c00181050ca61ff208dc11b234204ca0b9c3ef00c505c634a93a482df286458487891579050e84e814282db44c4140400f93660062001c003001d01d6001807480df000c03740938006024a0adc00309f10436001810c82a3000c2ba413f80063682082c003020904e600183e08267000c1f6412f80063f6a092c0031485046e001951e822f000ca8e410f80062682080c003121d03f600188a281f7000c4f540f9800626ea07bc00316c503c60018bb281d7000c64040e780062e2a072c0031815038e0018b568197000c62840c780062fb2062c00318c502e60018a1e816f000c53940b580062cf2058c003161d029600188d88147000c5b9409f80062ea204ac003165901b6001894480cb000c561405d80062bc202cc00315f9015e0018ad28087000c5574041800629f201dc003146100d6001803518264c84001800f1636093c0208cab000600d4609803b17a2067c5be84d103fa041201dc0032342006401d8a9906a2455c0b0877b0eea20fc40a90d503ea0dfca6e85551bb20412020c0031636093c007800300762a642a88b1b080a4264b9e811d273e566a01ac00300762a6402b8cab006a003c58d88cf040a1e8201ac04100860e7c17e87b900761acc13e819b0082010c1d5803480af010c020803b08d5010e0018b7d00762a640218cab0f363232021c00316fa000c8d0801900762a642a6959b2221010600180411956000c8d08019191a1354001803b1532468400c854d17a2058417b91df10c2469c8a185552dde0d642328b7c8083000c5e882f723be00ec54c85510f9500ee0018041195631bc2a7803b17a22c6c06b824f22c1010600191a1003200ec5e882f723be281c18a837d013e035c609800f18de152c1d68133235e323408284d52f7900ee02080d7007501060018a5f16fa4684655817506ee281c36a902b18de42942a784bf0082077c02181b1023a4cb43be880926aa2652021c003140e0ddc36a902b214a01040d281f0808305d41bb8dcd035e0564050829708d209ba01dc003001e00ec00180191956152414890cd03562c6a01dc0032b36006401d8b7d001e281c637820d0a96218486688132b92435408e804100863c6408288ed2811010e1bb804307460e843ce4043a8c61b946ec82168083000c00c8c6f0a96566c17a8377140e15542b48c8d0d521354bb8934b02be0414833913a8077000c52f80190076152c637403b8006297cacd801906ee55bc0af839f0d66218486a80030dc64c746464033800602343ff89448053137c00c4003800659f401d4003805200ec00185a72ea6193435b81f700d900a601d81510007015c0c588570df621443bb803b0e6e00a400180330086045c119827122ae010202bc029032e010c81f80b7022d00a601d80432342015c0148181022d015e01d864d0daa0dd48d08019031621444298777022e2954021820d174501065d188c9171100f634d97e108ce0f941ba8467050e53d201dc0410076015c092800300661adc00a8059007a468400c81250316214c4278043013e08348d78ba318ce312c9ab806480b30afc0018043024a062c42d87a910ae1bec18886b7194a30144ec82e727da57e48af866f0376039c32a8657016a1e641c7835100b9010601d8057024a062c428804300823294a8a81ca808300ec35b8003024a062c42891a1092a010c7b281d48077035c08b82330076468402c403b824a09e406b81170466015c0c588510eee000c35b803b0081016600c86cb024a062c42887770d661adc01e91571862202a02bc12500061adc15f805704f2095c119803b00b204940c588530d660a4400c8a6325510166092818b10a21ddc2b990d925d6016201dc23f05fa5d9c1ba8035205200ea02bc2bf0ae60494001803300861adc04a8c0d00ba30343648bf30ae6015c5f44095824a062c42d87a90bcd))) (q (ReplayFast.packedGroup 6 0x4ce43298233013619ba005c0fb000e00d4000812f09d6002cb4b8381000629bc051400f8ca2194c03486e0800f001cb3e811a800f59f4003800102b652b2003c64d0416001c358865f1aee16b49a997b102e22a74b8d4007acee47dc092800105ee0414b3e811b0416001c00793e300065d4c4ee80bf0416013c91f88731209003e17b86cd00b2218435284d5269606cc00140078002082c092816105ee59f408d8347000e015c021838102f9001e08293e300065d4c01287bf037a04e2000c001006a1b24003809f001e039c01982450a9e212c37d88c900c900ce364820b0a961184430884b10461bec46881050416152c032909905ce000c49d805a801f0004003806d06f2003c07a86b11e320acc0ae84a10795003e0008035000e027c122854f06f21b240329099254a000a003c007012202ba003c0350066014c003811b0d9201bc003811b0d921b443bf803d109620a443387f700764cb4071807508c2003c44788d10ca215549a9810480eb082c0a8928102f6057c2aa80668077001c08d86c92b9202d2019c03500a6001c08d86c910ce21144048033007604fc03a815b0a22380a01dc00706ea1b2410586d50c9e000c2cd807502461354b13803a8067001c019406fab9203da01ed32d007500ae3298104801f1184a3a4001800200ac00385e1020a046c05386cb199608cc00786d100061dfc01e402b8002027c078802b048a144480f402b8002027c10690cd0c9a1b54092802b0006048c9968095061e062c757402b813e152c365909900c90006105864d0056020c003873706ea178414380df0c3659dc1a3800100de3d8442f82aa8107000c105809f048a019485782390a9e039c98180828057082c32685a72ea6021404f82450a9e12fc06d802d00560654bd88d5304921944119899110721ddcae0931a81b7082c0428245013e12fc2a780652ea6169c32680db0c8e5ec46a98285020a194407e8017031a017c1ff809481b702141058245013e12fc03297530b4e036c00b818d00be0254b3b80e7068e03bc1738cd11c76333a06dc45b013e12fc2a780652ea6169c326913d0166510c1f584870faa2104464899101ce1944a2797dd05aa0a7a042d7530b4e021423385e12c9e0c0c0ca80fc81a71ddc3d0816480ff0de408b86cd00524c848fb8003006a212ca56881500fd02860bf85fe80a70284002805281431044048c627000e391a00cc019032d022e6d585291b6102261048ee719aa05ba034c6b1020900f62d3803d29c207aa02fc6b314450066ae7801880b7021c33b40518122065a025c191032a065a007c6cb2449001e9c0800706ee55bc0ba815f0d660bf40c0839f0ba6000c025859b183a535c37088250aaa194441c9361018e57f402e400780be0e8c1d0839306ee001c00795ad20e6014402d81af1b9a21541a68297004e049c049836f095e12cc0ac83f51311016e00780070aaa174c001804b0b361b240af8175037201a4065886108c25902028c00f000e017c1d18393270a17fc0ba8377072656b41d086db0746012c31285d3000617fc013892d0052065c80595cf26ee0d84152823311364cc413a402781160782007c05f000e0e8c1d0804b0d920ddc0078569041620ac3e88101021e0474028400f80be0e4c2e983a10746001c1a693730ad21b6c00183772ed6495406980a12f1206bc1b180730afa009a003c5d3001e017c1c98377000e13ac34886992d823782013ce611b0a04740b980e300b6032a003c34d0b1a036c003802720fa3782007c05f07260dfc2e980030096166c3648351001e06e40bb8069003e03e407b80cb01d641d4174929f08c20f749b1821503ca195497d406983721b2426a808908c2211403496270aae028a044c0e30d5241a202fc0af00be09fc8bc804b0ba60ddc044819f02ea05e41b5419f8dca000c13981772be615ac2b4882b24aa041482a86e120fa47c41a697ce82ef06e42cd86c9108a4a4c23081768113017c13985d30006012c2cd86c90ca218b44138823011205d40bb854b10c105de0718edf019502262e980030096166c02f82730ca218b441390cd06ee0dac17986d5052e52da02fc37706d21a4c1b6817502be174c001804b0b361b8c37085550ca24d84071961d00b9012e2e98377030a00d432685e100be1cdc143804b01be186c988941701120d1c0008fe31c420aec10c919b217e36420a0d0990161043606382e700b903f689e824881eb4c8400180f5020a00744f940f5820a166402e820b2cee00d408680591c525d7c2aa91590085016e10584d50d960bd499686a90eea1e043f186f321be04142cd85610069007600e80f50b26016ca00801d01ea164c08e805b01fa45640a092431cc103d608e84f303f6080c00e811d00b603f4bc0915902821bba019c123016d007618a85690ad603f402d811d003a4dcc0f186ee803b03f402d811d033e0e54a2786b3001a433c0e6833b05ae096c10e96830bf6182400e80330566034c1e480f51cc103f6006811d01fa080c1db83bd078207ec0e081c5096e13b434886950d3200741a5834105ae05da0e2c00d07a103f608e84f30b2a164483c955319c9016e08e84f309da138c07e8591210a16548c4844900b503f6006811d252a000c0e29677006a166c18a84ed00521a440e0865100ea048c07e80b720b238a20e2c11d09da) (q (ReplayFast.packedGroup 6 0x12400a804304524c040088059018602f406882552c1201e402a8c0912720a9202cc0430022096c195802d00b100ae6d78043059200ac1948d1700ea03360a68d40805700d4a26400d801a00aa000c0cd0001034e006816c8113003404440cb8596000204ec09d000103260c48000818f003408140c5ae16000205cc0d9000102de00687ec816b045400040218002003401040b1801a462a057c00d237d02ae82b8000815338f400040a7801a45da052c00d148d028e0068ee6813f061c000409b801a4bf204ac00d2f09024e006938481230034b47408dac1e0002043d5070001021600695ac81070034ace407fa9e6000203dd45f000101d6006917480e34a6c000406fa1b60002036c6c3000101ae360800080d31abc0004065801a2932031c00d14a101860068be880bb0034506405b801a0822024c615000100de00683448063185c000401b801a28ca009c00d1561003e0078051028e0002007c0010036004402186150026014402d8329006200340358d0f05922f8412d84e9005a003a018cff3029e3b8a00ac11f218e278a009c01b002200c4006826500860d14000800d0c2e0054000800d0086185430b86c100d6017479c82a1077e55d491388630026431c8398e87083e0a7484a9385043500c600d80310c1a20e433b4031801a010c01b821300621d2c3a691230e0a5e6405491cc8063084c01b823d0002006c33b88390eee20ec02186150d8201ac471830b00620fac17984eb1d0e00a42a5854915d100c633b88390eee552c950401b80360044024800d008601743f4803080bb3e9402e814f230a3b1a018c26701c200dc0188ea280bb3e940ab8f3680930004006960500d60044021925126220efca2582251faa356400990c708b21854796401b80020044b02801b2e12016a00dc011009209a47d38f7d00ba00b41fa801a80bb000430a80430d823e9402e89e30652053c763404980220124022405d80d6016679690c68093000430a80430d8201ac02d804909d601e42708f2c8093003402a83f509d20b1c02c80bd024e4204024405b9fb2055c0a78f41230a3b4a02cd105047501260069785217208247b7814f1d7101164bb800080370004035804304d23e9c7be86c10c2a096c114807901a25822008c00112ee0044279844b19ee13b42718ea10036399c0a7922b1c99006e00884f3089633dc0ab8ea080233a94750801b00223a640d892cf19ed004600d910b00023a94008801b9d423a540d68cf700fa01647448ea51d423a540d68cf7008a008c0d48e99036a39fc65c801b009239d4919812080b3003474a8ea51d4206b467b81a91d32217400d8d0f2151015eb02800080a30034028401f801a007a028c345008500960068024809f3ae47b78149029a399a025d0890001010e0009013204a010c74691631de605340a78d8b22aa3d6a021c15302aa05247ad8d8b02763bca020c22f1ab20a9201ec001005213ac1fa9101013a40f403d4007a3da001a01dd10b239d00d688080008067539c1d886cb0f4200a4408917b09d500be0db93a0801b0034000402b959a30144f98c06804b0674104401d8d964c5a007c41f00f1002e50b9099151100160028000801302340284007a13601ea001c04b032e063401740018012007402080010d9a001c065854f10c2450c42290cd001615cc02c81d3035601fc0018f0f0232003a00ec0010d9a001c00480cb0a9e035c001909900b1003e1bf800f00690026004801d000e1444012811d203e04f2012c0010012046ca56401d823600ac0004009803a001c005837b0a22009400481830279002600080070ae60474a5681b9005213ac1f583fb00110096000801d000e15cc087800b0a221b34264812f012600cc014813d034a308c275812722b60fac3bd87c1004a0414358894902263c2c09b80e3072a03cc190850b00ba050c3118faa803b00ec003854f00160dec28880010d9a52b408e801d07d6153c25f8e032caa123201dc805000e0004366891a801700ec00380010016153c36682f72832438201dc0070002002c2a786cd05ee438408e94650fa612fc1f5883308b604f430f80350232000cbf292130209002e086800a806715cc0dc960a8017001c0058573025e018406340258336018a005c001018e001c366800b000601c402e401d830602aa005c00700020fec0058035003a08cc2eb81050ca6043c000810d2672046c088401d8002031c00391570eee1e8408681648017031c064810d0466034c8ab400980065f2402e400780164c84000800b000e00d4001969701620004105801d062a017405c80a502360022005c007006a00040058025000600cc01d801f006a0094001820b09aa0004019820b0a9611849b18c3b20de1944092855502661b5201dc20b0a961184366886126c643543288653001e04141bf93530aaa223c2988161024a0eb4020403380025a5c02e40258002035c08d802500571fcc05b402581ae046c1058001006a009408285a50c9e1b344258f790fa61764a0183eb010e187a012c20b08c2046c00088d110525192005c0010016458436680e5000e00d40a0823328ca1bec06286cd0006193c05882e700b659fca01802a8017039407d80c50002001c01a811b0a9600a407580b105ce5a5c0018025099204bc275800b22160414310819b2075009649d83fb020a) (ReplayFast.packedGroup 6 0xdc00480a9000a024c00197c111de000401084ec8007014c0038001000a04f427684e300060e9c0cc804880130004022813d09e601449678ce4800f012c0068003064e001402d800119ca01140b491c9259e014c00381230046003c00581e7001100360258003064e001402d800119ca03b402240098246003c011800903d2002e7348e6307e23992004c245014a52b2003c04b00060c9c002805b00023394021804502d24724967831f00a6010405c8145000e0bdc004806500ba018c00f851127c602dc01889a7007d0026022800500b60004672816905ce025450b804f097e2842003ca0b05ce006a001c003000e01ec000804123124bcc2764007809601040348301065a0d02001c001008201a434b834100a204f2000c041008a001400180070252000434c84e109d200a4123805700fe025c004803500fa132403c4009815600bc00e4001800e41cc0048069000a000c005803500020e941bf8007013e049c9698199023a01144db800f00a213ac967843f2e3200ac94580410622004c1528011067e009c10d800d091e12dc0748015048a12fc55a4015a26222aca568163002a149403b8d6b02963b5a009c005016202bcb89401180820a9419f895e8017002c004804500d213ac015804b008a4b3c08e8041000a01a4264800f034201cc0b5831f0022029c012400b809613ac0028069018a00b2004c04509d64b3c00381270252027c08e8041000a0164004800b00de01ec8fd865103260bfc79c897312a218740dd81970cce003c92081c301fe092c16e915b107a1dea005c04b00120164022806909d600ac9678007024e04a404f8003023a00141bf831f064e0f6c3e38071136e0064007815f2482034c4a39131097e30cc5d1400780961ccc52c8005000601040228069000e04ac8c68055008e013461186950d3200a405a824723f6015c406807f012e01e491a82a4800f1ccc52c8003008a01a400b9695007217142db80350261000e08e8041008a00140348625007642dc005802909d6308c00483eb259e00ac02c8007007a00d41fa89b71e725c6402f800f068218cc2cb85b506fe0e7c093810b0006016c04386390c7e4b0406a89470102125c03080951f3652b41ce8abd157e0914019801280c3016c4248235014601dc13282c31a42453c69a40078c3a001c4174059808a00a403484eb00121714079912e801700ec08e800500d200941cf800b09c213a402b807f0ca2016425c86cb000a19b498d818f10710166022807f012e01e4b3e80dc80af17fc0e3809d003b02fc8a58078801b086c33580808017012c02280690076009418f80410bea13ac34d85c500e226dc96783eb244e165c1cf811d2cfa015c16e800511be003c365801d048a002c3a3800c803b001446f84bf003a2e8c030874714d9015e00288df00820074044403b80960104022800500d203040ec83a7048e01bc9798f390cbe00ec2754041809601140028069064a0234037821d05ae17cc5ea910511a6010402b84e9005202cc01280710176459426690c680af012c0348045064a01bc10e910500f6015c04f87110be60b5c469822b044e0234002813d09e6024436980ad0c8d015e0258045064a01bc034821d044e2f5452c813d09e6009405d80a724a60a92028c04b00d20c9c0ec802480930df404140438196026a020c04b064a5c340374025800a009201bc037009500fe0cd8dde805f01fc25580aa804b028403d401585764522008c041005e3dfa007c0110086003c0d3801500da0094274803f0ca217a4179866d1c8a20e2020cc25274206c4300403f808600440078015006e069c01280c500e605ac34b83212951009602181a7004a01b200ac00f002200fc9a88014807f0044021800f034e0014036803b8c3a00b603684e9006e01542e585c507f21b5434d957703460bfc4b9831f12a2065cba98000804b4d44012402b8b9e55d2012c07909d600ec27080c8802b00ec03c400f805600440079155229645948e48595017e0094016802909d213842ff8873002a00fc0a68f671ec613ec6e08ae4807f40c481b8e35208e410c280848115c900b60079125008900960218011001e452c8e480d5017e45542ca802b2ed244dc02391652432015c7858ee31d72379404a8185024e30240d3802d002a3c0c012870d0f6e010401484e90bfe3bfc4d68f0c804b470c763957509d2026401f8efe802b003c2228044801f003c008801500ce345a00ac00f0056004400a8daf019a359c002812d1b5e010c02d9205004a024c0c28129010a34b401b81a71812041c0df83111e7202c410883411af6073c15a824d0ea61d5c397872502ce48ec2ff8db08057003c008802b00a200140338d17009201646a040678086458c0848323216e480c8c481a7019e34b4033808b26ee21ca02cc14d1b5d01266b38057008648140638093006e069c0588f391b6635ec02482632c123554863957480a3004402b804322aa452c8b281a70b2a02fc02888632aea023c01485ff006a02aa028c02b0086004401b91c922aa011c8b2921900ae0144022847b224a5b34b89907280a3165401c805108961f9a028c0390146112c09a402b8086004400a914b017e02f48b291550b2a01441928035065600a42ff807a802b0044007805700865c240158db300d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37286 : (runProg 6 (evenMask 217) (s37286,get4 s37286 0) p37286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6231 := (m.poolC false [10, 54] [60] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h52 h54 h56 h64 h76 h84 h86 h90 h102 h106 h107 h108 h110 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s37286 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3757,(R (R Z7739 u28 28) u52 52),(R u1 Z3 1)⟩,⟨Z800,Z4703,Z800,Z800⟩,⟨(R u106 Z1758 106),Z5628,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2657,Z6941,Z2657,Z2657⟩⟩,⟨⟨Z194,Z4067,Z194,Z194⟩,⟨(R u86 Z1053 86),Z5030,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1931,(R Z5800 u107 107),Z1931,Z1931⟩,⟨(R u57 Z2942 57),(R Z7103 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,Z4350,Z387,Z387⟩,⟨(R u121 Z1277 121),(R Z5166 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2207,Z6748,Z2207,Z2207⟩,⟨Z3341,(R Z7268 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z650,(R (R Z4518 u102 102) u107 107),Z650,Z650⟩,⟨Z1554,(R Z5510 u102 102),Z1554,Z1554⟩,⟨(R Z2475 u64 64),(R Z6837 u52 52),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3572,Z7498,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3789,Z7777,(R u65 Z27 65)⟩,⟨(R u65 Z843 65),Z4953,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z5672 u107 107),Z1818,Z1818⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z6999 u28 28) u52 52),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u86 Z287 86),Z4115,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1119 86),(R (R Z5091 u84 84) u102 102),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u7 Z1996 7),Z5833,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),(R Z7163 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u26 Z446 26),(R Z4386 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1369,(R Z5420 u102 102),Z1369,Z1369⟩,⟨(R Z2263 u42 42),Z6764,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3424,Z7337,Z3424,Z3424⟩⟩,⟨⟨Z683,(R Z4548 u102 102),Z683,Z683⟩,⟨(R u127 Z1594 127),(R Z5535 u102 102),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2521 57),(R Z6861 u52 52),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3615,(R Z7548 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R Z7829 u108 108),(R u1 Z43 1)⟩,⟨(R u86 Z909 86),Z4975,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1848,Z5696,Z1848,Z1848⟩,⟨(R Z2766 u125 125),Z7040,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4155 u84 84) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1146 7),(R Z5111 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u56 Z2047 56),Z6215,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3106,Z7201,Z3106,Z3106⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4414,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1393,(R Z5445 u107 107),Z1393,Z1393⟩,⟨(R (R Z2344 u110 110) u125 125),Z6788,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3456,Z7418,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z719 7),Z4623,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,Z5567,Z1649,Z1649⟩,⟨(R (R Z2584 u52 52) u58 58),Z6886,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3656,(R Z7590 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3873,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z4997,Z969,Z969⟩,⟨Z1879,(R Z5734 u102 102),Z1879,Z1879⟩,⟨(R u127 Z2865 127),(R Z7072 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4315,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u56 Z1189 56),(R Z5134 u84 84),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6731,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7241,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z609,Z4447,Z609,Z609⟩,⟨Z1484,(R Z5477 u107 107),Z1484,Z1484⟩,⟨(R Z2427 u63 63),Z6810,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3512,(R (R Z7451 u28 28) u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u12 Z764 12),Z4655,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u65 Z1700 65),Z5596,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2632,(R Z6907 u28 28),Z2632,Z2632⟩,⟨Z3716,(R Z7632 u52 52),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3762,(R (R Z7750 u28 28) u108 108),(R u1 Z13 1)⟩,⟨(R Z807 u76 76),(R Z4906 u84 84),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1768,Z5634,Z1768,Z1768⟩,⟨Z2662,(R Z6957 u52 52),Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4079 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,Z5036,Z1067,Z1067⟩,⟨(R Z1948 u54 54),(R Z5807 u107 107),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u57 Z2946 57),Z7123,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4356,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5172 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2213,Z6752,Z2213,Z2213⟩,⟨Z3372,(R Z7279 u108 108),Z3372,Z3372⟩⟩,⟨⟨Z654,(R Z4525 u102 102),Z654,Z654⟩,⟨(R Z1576 u63 63),Z5515,(R Z1576 u63 63),(R Z1576 u63 63)⟩,⟨(R Z2480 u64 64),(R Z6842 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3589,Z7515,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3806,Z7798,(R u65 Z31 65)⟩,⟨(R u65 Z851 65),Z4959,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,(R Z5676 u107 107),Z1823,Z1823⟩,⟨Z2738,Z7017,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z305 7),(R Z4131 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u86 Z1125 86),(R Z5096 u84 84),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u71 Z2012 71),Z5845,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),(R (R Z7168 u52 52) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u106 Z484 106),Z4391,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1375,Z5425,Z1375,Z1375⟩,⟨Z2310,Z6772,Z2310,Z2310⟩,⟨Z3433,(R (R Z7358 u28 28) u108 108),Z3433,Z3433⟩⟩,⟨⟨Z692,(R Z4594 u107 107),Z692,Z692⟩,⟨Z1600,(R Z5540 u102 102),Z1600,Z1600⟩,⟨(R u121 Z2541 121),(R Z6867 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z7561 u108 108),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R (R Z7844 u52 52) u108 108),(R u65 Z64 65)⟩,⟨Z932,(R Z4982 u107 107),Z932,Z932⟩,⟨Z1857,(R (R Z5718 u102 102) u107 107),Z1857,Z1857⟩,⟨(R Z2771 u125 125),Z7044,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4166 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1161 71),(R (R Z5118 u84 84) u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z6311 u28 28),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7211 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u12 Z550 12),Z4422,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5449,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 Z2351 62),Z6793,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3472,Z7428,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z725 7),Z4630,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1657 u128 128),Z5573,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2596,Z6890,Z2596,Z2596⟩,⟨Z3666,(R Z7594 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3877,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R Z5004 u102 102),Z982,Z982⟩,⟨Z1908,(R Z5741 u102 102),Z1908,Z1908⟩,⟨(R Z2874 u120 120),(R Z7078 u108 108),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4322,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u56 Z1202 56),(R (R Z5141 u84 84) u102 102),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u106 Z2171 106),Z6735,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3317,Z7247,Z3317,Z3317⟩⟩,⟨⟨Z625,Z4462,Z625,Z625⟩,⟨(R Z1495 u125 125),Z5484,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u127 Z2435 127),(R Z6814 u108 108),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3521,(R Z7470 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u12 Z771 12),Z4667,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1706,(R Z5602 u102 102),Z1706,Z1706⟩,⟨Z2640,(R Z6915 u52 52),Z2640,Z2640⟩,⟨Z3722,(R (R Z7683 u52 52) u108 108),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3776,(R (R Z7757 u28 28) u52 52),(R u1 Z18 1)⟩,⟨Z811,(R (R Z4910 u84 84) u102 102),Z811,Z811⟩,⟨Z1787,Z5645,Z1787,Z1787⟩,⟨Z2694,(R Z6969 u52 52),Z2694,Z2694⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4091,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u86 Z1106 86),Z5042,(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨(R u7 Z1981 7),Z5818,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),(R (R Z7135 u28 28) u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4370,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1341,(R Z5178 u84 84),Z1341,Z1341⟩,⟨(R u12 Z2249 12),Z6756,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3378,(R Z7287 u108 108),Z3378,Z3378⟩⟩,⟨⟨Z663,(R Z4530 u102 102),Z663,Z663⟩,⟨Z1580,Z5524,Z1580,Z1580⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R Z6846 u28 28) u52 52),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3595,Z7519,Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z7808 u108 108),Z35⟩,⟨Z859,Z4964,Z859,Z859⟩,⟨Z1831,Z5682,Z1831,Z1831⟩,⟨(R Z2744 u54 54),(R Z7025 u52 52),(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4138 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z5102 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z5864,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7189,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u12 Z497 12),Z4398,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1379,(R Z5432 u102 102),Z1379,Z1379⟩,⟨Z2319,Z6779,Z2319,Z2319⟩,⟨Z3445,(R (R Z7393 u52 52) u108 108),Z3445,Z3445⟩⟩,⟨⟨(R Z703 u110 110),(R Z4602 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5554 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z6875,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3635,(R Z7578 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3859,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z942,Z4986,Z942,Z942⟩,⟨(R Z1866 u108 108),(R (R Z5723 u102 102) u107 107),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2825,Z7050,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),(R Z4172 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1169 71),(R Z5123 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z6551 u28 28),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),Z7220,(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4434 u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨Z1447,(R Z5456 u102 102),Z1447,Z1447⟩,⟨(R u62 Z2364 62),Z6799,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3498,(R Z7440 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z740 71),Z4641,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),Z5582,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2605,Z6894,Z2605,Z2605⟩,⟨Z3674,(R Z7608 u108 108),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z3939 u107 107),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5008 u102 102),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1920 u102 102),(R Z5789 u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u56 (R (R Z2901 u52 52) u54 54) 56),Z7086,(R u56 (R (R Z2901 u52 52) u54 54) 56),(R u56 (R (R Z2901 u52 52) u54 54) 56)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4335 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5146 u84 84) u102 102),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6739,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3323,(R Z7251 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z631,Z4486,Z631,Z631⟩,⟨(R Z1499 u125 125),Z5490,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2449 u107 107),(R Z6819 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3546,(R Z7483 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u12 Z776 12),Z4679,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1734 u42 42),(R Z5618 u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2645,Z6921,Z2645,Z2645⟩,⟨Z3735,(R Z7719 u108 108),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3783,(R (R Z7763 u28 28) u108 108),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z4915 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,(R Z5656 u102 102),Z1814,Z1814⟩,⟨(R Z2713 u120 120),(R Z6988 u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R Z268 u22 22),Z4103,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1113 86),Z5052,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u7 Z1990 7),Z5824,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z7153,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4377 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),(R Z5185 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,(R Z6760 u108 108),Z2259,Z2259⟩,⟨Z3385,(R Z7303 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z677 u30 30),(R Z4539 u102 102),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u127 Z1589 127),Z5528,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2509 57),Z6856,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3610,(R Z7530 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3827,Z7824,(R u1 Z39 1)⟩,⟨(R u26 Z879 26),Z4971,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1843 u52 52),Z5688,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2757,(R Z7033 u108 108),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4146 u84 84) u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1139 7),(R Z5107 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z6151,Z2030,Z2030⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7197,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z519,Z4403,Z519,Z519⟩,⟨Z1389,Z5437,Z1389,Z1389⟩,⟨Z2334,(R Z6783 u28 28),Z2334,Z2334⟩,⟨Z3451,(R Z7407 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u7 Z710 7),(R Z4607 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1640,Z5561,Z1640,Z1640⟩,⟨Z2560,(R Z6880 u108 108),Z2560,Z2560⟩,⟨Z3647,(R Z7584 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z88,Z3863,Z88,Z88⟩,⟨(R Z964 u84 84),(R Z4993 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1870 u108 108),(R Z5728 u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2837,Z7065,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z336 7),(R Z4181 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),(R Z5130 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),Z6718,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 Z3255 127),(R Z7225 u52 52),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4439,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1470 u30 30),(R Z5473 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2406,Z6803,Z2406,Z2406⟩,⟨Z3505,(R Z7447 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),Z4649,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z5591,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2611 u122 122),Z6898,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3689,(R Z7623 u108 108),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4051 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1044 u22 22),(R Z5024 u107 107),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1925,(R Z5794 u107 107),Z1925,Z1925⟩,⟨(R u57 Z2938 57),Z7096,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4342,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5160 u84 84) u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2196,(R Z6744 u108 108),Z2196,Z2196⟩,⟨Z3333,(R (R Z7255 u28 28) u52 52),Z3333,Z3333⟩⟩,⟨⟨Z644,Z4505,Z644,Z644⟩,⟨(R u126 (R u86 Z1541 86) 126),Z5497,(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨Z2463,Z6833,Z2463,Z2463⟩,⟨Z3566,Z7494,Z3566,Z3566⟩⟩,⟨⟨Z788,Z4695,Z788,Z788⟩,⟨(R u106 Z1746 106),(R Z5623 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2651,(R Z6928 u108 108),Z2651,Z2651⟩,⟨Z3741,(R (R Z7728 u52 52) u108 108),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R Z7742 u28 28),(R u1 Z5 1)⟩,⟨Z804,Z4704,Z804,Z804⟩,⟨(R Z1761 u102 102),Z5630,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2658,(R Z6942 u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4068,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u86 Z1054 86),Z5031,(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z1935,(R Z5802 u107 107),Z1935,Z1935⟩,⟨(R u57 Z2943 57),(R Z7108 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4351,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1279 121),(R Z5167 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2209,Z6749,Z2209,Z2209⟩,⟨Z3351,Z7273,Z3351,Z3351⟩⟩,⟨⟨Z651,(R (R Z4520 u102 102) u107 107),Z651,Z651⟩,⟨Z1559,(R Z5512 u107 107),Z1559,Z1559⟩,⟨(R Z2477 u64 64),Z6838,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3574,(R Z7499 u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3801,(R Z7778 u108 108),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),Z4954,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R Z5673 u107 107),Z1819,Z1819⟩,⟨(R (R Z2718 u84 84) u120 120),Z7003,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u86 Z290 86),Z4116,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u86 Z1121 86),(R (R Z5093 u84 84) u107 107),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u7 Z1997 7),Z5838,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z7164,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),(R Z4387 u107 107),(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1370,(R Z5422 u107 107),Z1370,Z1370⟩,⟨Z2295,Z6766,Z2295,Z2295⟩,⟨Z3425,Z7338,Z3425,Z3425⟩⟩,⟨⟨Z684,(R Z4589 u107 107),Z684,Z684⟩,⟨(R u127 Z1595 127),(R Z5536 u102 102),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2524 57),Z6864,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3616,(R Z7550 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3832,(R Z7833 u108 108),(R u1 Z45 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4977,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1850,Z5700,Z1850,Z1850⟩,⟨(R Z2767 u125 125),Z7041,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4158 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),(R Z5113 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R Z6219 u108 108),Z2052,Z2052⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z7202,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),Z4415,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1427,Z5446,Z1427,Z1427⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6789 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3458,(R Z7419 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z720 7),Z4624,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1654 u128 128),Z5568,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6887,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3658,(R Z7591 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3874,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,Z4998,Z971,Z971⟩,⟨Z1893,(R Z5736 u102 102),Z1893,Z1893⟩,⟨(R u127 Z2866 127),Z7074,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4316,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u56 Z1191 56),(R Z5136 u84 84),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6732,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7243,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z615,Z4450,Z615,Z615⟩,⟨Z1485,(R Z5479 u107 107),Z1485,Z1485⟩,⟨Z2429,Z6811,Z2429,Z2429⟩,⟨Z3515,Z7463,Z3515,Z3515⟩⟩,⟨⟨(R u12 Z765 12),Z4658,(R u12 Z765 12),(R u12 Z765 12)⟩,⟨(R u65 Z1701 65),(R (R Z5599 u102 102) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2633,Z6911,Z2633,Z2633⟩,⟨Z3718,(R (R Z7650 u28 28) u52 52),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3763,(R Z7751 u28 28),(R u1 Z14 1)⟩,⟨Z808,(R Z4907 u84 84),Z808,Z808⟩,⟨Z1773,Z5636,Z1773,Z1773⟩,⟨Z2663,(R Z6961 u28 28),Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,Z5037,Z1075,Z1075⟩,⟨(R Z1949 u54 54),(R Z5809 u107 107),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R u57 Z2947 57),(R Z7124 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4362,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5173 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2215,Z6753,Z2215,Z2215⟩,⟨Z3373,(R Z7283 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z656,(R Z4526 u102 102),Z656,Z656⟩,⟨(R Z1577 u63 63),Z5519,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2489,(R Z6843 u28 28),Z2489,Z2489⟩,⟨Z3591,Z7516,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3808,(R Z7799 u108 108),(R u65 Z32 65)⟩,⟨(R u65 Z853 65),Z4960,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,(R Z5678 u107 107),Z1825,Z1825⟩,⟨(R Z2740 u54 54),(R Z7018 u108 108),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4134 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u86 Z1126 86),(R Z5097 u84 84),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u71 Z2013 71),Z5848,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7178 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4392,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1376,Z5427,Z1376,Z1376⟩,⟨Z2313,Z6773,Z2313,Z2313⟩,⟨Z3437,(R (R Z7360 u28 28) u52 52),Z3437,Z3437⟩⟩,⟨⟨(R Z700 u110 110),(R Z4595 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1606,(R Z5551 u107 107),Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z6869,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R (R Z7562 u52 52) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3840,(R (R Z7849 u52 52) u108 108),(R u65 Z65 65)⟩,⟨Z935,Z4983,Z935,Z935⟩,⟨Z1860,(R (R Z5719 u102 102) u107 107),Z1860,Z1860⟩,⟨(R u126 Z2803 126),Z7047,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4167 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1163 71),(R Z5119 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2079 u102 102) u120 120),Z6331,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7213 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u12 Z551 12),Z4423,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5450,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2356 62),Z6795,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3488,Z7436,Z3488,Z3488⟩⟩,⟨⟨(R u71 Z733 71),Z4631,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1658 u128 128),Z5575,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2598,(R Z6891 u28 28),Z2598,Z2598⟩,⟨Z3670,(R (R Z7595 u28 28) u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z141,Z3878,Z141,Z141⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5005 u102 102),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1911,(R Z5743 u102 102),Z1911,Z1911⟩,⟨(R u56 Z2888 56),(R Z7080 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4324,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1203 u22 22),(R (R Z5142 u84 84) u102 102),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6736,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3318,(R Z7248 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z626,Z4463,Z626,Z626⟩,⟨(R Z1496 u125 125),Z5486,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u127 Z2437 127),Z6815,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3522,Z7474,Z3522,Z3522⟩⟩,⟨⟨Z773,Z4668,Z773,Z773⟩,⟨Z1712,(R Z5604 u102 102),Z1712,Z1712⟩,⟨Z2642,Z6918,Z2642,Z2642⟩,⟨Z3724,(R (R Z7695 u28 28) u52 52),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3778,(R (R Z7759 u28 28) u108 108),(R u65 Z19 65)⟩,⟨(R u1 Z814 1),(R (R Z4912 u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z5648,Z1788,Z1788⟩,⟨Z2695,(R Z6972 u28 28),Z2695,Z2695⟩⟩,⟨⟨Z247,Z4095,Z247,Z247⟩,⟨(R u86 Z1107 86),Z5043,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R u7 Z1984 7),Z5819,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z7141 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4371,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5179 u84 84),Z1358,Z1358⟩,⟨Z2250,Z6757,Z2250,Z2250⟩,⟨Z3380,(R (R Z7288 u52 52) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z665,(R Z4531 u102 102),Z665,Z665⟩,⟨(R u127 Z1583 127),Z5525,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6849,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3596,(R Z7520 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R Z7810 u52 52),(R u1 Z36 1)⟩,⟨Z864,Z4966,Z864,Z864⟩,⟨Z1833,Z5683,Z1833,Z1833⟩,⟨Z2748,Z7026,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z316 7),(R Z4139 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),(R Z5103 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z5963,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7191,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u12 Z499 12),Z4399,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1384,(R Z5434 u107 107),Z1384,Z1384⟩,⟨Z2320,Z6780,Z2320,Z2320⟩,⟨Z3446,Z7398,Z3446,Z3446⟩⟩,⟨⟨(R Z704 u110 110),(R Z4603 u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5557 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),(R Z6876 u52 52),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3642,Z7581,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3860,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z943,Z4987,Z943,Z943⟩,⟨Z1867,(R Z5725 u102 102),Z1867,Z1867⟩,⟨(R u56 Z2826 56),(R Z7051 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4174 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1171 71),(R Z5125 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6611,Z2083,Z2083⟩,⟨(R u126 Z3208 126),Z7222,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u12 Z559 12),(R Z4435 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1461,(R Z5457 u102 102),Z1461,Z1461⟩,⟨(R u62 Z2368 62),Z6800,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3500,(R Z7442 u52 52),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z742 71),Z4642,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),(R Z5587 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2607 u122 122),Z6895,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3675,Z7613,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3967,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1023,(R Z5010 u102 102),Z1023,Z1023⟩,⟨(R Z1921 u102 102),(R Z5790 u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7088,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),Z4338,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1235,(R (R Z5157 u84 84) u107 107),Z1235,Z1235⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),Z6741,(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3325,(R Z7252 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z632,Z4490,Z632,Z632⟩,⟨(R u126 Z1530 126),Z5492,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2454,(R Z6825 u108 108),Z2454,Z2454⟩,⟨Z3548,(R (R Z7484 u52 52) u108 108),Z3548,Z3548⟩⟩,⟨⟨(R u12 Z777 12),Z4686,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1735,(R Z5619 u107 107),Z1735,Z1735⟩,⟨Z2646,Z6924,Z2646,Z2646⟩,⟨Z3737,(R Z7723 u108 108),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3784,(R (R (R Z7764 u28 28) u52 52) u108 108),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),(R Z4916 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1815 u107 107),(R Z5657 u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6993 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨Z269,Z4104,Z269,Z269⟩,⟨(R u86 Z1114 86),(R Z5088 u84 84),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u7 Z1992 7),Z5826,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7154 u108 108),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z436,(R Z4378 u102 102),Z436,Z436⟩,⟨(R Z1365 u28 28),(R Z5188 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u12 Z2260 12),Z6761,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3386,(R Z7322 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z678 u30 30),(R Z4540 u102 102),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1590,Z5530,Z1590,Z1590⟩,⟨(R u57 Z2512 57),Z6858,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3611,(R Z7535 u108 108),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3828,(R Z7825 u52 52),(R u1 Z40 1)⟩,⟨(R u26 Z884 26),Z4972,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1844 u52 52),Z5689,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2758,Z7037,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4147 u84 84) u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1141 7),(R Z5108 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u56 Z2038 56),Z6175,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7198 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),Z4406,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1390,Z5439,Z1390,Z1390⟩,⟨Z2336,Z6785,Z2336,Z2336⟩,⟨Z3452,(R Z7409 u52 52),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z713 7),(R Z4613 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1643,Z5562,Z1643,Z1643⟩,⟨Z2570,Z6882,Z2570,Z2570⟩,⟨Z3649,(R Z7586 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3864,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),Z4994,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1871,(R Z5730 u102 102),Z1871,Z1871⟩,⟨Z2838,Z7068,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z337 7),(R Z4182 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1177,(R Z5131 u84 84),Z1177,Z1177⟩,⟨(R u57 Z2100 57),Z6725,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 Z3256 127),(R Z7228 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4442,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R Z1471 u30 30),(R Z5474 u107 107),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2408,(R Z6804 u52 52),Z2408,Z2408⟩,⟨Z3506,(R Z7448 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u71 Z749 71),Z4650,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z5592,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2612 u122 122),(R Z6899 u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3690,(R Z7627 u108 108),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4052 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1046 u22 22),(R Z5025 u107 107),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1926,(R Z5796 u107 107),Z1926,Z1926⟩,⟨(R u57 Z2939 57),(R Z7097 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z369 71),Z4343,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1248 57),(R (R Z5161 u84 84) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z6745,Z2198,Z2198⟩,⟨Z3335,(R Z7256 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z646,Z4506,Z646,Z646⟩,⟨(R u126 Z1542 126),Z5501,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2467,Z6834,Z2467,Z2467⟩,⟨Z3568,Z7495,Z3568,Z3568⟩⟩,⟨⟨Z794,Z4696,Z794,Z794⟩,⟨(R u106 Z1752 106),Z5625,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2652,Z6931,Z2652,Z2652⟩,⟨Z3750,(R Z7729 u108 108),Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3759,(R (R Z7746 u28 28) u52 52),(R u1 Z6 1)⟩,⟨(R Z805 u76 76),Z4715,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1765,Z5632,Z1765,Z1765⟩,⟨Z2660,(R Z6949 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4071,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1056 86),Z5032,(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨Z1937,(R Z5803 u107 107),Z1937,Z1937⟩,⟨(R u57 Z2944 57),Z7112,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4352,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1280 121),(R Z5168 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2210,Z6750,Z2210,Z2210⟩,⟨Z3352,(R Z7274 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z652,(R Z4522 u102 102),Z652,Z652⟩,⟨Z1565,Z5513,Z1565,Z1565⟩,⟨(R Z2478 u64 64),(R Z6840 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3575,(R Z7502 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3803,(R Z7787 u108 108),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R Z4957 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R Z5674 u107 107),Z1820,Z1820⟩,⟨Z2719,(R Z7012 u108 108),Z2719,Z2719⟩⟩,⟨⟨(R Z295 u102 102),(R Z4129 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u86 Z1123 86),(R Z5094 u84 84),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u71 Z2007 71),Z5839,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),(R Z7165 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),(R Z4388 u107 107),(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨Z1372,Z5423,Z1372,Z1372⟩,⟨Z2299,Z6768,Z2299,Z2299⟩,⟨Z3427,(R Z7356 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z689,(R Z4590 u107 107),Z689,Z689⟩,⟨(R u127 Z1597 127),(R Z5537 u102 102),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u121 Z2535 121),(R Z6865 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3617,(R Z7557 u108 108),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R (R Z7838 u52 52) u108 108),(R u65 Z62 65)⟩,⟨Z917,Z4979,Z917,Z917⟩,⟨Z1854,Z5703,Z1854,Z1854⟩,⟨(R Z2769 u125 125),Z7042,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4160 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1149 7),(R Z5115 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2061,Z6231,Z2061,Z2061⟩,⟨(R (R Z3119 u122 122) u128 128),Z7204,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z547 12),Z4416,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5447,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6791 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3469,(R Z7421 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z722 7),Z4627,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1655 u128 128),Z5570,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2589,Z6888,Z2589,Z2589⟩,⟨Z3663,(R Z7592 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3875,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,Z5000,Z973,Z973⟩,⟨Z1894,(R Z5738 u102 102),Z1894,Z1894⟩,⟨(R u127 Z2868 127),Z7075,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4318,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1199,(R (R (R Z5139 u84 84) u102 102) u107 107),Z1199,Z1199⟩,⟨(R u121 Z2126 121),Z6733,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7244 u108 108),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z620,Z4454,Z620,Z620⟩,⟨Z1487,Z5481,Z1487,Z1487⟩,⟨(R u127 Z2430 127),Z6812,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3517,(R Z7464 u108 108),Z3517,Z3517⟩⟩,⟨⟨Z768,Z4659,Z768,Z768⟩,⟨(R u65 Z1703 65),(R Z5600 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),Z6912,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3719,(R Z7669 u108 108),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3764,(R (R Z7752 u28 28) u52 52),(R u1 Z15 1)⟩,⟨(R Z809 u76 76),(R Z4908 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1779,Z5639,Z1779,Z1779⟩,⟨Z2664,Z6965,Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4087 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u86 Z1103 86),Z5038,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z1950 u54 54),(R Z5812 u107 107),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7132 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z421 65),Z4363,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5174 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2247,(R Z6754 u28 28),Z2247,Z2247⟩,⟨Z3375,Z7284,Z3375,Z3375⟩⟩,⟨⟨Z657,(R Z4527 u102 102),Z657,Z657⟩,⟨(R Z1578 u63 63),(R Z5521 u102 102),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R Z6844 u28 28) u108 108),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3593,Z7517,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3809,(R Z7801 u52 52),(R u65 Z33 65)⟩,⟨(R u65 Z854 65),Z4961,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,Z5680,Z1827,Z1827⟩,⟨(R Z2741 u54 54),Z7022,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4135 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u86 Z1127 86),(R Z5098 u84 84),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u71 Z2016 71),Z5855,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),(R Z7184 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z493,Z4394,Z493,Z493⟩,⟨Z1377,Z5429,Z1377,Z1377⟩,⟨Z2316,Z6774,Z2316,Z2316⟩,⟨Z3441,(R Z7379 u108 108),Z3441,Z3441⟩⟩,⟨⟨(R Z701 u110 110),(R Z4598 u107 107),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1614,(R Z5552 u107 107),Z1614,Z1614⟩,⟨(R u121 Z2544 121),(R Z6870 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3632,(R Z7563 u108 108),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z938,Z4984,Z938,Z938⟩,⟨Z1863,(R (R Z5720 u102 102) u107 107),Z1863,Z1863⟩,⟨(R u126 (R u86 Z2807 86) 126),Z7048,(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4168 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1165 71),(R Z5120 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z6335 u108 108),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7216,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u12 Z553 12),Z4424,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5452,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2358 62),(R Z6796 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3489,Z7437,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z736 71),Z4635,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1663 1),Z5577,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2599,Z6892,Z2599,Z2599⟩,⟨Z3671,(R Z7596 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3879,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5006 u102 102),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1914,(R Z5745 u102 102),Z1914,Z1914⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7082,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4326 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u86 Z1210 86),(R (R Z5143 u84 84) u102 102),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6737,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3319,(R Z7249 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z628,(R Z4478 u107 107),Z628,Z628⟩,⟨(R Z1497 u125 125),Z5488,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u127 Z2441 127),(R Z6816 u52 52),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3524,(R Z7475 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z774,Z4675,Z774,Z774⟩,⟨Z1718,(R Z5606 u102 102),Z1718,Z1718⟩,⟨Z2643,Z6919,Z2643,Z2643⟩,⟨Z3725,Z7713,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3780,(R (R Z7761 u28 28) u52 52),(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z4913 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,(R (R Z5654 u102 102) u107 107),Z1790,Z1790⟩,⟨Z2700,Z6976,Z2700,Z2700⟩⟩,⟨⟨Z262,Z4098,Z262,Z262⟩,⟨(R u86 Z1109 86),Z5045,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u7 Z1986 7),Z5821,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z7147,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4374,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1362 u28 28),(R Z5181 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u12 Z2251 12),Z6758,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3382,(R Z7289 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z675 u30 30),(R Z4535 u102 102),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u127 Z1586 127),Z5526,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6851,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3606,(R Z7525 u28 28),Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,(R (R Z7813 u52 52) u108 108),(R u1 Z37 1)⟩,⟨(R u26 Z866 26),Z4967,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1836,Z5685,Z1836,Z1836⟩,⟨Z2749,(R Z7027 u108 108),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z317 7),(R Z4142 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R (R Z5104 u84 84) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6031,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),(R Z7192 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z500 12),Z4400,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1386,Z5435,Z1386,Z1386⟩,⟨Z2321,Z6781,Z2321,Z2321⟩,⟨Z3447,Z7400,Z3447,Z3447⟩⟩,⟨⟨Z705,(R Z4604 u107 107),Z705,Z705⟩,⟨Z1637,Z5559,Z1637,Z1637⟩,⟨(R u121 Z2551 121),(R Z6878 u108 108),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3644,Z7582,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3861,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z954,Z4989,Z954,Z954⟩,⟨(R Z1868 u108 108),(R Z5726 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2828 56),Z7055,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨Z334,(R Z4175 u84 84),Z334,Z334⟩,⟨(R u71 Z1172 71),(R (R Z5127 u84 84) u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z6713,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R Z7223 u108 108),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4436 u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1464,(R Z5458 u102 102),Z1464,Z1464⟩,⟨Z2401,Z6801,Z2401,Z2401⟩,⟨Z3501,(R Z7445 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),Z4643,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1678 1),(R Z5589 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2608 u122 122),Z6896,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3677,(R Z7614 u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z164,(R Z4049 u84 84),Z164,Z164⟩,⟨Z1038,(R Z5021 u107 107),Z1038,Z1038⟩,⟨(R Z1922 u102 102),(R Z5791 u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z7090,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4339,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5158 u84 84) u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2191,Z6742,Z2191,Z2191⟩,⟨Z3326,(R (R Z7253 u28 28) u108 108),Z3326,Z3326⟩⟩,⟨⟨Z635,Z4492,Z635,Z635⟩,⟨(R u126 (R u86 Z1535 86) 126),Z5494,(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨Z2459,(R Z6829 u28 28),Z2459,Z2459⟩,⟨Z3563,(R Z7485 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z782,Z4687,Z782,Z782⟩,⟨(R u106 Z1740 106),(R Z5620 u107 107),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2647,Z6925,Z2647,Z2647⟩,⟨Z3738,Z7724,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3786,(R (R Z7766 u28 28) u52 52),(R u65 Z25 65)⟩,⟨(R u1 Z827 1),(R Z4917 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1816 u107 107),(R Z5659 u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6995 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R Z270 u22 22),Z4107,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u86 Z1115 86),(R Z5089 u84 84),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u7 Z1993 7),Z5828,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z7158,Z3018,Z3018⟩⟩,⟨⟨Z440,(R Z4379 u102 102),Z440,Z440⟩,⟨(R Z1366 u28 28),Z5418,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u12 Z2261 12),(R Z6762 u52 52),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3388,(R Z7333 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z679,(R Z4546 u102 102),Z679,Z679⟩,⟨Z1591,(R (R Z5533 u102 102) u107 107),Z1591,Z1591⟩,⟨(R u57 Z2515 57),(R Z6859 u108 108),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3613,(R Z7542 u108 108),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3829,(R Z7827 u108 108),(R u1 Z41 1)⟩,⟨(R Z887 u22 22),Z4973,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1845,Z5691,Z1845,Z1845⟩,⟨Z2761,Z7038,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4148 u84 84) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1143 7),(R Z5109 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u56 Z2042 56),(R Z6195 u28 28),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7199,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4407,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1391,Z5441,Z1391,Z1391⟩,⟨Z2339,Z6786,Z2339,Z2339⟩,⟨Z3454,Z7412,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z714 7),(R Z4614 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1644,Z5564,Z1644,Z1644⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6884,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3651,(R Z7588 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z967 u84 84),Z4995,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1874,(R Z5732 u102 102),Z1874,Z1874⟩,⟨(R Z2851 u63 63),Z7069,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4184 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,(R Z5132 u84 84),Z1182,Z1182⟩,⟨(R u57 Z2102 57),(R Z6727 u108 108),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u127 Z3257 127),(R Z7234 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4443,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R Z1472 u30 30),(R Z5475 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2423,Z6807,Z2423,Z2423⟩,⟨Z3509,(R (R Z7449 u28 28) u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u71 Z751 71),Z4651,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z5593,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2613,Z6900,Z2613,Z2613⟩,⟨Z3691,(R (R Z7628 u52 52) u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4062,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1049,(R Z5027 u107 107),Z1049,Z1049⟩,⟨Z1928,(R Z5797 u107 107),Z1928,Z1928⟩,⟨(R u57 Z2940 57),Z7099,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z370 71),Z4346,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1274 121),(R (R Z5163 u84 84) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2200,(R Z6746 u52 52),Z2200,Z2200⟩,⟨Z3337,(R Z7261 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z647,Z4507,Z647,Z647⟩,⟨(R u126 (R u86 Z1546 86) 126),Z5504,(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨Z2469,(R Z6835 u108 108),Z2469,Z2469⟩,⟨Z3569,Z7496,Z3569,Z3569⟩⟩,⟨⟨Z798,Z4701,Z798,Z798⟩,⟨(R u106 Z1753 106),Z5626,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2655,Z6935,Z2655,Z2655⟩,⟨Z3754,(R Z7734 u28 28),Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3760,(R Z7749 u28 28),(R u1 Z7 1)⟩,⟨(R Z806 u76 76),Z4716,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1767,Z5633,Z1767,Z1767⟩,⟨Z2661,Z6953,Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4076,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u86 Z1058 86),Z5034,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z1945 u54 54),(R Z5805 u107 107),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u57 Z2945 57),(R Z7114 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4354,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1282 u90 90),(R Z5170 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2212,Z6751,Z2212,Z2212⟩,⟨Z3353,Z7278,Z3353,Z3353⟩⟩,⟨⟨Z653,(R Z4524 u102 102),Z653,Z653⟩,⟨Z1574,Z5514,Z1574,Z1574⟩,⟨(R Z2479 u64 64),(R Z6841 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3579,(R Z7512 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3805,(R (R Z7792 u52 52) u108 108),(R u65 Z30 65)⟩,⟨(R u65 Z849 65),Z4958,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z5675 u107 107),Z1822,Z1822⟩,⟨Z2735,Z7016,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z304 7),(R Z4130 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u86 Z1124 86),(R Z5095 u84 84),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u71 Z2010 71),Z5841,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),Z7166,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u106 Z473 106),Z4390,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1373,Z5424,Z1373,Z1373⟩,⟨Z2304,(R Z6769 u28 28),Z2304,Z2304⟩,⟨Z3430,(R Z7357 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z690,(R Z4592 u107 107),Z690,Z690⟩,⟨(R u127 Z1598 127),(R Z5538 u102 102),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u121 Z2538 121),Z6866,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3618,(R Z7559 u52 52),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R Z7843 u108 108),(R u65 Z63 65)⟩,⟨Z926,(R Z4980 u102 102),Z926,Z926⟩,⟨Z1856,(R (R Z5717 u102 102) u107 107),Z1856,Z1856⟩,⟨(R Z2770 u125 125),(R Z7043 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4162 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1158 71),(R (R Z5116 u84 84) u102 102),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2074,Z6247,Z2074,Z2074⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7210,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z548 12),Z4421,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5448,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2347 u125 125),Z6792,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3470,(R Z7424 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 Z723 7),Z4628,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1656 u128 128),Z5572,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2590,Z6889,Z2590,Z2590⟩,⟨Z3665,(R (R Z7593 u28 28) u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3876,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R (R Z5003 u102 102) u107 107),Z976,Z976⟩,⟨Z1897,(R Z5739 u102 102),Z1897,Z1897⟩,⟨(R u127 Z2869 127),Z7077,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z343 7),Z4319,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u56 Z1200 56),(R (R Z5140 u84 84) u102 102),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u121 Z2128 121),Z6734,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7245,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z621,Z4455,Z621,Z621⟩,⟨Z1490,Z5482,Z1490,Z1490⟩,⟨Z2431,Z6813,Z2431,Z2431⟩,⟨Z3519,Z7469,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z770 12),Z4666,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1704 65),(R Z5601 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),(R Z6913 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3721,(R Z7674 u108 108),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3775,(R (R Z7755 u28 28) u108 108),(R u1 Z17 1)⟩,⟨(R Z810 u76 76),(R Z4909 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1782,Z5641,Z1782,Z1782⟩,⟨Z2665,(R Z6967 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4088 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u86 Z1105 86),Z5040,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1977,Z5817,Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R (R Z7133 u28 28) u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4364,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5176 u84 84),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2248,Z6755,Z2248,Z2248⟩,⟨Z3376,(R Z7285 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z659,(R Z4528 u102 102),Z659,Z659⟩,⟨(R Z1579 u63 63),(R Z5523 u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z6845 u28 28),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3594,(R Z7518 u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3822,(R Z7804 u108 108),(R u65 Z34 65)⟩,⟨(R u65 Z856 65),Z4962,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,Z5681,Z1829,Z1829⟩,⟨(R Z2743 u54 54),(R Z7023 u108 108),(R Z2743 u54 54),(R Z2743 u54 54)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4136 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u86 Z1128 86),(R Z5100 u84 84),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u71 Z2018 71),Z5858,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),Z7188,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u12 Z496 12),Z4396,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1378,Z5431,Z1378,Z1378⟩,⟨Z2318,(R Z6775 u108 108),Z2318,Z2318⟩,⟨Z3443,(R Z7388 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R Z702 u110 110),(R Z4600 u107 107),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5553 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R Z6874 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3633,(R Z7568 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3858,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z940,Z4985,Z940,Z940⟩,⟨(R Z1865 u108 108),(R (R Z5721 u102 102) u107 107),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u126 (R u86 Z2816 86) 126),(R Z7049 u108 108),(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4170 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1167 71),(R Z5121 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u120 120),(R Z6495 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 Z3182 62),(R Z7217 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4426 u102 102),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5455 u102 102) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2362 62),Z6798,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3491,Z7439,Z3491,Z3491⟩⟩,⟨⟨(R u71 Z739 71),Z4636,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1666 1),Z5579,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2602,Z6893,Z2602,Z2602⟩,⟨Z3672,Z7605,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3881,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5007 u102 102),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1919 u102 102),(R Z5748 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7084,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4334 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u86 Z1222 86),(R (R Z5144 u84 84) u102 102),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z6738 u28 28),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3321,(R Z7250 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z629,(R Z4480 u107 107),Z629,Z629⟩,⟨(R Z1498 u125 125),Z5489,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2443 127),Z6818,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3545,(R Z7479 u108 108),Z3545,Z3545⟩⟩,⟨⟨(R u12 Z775 12),Z4676,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1724,(R Z5617 u107 107),Z1724,Z1724⟩,⟨Z2644,Z6920,Z2644,Z2644⟩,⟨Z3733,(R Z7714 u108 108),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3782,(R Z7762 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z821 1),(R Z4914 u84 84),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1813 u107 107),(R Z5655 u102 102),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2706,Z6986,Z2706,Z2706⟩⟩,⟨⟨Z265,Z4100,Z265,Z265⟩,⟨(R u86 Z1112 86),Z5049,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u7 Z1987 7),Z5823,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R Z7148 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4376,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),(R Z5183 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u12 Z2252 12),Z6759,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3384,(R Z7297 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R Z676 u30 30),(R Z4538 u102 102),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u127 Z1588 127),Z5527,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2507,(R Z6852 u108 108),Z2507,Z2507⟩,⟨Z3609,(R (R Z7529 u28 28) u52 52),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3826,(R Z7823 u108 108),(R u1 Z38 1)⟩,⟨(R u26 Z873 26),(R Z4968 u102 102),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1839 u52 52),Z5687,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2755,(R (R Z7032 u52 52) u108 108),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z318 71),(R Z4144 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1137 7),(R (R Z5106 u84 84) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z6039,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,Z7195,Z3071,Z3071⟩⟩,⟨⟨(R u12 Z503 12),Z4402,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1388,Z5436,Z1388,Z1388⟩,⟨Z2332,Z6782,Z2332,Z2332⟩,⟨Z3449,Z7406,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z707 7),(R Z4606 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1638,Z5560,Z1638,Z1638⟩,⟨Z2556,(R (R Z6879 u52 52) u108 108),Z2556,Z2556⟩,⟨Z3645,Z7583,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3862,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z958,(R Z4991 u102 102),Z958,Z958⟩,⟨(R Z1869 u108 108),(R Z5727 u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 Z2829 56),(R Z7064 u108 108),(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4176 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1174 71),(R (R Z5129 u84 84) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),Z6714,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 Z3254 127),Z7224,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u12 Z564 12),Z4438,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R Z1469 u30 30),(R Z5462 u102 102),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2402,(R Z6802 u108 108),Z2402,Z2402⟩,⟨Z3503,(R Z7446 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),Z4644,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),Z5590,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2610 u122 122),(R Z6897 u108 108),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3679,(R Z7619 u108 108),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4050 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1041,(R Z5023 u107 107),Z1041,Z1041⟩,⟨Z1923,(R Z5792 u107 107),Z1923,Z1923⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7091 u108 108),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),Z4340,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R (R Z5159 u84 84) u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2194,Z6743,Z2194,Z2194⟩,⟨Z3328,(R Z7254 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z641,Z4494,Z641,Z641⟩,⟨(R u126 Z1536 126),Z5495,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2461,Z6832,Z2461,Z2461⟩,⟨Z3564,(R Z7491 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z787,Z4688,Z787,Z787⟩,⟨Z1741,(R Z5621 u107 107),Z1741,Z1741⟩,⟨Z2649,Z6926,Z2649,Z2649⟩,⟨Z3739,(R Z7727 u108 108),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3787,(R (R Z7768 u28 28) u52 52),(R u65 Z26 65)⟩,⟨(R u65 Z840 65),(R Z4919 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),(R Z5661 u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2716 u84 84),(R (R Z6997 u28 28) u108 108),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R Z271 u22 22),Z4114,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u86 Z1118 86),(R Z5090 u84 84),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u7 Z1995 7),Z5830,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3020 57),(R Z7159 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),(R Z4380 u102 102),(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1368,Z5419,Z1368,Z1368⟩,⟨(R u12 Z2262 12),Z6763,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3390,Z7335,Z3390,Z3390⟩⟩,⟨⟨Z680,(R Z4547 u102 102),Z680,Z680⟩,⟨(R u127 Z1592 127),(R Z5534 u102 102),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2518 57),Z6860,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,Z7547,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3830,(R (R Z7828 u52 52) u108 108),(R u1 Z42 1)⟩,⟨(R u86 Z897 86),Z4974,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1847,Z5694,Z1847,Z1847⟩,⟨Z2764,Z7039,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4154 u84 84) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),(R Z5110 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u56 Z2044 56),Z6199,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7200 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4408,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1392,(R Z5443 u102 102),Z1392,Z1392⟩,⟨(R (R Z2342 u110 110) u125 125),Z6787,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3455,(R Z7413 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z716 7),(R Z4615 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1646,Z5566,Z1646,Z1646⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6885,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3654,(R Z7589 u28 28),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3868,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z968 u84 84),Z4996,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1876,(R Z5733 u102 102),Z1876,Z1876⟩,⟨(R u127 Z2862 127),Z7071,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z339 7),Z4314,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1187,(R Z5133 u84 84),Z1187,Z1187⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6729 u52 52),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7240,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z599,Z4446,Z599,Z599⟩,⟨Z1473,(R Z5476 u107 107),Z1473,Z1473⟩,⟨(R Z2425 u63 63),(R Z6808 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3510,(R Z7450 u28 28),Z3510,Z3510⟩⟩,⟨⟨Z758,Z4654,Z758,Z758⟩,⟨(R u65 Z1698 65),Z5594,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2629,Z6906,Z2629,Z2629⟩,⟨Z3696,(R Z7629 u108 108),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4064,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u86 Z1051 86),Z5029,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1929,(R Z5798 u107 107),Z1929,Z1929⟩,⟨(R u57 Z2941 57),Z7102,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z386,Z4348,Z386,Z386⟩,⟨(R u121 Z1276 121),(R Z5165 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2206,Z6747,Z2206,Z2206⟩,⟨Z3339,Z7267,Z3339,Z3339⟩⟩,⟨⟨Z649,Z4508,Z649,Z649⟩,⟨Z1553,Z5509,Z1553,Z1553⟩,⟨Z2472,Z6836,Z2472,Z2472⟩,⟨Z3570,(R Z7497 u108 108),Z3570,Z3570⟩⟩,⟨⟨Z799,Z4702,Z799,Z799⟩,⟨Z1754,Z5627,Z1754,Z1754⟩,⟨Z2656,Z6940,Z2656,Z2656⟩,⟨Z3756,(R Z7736 u28 28),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37286 ok37286)
